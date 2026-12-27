import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s38615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881518900173848766) (lf 6125057697579801018376) (lf 57349)) (node (lf 31339370061861) (lf 107213658521640) (lf 8560226092389193351210) (lf 31339370061861)) (node (lf 139650796011678) (lf 7600977376260437671960) (lf 139650796011678) (lf 139650796011678)) (node (lf 2089183) (lf 139646432968756) (lf 2089183) (lf 2089183))) (node (node (lf 110512261111943) (lf 3424553) (lf 8707601871202370748430) (lf 110512261111943)) (node (lf 34637770743847) (lf 1117009268907638868) (lf 9002866893062316474424) (lf 34637770743847)) (node (lf 110514274869385) (lf 1008893184392511518) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1144024264971190330) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473615) (lf 3408207) (lf 1153025966801928212) (lf 3288473615)) (node (lf 32439284441139) (lf 79168729939984) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 7527172394363048755240) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976937) (lf 9372062998708729348180) (lf 7449976937) (lf 7449976937))) (node (node (lf 105014031999119) (lf 3441023) (lf 9445615761434799013924) (lf 105014031999119)) (node (lf 66524816023607) (lf 756688303771942936) (lf 66524816023607) (lf 66524816023607)) (node (lf 974871) (lf 954875276826345516) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 950367284923760682) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597575) (lf 17249018081) (lf 6494019600652427411464) (lf 1597575)) (node (lf 101716168335497) (lf 1116999921649516590) (lf 7010591507102250238000) (lf 101716168335497)) (node (lf 614467) (lf 756691602709479454) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1008922871206674484) (lf 942187) (lf 942187))) (node (node (lf 2885804043) (lf 3162419) (lf 9003074035555431710734) (lf 2885804043)) (node (lf 131403519221927) (lf 8264825971336519286800) (lf 8707746012778725933118) (lf 131403519221927)) (node (lf 8560262142083443769480) (lf 7822338308443889827870) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 927851479636181056) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559497) (lf 3490139) (lf 8781397866791225835556) (lf 114910844559497)) (node (lf 64325255864371) (lf 79169132642320) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 95661001654316) (lf 5436448841) (lf 5436448841)) (node (lf 8657903697) (lf 122606552645652) (lf 8657903697) (lf 8657903697))) (node (node (lf 319523) (lf 819734301515366416) (lf 6789167522324991524902) (lf 319523)) (node (lf 101717107875993) (lf 1008889885857513496) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002143725928598) (lf 927837185984856110) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905775456441) (lf 1044957720908464176) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1613957) (lf 3293449) (lf 9002812823478508863496) (lf 1613957)) (node (lf 8560118005452542083208) (lf 1144021519950659638) (lf 8707800048277673082928) (lf 8560118005452542083208)) (node (lf 8412634141899923931268) (lf 1008893184392396830) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1008906378532094006) (lf 7852597349) (lf 7852597349))) (node (node (lf 43431850270727) (lf 3277113) (lf 855777391849848852) (lf 43431850270727)) (node (lf 8781442908838841073806) (lf 9371657637358869921808) (lf 9003074065242245660740) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 819747494782402600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 1144030862041055296) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691192343) (lf 3309929) (lf 7231916400593078714404) (lf 3691192343)) (node (lf 34638307680295) (lf 7600959357463881646096) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912724066449) (lf 123151745187884) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224480056519836713138) (lf 1004396186398179364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15302197413) (lf 878288798956634136) (lf 9445831935316424818726) (lf 15302197413)) (node (lf 11585104751532957909018) (lf 927825091356950552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272265) (lf 1116988373153087534) (lf 15101272265) (lf 15101272265)) (node (lf 8523833403) (lf 1004417078461595704) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1122313) (lf 3440927) (lf 9002947931467330224136) (lf 1122313)) (node (lf 26941055131685) (lf 918844288233209928) (lf 9002839868166017318962) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 918821190502875166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 9371900852629469298742) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198713999) (lf 3195205) (lf 828760191729549332) (lf 113811198713999)) (node (lf 3288703017) (lf 918813493921415184) (lf 3288703017) (lf 3288703017)) (node (lf 43435743043599) (lf 954855485616848936) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960495) (lf 9372062992111659581512) (lf 7449960495) (lf 7449960495))) (node (node (lf 3825410069) (lf 3277173) (lf 7674674287159932289060) (lf 3825410069)) (node (lf 105015642841239) (lf 9371954874934276915216) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 136347495383084) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 1153037514090479652) (lf 16443547861) (lf 16443547861))) (node (node (lf 819750800968704134) (lf 1144021517937393688) (lf 7010591503803715354666) (lf 819750800968704134)) (node (lf 34638576082975) (lf 1008889885857628184) (lf 34638576082975) (lf 34638576082975)) (node (lf 104576584825608356753915930) (lf 1008906378532012084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140754267570412) (lf 1099008066416705644) (lf 140754267570412) (lf 140754267570412))))) (node (node (node (node (lf 90119) (lf 70927023808609) (lf 6789140484234552836104) (lf 90119)) (node (lf 57728185999397) (lf 4295327779) (lf 9445669807928862441514) (lf 57728185999397)) (node (lf 4362592313) (lf 9371864807339775852568) (lf 4362592313) (lf 4362592313)) (node (lf 106390194929471084095537232) (lf 1008916274136809524) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 110511187370117) (lf 3260715) (lf 8560054940210190172174) (lf 110511187370117)) (node (lf 61026049810447) (lf 1144050657881211000) (lf 8560226100085774745656) (lf 61026049810447)) (node (lf 128107132035269) (lf 918821190502973470) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032807) (lf 1117004865827602490) (lf 8121032807) (lf 8121032807))) (node (node (lf 44533509398537) (lf 3539279) (lf 1153035862406725652) (lf 44533509398537)) (node (lf 92484965266054652776169490) (lf 927820693310439440) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1712209) (lf 7600977385056530694184) (lf 1712209) (lf 1712209)) (node (lf 8657952873) (lf 1004393985495842824) (lf 8657952873) (lf 8657952873))) (node (node (lf 999903581552427150) (lf 13086752803) (lf 9002947946860493013028) (lf 999903581552427150)) (node (lf 35737953542169) (lf 7822176175558769311768) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777863) (lf 954876376337989676) (lf 1777863) (lf 1777863)) (node (lf 70926621122617) (lf 1062965521945559082) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 873778601320824964) (lf 3219847) (lf 8707628889501600137224) (lf 873778601320824964)) (node (lf 97318121808009) (lf 13086752820) (lf 8781478938181588418608) (lf 97318121808009)) (node (lf 1613893) (lf 8264898036627138740254) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1144037459110920244) (lf 1925349) (lf 1925349))) (node (node (lf 1663115) (lf 3375413) (lf 828752495148040212) (lf 1663115)) (node (lf 105015105904807) (lf 711647908914774032) (lf 9003056047545201262654) (lf 105015105904807)) (node (lf 7181279307) (lf 7822347315643144585246) (lf 7181279307) (lf 7181279307)) (node (lf 9150634525732254580904) (lf 1144024264971190336) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3422740499) (lf 3440993) (lf 6789167521225479897124) (lf 3422740499)) (node (lf 31339638464533) (lf 954842291477364752) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 900815587817930796) (lf 5436448785) (lf 5436448785)) (node (lf 13577380159482921549904) (lf 116010422517780) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 29140078370853) (lf 79169334018064) (lf 7010555472807673069606) (lf 29140078370853)) (node (lf 101717040758936) (lf 6715398552731947221016) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901717) (lf 1144009971319865390) (lf 8120901717) (lf 8120901717)) (node (lf 136905641107641) (lf 1098994319367241776) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 8707691939896383438856) (lf 2617319431)) (node (lf 32438747504683) (lf 113262784528442) (lf 8707908134668730171440) (lf 32438747504683)) (node (lf 5302198343) (lf 783713200473751582) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 7822320307239519846454) (lf 7315693637) (lf 7315693637))) (node (node (lf 43433863667727) (lf 3473723) (lf 1071950177184858132) (lf 43433863667727)) (node (lf 1450033) (lf 756683906530738192) (lf 9445777915210640457808) (lf 1450033)) (node (lf 12249124504285802504260) (lf 918826688060948520) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15772246187) (lf 7600977402648716738632) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 3195245) (lf 8781442902787499622436) (lf 10671562903)) (node (lf 93696104703966975552176150) (lf 9371846788543219826704) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8265082710607389065360) (lf 100059853537324) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 66528306045013) (lf 1004400584444756004) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1368103) (lf 107212584681496) (lf 7674638261661448142890) (lf 1368103)) (node (lf 35738356244527) (lf 1143997876691959832) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564270233) (lf 9371864819434403758126) (lf 14564270233) (lf 14564270233)) (node (lf 2056427) (lf 1044939574134595646) (lf 2056427) (lf 2056427)))) (node (node (node (lf 40134926016521) (lf 3178789) (lf 9445777875628221857800) (lf 40134926016521)) (node (lf 1351106279510458404) (lf 1117002671837872200) (lf 9002866889763781591090) (lf 1351106279510458404)) (node (lf 40136939708425) (lf 1116979577059967006) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 109955995140154) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955783) (lf 3293511) (lf 1062947375842476052) (lf 113810124955783)) (node (lf 35737416572945) (lf 1116971880478507024) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929465358) (lf 819747495453573160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 8265096220299510841420) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 101715094462601) (lf 3408249) (lf 9445561718239270469668) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 6420178589958019465240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974708232082422267924) (lf 113254932676652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147447) (lf 950356289538883622) (lf 8121147447) (lf 8121147447))) (node (node (lf 1035927981531652230) (lf 107212987334686) (lf 8707691958588081111082) (lf 1035927981531652230)) (node (lf 69823216672815) (lf 918817891968090136) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056403) (lf 109955995090996) (lf 2056403) (lf 2056403)) (node (lf 115457138711704186634616894) (lf 1153055659991761012) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548883) (lf 70927023611969) (lf 8707601867903835865096) (lf 548883)) (node (lf 57728185999369) (lf 123151745310764) (lf 9445795908718429044778) (lf 57728185999369)) (node (lf 8657575999) (lf 8265096191712208519192) (lf 8657575999) (lf 8657575999)) (node (lf 140752589668568) (lf 954875276826345524) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 110512261243017) (lf 3359023) (lf 8560081961807954444302) (lf 110512261243017)) (node (lf 91277957943850287122169870) (lf 684626311687372816) (lf 8707908139066776682552) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 1116979577060065310) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032745) (lf 1117005965339246650) (lf 8121032745) (lf 8121032745))) (node (node (lf 11879456911) (lf 3490133) (lf 1099008059235991572) (lf 11879456911)) (node (lf 133602945163411) (lf 1143993478645448720) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523155985) (lf 9371864816135868874792) (lf 44535523155985) (lf 44535523155985)) (node (lf 8657952817) (lf 950373879711924232) (lf 8657952817) (lf 8657952817))) (node (node (lf 4362330129) (lf 878288798419763216) (lf 9003056033251550101540) (lf 4362330129)) (node (lf 66524279119897) (lf 83566373732376) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023635) (lf 1008922871206674476) (lf 2023635) (lf 2023635)) (node (lf 113643749955258445950943288) (lf 1153037514493132842) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 7674638242969750470664) (lf 4630585349)) (node (lf 128104447385737) (lf 123151745187875) (lf 8560145030894435418160) (lf 128104447385737)) (node (lf 97926681115943859833552900) (lf 86864908615710) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 954863182198292534) (lf 1990887) (lf 1990887))) (node (node (lf 1187979) (lf 3359031) (lf 1071946878649925652) (lf 1187979)) (node (lf 131404458746027) (lf 711647909854298128) (lf 9445795919713545322558) (lf 131404458746027)) (node (lf 15772262603) (lf 8265096195010743402526) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1117004865827602496) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074131) (lf 3539297) (lf 8560054952304818077732) (lf 46730922074131)) (node (lf 11363446580124630417428) (lf 900799095143661584) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6510223377) (lf 1008901980485435436) (lf 6510223377) (lf 6510223377)) (node (lf 13577380159482652917808) (lf 129756532932628) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 29140078338053) (lf 927820693310562320) (lf 9445525690541763067942) (lf 29140078338053)) (node (lf 1116994424628641944) (lf 7822203197156533583896) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510288921) (lf 900815587818029102) (lf 6510288921) (lf 6510288921)) (node (lf 136904835801273) (lf 950360688390766642) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10134560903) (lf 3293461) (lf 8707718961494147710984) (lf 10134560903)) (node (lf 90068884532267570048622626) (lf 139651063988282) (lf 8781713125362212110384) (lf 90068884532267570048622626)) (node (lf 5302181895) (lf 7822203200455068467230) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 7822338321638029361206) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365067) (lf 3375425) (lf 828759092217905172) (lf 87420906365067)) (node (lf 3288719405) (lf 9150341744470226436112) (lf 9445831958406169002064) (lf 3288719405)) (node (lf 13758980293) (lf 1116985074618040360) (lf 13758980293) (lf 13758980293)) (node (lf 7315693645) (lf 7822347338732888768584) (lf 7315693645) (lf 7315693645))) (node (node (lf 12282159251) (lf 3375473) (lf 7010564478907416199204) (lf 12282159251)) (node (lf 101717107957911) (lf 9150503874056812068880) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229187940496) (lf 1008906378532012076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724918087124272316468) (lf 1004417077119418404) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88859811120685952419553314) (lf 900827138058944536) (lf 9445525692740786323498) (lf 88859811120685952419553314)) (node (lf 35738356211743) (lf 8264961083723387158552) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 9150593962542034059310) (lf 761931) (lf 761931)) (node (lf 17249034477) (lf 1099000918584492112) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 738668406630416398) (lf 79791760605864921497911300)) (node (lf 26941189349415) (lf 1008918479804039244) (lf 9002947954557074407474) (lf 26941189349415)) (node (lf 57730333745221) (lf 8264961087021922041886) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 123151745286202) (lf 7986798631) (lf 7986798631))) (node (node (lf 7600842263877932630150) (lf 3457353) (lf 936849882931986452) (lf 7600842263877932630150)) (node (lf 91880723694654925561987088) (lf 783705503892357136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858300559) (lf 1008898681950650408) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 9371954907919625748556) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118759605084310) (lf 3506553) (lf 8707718976887310499876) (lf 118759605084310)) (node (lf 9076653868811560468630) (lf 7379409281792660979736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134154714497220) (lf 139646432968748) (lf 134154714497220) (lf 134154714497220)) (node (lf 16712130803) (lf 950356289807319082) (lf 16712130803) (lf 16712130803))) (node (node (lf 22542605918217) (lf 900827138461597726) (lf 7674701312056231444522) (lf 22542605918217)) (node (lf 96114251527134608856825886) (lf 1116976278525181976) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510321741) (lf 136347495383092) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985975) (lf 738665108095533064) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 1204357) (lf 8657838145) (lf 6494001586253917896712) (lf 1204357)) (node (lf 128104447402149) (lf 900827139535339566) (lf 7674647272159237783600) (lf 128104447402149)) (node (lf 11806492703664705568816) (lf 9371954879332323426328) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 876645) (lf 954876376337989684) (lf 876645) (lf 876645))) (node (node (lf 7379454317793297612932) (lf 3522863) (lf 8707691943194918322190) (lf 7379454317793297612932)) (node (lf 97318524510351) (lf 7379382255796850196496) (lf 9445795916415010439224) (lf 97318524510351)) (node (lf 8560262142083443769540) (lf 7822320294045380313118) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 1117015860944044090) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114910844559503) (lf 3490135) (lf 6789149506826970382372) (lf 114910844559503)) (node (lf 16241811602) (lf 7822239221555506102288) (lf 16241811602) (lf 16241811602)) (node (lf 6510223439) (lf 9371900844932887904296) (lf 6510223439) (lf 6510223439)) (node (lf 7315726385) (lf 950352989393338382) (lf 7315726385) (lf 7315726385))) (node (node (lf 6509764625) (lf 783705504496336912) (lf 9445795905419894161444) (lf 6509764625)) (node (lf 66524279021593) (lf 900803493190008856) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826967) (lf 1144050653250650156) (lf 1826967) (lf 1826967)) (node (lf 113643749955257345633878072) (lf 950363986791481392) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1122437) (lf 3514795) (lf 9445525674049088651272) (lf 1122437)) (node (lf 128105521160329) (lf 107214598045750) (lf 7674728336952530599984) (lf 128105521160329)) (node (lf 125908377247941) (lf 900806791724892190) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 900819985864589366) (lf 1990851) (lf 1990851))) (node (node (lf 1679493) (lf 3506487) (lf 1062940778772611092) (lf 1679493)) (node (lf 131403384938639) (lf 7600770206279531741200) (lf 8707800059272789360708) (lf 131403384938639)) (node (lf 8634004080183119200394) (lf 9371954882630858309662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 1117005965339246656) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182836929063844724740) (lf 3309923) (lf 9445498667844487168036) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 1008885487811166224) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573321) (lf 4295393324) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 140751649374228) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274378863047984037892) (lf 1116971880478695440) (lf 8707718977986822127654) (lf 88255274378863047984037892)) (node (lf 67624193450027) (lf 83566776451096) (lf 67624193450027) (lf 67624193450027)) (node (lf 15101272277) (lf 918829986595995694) (lf 15101272277) (lf 15101272277)) (node (lf 9187586568371679461560) (lf 1098994319501459506) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13355835527) (lf 3473689) (lf 9445615746041636225032) (lf 13355835527)) (node (lf 15704899755) (lf 116561319460928) (lf 7010591508201761865778) (lf 15704899755)) (node (lf 13490512007) (lf 819741997224329246) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 7822347328837284118582) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 3506497) (lf 1062946276330831892) (lf 96216999387271)) (node (lf 4362477615) (lf 819734300642869264) (lf 9445804950002544263272) (lf 4362477615)) (node (lf 15906513101) (lf 92363272126504) (lf 15906513101) (lf 15906513101)) (node (lf 15906676941) (lf 9150539933640156676168) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 3482023) (lf 8781451909986754379812) (lf 1253401)) (node (lf 135802505339063) (lf 8265096187314162008080) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728707) (lf 109955995090988) (lf 1728707) (lf 1728707)) (node (lf 16712114419) (lf 1062939679261450276) (lf 16712114419) (lf 16712114419))) (node (node (lf 100617059377319) (lf 1008889885857439768) (lf 8707664936990316838954) (lf 100617059377319)) (node (lf 69823350956063) (lf 900803493190123544) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 900819985864507444) (lf 1007699) (lf 1007699)) (node (lf 17248985325) (lf 1071984268823871592) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 84122371432583) (lf 3227943) (lf 6125057700878335901710) (lf 84122371432583)) (node (lf 34637904994343) (lf 1008919579315667022) (lf 9445831941913494585394) (lf 34637904994343)) (node (lf 99135164195684672269221896) (lf 900806791725006878) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 927851479636181050) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 3457357) (lf 936853181466918932) (lf 1187857)) (node (lf 11879694480) (lf 8264925050528321617936) (lf 11879694480) (lf 11879694480)) (node (lf 113813078204559) (lf 954855485616947240) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696983726) (lf 9150593980134220103758) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3959676955) (lf 3416479) (lf 8560172045895129923620) (lf 3959676955)) (node (lf 31339772813337) (lf 8264852997332330070040) (lf 31339772813337) (lf 31339772813337)) (node (lf 729111) (lf 1008916274136809516) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 950360687853895722) (lf 17114783987) (lf 17114783987))) (node (node (lf 57727649128487) (lf 1008913529518686238) (lf 7674728333653995716650) (lf 57727649128487)) (node (lf 140200551833759) (lf 7822320290746845429784) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 113254932676660) (lf 1040479) (lf 1040479)) (node (lf 140204310388927) (lf 936823494652624904) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 90117) (lf 9408965512754617893054) (lf 6272631650169745866760) (lf 90117)) (node (lf 26940786647049) (lf 1008913530189774888) (lf 8707800044979138199594) (lf 26940786647049)) (node (lf 139650795946142) (lf 7822338305145354944536) (lf 139650795946142) (lf 139650795946142)) (node (lf 1826975) (lf 918844280247222324) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432581) (lf 3162411) (lf 9445471634152094990350) (lf 84122371432581)) (node (lf 25841409253391) (lf 1144030866671910996) (lf 9445588750832151019576) (lf 25841409253391)) (node (lf 128107132035271) (lf 1116979577060016158) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 927853678659469370) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957263) (lf 3440975) (lf 1062957271447273492) (lf 5435957263)) (node (lf 63225878454323) (lf 79169132593168) (lf 63225878454323) (lf 63225878454323)) (node (lf 8781650092566125297806) (lf 7822320299542938452008) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8657952877) (lf 9372063005305799114848) (lf 8657952877) (lf 8657952877))) (node (node (lf 122056462221454) (lf 3473791) (lf 8560226089090658467876) (lf 122056462221454)) (node (lf 66524279136297) (lf 6715371531134182948888) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038938879508502) (lf 1008918473160097836) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9372063017957968363702) (lf 950373881993625642) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1204363) (lf 141304291852512) (lf 6789167505832317108232) (lf 1204363)) (node (lf 128105521160359) (lf 13086703668) (lf 7674674293757002055728) (lf 128105521160359)) (node (lf 1614019) (lf 756691603112132638) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 1117009263874179124) (lf 876611) (lf 876611))) (node (node (lf 5033517067) (lf 3195187) (lf 765702099425329172) (lf 5033517067)) (node (lf 105015240155279) (lf 9150269686876188377104) (lf 8560226103384309628990) (lf 105015240155279)) (node (lf 8560262142083443753096) (lf 8265060166213724373022) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020816129425608) (lf 954873077803057216) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 936845489248256136) (lf 3318163) (lf 9445480653445977653284) (lf 936845489248256136)) (node (lf 29140480991253) (lf 900799095143612432) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 819750793317302316) (lf 44535388905489) (lf 44535388905489)) (node (lf 8657903665) (lf 116009885581332) (lf 8657903665) (lf 8657903665))) (node (node (lf 352291) (lf 878301992559493136) (lf 9002776811174164250662) (lf 352291)) (node (lf 136901614297257) (lf 1116976278525018136) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 954858784151732270) (lf 1777753) (lf 1777753)) (node (lf 141303956283625) (lf 1062965522348212272) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 7010591485112017682440) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 13086752826) (lf 8781587024572645507120) (lf 8560118009301034123400)) (node (lf 8412670170696942895236) (lf 1116979577059901470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1116992771199598646) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603766799) (lf 3359035) (lf 936842186350477332) (lf 25840603766799)) (node (lf 8781505959783715651726) (lf 756683905188560912) (lf 9445804930211334963268) (lf 8781505959783715651726)) (node (lf 12249052440094493458500) (lf 92362869407784) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943819) (lf 1117015860944044096) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691241495) (lf 3342697) (lf 7674638258362913259556) (lf 3691241495)) (node (lf 93694038668630720082395158) (lf 7822320286348798918672) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556881) (lf 136347495333932) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007157) (lf 950356289404665892) (lf 2007157) (lf 2007157))) (node (node (lf 125355601207428) (lf 83565836787736) (lf 6567833617236861780010) (lf 125355601207428)) (node (lf 11585104751532957843482) (lf 954846689523826712) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711950553) (lf 1144009971319963694) (lf 16711950553) (lf 16711950553)) (node (lf 8255266875) (lf 1044936275599712312) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 40133852209157) (lf 3473695) (lf 9445669789237164769288) (lf 40133852209157)) (node (lf 59926672416811) (lf 927851487487967304) (lf 9445561725935851864114) (lf 59926672416811)) (node (lf 1646665) (lf 927828389891833886) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 9150593966940080570422) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 3260741) (lf 855781789896425492) (lf 96217938911371)) (node (lf 35737416605713) (lf 927820693310373904) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028197523471) (lf 1008898681950601256) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523735119) (lf 7822347340931912024140) (lf 8523735119) (lf 8523735119))) (node (node (lf 31337759285257) (lf 3309941) (lf 8560118002699601379364) (lf 31337759285257)) (node (lf 100617327796375) (lf 9372062961325334003728) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 139646432919596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004498644) (lf 1153044111160246308) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1035927981531660455) (lf 878294296917508126) (lf 7231952432688632627242) (lf 1035927981531660455)) (node (lf 69823216705583) (lf 1116976278525132824) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827019) (lf 1116992771199516724) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 1153051261945249900) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155655) (lf 70927023808577) (lf 7010501413119470108680) (lf 155655)) (node (lf 57727112224777) (lf 4496818220) (lf 8781695107665167712298) (lf 57727112224777)) (node (lf 70922862583865) (lf 7822347312344609701912) (lf 70922862583865) (lf 70922862583865)) (node (lf 141302345441489) (lf 1117002666804314164) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 92919001391241) (lf 3375405) (lf 8781415869095107444750) (lf 92919001391241)) (node (lf 34637770711055) (lf 5829855753602429288464) (lf 8707800052675719594040) (lf 34637770711055)) (node (lf 114912455598217) (lf 927828389891932190) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032805) (lf 1144026463994478650) (lf 8121032805) (lf 8121032805))) (node (node (lf 5436219409) (lf 3375445) (lf 1062977062656868372) (lf 5436219409)) (node (lf 92487031319406406334308386) (lf 954842291477315600) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523156041) (lf 7822338313941447966760) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449944145) (lf 950352988990685192) (lf 7449944145) (lf 7449944145))) (node (node (lf 2080579601) (lf 684626312694005776) (lf 9445669804630327558180) (lf 2080579601)) (node (lf 66524816023605) (lf 8264898033328603856920) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023641) (lf 1008919572671741996) (lf 2023641) (lf 2023641)) (node (lf 66528306077753) (lf 1062972119015325738) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1089541) (lf 3252619) (lf 9002776794681489833992) (lf 1089541)) (node (lf 128104984289445) (lf 109955995041827) (lf 9002839867066505691184) (lf 128104984289445)) (node (lf 46734412161093) (lf 9150341752166807830558) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1144050653250650164) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3424565) (lf 855774093314916372) (lf 11476787339)) (node (lf 96218744414351) (lf 6420178585559972954128) (lf 9445777905315035807806) (lf 96218744414351)) (node (lf 5167996939) (lf 8265069173412979130398) (lf 5167996939) (lf 5167996939)) (node (lf 1117020816129196200) (lf 927853678659469376) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 82814444134824463330082835) (lf 3473761) (lf 7010528450110397169700) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 1008885487811117072) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 918829986595848236) (lf 6510223433) (lf 6510223433)) (node (lf 13577380159482921549872) (lf 122607894986772) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 24741763391493) (lf 107212047908880) (lf 7674638259462424887334) (lf 24741763391493)) (node (lf 136351858475176) (lf 783709902341521432) (lf 136351858475176) (lf 136351858475176)) (node (lf 5973385241) (lf 819750793585803310) (lf 5973385241) (lf 5973385241)) (node (lf 141303956185305) (lf 1099000916437008432) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 2617368583) (lf 3358995) (lf 9002839845076273135624) (lf 2617368583)) (node (lf 58827831877675) (lf 116561319460922) (lf 8781695110963702595632) (lf 58827831877675)) (node (lf 6912811079) (lf 783713200876404766) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 8265042165009354391606) (lf 7315693605) (lf 7315693605))) (node (node (lf 81604190059559036492267526) (lf 3522875) (lf 1098971775351734292) (lf 81604190059559036492267526)) (node (lf 26941189365801) (lf 7379454313390888255504) (lf 8781713142954398154832) (lf 26941189365801)) (node (lf 130306155323595) (lf 927833887449907240) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 7822338331533634011208) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893319) (lf 3244397) (lf 9002803831672416895012) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 7600977371862391160848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 941365585509941392) (lf 900819985864507436) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528306044981) (lf 950360687451242532) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 30239724216359) (lf 878301993096364056) (lf 8707655929791062081578) (lf 30239724216359)) (node (lf 35738356244511) (lf 819738699360550936) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711884953) (lf 8265069182209072152622) (lf 16711884953) (lf 16711884953)) (node (lf 17114816755) (lf 1062972120357503038) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40134926082057) (lf 3195173) (lf 9003074032256896827400) (lf 40134926082057)) (node (lf 11068532859376786292772) (lf 1144024269602144328) (lf 9445588747533616136242) (lf 11068532859376786292772)) (node (lf 57729259986953) (lf 1144001175226843166) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 112155286831162) (lf 7449944167) (lf 7449944167))) (node (node (lf 113811198828687) (lf 3375433) (lf 1098976173398310932) (lf 113811198828687)) (node (lf 4362477609) (lf 1143993478645383184) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929432590) (lf 8264961092519480180776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110621361574202983892762670) (lf 9150539935839179931724) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 119309428007049) (lf 3424633) (lf 7231979450987862016036) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 711652307498156056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070630109380) (lf 116553870213164) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986896951) (lf 1004399485067329574) (lf 7986896951) (lf 7986896951))) (node (node (lf 1384489) (lf 878301993499017246) (lf 8781478934883053535274) (lf 1384489)) (node (lf 69823216672799) (lf 927825091357048856) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 112155286782004) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186097745982) (lf 6051171642093026263048) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034785) (lf 8781388844198808289288) (lf 77978150488493595035746308)) (node (lf 89464347826477860678582280) (lf 123158389325868) (lf 9445831937515448074282) (lf 89464347826477860678582280)) (node (lf 4362543153) (lf 9150539907251877609496) (lf 4362543153) (lf 4362543153)) (node (lf 140752589668560) (lf 1008918473160097844) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 6198790635083801870468) (lf 3408175) (lf 9445525677347623534606) (lf 6198790635083801870468)) (node (lf 91277957943850287122137102) (lf 6715299469142098378768) (lf 9003056044246666379320) (lf 91277957943850287122137102)) (node (lf 128107668971721) (lf 1144001175226941470) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047028777) (lf 1008922871206674490) (lf 7047028777) (lf 7047028777))) (node (node (lf 14026940559) (lf 3539285) (lf 1153051255569743892) (lf 14026940559)) (node (lf 12215279762) (lf 819734300911386640) (lf 12215279762) (lf 12215279762)) (node (lf 53331750412361) (lf 9150512894450206359592) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449747505) (lf 936823495659749384) (lf 7449747505) (lf 7449747505))) (node (node (lf 6509813777) (lf 756683906732064784) (lf 9445777891021384646692) (lf 6509813777)) (node (lf 35737953443865) (lf 819738698689380376) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728663) (lf 1144030862041055276) (lf 1728663) (lf 1728663)) (node (lf 113643749955258445950812216) (lf 1153044111562899498) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 8560081958509419560968) (lf 2483200005)) (node (lf 101716705222793) (lf 123151745310772) (lf 8707718983484380266544) (lf 101716705222793)) (node (lf 117111747322053) (lf 819741997224263710) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1008906378532044854) (lf 1892547) (lf 1892547))) (node (node (lf 1679499) (lf 3408183) (lf 1098968476816801812) (lf 1679499)) (node (lf 131403384971407) (lf 711647910256951312) (lf 9445804926912800079934) (lf 131403384971407)) (node (lf 13758980235) (lf 9150539910550412492830) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 1144026463994478656) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801122323) (lf 3162467) (lf 8707628904894762926116) (lf 46732801122323)) (node (lf 11363716797751741530132) (lf 918813493921579024) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 114912858317001) (lf 1116988373152940076) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577380158383141290032) (lf 129757338238996) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 55528894341157) (lf 927848735286345744) (lf 7674674288259443916838) (lf 55528894341157)) (node (lf 136351858360472) (lf 8264925054926368129048) (lf 136351858360472) (lf 136351858360472)) (node (lf 8120901705) (lf 1008901980485533742) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 950363986925699122) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 7674728314962298044424) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 109964249595968) (lf 9003074054247129382960) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 8264925058224903012382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 8265060179407863906358) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387275) (lf 3408193) (lf 855780690384781332) (lf 96216999387275)) (node (lf 35737416622121) (lf 9371702673355143708688) (lf 8781713156148537688168) (lf 35737416622121)) (node (lf 15906480331) (lf 1144006672784916520) (lf 15906480331) (lf 15906480331)) (node (lf 7315497005) (lf 8265069196502723313736) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671546503) (lf 3408241) (lf 7231925407792333471780) (lf 10671546503)) (node (lf 135802102669491) (lf 9371864802941729341456) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 1116992771199516716) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 1044957720103157796) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88859811084653856798556166) (lf 918841536568459288) (lf 6789203553321033809962) (lf 88859811084653856798556166)) (node (lf 69823350956087) (lf 9150404799263056248856) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 9371954891426951331886) (lf 1007709) (lf 1007709)) (node (lf 2105595) (lf 1153044114113036368) (lf 2105595) (lf 2105595)))) (node (node (node (lf 79791760605869319544422404) (lf 3326245) (lf 765690004797292558) (lf 79791760605869319544422404)) (node (lf 34637904994347) (lf 1117004870861127756) (lf 8707908135768241799218) (lf 34637904994347)) (node (lf 57729259970569) (lf 9150404802561591132190) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 136347495432250) (lf 6912794663) (lf 6912794663))) (node (node (lf 7600842271574581174410) (lf 3375437) (lf 1062950674377408532) (lf 7600842271574581174410)) (node (lf 97318524493969) (lf 783705504295010320) (lf 97318524493969) (lf 97318524493969)) (node (lf 131405666967751) (lf 900812289283194920) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452463) (lf 9372062994310682837068) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972878684850667656) (lf 3539321) (lf 9002866882067200196644) (lf 972878684850667656)) (node (lf 1515577) (lf 7526983234382605828120) (lf 1515577) (lf 1515577)) (node (lf 778329) (lf 918844280247222316) (lf 778329) (lf 778329)) (node (lf 17114800375) (lf 1004399485335765034) (lf 17114800375) (lf 17114800375))) (node (node (lf 57727112241189) (lf 918841536971112478) (lf 8707718980185845383210) (lf 57727112241189)) (node (lf 96114251527134608588390430) (lf 1143997876692058136) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241820749) (lf 139646432919604) (lf 6241820749) (lf 6241820749)) (node (lf 141304358985967) (lf 765686706262409224) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1597573) (lf 17249067257) (lf 7674593206973476683784) (lf 1597573)) (node (lf 101716705222823) (lf 918841538044854318) (lf 8707664940288851722288) (lf 101716705222823)) (node (lf 1597507) (lf 9372062965723380514840) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 1008919572671742004) (lf 942181) (lf 942181))) (node (node (lf 7379454317793767399558) (lf 3178801) (lf 8560226076996030562318) (lf 7379454317793767399558)) (node (lf 131403519221931) (lf 7526956208386795044880) (lf 9445804923614265196600) (lf 131403519221931)) (node (lf 7969930299079227113608) (lf 8265042151815214858270) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 1144037459110920250) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11879456905) (lf 3539287) (lf 7674593222366639472676) (lf 11879456905)) (node (lf 133053122240658) (lf 8264961079325340647440) (lf 133053122240658) (lf 133053122240658)) (node (lf 53331750412305) (lf 9150593959243499175976) (lf 53331750412305) (lf 53331750412305)) (node (lf 8657936465) (lf 1004396184921784334) (lf 8657936465) (lf 8657936465))) (node (node (lf 6510092313) (lf 878297594512916496) (lf 9003083054849314373668) (lf 6510092313)) (node (lf 94298575369917379513745432) (lf 918817891967926296) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023623) (lf 95661807009838) (lf 2023623) (lf 2023623)) (node (lf 136905775554793) (lf 1004407182319927344) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 6789203534629336137736) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 927848737836482614) (lf 8707746005082144538672) (lf 6789194545579406164104)) (node (lf 117111747289221) (lf 918821190502809630) (lf 117111747289221) (lf 117111747289221)) (node (lf 1089999768121016514) (lf 918834384642506806) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 112159850840196) (lf 3522871) (lf 792726996127137812) (lf 112159850840196)) (node (lf 131404458745999) (lf 7822131135164449013776) (lf 9445669822222513602628) (lf 131404458745999)) (node (lf 1679437) (lf 9372062969021915398174) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 1144027563506122816) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981059645083369476) (lf 3342691) (lf 6567833613938326896676) (lf 10182981059645083369476)) (node (lf 34638441930791) (lf 1116971880478670864) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858284177) (lf 109955995041836) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662515) (lf 140752454680596) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414891845003001860) (lf 1116999919636250640) (lf 7674728331454972461094) (lf 88255274414891845003001860)) (node (lf 32439015923739) (lf 83567179104280) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 927837185984954414) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 1153037515030003762) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 11208417415) (lf 3490073) (lf 8560226073697495678984) (lf 11208417415)) (node (lf 128654538793098) (lf 123158389325888) (lf 7674674294856513683506) (lf 128654538793098)) (node (lf 15503843527) (lf 86865311334430) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 8265069186607118663734) (lf 16443613413) (lf 16443613413))) (node (node (lf 113809185431687) (lf 3522881) (lf 1071953475719790612) (lf 113809185431687)) (node (lf 3288719377) (lf 79168729874448) (lf 9445831971600308535400) (lf 3288719377)) (node (lf 15906480325) (lf 900812289283096616) (lf 15906480325) (lf 15906480325)) (node (lf 130307833233612) (lf 9371900862525073948744) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1677910025) (lf 3506545) (lf 9002812838871671652388) (lf 1677910025)) (node (lf 101717107859607) (lf 9150539902853831098384) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990867) (lf 112155286781996) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 1062972118612672548) (lf 16443662549) (lf 16443662549))) (node (node (lf 100616656707719) (lf 1008889885857701912) (lf 8781451913285289263146) (lf 100616656707719)) (node (lf 34638576148527) (lf 918817891968040984) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007691) (lf 918834384642424884) (lf 1007691) (lf 1007691)) (node (lf 2105589) (lf 1071986467847127148) (lf 2105589) (lf 2105589)))) (node (node (node (lf 92918464454791) (lf 3260711) (lf 7010501416418004992014) (lf 92918464454791)) (node (lf 26941189316623) (lf 1117005970372755534) (lf 7674701319752812838968) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 918821190502924318) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 954873077803057210) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973577) (lf 3490125) (lf 1044939574134423572) (lf 1140973577)) (node (lf 97318457376912) (lf 9150368766067990708240) (lf 97318457376912) (lf 97318457376912)) (node (lf 131405532717199) (lf 1008898681950699560) (lf 131405532717199) (lf 131405532717199)) (node (lf 1076488969238724782) (lf 9372062995410194464846) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302559) (lf 3359103) (lf 8707745998485074772004) (lf 1302559)) (node (lf 66524279136309) (lf 9150296712871999160344) (lf 66524279136309) (lf 66524279136309)) (node (lf 778263) (lf 1117002666804314156) (lf 778263) (lf 778263)) (node (lf 16577880247) (lf 828755796300333098) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338833174537) (lf 1116999920575774750) (lf 8560172049193664806954) (lf 31338833174537)) (node (lf 140200551768223) (lf 8265042148516679974936) (lf 140200551768223) (lf 140200551768223)) (node (lf 778271) (lf 116553870213172) (lf 778271) (lf 778271)) (node (lf 9445881521099734106334) (lf 1062924286098046984) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 6493992579054663139336) (lf 155653)) (node (lf 57727649128485) (lf 1116999921246863400) (lf 8781587021274110623786) (lf 57727649128485)) (node (lf 1144019320927797406) (lf 8265060162915189489688) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843297) (lf 927851479636181044) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454789) (lf 3195179) (lf 6272640660667535507470) (lf 92918464454789)) (node (lf 61026049810471) (lf 1117015865977405536) (lf 8707746009480191049784) (lf 61026049810471)) (node (lf 114912455614601) (lf 1144001175226892318) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 954875276826345530) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473609) (lf 3457359) (lf 1062963868517138452) (lf 3288473609)) (node (lf 32439284424723) (lf 900799095143563280) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125265038) (lf 8265042157312772997160) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976913) (lf 116009886015530) (lf 7449976913) (lf 7449976913))) (node (node (lf 122058542669974) (lf 3506559) (lf 8707800041680603316260) (lf 122058542669974)) (node (lf 66524279136281) (lf 756688304577249304) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777875) (lf 1117004865827602476) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 1044928579018317866) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 3162371) (lf 7231889363602151653384) (lf 1597579)) (node (lf 128104447402121) (lf 4295393315) (lf 8560118009296671146032) (lf 128104447402121)) (node (lf 1630403) (lf 7379454321087469649950) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1144030862041055284) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171595) (lf 3227955) (lf 792723697592205332) (lf 1171595)) (node (lf 131404458762415) (lf 9371630615761105649680) (lf 8707800055974254477374) (lf 131404458762415)) (node (lf 1663051) (lf 9150503881753393463326) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 1008916274136809536) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1204243) (lf 3375457) (lf 6494019616045590200356) (lf 1204243)) (node (lf 64324987412517) (lf 918813493921529872) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 95661404307500) (lf 6510223437) (lf 6510223437)) (node (lf 7047094321) (lf 116010288283668) (lf 7047094321) (lf 7047094321))) (node (node (lf 417827) (lf 79169333968912) (lf 9445498668943998795814) (lf 417827)) (node (lf 136901614297241) (lf 1143997876691894296) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288981) (lf 1008901980485484590) (lf 6510288981) (lf 6510288981)) (node (lf 136905641238745) (lf 1062972119417978928) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1105927) (lf 3162383) (lf 7674674271766769500168) (lf 1105927)) (node (lf 8560118009301034107016) (lf 109964249595962) (lf 9002947953457562779696) (lf 8560118009301034107016)) (node (lf 8412670172895966150788) (lf 1144001175226777630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 1144014369366474806) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789811215) (lf 3391803) (lf 1044928579017981972) (lf 43432789811215)) (node (lf 8781505959783715618958) (lf 756683905725431824) (lf 8707908152260916215888) (lf 8781505959783715618958)) (node (lf 12249124497688531386436) (lf 92363272060968) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943787) (lf 1144037459110920256) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691175943) (lf 3457387) (lf 8560081973902582349860) (lf 3691175943)) (node (lf 93696104730989123407855654) (lf 8265042144118633463824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085524113) (lf 139646432870444) (lf 123709085524113) (lf 123709085524113)) (node (lf 66528306159701) (lf 1004399484933111844) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 125355601207428) (lf 83567380365336) (lf 6789194546121779052586) (lf 125355601207428)) (node (lf 1564735) (lf 1008889885857579032) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 7822338317239982850094) (lf 15101272217) (lf 15101272217)) (node (lf 2089211) (lf 1098994319904112696) (lf 2089211) (lf 2089211)))) (node (node (node (lf 22541666230281) (lf 3490079) (lf 8707908112678497615880) (lf 22541666230281)) (node (lf 59926403964965) (lf 954873085252239432) (lf 8560145031993947045938) (lf 59926403964965)) (node (lf 44535120453701) (lf 954849988058710046) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 9371954895824997842998) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 3293509) (lf 882803388063301652) (lf 113810124955787)) (node (lf 4362477613) (lf 954842291477250064) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465414) (lf 1116985074618105896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 8265069198701746569292) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410057) (lf 3252619) (lf 8707691955289546227748) (lf 3825410057)) (node (lf 135801968418983) (lf 6198817661073102192664) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 109955995140140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 950352991003951142) (lf 2023543) (lf 2023543))) (node (node (lf 1035923583082487942) (lf 107212987269150) (lf 7674674290458467172394) (lf 1035923583082487942)) (node (lf 69823216705567) (lf 1143997876692008984) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 1144014369366392884) (lf 2056415) (lf 2056415)) (node (lf 70927023726655) (lf 1153052361456877678) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 155659) (lf 8658083937) (lf 7674584199774221926408) (lf 155659)) (node (lf 57728186064937) (lf 13086752812) (lf 9003056036550084984874) (lf 57728186064937)) (node (lf 4362592305) (lf 8265069170114444247064) (lf 4362592305) (lf 4362592305)) (node (lf 1153045214564909264) (lf 1144024264971190324) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110511187435657) (lf 3391789) (lf 9445498655749859262478) (lf 110511187435657)) (node (lf 61027123585063) (lf 684626311150501904) (lf 9002947957855609290808) (lf 61027123585063)) (node (lf 128107668906181) (lf 954849988058808350) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 954876376337989690) (lf 7047258185) (lf 7047258185))) (node (node (lf 10035389090457605750792) (lf 3391829) (lf 1153049056546455572) (lf 10035389090457605750792)) (node (lf 92487031301390908245950482) (lf 1008885487811067920) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 8265060171711282511912) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944113) (lf 1004399483054063624) (lf 7449944113) (lf 7449944113))) (node (node (lf 4362330137) (lf 878285499884830736) (lf 8707908128071660404772) (lf 4362330137)) (node (lf 31339638497305) (lf 9150341748868272947224) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777815) (lf 1117005965339246636) (lf 1777815) (lf 1777815)) (node (lf 70926621024313) (lf 1071972721200316458) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 9445498652451324379144) (lf 1409359877)) (node (lf 101716168319113) (lf 109955995164724) (lf 9445561724836340236336) (lf 101716168319113)) (node (lf 97926681079912863791333380) (lf 9371702681051725103134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 100059853570102) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3506485) (lf 936838887815544852) (lf 13624270987)) (node (lf 131403384971431) (lf 711647909451644944) (lf 8781713133058793504830) (lf 131403384971431)) (node (lf 7181295691) (lf 9150512888952648220702) (lf 7181295691) (lf 7181295691)) (node (lf 1117020815994978472) (lf 954875276826345536) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 12013723795) (lf 3490145) (lf 7231889378995314442276) (lf 12013723795)) (node (lf 64325255864341) (lf 1116971880478621712) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 927837185984806956) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577299093589848621104) (lf 116011227922452) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 55528357437477) (lf 900827137522073616) (lf 8560081975002093977638) (lf 55528357437477)) (node (lf 136351858475160) (lf 7379481339386699038744) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510288969) (lf 819750793988456494) (lf 6510288969) (lf 6510288969)) (node (lf 141303956185273) (lf 1153037514895786032) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4765048839) (lf 3178773) (lf 9445561702846107680776) (lf 4765048839)) (node (lf 58827831894059) (lf 123158389325882) (lf 9003056039848619868208) (lf 58827831894059)) (node (lf 4899528711) (lf 7379481342685233922078) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 9150485880549023481910) (lf 7852564549) (lf 7852564549))) (node (node (lf 81605370651179753903570950) (lf 3162431) (lf 1153014971685486612) (lf 81605370651179753903570950)) (node (lf 35737416622125) (lf 7822176171160722800656) (lf 9003074071839315427408) (lf 35737416622125)) (node (lf 14027432139) (lf 954855485616783400) (lf 14027432139) (lf 14027432139)) (node (lf 1941613) (lf 8265060189303468556360) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 3162479) (lf 9445525689442251440164) (lf 12282175639)) (node (lf 105015777091763) (lf 7822338300747308433424) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322190992) (lf 918834384642424876) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 66528305913909) (lf 1004403882979688484) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30239724199943) (lf 107212584730648) (lf 8781442906086034505770) (lf 30239724199943)) (node (lf 69823350956091) (lf 7379517368183718068248) (lf 69823350956091) (lf 69823350956091)) (node (lf 9150593986187708924056) (lf 9150512897748741242926) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17114816747) (lf 1153044112905076798) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 9445804897225986129928) (lf 79790579942186610048679940)) (node (lf 1351139265060642852) (lf 927853686511222860) (lf 8707746006181656166450) (lf 1351139265060642852)) (node (lf 57729796874309) (lf 819741997492781086) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 113254932676666) (lf 7047274535) (lf 7047274535))) (node (node (lf 6420178585566483398790) (lf 3408201) (lf 1153019369732063252) (lf 6420178585566483398790)) (node (lf 3288670225) (lf 783705503489703952) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644899552838074382) (lf 9150404808059149271080) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485263) (lf 9371900864724097204300) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 101165338640520) (lf 3449251) (lf 7674701308757696561188) (lf 101165338640520)) (node (lf 9076626847213796245654) (lf 711652307900809240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118761551708356) (lf 123151745286188) (lf 118761551708356) (lf 118761551708356)) (node (lf 8523800631) (lf 1004407181648838694) (lf 8523800631) (lf 8523800631))) (node (node (lf 26940786663461) (lf 107212987383838) (lf 9002839863767970807850) (lf 26940786663461)) (node (lf 69823216607263) (lf 954846689523925016) (lf 69823216607263) (lf 69823216607263)) (node (lf 137453853360330) (lf 113254932627508) (lf 137453853360330) (lf 137453853360330)) (node (lf 115457138711701987074490430) (lf 6789041405042750504968) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1106053) (lf 8658034753) (lf 9002749773083725561864) (lf 1106053)) (node (lf 97318121824421) (lf 139651063988268) (lf 6789203556619568693296) (lf 97318121824421)) (node (lf 8657575993) (lf 9371900836136794882072) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564909264) (lf 1117004865827602484) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7379382255801213173892) (lf 3457327) (lf 9445534684546878291982) (lf 7379382255801213173892)) (node (lf 97318524510375) (lf 684626312090026000) (lf 9445777902016500924472) (lf 97318524510375)) (node (lf 128107132035209) (lf 7527172388865490616350) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 1117009263874179130) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316511015049) (lf 3359063) (lf 1153055653616320532) (lf 97316511015049)) (node (lf 16241836211) (lf 819734301314039824) (lf 16241836211) (lf 16241836211)) (node (lf 5436465225) (lf 8265096200508301541416) (lf 5436465225) (lf 5436465225)) (node (lf 8657936489) (lf 1004417075240370184) (lf 8657936489) (lf 8657936489))) (node (node (lf 6510092319) (lf 79167790276624) (lf 8781713118765142343716) (lf 6510092319)) (node (lf 66524816023593) (lf 83566776385560) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827015) (lf 1117015860944044076) (lf 1827015) (lf 1827015)) (node (lf 113643491687329514818043960) (lf 950357389721616432) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 8707655911099364409352) (lf 4630683653)) (node (lf 128105521225897) (lf 123158389325876) (lf 8781505959779352690736) (lf 128105521225897)) (node (lf 125908377215173) (lf 86865311268894) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 1116992771199549494) (lf 1990891) (lf 1990891))) (node (node (lf 1187973) (lf 3424567) (lf 1153011673150554132) (lf 1187973)) (node (lf 105015105872015) (lf 7379409277394614468624) (lf 9445831948510564352062) (lf 105015105872015)) (node (lf 15772278987) (lf 9371900839435329765406) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 954876376337989696) (lf 7449960491) (lf 7449960491))) (node (node (lf 46730922074117) (lf 3195235) (lf 8781415881189735350308) (lf 46730922074117)) (node (lf 1499191) (lf 927820693310537744) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 1144009971319816236) (lf 123709085573325) (lf 123709085573325)) (node (lf 1990771) (lf 130856044576788) (lf 1990771) (lf 1990771))) (node (node (lf 88253503491431971867082756) (lf 1008885487811190800) (lf 8560118003799113007142) (lf 88253503491431971867082756)) (node (lf 34638576115755) (lf 9150368770466037219352) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 1144009971319914542) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360888) (lf 1062965522482430002) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 8560172030501967134728) (lf 13355786375)) (node (lf 90068884532267569981440010) (lf 112163272884288) (lf 9445795912016963928112) (lf 90068884532267569981440010)) (node (lf 13893181639) (lf 9150368773764572102686) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 9150503894947532996662) (lf 16443580645) (lf 16443580645))) (node (node (lf 113809185431691) (lf 3440961) (lf 936845484885409812) (lf 113809185431691)) (node (lf 3288719401) (lf 783705503087034384) (lf 9003074085033454960744) (lf 3288719401)) (node (lf 130306155323589) (lf 783718697629237288) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 9371873840927309676616) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282224791) (lf 3441009) (lf 7674647265562168016932) (lf 12282224791)) (node (lf 105015777091751) (lf 7822347307946563190800) (lf 105015777091751) (lf 105015777091751)) (node (lf 696403) (lf 1144014369366392876) (lf 696403) (lf 696403)) (node (lf 13724904574675183108148) (lf 1062939679261351972) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88859811120682653817520134) (lf 927848735823216664) (lf 7674647268860702900266) (lf 88859811120682653817520134)) (node (lf 35738356146207) (lf 9371765728147973521432) (lf 35738356146207) (lf 35738356146207)) (node (lf 761883) (lf 100059450884148) (lf 761883) (lf 761883)) (node (lf 2056437) (lf 1062977069569114216) (lf 2056437) (lf 2056437)))) (node (node (node (lf 79791760605869320014209030) (lf 3162407) (lf 1062927584632930318) (lf 79791760605869320014209030)) (node (lf 26941189349391) (lf 1144026468625399884) (lf 9003074055346641010738) (lf 26941189349391)) (node (lf 57729796874249) (lf 9371765731446508404766) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 139646432968762) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600842271574581174406) (lf 3391821) (lf 1098979471933243412) (lf 7600842271574581174406)) (node (lf 97318457376912) (lf 7379481334988652527632) (lf 97318457376912) (lf 97318457376912)) (node (lf 131405666967695) (lf 918826688061112360) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773255855) (lf 9150539936938691559502) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972878684850667656) (lf 3187075) (lf 9445588739837034741796) (lf 972878684850667656)) (node (lf 35737953558581) (lf 7600770210677578252312) (lf 35737953558581) (lf 35737953558581)) (node (lf 729159) (lf 927851479636181036) (lf 729159) (lf 729159)) (node (lf 16712130791) (lf 950357389318963242) (lf 16712130791) (lf 16712130791))) (node (node (lf 31339370061863) (lf 927848736225869854) (lf 9002866885365735079978) (lf 31339370061863)) (node (lf 105015642808479) (lf 7527172385566955733016) (lf 105015642808479) (lf 105015642808479)) (node (lf 794719) (lf 109955995140148) (lf 794719) (lf 794719)) (node (lf 141304358985919) (lf 801715503818244104) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1138823) (lf 17249067233) (lf 8560036922513145774088) (lf 1138823)) (node (lf 97318121824393) (lf 954870335063883822) (lf 9002812845468741419056) (lf 97318121824393)) (node (lf 565315) (lf 756691601769955358) (lf 565315) (lf 565315)) (node (lf 876647) (lf 1117005965339246644) (lf 876647) (lf 876647))) (node (node (lf 7379454317793767399556) (lf 3211569) (lf 8707800029585975410702) (lf 7379454317793767399556)) (node (lf 105015240155303) (lf 7600743184681767469072) (lf 9445831945212029468728) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 9150485867354883948574) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 1144050653250650170) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14026940553) (lf 3359067) (lf 8560036937906308562980) (lf 14026940553)) (node (lf 31339638579237) (lf 9150404794865009737744) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 9371954888128416448552) (lf 5436465169) (lf 5436465169)) (node (lf 8657936433) (lf 1004407180038225934) (lf 8657936433) (lf 8657936433))) (node (node (lf 6510092305) (lf 79169333919760) (lf 9445804912619148918820) (lf 6510092305)) (node (lf 94300641436780481776877608) (lf 927825091356885016) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1630359) (lf 900815587817979950) (lf 1630359) (lf 1630359)) (node (lf 141303956300009) (lf 950373882396278832) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 7674647250169005228040) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 954870335600754742) (lf 9445615768031868780592) (lf 8560118009301034123428)) (node (lf 8412670172896167502018) (lf 927828389891768350) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 927841584031465526) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3178809) (lf 801734195516096532) (lf 1171471)) (node (lf 7010555477762724118670) (lf 8264852992934283558928) (lf 8707908145663846449220) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 783718697226567720) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1008922871206674496) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3211625) (lf 6789194542823244169252) (lf 1237015)) (node (lf 31339772698647) (lf 1143993478645547024) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085573265) (lf 112155286732844) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880243) (lf 1004393987374891044) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414894044026257412) (lf 1143993478645571600) (lf 8781695105466144456742) (lf 88255274414894044026257412)) (node (lf 11584834533905444192282) (lf 900803493190074392) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16711885013) (lf 954858784151830574) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 1153044112099770418) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 13356032135) (lf 3522841) (lf 8707800026287440527368) (lf 13356032135)) (node (lf 15704875146) (lf 136352529055808) (lf 8560118010396182773810) (lf 15704875146)) (node (lf 13893165191) (lf 86865713987614) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 9150512902146787754038) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 3547567) (lf 1098975073886666772) (lf 96217938927759)) (node (lf 35737416605737) (lf 79169132527632) (lf 9003083094431732973676) (lf 35737416605737)) (node (lf 1062963875027697860) (lf 918826688061014056) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 9150593976835685220424) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 3178869) (lf 9445534696641506197540) (lf 3825410071)) (node (lf 135802102669479) (lf 9371900831738748370960) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 113254932627500) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 1098994318561935396) (lf 16712114405) (lf 16712114405))) (node (node (lf 127005875314855) (lf 1008913529116033048) (lf 9002812842170206535722) (lf 127005875314855)) (node (lf 34638576148511) (lf 927825091356999704) (lf 34638576148511) (lf 34638576148511)) (node (lf 614427) (lf 927841584031383604) (lf 614427) (lf 614427)) (node (lf 2105581) (lf 1071986468652433516) (lf 2105581) (lf 2105581)))) (node (node (node (lf 92919001325703) (lf 3309863) (lf 7674584203072756809742) (lf 92919001325703)) (node (lf 61026184060967) (lf 1144027568137027662) (lf 8560145035292481929272) (lf 61026184060967)) (node (lf 99135754527527676485861384) (lf 927828389891883038) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 1008916274136809530) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 3539277) (lf 1062953972912341012) (lf 26939175854089)) (node (lf 11879645328) (lf 9371729694952907980816) (lf 11879645328) (lf 11879645328)) (node (lf 131405532684431) (lf 1116985074618204200) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696787118) (lf 9150593983432754987092) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 4228112399) (lf 3383707) (lf 8781532974780047196196) (lf 4228112399)) (node (lf 35737953558569) (lf 9371657641756916432920) (lf 35737953558569) (lf 35737953558569)) (node (lf 974919) (lf 1144024264971190316) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 950363986388828202) (lf 17114783975) (lf 17114783975))) (node (node (lf 57728185999399) (lf 1144021518340046878) (lf 9002893906963499352106) (lf 57728185999399)) (node (lf 105015575691422) (lf 9150485864056349065240) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843423) (lf 123151745286196) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 1098953083653881864) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 548869) (lf 8658083961) (lf 6567779555349635563528) (lf 548869)) (node (lf 31338833158153) (lf 107214597963820) (lf 9002947950159027896362) (lf 31338833158153)) (node (lf 35738356228145) (lf 9150503878454858579992) (lf 35738356228145) (lf 35738356228145)) (node (lf 8657838161) (lf 954873077803057204) (lf 8657838161) (lf 8657838161))) (node (node (lf 92919001325701) (lf 3244331) (lf 7674611224670521081870) (lf 92919001325701)) (node (lf 34637770743823) (lf 1144037463741677664) (lf 9445615772429915291704) (lf 34637770743823)) (node (lf 128106595147913) (lf 900806791725056030) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1008918473160097850) (lf 1908841) (lf 1908841))) (node (node (lf 5435957257) (lf 3490127) (lf 1098992666072973332) (lf 5435957257)) (node (lf 63225878470707) (lf 918813493921480720) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092016033906830) (lf 9150485872852442087464) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976881) (lf 1004392885984198664) (lf 7449976881) (lf 7449976881))) (node (node (lf 122058542669966) (lf 3539327) (lf 8781587017975575740452) (lf 122058542669966)) (node (lf 35737953542185) (lf 7527028270378879615000) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827033) (lf 1144026463994478636) (lf 1827033) (lf 1827033)) (node (lf 70926621122665) (lf 1044951123436044330) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1597587) (lf 3187075) (lf 7674611221371986198536) (lf 1597587)) (node (lf 101716705222821) (lf 4496818228) (lf 8707691961886615994416) (lf 101716705222821)) (node (lf 1663171) (lf 7822176178857304195102) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1117015860944044084) (lf 1892581) (lf 1892581))) (node (node (lf 1400971) (lf 3277107) (lf 801730896981164052) (lf 1400971)) (node (lf 131403519221903) (lf 6198817656675055681552) (lf 8707908142365311565886) (lf 131403519221903)) (node (lf 5302231115) (lf 9371864810638310735902) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 1117002666804314176) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3422724115) (lf 3408225) (lf 6567806592340562624548) (lf 3422724115)) (node (lf 64324987412501) (lf 927820693310488592) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 95661806960684) (lf 53331750395921) (lf 53331750395921)) (node (lf 8657707057) (lf 122607358050324) (lf 8657707057) (lf 8657707057))) (node (node (lf 1351717) (lf 107212047859728) (lf 6789194543922755797030) (lf 1351717)) (node (lf 136901614182553) (lf 783709901536215064) (lf 136901614182553) (lf 136901614182553)) (node (lf 5973385289) (lf 1116988373152989230) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238713) (lf 1071972721602969648) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1006706695) (lf 3293455) (lf 8560117987306438590472) (lf 1006706695)) (node (lf 1400875) (lf 112163272884282) (lf 9445669811227397324848) (lf 1400875)) (node (lf 1630279) (lf 6715398556030482104350) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 7527172402059630149686) (lf 7852630117) (lf 7852630117))) (node (node (lf 43433863553039) (lf 3440955) (lf 1062942977795899412) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 6715371526736136437776) (lf 8781695128555888640080) (lf 8781505959233624260750)) (node (lf 12249124504285802504266) (lf 900812289283031080) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846250155) (lf 1144050653250650176) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 3539307) (lf 8707655926492527198244) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 9150485859658302554128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322191048) (lf 100059450884140) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 66528306159669) (lf 950357388916310052) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 15302172804) (lf 878297595049787416) (lf 7010555475006696325162) (lf 15302172804)) (node (lf 35738356244535) (lf 1116976278525083672) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885001) (lf 8265060175009817395246) (lf 16711885001) (lf 16711885001)) (node (lf 2056435) (lf 1099000916973879352) (lf 2056435) (lf 2056435)))) (node (node (node (lf 40133852274697) (lf 3522847) (lf 8781695088973470040072) (lf 40133852274697)) (node (lf 59926672416805) (lf 1008916280780783688) (lf 8707718984583891894322) (lf 59926672416805)) (node (lf 57729259987013) (lf 1008893184392462366) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 9372062982216054931510) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911367) (lf 3342661) (lf 936846584397053972) (lf 96217938911367)) (node (lf 3288702993) (lf 1008885487811002384) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 1144006672784982056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 9371873843126332932172) (lf 7449731119) (lf 7449731119))) (node (node (lf 84628054252196339615170568) (lf 3375481) (lf 9002839860469435924516) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 711652306961285144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 112155286831148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523817079) (lf 1004396186532397094) (lf 8523817079) (lf 8523817079))) (node (node (lf 1035927981128999046) (lf 878297595452440606) (lf 8560118005998136262698) (lf 1035927981128999046)) (node (lf 34638307647519) (lf 900803493190172696) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728715) (lf 4295442484) (lf 1728715) (lf 1728715)) (node (lf 115457138711704186634747998) (lf 1153055659186454644) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 548875) (lf 8658083905) (lf 8560027915313891016712) (lf 548875)) (node (lf 57727649128457) (lf 123151745122339) (lf 9003074050948594499626) (lf 57727649128457)) (node (lf 70922862583857) (lf 9150512885654113337368) (lf 70922862583857) (lf 70922862583857)) (node (lf 123709958062288) (lf 927853678659469364) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 110512261177481) (lf 3457325) (lf 7010555459613533536270) (lf 110512261177481)) (node (lf 61026049777679) (lf 6420151563962208682000) (lf 9445669815625443835960) (lf 61026049777679)) (node (lf 119310502109321) (lf 1008893184392560670) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121032777) (lf 1008919572671742010) (lf 8121032777) (lf 8121032777))) (node (node (lf 9731956873) (lf 3473749) (lf 1071986461069115412) (lf 9731956873)) (node (lf 92487031319405306755432466) (lf 1116971880478572560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465229) (lf 9150503887250951602216) (lf 5436465229) (lf 5436465229)) (node (lf 8657952849) (lf 936823494854443016) (lf 8657952849) (lf 8657952849))) (node (node (lf 6509813785) (lf 711647910458277904) (lf 8781695104366632828964) (lf 6509813785)) (node (lf 66524279119913) (lf 783709901133545496) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728711) (lf 1144027563506122796) (lf 1728711) (lf 1728711)) (node (lf 113643749955258445950943320) (lf 1098994318964588586) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 6789194527430081380360) (lf 2483101701)) (node (lf 128105521160357) (lf 113262784528436) (lf 7674701315354766327856) (lf 128105521160357)) (node (lf 97926681115941660810297348) (lf 783713199668428830) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 918834384642457654) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3522869) (lf 1062939679260966932) (lf 13624500363)) (node (lf 105015105904783) (lf 6715326490739862650896) (lf 9003074061943710777406) (lf 105015105904783)) (node (lf 13893214411) (lf 9371873817837565493278) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 1008918473160097856) (lf 1925227) (lf 1925227))) (node (node (lf 115460667523219) (lf 3514795) (lf 7674611236765148987428) (lf 115460667523219)) (node (lf 64324987297813) (lf 1143993478645497872) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 954858784151683116) (lf 5436416017) (lf 5436416017)) (node (lf 13577380159482921353264) (lf 122609505796116) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 55528894308389) (lf 918841536031588368) (lf 8707655927592038826022) (lf 55528894308389)) (node (lf 1116994424628641944) (lf 7527055291976643887128) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8120967257) (lf 95661807058990) (lf 8120967257) (lf 8120967257)) (node (lf 141303956054201) (lf 1153044111965552688) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 7674701293364533772296) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 136352529055802) (lf 9445777897618454413360) (lf 90067113590792198824411146)) (node (lf 6912860231) (lf 7600842271570151194654) (lf 6912860231) (lf 6912860231)) (node (lf 7852564517) (lf 9371846809433940754486) (lf 7852564517) (lf 7852564517))) (node (node (lf 81605370723237347941498886) (lf 3350935) (lf 801737494051029012) (lf 81605370723237347941498886)) (node (lf 26941189365777) (lf 8264898028930557345808) (lf 9445804936808404729936) (lf 26941189365777)) (node (lf 130305886871749) (lf 1008898681950535720) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742797) (lf 9371864833728054919240) (lf 7315742797) (lf 7315742797))) (node (node (lf 10671546515) (lf 3285391) (lf 6789203550022498926628) (lf 10671546515)) (node (lf 101717107957927) (lf 8265060158517142978576) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322158224) (lf 927841584031383596) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724918087124272316500) (lf 950363985986175012) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88858040197222780681601030) (lf 107212584779800) (lf 9002803834970951778346) (lf 88858040197222780681601030)) (node (lf 35738356211759) (lf 7527091320773662916632) (lf 35738356211759) (lf 35738356211759)) (node (lf 778333) (lf 9371900848231422787630) (lf 778333) (lf 778333)) (node (lf 17249034485) (lf 1062965523690389572) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 79791760533807327459983364) (lf 3260709) (lf 9445831918823750402056) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 954875284275494988) (lf 8707800049377184710706) (lf 1433647)) (node (lf 44535120437257) (lf 819741997895434270) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 116553870213178) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600770206283894702214) (lf 3424585) (lf 855785088431357972) (lf 7600770206283894702214)) (node (lf 4362477585) (lf 6715398548333900709904) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967755) (lf 92363272175656) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485231) (lf 9150593979034708475980) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118757524684936) (lf 3473785) (lf 8560145024297365651492) (lf 118757524684936)) (node (lf 9076653869361651826838) (lf 711652308303462424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134154915848402) (lf 136347495432236) (lf 134154915848402) (lf 134154915848402)) (node (lf 7986798647) (lf 1062972118746890278) (lf 7986798647) (lf 7986798647))) (node (node (lf 31338833174565) (lf 107212987432990) (lf 9445561721537805353002) (lf 31338833174565)) (node (lf 96111964126363120197550110) (lf 1008889885857677336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 123151745237044) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 7674485120582419595272) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 70926620958785) (lf 9445471630853560107016) (lf 1138821)) (node (lf 101716168335525) (lf 107214061174830) (lf 7010564485504485965872) (lf 101716168335525)) (node (lf 8657575985) (lf 9150593950447406153752) (lf 8657575985) (lf 8657575985)) (node (lf 843877) (lf 1144026463994478644) (lf 843877) (lf 843877))) (node (node (lf 7379454313395251101828) (lf 3506479) (lf 7674674275065304383502) (lf 7379454313395251101828)) (node (lf 105015240155307) (lf 684626312492679184) (lf 9003074058645175894072) (lf 105015240155307)) (node (lf 128107668906121) (lf 7600959365160463040542) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751456828358694338600) (lf 1144030862041055290) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114908697059465) (lf 3424599) (lf 6494001601647080685604) (lf 114908697059465)) (node (lf 133053122240658) (lf 7600878292670588829712) (lf 133053122240658) (lf 133053122240658)) (node (lf 44535523123217) (lf 9150539916047970631720) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315726417) (lf 1044957718224109576) (lf 7315726417) (lf 7315726417))) (node (node (lf 4362280977) (lf 79169333854224) (lf 9003074047650059616292) (lf 4362280977)) (node (lf 66524816023577) (lf 83567179038744) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023647) (lf 1144037459110920236) (lf 2023647) (lf 2023647)) (node (lf 113643749955258445145505848) (lf 950360688256548912) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 8781442887394336833544) (lf 4630814725)) (node (lf 128104984289417) (lf 139651063988276) (lf 9445588746434104508464) (lf 128104984289417)) (node (lf 117111478853765) (lf 86865713922078) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 1144014369366425654) (lf 1925315) (lf 1925315))) (node (node (lf 1679505) (lf 3473719) (lf 765703198936973332) (lf 1679505)) (node (lf 131404458746023) (lf 7526983229984559317008) (lf 8560226106682844512324) (lf 131404458746023)) (node (lf 13893197963) (lf 9150593953745941037086) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133265261412394) (lf 1008919572671742016) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46732801155093) (lf 3228003) (lf 9002776810074652622884) (lf 46732801155093)) (node (lf 34638441930803) (lf 954842291477413904) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858316945) (lf 3892740140) (lf 114912858316945) (lf 114912858316945)) (node (lf 8255348851) (lf 134155384815636) (lf 8255348851) (lf 8255348851))) (node (node (lf 88255274414894044227608610) (lf 1008913528579162128) (lf 9445561719338782097446) (lf 88255274414894044227608610)) (node (lf 34638576050203) (lf 819738698689445912) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 900815587818078254) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 1062972119552196658) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 8781532959386884407304) (lf 11208351879)) (node (lf 11678343306) (lf 113262784528448) (lf 9445831940813982957616) (lf 11678343306)) (node (lf 15503794375) (lf 9371729702649489375262) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 9371864823832450269238) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 3473729) (lf 1044931877552914452) (lf 87420906365063)) (node (lf 35737416622097) (lf 79168327221264) (lf 9445795942803289505896) (lf 35737416622097)) (node (lf 14027432133) (lf 92362869473320) (lf 14027432133) (lf 14027432133)) (node (lf 15906726093) (lf 8265096218100487585864) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282159239) (lf 3457393) (lf 8707664933691781955620) (lf 12282159239)) (node (lf 105015777091735) (lf 9150512881256066826256) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745107) (lf 4295442476) (lf 1745107) (lf 1745107)) (node (lf 13724918087123332661300) (lf 1062965521542905892) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 88859811120685952352403462) (lf 954870333587488792) (lf 8560090984400371990570) (lf 88859811120685952352403462)) (node (lf 69823350956079) (lf 83567179153432) (lf 69823350956079) (lf 69823350956079)) (node (lf 680011) (lf 100059853537332) (lf 680011) (lf 680011)) (node (lf 2056429) (lf 1071984262045827155) (lf 2056429) (lf 2056429)))) (node (node (node (lf 79791760605869320014209028) (lf 3211559) (lf 1152999578522517518) (lf 79791760605869320014209028)) (node (lf 61026184060971) (lf 954876383787122766) (lf 9445795913116475555890) (lf 61026184060971)) (node (lf 99135754527527676485877828) (lf 86865714036766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 918844280247222330) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600842271574514024582) (lf 3440973) (lf 1153022668266995732) (lf 7600842271574514024582)) (node (lf 11879694504) (lf 7822203192758487072784) (lf 11879694504) (lf 11879694504)) (node (lf 131405532717255) (lf 927833887450071080) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144045712696983758) (lf 9371900865823608832078) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 118759605084296) (lf 3219847) (lf 7674728330355460833316) (lf 118759605084296)) (node (lf 31339772813353) (lf 7822131139562495524888) (lf 31339772813353) (lf 31339772813353)) (node (lf 974937) (lf 954873077803057196) (lf 974937) (lf 974937)) (node (lf 16712130743) (lf 828755795495026730) (lf 16712130743) (lf 16712130743))) (node (node (lf 26940786663433) (lf 954870333990141982) (lf 9445588743135569625130) (lf 26940786663433)) (node (lf 140200551833775) (lf 7600959361861928157208) (lf 140200551833775) (lf 140200551833775)) (node (lf 778319) (lf 112155286831156) (lf 778319) (lf 778319)) (node (lf 141304358887615) (lf 828737101985120264) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204359) (lf 141304358969569) (lf 9445480638052814864392) (lf 1204359)) (node (lf 128104984289447) (lf 1008913530592428078) (lf 9445534703238575964208) (lf 128104984289447)) (node (lf 581699) (lf 756691602306826270) (lf 581699) (lf 581699)) (node (lf 942183) (lf 1144027563506122804) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3244337) (lf 8781695092272004923406) (lf 1138699)) (node (lf 97318524477583) (lf 7822104113566684741648) (lf 7674728344649111994430) (lf 97318524477583)) (node (lf 8560262138234951729288) (lf 9371846796239801221150) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 918844280247222336) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14027202705) (lf 3391835) (lf 8707610890496253411364) (lf 14027202705)) (node (lf 31339638579221) (lf 9371765723749927010320) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 9372062974519473537064) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315529777) (lf 116009482878996) (lf 7315529777) (lf 7315529777))) (node (node (lf 303139) (lf 107212047810576) (lf 9445831934216913190948) (lf 303139)) (node (lf 94300641405253634983526424) (lf 954846689523761176) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2023575) (lf 918829986595897390) (lf 2023575) (lf 2023575)) (node (lf 141303956299961) (lf 1044951123838697520) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1351813) (lf 3211529) (lf 8707664918298619166728) (lf 1351813)) (node (lf 8560081976655523119240) (lf 1008913531129298998) (lf 8560226095687728234544) (lf 8560081976655523119240)) (node (lf 7822338331541218279556) (lf 954849988058644510) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 954863182198341686) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204103) (lf 3211577) (lf 828755793682972692) (lf 17043571204103)) (node (lf 8781505959783715651750) (lf 9150296708473952649232) (lf 9445777908613570691140) (lf 8781505959783715651750)) (node (lf 59929625468997) (lf 92362466754600) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 1117009263874179136) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080579607) (lf 3260777) (lf 7010555471708161441828) (lf 2080579607)) (node (lf 65424767508519) (lf 7527172381168909221904) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 116553870114860) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846315699) (lf 950352990869733412) (lf 16846315699) (lf 16846315699))) (node (node (lf 11275640964) (lf 1144021517400522768) (lf 9003074048749571244070) (lf 11275640964)) (node (lf 11585104751532957909034) (lf 918817891967991832) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564368537) (lf 1008901980485582894) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 950363987328352312) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7305658333200028598407) (lf 3359007) (lf 8781587002582412951560) (lf 7305658333200028598407)) (node (lf 128654538793098) (lf 139651063988288) (lf 8707691962986127622194) (lf 128654538793098)) (node (lf 15503777927) (lf 900806791724957726) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 8265096208204882935862) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 3178821) (lf 1153018270220419092) (lf 113810124972175)) (node (lf 26941055115281) (lf 900799095143497744) (lf 9445831973799331790956) (lf 26941055115281)) (node (lf 1695823) (lf 927833887449972776) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 9371954905720602493000) (lf 7449960527) (lf 7449960527))) (node (node (lf 1677893641) (lf 3195253) (lf 7010591500505180471332) (lf 1677893641)) (node (lf 105015642841255) (lf 9150593946049359642640) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 123151745237036) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 1099000915631702052) (lf 16712114389) (lf 16712114389))) (node (node (lf 100617059360903) (lf 1116999920173121560) (lf 9445534699940041080874) (lf 100617059360903)) (node (lf 69823216705591) (lf 954846689523875864) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007643) (lf 954863182198259764) (lf 1007643) (lf 1007643)) (node (lf 2007277) (lf 1099008065611399276) (lf 2007277) (lf 2007277)))) (node (node (node (lf 110511187370119) (lf 3326247) (lf 8560027918612425900046) (lf 110511187370119)) (node (lf 34637904994319) (lf 1008922877850550356) (lf 8707718987882426777656) (lf 34637904994319)) (node (lf 128106595147973) (lf 954849988058759198) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1117002666804314170) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3359055) (lf 1098982770468175892) (lf 44531361898505)) (node (lf 1466419) (lf 819734300642934800) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 1144006672785080360) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712428351662) (lf 9371954912317672259668) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 86441664369572064459407374) (lf 3408255) (lf 9002893903664964468772) (lf 86441664369572064459407374)) (node (lf 35737953558553) (lf 756688303235072024) (lf 35737953558553) (lf 35737953558553)) (node (lf 581655) (lf 927853678659469356) (lf 581655) (lf 581655)) (node (lf 17114783927) (lf 1004407181917274154) (lf 17114783927) (lf 17114783927))) (node (node (lf 57727112241161) (lf 107213658357800) (lf 9445615764733333897258) (lf 57727112241161)) (node (lf 139650796011694) (lf 9371846792941266337816) (lf 139650796011694) (lf 139650796011694)) (node (lf 1827023) (lf 136347495432244) (lf 1827023) (lf 1827023)) (node (lf 9445881521099197104318) (lf 1152996279987634184) (lf 9445881521099197104318) (lf 9445881521099197104318)))))))
set_option maxRecDepth 524288 in
private def p38615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3401f81c71ff21994331813b2762414a4aed393204e1acc4ae53b5a036258c9d3822f20b619b49c9833d2646409c0d1938b03d6074c99980091fde094c15d93a0a767068c128824f0c42002400681d311460c3a9d8c56120c14ebe0d188751106074c0048252a75b18d418a53ab8c6a0c629d3c03f274d4ea60c5839aa74f0cf44b182430cb2071a9d2d05f05763fba9d1c97d12cd4e8635a905ea73f2094009539da71624fc6905393a7264e6632c839ea7274e649c98963067a40c482d824327370ab49c85399867a029c12dc25b0d7e1b14973537b8cea4dea9c4c1a106720c2a9c3c26f270e012c827938903a54e4e9c993978d8a4dc29c9d39312c54e5600b825ca72708bc82d833d20624e46386905ea71f1b1405582b304b54e360d0826f03a2074c1a0804b209e0abc7f7538b867a40c41cf86290cbe41741319371204d4e2633782b120bd4e1e13781a1067607440e7866f0096417c1598feea70b1b1c2f6538382023fba9c0c55f0ac2414c99cc42309b61112218c41d0c9a158421844cf899e17b24b1c03f267121764ba88a0907720ec42e48318eaa04ec4188962a6ff1d5425d937ea673071432c9338a6ff157c2b0844520a54df62118444a6f71fdc37c5379929e25829bbc05703c94dd64bb889ca6c7198c0e0493f905a24fc8229363207a4cfc830832d1ff14dce312887712ee24d29b8c0a704b94dbe3ee9062a6db25d443a536b8cbe07029b4c7db20c54d9e0e9804b1fdd20ae4158878a6cb1f7c8305339a0b60cf499c9030a6c70c7c7fc53618cc6071a9afc42500b213f433e8460a6bb1acc128535b8e461be43fb90628d771aec35e85eca6b321d44ba889aa6af0e7c9aac6290c564cf618c9025804609724aed05d129b00fc9a7493f845e416c19e903126720e7a41ac6630e76071c00c83168dd71ae482e433da68e41147fc833d065a1baa19ec33d042a20b601f81be8eaf1f7c82e428d8502409c137828d05164cf219ec33d0dd74184238c663073f00fc0e3433da0360e7c19e905b067f08ac9a9433da68e41140fe866d0f1619047fc893f0d2e118c9aa875712ba209c43a9347208a1e2c3208ff903fa19b449f869708c64d543ab8961105a238c19f833d06761d0c7898f0f1e224d5c39b9053083a00d423884670862160c48b8835120626042b886eb1a7e1b4c82e47378846010c33284408dd72534499866d0c820684789865f0db61abc35c86bf0c4a417c81390250e6e1c2499987e90dd6129c27353579ff212ec9ab9053083a00d42185357a68e411419d904f1e22108c0218665088615bc2de85b926ae136c82e53578e2a1c04831905f0fee208a9aac55f0ac2414c4afc42300861994221493fa68e41143c586411ff224f4414895f0eae15849ab48518d7e09721cfd01b1ff24d1c822885103d608ac82d86410f1619b49aa855f0ac2414c21180430cca110c2318697127e20b4460839ea6ab4d5480d5357a0a64c5e0219316a6ab2144115905b268e41143c5864103d60e7c45f882912be1d5a1cfc39f208921467fc9347208a4d14829864d0ac24d4c82d878b26aa1d5a418c83110a14d560fe866d03422574413887503a209bc17b53538cb207029a8c97511050e7e974839ea69f197c0e348a390ee25dc451534d8b7615ba9a5c73b06314d1e01f9346a6930a5c12b5347844e06fa9a2c0430cca070a9a1c64b006606f29a0c6c9015e097299fc6630e760c6400c81c684fb09f499ecfef20be4cee05586fca673197c38c905ca66f0c4c18a80190c56071a99ac5b90c1d4cce0d1804b0506074a42fc97d10bd03d632e87e081e703cc00e80f496970d341d64b41968214bc2908b4a96834ccc5a5850f16814cce294851d1d914cc6290868f25892d2e5a58515167d4cbe024866d03a54cb666886931af54cae5518a910e9a2a7a994cea717fa0e247054c258b0e161442dc0af0bd920e64b5896d11a91ab63568c250d22327241bc96f12e220dc41c88f110b611ec2bf8166a64f25bc992c95911e14c8e80d903104e2409a990c5fd0b821514307531f96e21a3c5bd531d98be1a3c634505781ae060a812d025050a417c2369056a04b409c23690248d5b1a4c3478c2a8d571ab431386aa9ffb07e40f6900e9fe33fc47fe832320293fc619383251fe14c6e2fe8535095e1402983c5ff260d11fe246847f0b414c6698c87250e3e4a4298cd2250e2e489a251c66d03a91276251858909394c5e33281c68d831b0c36085eca62b12d42f686c10a0d4c4e2e48174a623249c987c97912194c3625384c2a61712dc283457b8bbe17742c0857f0af61fa4371898509ca241e41c8906a61317fc22a84af0a661402983c4550a091bfe2fe853f0c191bf6362825e82ef1bfc31786fc82db05dc2c6816ca60b0ae40f453038caa1a8a980c62f0c4e4bfe05b86da8daf1b5c36c863aa5fb0dd41e392fb86020d1a97cc141026e059a97bc30106654bd62db83850f254bce0b7817101160eaa975d2eb25e34bc465b819116bd4bc60ca92ef833a2afa975cc911d86064c59d45cf8b9e3244761818f17e1173e9758cb7031a305a2b9c5550ae6173c2b352eda5de4bb472183791bfd4bbe5f88bd306ea2f1a976c38906fe378a975c19b032a2dea974cff902c24112973d05f20ba1c1c81852e59ff60c8c81f52e3815217b2970c19f0371) (ReplayFast.packedGroup 6 0x94c443896510da4d0c7fc53d3852a095c9e8c01d03c94f3e10c900d04ca409c14a93cd814e095a9e5c0bf02d91bae05f86eaa7931f6c83053c7817e41149e2c219201a0ca47fc53c386be19ec10f829d03c51e263c48750a75f1ad49d753c1a0be3fbc9dfc6b505124ede0508252a6ef0a7c33d821f26ed4d460258283033e4efc0e986170c3a06dc9a893b6a77f067c43a887712ea25dc4348885036e18649db53bd8c9641729ddc6750df14ee605f904525d20e6a9dbc0a10506094a9d7c2850cde4eba9dac7770b8e1a843dc53b38c3a075a9bfc11105f14d469a88868a6b71cec18b4cd7924623924b1d36d10d1213e10d829d05ed0ebe31586350db504ee26985ec8273086c0f340bf99ae0864806819f02720cd41a6834f209e406c9b480bf20b6191433681f3037221a44ba8875276502fe09c835306a202fc7888f15046a04ec830873b0f4e19543b183b30b7e258c2b6413b8276086413e900c827704e41a7901b069a413c19a8cd7017e0864806819f02760c649a590610c9e0ebc31ec94b0379128e26885ec875f18d410c900d033e21a44ba8875075e416c33681f309460744025826f05023fbc9bf9026875f21bc4a789610432403432787350c6218ac11a83ae827704e41a7901b069a413c1a98351066a335c05f8219201a067c00c8027024a0c447fc8033276a418431e935b0abe04ec427894f10de4e2c0de535b843240343b187a70746416c0f98cbe8c7b0864806819f0c5218f432a81bd20b621a433681f312ea21d49ad53b584324034019819f0c9e06f4434886f12ea253c43a884f0276157c2b09053276a18a432b905b0cda07cc9add35b03a20a0481353b5843240340cf8f111e2a110c23f905b0cda07cc9d9c28d03a104e666b80bf043240340cf8315062618ac31c873b003204948308ff90c9e00cc19781bd10d621bc4bb894f127a213c09d81390abe15840ac9053075a0ea4221878503d608d410d846320b6406c336869699af08648069385204e099482e938b0fbe3fe48308033065e4ecc18a83130c561cd40928cd710614ece10c900d270a409c132905d0fbe41847fc832f0fba418c3eb8f1506a20d4c1a6904f030a1ff42088e012723379c1f28c5ca70b3c4478a9367a682029c9c2825ca6b70864806819f26b6097c01180ab06363fbc19a804b03a94d6e10c900d033e09bc14c936699af158466b495d92c21d421d7c6a50f0a1d4205fd0310432403405f81ed203607ac1a7820520b619ec0f3805b00ba007c7888f15062e18ac39e85a10f620ebc2e486a8904b0284127427d865e3fe205fc27d069e02fc412863126b607a2412c34f0629188e317863503d2007c18d40bf84fa0d3c311935b017d188e13e834f0c620c5205fd03104fa0d3c13b8219201a067c78a81e70446416c3229391204e098418a83130e6a1cec092812d20c23fe4019832f036a21a4435897512ee20944418933113a257482f82b70572413c0c48fef0142094c127862300264ec417880bf18b94ec61e583c718b1257635a866b12b94e4682d9031273609f213bc26f04ee133e00e802303d218c418d427784de09dc0f4801f00ae0c6c7f7863504ea4e4213bc26f0c5e19fc12f905f04ee409a13ed0312036133c137827b04fa4c8a267d031043240340cf84cf12ea21a49ce938b274f252c0dc538b84324034327938b20c14e7610c900d272709841339027271f4174428c0a710a14e2e10c900d0c961d5a9b4c219201a252e0198ff8899f406c818894b099d335e82980412701252e4418875043240340cf833526d2073c30e866f0012012c82f8fef19ae094c4a5537f8156097a66bc219201a09844a5d38f204d133e1899031043240340cf80230032009c0928ff90066335c18a862b0c6a1cd439f873b20c2193c19781bb10da21bc4b2894f1296213c4b0938b04324034197864f099e41749bf86d4899f0864806832f00663c4478a813b0abe158482984cf08894e2e10c900d04c209748134cd78432403444188752036067c30e81d103a600240258cd71fdd093e0cf8261049d335e3578219201a3fe4096802320623c5418a862b0c621cf439d9061065e4e2c11f8cd519ae097481386b520be0aec82783dd030a307a9c8c25f204d4e2e10c900d065e1abc7888f152716097c81386b520be1bec27e85a10f621a8c23f85bb20a615846d1538b843240340cf86af1e2a097481386b504c2417c12782bb209e0f1c1ee818518b94da610c900d033e0cd41a7901b03da07429adc01f06254c161a8812d062d258e23f85a10cf21aa249fc5bb0b41209e23f86a68f7b01740f347b58e760c52375d0450f161e349b49060867b1ed42c587bc8433258c4138217208a0cf48188219209e101c9c5893f1a710866375882712c6086482d938b127e0cf48188d21056e4e424aec253001e1892426c35f266d1bae4139393204e0cf4818827720be19fc13789630432416c38c86eb26b520a633f80572609209e9c5893f1a72209c9d38829069a4cda414c33d206210348274827a07a4e4c19e9323271624fc690901b12c607ac9c9902703460cf499193a7045e416c3368827110a20a443b81d10682413c9998fef20620aec9c84827a036258c9d3822f20b619b49c9833d2646409c0d1938b03d624fc9d983b5273a413c9da8875104e21344ae82530006)) (q (ReplayFast.packedGroup 6 0x221c4b28879126e075c19a809f000640f410c900d033e418413b87390c4906ae10c900d04a6409c003826520ba0984818800f053a406c0f9905b054a417c33786b505463fbc050804b035a06ac1378003207a067c3ef90610e7209dc312893b119e21fc41981d7060a004a13bc6531e22106c20e905309b601042208445091a15ba129c00f0432403414b82a9206207b480d4007801e0864806819f000e25944438753206207b480d82b7056a4f02003c00f03d609bc001903d043240340cf886d10f224dc9c58253053a0a8c152901b1fde417c0f781f300961ad4337904520b6075c19a8007013e4182003c19f064a1ce400381bc84a74e2c436800f03d608648069031040207b410290452036416c001903d043240340cf825320c20c9431e425386aa027e3d383aa801f000c81e8219201a067c04f901b053a0aa415b82b52062409c82f8fef04c24efc443896510da003a05fc219201a067c9d3409f800640f410c900d013e409c05f905d04ca094a0dcc19f10da21e40dc8001039d02fe001903d0432403405f825384a6096e1918ff884a7027c8138219201a06d49a888691fde25d415d93af20bd02fe04f9027000640f410c900d033e098481882a3054a3fbc82f86b50cde4ccc43a887712ea25dc4348935017e1f7c830864f0e7206ec003c0070c4902fe001903d043240341929364813f000c81e8219201a0a5c158903120be19bc9c6887512ea21a404f8267271d027e001903d04324034007c1b5064a41843ef92e680070864806819f017e4114143903104024f1c04f840b10d225d443a80032036003c146904f04a6409c15793871fdd094e146904f001e000c80d93c7013e102c4348975017e411410c900d050e40c410093af26a24e92007c0bf208a0864806828720620804001823b04b64c8c9e38cd480074f1c04f840b10de253c4b0886912ea220c1439031017e411410c900d033e000c827835f04ee0d8c31184cf001e097c7f7902701424efc129905f0c32188433f81e903c6007c122831b26f61cec831878920c10d8e001904f278e027c205886912ea220c10c900d033e0aa415b82b52782409a007c0570d7e09140f04003817e411410c900d050e40c41008003066a09dc203809f278e102c4358977113a0bc40078cd5048a1afc9c1409f850e4e74818400f850e40c4001833504ee02fc8228407278e08648068201001d000e1438003013e409c15680a390a24b9a04fc00304de02fc82282872062101c9e38219201a0804130800f881621ac4bb889d05e2003c15c9382801f003c8184003850e40c4001800fa0be4b9c388936e8007027c05f90450432403414390310402096c8138273080e09849e3840b10d625dc44e82f101f222fc1ce878510e2248c472886912ea2334441819f1e263c447878f150dba19fc1cd905d0c961c64359935d0e3a416c12983b70772000c00780a301423fbc02b86bf01da0d8c1b2817b07e61f8c3b386f90fce18a44bf86a312f2118c23f891f20a6178425f842c873719fc143903104b6409c13980bf208a101c10c900d04c208049e3840b10d625dc44e88bf05e20e6c4348975119a1ae44a5409f850e40c412d902704e602fc8228407043240341308201278e102c4358977113a0bc445f839b10d225d44668883033e027c12986af0d6a417c33f894b8df21f8c0c583f284b7029c143825a8dd74dd443546bf8cf64d0a205c0bf208a08648068287206208040da42898d7e0962143c287017e086480693c7117a409c144826520ba41143ee906325d205b420a8bba85130a1c45e9027278e102c10c900d05120a74151901b26a23fba144c6eb0512417a375c287117a409c9e3840b04324034375901b26a24dfc7f746eb850e4f1c2058219201a067c1af93c30cfe416c0f486450dd6007c0db831b10de1cd439d894f12ba4182144c287117a409c9e3937f1fde0a2469048bd814e4d223a9c2a527420864806819f04de0a8c12980a11fdd102e14380bf208a086480681ef0412406c9e1905a851b02fc8228219201a4ba40b68ff908120ca45dd41b5843240340cf936903690a1e10c900d209e0a1c146905b0c8a02fc12081eb278e22f4434897511061d4c205905d1296348469b83c91a71252e10c900d033e09bc14a829f204e3fbc35993b688171d4c9e3904f017e41143ee9063081634e23a9c2870432413c14680bf04824f3c82e87dd04320a1c05f904f051a09049e7905d209e02fc822906308164f1c143828d20b61e340f58219201a191445e886b12ee22fc1ce833510de253c4b093c7062a0c4c31587350e7600648308ff927021d4a45ec219201a067c4a581ba851b07ac9e380bf208a0864806821f20360cec14688bd2676418c20593b8a67708648068f111e2a4cec3ee905d04ca4d9c813533b843240340cf93bd10d225d443a888303a2073c30e866f0012012c129905f1fde409c14d933aa77b4f1c10c900d033e06dc3ee93bca7971b1412c4287a09e4f2c05f9045043240340f7901b0412416c33d828720ba230432986a70b8e1f743ef87b70e7a0d9418a53cba7964f1c05f92e917014d0e02b81e89183194c33d821f0d4922f60cf88bd118225d44a7887510de07440e78617000206ea143c219201a4f1c05f9045033e07ac0f7901b0cf64ddc7f793cf27a6409c35980a1050e) (q (ReplayFast.packedGroup 6 0x66c0ce8b7f158605240c180bd01be332c3ab85bf0b92333466385ef0a261124304892512fa23fc27384a7016e33223abc3ab02e11d4e1588cd1102a331237ec3fb19a51bae3b4837b25f51ad640e86108d6716cc340c68f0f2d0ac634082b08d6316b429586088d5f4b8c01446838bfa170c3084681998a06540cd819d183a2dfc561866b8b960e6a334c0e1261118f646e88668c47150c30746218c521a9a30ec11702e9186e4b688b48c3325b442b41b5836a25ea1cdc60302920e6c0c144cf8ab61f2c3a044bf81be1402246c5570add11fe219856a888b155c2b5440b925e24b20dec6b90021027630081bc8137026c00a809c880f19d41f9c6530d4d0fc636e873087df1bbc379863a873b04dc2b3439b821e05ba1b1c5cb02e10d761bc834686b7172c128434182a6415a19bc0d103050c3e46e88ba86172494184c97d12f50c162fc876d07a61fa2178c5f90eda0fac3f442b1999e0aae2fe81bc851b11f4143c90d12f223b213bc97912fd096e486897910a906f62e181bc84ab05240b842538cea1fea128c14d02e1093e3ac875d0c75075e4978864837b208430841b9925a24bc4b841b592fa23420d7c14d0efe0daa0d6c5fd266906ae2dd856c817f10cc2b6409f855a1bf202ec07110ea25d441e400f8d061a042d0400d8efe1ff2004c6830f79001e02981e4800b00248188219201a4e4c0078009206209bc001903d043240340cf8005035a02fc80d800720b608140da886912ea220c450809f061e0034127805c813f06b4004903104324034003905b040a06d44348975110602fc80d800f04de067c31082512736409a02ed02705564e0a003c1ad000a003c0049031000e413c1378003207a0864806805d208a0cdc1008407036a21a4435897512ee233445f93a907dd01760d6800f001240c4003904f00ba1eb4831840f1bcd0176001903d0356418439c8219201a193c0d680bf2036088c33d8005001e002481881af044619ec001903d043240340cf8f111e2a0cd41ad835d061601744539053129e00dc04f41ab835a02fc80d82230cf606aa0d7c1e700ae4e0a0d6c003207a086412d900c800b00248188007209e103400240bf801240c410c900d03da000c81e8007209e0d04007826f033e06d4434897510ea22840e7800b0611027e43781bc800b003c0049031000e413c1378003207a0864806819f035a41140028fef013e406c15c82ab20be409c35a8251110a25dc44e82f103d6081438892e720b606bc831409f868207b4178889f12ca027c0dc4005801240c4003904f04de000c81e8219201a067c002901b068207b402582f126b2073a002c1ad208a000c81e8219201a02fc83181d712ca001419293c883af06b482280bf20c6003c004903104de08648068887113e2094178902703d60814156905b25ce06be33d87ad0147194c3524005801e00248188003207a0864806819f10da22940da820520b619ec00287ad036a07ac05141ad801240c41378003207a0864806831d04020bc437581b4817f003c0049031000e413c1378003207a086480681ad064a418405f889b12ea220c4668825204e0ab482f87e502fa0fc20d6c00f001240c41378003207a0864806819f0e22417c15690270142093c443888512ca25dc43688a5113a02fc002d0610c9e1ce40de8005061d04e605080ca817f0024818826f0432403417881eb03da0814388901b20b6417c33f81aa81471954352405d8cae11fc35440118ca61b6a007c007209e000c81e83b5204e003c15680090145003e003904f000640f41da9027001240c41378219201a067c80d834103da003c7f782b320be19bc0e8887512ea21a4428905d0c96099c05f400f8012000c81e8007209e0ed481380bd272e0b12004c007209e000c81e8009076a4e148134009800640f400790610e720864806864f064a001c827826f033e3c4478a81af204e002480d82a1053e06b482f8fef01420954443896510da229449b830b061e0cd419b8005002241140de862504ca19a4335905d0272416c460805d00b61e843d885a0801306bc8138003207a003c8308739043240341928007209e09bc0cf83410616229c4a7887b1112075c7f782a720be1ad4337800883af028402593b304a906be001903d001e418439c8219201a0c94003904f04de067c14c829505363fbc80d905f0682012c337830b1146075a04fc61b0c2e067c43c88a503a206bc185400f801e1874129905f013e1d5a129c6b10ead06b614a82a12742409a007c007209e000c81e800f0cd206b41a0833720364114150821b20be19ac82d81ab8caa06aa0d6c669000e413c1378003207a0864806819f04a6417c14d82a1054e409c80d8fef076a19b402580a120b6095432a888712ca21e40e781eb03de06b2129c61f0cd2001c827826f000640f410c900d033e19bc335901b20b60a5414f821f0caa409c7f783b5014209544438965114a0c2c18e81ada08a06ae3d386a4801f1f7c82e809f001e417a04fc007209e09bc001903d043240340cf829b05420a9c813901b1fde027c1a0804b110e20ac0eb409f833e0ed4132935c801f1f7c82e87db0e06418a004c1d700120952003c26f043240340cf800f03d6094c813800704c209940d6903120ba0a7415182a520363fbc82f81ef03e6012c05086b50cde411482d81ab04aa) (ReplayFast.packedGroup 6 0x6146ab80df078a1f046b486e30fd524164828d6ca6b3115c2d053518c060d04058810f0052053c0c14cc988aa14ec250482f8a3233244175343894e1302482cb97120a20141d49343101a35c29a1c7c5001a4cd60c78c36917f04dc45f4905972e16c42fa818f033230dc56e83a90c0605540c191b7030a02f406e80df1ae20f146ab8d271ad21f0437487eb12f6260c4be8959124a241428c86090ba213a21cec5b10e861d7c6b585550bde0e720c3c603030d228e1d988a2a647215c3c951b78c024d4245ac0390125228e6b691b70b0e228c5cb82b11ade0e6445a93229fef02d404c48b5972e0ac46b2806b1ade0e640c78199186e2b7469c8341016a02643ed81bf2012412c1978ff6914735bc6b688a30b7635ac40985ef0aaa0ac45cb83990b62063c61b8d39268622d2451c5bb1ad635b440285ef0aaa0ac45cb8d6f073216c445151b7972e35b499a91b726b235ac2b7c5570add4d665cb8d6d266a46dc40282b11ade0e642d885550bde228e3488d39026e1d3445148b5826e1d3445a535182aa0fe40c25349826e34e28dbc2b11ade0e649a48d6b086a07043488813252a45a4352867b236e07c40f6904d245a125417e8115105e4a3a9a6c141069510d62ab87610869094e3be8252a6930ac41cc85b10aaa17bc0c78c371a7204dc3a68567121a25e44b493430d221e529a1c7670ed235c46a487c500194cee3a68d38a66b35b499a8d6b0aae4cec2b7c7db0add4cee1588b971ade0e649915335972e0ac46b2806b1ade1a541cc85b10aaa17bc69c81370e9a159c486897912d221543ca858102cd4c8e6b782b11aca1a54355881325294ba60588028a5cf167c0b851ab8bfe11542d050638892129c371847b198e139219bc603066d417e24385a0a03717f480d505d8bfa1b8c6b485390c1d2dfe176873091df2dfc47748fb925e23ea82bc14d02e5414e1438476a09f22843ca40d781a2035c014501b8a7e183a7fcc53509b93fbe41c84189f3b14ac3984f158ece17e43e083cd05d61fa4789c1b508313c463e487c70c753c3e0e591a69a6f25b44774cd58ee21eca669c00d188133466638476999f0524046816e999b142c6c146bf8f2e259c310c97d0bf225ec3f444078fc2101c3d940098562352469381cb05aa0bdc6b2852b0d26333435f85a10cfa13cc00486fb0c4246b235fcf9f1ed21afc0c14ccd9f3a46ac00485a0918b1f042fc83df0eda1fa213bc277118922fe45f8d6a897f180c22a853b097d0e0e1c18ccb8ed21e5a664c0df1ad1003630183f90019331e47f88ea8acb15542b249158c062452662c5fd0c21330e24186a699830a9417b4cbf889211ea65ecd692636359a60ec73312d62dfe4b68954958716f445f49ff90361dcc3db4965885611da4b0c6e31ad120be292852b0a32359c6b293091ad1004e0098923105d1d5e2ab875692bb1d0c3cc4957829a35224a7c16d129705bc0a683aa927716740b74859a64a216249bc7970dc62396472896e922324bc488492d8bfa24562e2861080d30ac404d8069207123fe4be88fe80d301940348b9891e317e43b386e50e621fb41848950917f155c45f447f8aae11fa05fc557017d239639888db92b2255a466c58d0b3e1eda2b5c6910f2d10d621a856a9183180440d87730ff922fe3af856e9133237444c48bb930622564ac8894916b159c458c8a10f25229e347847a86d312bc2f6436786ce167c1b448a5829a16fc0b848878d1e1cc237ec4f501e50ac61588c1d0dfa2dfc0c68cc48dfb33144438ccf0bfa171430786fd029a0ac460e8191158604740b748a38f32159c450d30f12d1227e04180790051221e1588c1d032a3312158c6fd056233443018155030a33141e283f91986334c2fc876710161f043f4897b12fa259c4438ccf113e2dfc2db8197072e2b0c3cb93210d1e331a44fc887199e180c37e8155030a0f141fc8cd30bf20ac46688767198a202c66187c10fd225ec4be88d107ea32f42e2860f11122b0c16b8419071632fa44ec38b11371d343c948898c06060c08b816e910f180c37e8155030a33140c189ff033606745bf8ac30682034405a810f005205b42ae834d025d22162ab934c91070d1c43fc3c1116621ee4bc88c490f300e405d487592fa22c2436c6ef0f11219e3c98865a74622c242bc30912cd20964be89150b051e263bc877d0c751d5e2df856e8ea7237446d46fd8ea633041588cd1198a0e043b486fd183a17ec0a1818d032206545bf8ac3199e17142fe860f2642142429e8cc7199616cc34784490f2e259c4b7897d12b22454478858308ee15542a984290ada333237ec75319820ac46688cc507021d5c66787890dfa2b0c0cb882516fd20ce4c1882b92b22412412c1490c0606141e28cc1056233441c086fd0ed22074669882b12f625f4412482b8bf20f143f487c11985209656182ef19820ac466883810f7b234420c46fd8c060ac46688cc10ed24c8466385b30dfa06b43078ccd0b1a17142aa818316fe037c0a08ccb0bee11242c1891512fa259c34046fd856233442d986030a1214f42a18ccb19921a3c2fb8449094e1e5c4b3897d11fe139c27280bd0dce1b8c0c386fd19791e263ab8ccf0c061d4c66082b119a233141c086110c2616342e2818316fe0ec40cb8ac301ba046465e82d924591d5e30187530562334466285f50b5e)))) (q (q (ReplayFast.packedGroup 6 0x18c6b68a0d118204ac61b90f1068202d40588977875a00a40aa812f069a4d92497c2f30245241630493110acd23060af8b968257063c5cb40639ada018c0958b971a72063c61b85b100ca28342f78457118202160429350918301945cb9045118208641d183251a92159c12d892e800702d41a080b126a200a4001868d829e04ba22bd349172d018e6b6806302572b0c6b54063972e16c42f7806500c2057c0c78c37120a182440285551a72180c0ad8a0b141220346b88773236e1bfc3e28d49078a0fec3fd8d57060202dc6b389770aca242c4878875264a23e41a383430afa1dbc3b5804908ae359403184770d1a1c5426085dd095612a4095801288af171c35084a11992163c22b932f8d821bea482c927261e15944bb8904a62b1f143ff468190261a02009c01312394c2e3e087e8a60b038428252f988a6247282dc81d20b54bd63bf87fca56f195c220509b8e021392834c1d906dd418e823878ea0b71dfc826c7c50ff9411e2be8476a07b1a3c4098798a0371f143fd500d894e13927fec8ff09c925f6257850087d31b941f487ec92f307641b34977885210ac4b58d6492eb132c2f6496d8dc613924b5c6a10939256632b843c92931ddc3dc4947807a15b202ac0550b4125160a8802891e7130427288ff11e5250e2df92f291e3201c47848378b6a20da49cc5ff262924d61ba92f6925f16ac97c48dd83ee3ff2186c1ff265d073e0d081ce834b069418641d38342074a0e8c1a103a110b620e842c885f107421745698aaa15a20dbc19f036d139e2fb84e68acf15542b345638aaa158a304c5f50c111fa62fc87e882ff17ec0bf47eb8bf21faa3f3c5f90fcd1fbe2fc87ee89db17dc27644eb8bee13aa272c5f709c913a62fb84e88377067c0dd48cb91ba232a457c8dd115d178649785e0909724bc425491b92ee246a470c97711c121ae4bb886a926725dc4a446b792b21ada47cc95911f1223e4ac888e9093256442448e992da23a2440c96d1101248e4b6896a915725b4455491792f2245a47ac97911e922364bc888c923325f448c412b92fa04aa461c97d118522464be8890919f233c4a148e7919e239a229c92308a5211e49188469083248c420462592ea1892490c975273d21164ba88448d6f251435b491f928e1ada312c9330c49247649c8624923724d431245e19242178248cc91d0bc1245e48f85e08b07246c2c148e9922e160a425c9190b05114e47484528257212c0954ff78cda07560d081d48d6317d43584ccf8e764c1223fc5bb08fd33060a493648fdb17e43f64cbd8ed24bd2129c60104a5188e2fe862292f71724667435b874a0d6a0d5c55703551ad630086b4886300d4218496187464ed21a0c603068124362ff930a887b108c21e44438846110a3a0c55b0e8104be2ae812e8c2717f4309460f8bfa183a2b8c5570ae115b62ab856c8973109c25c443f884610fa220c423088114062ff85008c2b17f430a4461884a1182281c5ff0a0513fe2ff84fe8a0b17fc28245078bfe141a401c60110051fee30087fa8fff18043ff421984324032460c0032079060e30181828ffb18043fe48018c02200245fc5c120351bfe3e288c0899f1de4267460d8b821bfa1d8c0b5016206160148069828e05ba032c185172e0ec46b785b700d220141588691100e35c43e2860d15ba0bf403282ed117e2014308c5fd0b821842306c5fd264218443098d650b1616e4284853d0a8601ac3fd8d6b1ad2359c36e842b0bee112425384e5198e11f21d8c069022b20143414069855635bc2fe8b9705621a4408a83b115ba0bf403282ed00d240e492785c1092a18321d8cd6f05621a442fe8a0d0c224c8430985b91aca1aac2a18d6b00d641a46b3842b121a4afa08ac2ab1ade0ac43488b970732045456e82fd00ca0bb41d888bf81361aac81943b18b6e17f42e088a312d625b44aa860f0a121cc482e83b091471e5c3b383b1903a35c208ac2ab1ade0ac43488b9707324c846b286ab00d6228c2c4858d0b72182c4b088bf0762489494490470a42145408a8cbc92c34c846b282b105aa349c4b085210a2a359c6b480e1263525866b58b97056235940358a0d20b602dc6b3842b256e243601e843e917f4c846b285fd117e1484482c0b71acd22fe82d923f05ee045484d8183186e05f495183f7198235c42828961258d228e5cb82b10bfa228c35a8d70914717e42fe860f0a12188c990853d1ace35946b485b500d61a4c8314185914624140c2439d8396349a0c2cd6d172e066456e818f186e180c1a082b1030a20144068d711a721f143b991b7071a23043fd8d4907f6330469381e105aa3c3a0c2cb97056206141c68d38830b35b45cb819915ba063c61b860306820ac40c28d49073a35940358693117e3fdc82648bf9ada066456e818f186e20bc30188bf0b1a1eac0c19047022e4a221cecd6d031e30dc0cc8add030a352441785b10bea171c9ae928f0a82359c2f88609124a249c4be897912f624349b78d710ee61edc1ce8d38830b180c15891b702aa06140c183f501be349c17b81771ad20b543739228917f35b42d88141103635c469c88bf02ce214c4be897b26dd4d766b6819915ba063c61b882f0c0616c42fa80b71ace17c4304892512fa25ec40d8d7126ba4dbe4628d56a6d305541fa81898c0606229b2c60303094d766a481550306) (ReplayFast.packedGroup 6 0x101e07180e70051084e34a8382801335b46b584851aca00246b782130bde204c35889291a6e248c347852b0b4a000c0b6806108f615f499d878e842717bc40986b11252248c2d28373267640f2004cd6d090a084c402880d1ae21f143b987fb080e2b7437f93d700060d6c3b986010b9605241fd8171074e0022203cd6d042620346b88805090a1f143b987fb0dfe180400185cb1ada28341ad8d27080e05241fd80089a4f0e9c5cbc08b02d9101e1ad87c50ee61fec37f85cb07fa4f044ff83a7080d084e6b6848504263592440c81b0f8a0e763b987fa842735ac2f786b11252220449283090006172c1ad8d49172e2b740c98c37029205c40b78373074e0184158869305da33041098d2707392e5e001835b1a9235ac2f786b1124e4c3c49283090b96169405b8d571ace23142158d710ac61d0c5cb53eb89d603f439853e98d3a18ea1f8c0bd01fa0fc428353e788564ae29f2c5cb074e05ca332c66526f94f8e0a48182a7c3167c0ba53db905624aa9ecc14902e94176286900c890b000c2e48d6d1ad617bc2d2905d15ba14c42428d6f10261824494892327b205bc0b8809106e60ac43488d390e9a1e629ecc00302924f5e0c98c36890b35b482e8add0a62000c24293d90112024415882fd05da4f5c61b814903064f6c2a680e501754f5e82e93d6a7b34f646b653df829205ba242d05d15ba14c400185c9141a4f5c61b86030292060c9ec804f0112024415882fd05da4f6c242835b016600a42ae812f0b424f763b88314a7b7000c1ad90d51a92355c69c81bf0602450c90c832f062a1d6492253d9800641749eb8c37029217240b753d783262b720c2c14b03094f4e22a854c9113052444453c18de61bbc127505d800602342e48a0d198f05bc0a583b0972f206c3e287730fc21ecc0de87fa91471ae436d482f88521d0c22244578b36141a001c457000511962ab85ed0ada010426893a088af2e5c2d885b71ada0aac6b74003a7a6000c0aec5b90ade3312032c82b13061fb2001d3d3055635bc9e0800315ba2e5c6b580651aca019c347818b186e115c1468d6702ba20144038cc50c2635c42c5858d0a6a1f143fd81831ad21b7405e8449198d05769e08d6b27a601946b28b9700062b7403382ab1ade1a3c0c58c3708ae0a346b38555105e35c42fc876702ba16340c180bd1146119429a8d6908921b8c663c47b198e13aa451c04f017202520aecb9700062b7403382ab1ade183c66285351ad2112423d88eb264a20944b7815d114520be15585fd0006207435a87c5105e16142c585ed0a6a1ff43fd84b109960fec37d87e10c4e18c43b1428d885617cc146856480cb0aac6b793c1117e17046b386b50c1e33142f98d710a72201482e8d69094e115c03280bd09d22404987933b0acd01965cb800315ba062c61b876700ca060c0c38155078a35243f683851302260c30c882b02ce03ec27453d59162159a9e9c00315ba2e5c0cc8d6ca79f010422053c991ea13229cfd39f13054f06284800315ba14c42978d6d278235929e3c4e510661f9a9e2c0e903054f0e05280baa783170430753bf8efe0fe440153af8ece4eba9dec82b10c54ee678885ec920b16c409b8904a76f1b943f553b58b021e4a9d9d3a9093d4ebe37187e6a753166c3dd53a787ea41a226ec6d7096213729d2c4e52747176c3f3482f95ba20743e286150b1617043fe8d6507f614bc41753a1a5c602ea9cfc82b09d10a1e1438562a73b15fc23c536f807202ec00e8094a66b1b0427d84b899970e14665531b88aa1402923c44909cd40c601e843e9a4f0fec1fa8d7126de3522417cadd1a4e0be416d924688cb2b740028d2705f20b6c8184003800620bc2328d67264214846b2494582ae2512232c82f00062e5c31185c31ade14240d68d6b0aaa184c40285a30b1222fc6b285150d1e35a4257931b09fe02f406f80e10dba30dc69385fb027e20746b8876707da1fb44bf8981130a4c3c49188e903ae1e5c232817f02c217542b25311a622158a417cb971ada000c4179334a70f1f5c2f65349811e171c3508cc880072e5c00193870a86151429e8d671aca35a42da8449094e4e746b7868f2692414c6b585b90d6a33146b888050ece1b8c2728903124634dc3cb816508f54e761559386a73710ac2b284c1272723e448749058bde1d34482538f90360ffa9aec0b1016a4d729c6c4eb10661faa9c5c3fb0dfd4e169c28564a70f2e5c6b6818f186e000c5069374a70b4c3c4938608a6eb0d049ba50538be610ac82985648bc317844c253838b721ad29c0c4e50e524dfe483895aa6934d246b585b90ada4dee2468761016a1102453c449114d4dd605a811301624d760c19045829e00a2042c58d0305019609e813f030630da001cb970006019403180851add23062b6848d016e04ae3308440810b0e4469c40659ada2e5c0018065141a04ac0c78c371a7202149e2412b972e0594001cb97000606b46b585ab00c635bc460812b2642184c6b28805103a35c43478767106e1e5a095c003172e06b40954a0b9142158a460c003172e06b46b585ab00c635bc2aa88c102b64c8430786131aca1624402881d1ae21a3c2fc87670f2e259c4b48309104a4c3c23484490aca35a42e985f30fce359c36e8a09895e13fa031c5c30c1d000e0318b971ada28340c78003186d04ae9a48d6a80c7)) (q (ReplayFast.packedGroup 6 0x63c0ca8beca93f29bc014549b8ece201c3f3525ba93643c48b0832324b55276194831f2275526ea4d90e706524552a4dc31d063e42b2a4cd49906520c7c8ab5499a2ca0c8c92f54958a4a5252a4bc50f0a2a3b32a4ac5190a563b22a49d10923160ca4947528ba20a4614194928aa92316f43af84448923124432b803d0885121e2ce848702dd4fe62d393f8a91f194c32d87b2a91b16b42898608a76f1f049db548b8a321b8ca4487e70aee15f430493db09c952264c189851056102c27285750c11521e371896d0eda0192a42c5bf0ada123433080b5016e02c4220808d030a05baa41c5ad0a561882944d28b24461c649445481a902305c1bc8e62a9030dec1c88bd0a8ff1d9ca29526191b624aa47bc51f11ed406680c820503f2083c8005019a4c2082c0f99018a4c34984802532d85621a44996547d8222047c28054118b5e5042a3dca850d1e299aa3bd47728f314ac2928a60a8ef299c28a8a78a8eb14d430a5473a43e48b418f90de81eb1d8407a8444a8e30924892546fa26e465c131914aa8db0c9488a429b85364f2aa35d3410bd947de8fb923704c2098c8ba894d2561503ea078796a8d336941248deea4c307fc88b5125859644928ecc229037d47567138e990602398a459c179284e0f74459515ba4de47541329154a1d743ac8ad921b04c2455a8adc26304ca44ea875d1d92386099c89350a7a4c243ac8ad832d214d43ae195832921d5498693090e1065e453a459c8b310f60ef2a33c5b919894c2e3b3930aa8cb17c430454638be251862928608a8bf1a1ca1e545d8c621a8aa08c8130a4a5042430c863105621842fd80c5089223a42eb84e6a46b1b9491a545b8bb61392a2cc9230d65515e4c1882b12d9515618a873f0e7a1ff2a29c79310ae1f9aa28c0410ad9513e491879681af503406b544da042057c85d544b929a194c11f40d781ae061aa24c7891001034e06980d90051511e9b2940d0b1a054c0c3856d014a01040145445814a03c2436c7fd10da1ffaa21c12326a302d49a854418a3218829fbc1e9047d23de21584490bde4fdc98688f711ea34dc49384770f0e1822a1fc7c10c4150f62c6859d093d44ae133912aa87718d43b15439918a0c3c9f8540d829e4d92974c0b525d122e61ee8143284e05e445c81d702fd4bde2b3940d25ed25064208940a86f129c274539b8bd61ffa822c153208925b629084a7089225b284dc521094e426c9cd543581ba061a43fc30107ba21fca1354338a7a184a457c5a90b662fe2425c84b0f2d0cce4578332a8631b743fd542f8b82151430a542d8d1e3832827c5a9209e159aa15c5430c25509e0a19426a85312e42f653ffa7fe05fa9fcc5f308564fe2a13c3dd0dd50ace12b825d05661f3440154258ace503419954238b1a3312959c8070dca4aca41dc68f11e119e6047849c88d716bc33c44678aaa119c4858913261e209441d896902ce11ac3ca5421817a05fa429c0e1024515ce2f984a720a61c549cd45698fda11a642b879688cf15542b9856908d2059c429883b104a25cc233446988d211cc41289670f290c2e3f6830b0c1119e62d485b71821124e2f985668907124c24185a08cef19e433b85a0a72717cc26393930acd507e1808b1aa83b1494310c6210c11506e3b38769163d506606f84b8a82f1d342f993d4a82b10ac2b254138ece1da473054118f26503e0dc8608861f0c3c4c348af915e25caa06c91111594fc61ef86ea886f02449f841ab886e06aa310c6211249502e184930aa813005c04a54078b4e4e6aa02c6e50fd9500e16d86e50e61500625780eb0a0d4ffe9de84eaa7fb0c7c1e048b580a622d29fdc023003202ea233c4670f294fd62cf8188a76f0f8c9db4d71900e365a6b7c7670f2535ae0ec823c8d3f1a6c34f863a9ad31ae431d4c37986e2e7c2d88d90986f16ac2d28ba0801348f42b090de8007002461b8805125a000a6b3c6f10dda18ea6b2c0e50305355e34785b30ece17e425384490dc61394481882b1182260c2ec87e69a7302f40c14c378006002461b8d390b8a15b42468661198a155c2fe87cf25c6010405d93210881118623085a09a73000c0048c370b8a06b426b856c986f35ac9fa8009055635bc00185c50d6a35c43b385a90c1e359c6ab8d390e9a359461b814911124fec0c14d658f8217e42f98555001205e41f287e912fe4c3c48b8563094e10ac6b485391ac94fee0b7803927854fe62b1939309914fde2f9930d2726158a450c56311421e3a9facd6b0aaa000c00485c5117e183c6b285090a6a169c6b485f708920aac35a8d6f1ae21a3c3b386e311824e964818981274923064918d3711d21e5c23d813d06e62302425c84b12e14fce3b688e913013f4e330843c9adb052c04b4d4986f61e4a460c06102e902fe22a84fe8013000c00485bf1ada2b0c2b6848d1ade10a43a185af102602fc6b2852b0d1e4fb449486b10be2359c2b6843b091a23042b787d509ae3f4c232495780fa052c0b740bf9ada00245618d6f102616bc00185bf091a1d0c69c80bf1ace14942f886091252248c9f782b10122255c3c987691a924fc61d0814d2625255e001837306f6255c98953ef8d220e3c3cc53ed924634dc83153d780fa052c9f25385811a05b299dc58b0b3e05ba81ec041087d2b76224900c941b17bc2d2851f08564e12242c0db0051) (q (ReplayFast.packedGroup 6 0x156c18c836c9277162449d557988b2017aa80c08d2a0253c2a8fc3cb2a3d55de250849b0cae4df2abac5bf0ec155ce710819d161555c6027956f8072025aab6c5c902de05c404883aaaad755ac0ca819d155d55ae58d819118e1558eab1893eaad355a40c8819d196155a655d819516b1226e2d4889aaacf559c0c8819d18cd559e5868195155955962e494e9091605baab1c5c929d212040b75561aa0e1f041808ffd92fe21ec1e049178aaa17cc48b49378dc60a1c39885751ffa2542143c767126d01de143847680eb01d400080768f231e442bb8798851b1484347828caabf259c1849506aabb1d9caadc6e30fda55664199436aaab17cc2d49554aaaf1d342d482eb0d22239647293eeaaab1a3c2158a0b94161e62433c76910ce509aaa9c14d011655461d08174a8bf10a4a2f506987ee1dfc0a683a120d1553e4f5802880ff052c03f816eaa9b32d4aa5c19116b91d86a74848d0ec24f3a458c5b30be610ac3a688b0aa8f551c0c895498dc62c9aaa3c6e318f95516591819118f14dee9bd94e8aa87171408e860eaa8333142c5953ea847508c0c4553f8f8a0fec3fe55398a4254e2a1dc629287554f625284a7181a4c6e070853b263554ee3b387c10dc64f1aa9cc5f3085654e207ac7c50ffa21b42c580f4aa7316dc359868f12d225bc98793250aca057c23e553785ca1062a9ac77f0ef20c5aa99c5c10a72183aa0bc5b7026e505aa98c58d0c1d414e09b9052aa5f038437a8504a64f1234a8d874308521e649938476aa5b05541fa9364aa571b8c287872eaa532a340c88b66aa4f129c37187ed1302260c491861b1056236c27287310e5e15fc2ba844f08a21a4434586cf068e0d2c3c993738e724dcc0e9552585c61062a91c5f9061220942ec9514aa4314f4042c0850c1d50562f99414aa3f0f1c1e68c74aa3b0b9436987dd24655466a8c8191032a2a82a8ccb79033a2a2a98cc5b3124634dc3cb87990afa1d0c3a68477182a10a4a7d5289a6324a22459c301116521fe0bc887e856702ac15946818b5a1a02146c5a70519414e2d3905284eb0f4c13a54978a32525a1f4c76d07d1332e0a78182890f162424344538b6e332a20fc41f08a5541e4059518916b1804a8343bf8bde0efa10ec21d1169476601d91d8915f16dc457551b8b7215b221ac5bb086954663e083cd2a29545e371945b0fd554563b387e8aa271ac4295892b11b61cca49fc557127d22c64588562aa23144ca87c44909c954362ab950b8bda4cd6056933491e7129c4795509894e5292a83c559084a172c3b985a0a9171f04a4555058c6e18e4319862d29ad540e2d885ab14fd5406319862d0d493ede7db8f5b064a3f82a7fc08b0d4d53f62de84449ff3108c2138ff8a9f716e422244ff884e18dc21286330a7a13fc28054f988461094319862d0b82151424c849b011e1a92a7bc54129cd50464f089cd0f825042a7ac09129e14b16962923f0e0e4b1a27fc0e10df213faa79d0a721ea0c7485954e38df2141aa08c9df13ba27344e989e1102616bc2f885250ece0f9431052ff8c6e18b497f509f8dc6031484f501d8c6e18e4319862d150a28fc51a8a87149a535ca1c50198be2504246ed01929c6237488e8203203953c621184250b92127aa77d4ed23d2099c8e254ed84c2099491354df8efe537aa75d4eb0a1a147c53154eb94da144c53054e98b7e15b2a73c423084a02342e4849aa9cb539440b88111511539652e880914bd538e80c9033228a07c48d654d7a9ae203440c94db0c7553862e58559084a1ddca6fc14d0b4153760c789dea9b7535452f54d9832626aaa6bc63b14b6203c54394d58f8a1804a69c4270ab217b28e5c2d12395534640a881314b5533e4329426a99b29542158a58a99729d4535842b150523be28a8cbf11de1ccaa64c0d5096e14021dfc5a50c110ef61df85df07794fa634c93e8a98f171435a54c5962238040c88c6a869316dc3b4814119960e144b3887506914ce6020865d2671530e0c98a96a983100c0ec836c9f433e844f74dcb82fa324a0f2c0c51b95070e33d82150cb2070c00a81e4a97f063c5c254bd8d9618ea186cf451f4a09947b941a183420c32a5dc6010bfa52e63d68822916b046c45a4f0d8b32161c0b7420f841e3c32a5bc18d171552d60cd8b64a967097431b8028a963063462048f78b6623da118c659046200ec0e14053844a014a78bc62f0db5083e1078f1704063d4a107c205041d52be2cc858702e13e860c789ce9e1b3d14786820b1f413db61e58b2e9e0f18043018f6d1e0e09d4139c27319253c1e7b686010c0631bc72281e787ca38b2029c67b00a6079a107c20f1e0d3dae33f81e29e7b015c0f043ed87da39d2784cf091ed63c340f88f449e133c240f681f71e0d3c2678482031e790a3e4b1828e8ea3193c39c87509edb180c7b68f7f87b20f4c1e68c6c9edb18043018f6d1c6e0f2c63a4f6d8c02180c1e383d119093c761f28cfe9e370f34616427587d60f7c63b427387ba39d207bc5ff0c02180c137840301ee09cc13f82791e3503de13785ff0c063dfc13a82711e3a03dc7b64f678092075278dcf671e3603de02b80a501ed0a3e025828f0cde074aa56c04f01dd0d162e587ba86870d142c08342a5c300bc97054ab91ce210aa54c5c50c45529e37487eaa94b112428984e6a9471b9c28c84e8a943) (ReplayFast.packedGroup 6 0x23fc9878923096e3034181846b182217cc3a695550ac64fbc3c88bfb08522e2c343853b0cf10c0eb108435031a2eccb1982d90832234447f84b7181a0c249db8c190efe180446b88db11a623d444688c302f2064455089db13b2157c49f8ba10da60924b23959704d60ef41e1868f0d121a2c37081b10606174c2ed891d0982335c217493f93ba14242908bfb08aa06aca64893e896f143c06495b28927240c48489230c7a58c444d4435ac422fbc24984350f8a1dfc1fb88030dba1bd475b850f2c823af43bf87c507ee575221ac5b71d8a1d9ca8d941703163af459c86910d1e33ec75281d905e606ac21a81c72c7501ee4a281db00f6036c22e805e892758ccb108bef2566589c0bc813f1b7e4ef475b877f0c0216dcb2284b71d7a1d34aaa813709263a9448584550a76217ca108504896f05e409f93bd1d6e12dcb1e8cfb0d225922b1ec179027e4ef475b963d2c93000cb23c6d304920b44399895112a62554461888d12460ef413583250f2112de52d85090a423a9405f8455035612dc4a2893eac8b36fc09f96451d7a1d3409b800327961b4c12490cb218e1f64866564582f236fc9de8eb70dda1f1430085572c8e000cb2487f72c894ef628780c902fe4ef4ad956498976000c3698249242257bc36d5647815e17b2b22c6d304921f748f9563d8d0e1a3cb1e8ea4a56736fc5f785b72c4205ec3c2882308063b1494187672a364acc1d994170d0e1a3c0c581771d7a3a9459c963d8a7616ec22a808f094158ceb198dfd079637bab19d6332c5606347385633ac560f14b1c87c50efe200c36e96212c521bd41e58eb70a1e5904b1e9632a89f1ca49c089550afa513ab21c6d30005590625385b7282e1d3409b857d09261394b1fc82b121d58f61e296292c720f2c3e2877f2bab200c37a8eb70dde180436e95d4ac771a1c347823f011e3a92aeac50f094e296c25d95d51d4a000c34784490da64e02b1cd6391ce20f6474d563987960f947625637831a2f42b1ac3d11c6558ce75e83cb1d2558c62c0817eac5f39c4b16c18d17c158ae5f783cb17c158a6b1483d5079636cab14ce7107c236fab13c18b167152dea5b8cfaabab06ac2dd85570bda4b8caea84b8ac4b063460c56239bfa06345e2562187160e445f7561f8c6618e43c19598ac3b18b431986a2a9c718cc2128637084e538a9eac5a927a9586e052804f01d93ef67b18f3b06463ef25d8cbb111e2305247dc2e711f50fc621585210d1e16a42fd81790f8254544bf89811306261448b8d3711b6075c252847708fa111c2bf83f102fd58665a18b292c2f1a3ca8d561586121fb2332c691050d010e0218664ac271a44a8d428d82c2059414656118ece5782b07c3912aa95836215960b849247fab04c42b17bd004e3e083e52a2a25fc4c0930f0025546e3b387c107ca1afa234c76708d24eda8e5c6d30e65125624a86aa83c7092436991ca80b71f2412e400f83c2078c02d800e825716e4246812b2a3513262458947088102be057825e898b13142e884c8ac0f06a41709146abdb57acaf656058d1e4b22b01c6911a05580642b86b2a56f122495b55ff89e217b2afec04f012557ee888815f20d557e660a842b17fd57ae0b081651ff552063c294812bd62f120a8c36706de054418c55f78cc201049be55f5a93243cc85795f3863a43a2af8c5870bd957be32d865d0ae157b6879815f209157ae1c28de0abd316a42d98ed6abcf129c28686e929121fb2242c50d28c9036606c82c081ab035424255e5835244faaf1c66303891cde4428736abc30e44a0b55df8d2a17cc2158a0aabbb09248e855db8b5e17c43a69310abb3147c2938b04abaf1d9ca0b55d5928a46aaae9c1370e9a124aae8c3e52615573e0a09438ab9b037c0c155cb886e252a9e9c49f27a612726a4c7691a91219e3b38866a623147c21593110c11572622a91ab299353244a247378e6e15c29fed3fd1135219e28f86208acb02342e484ab80fe0ec2254c37b10cd11663a18756889b1d342b3444b90ca1baa09ac4592aed04c612483c28027159409a8131122e23a42b184a90956113422587490e8a004aae3c3e5287d5716ac695c3928e05baae0c2d907921b9c20c87312b7f236c46b55bd830a05d2addc38b072e2ef2adcc68f118156de74b8e811be655563a69554aa3f0f441e58e369eff3dfca8f8c84ab6b1b9cad9937f0e5d56ce3739436ab631d94a1855af983a1e5aad6c2eb05ca0ac2ad5d2cd220a158495c46d18da21b3c48d55a98b6e0e5c3cb495b87ee416a47dc5290da6132439988fb12b5569e34788a18b6617cc215874d1141569640e904caa77129c224953aab47183c2c48504ab43062c6434fdb8ed21d9c7224fd59f463f543868fdaab3f47a43c5920eab3b2fac0c58c8aab37097431481c6ab3310942ac85a0a853008c2ae9428ab2f1b4c397559597ae31dc0c58b20ab27324c5f9818b1679564630085570f8a4b8a034c5bf00d1282e2d48a0a8147028c3298f16ab1f0a8414e8802a5533bfc0ca8cb4a4cb499487d832725515636a7485bf2b1704ac24641858b1a0612ac4c58b0b3e1dfc97955878b0a164c0b7546fa8de561c1338261241d561e9298265239d56160a3812eab0716142c98170a5cf162c97355818296017a4a5c5c9011a252c9c2557fa6d6070433187e0aafb1b8c702557b8b22))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c995938186e60e545cb8ce2a6570c0c9518e292bd2382480ed6171bdd3b7e181926b1dbe2d8480e83d9071605ec59581792a0e55844c3956b0ea610dc573841905ba2b3a80ecb610ece0e2c25d8b45116255d45ac4edf86063b7c3c2808d0b9201fcae5816f027a40741d84edf86064a8c1c58edf0ece4cac76b889b12ce0c24a838e7ca6570c0c9518edf0ece57a41c588b10d1e22847494eff87422e5a76fc38b1dfe555476f52a3a9d2108ca42526b96723b146fe830324d63af43b395a71d4a1e14ae58e711c821f0443f526b94b65212288c401092749ac880832322e90c0e1818511092522ee45d8290979b248c44d495592ce226a288c191002614445f9881d12aa25763088be692ab004c4aa8bed085617cc34788fb00052556009851127062fca288c01312aa2fac28880c50ece556c1f28bd687e30f941f8495580262554a998be692ab004c5dd85b30d1e2f5c450c76702f20f943e0951b2a2a25fc4c0887b12461e3c19083c089270c0c00993811142124c54e8955103a143c9c18a9f12ba184454c495d8976118c347842b0a964b244ac92ba92ab004c4508493153a2a941ec89552546143c37187670fda260c415900d0aea2604491878526561e4a4aac0131142124c54e8aa512aa2a6428786e307b21d9c3f68983105640342ba898112462a441c587930e8622124aac3d90ece2a74371806512d917862fd81790bc1124e009932112aa1f1440e86b528ce184c2c585a30a1256943fd83c50dba25745fb8bf9177a56ec5ec8493096e40345d6857d12b6226ca678bcc892705e448184930c360324a138bad12b62f324aec68f12ba0e2c5e084a7089213944818d3708ee10ac5e1495d8d1e4f242538449289e139436689030fc2248c4ae53c9981655545e0495580264c844aa8bff17ee1d9c1ec850f0dc61fb44c188db17324c661729596944b0b941434955802614844aa838b17822ee4a9d8bc892ab148434785b312aa1d9ca8d86b3144a2f724aac68f17ca2f241e5931911aa54dc5d248a18026228454a93c9154a20743e287852a661ad4a3386131532162c2d18a9f0a121a3c21587fb0dba1bd454782d9086a255499593eca7931d9ca83898112464f224b2c52112c94f26a998a990d664a8e1c58a9097631b4c17295ae9143004ca19881d28424c845d88bd917be2f94347876711422ee25d8c013264205ec1e594310826589c5d895baa53f0bcc2014bb18a7a183c2c49433103a4c84a108bb101c2141436e843512a2254c1849507182a57e45d285f30da64f225d8c68f0976100c5d892a30856256494f56278a4256eaa18c3cb002650cc40e932128622ffca8389870ea654dc5cc5431a86620749909421115e1a3ca8d8c152aaa2f229c0c30300262a5c9c0962717d54e069908be70a421a3c25384492c562fcc3e2881d0d6a590c2c59431270158ae9908be70892129c290868f0dc6590c9c0562780264c845f3868f284250cc5f6881d17e61d9c4508bbaac47170429c8614ac4314a4b07c0c52ab5418e2b1890f261e4c944b49062abaf1a443c855d5a8ce2fb2adac88f11ad56563478452ab27189c37d553d8b721232a29c391070a375aa28c5c10d69505e29482db2b6904ae2dc94510255004e0c68012a77b259c35953279a7634fc34785210d6610ac823401380264c9c1c88de6893319743298498a64f004c0bd8de7264e39d4a299594a64f004c0bd8767282e39bc2dc9595260f1d9c9908e690c1e14f43598e6d144b259c47f896c80274c9c1c8838502f204fc6eb8013103a256c6cd9307144a289e0c58b02944b50cc9de8df88027289c5128e010f820f940c595151606260c990882b1bea25b40098df9284237ea993d327103a514c9c1818b0c222c0c59b95551661514e3e2881d0b6e4c84a198cc528ce184c2c585090ff61b74b2194532a7a129cb20944f0d1e37d2a9ecdf92aaa3a82a29cea31d6a1a3c253944ea64f4c9ca29551d846a0ecaa29c5b702f6062cac98b030ece1f041f294172a2a2cdc4c085b9124654743c95327a6424c9ca298df51d46575c75454538b6e1a3ca8d8e012c1e3b02993d3210b6e16e40d6853d264e3aa475087670f821b8ca29951d8e861232993c5b70d1e546c2dc85b7035a1424347853d1d761124993482f924634dc3cc882f08ed53263bf83f7100552de29486d3098d004e21585f30aaa05e409f85b70bf61d9c00954818efe1feaa10c53d03594c1e6f383e11b35216e42d8256a5671da41c0879293b7194c35149d985d62e2a49fc4a7122d24761e596348cf30b641728d3080f701ec014446b816202d44a24303ac5e0c0ca40867917de2f14b158bd1284e21d4468846a8cf30c0ca408679031a37f233cc18d1c821da4a13941710ea3af44b38cbd0e8639043b488850d663a92181c3032c5d122629d9306886b1a3c29087308607588c0bd8435031a546418184352c4206340bc96330bf61e142448c110aaa17cc3a6955517f654f42f08c190f8a1dfc1fb891d0ffa0ecc3ed92808bc31f042f095068913588421a818d060658cc25d87850cf230643e2877f07ee1ff440186f5181a143c48e83b3296e49ec34885470fb649f42dd8489088924763bf87c507ee1ff4179951d174119e6a8389870ea611aea9b8ba0860710d4b10818d2c662ecc0c88aa105b2106446888d311aa) (ReplayFast.packedGroup 6 0x1a3c4c08bcd1be9337e7ed8e012b4e3aa2176c10d11ca138c3cc8fdb264254cc1768c1d19be33dc1bd8e3d03ce588266fce0106f63912176c303021a54cc99088e509c61e647ed85a90b8a337c4b98cf705da1d3444d809112d205bc9878563085250f4343951b1c5a339c736497396062c540a1943916410bb6181810d09c616a42e2860f0a120bb44b94cf79bae37e4673c3eb2c41337e08695332642239427187991c02391459e8ebb018a22e473a4799860604342e2814d0f320dcc0b84a2b9bea0e3c679479989c616a4181810d0b8a183c3cc8a2b0a8a554c66f930694571e64181814d09c616a408685c5145605c41d08a2d19bf546c562c6910d1e33ca516ce692aaa379a515c10d0606171430784e30f3216a42849533086e25cc1768ac92c262c82176c6e30ece16a4b1083e51bce33bc3a682ec92e739b4b098cf68f33138c4728303021a17143078e010f322cf42a295551d511e663a688e509c617cc2d48303021a1714307850908963aa4a9984371d7633fc25393ef12d223d4a5b80028ccb58fc2b145e1894e0bac34889368abf064458f44e391ca0c0c08685c50c1e1424271839507020e2c2af85e10cca37643cc853d1aae37723ccc4e307020e2c47283950abe19946ec8303021a171430785e109762bfc2a583f11ba91996181810d09c60dcc128c5c504a117861b985c504a237922afc10d06064c84a99855f0ece0f642f0843715fe58846ee45e199be5884562455f99ce10dc6f244e38b520c0c08685c50c1e14242f0853d09c61e643a6855f1aae1a3ca8d8dec8abf0c0c08686650b8a183c2f085450a7a138c3cc874d07b21d9c2d4855f0a1228b45158dd91c0a55f4aad87ed01922604a9389231a6e0b94993479989c60f643b38303021a171430785e10a7a15142d4850908961e62271c303021a23942e2860f0bc214f42a286650b5215542fd84e32aaa1a3c4b98de51c3e04f43b48a0a89c716a42af85551daa393c3b483d1028635f427195b68bc316a473c874d0bc23b7c0c88d149dbf39e43a688e503222c422f0ce790e9a23942f98555021a54cc76f81911612129c2f08b009dbf05eca624e7991ca16a4181810d0b8a183c284817b1cf2112c76f87670f26259c18495072a893b7e0c88b489cf316a4086817b2a6639e43b383d90f26259c18487ed2a0e551a73cc8e50cca16a40c88b1f28362c443c9896710ea509c5974665860604340a6866512e717144b947998f26259c18487ed2a0e1b8c73c466591ca16a4181810d03221e643a68b110cca3456582868f2a362c02332c5c50c1e142421b9533158a2c2417586648f330644181810d11ca16a42e2860f0a12112c3cc8b490ece1e4c4b383092a0e2c8a3ccc1910606043447285a90b8a183c28484372a661e643b383d90f26259c18487ed2a0e55223ccc5a915a61e643698aea983b2c0c1bd8b14941711244254973aa8605ba3ccc2eb0d221e62472c10d298e0c0a225c5f3085625ca086c44b032204322b1c5a90be6158a3cccc1d0f3121261d08ce285db1a4417688e4821b0c0c50585c9089603e46fe8d150c021f1408684651d7904361818a0b0b9237f476f8e710b5204342548e40821b37f468a8303141610dc3bf8303029a16a43e28a0b0b9237f476f844b19f614a417693ef0d22259c4b788ff1092236c39886dd299236fc06184b7021a3adc0309587235534561818a0b0b923b7c7388ec52c72345276fc7430e9a123475e4d1594160c0c3e095151302186ca138e41124610dc67d8d05871e575a505cdfd08963a942918a0b1d7a17cc215874d12e71a3c4b94a0b860612ecaba48258b7e56344a384aa8897112c586844b104a2c6c59c83810ed2282c5ac889b12ce21d4a138b2a904b112c5868303029a209421b844b14162d643a68edf0f8a2094300830309762b3c2e4816f011220b457393a103523d843ed8f5c94170c0c41285c908962ce476f8785091a1d6c586838b1416341458d83ab16560c0418a87db24c53416300814d0efe558a505c44b0606209476f89b70f0a10dc04881ab2ada56440c2482588960c0c25d9575167220941c58b0c92e716cc8314825961a2d14aaa8b5889570534aa8444b89560c0c4b9844a89c705e428785fb2a6e0b9446888d710be209446d817f09c6565a4b9ca350ac912ae181844b0f0a252c18184ab089610dc951838b011a17240b78a0b123a04f468287691136259c4b988750ea61baca9b8d5e9a0b1724046843700fe28fc1d84bb18e6656fc20c444b89560c0c225938109760c0caba95e9089612ac7048d411bde38842158bb11dfe338c34a82dd24d623544918d370f2e15f42908476976337843b4868f0a422ec2225c303095612ec1c595752bd2112c77f8d150e9a3414aef8d791cfa0b7493588d512464fba682c38b2aaa341268ac38b1dae36447498d150d2a0b7493588d711b614848e5444b87162474505932b0ed2050c458889b089639f2995d5551c95282e48e838b1b223a4c72f81430dd621d4468953689570c0c505808d0b92296c255495590ea2552505c30314160dcc5cb8cfb071e37f2505cdfd1d4a12ecaba8ebd0be61d3421588b114161da434a8e411dfe33ea935c3cb08313b7e9358edf161a0c0c9f6932aa863115429d9576a7db58e4714938506e635046f793c9aa0e4e0e0da9536a657)) (q (ReplayFast.packedGroup 6 0xe441cc8cd89b8f2e140d48bba9a03063c608c10d1d5d2ebe017864b0375282e29e930493b7094c4ed93030fc120e62158c10904b0b6447843f190722ebc0ca810d07e20e041c580b71bb50fc60ca8baf107234041f888250d1e02dc08685b308c6371c2e295530c1e4dec29e8a0b1142395c4aa8eec941716cc2fd8e2f1d0a282c7414dc79de2546c743482587e206545d788391a02531c05b810d08c63a1c34783cb104a394c3b4942710ca1aca412d069104a371c77482d91a190fc60ca810d175e056468085b302f60fc47308e4929524072724c5b30d1e39221f8d4c707e1376e7098ddb1d931714aa94e499bd6546c70b4baf9a022ebc1c58195031a04346d5c0b7177d2ebe0ca818d021a2ebc76480b717361d9c1ec82e51a2b3fbc3594d098e9a0b9468c4baf831a06540868d090d1e02dc5d74bcf83b6017a5d7c195021a06347248bbf103a519c30994331da2142460089552b822f3c4ad8bae9a132f845ed881d28552e1e1e88daa944b1b4ca8943f1816e0fc4709491d8d1e3e722b6d58b0ad920e641c8b871a0216cc2318195123a52a42e294c70c1e142429e810d144a33761c58cdc944b04341588ce71a2228946844d0d8e9a346248ec10d016e343241ccd0108c61e143558839072a1a545c3817b123a1004a8f83ab24f924760ca83951a021a542d9810d123a1d9c1ec951b0f2e259c18487ed2a9652a42e2860f0dc614f4741491d832a04340a683951a02118c68a94a90b8a247470b95c52aaa3bb268ac195072a05ecb1c8a871c525214aaa92a8923b0f2c1ec810d1d151afe3b386be907334042318195170e531c1ca86950b66043468a891d2a960bac41c94cf08321d0c3a688d50eae248c76b4839872a37841c1883924d534565c38195021a3404a6387c5072a1a543bf9527016e06547098d152ac5549e0ca83c5079610340be962910061bd436e8e8f145b112428a8a2c970f549c302818d2a8e043405b8b86aa8f063468084630f0a549c35586050d2a0e5408680b7016a0ecc0df8bbf173606a48b14ec9821a02dc6044e81ac122f6a723c38b072a0e5c5c04d01aa8e55242e28d012642531ca5486052aa63a040868e771d9e391c0bc95611c053406aa495470b8a183c29e85092642531ca548605021a55d46b98ecb1a02339c7678ec905ba16a41ca82869bb30e041c58dd892ab1da44aa9426aa93551caa69548aaa3215c44d554d832a0434951954d2aa255ac05b8ee91ca612a62d4874d095155ae3c295caaac7343477495558e9a533aaa8c195021a02dc709554d821a552e05b8e86aa3f0f64a8f5549832a02dcaa44e8187960f647405549821a3b32aa3d527264218140c6810d016e2fd2991c74d0ece4c8ca8355458d6a162cad25527832a04340c680b71809533e17586911a315316047892ea983076cabc54b78d220bac398544f86e61e5aa09c6570d4911e6224850b08f14fbe9928cbe842737d466c82131bad4fb63738a2c90b3059c42c8cbea657145422480c926554ef62db83850ed2212a4bec53712f94ed61f08dc2a703063c5f4478f9302248c3c74e59871e3962995c3e10dce4ffa993c04f0051084e2d982129daf57a472f82131dad4c1e26b903ca0c7150c0d64fdba9820daa76fc62d005136ae1ea8daa887310e42b84e2f87e238ba768c3f118053a36ac782f68ccb10ac3328add8a162b7273cc2ef05b22a3a730ce17298a38a4a548bc89cb31a543c84e4f886653a2724c195031a3012703c5150e61377e49683ac9a333fbc3c84d15832a06449518b4e9a071aac9494cf7920613aa673c6910d1e3402670c5350c1d337e2e2860e979b08b44164a0b8aaa1da40a18a0a945b1cc49bf84ea91cb08d4355482f905e14742978bf6905f2a6428a8a9c89e715e49da44e389e61682225c68f0b66248c417857d0d650c0e290844a85db0e041c58397176d0436181810d0b8a24b42b783f105da04341818dfb1cde531c760876707ca138c75185b30f331a3c45044e3a64254cc59b96211d690fc61768303021a1714307850909760fc427194c70f321d84a0988e50a7a28b45e68cdf1c4a381c6ab8e1899bf050ca13943910ea4ef476d4bcd9d2e2f3473d4a2d9cc239246ab8e5891cb12ec181810d0b8a183c17683f109c61e643b094c711c91e66181810d0b8a24b42b78303021a54cc99085c50c1e0bb41f894c70a1205eca098a2d02861e640c8954d28722ca2516ce611cb22c641ec960e89c70dcc1c0838b1bbe53a4271803c8bc30f2c1e88dd4807b53a4ac6803d02d9138e245816c87e30bb4181810d0b8a12ec0a684e32b8a0fc4181810d0b8a05342f08973874205c22f0c303021a531c25d85c5029a138cae282ed0c1e14242f088e50a7a25cc66f8d1905d628b266fc5b32a362f366ab8e8c945b16cc77b8e970796106446a8d37197e01840b749738bc23b446818edb094e0bac49b48e583222d745a185b32c310fc61c583f12aa61e660c88b0a8bc31a3cb0144e386060534176810d0b8a183c28493212a6610dcab283f109c6064456685e116a9138e181810d298e0bb4aa543f1872a0e2c67041e787d6079a176c4e311ca0c0c08685c50c1e1e647ed82ed19be28b45e68dd71bea0faca438de71bf214f41f88972979b0decad38e38945b2394271879905da337c7ed85a9145a1f041f2951b0fd2) (q (ReplayFast.packedGroup 6 0x34840cb8ad5016e3342690c003033634c2225c1ad0006112c694854515aa06440cb8c2f171e0524ab2444b800606b428485b9100e34841c5844b1302541c6925555821e029404995850051553630194d2aa971d847dd554991fe0c24a4555478b6e0e5c3c946158b861852aa0c5cb0f6d54e6025827b03a507e689e916303f24462a93d0a9064e459aa90c2ed25d9547e3b6834a8d8f1b1c12c55178eda20443105513abf2302288ad115253a0ca48cf540587ae5012a86c80b037153163bf8802a91713ac274857d2745520e06f9520a8bf1fb441984eca8a705240c453aba7560972a27c313062a007c31881e8a82b03e4515852f1d4933466688d35100e1d9c69593211a5250545c7944f1a5a14f40d681ab1a5d513e29088072a763492a0ad3211a52201c2e28d570c1e14f46964cd19a562074a6386b50f8a519ca1788af0b16184c6978d290ff6142429e868f08561b746968add08923342332c6dd0cc94faeaa982b0a7c30f3469253a9832a000a9d2c43705614dee4068ec0a60b1b8c73a42cf81860b3a981c81d2a814be628795b29eff547c7bf52a98b5e57a294ac5a728291b26087957080ff172403f40af8d9202ba460c5b31181426e224909a88cf16d42334d578a1e355a935c51d27d515ce28a8572a3972034a4148618a2e218280ec6052a092006406948a88af115c4004f9d8afa1fba76bc5892751396640c8b3a9caf20644068b3c9c93194c33a863a9c5f1dd43dd4e2da7d2091221cd3610872071a6dbc7ed0afa545a6b7c80d1d8d084e29582129a0b171c3dc45bd8b7a1232226c5af08993406a298bbb06f62f2a67cc38b072e2efa679c38b072e2f22673c3e11c59117e22f86fa9823146c7504a2b8a5614c45984971829a0e847ed453781c214dc2578502927b1d346a4444d8bde11323b0c55d0ab60c6a358c557094653a21b4c5ff06d11abe98486a28a67238449e40bf895e14cc05f42cf87c20b3c34dc2490521158e9ed948c88ef1a3ca8942138a323a820dcc0b701ea0fc42fd821308ee06e42d9869b1d5e3ab42e294c70c1e155475985090a7a1d9c75584490dc656e49d243038e9a0c0a0dcc21307e206e4990810d1d3d11f62c9814b0d5d11de10980f507e216fc23b847d0ac61a6c7578e3b298e06b41bd8eb30a1214f41f5844b1d56240c4c084492a2d1a6e109810c8ac703d42df81b926421d8223ec0f50b7e053423e84632b890b5616a88f088b7116c2d0447d81ea16fcaa983f10372531c99081ad1d523a7c6798a2b0a1214f43488ea1094e24dc170800288ef16fc6fe8df7298e4c840d68e011bea142429e8d571bf1084e1f88c1108ee084c2b1821308ee304430281b90b5e0fc428f85f12bb6182471f89290ed20deca2c421388ee18140dc84630b5e03d41f88df71bae147c2f887690c1224a44918213172e0dcc3594477982218140dc80f507e211dc23e8ead0e9a1a6c72c8eff19e91a6e2f7897108161ac223ec605037230441f880f508ee576c23e8eff19f111f634785af0be2147c71744778b5e37dc6fd851f0be210ac30489291dfe248c69b8cd90d2a11dc34d847c982318140dc80f508c655d24aac6e300ca40322b1ce3b1d5a0dec2b1492b86e605b23adc14d02dd10a62f895e683730fc460883f101ea10a40468e9f0be2022c95181b8885303d41f884291d3e37dc4958eff1c760dec9518ead0ac72554735442981ea0fc43ad8eff19ce34042d785f10a4a18244948923124e23d4492887501ea0fc43c28b972ada0dcc2b187690f2e1a1ca1e842901ea17242d787690f2e1a1c66483f10006395ca13889b1cdd158e4948923124e4c3c6eb8e3f0e9a158ca2f87909a0337d471c8ea30ed20dec3a6901899cf4a8c07a475b8be20fc43ad81b912571e1407a85c9129d06e62d78df519e63a8c724874d0c1206e4682475b81ea1e142df894e8e531f0435f469f8b164f8223cc9031a6e11e234dc0610afa513c0b644dd8d220e0a263ce6f07ba38fa25bc4b71c72256c6db44338e8635ba146c541011e11fc219875b093a1a6c26e869e83570a34a9c40f581ea02dc1f881ab17e62fa43b3810d0be214942d795c717ad06ae1f88d012642004c74f8eb30d1e39ac1f885b7114237da07acce7016e1f141f880f50c0a4c8440e86b52a8a0434a3386132866162c1e28df717d23ab474f8e6b1d5614243fd8391027e05e422486dd12aa4ffc71d80c912b636e207ac7c507e230442d78d0117762fa42f8852528ca24944938929125621d447f88f5261e248c46d8f9d17ce023c07a8bed0e9a158c6a484291796000c36981ab0d0e127429d8beb094e131a0d5c7291dae1cca07acbe91776273c3e285bb17ae509c5e581ab0a762fac25b8bab07ee15bc07a41ab8efe06ac2dd855717d2273c80e8bab096e57245f5501d8c025324a8694c49f3b0fc46088d0117d214942d794651256236c492887517761f143478bd7284e2f2c00185250be21b4ca8987291daf0b4436e94c9175534061f88d009da3076411d4e579bee37e42f886d32685392629585251d3d1b8637092f899cf0fc46ed8785076639243029321021a395c40e80b71d3e339c6fb8eb30b6622847354e578f0a1aaca158ce72529392605b83f1182216bc0c78b8517d21a442f885251c5f182449588db00060b848e54ddb9bb62e141c78bba9bb7) (ReplayFast.packedGroup 6 0x1f64a9e4b4d8222060a3c7c7670f1e57425a1c4490a2e03149ff4b3780f202340b484608a6700b432084730ac210bc299869695ef2bdc8c2864922ed2bde328864b25712aee37480c7273e1f9a54fc8ff061240342be87e6896312c459b44b386023ff446244b189662d6455d956903362a7c2588cc1169a0f145858b4316b6205c2d7838b15ee106446c840b28c12bde259956916b2066c54f8cc116522d741fd82d915ed2c664bf8981130e21ec30d8753077a2c641a14b2989662d640cd8a9f2ad22d0c5ad85af102e33041e284b1169a2aec3b38b290f8250725a1c4b32ad22d640cd8a9f19820f14adf8b5d06b64fd2566c6e9094e5224a534abb89662d642f88b4289672d544028acd09662aea5aacacd157618141558b5b096204345a64b4389622d3258cc27108312b9605e955c959b2b945668b4295cb0aac5ad8815117e1704a998b4d0c1e2d5428486b516ba52f4371898311b64c645724acd89620aac5ad8acd163220541c087690d66259c18494bd16ba570e2fe86b5103a16142c5858d2a16060a566c2ab16b60554a969365236e2bdc1e28b5d1652541c40589870ea62b3454f839705b21062566cb2905562d6c8db8b5d2a0e261c3a989811246202c3b3815526ca0f14585838b159920ee16c883a959b1acc20c8b4305d62b32adfd5bf16b21dcc30095690292060c8db8b2916322c2c18084b11036542c40c954aab7f207c496556faa9224929facb1916b21db440893f50af22ca446289810c364bf458553f589622d3429285f12a2e1f0459444b189622d749fa8b5b15ca2cdc172880f2b7e2a7cae1956919820f14585838b083255bc46855c38ece203c45f85c51686183c2d9868f0a1214d45aa86e3050e1cc4204961512a156fe2588b5d27ea2d6c3b38b37101e0e5c0cd8b59117e2d0c35989672adf0c24a5ed50716514fd659b93f5153e066ca5e53f589622d7459b8ae516522c2c9e7835b16314f3e1e6880f06ea4e0e9c188c4959b10dc56641b5836a2312258cae5279e2bdc594824909624f2c59b82cd27ea2d6c40d82f923a22064a5ec2ab16b14fd659b93cf15ee12c49fa8af7166e2b941668b2927960924a5e8af7166e2b9416682f9102a4742a5ec7f705f2471a9fac3c916514f3e59b93cf15760fec6608a9f2606066c5ac53cf832a2d6440e84b3925a063454f44b1966e12cc40e9569166e12c4259881d16b2066c1fd8cc1153d12ce3e284b1166e406c3ff858b07f61ad4ab444b189621f1459b84b3103a4f3c9df9568a79f1f142588b3715ee0b645948601163217b42ae855b06362c2c18082f91f2912ce3e28601203616442f644b1965212bc5aa8af70dce12cc258825f166e2bdc16c8ae505f209248e64d6fa7ea200a4a3c9470ad9345e329833c89b705549b2448dabde15c424684db0b764f3a689c5590ab6179c2f494bc9a1f195c22144bd897a11bc2164d0789061aaa615cd6f102a204c4038ec495a338ac70088171c510a3e14781ba940b3a9428b8eb6929f007400b80968c8b007400b80928a4f193c1978033037510ee32281ba82eb07bc0dd403d807a2e340ba8ad1032e33f20bac03d171a33f40c68c2b140a4dd40ba8d1b007a2e3467e93211a0e063461594831a2602dc687850b094e11240d6860f1a2e16342f98183017a253c2734175807a2e340cd8cfc807b149c68d81752ade30ac67e803d0876344aab7c5271a36065467e535b8eda050c6b6c1790f820c044414d1f861223fc371954902fa36da293c5c502ea531c6628d1f0c1e201467e85090a7a149c6898c2b0dc635b2330c04f2889149e2e281751112183a0bacad119fa19840ce81911a26346c6158cc10b8a531c48a81490a4e0f143078d1f100a02f42848ce505de1b8caa488d108320dcc1ba817519da013ca9694449c9f03ac9b44661887619826b6cd6d1a1e393c25384e915ba0314683932115a1393e47f895126320ac26b6c0b703222b4201ec19b171a00f40a4897b1a2e060c68380b70bde02f42898d0f094e54244a7c901099323d4261443b8876149c56894831a36066c2644527832e13269f18b8c8877037c0748ad1033a065c68d8b8d0b8a54cc0a4956f02dd00f601e8e4f140a5214a74843b0b7e13242934661832230aa293c1711ada05b2264ca05290a2b44adf83aa807b1d5ca7486610b7e00f468d81ad0992253a01eca05007a56fca428ad0807b0eaca74934519ca343c3ab86610b7e05c40b6803d028e0234264935b15a2149c92d55bf940a55dc615819119f955de0a685bf04aa33040c1834d02de55dc0279554aab7143caad550b8f8a542c3fd55b9869a0c4aa94d529032e063455455b7ab6e0ca41919262ab6f43dc18e90eca36307c410191b0ab67559c62e8b03032637f2ad7cbc5152206745dd55a78006065c0cd8ae6a7a7569c9e98550a83f2caca0f8b0ca98754645b794c317dd569e2e385c30aa13b0e00f802301e135be6b7880f10323c0a6b7cd6f1d8525562878954aabb143caae55a5862604b40b755918dc65522a07c5af281d562e9b6885d1ece187c0d254ab8c8611cc03a94ab08593b7e3b387691bc9071676f81c4aafb37846d281cb19c502ae0558256aaef16fcae144c38856130a42dc60304ae1b1c19b859310b555c60bc814307ba05faab5c643034210b44708876aac7542c9fa4d218006)))) (q (q (ReplayFast.packedGroup 6 0x115470d8a3502920d8c1d385cb02de0d6c0c180b712f6037444494851c2638248188f3d2afa3884215850b23751fd616982e91b4a0374586468181d60ffa22ac68108aa1f8c0a4818301d60ffc66046818d0233040a4818301ca052c301825502de0d341ac95852b3200e401446818d02115431f85cb15da1fd2594c19d133d2bb6408880b1c4d1fd62e586810292060c06f863f0fea3b7c71347f58b921a040a4818301be18fc3fa8e091413067458247f58d0211540a4818301be18fc3fa87c1160206746f747f588aa17242df85890d0205240c180df01d618fc05e8cc1078a54544c18985112a102c3fa8b0d16022ca457683bf0a1257645838a0915ae1b7434dc2cd0d351fd64c188db112a16243408cc108aa05240c180eb0c7e02f41e2819d1b4a37bc16b87f50d1e500a3fac5090a46384c5048d410dba1a6a340ccc108aa05240c180df0c7e0f146fe8b031bce1f041ad8dff101254544c2840b0d0216fc2e48dfb1bea14b41df468188aa330431f8dfd0292060c072814b14520d6c6ff88090b5e379c3e083c504aa05bc1b983a1069a1afc66c95850d2a00a40448df488ab115470091b708aa1a042e481490306037c3fa80e50296345470044558d0217240a4818301be1fd4072814b0c7e115471491b71a2b05bcab680890ee600a42ae91aa88ab1a0422a85c90292060c06f87f501ca052c660860304aa05bc04480290aba56142d0834d2ada1dcc412c19d16211a060a4818301be1a043fac63f146a267c0ce8a288d0320946ec8de5236e33040a4818301be03ac31f83c51bba1a047048da5161a37f46f08e2705ae1da41c08d148d0333040a481830fea037c07280eb1bd21a0476fc19d161d37a66f38b031b361f7416d825705f2000c0f182491bee3dc41b44681a36e037c07583c5033a2bfc5828aed0ed20e0416c8fef0d0137964028dd91bbb46dc0a4818301ca052c30187c526be16142c583692a1537660a481830b960d8c0b783a70d9120960a4818301be2c4431f8e290dab0674700463fa98e337c31f86d5104a387a36ac63f298e171466f888916220aac49688050292060c05e86d5117e368470b8da9282e1b4c6a246d58bee18fca638e010b8a337c4448b1105de15bc7128555055638ac284892d100a33041e28e0d285a11249f68da92a5a3b7c6f288c10702235420c463f99be1b546ec8ddd0ade14d431f8e188adf24b42e2856e9bbb55546ecc6d5055656c4496880519be05240c180bd19820f1445f95332aca3844aae8e188dab05240c182ab0daa01fc9909533288a36860a4952d2ad924ce0c1860300420094b0f952d01e11b5666f86d5104b14d443c46d5855656c42d48cdf0a1224b44028cc1078a18fc7028df90d1e20946d0952d1bba37b41c087288c7f0aacad88cdf0a1224b440294c70292060c05e8cc1078a583c4c189871056225446d87532aba1b8c27584e9089211442568df51c0652dca548b0505de1cbc398863f1bea02f41e28de91bb236741ff829305220cd47fb824910ee24cc36a4dd9878a54b46ec8418ac1f1d9c1e286e30fd956c666f8509125a20140a48183017a33041e2960f117e54cc70a8e1d094e1b8cad884e8ac1f337c284892d100a05240c180bd19820f1470595550a6a3874371844909d656c641589830fd61f046f8555599be171444488790a953f6638387191fb14e8e02780392aa921e60a4818301ca520c2e2887902dd4176a4686e9124a23fc18493a32a2117d62fa905d2b6223a2b04c90b11fe2b72b01c7b30f6e4fa41d4539b8dea115e9cd8456abf3145c92355ef807605b2af4d3c11101579e40883d7085148e62159238abbf1b0c25c4acd8be2143456655bd8b9602c405a95bd113e051c1b155db900a24b23f7c3e30dd21f043f752c3846a1a9a836d06d25b211cc96155d790161d9c3f65027a3f211cc813456987ae1ba440587670ad157261fd80eb100617ac283859d03114c4e0489312a6bf05bc01c80290aba04bc18a956d0f961de42d0935f0ff54f1645a8a5e8297052c9e253d58e9a0e449ea4b7f8d222dfa23fc54d08fe153aae3c51d050d57163478d18ab7f317c2158c64a9bf05bc1198170a97b17cc9ea546193de043452a541d8d5608d4a05c23702d94fb606393ec90c321840bf53ffab5a000c9fac2e105ce2b229f0c3fb19814e7e30084cd0f8a17b27fecab3021a2cca6d6c38b06ea2c72698c0ad01e1311e0c889fa970f2e1c6988c6d0792311a698c3c7079e31223f9c6010fe64b8c69085ec80df239c421806e9a5f1804a6f4d2d829601525c3c3cb170d307660e8b3a9a5736bc62583dd1b5934a6691818307f9348e0a6814907f911f60a3847c9a431b0427784b899a31d9c44d49699a62112e668844b171e348469985c30c4625a2690c44b1a422e3a668c44b171e0aac6998cd112d32b540cb80028897112c1558d32889725a42258ad492d352a4668444b9ffa348c2e28cc50006207469a83d3070220143078769089634a429c88bf032234b46958c2f2aba130e05e93e288970bbc2258d2f0b52142434786b3050e1afc4b48d2d0ba6176c47a8535098634aa7fec5c5198a20141558d33103a34d4001876708962d7469782b10b521a441ca879712ce4f84a058d2496bb05342e2897296b70e2c1434b598d8e4f2c3fd44d58cba13542a3843d28ce) (ReplayFast.packedGroup 6 0x1744276424d84de000c7678d8b11021b743b987c50c0246cc6a883c51abe093448187e10d721bec33a87b30b0a171c2f68d79094a1454a87424d860205045078a111156186430d893525fa0cc42bb876b0ede193c0b392e110d21f8431286cd0f8612b412683bd1196247a767c8810de2284c376824f0ee61f141fe95a701be1f840c1858d0b26523c1b486da999b3b3c2898ccc9d9f35e42868d729a67000c155819b1a812e3e69982ab1a66000c1d38b8f20ba3b3c8ddc80f000546ce09b8ac31b21417640c80029dbf066c5d24b8f92d2066c5c74d339dbe25a4699881700053b7e76f905d23572054001505d8006365477383fb204f06546214ee79dce366440b8d969dcf202c4088d949dbf20140018edf10163b9c621892d1e7b06345d14ee787ea24541d64edfabb60eb41fa83f7174a06346224ecf9b2e2e841fd94b09d17063462140cb8506012c99980cb108e21f2712c4d7256d128e02084a3274101be02380310c9211bc25e80ff00dd388e0d180a1008e2482710d2e7068938663ea8e17a742383e26685ec853f044414f82f49c0b11cc01886d32ad5380e024866d03fe0752049c05102d2024a6f6c26f1bd3047c17c4de5854a406a6e4c65708830104220888526f9368e11a82fc92831a5c4a080729b3f089c19e4d9d8e7e0c62418c561006a049e0938739064e20c2688ccc127c6302606e83fe95ff2c2c7798aff18122ca666093e301ba0d6c1ff4aff95fe2c2c1558ef294eb29d447b8ca6961729d4653819111ee2d4a53acb2918122c2c53a83411a2203749ae4d11965230241cb8dc91a223bc4a4193211dce3b3c40a85150d1e57047454d119652066c6044b298292367477888171982060c70b838b033a2d4c06e83ff16523bfc6884d9d8b8a183c2848915100a05243c28cc10ade555470b8da11dda14e46e48ee70dce555c688931307420ffa683c34125d12ca60aa81eb14ea55dc66081831dda0fd46e482d319820f1420c819d11b22d4c205897b01be0efc76785131dcd2c2e0cb8b5295ff066c7784a37ab1a10fa504c5c7276523de40a81b8911311242a4486180720252424d6092529209606e93688feb2054086466ba08a16821f5c1430eda0fac43045698892145c27545498dd24e32032c06509d51156ab783be80ff115431f8149030602f466083c50cd615246fc8dfd1bfe15a43588df51b4201fa358c8090b5e144c3fa94a511fe20ac49289830c12174ca8a45698c7e15246fe866b1bfe204c0a48183017a152422a8df90c7e37f470093e10cd646dcab68df50ad223fc49285131bfe16bc30183bf28ca37ec6fb87c50d6115a628984491b361b9c27545498cd6115431f8149030602f466083c50a924f84a9680dd2ada15a44128e288ad32bb42b48edf1bca282428987f5294a20ac4c1819d2a0e2c023fac5af0ece176c2e886208ad32bb47138b0d1bc237bc1c088c5130e1d4ca928d408a9319ac22a863f0292060c05e8cc1078a152457687f50ad202dc4248e1b1c4e36947048e130ece1ba422484a728bd212666083c50c7e11545769575109205240c180bd0b4a222470e8e1511ee382a444c5ef0b4a11540a48183017a33041e287671112383c702851f0c421f046f648899112367c6ce88f78a1a54249ed946491134174af38e02909338447118e211c32368c3b384288ad318fc22a8149030615a4a22804f02de16fcab945698fea15243f1866b08aa18fc660814903065114027816d02de0dcc2d188891c36389c6d28e090ad21a5442483fe91130dcc31f8aed0fc6115466083c50bde0ffc0ce8b0107422c245878b292a0d1fd622a814900fe060a2a4c549111219ac22a81490306029403f8e0d236e067458280b70682043c5a680b502da561c3fa83aa80ff25ec03f9444911315240ce85490cd6115466088f707f228dc5888e1f1c5602dca42888891ef152433584550292060c47b8b09288a2c3c57f8513009e205c3b4838102de16fc58585ef12871a3ca0748f78292060c05284630cd6115405b8341021e250c5a680b502da561c1d587f51c3e38ac444ce1711ee38923fac6030f8a17b425c86290c5e1a8c0e393f68a93115431f8603146a38a48db8549161a02dc1a092e90f8a1b56ac293ad2851152631f866b1c4e05248db956d1c1237841c08183014a369422a8e1b0c0603e416b85170daa1fd4a228015009e561c444939f0a9122267048def1b4a180c05d87c51a82095c2f6824909a24724813823524011fd622a80f90292060c330816c8dab55b47048e2707563cf4671957d2b064b9c8d986951a0e46d2335c4550c7e05240c185cb02de013c3fa866b1c5222249f094448cd71fd40a481830cd64f8406e86d5162119ae0a481830b9605bc02784550cd6511266dc10f03051fd61ad8cc10fc61fd41ff4b29930a261c2058753291a10646ce82d319b51fd63fa814908aa060c06e8b291bf237960ce8b08965305240c180dd0fea2ca45818de70a3620341ad8dd70fea23144c2840b077e37765618dfa96531fd44088149030603740718cc10b9605bc0278363074e0dcc1ad80bd078a180c01c8b290b9600a42ae9585062a18ac31887712772168425295ad088e106446888ff0a32139a3fac14906c60e9c1b9835b0c7e060c6608dfd101e338c3fa8de1078a37bc78988c49a2b1f8c1ff48898c7e)) (q (ReplayFast.packedGroup 6 0x4c8406081b915ca3b2466f82b1265a142416a4ae596ce20eca41851517392b8630289690182184c284883a938b14bc41d406380060aac0318e8b018218144b483d7049a1b9456f406382aa060c3028969138a142403186e5049a0304297851500060f5c56f8ae92906363256fc767072e5804aeb49c5817a18144b482ab00060304126819707ae20ec6b08ae90f82520c444c8891b1920ee1eb883a861f0c3c1aec14106020d724e1c8c11301265e06e9452886b112428582d90dce10d49bf900c932b0c2447f86e30a3a36da31fc3d32ac1130e04893e482730934570810d15d1030609c80c1298e4c8400188bf0c0a093415595330986064431f8d5b187636146c3856f2a0e26546c0463faa660aac126863f1ac6358461a8d5d029233040c183c515c918fe30288bf00060aaca9984c30b8a183c28495330556000c126863f1b32310c6c683cd0f82052437181830fd602f4aac463f8556000c1268997188a33042b783c51b2618fc6d0874d07160ffca6793a4932f171430785092a6609343b39507079a26044c189230c36236c4cb8c3d0dc625545bf857f056210dc61993f11861265e3b3824d029215bc0c180bd0c7e556c1c58cd11b11130e1268ae115b62bac5748ae30fea0f34aae84c3155126564c089230c7e0e2c66846cfa6ca30240c141398006030466f8509298e35f41558d7b049a04e461c81490ade55540c18d770a6a02f431f8d7507163344371954912cd04e61558d7b049a0fc40c88ade818303045cc80030d9e030409c8d731732000c12686232856418c2e18d771af60e5c40e8d7d132a26044918cd11a752656a838d58908f0feca1a413981822e6400181390d9f065c56f413981820aac6bd84bb0c0a09340868c392b8635f43b38b9900060e5c69d813912d2113e16c83d71e26501209cc0c1173209344128d592b9e352a060c139117e170400193212a662e7454682ef0c1e14244e189c51736181412682ab0d6a2e8c5d2810d0ece1b8c5b388471302260c491861b1056236ca1b900d0e6254aca5b80bd018e03042bf8575089e1a2c3678183030e05541e28b9307024acca8f9373068d04e645f85c10006181499095330c1e142415586b5032e04e24b1c2a7054a061a423c24d0fce1fb4a0287c107a625a46a3952d186904e61268ae115c62ba4575810d0ece1b8c5548139061255243f680bd078a061a09ccaeb0ece000c1cb824d11a2259c4a895a92a8e04e4228c7c115b504e6345868900062bac371824d296e2aa43b384a7132e2654a4d93c71302260c2bf84510c3620aca1b80bd0306061c0aa83c515b20d2c1a3873902721c6420c41398dc6129ca9582d92a7221dc43e891b108e04e435b48ab92c60682126d1ab04990cc60aa8777274d0936198824c87d703141f5424d849a46ec6cc476f8322000a3b5c6b92b26228a126c24d00051896621868f187109363e2824d100a1894662858b20363314a19942b0b0a17f405895df0bd9189612688050f8a17f43128cc52b8616142f684cd0c25189612688050c490cc608a824c80ef169c215850b089201da14cc299015509363b7876b115609341988d330006204450a95bc9a6722ac126800310220674575476f8ede22ae001824d11552e3e43a92fc8edf000c12688111dbd1dae3b7824d800620648d58d9511021f14402876b001a35440018d5f142618041988d4106ea0c041268fb10d8234cc5c787df0cea497c38a925c9a6722043e2833d0fc2133c724424d86621dac3e28805001a000c6a891ab1b2a35041ba87732a7e25a437f87e3062a1ed431586312a820cf44ff8ba10b8e093435348ad8ef20c523b5c76b188222b45d08cd3831a000a456ca13110222b49e086ff12230d6c1fe48ad8ee60cc440295410cfb2e84a5880028c3346d410291a689fb54a40014331922222b43b9860106620ac437f88810c320e942e58003298e284466982f705d620646a8896903963da41fe8d2303061684360867d09fa1bea669c9110c32201445694c70b9622043e287730c021bcc3778b8f0f661f8432988a319a60fbc68ac55b0275334e31c94d6971f1d743ac94d694230adc7b5461992220aac30c8911100a0cc445682ab0f8a247c00183a9031a334a507cf9f1e8607cc7b448ad900a22b43418910915b000c40c88ac8d9305240c186c902dd247e0cd80029223244419883aa922346ac402800312222e8c4968ee71b2a1f14006902692230cc40ac83b284b7096c0b34625925a54a2198c3310c4a24441d18003123e416c507880b09b63112507c4db1885247e198862512220e841d18003123e416c0c68ba4923f000c4058f3c92232444aed862492230eb408a862491971db40a183d11ad91896198800311961bfc31288cb066220143e287fd0efe1bfc0018817075a330481348cb80063b9c1d38619033622b600188ab901e365a3b7c76f1b3220346ca476f902635c2198c76f066220146ef800306620e8440a8003174622ac4078d9891570fe474547c39d162e8a3b7c00310320cc43b5c0030c4b20546ca4331874e0cc41558619800620645d0433187462e3c1378d1506e62e3c1d183a705560936699800304de0f140f58805103235446cb91b30282220436e8ecf1b1609343a1875f186e36446af8301126a22a44568875118623fc48892fd06860ef42b3857d0506) (q (ReplayFast.packedGroup 6 0x1d2685394f3063e0c8c8b347458bfa170cacc47298a4a14ac2988a6d14c653dc4d946df884653a2368c7770d6f180c0aa959889bb1424a7394ea895b374c1e48e9a88a7204c68e441f820e11d403a43bb86020ddc1a3404d900e4c2c4c089230b5213742aa861b130625fc3e085f902820e1465e84532a3e0d1c47487490e8a1a2402681d310ee21f448d86d1083e12b436f86b70776245a312d26b197d096e2d3825b252918762e2861d19bd15d60a495cc89cf5264879428786f24bda060c0630182365c6b18d4500060a1c6aa882502aa34d40c195cd079202f46c784e7016e361a273c2d9049a4be448488ff0ea6249420c946307120e1c2d193eb17490a1e00183351a223b7a060c00301820f141e683d7286a349209cc7c10965030605b84e7018204e42ba87c1050e17c4292862503362e4a312c0630eda545c8e585af0b6230dc5cc8ba30ebe22122bac19b17290d763718a9e850f093469e8b9b061e353209cc82502aa060cae680bd06ba0a1c09c40c18292060c66095cd017a03741ff833506b615d406087671ab63574af38d248aeb36141438d8c89cf02dc031824d1426360c6af8d4109ce2e84a428d1112f636446bc835b06063652273c24d061e0e246a8882512d219e478993b688a31464371845488970f7c187c76d061e2312214c07f17210d760cd8b9a850f0934286828711fe20ac492898328ca15dc21487e90f823492143c4a70a1a17c4126943709ce1ba42ba857d287e3492060c24d0f8254544c2840b0b5e03046a681550306573400180bd1afe1ac40cd8d7312f62e6a060c24d28ca143428f80c11aea25ec001813983362e72060c3412b9a05540a78a0725d1018e09c828700c602dc15587c30c4a0304a41860500060d7422583d31b310d7612683810d66259c184835d12d21ca4a0285151b1d0d7606e824d0d66259c43a93e3286a0f142288ba51ac60d746a24729849a20ec53a84351b1d11462d9824d0d661a3c4b386bf11fe0c243e082d51ab9112e1268d991b1a521c6c240658d1e1afa031c139050e018c155881d0006093406084510b8a183c39480651b3233042b7838105de1a3c1e28d931a1a01fa032c00307a61714307850902920304231881d0c4a09340c180bd0896555429a8d8d08921b8c032444b800601fc1ba814903060f4c06085b3049a0bbc34789c52b8e1afc22587c101d63572394c5090292118c312824d15d22bacaaa818307021acc29a80bd12ce564457144518556000c50580c1103a09342288ba3174a16cc39444518006282c12685b5032e2ba457583d30d1e114435f406380c604e41438003122a0aac12689db151a2ba40a080c128ce184c25885550d1e28b429a8ae30bee11249de4a2d998a16349b281830c2618442a595c30d01276e48a82ab13b6065c5d1860512d20b5c060824d05f2065c5708a2d1749276e66285a301820aac48a8a0b049a4c0c4ed8197174a1ca65ca868f07a61ca2505c37f07022e8a4edc197174518963b687691b310a1e09c80630006093406082ab08c6354c2d9828715b2065c5c994c719be55546aa85090a6a0bbc03f8d4f0d1e2d6a143c2ab1aa6030412694831a9e18945c982871aaa1f0e40e942b2b850a1e1cb85150d1e16cc3718287081a2b7a312c2ab1aa6030412694c70b8a52a46aa8d571a99111e37a8880827304e41558063049a111c61981b91aa5111e09c82ab0182018c126844709fa334c5d194c70b8a52a40018d990c1e36143e1853d290e363227ec24d0371111e00182ab18861da4060824d07021acc4b384fd16ce111c622881d28ce50ac61f81ab1875111e0a0824d0ed20e043598967061223fc2d983d315be0b54a0295230dba30f46178447141513f618488ff0556310c06094c70b8a311430782d50a7a30f209cc0c108c60aac031824d09fa531c2e280030c1e04e40c88c431866311431285b307020f4c35f87c1186904e62848605049a2ba45548ad915d6506c1c086b30272259c29a8d1f15c51f0e1e883d91aa909463e289da80c7018c3e1881d0f8a003400182510c0a2d744b4824d15ca50aca1980c107e230ec21a8c3c95cb018c3e194c7103a1f1400684fc945b1f143c284630d1e276c92747c3800609443028b5d12d209343e18c4502aa060c06080bd08c6358c5168ae519be55546a285090a6a0e2c6c7868f2b812b965758197174928b6060824d2906363c16c868f0dce28b23e1c24d15c909463e191b704a11f0e12894c700060aac3e14b5d92b654b4128800312b609346228ae587e20644575425185563662031c25100c50b5622485150dc6516ca4d42518006094457282d502f654a4155950d17452b9666982d5aa5a0aac621876704a22d9c060824d00060e5c16a4251849a000c155952d018209446188c4307161d9c16ac6b312ce0c24a838c3484a32d7416a8250911307bc91242d58182118c15585c5265a000c0a6824d06e605bc16a81b90b66546c0c88ada85ab000caa1819115d1018e031860512d21f8c16a888926420aac5d18ec919be1b9400182f70d564cb429e82d902ee492a444c2d50c0a25a41268ae5029a337c15580030a12030457483d708c6064462181832aaa358405e85350f822222572c2ab17450b56001860512d20b545728a8d138a0302572c60512d2337c284883b01810b561eb8785049a) (ReplayFast.packedGroup 6 0x29742db85bb01ea28e41c2886314a61124b0e81410bee18dc31c86330c5a1b4450b80dd05e61afc15e81c9069221f6402942329ad0d261c281410ed216dc42583491f0a0ed47e446bf878a0fec52f87c1100e1afa368ca5d14721da418786370c66008413781e90df61b42431d4d50a811b4637385f72c3a294c90591bd1fae112428a828311d233da07ac5bb0c4a26ac08a8a5d061e18dc01286330da2118cb0e80f5104a285c12f86fb0dce482c124800281eb27bc09f8745142e03d452f8749900e06e207ac9ef02b218dc31c86330c5a03d44ad94d68e8b05e499546d1822a29742db86251356294ca7c94d10a8246dc34d4541861e0454a7c8a5b0a3218dc52e94d10c66297c37b88230f821b8ca4d92cf130a1504205946514a916ee31289ab022a29741878423084a1a1c3478a5329f2023c52d94d1093e14642dd8a59120a28a234dc1b913dd1896a6a804c8af7066452d404d861e147408a8a5d0846297c3e088070dc6526c4c2840b009a296c1df857a809b0c3c08a8a5d14be201c37187c12936260469b89831056236c20d8a53130a075c28e86250afe01340bc83e5018a05fa026c30f022a297452f88070dc61f04a4d89811a6e260c41588db0836294c07c89ef2a9a212445f8a39009a2952312d00d117e295220dc51d0b661a3c2248624809b0f7c40387670f8214744c484230836129ca9d955d1576294c05e861103061f3c0a494fb139e013452c457b94b253a42bd463d87f205540c442b9857203c22bdc199139d0c6e2d29310822b0c6c155811514b50c6e18d8115139e06642bd45f58e92429c19083252a4d15ee2bd811529b515ee18d82ab022a0c3c3e08a5b139e26ac2d885f513de18f451c876d07be296c18786370c7218cc31680b714aa17c42bd463d94b61f0431b86390c6618b40aa86d10b8e294c224851326ca060c41283c5017a285ca6b85488beb0c6c08a89cf0556063c52d457ba9ae510228dc5f310f90eee51a899f032627a218dc3bb06360aac08a830f084618dc31c86330c5a296c4d5851b0af627bc0a493c50f821db41ef94e914b216942f794d70c4115ee0c98a5a87770c6c2e582ab022a296c4d58a390da2064c4f7431b8556045418784230c6e18e4319862d14b6524452c85550b4a17bc18d8a5329ce0234a7b850929e2295435084a729ae280440083bf278a297c4928929027a053437f87c5103621d447f85f514720f14514857d07750c6e52d86370c7218cc31694d70a26108ca488a590bde523449388f5016e2954a66930c827318f44c3886310561b8c1f28f9d09d504561558139116a1a6c08a830f13ba15ec3a28a87084a15642e58d2f147e009c31c831b0c6e18cc31686ff103622041fe82a5146a535c1ba830124c6487c1d382eb14051d1625381790bee108c31b86390c6618b43e094e914fe245c4bf94d7134515ee34d857b14e11ade0c889b68af71a6c09c88b5032202dc4db41398d36045409c83cd078e1d143b9889913ba1adc4e541398d36045409c82ab13b904e634d830f055618e431686370c66535c30194e1147e226454388c51302186c2e581492b321d94660818307fe28d406e813925fa26dc28e857a916b1a6c15589f88d370c3c34d88b5032a108ca4889f71032172c00d8559004e109401280210a320efc492893106121d4c4d189fd1a5e1bfcaa783c513d20dd4a9b89e493470f3448448b58d3604540ca89c08d37535434d8115061e108ca4888b513c2275c1e689a3077e249418489089347146418748b58846524434d8603061e172ca7081492b321d9466081832a9a0f141ff87bf01ba22d44d189b3833a12c24d1c30f0b4a17bc0ce89bf0a32545a45aca41147a268c2d285ef0a36188234dd4d50d3522660a488b48d372044301811513c253840a48cc103060ffc06e819d137d045631c862d0d3618dc319811529ad21260aa8025004254b4078818288f310ac2d5884915ba057c23c47c3817a152234dc18d0d360aac3e1469b93660f343e0830f05561a6c4c394a7118a066c50f952d147d1a6e2119491061e0aaca8189b3079a17dc3a98899033621f42aa8a1313b6299c22489d5147e0554a968183143e02f4374869a93b7171c3688a3f06fe54da4eac14127e623124d9d4d50556066c543433187460cc2484c7c10dc61faa43ec42310f91d165438a4102aa1d1243ed49114fd1f0e0cd89f88e530fe437f461d86020f1c92c430f8f8618744ea8a570e5221f430e89d514ae29241e6890914760c3c5174909921226cc4b3887d0c3a275452b842302aa1d1453d83970ece16dc3c9874329f629dc6688a2e8e8b1ddc3a249b3921221f452b8309136627d452487c1079a541c46287e914f628ec3b286b78b861ada4d9c61d13aa063452b49098c3a275452b819b14f121f652b94d5101e29f2394c18d13e9187652b861d13ea1ca453c892d100a06444d983f1055629ea30ec87d0e5229e42e285fd029256644848a3b0eee136c0c1893306b21872484c87d0e5229e42e281490bfa0cd4155961e90fb1ca4a638a788e531ca43e1d4d514f91ca652b887d0e5229ec3b387c3084653a453b8a57198255341e287bf145e1fa41c595508e53108ca748a770bde169452b872929aa29f448489f50c063304aa694e1078a1efca8b8a3a9213065452b487d832a27d23e1c81914ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x290c0ca830f8f9e55343e2804d0f9e0c3c526954d06b216343e98cc486b31f3c026830f149a114c1ac89cd14860e5c528880b2a9a1efc9b283c52a2a260449184230b6e1d9c3c9874329f6292c6688a22881316ec2048413246516ee913840d24fd0d663e7830f009a2934a63863308a61e140a486030b8a566431c87830c1e052430185c52b320094010936503060fd41ac80f1022e4f6226ec90313020b52187c04d1486150402687cf1486114c18781491982060c1e280bd09ba291435894d514a113763e784530f0a172431285bb09b9189622987851092189236fc6df13dd21f60cd89ee90c706344e644558dc6203c3f6445388a611540268a4c8d7f03bc16244538556114a22ac4530d7e11540268a51148622642a0c19b1399115622985410d7e218c187804d203a14342f884a708461b8ca44887d0fda0f14a488a4b08aa02f40c3487d8a1a17c42bb857d0c124f6c8064863809a291a35fc7cf009a1afa3e7c04d13d91b7e0cd89c08d7f06545214541816e01344d3819d148513ae0ca8a5c88a70134527441b8f824eba08ac80708a5013608a804d083613ac35f88630dbe03e40cb854113f2277442485c90c49150602686df032e045420d84eb0d7e218c18785c10c22183c402850910fa1f3c4e089fd05de0f34371899512a22dfc398854113c51f3e3e7841a910f1f4caa6487da8a2106a36fc115009a106c27586bf10c60c3c36f94f913221f3eaa687d30c211b7e40a89b70f9e143ca6a8a872a0e1b8c4c188db26321b7a431c1910fea1f3ca7c88bf135d1f3e4db80b714e11b7ea7c8a128d7f106c02681150dbe1afc35485c90c4a0d22354c19b0d511afe36f84eb009a205c20d830f037202dc26e86bf0a3216bc40b94650e93066c4e944dd816e16bc40b842329d2023426e94f10d0e1d241c587cf1252248c3c887970e9a1da451e47cfa8ca0efc537474980fe27a236fc4eb009a205c20d8115061e066c0ca86df0b762704352952d0f820f3405b89c7159a274a36fc84906911aa60ce898c8c4b00940108603029233040c1961f07f603c22ddc5c92aa654022a0c68729e913ae08a804d0b760c3c20d854109d516ee08a804d083618944ef9321298e26ec2dd8c468d37203c4d14625809a0454312841a8a83150454286df13be1896a7c8624890b33143e7954c8837013408a841b0d36121454285418dbe1502242c69b084653a408a804d08365874354830f2a0a16bc35f8485033606744e980b713191afe49283092a0e066c352d4d513c11a6e20d804d0d36205420d86a5022a535435f46d1a8c64f6c56e46bfa8ee151c18784230c6e18cc37b8823259e4aec37194ca8d4b013420d869b022a587418786370c7218cc31686bf14ca535c34794d50dee208c3528a828d7f013420d869b061e1afc5338519102e0efc49283092a0e535453546bf8836013434d8115061e1afc40b8513016e58742a794d51046581235fc41b022a5874354d47b29aa18e431686370c66535c1878a870dee208c352c6e325b11a6e08a830f09d72a1440c851915020efc492830913465354544441b809a5354275841b022a0c3c5348a89101e268c4c1882b12da29cc05b89bb0b761a560cb89de88370454b0e830f102a1a542dd869b079a541c3718981130634dc41588db0d4a263420d89d08d4b1b8c40a8adf032e26b234dc9bf032e278234ac6370c5a02dc36d806305ca1a5457f8a6b0da61a3c998811f24911a5617288152a0e1b8c4c188db0d2a298428795968d2b145444345bb8b8a16ea275d4d5009a0454187869514d22a244fd84490a2a203c4d186e3130620ac275896d031a031453989df295226ea34ac6370c66535437b81152c3a013418788150d2a27c44fe85150d1e541c371953b1302260c96389f31a6e20ac46d85430836264234ac04d0c6e18cca6a86f7022a587434a88f7031a1a3c1878025004203bc34d89e1213e263234dc68f0a2a112440a85f708461714a748191137e2d54a8387670aaa270a34ac6050fea29840c689d1295206444d64625832e26ea310c9df031a27ea2ddc149126515060cd89de869306540ce899081eb06544f94099879204c2026d4d5013201344d5409981ea04541a48a5b0a8220745008a5d0846006c319862d004224b4a17942b28ce273c52986a90132533434a806b20a9150608a8a5d14be201c187811514ba0d2452d8a5f0a821d9c3e085fd01ea16eca808149295217145298a552c3e112428584a7104a4f1c3748a168b770c3c08a8a5d0692296c52f80f51402006c31b86330c5a00844e794f90d4a1bdc34886e314a6026403590668a831d244f74349822a297418794d529ca146434d83490be202dc52a434994ba297c3b387c129ca16bc31083df07c628e44128a1681eb535418781150c4a26ac07a89cf0b760d2431b8a5d29a2296c2d7808b084618cc52f86f70a821b8cb0e906d14a516ee1a494d510450d2652e85fd0b8a3b244968805037227bc0a494c72c3d03d631289ab022a297418786370c7218cc31680f513de06e440294d7100e53e452f8a53198a519c2c5942b14b2406c52a86dd08f103d608a8a5d01ea28e41c281410ed216ec2db81590c4a26ac18785f70c6e0094431961d14a611241a4825f01ba1afc368884b075a3f0a368c6370c7218cc316887c86930c3c31289ab022a) (ReplayFast.packedGroup 6 0x1ce2c28cc480db11cc4eb40539f1e001c0008f790ab615742c785930b0a3c8c029806d1f0e0c647ba832300e6047c08d8f8309423c2c0b7847502be2ef2039c5932b664d9403f81832b5e0a8c0af82f504663c2a036c55b0aae19543d3876280a716143ed8cc4800f3dc40038f8f0fbe3e241338072800f3dc40008f7900da099c7c4812903d608140f682031f0e3d94785867b00a6001c51d810906aa0b0a094c1a5006e193c0008f79037621bc9bc855726723e042ad8f230ac21d546fd87390fba3dd47c889ad081e3df2036c0011ef209347c881a500da04a43d68f86834b156c2ae832506323dd2094cf71034a0ac40008f790c9e06dc434936d00da3e1c11c82231e163d9402481d1066a04a40e782791ef907467bc85930b0a05bc1d6406d9ee209347c887dd00d906960008f79000608140f682031f0e3d94785805306aa10347be4129a6da0ac41268f791e0a154c2ab833507420d347b38b911a7e350c7ba86730ce216acac58129109504262ad85590ca635a2036c7191f1100de2ab803726723e0202bc6b90df5012e23a8f828067118c23984751f024c1c7c140019e4605841b9958300023d940198f0b043a012c0008f6500663c2c7b882011702089402b87df1f12099c5c840339e46012c0008f6506e6155c2c9858500c2081c0b1817317022f0c0198f8f0a4e15844388f811082015c10f8f710aae01046878e2508c63e0c084807480af3e3c1b985910b0a3e1c3dc878b178d00ce025858506e6164c03081731e46058c1038b81006600047b281a70fbe3e245d7887119ae210402b8f19008e03ec03640579f1201842f485e70ab215742c7858500ae029401480411f0212f47c182b90d9606949bb8f87093e11cc5de41a58ab615642ab82451c5a271a0bac19b032a10a46184073849a1f6c7c8404b86523c8a000c3730392000447481a48003155c145800106723dd42ad8335147900060ba80731f0200dc438884110d24db400081ef03920dcc0d3843b03a2012c78580491ece073c3378f8d04763c6413d8f7105f203e408f83e084773c2c7c0849104760be47b8423b9e160b2411d846f0dfa13d40bb91b7020a2b1a237cf0b1f02163c2c28f83093611bc0848aca892303e408983e180e211bc7c1404b89223dc430b81cf00960f8230bc27b07c1074613781d1039e19bc0258f8d05763c62248c11b046e0bd413782a503a219bc7c6443b9f0e19b47fb8f6700963c2c1f0ca3b1e310cee2ad855d063101ce43988cf10e221040f7855700820f847c1833b1f0e12446878f0b08c600bc024816500e50f8602085571c4a135c7c395f7087e19b47c784630f161a5a19dc55726721c5c7c4417582ea155c14540018aae0004145c6510c963e0499c8f888003000443b886b0b220dcc2c981c906de06940bac175001700cc79140018b220dcc2c981c906de06947be833b03de155c005885d10d200047fb81d51f0e185c0ba8037005e3e042488f0a800307bc2ab8001009205d421d8f0b0ca23e1c2488f80834b0c743b08f7480173df419d81ef0bd2179c00581d11ece09bc1458f0b1e32218c4d1400b9efa0cec2c883730b2607241b781ef0c3e29047ba81a52712002c0e783c907c2164c9b28c6e948316441b9859303920dbc3b04a3d8aba0c5a51dc0390ab215740529326945f1614af84a2d825e00a2503ca071d65288e1ca838b183d288647485ec87270e4c6724a1f8c4e18a437c4a1d8aae17b250dd1c125b607fc8374a19804200940764a17942e14a42928b44942f2cfc2988ecc941719b429944f98bfe163c27c85ec940f2c2c77949f587fa520420149e1803e008c07649c78caa1d8a15ac35f056a513a4cdc3a306291c26384924b0e2a4942384c7030e124922443c04d13c2221c4cd8a1b0a6a2074309499b910e278402684230036008415586b5103a531c51095330b72094430989c71432287429e868f0856266c04a89e780ce4152443ca1713c213fc4cd8021004a26240768197138e221c49649e1943e278450b804d033606544e3857513cd278650f899b033a285a217c473085d0ae6052811309ea015c15c49db970e34aa4ebc0312ad5273601894aa87bb0f749ad4917900e245a2b9c4490ae5106e403841a9063201c9d7464d8c9a20c203bc5f300ed232e1ba88ca8c931dfc5ac44bd8c9212f23a8c3250ea1270e4079404863717c418d48e98aba23a228dc5f10a3526b61a683149347043cb0d408182ae02024c4d4e3009913fe27f804c927b179c99a49379ff2013242cc5b510b124ce4038936925317cc84d4927900e355a48bc50f2a7515ce2d3857288ef204c23b4905900e5572474c5932af522d62f99406911316a449e48339c8e376a040c0812981079e1ec81e68fcf1f9c41985688c3349841df420d82c601ca104c323064e467a004c00924ad07f6662854e83f31c6c382929a83eb082444481f903ea07f48a24209841a186410082092359083688c9117041a4472444c1ed03e62222431c6030bda164c9b24849864e0c8c8c447f1a4e20cbc8aa47cf838206fc3c1c6292729189697290108b77164c2f644578b9202240b7445387f61bd407584572b921fc46b74413821a29c21acd4d914b50c3e2c5901a809b0d64402830f08a606e40268a43061e06444d34359809a0d641878a4d148624b44314359809a)) (q (ReplayFast.packedGroup 6 0x245477688051e29058e75685c5029a33040b183c507f2371477682ab0c1e3bac284883b05b223c476586912626342a4a0c2ab03723baa49fc1971805175e2eb93c692134fbc4b748cf87ca242227cc5c527bd016602c858f0bda13e469848ab8b8e0252435c86b0725227e5688aed1bfa20246ff487390e60e241ba8b8290e733a41bc8b8490e343bc8af832324b121be868922b064e4852435c83307120e1c5c648698c06008c2ae814f0bda50640c1439390662f1c1c98dfe90bb01342ff94d2909f05ac59b4245848a498c8ae832b24f1212e197921c90833c7c7a383271eb920d67a48f21064e3d7a09ac0b5011a17241d892a3026909161229169064a4a723e5ce8117b11e2e6668d8b1afe147c6ba477b8bee24fa30fc61f21491d063bd87410051156e2ad93868e830c443a04783a3a2099c9084755a272193c8a64641835251c221ec64108791d4605394b28e73101c0c346fd8e9a2f7a21ec43d22791b2e01f85f48c2f05340ec92e706dd14ce29986168d2f1a5c0af816120451a5e7f98165217d19ee05581828ce700ec1189361067919c633890bf23da0c9c8e946718ce2432c18f91dc8ce30cb419090bc8cd3499c93f8321255d19463bb88cd06dd193e13082632331192e35c93ba8c2f185c89f4641a9de44a413191648c3f10ec13190ae89cf57cc27341efab6e07bc85a461d8c3a187c86883232429187e194831d219d187689e949d2149185e9198265238d17961908f468bc30cec2f64553a22a15262a4832b065a42d22a4d0f7065e45a22a2d28121de0cbc8af45338a6645c413091f28a67098c895436b8b2616441b54259a682096450e943a8a4f488493f826722bd073e29381cf21c5149e18e831f215512f64a69298892300ec0df448b862a0c4c31a902488df17943f0446384ca436221ed4ed238910ee86390bb04ce428a214c94d2225103e25388b4861f0c3c6624115822a00f21f3c81309510396072890c87c316bc6a442f58ee61ff215cc0c70a910a862e48cc8853f0c543da873d2a810a3e2e9947e85170f4ca8b427b8a6a184a13cc3750c39091618e8321233d06ee0dd8ce2843b530c10e82450332062c6474245a986065c10e423b970e276c11d83db07ce31da11dcce718dd08be8f691ef0f0e479a112c5912ac5088e39d89ac843b530c10e819b031a2af210ecb390423063c559420d96923b540628c9e840f189c78b42058c0217fc0bb42038eb21d020fdc1fb1b7e20546e8420183362da20fdc813103237020f9c5c7093500b602481a108ea00b402e41f18f961f341f7944880a7014c35541efa2d20c7c8ae41d5860239020e8c391026e1d3487a41cf865245420e1d3b10bc2316a0ddcceb060233c20dbc89f02dd06961de88c311a1058e1fa8cc0821314f44294073887e1e0c21e404b855e02aa021c48b206100de7988fdf0ac23f3a017c35f001719fc15b81e88003000479f802f0462002a017c0011e7e00bc7bc800b006708bc416402f9e16000479f85930b0a0dcc791817302c600bc7c3803f006e00cc9b08bbd065a3e3a017c00127323cfa005c00b1ee2000479f894d005e3e2201bc5570b1e161424f84a109ae010a017c7191f0d002e0008f3f005e4d8c0058f0b00023cfc0178f23005a07ac10a822704563d947bc8f87009219b401b8f8108e6083441e936d03aa0cd419c88351ee900de00093171e7d00be7c780011e7e00bc7bc8227006e4d4c7c340379e46000479f802f1ef2089c9a28f810ac2002c2c9858502de163c2c2800b0d0e127c7858f8108e6155c0af8bf8805f002c7858f23005a000479f85570b2616141b9816302e600bc0f5821504563d947c380490cda19043c585331f02257c2318940805f002c785816300023cfc2f485e70aae163c2c893451f0215845c481fb04223d947c381c326ee0a84ac78f8d0a0e30543718c0a801700048ec8f3e800f19d4084400180023de42c78585000e00dc017800b03d606dc785820b03e23e1c7b287ad0d5619ec17e85452826126a005c00b0095014e32b849a809700bc00380011ef2014c17e82331e1608d40258f8680a7161408f860e8097014c327800700023de417e82f9043606941378f65115606ea019c557006500be0008f79000e073c10d8f65046a3e1c0db8f0b00a6193c0178073034a06ec434936d034209bc43888410092012c17c41cf806e01cc0db8f0b005e014c327800700023de43ee81a51f1206ec434887126da21040e78f6503a23e1c14f8f19008e0bf4025c0f9023e012c03841d18bd216443d68e8d1045073e02481cf1f0e1eb435582fd08c603e403841cf8e2e06846f68f82836f001c0008f79025308cc08cc11b05f901ce03981eb006e001c0008f790bd216443d6882305ee0bf4ac78f6503e2046c785407383d63e1c0f9820b1eca3c2c0298f23065e001c2c9829f0236060cad9403780a61d0c2f487e1006e04a40398f9100a61d0c00380011ef216442c9858518561ecca4782351b460bdc0db8f8d039e048408c8f0b1e32060c0e88f7d0fca10446e541d180a6193c00380011ef2156c4d6884f1eea3d9419281f1051d073e7c68f910e1e3e0a0dbc6b90cea228c96186690ded04a67c880530c9e1d0c00380011ef217a42ad85910ff61ff44d682a51eea0c943f0803705ee07ac11a81bb1f0e21bc3c393790ea1) (q (ReplayFast.packedGroup 6 0x2cca357c653114619d4357805699cf339c28f850d1d4110be018842e9a2f02dc0de4661821e1982687cd0f10263962687cb39102a2d7a4cac773132934360968312973b52545ce4501884a109c2804d0b9cae2ce44078b6099ef0074a044cf180320c4a673cea50a163ada66bd42925d1196e32d8d1699a707ec4408cc999ae20644078dd28f43027c666867f99a6205440c8d1a813f332440c880f1a39026e1f18ec480ab19fc9e8809e80a3014402a403b8076578a049c7a10f62024c82f809a99cb1dcc1ce82a50ff9335e6e1880d1b7d334e67d881319f9333644082a50dfd332667d880d19fd0fbe3b98c0881ff18e421383ef01fd32fe0b295ae942f14bc50b4cbda7c610041634ca18c060872623c9a3043930de419886b071a2fc2081c0fb02060012605c69f0439302636387fa98071b1c3ff4bd1a6ca0872335c6030cd52ef68228182975f33ec0c98c228f7b16442f487fa8137025c04d85cb1a5903fe21287bc819f011c07f80ce967f14c4292852b167d2e961a783a894df2a04532496fab764ca21bfc96f06fe29ba5ced4971da614847724b4f8a422d3a5cdc529167129465288e9b078e39925ccc9630a0d2a263e28a889727053c6834a9d951e032454e4839980a20e45fd41d583aa39c25c8c10d169d271e65289c719652e3e6459623190d2e365f4810d17e12e26551810d15352e1655a868f157d2d4e5b1810d16a52e0e01c93a094eb3a6453a8dd0956f2adc0cb8b7296ff2fa40c58b3296d30f345584b5d87b23db25add639191d187e73981b918ed118e3f687eb0ece1f04739443b8c3e10ec130846296b306e45b74b559ce639a473688cf85ce0b523bdc7c10ef625fc46741f783ee448a59bc49102d92c660d482e104d92c2659d8b350bae2cc2582cc911916175c6434aff8da6103a35acb050bae2c2213ec6b51d7d086610c827d20c12bf637286e31b752bb69828e6c95cb37e44538df4918313dc2d040fd8d1e16cc29787670fce137422482d51a6e03f423d45d78ece1b8c46084490bad23063b385f90d1e137422488c095c3375c1ef8de687031da41c0879695bf0b946224ad1a43e0c8c8a64acb809a037c4c44ac78c565172138c27112cd07360e68ac68907120c3514ac7828a0d2a3eccc790fb231ea398c4a70e61271628a82d58d1e0b52499c4351b51249e1c08fef25651f664938c7c8e631a441758932888b16e4211804d126e11143ec947485ab1b8c398895111fe0c2416a49c385b2270c37288ba8cdf19bc065493d938a2e9a259c7c10965190e2f38d20885f190c21742b380960aca187c81d061d080e3b882028bc7178c49e44c98be6132255dc3db16312a7e300950a82731f0409c447d8b3211f2544c5ff2bfd12ce1ef84b2802705640094a458ee65622494c5a7125112b652284ac8da316b436840cb8142032a21ac81508692a0e09b93d495030e2c1cb8b6a94fb2f941e58b7c94f70e041c58c5894f30fec0f84a779caa39747268e670f0238d2536c80f16c51e06a2b869a836f1a340db445b8bfe1e0422d45638ac621b62538a6c836f052419b81b683e307c44364a7584923652537c3891bc129b6285924694d7133c1f745018a020132534ce9b1ba609246cb4a6598d20e245bd4a6387a60f3471a4a618bb6517a069c04d01a5295e1e683d9190515e62bc8ceb070e3782528c3d3079a38ca527c14901d2060a16bca4f05ae0b8c69a4a4f95d60b3457e4a4b9cca34740e58dd2949316342cf87b2948b0f5c1e68db2948301642d043e987ae203c16c83e906ea3c4a51ec3d3079a2c4a4edd5bf18c109c643a88c304e1275e17282ef15d1271e2158c9c93470fec229940d009a1ce2230c7c51005051e00f814708c125be5e2837517a124d64db819b131922a6318896e87df1bd402683ee8af30df41ba8ce284e30d0c13883bc8aef0c0449a9425115215e42bb8b8e932b171c3d9496f8c6a1bea4a0c0df12f903a66b280e9005124fe9b681a0922b03ac98448a78a5e137469b88a691e306e475f48a78b6e019c45348798b920234a18405380a612823f3c6e30fcd21a61d287772a8120ee04694fe8cc7099492a45d98cb2198c3dc41638bb2058a3dec50700991766408937a82c7206476040d19d5a24fc6508e8501a23bb41e681631dd21ef40aa8183017a1764601819d096225ecae68ecb1bb23b8c3588eea8f7b3ab449f8ca102c63ba4068819b180634444d940d181a2328449f8eac81a3176460193e31982052475681631dd229bc3e2819d09620d0406880b5293e4d44516886902da18d44d645d982c63ba40cd8eac82c7058c65088f11d59175e2ec85d682c720ec3de816318060e4470847bd92823bb440387670f7a25bc25847bd82c6300c0cb8eac82c725047768ead127e058c6508e51122a20144108eeb134621e425882ef07020f4c77189950f79268e4a08eed1d5a058c728893f194224544108eeb070220143b6896fa9064c847718ecb12bf516426e49419d5a24fcae18ca085430234150493f91e2065477448f185563bac0c888f709611ad60dc84b082c71ad4601816310770aac775416382c612c440585b7072e06346508825264237147658e850d1e11a20b1c163032232820b1c163127d1ad60b18ca10b8a33144028941032212c20b1ce851d5a058c1b983a507423bac68585c50d6a) (ReplayFast.packedGroup 6 0x1d3458143339d8e39d46498e011d8212a40dc8e4505fa0be46a5861717e509d613a939106664c8430f83e507c632446438c4b0e9a1a3c1798d0286674e440f38b0105fa0be430b897914ee0bfc09b818b192233443a683328a4f04c440288530fb61f7403185271a9a2c2c7008ec119261d340dc8a651679149e910852724fe1c649cc927c96171d9c3c282752722226c3a6896714ca48ac94b830916021c1c30f87c1293504e60bc813902fd2c066a48ab290a704c43ee882100c63b1c6488e7307ca214c93f8b3b0da602dc758485390a6488213acc8d07ca39ba0f3c1e704e929de5eb83e516dd299682581052455298e6fb8bbb117e019c6fa495fa42a041481d492b8492370a21acbf317ce10d45f54739a81a1ce247ed02f020e488a429c105208509d613a8c6e8fb31da49a6406b872e32a464c85150d1e23bcae0806b18a20bcc61347c3995a271c9a146ad98f606e4744455f87b22da2260c18d1a8508360aa83fe835706ac556819716d506ae0c68191152104c609888050fb61f4c410806309f21d5ca6381ab05ca0834a549321140e1b4c26084c99aba32ea260d4c72952281c66f853d264214240dc8f011d3a3b8477d85f3079610ac25384c1099223f2106d4c70eae06ac17285c5041a32ec6358cb50b521d343ad8f7f124e31d2106c757035617143ad94c705ca3dfc0b683730832234446a8923041a06445b1420d90be18140868b0b117e24bc356855f0ed255c4359820c8d5b38dc6f988891d2d06ae3ab8cdf298e17140d594a9264214f43ad82e51efe1ab41f88a7b17be1f62356c95f130e13263a9892b083106ae3ad82e51efe05b41b984190356234446a8309124613244628c8318fe222462d44c998da541c63941ab85ca106446888d50612248c0d588c503222cb45808889096106ae0d584c903222c72264cbdf0ece226c71841ab9baa541c6f141318356201409887d31042207403186ad05ca214c990948309920e24976896f1c5637c470e81552a5a0f343e085150892060c3e18da6899325b474e84c908320f141e384db1ccd13269908ee129063bec28a88d111a623fc5318ef3094e13240958f0094c7188c2a18a2f010a129405e924692db520c99080b712a2234420c83c509b6298a4a8c8ff0612257c0aa952d030602f44a8495f94ee298c3b688c508aa3a424a8c951276e1a6c6e649519d2239fc37185152915214e4298389032e2c3a429c19716c62cb458783cd089654dc58e88d12a5a0c249db8afa8d5b2084356818d14c91ab6402882112664c84172881d031a320c65d8c9d079a54dc05b88d111ae113c47f830911b61b4c4b68521276e32b43998c550a7a214c17986ac9267208469e492f99c212bc517444f831a3292098c1ab100a208440e8c1b17c62f1c03183cd05ca4f3c5e9813102aa54b40c18bb5017a1b9412488bb276d04c641082e5103a306c5f183cd100a2dec6998aa326422ff405b8c070da6148409888d112a254dc98c952b10d61b946078bb501c214f4497413182f21f0446183091a3e04c43f58c0f176a1b74070853d2b4510d63b3895e83572f6440287db0fba207403181ab13860e5c5ed932129062ffc09586d329064c841cb82e50f0a3054a9684db078a106446988d5261e248c22789331a8e3bdc6e784351db5351e2db95d29267387c4998e0c889f1d9c2278bdf0d6636c260ac3ad2bd92ffe1728785140e2f7c73b89c51d052f6e4e1839705ca1e140cb8bdb0da6351c60a874d17fd30565888bdf16012f6e3c28a0717be2c924e1cbdb0da6270c6ab932102562f6c3698c1514fa40f45ef87cb2581270e3c2838b19e654845dc876702aa54b41e68183174e02f412489c29aaf0b943c28d472a7a30526a3d253252e351c17c4c15982a2f7c37ec6fd177130565e4874d18292ffea9e84b08357207440286051ab64c840dc8bff1aae04ac54081ab1abb31ac65a8303193d06ae3b38bdf18f206ac63f4d5b903a20143028bff072e355c08681971ab32b045ef8ab09aaf0e5c3c28a0717be063463d4bff97b604345be8a8117be2db25edc785140e2f6c67c8bde97b320745ec4be58ed2050497d4bd9900a018c6a68bd919e622fc53e819717aa02dc5978b1109622d24172874d0d1e34641e283c709b62c7a5eac0b71aa529f66798c1517ca2f245ff82e50e9a1a3c68c83c514fa0f1c26d8bd49aa706345604bd9917e24f41cb819717b202dc51ec4b1147a2f7e1e693c897bb1d4ca9b4a3d8ece2c04591874d0d1e0b942278d1915e254b451e4bd9927a065c0c68397117e22bc05b8ab1156a0f343e08064927b22fc6a9893d016e355a49ec8bf0f0a0b8c5ec83cd2a0e261c3a98419071656eca90952d12792f665ef8bb917b20e2c3a6868f138a34645ee83c50a6a34ea6abca9509622a4454c82e5079a35561c5874d2b89354e4578d53016e353a6a9c78503220b8c5408b77263e2dac5b6874d079a34626a7ca9515162a443cc8a989a9b1f6ca9e4d4b831606e459e4b7f821a2dfa6a4c3e51641351ea9683ac9a8b13244804d43832e2b0269fcc93021a3aca5c6cb8d16dd34f66998d2e9a7754c49b24d3597e6062c6494d319a6234ce0cb819116f534c65518d2f831a2afa009cbeb1916004c7554d2d96763a9c2918eb097132e245454d2ba57a45e413291fa9a4b15847514d218a4a)))) (q (q (ReplayFast.packedGroup 6 0xf6406882e50d6a0e2c0c8875a90c31e14430838b155a319463089db263a17cc47d48618ece1cc65ef8c5b18f231ec4588c7e8d5b337c2848605012254ccad686ad021a0f6406886b5072a337235ac41911a2235418489232a0e33446f546ad94462f7c63e8c7b0e6230822ebc0630fa606ac66f85090b8a15bc402892f0a7e1ab42eb838b03221ad22ebcbdf03222c8c2eb8b268d5b21845ef838b155a317c3568c6290c32ac463c8c7d0d5b0b8c4e241ab9a9a15bc0d58063100a06e45408767016e2f7c0dc93210f0a316c63c8c7f11621ab20d5c56f0fc620140318d5b1a9a06ac49e838b032e1ace0c68d588adf036440285fd10c2337c66093e300fe0f1408b87d30ade018c35980891476385a359c38b0ece28f4171841911a2235418489232a0e33443598e7a90c31f8c4308977a906013448bc979121303640d683ff02aa336a430c0d9100a005445f87db0fba2f6c0314015802a0084430401590c233dc00a804f17790a3e2db876715061d3414742e985d20df61be8418920b20845f847c3904232423c8c9090f211dee1d3836288d32c1464944358d1e2fe20d6c187022e34ea0b2c7c3194904c60bc877a81b3059406c8131100a1f6c3ee8821103a000c21a953d06e606b42349483021224145a1446986e606b499084690ad2241636995ea8ad337dc1c88eb088d32fc45f98be917ce2fac48b8bd6835b06b413e861e886b02dc0b242b9886a2a5a0b2c0d906e611a40d6813102ca2a5c581839110422cea0b2c13100060b9c06c837308d206b415c87dd104213e4a96815505f219ec2b495eb02ca1b4c8108e6b049236e22b4cbd717d2078c5d54469857203641b98131100a18144108b0b0ad211a44bb8b8c8573208415c48cf8bf22752231cbf314ee2a5c5f98bd70f82241215cc2b9117e03641b98131100a000c3e9881d125e118c0d688cf07222c0c5728e0088c7000c1b9856908d2118c467ca9717e62f9c5f5882f119d15a61b9816d09f1118e1c88a2707610ae60988dff167622fc753852f01b2201473987d3103a24bc7638eb90f821b8c2248a65078a118c15c89831b8220ac2b484e5018a177464884b32a5a390a532cb3b06e605b427c8bf109b625de0c583b092572dac0868bbe8eb72c1c0868aac8c172cb458e844b161d13e668092ec88d3171482b443596060e4459d43b199220e4462e41ad8b8a4f6206cc81d01b104265ac8bf081b3208406c40e9a08a4d9206cc0d9035a04c440287db0fba1f4caa680e9068202d405884f912ed03a6aa6806309f254f41d683b32a5a136c0aa93cd05f20f141a683550306215c34680a505ce04241cf803f143e02ec07488bf086a51341d88afd12562bb21d8d0db02be40da084c43b28de43ac11f83270d0e37ec7008dff1bce2eec6cd85ab08d103660d68131100a17f430287db0fba1f4c41080630762182c99084ff0c3e353413e83b3016e02d40588b8d1686190c3698a6505e60764084875b073e566c31386290dee036466b4a65880620c4828815f21f91d6e3ad8a6526824dc49cb85ed0c5218bc3518fd494cb10ec0af901104c240a2418c3e507c6312a13ec605295209f4321cd3f1d8d09f6a548b4319be14f428485c5264203e458281b904fa05e43bd8eb88c17201409881ad0fb61f743e9882100c60ec4302953d0666190c69a8a63117e24bcace851d16aa1f0441889670c1610d621a8bf094c72e340c58c5d191a3244b088c8890630c2468f883119211d6e86c914724a640d4197815f1775190e2e2875a8c17062c62e8c8d19a23242278ceb116fe3222199c33310ad0ec61d683ab0b8a13c427f8957076113c61d68cdf0b8a079c20083ab0bfa24ecac392e31c2e128c2f680b9007e4d043218533046a086c17c849f197a13c42a543eb917e2f9a13acc231e3a33ba139cdfb1bce375c6fa8df90b4e05e41f541ad826209d40d6860b0fb61f743e9882100c6553427c953d04e625e41ff93cd02aa060c5a68113087a4e649444979816202d406e8bbc90af2cf45908b03167612c4985885719a123f658a844b1605182e0d68275026217f407c87db0fba1f4c03184f90c160be42fe80f92a5a0a8c042818312f2164c68686d31c2e02e43658df68c170b9c07c8a6311fa43448178f970da6057c70b80b917d117662ec839e835b09d4200840300c620843e987dd0fb604c4402860514ca182c66f81ad04e602dc5b4460b8fba1f4c410806314ca1f6c09888050c0a182c82b953d04e6150c5b4cb8d2bda1b4c5a1ceb103723222585cffd1675299609882e714ca040c47e82a3212e041c7f64a658bfa0b9c07c88050c0a182c82b8a65053a23a470b80b9171a57b40c58ae18da63222532c5fd0c0a40bc7cb90d11c2e057c05c8b8c94c741240829226920b2dbc5f38beb120a03143f3c5810fcd24165eb8b6f02f224124bcd04901f64262482cb6f17ce2fac3718b4284eb09d40c380bd26ca164c26d8d3b026217f43ed87d31042218c68684f10226385c26686cb1bee37fc6fc8e0115c22412429ce6f089638fa293cbd707be2f2a139cb3b09622a5c0e88b0283cf079c1398e4486672c0459e42758fb654f403188210fa61f743ed852702622014199827524fe4a043698853016e3ac4068874d1bed214e94090431f7e17f40b68617020e298c93d8e17007e151230bcb3b0962) (ReplayFast.packedGroup 6 0xe2c3068a99198a16342dc936509620f1440a868f1a11020e09c8009010602146a9880b1a5d02160318d31072e1aca041c009007a3314090858d26ca060c4b9806305ca020c40a8a6c810740e40af90de801300f4341803d0c1a020c0048be717e21a3c04280fd16de045c5f580c504a22f5c5dd800311722f2c4ad8bab01e61924124908881fb021401e860d010600245f38bf10d1e33148db858d26ca060c1fd8bab05b6094427c83ad12e64892042c00901062fc401e860d17e6201c042811708c502163b388070c1a2f9c3098cc50a6a16349b28beb03060f1422486e301fa02f45304009855604e401e860d0106045c41782ef04e600240d5819103ce2dd2004c06305de020c01e860d0bfa184c66285850b1a16e49b280850306012c4b9800884e720544078c1a8013474492a8265229a02e426b81c726c21964004924f086a304a0f3cb7d05aa2dea0d5c19116e104e63e2803d0c2633142668a2e810700f40cb8139022e05740d582ab0a5e019c0c585b51922322c1d88c5d191a1a3c3a68137010504ae47588ed11fe4c3c09541ad9d52201c75341ab8c1a568209cc197007a17f43098cc5024216142c5858d0b86060c9b281ab0272019c0428003009625cc1739021206a099438a8703200a40cc81b86590cea120a0d5c03d198a16349b281830242065c09c8067000625cc1739038827300f4662858d03064d942e185b90c2614d409081970c1a3a9c7508ea302723aa48db83fb1c7239a476183851bea0eb418989730602257a09cc0431be904ae27884e4822f00f413d40d99efe079a042c4cb270d020e42c88370b021e52021c3910dc6201c147403d9042010c990808501b200f409581390106563466f853d0a12045ca6385c5100a11a40dc827d1ce504e6410932117ce2fa44028605171a2fc40d69483078a2fac224881d29062fac4028bf30ece2552021c81d0272175c41080d90272337c0428043007a20142fe86050fba1f4c00181ab2aaa190c1398539021a1b4c7538ebf08563f3c5c142739d3e3ac40688df7191239ac2d38798835700f400187d30fba04e404280d9100a17f4302809101124fd417e893d0c8606ac3698fa3274106ae75880d11bee32247358cf50b521a444504139825600f409c8785120904e6042812b007a2014302886117190216095803d100a04e4a5486230a86170c042810882732074410812b007a036440287db1a9a06ac1f585c519be3384284853f04e62cec7638ea71ce63ae43e083e5018a1f9c09c42738a12000c19982731cea3b0470084a91c8909ce5848b5504e61f0443f8e3d01fa38e2199c17b000605342b7817127ea0bf44a78495158a12441b994ad21ae4514926909106660cbc0628df889e317442b343eb97e22fcc5dd8bd717da16a43a6878f0d1e0faa0d5c03d00061f4c3ed812b01b220142fe81ab0b8a337c67085090a7e11a403f893d27c633049fa804b010e385c12a833b000208b41308840835704845b7412b835613c4990812b264200f4001881d10421f7406c88050c0a40c42a58b430c86187c369853903723afc753842b0262148475c853d257114e640287c318ba321c1818c8c89e300f440e88210fb606ac0ac88050c0a218458586432a7a298a260c15909e106ae05b8159007a036440281210fa6208440e8d4d117e24bc0d5818b05720cca0d5c7c319262acc64588a7190d048645f8014807b208406c81ab09821e4499088050c0a14e447794c719be022ca5485d70242281c3ee89c700c61244ad688fb0da6451c1f881a9007923be402881d183606e45be4539903a036426081170a721e440d5880518361f6c3ee89c300c51e46410818d09824c840d580d900c220143c8881d1976327c56f8c6b00c616dc3478909194e23ec369942111de32ba484c81d01f22f523c8c4c10a97520c026881d122d14e62608543010b021406e881d1211130640e81ab01b201844028605098205642e28cdf0a1225dc3ed87dd1042018c3ab82e50f22281c4e3854b0a7223ec0c88b5291f7327c65d83031969152e50386d305ca152c04888fb032224ca4e3cc6b0fea38aa3c8c605097622fc6708e610f2206445ae8b63096235545a44791993e32bc65d8cb5071616cc347874d0f2125de260897705de24f24bbc4c103562bac172893c91f72bac17e849111f62b4a499cc4505fa124461688fb8352451a260c82110c206ac402806311f6356c45f8d4d098229f247dc1ab1266306a430c0d90fa621820d5c0d911f6550c4bb88fb264206ac06c89d50fba20840318a21284214f481889c7031a2ff46038c130a421b4c9f349c7993a32944e385210da64ae2510ca0f031a2f8c5fe8c0f0f02301a507cc83193a32b43c08ca493ab02dc47d411799be045c9f149778fc625dc47dc1ab01b217f43e9882113ae23ec2e28cdf127a275417e8233010e560c70b49d594ae275c3f189d50802053401c8e170ade05c424a849106aa283c01e43c38f820f0a154d341055228824eacf99138b00e470b493d99824f8c49e897385460be249ec07f0fa6337c3ed80d90bfa00e470b833b1e4a3e541938fa891f706ac41087d301b234c4430c5fd002a22fc01c86ad81764e840528593030515be0a68972835703640d58cdf0bae04742b745d78fb61d5a2b7c1ab0ade0364402860500c6175c3568861021a)) (q (ReplayFast.packedGroup 6 0x174c04c415d83362db20adc3c707922ea209cc5cb04a904ae86c923b0ac2494a090c0090b9d045e1b4932e81fb57342ce89408107569c5d040778336067454a406ba79619ec2cf8c08807b002410e401581c24e6a009c2570d8e3092004c03d28ce00540318013007a0024155892d00d62fa45dd8bf117da1d3403b8a97264250cc1878be70cca2faa03bc6d3125a14a49fc895c80d7570c03580fd00ee1844041811716763afc7539433026e1484369840f1d71045e09f861101060e4408b94330c2655141878509078a1b740908eb51d4639bc3a28add1b7a240c4ad861b17ca38fa090c3910b6e04fc2fd81370e9a351c485890f11fe4c94090842b0d1e411c23341218be639a475092f7096d045e1c88b310962185c290868f0be604dc829857d209d020e5818df51bf650cc29086d3061e37e436e808280ef2acc62e8c91191a4c84a19874d190e322c347807681fb570c6fb8b3319123ac406885691cd64c84a1985fb027e04dc3a68e9f1d56119c3a287691b72256c71d406bab8601ac0c58c5d1922323429486d30b6e04dc3a6939327f2129c5c7406b8316322200ac03d28ce018c009803d001201ac00a86832b8624b430280fd022e048499094330c260c3c28486dd0da61fd46098bfd0106303a090c7f51545045e5459321022d03f66038b7311ee2a6a00ac06b0556004c00495c3007a24b407e80150322045e5bd8b7716e204e45b5406b832e03f4155818d007a004c128800900c6045cae18121096232cc64c8c7f286616dc40a868f05ca1b4c035924e824300f400480132b86018c08b8251024224b453781370c2655141878509078a1b740ad94330da604ac469890112a60b9420c872d102a32744948cac82b72afc55a8139902a0c0a095c5f311ea4c3c6a38164824331a45568c5f13b64c7440a86d32866148496492bf09aa4b5a08bd5c3125a034417286832a8a0f140c68a6f194a3254630874d102a5712089d077212a0c8c84140fd807a1842041c42b0be6020a042c5212471014e2cd858b00a5019e9e58c0280873f4c4ac833c802700f43418012802b06445b94013801200f4009892d0086018c00a93212866519c3098509022e02145038f011c56019c7704085810a203c75f4085810a4c8408980fc822f09cc5f84113810a4c8409b880f035a15cc75c4085901e3ac200ac0150026010c5368b3a80cf04dc2b98efa808700f40048013125a010c990943328ce184c284806300ce281c60d8f011c563bec770813715fd019e9908067010a3afc76c8ef50f023a52042c067264217cc0898c0f010a2ff2089d32100ce03f409b86d302264a5445a890b094e3ae40c68951141d044e9908ea712de0b940c6896d141d03f62f98e0b1c3a021621586e30da6020e22488f280cf301c7588e15089e0e24172896c808700f40048015002624b45a88b6315462cb430580631676063455f8cc52a5a05542dc85c1207a2bec33d84b12c1a2d1a009c015001200f4496808300c6004c02193212866519c4038a07102a3b047548bf31d76380409b8572808700f400480150106018c0099467125a010c5608aa5031a2cf2021c4b1125a17e43b3880b16062acc54b86170572184409f813708ce2cc2009c92d00ce4c84a1994670372004c2648a06802702140098c5d191a010c5b740858ece29bc3984067925a18143ad8b891ffa519c2db83910962354c09b874d0ece52f40334083807a184c662858d0306044c01e8cc50b1a4d941e285c1001216e42d1892d002a12c40318083140e2a9459e8b11165e33cc2f981371a8e1d342bb8913163e1d4ca9682d7102a1062041c80701060ae442b40838ece12c403380851522020c54c4085872e28f2033cb07164a33e49914015807a24b401e9467010a00545f8803d0c223a9c07c80091a5a3ac475f842b1bfe000c09b9295121e23e436984c4802b021401e80150c222f9caea800917d2148c5dd80030e9a1b4c9fc4015807a519c2db8085001200f400a8eb31d8238041c88d47026e243c99286111d52019c291842b273a096a00ac807010a03e4004803d01fa519c00a8ec1198a170408b8ea8802b000c07c86050ece298c3088cc5002a16340c19365009604847378dfb1d46214c033952d205a09246de4121abc237d408bc42b00ce03e49b7903d20b103f6004803d0c0a281c7358767098233142c685b926ca03441e2930b1302248c6fb85691135021607c8009007a02140cb8d3117460b8c6038be3198a16342dc85c126ca40f40c18c1317fa012c215827323fe48f412482a317690216004803d032e018c40a8085198a16e42e08a7c810b0b8c07c86050ece0644a338611010a24ac55b8a6f16ee22c45b84085998a1634a338611115e4d940c1903d078a012c04280fd05da0e2c4b7952d17722f0c215960b174d03f63b3841911a2235418489232a0e1bf43c9408599f21ad40684083871622c2004c03d125a00f4a15803d0d0600240418a97007a183459885b51676045c5908b0305722cd42fb8449010a05742588617026e1454347830f0dba04ac23d815b08ce1da458a91b712b62acc3a28af2810b18345988b3d0ece13744039458810700f43418009007a020c551811700c62a54548808501fa2a940ae84b1102a2a2c2548a9312b639e407982f9153a424a07ec60d153216cc4058d4e810b) (q (ReplayFast.packedGroup 6 0x27e2141c3490d6d09f600d802706664f8a126ca35145206544f441e98c6600840f488870c6e009412f823b238e46a4141908e81db07b402686370c6603b426a86f9017e3762076c1ed11320134010802501da10942138507009a17fc2ac86330f8a045a0f6c01b004a02ea0baca01140606544f140cb82fa032a031c063189236d41ec8dae80c7018c1ea83ec80c732141eb8c7680870f2c1e48c5680070934021806302ea07b413e8603000615740ce8cc127c6052457583f907f62b6c56c830105b62ba42e587731036150a16dc043000606740f6827d00c62bac2ae8cc107f62b541fc8ad915b60f143018175049a16bc3e282710a5e0ac62df846484e30dd4180874d111209c4493427d83da010c27e8aa9033a000a0f6c04303da09f415893a916cd0ac648f804284fb0c145c9827c83db0b6c0218003032a05d4031824d0e861d5c297874d087231146218a450f8a172c1ad8d270dfe220440d87e10f660ac4abf83fd0de62844a47883b199a07b216dd2a30a5e010c0018195060a10e416d856518710b6e21c804300060654126831b05b510e6182814904f905d6001817500850c1603194d51429030601f847108721cda031c0030086066c0ce819500c614bc3f1854b29d2108c060948515510306031852f0eae16fc3f1860301821f5423240638fc60c142af80630ac6030457445638006067402140638abe018c00180430b4a1f8c1269507033a260449184f301822b5a2afc00300c60c1427e80430b4a093462195071302248c2798c308abb000c021819b033a2a32031c0030086018c0ce8ada80c713f40318c34860b13f400187e30086066c0ce8305186a2e545948ada860b000c021819d033613f43f183050a972d9c0608a8c860b000c021819d09fa152c4f28c3115520c1461983a52b790c1600183cd0f8213f43f1824d066a0c143b68375060212cc200897f1302260c4c38abb0bba21ec30d882b0ea630bc1de92fd06861064123857f03920b2415e82bf017a038436e84ed1879152e0218003033a1f8c66093e3017a152c19a8d1107fe03ac2038ae28a97000c021819d0fc603041ad8ad889fb000c0ca804289e71d9c44e42e98ece1f040bc83e52ba225fc4c0887b261e248c9fe844c85b702dc61d4285826e2832031c7e30181010e03180428107503419981868087010c33e808315ce284c5c9808315ce284c13ed5cd066e02dc1a0860301821f148db80b519ae4eb4516404381062b9c5098043016e25ec9f194851b0635e405e80df0a5e362c3c584a71a8a21b2021c08315ce284c13e8d950b96331c0418ae7016e020c573808d1af24a8c2978d83085635041428d5101160ac41bb827d1b2a31041268d5f02f212cc1808d970dfe206c44086010ee60ff4aa580430de61bd442742858aba09f6620808309fa2b9a041cd4104fa020c07c82e92b4e2e849f0896905b633040a493e3236e35440018d5f049a0dd4180841911a2235443a88c312460d0c1de81cb050a0ac42798d950ee6172c1d3854b0fee25cc914454b8c0209342a1d54b0f8a2902279c24d0dd6222427984590a5d0ba60018d5f078e354413e91b7010509f62a180028107000c2a18d971abe09340418d51118a261c3a98003079a03e4ad38ba127c6052466080bd07fe03ac6c582e904fa0ac43bd8d9484fb35046cb8d5f049a020c6a888c5130620ac00187852ada18fc13e8d788107357c0018d97079a09343b78c412a5a020c4b495070a960b6c7894083810615761ad8d94810703e4041454b87163502021c043250d150e0c88c408a5f14bc0318d908a5f000c297819b173d14be00189b3275230fc9f180bd049a25ec05b80df1aee034426b85631b11123e164852f0a711206240848f0b4114fe7f18faf0e0e3f9225bc4b7247e4924382924a896f12dc38b870b24a112de25b92408a734b14389871f25a514be3868725259514a6388871d25a5116e317845b09710f8e16886e504924edc1f188ba89e3389c2788c668a4727a401440d381c2034a1d8cc0d01922eca0f2c3b1167e2d3c5a240c38186079227cc5ef150506ae2db81aa89e3043470944e58d3238ba24ac5c709291376a0889c089af17c42f780d088f72e4455e4385902611ea0fbc865070907b60f684d7236207da0f6c4d7202e07b480f44d7a07246c48a644d59432262207fc04d01c218b407f44cb8a4a2dca264c8131905131608d816c898314c469044b78e02490a24ac77526b112462038b2688670dcc21944838a3214ac5fb447b8a56250a234c6c727964efa233c5251cd50d76287835c88c7201c5ef44518abe2c02227c1eb186d11262d38964886b204c48e4135816e04d2207c5012885101e4068450870b0e143ec42ed85da34021f5d52109f10ec607c8a16855b055c5e74055855a0152101c7c7040509ce08e810f0a0209ca12cc6c704b1051e2ae8146826b539c09a42258c0608921ccc33b0d810df631c874080b3165402c402d83fe00b2199c0eb009a101a187c59f1a461ff2033c64907fa019a181c80d19250bbe16e837c85af09241e482cd0dca4edc4c188951a720a4216ac7c50c064d042dd867a84e702d4139428f83222caa13ec5dd2bf105760ca815c84e702c45de420d879a20c20f3d3b70dca092416883e31306225414880bd035b060c106818683570e642b541658baa) (ReplayFast.packedGroup 6 0x1f4c0c583eb075a0104365889f250e4a74931864d21ed062e00d960282eb4d04025805b10c504f60aa95cc821b4f8c0a486030aae16fca7487570faa05bc08784a281ff202c1c58f132a0d03b6087823e81470824a3690b480f3495c9098261233d019640a88f700f2338c63380650d222f142db80a31c5246dc4238de11b4a0e0c1e781cb03ed028e0328bc50ece56a44b383092a0e37ba03cc07900fe028c0cd8b8081471e1443583b300f20bac34880a3236e066c5db8341108e2e9c0f082f71e1d028e2d7819b17921d9c3cb89670612541c5dc407991ee03b400d800311ee307c175948518ca17bc03c8c5f08ee1b4c05b8c6080f31e1403c95cb075501e600188f7183e1a441ca82eb0f0a01e40019225016e318405186d3244d03b60cd8b6a80f30b2408f80b7254604d463084d7144a317a026d22d23de098c94c40278036009c02685cb1bfa01fc63380851c520f641ad8d271bde37842bc81790f82050c3b6888305fe331c012c01b00f20092069c01b2b7902560da82ee810b006c1ad88810dfe1dcc40d87c50b960ff4af487e11a2e1eca032c8f700fe319a026c0b7004e389c03f84f1102a37f2013c01b0b8a183c49687d3016a047423e816e804b5614974401b804a009c032801b084653a47d04025804e019400d842329d2009402694d51486273c5148a5f089628e40aa95cd05b5009e032802701da296a013c06514b60194013802500361114a304065804e006c0428065149a11140768a470fea27b2032c027012a0e5c2db8085004a01342138197031a034ca6a954d0f7e03b44db8a87097e0f340328a6681db006c21185b9090a53ea069c01b009a27e4a108990812b021400d842329d227742dc94fb088a121406940858036108ca748027004a013404286a901fe066ca6a8acb2b9a54b435289c9027a50e44e540858036108ca748540804f006c0428423004e2a142dc94fb14ba53a42428620804f006c042842329d2277c0cd8a5c804b2014a8294670035008628f93e68037006c0ba860501da0254042804d004229744d5810d031629544e7853519bd008600d817501da02540c88605010a01344dd810d135e14d40c68cdf1319006e0e394d5012a021400d8027004a00844fd89ef13ee27b44fe95070b52260449184f30a4505d607681c702ea03b41ac80ed038e0a0a076c0b7038e535404a804d003607a443c81ed125a03b40e284d7038e535404a808513f627bc4f689fd13e627c495487c1079a219a0f6c08509fe208a0f4c0b7038e535404a808509fe137407681c510f9071ea6a8085009a006c2138027084a0094316802103d202dc06f8acb0a0e4f8c9b481ed000652cc45183ad038e0fac21e41e9a9aa025404281e9137626fc25889a70b5209349858981124626ac279899e849b0f344d541ed809a109c21280eb173107a600d80250176553402681e9126e14d43e8861283d318b4319804d010a53540f486a30042009c012801b2966000c04a842503da2934543947b05ce208c52d824d249e0f34a0082a5255507b6a6a8021004e009400d94b3012a0214411819d148607b413e824d80060c1444382f92bb907a602686370c6602fc48a86f8838b02140dc84ea81ff03fc0dc86de81ff0214a6e89fa81eb0f1497a823a81db0214542841313f1034e04289cf13a6277c3fa89c0812b025431986390c5a18dca6b804d100a09ec0428a73102a295204ac805010a013431b86390c6618b4a6b96230d4650cc49680950c6618e4316863729ae0134402892d2866021440a86951375025600d8021012a02142118a5d14b2294c4e789ab0d1e10ac4f3408581da109c212804d28fa03b405b83d5009a17fc211801b0c6e18e401380250c6618b4010808514b6295451494d701a6273ca7094e9062e21e452c8a53299a283418d832f064e349c0e2915281a718cc31c83d50c5a18dc04294d7145203b405b8a5514b60134211842701a6221c98d949114a60a1452c40d384de021427e80ed016e295431b802504be290c0f18002810b10e4069888701da02dc1ea804d0846006ca74887901ea299c5388a7f05b203fc04240f581ea226407680b7009a006c21194e910f217fca7080d3110e0b6407f83fd28f2065491783cf13d503fe069888705b203d444c804d0bfe538407f84f507fa07a207fc88101eb03b402685ff29c2034c44386370c661be4565840501ea0d241eb82d9246903d61ea8a87146a0fa451f40d381da0f5402685ff0036109c0138425263603fc06985070a021b74284843902b2538413e824d01ea2a1c51f89f91196293207ac3d501ea146c1a48811032a13544f585ad0eda0f4c18540f581da02dc1ea80f514e110e607680b707aa18dc31c86330c5a000c36d843910ba535c17287d324a913f697f80ec89ab03b402689f10aea274221cc0ed016e0f543698a550e9229c21f6c43b21d60c9ca3743d581da013429e84ff103e18521a4c19513f90b6e0cc89aa81db03b416d89cf131a0aac0ce89dc85b70aac07682db126a26aa16dc1970af507b64d5857b139d05d64c882db13dd03b602685ff29c218e4013831703da03b402685590faa0da2076c1ed009a172c67080ed04fa18b400d81c700060d241d382fd27fe05d4ad981a9077744ec8a5832721490d262fa83ba860b0b9c17289aa85070a0c4c882db833a))))) (q (q (q (ReplayFast.packedGroup 6 0x59603f816515860b6219cc07f02ca0b660cd8bc682cb06740b2835c835b11642584165835a0e5c40b85af0f0a01fc19c819b17722f248db8847075a2edc0ad8ba705b2249c20c800310b61d0c46888d511b209244618923081647bc0b283810c121f7438b959e867301fc1e941ad833606b403f835c835b1d9c40b8a910372019419c87e3035a2e9c06f849b17810e5e3c2839706ba01fc1f58155033a2a448db95cd104a2f245e08ba70ece126eaf38daa86bb0654032433980fe00240cd849b2b5d0a2e03f8bbb029f066c145400b80ca01fc0058bbb0672002c03f85351bf617bc2aa8de7029e380409e8df701fa37e42038801017a13840d688cf2a5a375a09ec7c128c62494184835d118a37e409e8dd6829f379c4238d9b029e37d429780b71bee000c42d881b0fbe092436992108a5f46dc03f852f07521a8440d89948a5f171c4ff414f908e366c0a78df90dce1b441a0c0b71bed053eae6814f097d0ce6005828b83322c0a005c19b0a5e01fc29a8bc30a72126c2f7807f17722edc0058bc9035a1f0406f828b178214346d5400b80fe2e9c1a08bb9176e0f1c301800310b61bfc40d88810492000400586c1234a062c5e088a90a320c541df91df12620ce45ee418b9102206c3b995cd0de21634686824f0406062a29cc0092b5d14be03f80090a5e066cad745358b4a16c45e1452f80fe14bc0cd8bb88a5f05549b283c52b9a20948db807f0a5e01fc3e0819b174e2f045668daa8a5f066c5e443d383362a420d7c0b72b6501960d783d316d6317400495b306b631a477f806487a73174004819b18cd06be0048c67035e2dac0cd8c5c835f06bc0048c67103231720e1c8cd06c506be00495b3254631740048c6718ca16942f781c3035e31aa0e1c00305ca31640048c670eda0f4c62d88c5287e261c295875318be10641b99384835f02dc0018c6118ba002463385f105ca206429281af18d216bc53d860912621d4c0e18418835f0024633852518ba206436982e511022b0c36e8c650c321cba02ac14d035e0dc41d080548a471b1412e451ba4a6491438b924c896f11c44a687e0891f12dc24787190a71140686f921f064e495a27fc00906fe37f227ec6dd052202f415d446987f211a48e344578b960bbc4a493dc81cf00e401440938b96180c0a48cc11a224f8c1ff80e301ce05c46ec816f074e115c51d8029012604bc3d98771135913d62e583a727ca0a7c3dd8237242913c61af824089d71f14261c3f725e90cde18a87b519a90aee1a08ccb08450abe19390ea84ab05241a083372b9a02dc05a86d5005102266608009104613c41ff85cb0c0633040a493e309d60abc15d82a300fe376412a87d302de130c04487dd0fb61eb44168a3b00064ffc21d946f1c2e0cbc8a491450e16450a278c35b104513ae688835b09cf002441144dd8c8a11f226ac2df227d0a2614486c70fc1071e2fa81c70faa17b2141c283224e44dc190912886df1ddc202836e8037006c2b244bf8036341a0dbc01b036d126e00d8978890b006c335447d80362ef223bc01b14f111ae00d8a4e888b006c51641f1803607c206ac01b01a910e600d9044884f006c23e442580364e8a211c01b25d10a3600d828c80f7006c03d4413803611aa0c2c01b0309101600d894487b3006c9f440d78036035a1ebc01b26e90f5600d95e8879f006c6b343b580363c42127c01b049d0e5600d8788871f006c36b438d803618ea014c01b00510e0e12488b286ef1a4c3488edc86b30ddc1c78e42869321cc1bb8387071a2f2a18dc20d276a324a109c2131d4a145475b4317906621ac67e430b9456505459c4305860a3d2c7e283251f610c1618285e51eb90c1618e832b1f710bbe2e587b885d702cc05c80e885b73eb41308f6081d3006c07442858b0e165c3db4283850647b418e91dc85070cac19291d284fb1b4c777427b84f609f492f8327252d09f613d832d063e49d213dd11121d20c8487940cb8cda032a12fc55103ca496a126c32f28dd08fe196946e84130cec05d93a1004636720fbc32b065e43ca0f9c73f0fc107b67a08f5b04c63d120f0c1e106460ca4a4c826523a507862738265217e0c7485e41c79e9a3d2418f8f20838b57bc9a741b58f420bda03bc68d066500ae00d8cc101ba03ac07186032a5a503439c9365288e0c4c2c685930b3e06d40e28203005601dc35d87df031501de00d940d2a5a0c4c015860301c603ac06e8cc10e72511c9b28593036a07149c5859d0b1a000c00481c700ee02e45a08041007207ca0e3c009099a153203bc0b90bc600fc093915b038e010401c849b00ee00120e3d2cb240a09948c34127a2da4a9413291f080ef01dc1da920923f2430c3f2815f2a2501de576807714a100ae00d860301c603ac06e8cc12a5a1ce4a2393650b2606d40e2859d0b1a000c00487dd0fb6071c3d6802b0172010401c803f0a9a127c5a08af7000a049c0f4815f03c21fc4ad741e9a186099485641e182be2124ad74127a4de4b34ad581272209071e0e380b9008200e4365854d09362e7465f8004838f02e40208039007e1b2c2a695af09361a5caf68b9d04ca45820e2c00300120fac1d681c7038a1f7401c803f0d9656bc34b95ed04ca42a40af9008838f50ec05c84b8838b17ac3f086bb027612e20dad3650b3e1634660800910c61f143e487c70faa) (ReplayFast.packedGroup 6 0x20143ed841911a2234c461888d07860ef478182ff0efe07340dd83a12aa6004c8e241cd829a0bdc1d0955306da004c10a828282ff00240d58dd101fa09240bc83cb02fe3c0c61581c9878609dc9db417f801203f40d58dd1032e009c731818102ca05ec3e2806702fe3bfc17b417f8492002c00491c50742346cabf8640819303240bf82910afe225c48384ec8377346c0d48268835700240138e63035620142758c2a8357002407e83cb004e398c0c081970006059420c88d110be230c18481bb03560fdc91b87dd246602dc13e41bb832e03f41e581650832235c46d8009004e398c0c082f31a3606ec781877f07ee118436e86f51df2572c76e83771c0d06ee004818105e6346c0cb80fd0796059420c88d51a6e234418492a31dfa1f043f487eb0d3615f436e8ef9016e03842448eef1dba0ddc22441ab82f205ec00580091e061f041e187e90fd60f0412387650b021b7417f897102fe346c05e81a905860b0441683552279065e00480271cc60604001800905ba3bfc68d4181801205ec97841658012002c1c38d1b0712305c0138e6303223bfc5af414f83222c6a07ec195001203f40138e33029e0d6c40a8e98829f00240a78e9907e20a3a0a7c00901fa009c1ad8e328287009c004963681fb00240ca962c804f009c001407385421eb49c24027832a009a032c3d513fd009e03980b70322009c005837507a205ec00492eb1656509c43a88d12a6e0024687402780e6019401386010f8a0f5440d88810fc21bcc68a838e804f00240138073032202dc5b0407385ca01cc0bd800901fa06449758d0f08f503f6039800901fa3a643fa8e8681fb01cc032800b060203f40058335001223dc13e81432436122c99b87b5087609348a341438fbe0ebc18a921d129a002c89d832f219d03f60058375066a05ec00482f3075623dc2e7827d1a362cdc0d4914f02424592039c065004e0cd4004807301fa05060c88b6081fb0194013800b07a20cd40bd800900e610047788e9b0602063460c8d271a3a06a407e936b22a204861d7831481fb20b406fc6d322e101ce00580090f8a0f5440d8881199a111c3f086ef0db60ebc0de865f062a26542a38b9d2432450c192924480cb009c19a817b07fa002c0bd800900ca01cc37f8121031a2ecc1c18be080e70024b12406582860f4419a800900e6037c03286ff1ba20b3453a91d5238e122c90b40658012374c78182cd00c9037e00480df100a1f6c0dc8757051e05ec0058009095255a206fc07307a20cd4005800901be0c04459824714d247dca2a8417242d037e0048e9b0f8a06443fe8a45165501ce17b83d102860b24032800b06ea0cd40048073100a1f6c20c875711a2235443a88c31246037c74c8a7523aa0ef206fc00b00121da4375889b1d2501ce1e8814305920194005800900e63c0c74d8a69116501ce3e2830f0ffa162ca6f406580160dd419a80090dfe3a6c5348301077a231c43d861b11a60d1c1a184190eca292c40284f5074e343413c402780160dd400483dd004e0fa46d940278322002c1ba83dd00122caca86876d00160dd41ee87e302860f4419a817b05ca203c20c88d110be21d4184834b068e0bc422a87ed0392177c36e817f017a009c17984010589009e005800908023a6474781bb058e2b0c29b8489035201cc3e78e931d0e39f4215916a8017002c004806518ce37f4ab3818d004e2f12032c009001637f403f8bc500ca065c58640658012002c6fe8065082e104415d80bd01ba037c6d28e1b01fa38a437480031bde51a405b82911c26225c44a84a7120e260c276857d0fdd03f600580090576037c06e8dfd00ca104420b80fc827b50ec25c40fd900a002c0048e1b1b4a02f46fe8603102a1b9c713800305aa1f1417a888128d2060400082910bda4cbc44b84a5092a241c704851509d101960018009001637f403f8def00ca211ca1a952d1c520f146f084ff2705019600580091bde369403281e71c51019600580091bfa37bc6d283c910b651a4172807f236e378427f953711a223543a9889110ea230c49183bd060e13f4032406b8fbe1eca032c00b00122f146f0814109fe37f46f783c9146628c44408e27075a16dc1c095950ed23ddc7bd91eb0d161a242c181cd0dce1b82005c06b001600246f38dff02ca019403f8bbb029e0acc700889f0ece01fc5dd85af027a37dc07e8df908361464371898113062614491882b081606ac1df860919b237ec2e8828d2a2237d2159c00b02ca019403f8bbb029e01ac6f380031bfe46dc4238dd705da0eb46cd82d507b609248f0881323de1f743fb91e923d61b4c3738df701fa37e20d7c603268217b42c98591056606220b2c00b00d637fc409800b00d637fc0bd8009037256ca035c00b1bba002c0b2806b05b238040d78df70bde16941f2880d0a4a063ca1f8bbb0eda0d6c6eb41af80d605ec00481ae85b301ac0bd800b03262c0c0c780851775062e9b1833f067901ae00182d900ca0594005807f177616c40c58df5067237dc29286d3027a380440d938b00d614bc6cd87df0492078c08f9202867302dc16c418b8016019416c8165068201fc5dd85b1067237e406f95cd0b2616740aa89390316380409ec80d02790ce62f884a7100238044408ac30dba11e46fd42d980ca0a2e005828a82cb379c005c35d02f6059419c88190015)) (q (ReplayFast.packedGroup 6 0x15604287b508e201cc02a40858c0206bc1fd825880e75484005843d0d1a078420884bf22be0fec17c405583de002a012c0030f8a180400580090fc201540398025075a037c0428289011a1ef480d86bb0ef20e5418a865f050609141248cd281bf0094004821d00aa00943e287e101fa253406f40fd862a02dc1d740df875a002c00480df048902b639e8de4804b000c02a80730eae02b406487c5004a0ff452287fc8193002c00980c9102a04c42d7819d155e12c417280fc826300240098815001632c463882e50b5203f63a683c7124d0326009800925de32da012c0550f8a1f840058a45016e406c3fe88a3075e0a9415b865f062a17d4012944b075501ce02a8013001600240398757015a31b46408c8318fe0dd43b4874d033a406455880b718f502b63e287e10c0205249f0825527c60be405686b9011a20a41d580fd0df6032427d855a81fb180410386f102761614330816e819333043fc86b927c60e341c7944b14762a7a056c7c50c0209549f093e300b205243de901b0bda1aec2c587790efa02b41ca8315071e12e40a58a89093256140b786c9010e00a2039c0550f8a1f84300800b075a01cc042808d0f7a406c35d8779072a0c5432f85f4811b18040648761062a18c404640c9929a17d400540858f8a0feca9f8477262a1b641124073802600240ae8c8080ab1f143f086cd0006004c0058009001a13aca4080f50dba01546408c8309920b941c58419033a235c55888db0e5e10d4395851918f21a1c63e82a102b901563e287e129021b74006800309d603d436680130016002402a8c5318aa07ec1c582e52a6e067446b8aab11b61cbc21a872b0a3231343438c4f0542080202ac7c5001a000c275877f0ffa1924009800b04920b3402a8a6f00e60bdc04280c9069a03f489c91df064a484a07ec00901bf20542e740c9801647b48948099865e42fa046c117075d02160f5931704520cfc113821523c608bc8f390bf23da408c50591a080e7002c8e791c5069a470c19390ba80ab13ac32487c5001a004c004805523a2019e40c8815196d01563e2877f0ffa13ac3f0800b05f20bdc1d0808b086e07340e2825109e1009e40284ea8027065407e817907960024009802700aa000c0c682e500ce021460c87c10322203c550808d01921a6c3f58c0d0dba038429b8489180a2fec36985210132091c9a083c30a0e232443d88db11a61ccc03986871dad03260468009031a009c07e801300aa000c033808518320644550880f0f820b940bc83cb001625fc4c3887b0ea60f04a9b807305fe0e1ca3982f317150236004818d004e03f400980550006019c0428c1903222a8440787c10eee05e41e5817b0016023412380c910f60f0417f80df181a1a6c4c387532a6e01cc1c38b8b08263f6a06fc0fd07960024013818d002601540018067010a30643e08179011a091c064887b07820bfc3ee87db03222a8440782e5001602dc60286d301321b743f58983130e236c3a995970e5654dc03985090d0e0c8433482a50a350266070800b001212245fd852101322e2c1c3869317610326004818d004e03f400980550006019c0428c1903222a8440787c10796002c469897f2a6e1a6c3f58387181a1b745c580e10133076417982c0811b1f743ed8009031a009c07e801300aa000c033808518320644550880f05ca05e41e5800b0786232443d888f11a654dc0398387171602dc1798c050da6494c0fb826a810b206c275406780060024172818d00aa009c00980fd02f20f2c0bd8bb30492023460c8ac31102206c03386dd013230341d880848133206c3e288810006092400486ed0de2093c3f0809911920ef417f8203071e0e340de865b0cba26541d18bfb10722e2c34991fa81331b3444086f10dda093c36e881b0492002c004888f112a09ac167829103522a8405e8b8b074627fc19e858912fa06f2046c80f039102161488893112e21ec0eb80990bb60322039c00906e60e8c4ec841880ab050c013c027001201540a7802700aa002406f87571cbe004c07e83cb02f6000c04282e51cca100440780731c9602343ee80b71ca61b4c215903d254102360058009256a48dc046833f22ea0cac0d49283074e33aa046c33d25560e9c3498cea80e71d5c05b85cb011a56940048e5f0016394c0988e5b05424d2403993530925037e0bf802700aa00240098165074e33ac07e83cb02f6002c00180850eba1f7c05b81a90382100406f8e5282cb05b40b28055002603f41e5802702f6002c004823102fe022c2bc8ceb000602140d4840122bd05fe0048055004e053a0b2c055004e00240a7816500120154013800b011a022c725857919d600ec34991630352000a0b2c0130d3e05063ed834480ab0d6c009c00300aa05fc0b28013001219e417c8815031a06440048aa1279a002c8e887db0eae473c3a684b080ab05fc0b280fd0016004c1c583cb004e05ec004881505ca118c0c69537028223443e288c3032254641de8b1b05fe1dfc1fb906929920bf402a91c682ff23dc0094165802623dc07e80090492059400980fd0012002c1c584630282063417282470796009c0bd81912a322c6c83484eb07ee0bf456787dd0a661a449a99230828300240a0416583222be2009c17b0012173c0018009035637440cb818102ca009c73180fd02f20f2c005824902fe) (q (ReplayFast.packedGroup 6 0x49e093918922aa0c9c8564127824e49c41919106827b462c968832f221104c619790ec824f0c9419790e682070ccc23e40bf820602fc18541038a4a2e6a05fc10301de02fc26041039d5e02fc07740f581ba103a072c00901de004c07285310a322ae2079c0091852004c67d40ef81de3adc28e8b3881df14c428c8b3481cb01a428e80de81c7038c02a850f00d1038e29285191d55031600482130026002406280690a2a326a062c52b0a32325a040c7dd1146406a034c0091956004c75b40558012328c0098eae800b020407280550012087409e800502da560c973806902820bba034c22900120874043800300164bac9b380c50eae01a43a680c8818b00249758229043a0244043800300161f6c3ea8e1925c64e841b494ad018a037c0718b351662144c687949281c7002c009838b102e2ae455a8513251d037e0048abd00262ce2062c00b0012037c06280130716326c655851722c209948f240c5991e3a9475b80c50a2e425c83e832903d1037e0c9819d190e14b4409949280d34d9c03440c9aad212c464681931d7901a600580690192459c8c8878d0aa61f4c70b871723110326132832923d901a68658265216500160a980e50102002410e83a725d608cc99d958712760e8410d8227027a056402a81eb0006002c36680051a1a0c5418987b52ada18ac3e3801f0046006403487e108864e8470b84bb06d203bc06480e31a5210043fb826f01be03cc08181271fd503ce258874d232240544e6917e81bf1b34132813101e603ec25880df0e9a27348fe40f3a1161c1484340c9801208740ac81eb001608ec13780f304ca04c40649087210a41cc07a9088819305f407d8ab301922ac2079c26f01e6400c7f5900f2002040c06540f38d9a049c0be80fb01e62e146954127a0fa41e4838907f01eb041c01640f382fa03ec0378b852305038e36680e301ea049a002c00925d60874001800b02ea128c07980b902ca172400240f3a5c656140058009084e4e84014836900be03cc15382a3100630ac06c8823092505d600587c50fa61f5420080d90926038c8b9878724c90596001800b0012010405c849f000b0be4366826f0aa2079400281e922b60c8c8c191771c0a446a09ec5870279054e04080e5001208741199587014e016c9a09367145e04f62cc94de81030bcc08d80e5000602dc05880b50102021477f801b030a24ec11d8a37172e05641798003279a047c088811b00161b34113821b2b02049c22287b501c603d683d916b00de402a042c00901ea004c04240f595c204f40cd80f4827b1b4c651408180060bcc07280b7279a02d4058811f0222046c02a800b00121b341fe84031dfe104c30087c502ca054c113834d074604bc222807b01020ab45ce85890b1e07a48ad856d0bda04f4424415382a609020b2c1db06be11120a9c7c5016e1b3498b8471018212743f088051036173c0dc8ae1150202343a681d1263e4a4a072c0e5029f02c408880b508f9039602a800902a60be40a7952d12c605741fd8973053a060c2c6859d0b3e34340b29317045200fc2ec943d08fa208c61583eb016603940fe81e5251d05960c185930c06002c12085f500721f54971847c82bb00ac17c415385f200ac00182f912c654b413782330436089c301817b00aa07ac005829712e6060c2c98d0d02a609940b287150e0205748ce87d309450596807907f223a463c07d866e82bb1c048be90131c0a44820a9c14b0e0244d48ed83232191053e660897327c5052e89890c50646475a0a1c4730f9609245d64131a0560cbc7f940e384ca430419791f481bf34ac8628561241902a67f8900680ab08d411b816d0d9a015401e833f046a000c005800905f254b401583fb052e25cc0c18ccb0b26054c68681e10bea071c3ed80a903de00a461580b90d42097a015c18701c605d40154055846a08dc0b6821f067e000c00480b70162044405a811f05e611f49e6805515c202163698067a7023aba02ac00b00121b34009805500ce02143ed8dc90ae2023406f80f58da62dca06fc3890d2e04dc13290a8811b2ddc0cd8cb0810b004c00594930aa61f543da807313ea0dbc53781f880e7195439d82050cea0e641c640678026002440280670d3a1a641da87e10e761ed43cd824f02a2100c4fa860107310156005925b0bea1f6c38d81ee804b000c3e28013001200943ef8055001a13ac324806705ca01cc17c808524a901ce00980030f8a015400684eb05ca03d400480670efe1ff4a4080250fbe1d0c300808d05ee01cc06f8413023602c408880b51dfe29bc2e78d190d0e04c45a5812f088a01ec22f82ac826313c409840df844e4cfc09840738f8a5204300943b0d86287202ac0250fbe000c3e28601002600243da805500e6019c09880df05ca0232098c00b08e207ba06fc00b0756089c1798b8707fa124a046d2551f5a51ac042d1d104ca11c43aa407380aa000c3e28601001201cc06482b1043901ce0098009190206745584055804a1ed43ef874300061f14300808500aa0eb466093e104aa0f1400182f900e6023440b85af033a0b948e8892716260924577408d801219e440a925523a2099425b875480e70be400489d700e606748ea8a75238501ce17c8b2d1a1e577457d4055810a1804005800900aa4f8412a82f900e60dd41c58dad033a398a039c4710879) (ReplayFast.packedGroup 6 0x6a40c9413982722cf20d2c2a30305068e0d1838707160dd467641a386b233f41bd8ce88327464c89181ff202d05e6502852d182105de93b83272225056e8ef90cd064e484a0a2c00d167904ce0068ac081ff3d3c1b880d881d72cf4762819903262fcc6608c92817b2384099842e815f089c11a8666812b029c14b805b0ffd01fe0068aa500fe000c05782f9151e2a5c172881b100a002c0098277152a2a2c12483c908d2106404a8a92815f2a5c0068aa500262a2c1fd802a80ff2a5c03f800d004a2a9203fca97002601fc545409586020692044d1b7043901fe54882ab154200340018aa5152e2a54394938b1526056c547830106ea0b3412483bd10f6234c40c8418809f013c014400d801604e400680af00fe05e400984b3162901fe00681cb00fe0224549819b16290226006807f155e4f8c05e8cc103961f8c08683ff096203ac2038b1680ff000c03f80af00164f3c559407f815e04e4462898508162604491800d0396002c3f1808900fe052466093e307fe03ac08684b12ada22241df8b470a262d5a03fc089015e002c18083df027223144bf887b077a000c124824b0346260430d892308961db40e5807f154616bc1bd93f10f2e0f841a181450cda1d2c3a3891b152e21dc04a81d2811302bc00581390006112c0068089279e2a5a044c7e3029233049f185cb07fe0d8c0b78039066604bc0ec8089012502be0578a95001a072c3f181771562052466093e301fe0f1405e8b2d07fe03ac593956d0d622c8a0bbc013164103fe0578a95001a072c3f18cc127c602f456183ff096203ac248400d8396003459080ff03362a5207fc35b001a2c840098ab10396002c09c8b2d0b5e0e2c00180ff152a0434660952d09620f145788291059a3fba07fc00d015f072c0cd8b20801b03fc138800d01fe072c0aa819b00060d6ca968205151d003607f8ac304e2180c00181cb00160024258835b152e04dc00682b1166a1f8c20386e3017a3cd49b48176801b180c7278af30492003405593cb015e095c2c7890c84e300241ad821c81ff03fc25881cb001604e41388b3b00061d9c14e84f915662a5c660952d078a2bcc985824912fe260443d930f12460ef4226831f19a109c60e580ff0962169400582712abe0a42138c1cb0336004c09c8aa3157e000c9f1952d017a0f8c57d40ff839609c408680ff1676066c55140ff81fe000c301855700120ac6a9680af05272bcc143c249001903fe0e5800b033603fc001952d059a2a3a138c1cb001611441388ab3157e066c07f800315160b742df856f03a109c60e5813900262cec2d7930b031e260454b89230eae10cc45241cb8012002c0018b3901be2cac9e78b1b02aa54b41028af882731f8c09c8d0a832b04dc14341398556203c4038b3a80ff26a403f8195056101fe4d482b1103226a415882b300fe26c415885190272263c21093e327c2043405e89990962528c9ed83be827326a415882b30562263c9f180bd137a01fc4d8810d080e12c203fc98f00fe26e409c89bd1352114c4cc82b9131646dc4d289a1056233041e288170b5e04342588271133904e603f89b9131e26a415c898b134a541c4c08923056216bc08684b10522267203fc9a90562263c15d82b308a6266466093e300fe0d6c1e280bd134a268409c837506020e9c4c982d303960d0c45b889505261b7444042bb931e0ae44c58cc127c60d6c34042b983360ac2159c19b13150ac600489b4855b00144164035883a00d42178e2311bd0a2e2c785910d0a344a137cf311fbe0c9c7da41e39ec23d8c2f640c78f6216841a88d0c801b003413782f905a24744590800105a209bc17c8f730fb61f743e991cf03c617b459984af01de2cd48e486e708fe473430b881b02ed003613782f905a22ce430391c91a161f14687880500020a2c59082b1001a0ab458a8a891d86031a158c6ff12220872156cb21199618f458a80c786260c048e140c38186314c0638caa854f16242c6805e83d307a488240af815e1b1c2f642a1807205b2145c605051656ca126c7cd04990a7640482e8812b0f1c04a4291901613ca147c5e708b503fe1e680fe851b2f343394205901e0b5a08bc205022d09e613c839285134f2c1f7427d89de577a13cc44f062d09de15c838b154509ae1b985f484d30ff41ea840084bf485c910831f21a5073e0e7887084b33ecc7df831d1e9d093630086c10739091e7e68fcb0e3a3e6a118c3a708ad08be9b2822982aa3432112c35f289d08362588b3108562cca0e8c1d1154d08061fe823b02a5018e0cd806317ea144c60040638a3e14345fb404380c60c6c106804283fb0eec0b2c165219e0c9486e41658646212a0a9c16502a507e600587df0fba028a0fad193221a0cbc96d41e7a2724334197921283b726b4a06831883b3333c39d89ad26c9075e8a690df065e495a0e8c01315910736005833b039901ae2c2806a839b3eec7b083251fcd07262908ea4838b0cec18241bb801600241c4848306fd06be0fa867e835717fc2714197869e0d3415f41919ea23cbc1978fd0831b06348569189065a45820c6c18d220e0cac878418d86520cbc946418195a2437a0bfc0d90a2105d68a1921906464352098c013297d028e051915d026249e20b2c16522e60c9c8a84165865e0c8c9344153a1c642ac19290fe82834ad48ba832f2201)))) (q (q (ReplayFast.packedGroup 6 0x1ec08d811d251203a419692530e4a4b32074d0d90e4a441203dd04920d60cb47fd405d801609ec99b8335073e18a4058825d016e03e401f81eb262e0184239805d2bda01ec121884d06ca03a420481091a0a2f9a03dc061042a0bcc08f8287093a050a022c0b10fa620b440287db0fba092c98b8571016e036c07c839f0c5618a401f81eb00160024113822d042e095c19a83a3008a26b40ed85cf037201ec91d903500ba46ba03dc1a101ee4b0403d92a081ef017407b41a1a0d6414403dc74d00f50176018847300b903de85c91bf2372158403dc40d19190176024805d1c050116202825d01f207ac005826f043208dc0ff8445025e00c4239804500f601c425c883d0bda4db407b81a11edd095e3ed85710c561f743e9803300160eb418a879f0f5e206c1378219046e07fc2398257087250f406c840105ca43f469292ae84af18a431386cf05220364200870d2559036e1cf862b0c5200fc0458b971dfe349c21395871e1a085c97992e3062a17b422284b901b60a9a125c82d262e1f743ed8033100a0e7c315824b257a4b54005857122160cb42b08327252249cc113822d135a076c9249065254e057c2068bed191a0e9c478424b873e18ac98b92bd25aa002c004857122161934196856124e64a440ed80c8846f4b04881832724d900b68089185223e00b4857408d811a323210cd06b1ff60c9c81f41cf835204c60798131296a308a0a4c27500263c6c610410d81b210040e7403380061f6c9cc8033001617d43d6810d0432368a086d3990066002c0fe810d0d9a099c420883501130224005410da73200cc00587dd1f6e09bc044d36705260abc21d4033821a1f14300833b28d6043400187dd06761f140a486010fb62014005800900660cfc9718089016a02dc08f82190222046c158818d08fa173c04281b92bda132c5bc40899b46022210cc24b04ae572c1384033a732043400187dd067600cc3e281490c021f6c005800905720a4c97185ed08760cbc10c80b71b9215c411b877f06a20d34a6295df0bc61fcc27b81230b4205ac24b85cc846f0eb418a801b158d086621d84a30ae20acc2b084b08067000c07c82371b4600cc08687c5029218043ed800b00121f7419d82930576128c21d8571065e0acc2b080c903b608a48db862b0c6208641d642bb86761804a354293a6ce51ba11bc0f9000604343ed939901121f14300833b0fba51ac15c4089821a002417e82f9046e05b40448cf1188d05ce5f7801316f105c632b8826829b05c40a68d0c8293206c086c29300120cfc41187ad0f560aec3ee87db021a08dc0a482f302e600f20a4c00b0806010c0028545255e0cac8b8410d85260024001833f10461eb415d87dd0fb6002c17e80d3016e02140a4810d215e0cb48cb42938fb60a4c16484e70f3a1eac3ee82c685930024a5c42c78006176415c42c3802629ba149c0a700120b1c15d9357279a007416182930fa60cec9a085ed0bfe122c3ed800b0a460b241678fc71ebe0ca479b42cf859e0cac1978f2a859f3c841968f4c85931eb4108834f0766252c35f401d803a007c9d542c78c5e18c499e42c38fa60cec9a085ed0bfe4d5424587db26ae0aec16194bb018a1a9c768800b023a0632162c06303190b0e3ed9357057617fc0058009297603142a78fc11ea20cac7e842bb8c060b0415d833b0fa651aa160c229057f2d349b2897303050aee27387ad0f461f749cc8003057308fc00542b3a28245ec131912c843355b435140a981523fc4820832f1fe9042e085810504310ac6a0e8b97129508fe11f843c855701640c141c5838a002a14ec4c505f90a4e350882285231bdc2ff88c10bd90a261b08d0c850f468485b832d234509de40194c511590816102886e847f08fc21d42718f5a08d41d542578f5a5472125c7ad11c905ce0b984ab1a1908461a68400841b098c8974205840a0cb418f921c840b437419090ce83ff494c86c8327243507862f681e3065e3ce20a2c00b028a005c8db8ab2835b04dc03f40ff8b2603fa0cac60118563f8c7d782671ec504ce0a28013026501a6179821c80c700240ca801300c6326c651850b00d10656673806780ce32220a4d165021b002c0d48111016a02c408d95ed02da11f46e3801316c902ae2e583a709c902760048c2a80cb0b9c1728144802f02745598b1500ca2cec0048017183a2c8459d942710ea259c59c85af0ed2343c1f381ad0f2502760328b3b162a002400b8b390ed230740868149096217bc1c2956d166101960a2819500ca027400140658b96220437f877310361f1430083fd04d2019437987e10f660e9c003948f07e6121c0638a6a813b2c840a2809d27c64e2c0558292832b051440d809d043a4e2c0018b2115e60a24143401780fe1e1459c8d0f03c22cf430087c503fe2c543b48b0309f212c42ab8017032a4e820ffc1ff03c32ce403f8b21040a078410842058f0a343c47e41e1964254b45798003279a0a1a0cac017043a05144d18af30166000c21c867b050e2c8200bc01701722cca00bc07f043a05140448b15002e2c0c25d8b2106020de400c8313167217c430185b10006010401c803f032a155c2b8949126ce0eb43ef81e1229d065658a8b03060201fc1bc87c5096204dc0ca90e11e52439430b83a90bda0834440827d12d507fe0448b3c83a70d341a782c68397) (q (ReplayFast.packedGroup 6 0x10402280b7005a006c01980090222046c08f800500ea01b427b82f7010a54bc1d2882280eb006c0b6808480e30cec2f69367008a02c405b800b2852577c31486350882011c088811b023e1274036816d058901b618a89ad03a609dc021916f0e2e45b2023c315001608fc4d6819704ee010c2994045867602dc0058603097e08a4ae69367169a50a411f863503b5010600e80b700361f4c1cf882d0c5218ac06d8041266e0c6420980850c065734a144041803620b43e9801d016e036c04280318d1a12fa00ec01d005a006c3ee87db001601041cf882d006218a40029371040a098c3384041801620d44208035011100c63ee87d30fb6002498b839f105a00fc5e680af0062180c35682eb00820e8c1fc88228083007434686030fa61ab4059810305d61f74019804507fe561c3fb8e17091d00c61cf862926e21f6c41687dd262e02bc5e680c1007e006c3e9800b00120874064807b084e0e9c1d095872742385cab692eb06d21d340628040803b00b400d87dd0fa61f6c0198009006200741cf882d266e18ac1d081db0439007601987db0fa61f7400d802d00620cec01a801d001210eca378647008e4b8c25182b30ae21584064822903b64d940c187352b72007c9fd84bb06d210c407888e307f64de441187850e9d011e7a082630619007619d80a7003a122c9cb93cd26ce0d341a7952d0bfe1afa018c00b067600d401882b926ce0b3c7af4031867600d40188039001600241cf882d26ae4cdc060862b06324fec1b48037043a032403d82311c2e4bac3a680e5008349141319206806f007ca969445199500c619d800b001205b410e860304524d9c9b2823f109a090c416402d80361f743ed8031008200dc01a802c806f099c19d8035006d010613381a7001607f401ac00505f900c600d82650fb6002c01880350082477419190ca80830cbc19290bc806b1f6c00d8267006200d40d3803305360a649a0800b016e02d4058811b023e4dc4093847d0a0618a40628441093900d60b2800a8063006c13387d30fb600cc19d8031006a00de00593671e4e0cbc7d54035a6820cec0d3800b016e02d49b3811b023e4f3445e8083145e16542ff8f0d03221284031403180361f743ed8033005a099408f8031241a1c5c903403184ca002c0d3832f218a1c5c0f4402d834e002ca37832f0875006e01b87dd0fa61f6c019800b0092006c7ad91971eae463485792e30bda0cb48b29367226600c402084d10946110407c86290c5612e44d6831522e20d3c2098353223e0a04016903d146e16f41d981eb0196420408880ec805b03e47ab8f5b0a761204016403180361f7401b87db0fa63d6c7ab93672266002c8cb90af065a459402485ed094a00cc8c68f551eb20024402857122f6158401880c9016e00d48b88047002606e475e84c71d7e0e94a504047801231fc6468cb1076e0ee420684d71232222c13640358fba42bc3ed91970ac2002c1969165006646347ad80490fa60a241a689ad2b7210041fe8635024a50a43fb888101c20eb4979908102d600d480840319eb63d5c9b391330452060c9b283c5056a447c0188e6f049236f415180dd07f601948a34031808e0b8c16e8031096209cc808404784da56d420c401b8fb61f7401b800b00921f4c01981a90362006c19781f71e623ccc2f692e3221600249b3843b218e01b407c80b7023e044408d910520ea3fec050804708ea01c441e88450e16443caef84df019a033c009824908ce39c2036cf331e62128c17e8233043642e403693fb062656e41a883a117a101b688591031ff611cc7998f310976383c0369105093a09240838b2280371f6c3ee80370fa600cc0048fdf25aa3f8400d80751c1e4b3438592dd016e0a4c10e896305f101d6005911106524a5c0d480bd2582002c8888329252e0124004807527f6087418995b909b501d67f08fdf0526444403a811b2bf502f67f08fdf00160124251844126ce03e43158293241e26b418a8111255e0d3c85080cb237d006e3ed87dd0016444419492971fc23f7c01b80490eae03a407b80bd0082006c21f40e98fa61f743ed8fdf1fc217b407484d1258102f60ac87db0fba4b04005911106524a5c7f0803325aa3f7c01b804901ee01d607c841d1fc23f7c00581b10352067c9b38293241e046c088906b214211cc03a80a1008e20f441f80bd124103de9fd831305260e8417e40e982b21f6c3ee800b22220ca494b87d31fbe3f8401992d5036206cc0d480370976383c966846d085a239c421841f20d602dc14980bb84660bf2024c049017649d4191911081770cbc19290e88093465c857832722ad00c60248473006201c4168893f107901761618108808b4e3c1d64037849620b43ee87d30fb600cc005839f007e18ac022805d017600dc21c847d01d209ec19d933706320da4a96801f01e103a6301817b073e18ac01f93170016089c11681db04de08dc09781ff0432383c199810b08e6127457a82cd028900de01f839f0c56002402e80bb09764c5c2b880c9043a00dc213836900f6383cad580e926260312074c15903d6002c113822d074204ac18a810b046e273410c407b9e1a08b4a57405d80160024011831904de09ec971822d0c063c3410e40458fa620b440287db0fba092c98b8571016e036c019800b008a01749609285065a440a02ec00b00ba) (ReplayFast.packedGroup 6 0x314070836728d6165c06840e180960a5c00d829b262a4d0414c80a70016122c08640c580160cec47480d904b1029e30180e080d30e84034407b8746028202dc00b0b26164419d83710312036407f8f2d06463eca025c01b014e016c02588510fc1012e062804b00f6180c0c1859326cd01ee07293712876003c4289397001203b403d821d016e02147ee87111f4901ee0729371287603141348851279a4e5c053805b26ce01ec15440ed90a24e5c9a08471014e016c07685e101b64d9a076c01b0a7d031607293712876003c9cb888110a24d04053805b0036218c07680c50a7d03b6053805b2682218c072937128764e5c440885108e217849b380ed00f71e9c03d40c580360024062824681db002cafa861d021a099c1b581c681d3133413e40e58aae11c400d80090fbe1d7c0ca936681c316ec0c440dd80160ff411d854481ab006c19b405d8012173c02e821c81a7034c0ec80d50005036e00d800b1f763d841918f3881ab05543bb860326c61f7c3ea80c92a5a19ec875803100820aac2d040d38006006c3bb87b326a605549b2801b001600241a683f501460bdc04f8cc9059607f2068c73b02a21ed2066c22b1b3d02863ef800f001603249b183a90141032e17b82a50546006c06580cd119a062c0c1888108021ddc01640cd8006032c00d800b00120bdc15280cd036a30ac013802503521f141fd901b03461f84abf859b0ef21df48b0952f071e038a066c01b001603342a980cf803606fcabf80191b39033600d800b105a0912065c0cb075603341fb82f6819b032c1d5834d0036002c0048c2b105a028a065c003001e0ea41a682f707ea0a9400783a901924dac005812703f204c40d4870f2162466c1939158805b006c00587b7005a0632064c01b05ee13ac007952d105a0bdc17e800b0012012404f81a900ca00240629171023e0a948c2870f2329031620880872c722034049c18f17e5021e1818c8e8093006c005804905fa019605b80848093073c8cc403b8eaa06a4060400f8092003c1ad87b4801f0124007808726c5003e0018049010e00ec04982fd074a03140078065015f10949f14065801606a413486ff0266036426a400f818a02bc02480870076024c17e87a7074a172c00d800b27be083c46e800f07aa09a406c806502fd031604380930b9603149ef80c0818b00e406093e30d1a11ac19986608183002406040af810e00ec1d283730092006c005958714764f8c13486ff01b205fc05781a91e9d03060e880f3033a2eba05ec04121d502be00580f3015e004c4088c2c815f33fc6748cef07ba308a049c0490eba021c0e080bd0b9600ec1d28093015e021c00d800b001206dc0bf80d91992027c00182cb03520bdc89f40bd8b96012401d83a5012602bc3ef87a7010e006c0058009132e03640bf8003013e06a48b8871522dd02be0db84008127012401d83a50b961bfc1ea80928083002c000843b0646010201dc0d302da0124043803b00160bf49ff861c8157006c00581f50326286c197820b1ffd026e00d81770015022606c840102a50126043882d010e006c43485cb0092022437f8ccd05f6024e1cd83fc81130124043801b10d2172c005808905fa0364200815302365692024c0030126006c43485cb00921f5c04d86010ee622043d9948f1146001c09d409b810e024c00d886900160024044809f01b210040d482e1227d012600d800b0fc21f1c18a80490e3a07f2049c087003621a4049801b0016028c18a873f0c5618d43f086db03ae02dc9ff4093810e172c17e839b003621a404986ff199a0ff2049c01b10d2100406c81410015022600d88690125021e00d83a703860e9c0b683a7010e16641b140878036022400d8003051a4f5c043809101560e9c005824f0fbe1f543ac809b0c3a5614afa802904c61d4400092e281431ed4086409b8b960c5418c85e10eee12d40a34089874e502c710406586b6002c37f88050006019404483a7053e097a044c009001620b4af2809e810707c417c407b9faa3f647cf87011f4d0176005839100b901d6751813717cd01c6038808c80bf002402f4071a9423af2036c00902e500b62c485c70059019ea50808c80bf019c02a801303362dca023c00b00120752022c5bf2546119200dc01b000501067ab82631e8500ce29281c8805b1414062401d895a36fc04d8e7080370074016801b0fba1f6c00580b5016201040198841106a17d4044811b000a01141d583a90f5e06140b740458fb600cc0058041003a00b442087dd106a022408f81270036001408d8111006202c405a80b70826111402281df05ed011602f95791276117403140338082007405b802d00361f743e987db006601140238f5300da1c647a2406d8bfe16542c3811b023e3c3425080631ea1011e3ed87d30fba00740208045067602c405a80b7005a006c9b385ed008e108c18c831302ae18ac31a873d088212e42b880d508ba01b42d0811b00ea0d3c153404786764d9c3ed87d30fba00740208045016202d405b802d0036007c09680470c560df4220857100da046c002807507560ea43d7816e80db10eca3782b30ac21b4c068404780661f6c3e987dd003600b400e804100e204b419d85ed26ce011405b800b062a01b411f804706a613bc27d84f7024616840b5808480db0c543e9833b0bda4d9c3ed87dd003a))) (q (ReplayFast.packedGroup 6 0xbcc00a83310d760c5436d805106d2063437b81bb017d005600882f3001e00f2003c011001a00240038c2b001e0054179803d001a00240038c2b00361f7c46682be802b003400480071856004400d87df067a087c46687d70c960afc00d89f50ca20372003c7d70fbe006c00a833d19ca2204129800700771ae40de83690df500563ef800d0016005417c8027804e17d400d9455015a0c5200ac01105e6006c01287df006a0054894802d8012003401681fa802b002400681fb002a00b61248e73102639c200ac035001602648f64011801a006c0058009002200b408c82fd023e1f7c17b81b51856032c0d481f1209a00548b086d900a62e72016c2fd0036196c3ef8285016e071400bc6bb0db5004600d800b0022003c32d82fd0692047c0888777082602dc0c188a30fbe00b2008c11902da09e2006c003009200d400d803b001a005c3ef8078801b0124026803b001a006c008805b05fa02dc05880b5023e044423e805d008a405c85a918b2106057c03791812bee2b0c0504045806a006c3ea800d001606a41328131205a3e4c904908d02b2011403795f723fd017600d8049009a00ec00887df00b60bf405880b5022211f4006800b2332444c0d48323026249dc99d8223209a0524958405b803600443ef8049009a00ec0058009000a4664889832324ee088c3da81d925620d4c034904d00850046024804d007600d400d9213233e099400892de809b0124001804d0077006c238882d129a016c01d404d80060134006801b001600242a981ef0f6a4d2c3ef87d50676008c00c812d002e05b4033847d00ba087456180b7023e57dca49807b00c617fc2f084b5049e0a3c3d280c903ba090203dc01b14121a840644067803204449e1821d06d200da026c003006a006c8f78049253a1f7c94c826508e245a2024c01b00160124001804d0a92019c03d832d245a098c25e407b8036002c2a4804d21be098c21440678036002c2a4806700f60cb419090ed22260014067407b80360ab494c40678036002c4a6854880a325d41d7404d806a006c00591ef065a4332024c00300921d0c01a801b00164c5c2b8804d105a01440ad404d8092002c0049337019e0d341d083a3009608742e7874d03720232024c743001a006c0058009039a012400780030136029c0688777009a028c2de807b069e0d4426d8131035202ac7b190b50f6219dc0b8815f230201b42b08066814f0e8c00d800b01460c543e380b7075e1f8204dc049001e006c3a181cd0016002410e8ca101360e8c05181db06261f1c00c80ed0fc1026e068807b09b50126024800280974d946608155075901263a1800d0036002c00480a300221f8400b87c50f8e0c544d681db069e0504021806900920bf44a581490d56072a008c01b0016028c3eb804b09a604843eb804b0d7a006c00580a3006a01ec1a8834f06a605049b287fd008600440cb85e305790046021800d0036002c004801100d2072c0a4407f94924d9202dc00525bd0146113894d0036002c280803b04c6026a025c01b0016012c2f681e11fcd0136006801b0016405c7ff832f20dd0036001804d001a005c08c8005009a003402d801b001646641949112801b0134006801b00a2002a02dc04d001a00d400d800b23de45a4132929900a31f7c2a9404d801a00d400d800323b225340268003129a4764238803b00160cb402d805123b2006c86f405b8016000c4a691d908e200ec196801b222501460058003129a4764238803b065a00d400d8263219900ee01a801b24264b7c1319256802f00d400d8755018a1e0a006cbcd006a006c0058051001a046c00b80030fbe1d5487583230875005e006811b021e01445e6873b03b226b402d800f01160eac1a78003002e00ea02dc0510e7626b400681d90236043c5e680030076005c1108ba4807700d400d91d10fbe031200bc035057a006c8fb80f700b60984846400d80a2002401d800d03b20872006c009003600ec6508bcd0072002c06d80e1043a08cc3468181009e03940c3818308fa04041ab92e3001a01fc00b87c5014d00ee0288bcd0072006c005816b02d200ec4ab83a10f6a3ef406d812f014a00a201dc051179a00d400d800b015e0bf43ef803b000502963ea92e2809f00e4052804e815f076405740518006006c0058bcd006a079c02880c1023a043c08d813d03ae098407883a904721c940fa40f18016006c0eb80a306a20d3c1a6818301ee0502060cbcd007202ec00d800b014600d407881e680a3006c0058bcd014600d40f38039001e05ac07983ab069e0d341a98141198204640eb82db04c210347b1805101ee467c08780c081ef00d400d82bd00b6420a060c0c1012e0b7c442861681e7006c5e6800b014600d40f380390466022c078c1d705b603141308f6301db1f5c09d820881cb006c089800a81c3002410e95fd09b903461d4800f0755031601a801b0eaa193c33140a783362d8201ac0350005025638487230a5101ee00d800b0aa60d34051405b84fe05f42068c4a806b214401a404b8036002c7f481e3065e3cea01ac01b006a1f8423785e926cd00d623887d500960a6414d9341003600249b888bd279a02540538295018a016c2f6807b185650ec7f18005006a028695183b280f7028403d80051e0e3f2a062c7d500960a6414d934100360a5414b9315014e) (q (ReplayFast.packedGroup 6 0xfb43d480d2804306b4258401f801a0024615800f001600a40b18819101a04dc5f94017861a07b413382611f15004e004800d000230ac00180070072003c00b8009002602dc059821d08fa0764346804e8027005c3ef8039001e005c0048013043a180c3ea86ac802700d400381290876007c01c80170f52003c000800d00160474139808f00be251c21f8085002600a403a802102c5007e00381290072005c00780010016038405b82730fbe00440429606802f000400680091856000c00b802f006e00e4007803500160fb400f80e0802f00bc00780090fae087401c8603002d00de05d8006805f000c08d802e8053002c004806d026e00a475e40338002003400490ad2156181c2088b5a805f01840048023001e16f4139801300e2000400980b7001a002401780870002003c049880d001900be000800f000e0dcc01a800b00123b1402a806d191e04fc09b85ab1ce2059c12d843b07ba215475286cd1c8222344b08b190021004e000800d0012004c017880f197100be40c800c8053004c00680091962204465a402380020274006401f800e08e41d1831301aa007c00c88aa802f1ab4059813b147611f200ac0010422001a008c00d0012045400781308003000c0088007002a1dfc1d68001148a16443e28601138a4cea000c001002e001c00880150efe0eb406887790b22167c2c587c50c02291418a92e3004e255c09780e6802f001c00880150efe167c2c58016802b00043e28011000e00d400d904d0ff6009400a82a505ee008c014802d1bd2001490140238036008a014c007046a003400580050e4249cc8c683232215005600d800d0f8a1fec82680010c02001c01a800b08761f8411190eb00820c8c97185ed01d200540058035087643ac1918028804f00d4005843b21d60c8c0138029a30a08340ba4027801a00243038047283e105c0839004802f0344a6f83ac8003006c0088025004e1f140038035005241343fd801709d60d5c0168001005e1dac0d584ef145d00be26c8026802f006c3e280070022009c012801700521fec8268601075a00cc26c801b0f8a1fec00482070a9a1bd40174033811609541fe82a5056e512c05b88a2805300243bc877f0efa0e3c1d68029148a1542014c77f0b3e55b2013c7df0f8a004430080070036002c00480270b3e166c3bc877f0efa0e3c1d68025062a049c014820104aa55b40f2402980124f8407186f52a5e02fa013c01b0f8a1fec003904d00521bc437a8011001a00943ef8035001600b4017834d099e049c1e78653004d00be01a801b004a00b400087c50ff641341d683fd27c6045c54f4029805200bc00d8011004a1f143ef8601001600cc0938315067604ec1d740338012084c09a80ee805f006c0088025000e0e8400b40298036004400680250f8a1fec82687df000e00d400583ad09d60d3402b802d024e094c013c7210295005e0088007001a00d400d800b0012034433f84eb035207ec17b802d2249004600386ff0f8a006c00b80110047088c3f04011804600d400880170006006c3e2839d0c02002c1f690eb0082093497185ed2bbe1bc41274023806a004400b8003000e1bfc3e28773001e006c00480b7016602e410e8c4708fa01643f087a9044602f424240178f8a180400b8023067604ea011c0170f8a1dcc300801b04060e3c09d825300d5005e003800d0dfe1f143ef801b073a00443b9800f0c02002c00483af114606f44d6948f00d6265452481fd25c628bc54f827d0306017c20b8033024d0056393871b228d004600d80070dfe1f1467282f7046a004452483a3057e0ff2008c01b0f8a339417b82f90dfe001c11183a3006209a2003c003002a00340048c2b000e00d400882b90fae071400d865b050a04ec00b4015800e00d400882b90fae071400d860102761aec36d865b000e00d400882b9038a180435d87d70276002c2fa800d0036002436d83af0ca60c543bf904d06be009a008c007001a00d400d800b001200443ef87d5087a10ec18f90eb06761ed49a5801f00460054300948109861dfc82685ed073200bc25c86f100e6093c013c23d035d005600387df006a10f4005843b063e43ac39d87b502c2003420a8009002a009c5f9880d17dd009e00788a50ec5005600680090eba30aa008c0b9016e001c0068035001600243ef87d5087a10ec20a831f065243ac19d87b50e764d2c1b4801f006e0874007816d114a053497587630b921e3432a8097226235ac0164007800e004400a8009043a02dc02f811b023e002c03295ed2516149403640118022053c17e40118582004200ac00f001a0024615800f000e003400d800b001218043e287e102da0a745cb958325ce0a8403e8091000a004405285ed209a082470b802925161ed425783f707f2278430392eb01be030c0bc838b21310046003800b000a57d2003c7df001a006c0058009000e00546158011209a1de43bf831504d500460068009002a30ac3ef800b004e1f7c0068009002a30ac00d80250fae004401a800b05f200b4141822502360904128803b0ef21dfc18a403b8ff6023c12081110d5d0056008801b0fbe0cf434c87d7038a0054672803b110100563ef801100360cf410f800b000e09ac466801505f20afc201865101f900563ef81c50022006c19e86990d42002c0038285001e09ac32d87d70012) (ReplayFast.packedGroup 5 0x2400d800d0002002c615847100261f843e387c900060f649a94003800600340028013012a006c0008009001611c46158a49067a4c5ca7e801f0fc21f1c416839f007e266c50f80770305000e004800d00160004238801b00261f843e38c2b000620b49cc803f067a29240c180070746266c097833307fd000e00980010012002c006800308e230ac007801b105a4e6419e83a3043a036420080b7010a43f2005c7c5000211c400d80130fc1001e00d807f009500160028001067e003400d80090022001c3ef800a80234d1c00040078002001419f800d0036002400387d500170cf4615400780220002002c00100361f1400380150002000c00d87c52afe089c002833f006a002c9a7865f0fbe006419e8025005a19c4a9a80b70101005600282f88027253400040058002003400d8009000a004c61584710199004e00282f30002089c8ec801b0012004c32f808308ee0a94605901a802700043e280118036001e23887e0800b20b4000c00d001600240028003002600540d4800105e606d2000c00b000a000c00a81a90026047c00380170002003400484030086004411a8c2b1586007c87c872121f50056000800d001230ac0098005023e005c0008ac3002a1f7c00e801f0065007694f80ca802b003c0028003002e005403290ae802b2b0c00b8001003d004e0018017000200d4009843b00462b0c00f4013800a000c05b87df091a005c0098001000e0034005800918564c0400f83af003a005419d899b062a027c1a9834f035223747848033018e194c661401d800200340048c2b0006005c003800b011207f41d182e1013d005e00b80050002001c05a803107ae12fc06b81db01ea0c441ff4017829e00160018023001e001c00d8009000a005c3ef801d05fa08d45248bd0803b005c3ef80050046003c0048029045e087200bc0050046003c000800d006a002c0048ac3002e14cc21d8411043a008407584db0056149c0cc801c802f008c002800f0012057410e40058046003c0098001000e003401a800b0012005c17e823504360e8c013802f0446087430183ff0eba1f544b182a30516342c0c1800509464b8c3128439020e03ec05c93d3213900be00383a3046a006c5248001080206941ff40278002008c003801705fa0e8c11a801b0fbe100452482be802f005c01387df0053004c000800d001607f40548417020a04e2013c007002a0cecadc8603003203b200bc023001e001c00d8009043a005c0ec81f303b5005e01a90eb0082008c003800b07da1e9c004800f043a00a41d1801700261f5401384a31c1e4f4a014c001000e00d400580d1069a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38615 : (runProg 6 (evenMask 217) (s38615,get4 s38615 0) p38615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6333 := (m.poolC false [17, 53] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6335 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h81 h90 h94 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3262,Z6779,(R u1 Z3 1)⟩,⟨Z1000,(R Z4276 u96 96),Z7618,Z1000⟩,⟨(R (R Z1621 u93 93) u96 96),Z5029,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5616 u90 90) u96 96),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z177,Z3510,Z7078,Z177⟩,⟨Z1159,Z4684,Z7746,Z1159⟩,⟨Z1867,(R Z5263 u93 93),Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R Z5724 u93 93),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3682,(R Z7271 u74 74),(R u16 Z361 16)⟩,⟨Z1255,(R (R Z4827 u90 90) u93 93),Z1255,Z1255⟩,⟨Z2044,Z5382,Z2044,Z2044⟩,⟨(R u56 Z2841 56),Z5861,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z767,Z3883,Z7473,Z767⟩,⟨Z1420,(R Z4939 u90 90),Z1420,Z1420⟩,⟨(R u43 Z2224 43),(R Z5482 u86 86),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),Z6422,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3302 126),Z6806,(R u65 Z27 65)⟩,⟨Z1023,Z4412,Z7644,Z1023⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5197 u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2499 49),(R Z5638 u90 90),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3553,Z7168,(R u1 Z206 1)⟩,⟨Z1181,Z4746,Z7799,Z1181⟩,⟨Z1888,Z5286,Z1888,Z1888⟩,⟨Z2674,(R Z5754 u96 96),Z2674,Z2674⟩⟩,⟨⟨Z398,Z3739,Z7408,Z398⟩,⟨Z1311,(R (R Z4849 u93 93) u96 96),Z1311,Z1311⟩,⟨(R u56 Z2061 56),(R (R Z5418 u86 86) u90 90),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2857 56),(R Z6176 u74 74),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4003,Z7491,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1447,(R Z4961 u86 86),Z1447,Z1447⟩,⟨(R u107 Z2241 107),(R Z5514 u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3087,Z6476,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3357,Z6837,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,Z4512,Z7674,Z1039⟩,⟨Z1780,(R Z5217 u86 86),Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R Z5667 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z307,Z3585,(R Z7219 u74 74),Z307⟩,⟨Z1197,Z4783,Z7828,Z1197⟩,⟨Z1964,(R Z5315 u86 86),Z1964,Z1964⟩,⟨(R u113 Z2718 113),(R Z5778 u96 96),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3799,Z7427,(R u43 Z522 43)⟩,⟨Z1371,Z4869,Z1371,Z1371⟩,⟨Z2088,(R (R Z5438 u86 86) u90 90),Z2088,Z2088⟩,⟨Z2942,Z6300,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),Z4056,Z7566,(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨(R Z1489 u30 30),(R Z4984 u90 90),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2273 107),(R Z5548 u96 96),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3121 45),Z6548,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z141,Z3463,Z6872,Z141⟩,⟨Z1096,Z4592,Z7695,Z1096⟩,⟨Z1833,(R Z5239 u90 90),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z5697,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z336,Z3633,(R Z7238 u74 74),Z336⟩,⟨(R u56 Z1214 56),(R Z4805 u86 86),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2009,(R Z5346 u90 90),Z2009,Z2009⟩,⟨(R u56 Z2791 56),Z5815,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u16 Z577 16),Z3847,Z7447,(R u16 Z577 16)⟩,⟨Z1398,Z4897,Z1398,Z1398⟩,⟨Z2175,(R (R Z5461 u86 86) u93 93),Z2175,Z2175⟩,⟨(R u126 Z2989 126),Z6346,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z983 u81 81),Z4120,Z7589,(R Z983 u81 81)⟩,⟨Z1586,(R Z5007 u93 93),Z1586,Z1586⟩,⟨(R u45 Z2312 45),(R Z5593 u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z6696,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3270,Z6783,(R u1 Z8 1)⟩,⟨Z1004,(R (R Z4329 u86 86) u96 96),Z7622,Z1004⟩,⟨(R u16 Z1631 16),Z5035,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2456,(R Z5620 u90 90),Z2456,Z2456⟩⟩,⟨⟨Z182,Z3522,Z7102,Z182⟩,⟨Z1164,Z4728,Z7754,Z1164⟩,⟨Z1875,(R Z5269 u96 96),Z1875,Z1875⟩,⟨(R u56 Z2633 56),(R Z5729 u93 93),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z372,Z3688,(R Z7282 u74 74),Z372⟩,⟨Z1275,(R Z4831 u90 90),Z1275,Z1275⟩,⟨Z2049,Z5390,Z2049,Z2049⟩,⟨(R u56 Z2845 56),Z5976,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R Z776 u77 77),(R Z3934 u96 96),Z7477,(R Z776 u77 77)⟩,⟨Z1425,Z4946,Z1425,Z1425⟩,⟨(R u107 Z2228 107),(R Z5488 u86 86),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3065,Z6434,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3320,Z6814,(R (R u65 Z34 65) u81 81)⟩,⟨Z1027,(R (R Z4432 u90 90) u96 96),Z7649,Z1027⟩,⟨Z1731,Z5203,Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R Z5646 u90 90),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3563,(R Z7192 u74 74),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1185,(R Z4769 u86 86),Z7810,Z1185⟩,⟨(R u45 Z1898 45),Z5292,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2678,(R Z5760 u96 96),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z420 1),Z3760,Z7413,(R u1 Z420 1)⟩,⟨Z1321,(R Z4853 u93 93),Z1321,Z1321⟩,⟨(R u56 Z2065 56),(R Z5422 u86 86),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2861 56),(R Z6190 u74 74),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z894,(R Z4011 u96 96),Z7504,Z894⟩,⟨(R (R Z1460 u90 90) u96 96),Z4967,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u43 Z2245 43),(R Z5520 u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3094,Z6486,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,Z6844,(R u1 Z91 1)⟩,⟨Z1044,(R Z4528 u93 93),Z7678,Z1044⟩,⟨(R u43 Z1789 43),(R Z5224 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z5674,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z320,Z3594,(R Z7224 u74 74),Z320⟩,⟨Z1201,(R Z4789 u96 96),Z7836,Z1201⟩,⟨(R Z1969 u6 6),(R Z5319 u86 86),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2726 113),Z5789,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3811,Z7431,(R u107 Z545 107)⟩,⟨Z1384,Z4875,Z1384,Z1384⟩,⟨Z2097,(R (R Z5444 u86 86) u96 96),Z2097,Z2097⟩,⟨Z2960,Z6308,Z2960,Z2960⟩⟩,⟨⟨Z936,(R Z4072 u90 90),Z7572,Z936⟩,⟨Z1574,(R Z4990 u90 90),Z1574,Z1574⟩,⟨(R u107 Z2277 107),Z5565,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6609,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z160,Z3488,Z6877,Z160⟩,⟨(R (R Z1116 u6 6) u30 30),Z4612,Z7710,(R (R Z1116 u6 6) u30 30)⟩,⟨Z1841,(R Z5244 u90 90),Z1841,Z1841⟩,⟨Z2575,(R (R Z5708 u93 93) u96 96),Z2575,Z2575⟩⟩,⟨⟨Z344,Z3649,(R Z7244 u74 74),Z344⟩,⟨Z1218,(R Z4810 u86 86),Z1218,Z1218⟩,⟨Z2020,(R Z5353 u96 96),Z2020,Z2020⟩,⟨Z2807,Z5823,Z2807,Z2807⟩⟩,⟨⟨Z599,Z3859,Z7452,Z599⟩,⟨Z1408,Z4923,Z1408,Z1408⟩,⟨Z2179,(R (R Z5466 u86 86) u96 96),Z2179,Z2179⟩,⟨(R u43 Z3009 43),Z6354,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z988 u81 81),(R Z4204 u90 90),Z7593,(R Z988 u81 81)⟩,⟨Z1590,(R Z5013 u96 96),Z1590,Z1590⟩,⟨(R u109 Z2323 109),(R (R Z5599 u90 90) u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3234,Z6712,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3274,Z6789,(R u1 Z16 1)⟩,⟨Z1009,(R Z4351 u86 86),Z7629,Z1009⟩,⟨(R u16 Z1635 16),Z5042,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z5626 u90 90),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z187,Z3536,Z7113,Z187⟩,⟨Z1172,(R Z4738 u90 90),Z7759,Z1172⟩,⟨Z1879,(R Z5274 u96 96),Z1879,Z1879⟩,⟨(R u56 Z2646 56),(R Z5735 u93 93),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u70 Z382 70),Z3713,(R Z7288 u74 74),(R u70 Z382 70)⟩,⟨Z1296,(R Z4837 u90 90),Z1296,Z1296⟩,⟨Z2053,Z5396,Z2053,Z2053⟩,⟨(R u56 Z2849 56),Z6006,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u16 Z785 16),Z3984,Z7481,(R u16 Z785 16)⟩,⟨Z1429,(R (R Z4953 u86 86) u90 90),Z1429,Z1429⟩,⟨(R u107 Z2233 107),(R Z5494 u86 86),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3074,Z6446,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,Z6823,(R u1 Z39 1)⟩,⟨Z1031,(R Z4449 u90 90),Z7662,Z1031⟩,⟨Z1756,(R (R Z5209 u86 86) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z5657 u93 93),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3572,(R Z7199 u74 74),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1189,(R Z4773 u93 93),Z7814,Z1189⟩,⟨(R u109 Z1924 109),Z5298,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z5765 u96 96),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z463,Z3764,Z7418,Z463⟩,⟨(R Z1328 u30 30),(R Z4859 u96 96),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u56 Z2069 56),(R Z5426 u86 86),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2865 56),(R Z6218 u74 74),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z900,Z4023,Z7511,Z900⟩,⟨(R Z1464 u96 96),Z4973,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u43 Z2249 43),(R Z5533 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3098,Z6494,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3418,Z6859,(R u65 Z116 65)⟩,⟨Z1064,(R Z4552 u93 93),Z7682,Z1064⟩,⟨(R u43 Z1802 43),Z5229,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2532 49),Z5681,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z328,Z3614,(R Z7228 u74 74),Z328⟩,⟨(R u56 Z1205 56),Z4796,Z7842,(R u56 Z1205 56)⟩,⟨(R u70 Z1976 70),(R Z5324 u86 86),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u56 Z2746 56),Z5796,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u107 Z554 107),Z3826,Z7436,(R u107 Z554 107)⟩,⟨Z1389,Z4880,Z1389,Z1389⟩,⟨(R Z2101 u120 120),(R Z5449 u86 86),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2968 u62 62),Z6328,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z958,Z4088,Z7577,Z958⟩,⟨Z1578,Z4997,Z1578,Z1578⟩,⟨(R u45 Z2299 45),Z5578,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3186 126),Z6668,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨Z164,Z3495,(R Z7038 u74 74),Z164⟩,⟨Z1149,Z4632,Z7721,Z1149⟩,⟨Z1851,Z5253,Z1851,Z1851⟩,⟨(R u49 Z2590 49),(R (R Z5712 u93 93) u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z349,Z3656,(R Z7251 u74 74),Z349⟩,⟨Z1222,(R Z4815 u93 93),Z1222,Z1222⟩,⟨Z2026,(R Z5368 u93 93),Z2026,Z2026⟩,⟨Z2830,Z5831,Z2830,Z2830⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z3863,Z7464,(R (R Z614 u74 74) u80 80)⟩,⟨Z1412,Z4928,Z1412,Z1412⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z5472 u86 86) u96 96),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u107 Z3028 107),Z6402,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z992,Z4220,Z7606,Z992⟩,⟨Z1596,(R Z5018 u96 96),Z1596,Z1596⟩,⟨(R u45 Z2331 45),(R (R Z5605 u90 90) u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3238,(R Z6749 u74 74),Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3284 56),Z6794,(R u65 Z21 65)⟩,⟨Z1019,Z4388,Z7637,Z1019⟩,⟨(R Z1647 u30 30),Z5050,(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u49 Z2491 49),(R Z5632 u90 90),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z191,Z3543,Z7133,Z191⟩,⟨Z1177,Z4742,Z7765,Z1177⟩,⟨Z1884,Z5279,Z1884,Z1884⟩,⟨Z2663,(R Z5744 u93 93),Z2663,Z2663⟩⟩,⟨⟨Z389,Z3722,Z7401,Z389⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),Z4843,(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨(R u56 Z2057 56),Z5407,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2853 56),Z6118,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z795 16),Z3995,Z7485,(R u16 Z795 16)⟩,⟨Z1433,(R Z4957 u86 86),Z1433,Z1433⟩,⟨(R u107 Z2237 107),(R Z5507 u86 86),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3078,Z6462,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,Z6828,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1035,(R Z4476 u96 96),Z7667,Z1035⟩,⟨Z1774,(R Z5213 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R Z5663 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3578,(R Z7211 u74 74),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1193,Z4777,Z7819,Z1193⟩,⟨Z1939,Z5306,Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R Z5771 u96 96),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3773,Z7422,(R Z480 u14 14)⟩,⟨Z1362,(R Z4863 u96 96),Z1362,Z1362⟩,⟨Z2080,(R (R (R Z5433 u86 86) u90 90) u96 96),Z2080,Z2080⟩,⟨(R u49 Z2902 49),(R Z6230 u74 74),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z906,Z4039,Z7542,Z906⟩,⟨Z1481,(R (R Z4980 u90 90) u93 93),Z1481,Z1481⟩,⟨(R u107 Z2269 107),(R Z5543 u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3102,Z6526,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3436,Z6868,(R u65 Z127 65)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R Z4568 u96 96),Z7689,(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨(R u107 Z1819 107),(R Z5235 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z5687,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,Z3618,(R Z7234 u74 74),Z332⟩,⟨(R u56 Z1210 56),(R Z4801 u86 86),Z7847,(R u56 Z1210 56)⟩,⟨(R u70 Z1985 70),(R (R Z5342 u90 90) u96 96),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u126 Z2777 126),Z5804,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z565,Z3830,Z7441,Z565⟩,⟨Z1393,Z4889,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5455 u86 86) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2973 126),Z6335,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z967,Z4101,Z7584,Z967⟩,⟨Z1582,(R Z5003 u93 93),Z1582,Z1582⟩,⟨(R u45 Z2307 45),(R Z5589 u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 Z3195 126),Z6678,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z172,Z3501,Z7068,Z172⟩,⟨Z1153,Z4656,Z7732,Z1153⟩,⟨Z1859,(R Z5259 u93 93),Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z5718 u93 93),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z353,Z3675,(R Z7266 u74 74),Z353⟩,⟨(R (R (R Z1251 u86 86) u96 96) u120 120),Z4821,(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120)⟩,⟨Z2035,(R Z5376 u96 96),Z2035,Z2035⟩,⟨(R Z2835 u120 120),Z5844,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u45 Z634 45),Z3875,Z7469,(R u45 Z634 45)⟩,⟨Z1416,Z4932,Z1416,Z1416⟩,⟨(R u43 Z2214 43),(R Z5476 u86 86),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),Z6410,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z996,Z4236,Z7612,Z996⟩,⟨Z1617,Z5023,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5610 u90 90) u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3255,(R Z6758 u74 74),Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3263,Z6780,(R u1 Z4 1)⟩,⟨Z1001,Z4296,Z7619,Z1001⟩,⟨(R (R Z1622 u93 93) u96 96),Z5030,(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5617 u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z178,Z3517,Z7081,Z178⟩,⟨Z1160,Z4692,Z7747,Z1160⟩,⟨Z1869,(R Z5265 u93 93),Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R Z5725 u93 93),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3683,(R Z7274 u74 74),(R u16 Z362 16)⟩,⟨Z1261,(R (R Z4828 u90 90) u96 96),Z1261,Z1261⟩,⟨Z2046,Z5384,Z2046,Z2046⟩,⟨(R u56 Z2842 56),Z5867,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z3884,Z7474,(R (R Z772 u77 77) u80 80)⟩,⟨Z1422,Z4940,Z1422,Z1422⟩,⟨(R u43 Z2225 43),(R Z5483 u86 86),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3047,Z6426,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3315 u96 96) u120 120),Z6808,(R u65 Z28 65)⟩,⟨Z1024,(R (R Z4428 u90 90) u93 93),Z7646,Z1024⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5198 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2500 49),(R Z5640 u90 90),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3555,(R Z7189 u74 74),(R u1 Z213 1)⟩,⟨Z1182,Z4748,Z7803,Z1182⟩,⟨Z1889,Z5287,Z1889,Z1889⟩,⟨(R Z2675 u120 120),(R Z5755 u96 96),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z404 u80 80),Z3756,Z7410,(R Z404 u80 80)⟩,⟨Z1315,(R Z4850 u93 93),Z1315,Z1315⟩,⟨Z2062,(R Z5419 u86 86),Z2062,Z2062⟩,⟨(R u56 Z2858 56),(R Z6182 u74 74),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4004,Z7499,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1448,(R Z4963 u86 86),Z1448,Z1448⟩,⟨Z2242,(R Z5515 u90 90),Z2242,Z2242⟩,⟨Z3089,Z6478,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,Z6840,(R u65 Z71 65)⟩,⟨Z1040,(R (R Z4516 u93 93) u96 96),Z7675,Z1040⟩,⟨Z1781,(R Z5219 u86 86),Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R Z5669 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z308,Z3589,(R Z7221 u74 74),Z308⟩,⟨Z1198,(R Z4784 u86 86),Z7831,Z1198⟩,⟨(R Z1965 u6 6),(R (R Z5316 u86 86) u93 93),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2719 113),(R Z5780 u96 96),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3800,Z7428,(R u43 Z531 43)⟩,⟨Z1381,Z4870,Z1381,Z1381⟩,⟨Z2090,(R (R Z5440 u86 86) u90 90),Z2090,Z2090⟩,⟨Z2946,Z6302,Z2946,Z2946⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z4061 u86 86),Z7567,(R (R Z932 u81 81) u86 86)⟩,⟨(R Z1490 u30 30),(R Z4985 u90 90),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2274 107),(R Z5550 u96 96),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u45 Z3125 45),Z6549,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z156,Z3464,Z6873,Z156⟩,⟨Z1099,Z4596,Z7696,Z1099⟩,⟨Z1837,(R Z5240 u90 90),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z5699,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z3637,(R Z7240 u74 74),Z340⟩,⟨Z1215,(R Z4806 u86 86),Z1215,Z1215⟩,⟨Z2015,(R Z5347 u90 90),Z2015,Z2015⟩,⟨(R u56 Z2795 56),Z5817,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z579,Z3848,Z7448,Z579⟩,⟨Z1400,Z4902,Z1400,Z1400⟩,⟨Z2176,(R (R Z5463 u86 86) u93 93),Z2176,Z2176⟩,⟨(R Z2996 u90 90),Z6348,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z984 u81 81),Z4192,Z7590,(R Z984 u81 81)⟩,⟨Z1587,(R Z5009 u93 93),Z1587,Z1587⟩,⟨(R u109 Z2319 109),(R Z5595 u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z6700,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3271,Z6785,(R u1 Z9 1)⟩,⟨Z1005,(R (R Z4331 u86 86) u96 96),Z7624,Z1005⟩,⟨Z1632,Z5036,Z1632,Z1632⟩,⟨Z2478,(R Z5622 u90 90),Z2478,Z2478⟩⟩,⟨⟨Z184,Z3527,Z7104,Z184⟩,⟨Z1165,Z4734,Z7755,Z1165⟩,⟨Z1876,(R Z5270 u96 96),Z1876,Z1876⟩,⟨(R u56 Z2639 56),(R Z5731 u93 93),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u16 Z373 16),Z3707,(R Z7283 u74 74),(R u16 Z373 16)⟩,⟨Z1276,(R Z4832 u90 90),Z1276,Z1276⟩,⟨Z2050,Z5391,Z2050,Z2050⟩,⟨(R u56 Z2846 56),Z5978,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z782 16),Z3975,Z7478,(R u16 Z782 16)⟩,⟨Z1426,Z4947,Z1426,Z1426⟩,⟨(R u107 Z2229 107),(R Z5489 u86 86),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3067,Z6436,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z35,Z3322,Z6816,Z35⟩,⟨Z1028,(R Z4433 u90 90),Z7650,Z1028⟩,⟨Z1742,Z5205,Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R Z5651 u90 90),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3566,(R Z7194 u74 74),(R u65 Z232 65)⟩,⟨Z1186,Z4770,Z7811,Z1186⟩,⟨(R u45 Z1899 45),Z5293,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2679 u120 120),(R Z5761 u96 96),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z429,Z3761,Z7415,Z429⟩,⟨Z1322,(R Z4854 u93 93),Z1322,Z1322⟩,⟨(R u56 Z2066 56),(R Z5423 u86 86),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2862 56),(R Z6196 u74 74),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z895,(R Z4012 u96 96),Z7506,Z895⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z4969 u96 96),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u43 Z2246 43),(R Z5521 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3095,Z6488,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3401,Z6846,(R u1 Z100 1)⟩,⟨Z1051,(R Z4532 u93 93),Z7679,Z1051⟩,⟨(R u43 Z1792 43),(R Z5225 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),Z5675,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z321,Z3596,(R Z7225 u74 74),Z321⟩,⟨Z1202,Z4790,Z7837,Z1202⟩,⟨Z1972,(R Z5320 u86 86),Z1972,Z1972⟩,⟨Z2731,Z5790,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z547 107),Z3813,Z7432,(R u107 Z547 107)⟩,⟨Z1385,Z4876,Z1385,Z1385⟩,⟨(R Z2098 u120 120),(R Z5445 u86 86),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2961,Z6310,Z2961,Z2961⟩⟩,⟨⟨Z941,Z4076,Z7574,Z941⟩,⟨Z1575,(R Z4992 u96 96),Z1575,Z1575⟩,⟨(R u107 Z2278 107),Z5567,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3143 109),Z6616,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z161,Z3489,Z6879,Z161⟩,⟨(R Z1117 u30 30),Z4620,Z7711,(R Z1117 u30 30)⟩,⟨Z1847,(R Z5246 u90 90),Z1847,Z1847⟩,⟨(R u49 Z2576 49),(R (R Z5709 u93 93) u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z346,Z3652,(R Z7246 u74 74),Z346⟩,⟨(R u56 Z1219 56),(R Z4812 u86 86),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2021,Z5358,Z2021,Z2021⟩,⟨Z2813,Z5825,Z2813,Z2813⟩⟩,⟨⟨Z611,Z3860,Z7461,Z611⟩,⟨Z1409,(R Z4924 u90 90),Z1409,Z1409⟩,⟨(R Z2202 u110 110),(R (R Z5467 u86 86) u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u43 Z3015 43),Z6356,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z989,Z4208,Z7594,Z989⟩,⟨Z1591,(R Z5014 u96 96),Z1591,Z1591⟩,⟨(R u109 Z2325 109),(R (R Z5600 u90 90) u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3235,Z6733,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3281 56),Z6790,(R u1 Z18 1)⟩,⟨Z1014,(R Z4352 u86 86),Z7632,Z1014⟩,⟨(R u16 Z1642 16),Z5044,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z5627 u90 90),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z188,Z3538,Z7117,Z188⟩,⟨Z1173,Z4739,Z7761,Z1173⟩,⟨Z1880,(R Z5276 u96 96),Z1880,Z1880⟩,⟨(R u56 Z2647 56),(R Z5738 u93 93),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u70 Z383 70),Z3715,(R Z7289 u74 74),(R u70 Z383 70)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R Z4838 u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2054,Z5400,Z2054,Z2054⟩,⟨(R u56 Z2850 56),Z6007,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z786 16),Z3987,Z7482,(R u16 Z786 16)⟩,⟨Z1430,(R Z4954 u86 86),Z1430,Z1430⟩,⟨(R u107 Z2234 107),(R Z5498 u86 86),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3075,Z6448,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,Z6824,(R u1 Z43 1)⟩,⟨Z1032,(R Z4451 u90 90),Z7663,Z1032⟩,⟨Z1768,(R Z5210 u86 86),Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z5658 u93 93),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3574,(R Z7200 u74 74),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1190,(R Z4774 u96 96),Z7816,Z1190⟩,⟨(R u109 Z1925 109),Z5300,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z5767 u96 96),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z469,Z3765,Z7419,Z469⟩,⟨(R Z1330 u30 30),(R Z4860 u96 96),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2076,(R Z5428 u86 86),Z2076,Z2076⟩,⟨(R u56 Z2866 56),(R Z6220 u74 74),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z901,Z4024,Z7525,Z901⟩,⟨(R (R Z1465 u90 90) u96 96),Z4974,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u43 Z2250 43),(R Z5537 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3099,Z6502,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,Z6863,(R u65 Z117 65)⟩,⟨Z1065,(R Z4556 u96 96),Z7683,Z1065⟩,⟨Z1807,Z5230,Z1807,Z1807⟩,⟨(R u113 Z2549 113),Z5682,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z329,Z3615,(R Z7230 u74 74),Z329⟩,⟨Z1206,Z4798,Z7843,Z1206⟩,⟨(R u70 Z1979 70),(R Z5326 u86 86),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u56 Z2750 56),Z5797,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u107 Z556 107),Z3827,Z7437,(R u107 Z556 107)⟩,⟨Z1390,Z4882,Z1390,Z1390⟩,⟨Z2102,(R Z5451 u86 86),Z2102,Z2102⟩,⟨Z2970,Z6332,Z2970,Z2970⟩⟩,⟨⟨Z959,Z4092,Z7578,Z959⟩,⟨Z1579,Z4999,Z1579,Z1579⟩,⟨(R u45 Z2300 45),Z5580,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R u94 Z3188 94) 126),Z6672,(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩⟩,⟨⟨⟨Z165,Z3496,(R Z7040 u74 74),Z165⟩,⟨Z1150,Z4640,Z7723,Z1150⟩,⟨Z1853,Z5255,Z1853,Z1853⟩,⟨(R u49 Z2591 49),(R (R Z5714 u93 93) u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z350,Z3671,(R Z7253 u74 74),Z350⟩,⟨Z1233,(R Z4816 u96 96),Z1233,Z1233⟩,⟨Z2028,(R Z5373 u96 96),Z2028,Z2028⟩,⟨Z2831,Z5836,Z2831,Z2831⟩⟩,⟨⟨(R Z615 u74 74),Z3864,Z7466,(R Z615 u74 74)⟩,⟨Z1413,Z4929,Z1413,Z1413⟩,⟨(R u43 Z2211 43),(R Z5473 u86 86),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3031 107),Z6404,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z993,Z4224,Z7608,Z993⟩,⟨Z1597,(R Z5020 u96 96),Z1597,Z1597⟩,⟨(R u45 Z2334 45),(R (R Z5607 u90 90) u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3239,(R Z6751 u74 74),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3291 126),Z6800,(R u65 Z23 65)⟩,⟨Z1020,Z4392,Z7639,Z1020⟩,⟨Z1678,Z5055,Z1678,Z1678⟩,⟨(R u49 Z2492 49),(R Z5633 u90 90),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z192,Z3545,Z7158,Z192⟩,⟨Z1178,Z4743,Z7767,Z1178⟩,⟨Z1885,Z5280,Z1885,Z1885⟩,⟨Z2664,(R Z5746 u93 93),Z2664,Z2664⟩⟩,⟨⟨(R u70 Z391 70),Z3724,Z7405,(R u70 Z391 70)⟩,⟨(R (R Z1306 u81 81) u93 93),Z4844,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2058,Z5409,Z2058,Z2058⟩,⟨(R u56 Z2854 56),Z6120,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u16 Z796 16),Z3996,Z7486,(R u16 Z796 16)⟩,⟨Z1434,(R Z4958 u86 86),Z1434,Z1434⟩,⟨(R u107 Z2238 107),(R (R Z5511 u90 90) u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3080,Z6464,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,Z6829,(R u65 Z64 65)⟩,⟨Z1036,Z4488,Z7669,Z1036⟩,⟨Z1775,(R Z5214 u86 86),Z1775,Z1775⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z5664 u96 96),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3579,(R Z7215 u74 74),(R (R u70 Z296 70) u86 86)⟩,⟨Z1194,Z4778,Z7822,Z1194⟩,⟨Z1943,Z5311,Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z5773 u96 96),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3774,Z7423,(R Z484 u14 14)⟩,⟨Z1365,(R Z4865 u96 96),Z1365,Z1365⟩,⟨Z2082,(R (R Z5434 u86 86) u90 90),Z2082,Z2082⟩,⟨(R u113 Z2928 113),(R Z6232 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z907,Z4040,Z7546,Z907⟩,⟨Z1483,(R (R Z4981 u90 90) u96 96),Z1483,Z1483⟩,⟨(R u107 Z2270 107),(R Z5544 u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3103,Z6530,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3437,Z6869,(R u65 Z128 65)⟩,⟨(R (R Z1091 u81 81) u86 86),(R Z4572 u96 96),Z7691,(R (R Z1091 u81 81) u86 86)⟩,⟨(R u107 Z1827 107),(R (R Z5236 u90 90) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),Z5688,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z333,Z3619,(R Z7235 u74 74),Z333⟩,⟨(R u56 Z1211 56),(R (R Z4802 u86 86) u93 93),Z7848,(R u56 Z1211 56)⟩,⟨(R u70 Z1988 70),(R Z5343 u90 90),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R (R Z2783 u86 86) u120 120),Z5806,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u16 Z570 16),Z3831,Z7442,(R u16 Z570 16)⟩,⟨Z1394,Z4891,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5456 u86 86) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2978 126),Z6336,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z970,Z4103,Z7585,Z970⟩,⟨Z1583,(R Z5004 u93 93),Z1583,Z1583⟩,⟨(R u45 Z2309 45),(R Z5590 u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z6690,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩⟩,⟨⟨⟨Z173,Z3503,Z7074,Z173⟩,⟨Z1154,Z4664,Z7742,Z1154⟩,⟨Z1862,(R Z5260 u93 93),Z1862,Z1862⟩,⟨(R u113 Z2605 113),(R Z5719 u93 93),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3677,(R Z7267 u74 74),(R u16 Z358 16)⟩,⟨(R (R Z1252 u96 96) u120 120),Z4823,(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2038,(R Z5377 u96 96),Z2038,Z2038⟩,⟨(R Z2836 u120 120),Z5851,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z724,Z3880,Z7470,Z724⟩,⟨Z1417,Z4934,Z1417,Z1417⟩,⟨(R u43 Z2221 43),(R Z5478 u86 86),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3041 107),Z6411,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z997,Z4244,Z7613,Z997⟩,⟨Z1618,Z5024,Z1618,Z1618⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5611 u90 90) u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3258,(R Z6760 u74 74),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,Z6781,(R u1 Z5 1)⟩,⟨Z1002,Z4304,Z7620,Z1002⟩,⟨(R Z1623 u96 96),Z5031,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨Z2435,(R Z5618 u90 90),Z2435,Z2435⟩⟩,⟨⟨Z179,Z3519,Z7082,Z179⟩,⟨Z1161,Z4700,Z7750,Z1161⟩,⟨Z1870,(R Z5267 u93 93),Z1870,Z1870⟩,⟨Z2626,(R Z5726 u93 93),Z2626,Z2626⟩⟩,⟨⟨(R u16 Z370 16),Z3684,(R Z7279 u74 74),(R u16 Z370 16)⟩,⟨Z1266,(R Z4829 u90 90),Z1266,Z1266⟩,⟨Z2047,Z5385,Z2047,Z2047⟩,⟨(R u56 Z2843 56),Z5903,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z3885,Z7475,(R (R Z773 u77 77) u80 80)⟩,⟨Z1423,(R Z4942 u96 96),Z1423,Z1423⟩,⟨(R u107 Z2226 107),(R Z5485 u86 86),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3052,Z6429,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,Z6811,(R u65 Z30 65)⟩,⟨Z1025,(R (R Z4429 u90 90) u96 96),Z7647,Z1025⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5199,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R Z5642 u90 90),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3557,(R Z7190 u74 74),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1183,Z4750,Z7804,Z1183⟩,⟨Z1890,Z5289,Z1890,Z1890⟩,⟨(R Z2676 u120 120),(R Z5756 u96 96),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z406,Z3758,Z7411,Z406⟩,⟨Z1316,(R Z4851 u93 93),Z1316,Z1316⟩,⟨(R u56 Z2063 56),(R (R Z5420 u86 86) u93 93),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2859 56),(R Z6186 u74 74),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4007 u93 93),Z7500,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1449,(R Z4965 u86 86),Z1449,Z1449⟩,⟨(R u43 Z2243 43),(R Z5516 u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3092,Z6480,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z88,Z3382,Z6842,Z88⟩,⟨Z1041,(R Z4520 u93 93),Z7676,Z1041⟩,⟨Z1782,(R Z5221 u86 86),Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z5671 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z309,Z3591,(R Z7222 u74 74),Z309⟩,⟨Z1199,(R Z4786 u90 90),Z7833,Z1199⟩,⟨(R Z1966 u6 6),(R (R Z5317 u86 86) u96 96),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2720 113),(R Z5782 u96 96),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3806,Z7429,(R u43 Z532 43)⟩,⟨Z1382,Z4871,Z1382,Z1382⟩,⟨Z2093,(R (R Z5442 u86 86) u90 90),Z2093,Z2093⟩,⟨Z2949,Z6304,Z2949,Z2949⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z4063 u86 86),Z7568,(R (R Z933 u81 81) u90 90)⟩,⟨Z1572,(R Z4986 u90 90),Z1572,Z1572⟩,⟨(R u107 Z2275 107),Z5560,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6562,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨Z158,Z3465,Z6874,Z158⟩,⟨Z1102,Z4600,Z7707,Z1102⟩,⟨Z1838,(R Z5241 u90 90),Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z5701,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z3639,(R Z7241 u74 74),Z341⟩,⟨(R u56 Z1216 56),(R Z4807 u86 86),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2017,(R Z5349 u90 90),Z2017,Z2017⟩,⟨(R u56 Z2796 56),Z5818,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z582 16),Z3854,Z7449,(R u16 Z582 16)⟩,⟨Z1401,Z4921,Z1401,Z1401⟩,⟨Z2177,(R (R Z5464 u86 86) u96 96),Z2177,Z2177⟩,⟨Z2999,Z6350,Z2999,Z2999⟩⟩,⟨⟨(R Z985 u81 81),(R Z4196 u86 86),Z7591,(R Z985 u81 81)⟩,⟨Z1588,(R Z5011 u93 93),Z1588,Z1588⟩,⟨(R u109 Z2320 109),(R Z5597 u90 90),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3220,Z6708,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z3272 56),Z6787,(R u1 Z12 1)⟩,⟨Z1007,(R (R Z4332 u86 86) u96 96),Z7625,Z1007⟩,⟨(R u16 Z1633 16),Z5037,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2482 u110 110),(R Z5624 u90 90),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z185,Z3528,Z7106,Z185⟩,⟨Z1166,(R Z4736 u86 86),Z7757,Z1166⟩,⟨Z1877,(R Z5271 u96 96),Z1877,Z1877⟩,⟨(R u56 Z2640 56),(R Z5732 u93 93),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z376 u6 6),Z3708,(R Z7286 u74 74),(R Z376 u6 6)⟩,⟨Z1278,(R Z4833 u90 90),Z1278,Z1278⟩,⟨Z2051,Z5392,Z2051,Z2051⟩,⟨(R u56 Z2847 56),Z5984,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 Z783 16),Z3976,Z7479,(R u16 Z783 16)⟩,⟨Z1427,Z4949,Z1427,Z1427⟩,⟨(R u107 Z2230 107),(R Z5491 u86 86),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3070,Z6438,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,Z6817,(R u1 Z37 1)⟩,⟨Z1029,(R Z4435 u90 90),Z7651,Z1029⟩,⟨Z1754,Z5207,Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R (R Z5653 u93 93) u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3569,(R Z7196 u74 74),(R u65 Z233 65)⟩,⟨Z1187,(R Z4771 u90 90),Z7812,Z1187⟩,⟨(R u45 Z1904 45),Z5295,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2680 u120 120),(R Z5762 u96 96),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3762,Z7416,(R u65 Z446 65)⟩,⟨Z1323,(R Z4856 u93 93),Z1323,Z1323⟩,⟨Z2067,(R Z5424 u86 86),Z2067,Z2067⟩,⟨(R u56 Z2863 56),(R Z6202 u74 74),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z896,Z4016,Z7507,Z896⟩,⟨(R (R Z1462 u90 90) u96 96),Z4970,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u43 Z2247 43),(R Z5522 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3096,Z6490,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3412,Z6847,(R u1 Z104 1)⟩,⟨Z1057,(R Z4536 u93 93),Z7680,Z1057⟩,⟨(R u43 Z1793 43),Z5226,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2530 49),Z5677,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z322,Z3606,(R Z7226 u74 74),Z322⟩,⟨Z1203,Z4793,Z7838,Z1203⟩,⟨(R u70 Z1973 70),(R Z5321 u86 86),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2734,Z5791,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z548 107),Z3818,Z7433,(R u107 Z548 107)⟩,⟨Z1387,Z4877,Z1387,Z1387⟩,⟨(R Z2099 u120 120),(R Z5446 u86 86),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2962,Z6312,Z2962,Z2962⟩⟩,⟨⟨Z953,(R Z4080 u93 93),Z7575,Z953⟩,⟨Z1576,Z4993,Z1576,Z1576⟩,⟨Z2294,Z5569,Z2294,Z2294⟩,⟨(R u109 Z3145 109),Z6628,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z162,Z3491,Z6882,Z162⟩,⟨(R (R Z1121 u6 6) u30 30),Z4624,Z7714,(R (R Z1121 u6 6) u30 30)⟩,⟨Z1849,(R Z5247 u93 93),Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R (R Z5710 u93 93) u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z347,Z3653,(R Z7247 u74 74),Z347⟩,⟨(R u56 Z1220 56),(R Z4813 u90 90),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2022,Z5360,Z2022,Z2022⟩,⟨Z2827,Z5827,Z2827,Z2827⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z3861,Z7462,(R (R Z612 u74 74) u80 80)⟩,⟨Z1410,(R Z4926 u93 93),Z1410,Z1410⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5468 u86 86) u96 96),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u43 Z3018 43),Z6372,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z990,(R Z4212 u93 93),Z7595,Z990⟩,⟨Z1592,(R Z5015 u96 96),Z1592,Z1592⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z5601 u90 90) u93 93),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3236,Z6738,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z3282 56),Z6791,(R u65 Z19 65)⟩,⟨Z1016,(R Z4368 u86 86),Z7633,Z1016⟩,⟨(R u16 Z1644 16),Z5046,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2486 u80 80),(R Z5629 u90 90),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z189,Z3540,Z7127,Z189⟩,⟨Z1175,(R Z4740 u93 93),Z7762,Z1175⟩,⟨Z1882,Z5277,Z1882,Z1882⟩,⟨Z2648,(R Z5740 u93 93),Z2648,Z2648⟩⟩,⟨⟨Z385,Z3716,(R Z7292 u74 74),Z385⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R Z4839 u96 96),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨(R u56 Z2055 56),Z5403,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2851 56),Z6008,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z787 16),(R Z3989 u86 86),Z7483,(R u16 Z787 16)⟩,⟨Z1431,(R (R Z4955 u86 86) u93 93),Z1431,Z1431⟩,⟨(R u107 Z2235 107),(R Z5500 u86 86),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3076,Z6450,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3333,Z6825,(R u1 Z44 1)⟩,⟨Z1033,(R Z4452 u90 90),Z7664,Z1033⟩,⟨Z1771,(R (R Z5211 u86 86) u93 93),Z1771,Z1771⟩,⟨(R u113 Z2515 113),(R Z5660 u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3575,(R Z7201 u74 74),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1191,Z4775,Z7817,Z1191⟩,⟨(R u109 Z1930 109),Z5302,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R Z5768 u96 96),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z474,Z3767,Z7420,Z474⟩,⟨Z1360,(R Z4861 u96 96),Z1360,Z1360⟩,⟨Z2077,(R Z5430 u86 86),Z2077,Z2077⟩,⟨Z2893,(R Z6222 u74 74),Z2893,Z2893⟩⟩,⟨⟨Z904,Z4031,Z7526,Z904⟩,⟨Z1477,Z4976,Z1477,Z1477⟩,⟨(R u43 Z2251 43),(R Z5541 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3100,Z6518,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,Z6864,(R u65 Z118 65)⟩,⟨Z1068,(R Z4560 u96 96),Z7684,Z1068⟩,⟨(R u107 Z1815 107),Z5232,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z5684,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z330,Z3616,(R Z7232 u74 74),Z330⟩,⟨(R u56 Z1208 56),(R Z4799 u86 86),Z7844,(R u56 Z1208 56)⟩,⟨Z1981,(R Z5327 u90 90),Z1981,Z1981⟩,⟨(R Z2759 u62 62),Z5801,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z3828,Z7438,(R u107 Z557 107)⟩,⟨Z1391,Z4883,Z1391,Z1391⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5453 u86 86),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2971 u62 62),Z6333,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z960,Z4096,Z7582,Z960⟩,⟨Z1580,Z5001,Z1580,Z1580⟩,⟨(R u45 Z2301 45),(R (R Z5587 u90 90) u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R u94 Z3191 94) 126),Z6674,(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩⟩,⟨⟨⟨Z166,Z3498,(R Z7049 u74 74),Z166⟩,⟨Z1151,Z4648,Z7728,Z1151⟩,⟨Z1856,Z5257,Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R (R Z5716 u93 93) u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z351,Z3672,(R Z7255 u74 74),Z351⟩,⟨(R (R Z1248 u86 86) u96 96),Z4817,(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨Z2032,(R Z5374 u96 96),Z2032,Z2032⟩,⟨Z2833,Z5840,Z2833,Z2833⟩⟩,⟨⟨(R Z616 u80 80),Z3866,Z7467,(R Z616 u80 80)⟩,⟨Z1414,Z4930,Z1414,Z1414⟩,⟨(R u43 Z2212 43),(R Z5474 u86 86),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3033 107),Z6406,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z994,Z4228,Z7610,Z994⟩,⟨Z1615,Z5021,Z1615,Z1615⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5608 u90 90) u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3241,(R Z6753 u74 74),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3293 126),Z6801,(R u65 Z24 65)⟩,⟨Z1021,Z4400,Z7641,Z1021⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5193 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R Z5635 u90 90),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z193,Z3546,Z7159,Z193⟩,⟨Z1179,Z4744,Z7768,Z1179⟩,⟨Z1886,Z5282,Z1886,Z1886⟩,⟨Z2669,(R Z5751 u93 93),Z2669,Z2669⟩⟩,⟨⟨(R u70 Z392 70),Z3733,Z7406,(R u70 Z392 70)⟩,⟨Z1309,Z4846,Z1309,Z1309⟩,⟨(R u56 Z2059 56),Z5411,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2855 56),Z6140,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u16 Z797 16),(R Z3999 u90 90),Z7487,(R u16 Z797 16)⟩,⟨Z1435,(R Z4959 u86 86),Z1435,Z1435⟩,⟨(R u107 Z2239 107),(R Z5512 u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3083,Z6470,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z6833,(R u65 Z65 65)⟩,⟨Z1037,Z4492,Z7672,Z1037⟩,⟨Z1778,(R Z5215 u86 86),Z1778,Z1778⟩,⟨Z2522,(R Z5665 u96 96),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3581,(R Z7216 u74 74),Z300⟩,⟨Z1195,Z4779,Z7823,Z1195⟩,⟨Z1955,(R Z5313 u86 86),Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z5774 u96 96),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z3794,Z7424,Z512⟩,⟨Z1368,(R Z4867 u96 96),Z1368,Z1368⟩,⟨Z2084,(R (R Z5435 u86 86) u90 90),Z2084,Z2084⟩,⟨(R u113 Z2934 113),Z6296,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z908,Z4047,Z7558,Z908⟩,⟨(R Z1487 u30 30),(R Z4982 u90 90),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2271 107),(R Z5545 u96 96),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3104,Z6532,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,Z6870,(R u65 Z130 65)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z4580 u96 96),Z7692,(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨(R u107 Z1828 107),(R (R Z5237 u90 90) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z5690,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,Z3620,(R Z7236 u74 74),Z334⟩,⟨Z1212,(R (R Z4803 u86 86) u96 96),Z7849,Z1212⟩,⟨(R Z1990 u110 110),(R Z5344 u90 90),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2787,Z5808,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z571 16),Z3842,Z7443,(R u16 Z571 16)⟩,⟨Z1395,Z4893,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5457 u86 86) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2983 126),Z6342,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z971,Z4104,Z7586,Z971⟩,⟨Z1584,(R Z5005 u93 93),Z1584,Z1584⟩,⟨(R u45 Z2310 45),(R Z5591 u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u94 Z3199 94) 126),Z6692,(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩⟩,⟨⟨⟨Z175,Z3505,Z7076,Z175⟩,⟨Z1155,Z4672,Z7743,Z1155⟩,⟨Z1863,(R Z5261 u93 93),Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R Z5720 u93 93),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z3679,(R Z7268 u74 74),Z359⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),Z4825,(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨Z2041,(R Z5379 u96 96),Z2041,Z2041⟩,⟨(R Z2837 u120 120),Z5854,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),Z3881,Z7471,(R u16 Z732 16)⟩,⟨Z1418,Z4936,Z1418,Z1418⟩,⟨(R u43 Z2222 43),(R Z5480 u86 86),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),Z6418,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z998,Z4252,Z7616,Z998⟩,⟨(R (R Z1619 u93 93) u96 96),Z5026,(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5612 u90 90) u96 96),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3260,(R Z6762 u74 74),Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u56 Z3269 56),Z6782,(R u1 Z7 1)⟩,⟨Z1003,(R Z4324 u86 86),Z7621,Z1003⟩,⟨Z1630,Z5033,Z1630,Z1630⟩,⟨(R u16 Z2455 16),(R Z5619 u90 90),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z181,Z3521,Z7101,Z181⟩,⟨Z1162,Z4708,Z7753,Z1162⟩,⟨Z1873,(R Z5268 u96 96),Z1873,Z1873⟩,⟨Z2628,(R Z5727 u93 93),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z371 16),Z3686,(R Z7281 u74 74),(R u16 Z371 16)⟩,⟨Z1267,(R Z4830 u90 90),Z1267,Z1267⟩,⟨Z2048,Z5387,Z2048,Z2048⟩,⟨(R u56 Z2844 56),Z5972,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z3886,Z7476,(R (R Z774 u77 77) u80 80)⟩,⟨Z1424,Z4944,Z1424,Z1424⟩,⟨(R u107 Z2227 107),(R Z5487 u86 86),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3063,Z6430,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,Z6812,(R u65 Z32 65)⟩,⟨Z1026,(R (R Z4431 u90 90) u96 96),Z7648,Z1026⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5202,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5644 u90 90),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3559,(R Z7191 u74 74),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1184,Z4768,Z7808,Z1184⟩,⟨(R u45 Z1892 45),Z5291,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2677 u120 120),(R Z5758 u96 96),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,Z7412,(R u1 Z414 1)⟩,⟨Z1317,(R Z4852 u93 93),Z1317,Z1317⟩,⟨Z2064,(R (R Z5421 u86 86) u96 96),Z2064,Z2064⟩,⟨(R u56 Z2860 56),(R Z6188 u74 74),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z883,(R Z4008 u93 93),Z7502,Z883⟩,⟨Z1459,(R Z4966 u90 90),Z1459,Z1459⟩,⟨(R u43 Z2244 43),(R Z5518 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3093,Z6482,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3388,Z6843,(R u1 Z89 1)⟩,⟨Z1042,(R Z4524 u93 93),Z7677,Z1042⟩,⟨Z1784,Z5223,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z5672,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z310,Z3593,(R Z7223 u74 74),Z310⟩,⟨Z1200,Z4787,Z7834,Z1200⟩,⟨(R Z1967 u6 6),(R Z5318 u86 86),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2725 113),(R Z5787 u96 96),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3809,Z7430,(R u107 Z542 107)⟩,⟨Z1383,Z4873,Z1383,Z1383⟩,⟨(R Z2096 u120 120),(R (R Z5443 u86 86) u93 93),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2950,Z6306,Z2950,Z2950⟩⟩,⟨⟨(R (R (R Z934 u81 81) u86 86) u90 90),Z4068,Z7570,(R (R (R Z934 u81 81) u86 86) u90 90)⟩,⟨Z1573,(R Z4988 u90 90),Z1573,Z1573⟩,⟨(R u107 Z2276 107),Z5561,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6564,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z159,Z3467,Z6875,Z159⟩,⟨Z1108,Z4604,Z7708,Z1108⟩,⟨Z1840,(R Z5242 u90 90),Z1840,Z1840⟩,⟨Z2574,Z5706,Z2574,Z2574⟩⟩,⟨⟨Z343,Z3641,(R Z7242 u74 74),Z343⟩,⟨(R u56 Z1217 56),(R Z4808 u86 86),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2018,(R Z5351 u90 90),Z2018,Z2018⟩,⟨(R u56 Z2797 56),Z5822,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z589,Z3858,Z7451,Z589⟩,⟨Z1407,(R Z4922 u86 86),Z1407,Z1407⟩,⟨Z2178,(R (R Z5465 u86 86) u96 96),Z2178,Z2178⟩,⟨(R u43 Z3005 43),Z6352,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z986 u81 81),Z4200,Z7592,(R Z986 u81 81)⟩,⟨Z1589,(R Z5012 u96 96),Z1589,Z1589⟩,⟨(R u109 Z2322 109),(R (R (R Z5598 u90 90) u93 93) u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3232,Z6710,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u56 Z3273 56),Z6788,(R u1 Z14 1)⟩,⟨Z1008,(R Z4349 u86 86),Z7628,Z1008⟩,⟨Z1634,Z5039,Z1634,Z1634⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z5625 u90 90),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z186,Z3531,Z7110,Z186⟩,⟨Z1167,Z4737,Z7758,Z1167⟩,⟨Z1878,(R Z5272 u96 96),Z1878,Z1878⟩,⟨(R u56 Z2645 56),(R Z5733 u93 93),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u70 Z380 70),Z3712,(R Z7287 u74 74),(R u70 Z380 70)⟩,⟨Z1279,(R Z4835 u90 90),Z1279,Z1279⟩,⟨(R u56 Z2052 56),Z5394,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2848 56),Z6005,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z784 16),Z3983,Z7480,(R u16 Z784 16)⟩,⟨Z1428,(R Z4952 u86 86),Z1428,Z1428⟩,⟨(R u107 Z2232 107),(R Z5493 u86 86),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3073,Z6442,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,Z6819,(R u1 Z38 1)⟩,⟨Z1030,(R Z4444 u90 90),Z7661,Z1030⟩,⟨Z1755,(R Z5208 u86 86),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z5655 u93 93),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3570,(R Z7198 u74 74),(R u65 Z239 65)⟩,⟨Z1188,Z4772,Z7813,Z1188⟩,⟨(R u109 Z1918 109),Z5297,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R Z5763 u96 96),Z2681,Z2681⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3763,Z7417,(R (R Z455 u74 74) u77 77)⟩,⟨Z1327,(R Z4858 u93 93),Z1327,Z1327⟩,⟨(R u56 Z2068 56),(R Z5425 u86 86),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2864 56),(R Z6212 u74 74),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z898,Z4020,Z7508,Z898⟩,⟨(R Z1463 u90 90),Z4971,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2248 43),(R (R Z5532 u93 93) u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3097,Z6492,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,Z6857,(R u65 Z115 65)⟩,⟨Z1063,(R Z4544 u93 93),Z7681,Z1063⟩,⟨(R u43 Z1801 43),Z5228,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2531 49),Z5679,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z323,Z3613,(R Z7227 u74 74),Z323⟩,⟨Z1204,Z4794,Z7841,Z1204⟩,⟨Z1975,(R Z5322 u86 86),Z1975,Z1975⟩,⟨(R u56 Z2737 56),Z5795,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u107 Z551 107),Z3823,Z7434,(R u107 Z551 107)⟩,⟨Z1388,Z4878,Z1388,Z1388⟩,⟨(R Z2100 u120 120),(R Z5447 u86 86),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2967 u62 62),Z6318,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z957,(R Z4084 u96 96),Z7576,Z957⟩,⟨Z1577,Z4994,Z1577,Z1577⟩,⟨(R u45 Z2297 45),Z5576,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 Z3185 126),Z6638,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨Z163,Z3493,Z6883,Z163⟩,⟨Z1148,Z4628,Z7719,Z1148⟩,⟨Z1850,(R Z5248 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R Z5711 u93 93) u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z348,Z3654,(R Z7249 u74 74),Z348⟩,⟨(R u56 Z1221 56),Z4814,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2025,(R (R Z5363 u93 93) u96 96),Z2025,Z2025⟩,⟨Z2828,Z5829,Z2828,Z2828⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z3862,Z7463,(R (R Z613 u74 74) u80 80)⟩,⟨Z1411,(R Z4927 u96 96),Z1411,Z1411⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z5470 u86 86) u96 96),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u43 Z3019 43),Z6388,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z991,(R Z4216 u96 96),Z7596,Z991⟩,⟨Z1593,(R Z5016 u96 96),Z1593,Z1593⟩,⟨(R u45 Z2330 45),(R (R Z5603 u90 90) u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z6742,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3283,Z6792,(R u65 Z20 65)⟩,⟨Z1017,(R Z4384 u96 96),Z7635,Z1017⟩,⟨(R u16 Z1645 16),Z5048,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2490 49),(R Z5631 u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z190,Z3542,Z7131,Z190⟩,⟨Z1176,(R Z4741 u96 96),Z7764,Z1176⟩,⟨Z1883,Z5278,Z1883,Z1883⟩,⟨Z2652,(R Z5742 u93 93),Z2652,Z2652⟩⟩,⟨⟨Z386,Z3719,Z7399,Z386⟩,⟨(R (R Z1304 u81 81) u90 90),Z4842,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2056,Z5405,Z2056,Z2056⟩,⟨(R u56 Z2852 56),Z6012,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z794 16),(R Z3991 u86 86),Z7484,(R u16 Z794 16)⟩,⟨Z1432,(R (R Z4956 u86 86) u96 96),Z1432,Z1432⟩,⟨(R u107 Z2236 107),(R Z5502 u86 86),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3077,Z6454,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,Z6826,(R u1 Z45 1)⟩,⟨Z1034,(R Z4468 u90 90),Z7666,Z1034⟩,⟨Z1772,(R (R Z5212 u86 86) u96 96),Z1772,Z1772⟩,⟨(R u113 Z2516 113),(R Z5662 u93 93),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3577,(R Z7202 u74 74),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1192,Z4776,Z7818,Z1192⟩,⟨(R u109 Z1931 109),Z5304,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2705,(R Z5769 u96 96),Z2705,Z2705⟩⟩,⟨⟨Z475,Z3769,Z7421,Z475⟩,⟨Z1361,(R Z4862 u96 96),Z1361,Z1361⟩,⟨Z2079,(R (R (R Z5432 u86 86) u90 90) u93 93),Z2079,Z2079⟩,⟨(R u49 Z2898 49),(R Z6228 u74 74),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z905,Z4032,Z7530,Z905⟩,⟨Z1480,(R Z4979 u90 90),Z1480,Z1480⟩,⟨(R u43 Z2252 43),(R Z5542 u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3101,Z6520,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,Z6866,(R u65 Z126 65)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z4564 u96 96),Z7687,(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨(R u107 Z1818 107),Z5234,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z5686,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3617,(R Z7233 u74 74),Z331⟩,⟨Z1209,(R (R Z4800 u86 86) u90 90),Z7845,Z1209⟩,⟨(R u70 Z1982 70),(R (R Z5341 u90 90) u93 93),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u126 Z2768 126),Z5802,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u107 Z558 107),Z3829,Z7440,(R u107 Z558 107)⟩,⟨Z1392,Z4886,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2972 u62 62),Z6334,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z962,Z4100,Z7583,Z962⟩,⟨Z1581,(R (R Z5002 u93 93) u96 96),Z1581,Z1581⟩,⟨(R u45 Z2306 45),(R (R Z5588 u90 90) u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 (R u94 Z3193 94) 126),Z6677,(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩⟩,⟨⟨⟨Z167,Z3500,(R Z7052 u74 74),Z167⟩,⟨Z1152,Z4652,Z7729,Z1152⟩,⟨Z1858,(R (R Z5258 u93 93) u96 96),Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R Z5717 u93 93),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z352,Z3674,(R Z7256 u74 74),Z352⟩,⟨(R (R (R Z1249 u86 86) u96 96) u120 120),Z4820,(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R (R Z1249 u86 86) u96 96) u120 120)⟩,⟨Z2034,(R Z5375 u96 96),Z2034,Z2034⟩,⟨(R Z2834 u120 120),Z5842,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z3868,Z7468,(R (R Z617 u74 74) u80 80)⟩,⟨Z1415,Z4931,Z1415,Z1415⟩,⟨(R u43 Z2213 43),(R Z5475 u86 86),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3035 107),Z6409,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z995,Z4232,Z7611,Z995⟩,⟨Z1616,Z5022,Z1616,Z1616⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5609 u90 90) u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3246,(R Z6754 u74 74),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3296,Z6805,(R u65 Z25 65)⟩,⟨Z1022,Z4404,Z7642,Z1022⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5195 u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2496 49),(R Z5637 u90 90),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z194,Z3547,Z7164,Z194⟩,⟨Z1180,Z4745,Z7797,Z1180⟩,⟨Z1887,Z5284,Z1887,Z1887⟩,⟨Z2670,(R Z5753 u96 96),Z2670,Z2670⟩⟩,⟨⟨(R u70 Z395 70),Z3735,Z7407,(R u70 Z395 70)⟩,⟨Z1310,Z4848,Z1310,Z1310⟩,⟨Z2060,Z5416,Z2060,Z2060⟩,⟨(R u56 Z2856 56),(R Z6174 u74 74),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4000 u90 90),Z7488,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1437,(R Z4960 u86 86),Z1437,Z1437⟩,⟨(R u107 Z2240 107),(R Z5513 u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3085,Z6474,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3352,Z6835,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1038,Z4496,Z7673,Z1038⟩,⟨Z1779,(R Z5216 u86 86),Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R Z5666 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z305,Z3582,(R Z7217 u74 74),Z305⟩,⟨Z1196,Z4781,Z7826,Z1196⟩,⟨Z1960,(R (R Z5314 u86 86) u90 90),Z1960,Z1960⟩,⟨(R u113 Z2714 113),(R Z5776 u96 96),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3797,Z7426,(R u43 Z519 43)⟩,⟨Z1369,Z4868,Z1369,Z1369⟩,⟨Z2086,(R (R Z5437 u86 86) u90 90),Z2086,Z2086⟩,⟨(R u113 Z2937 113),Z6298,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R Z930 u81 81) u86 86) u90 90),Z4048,Z7562,(R (R (R Z930 u81 81) u86 86) u90 90)⟩,⟨(R Z1488 u30 30),(R Z4983 u90 90),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2272 107),(R Z5546 u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3105,Z6538,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z139,Z3460,Z6871,Z139⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z4588 u96 96),Z7693,(R (R Z1094 u81 81) u93 93)⟩,⟨(R u107 Z1830 107),(R Z5238 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),Z5693,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,Z3632,(R Z7237 u74 74),Z335⟩,⟨Z1213,(R Z4804 u86 86),Z7851,Z1213⟩,⟨Z1996,(R Z5345 u90 90),Z1996,Z1996⟩,⟨(R u56 Z2790 56),Z5810,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u16 Z576 16),Z3843,Z7445,(R u16 Z576 16)⟩,⟨Z1397,Z4895,Z1397,Z1397⟩,⟨Z2155,(R (R Z5459 u86 86) u93 93),Z2155,Z2155⟩,⟨(R u126 Z2984 126),Z6344,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z979,Z4112,Z7587,Z979⟩,⟨Z1585,(R Z5006 u93 93),Z1585,Z1585⟩,⟨(R u45 Z2311 45),(R Z5592 u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 (R u94 Z3202 94) 126),Z6694,(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩⟩,⟨⟨⟨Z176,Z3506,Z7077,Z176⟩,⟨Z1156,Z4676,Z7744,Z1156⟩,⟨Z1866,(R Z5262 u93 93),Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R Z5722 u93 93),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3680,(R Z7270 u74 74),Z360⟩,⟨Z1254,(R Z4826 u90 90),Z1254,Z1254⟩,⟨Z2043,(R Z5381 u96 96),Z2043,Z2043⟩,⟨(R Z2838 u120 120),Z5856,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z750,Z3882,Z7472,Z750⟩,⟨Z1419,(R Z4937 u86 86),Z1419,Z1419⟩,⟨(R u43 Z2223 43),(R Z5481 u86 86),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3044 107),Z6420,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z999,(R Z4256 u86 86),Z7617,Z999⟩,⟨(R (R Z1620 u93 93) u96 96),Z5028,(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5614 u90 90) u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3261,(R Z6763 u74 74),Z3261,Z3261⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38615 ok38615)
