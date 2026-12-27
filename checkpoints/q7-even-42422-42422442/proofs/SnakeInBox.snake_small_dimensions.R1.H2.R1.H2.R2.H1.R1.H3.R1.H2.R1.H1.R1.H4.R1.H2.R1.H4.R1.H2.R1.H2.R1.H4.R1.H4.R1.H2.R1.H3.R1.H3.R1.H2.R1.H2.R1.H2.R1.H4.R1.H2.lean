import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s15904 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144027565653606430) (lf 90117) (lf 90117)) (lf 26940786647049) (lf 131405666967751) (lf 3178801)) (node (node (lf 6198790635083801870468) (lf 136353670496340) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 34637904994319) (lf 1810635) (lf 900827138058944536)) (node (node (lf 3288473609) (lf 1062939681542668302) (lf 3288473609) (lf 3288473609)) (lf 64324987412517) (lf 1908841) (lf 1116979578670399504)) (node (node (lf 499733) (lf 801734195918815274) (lf 499733) (lf 499733)) (lf 140200551866551) (lf 1117027413064843444) (lf 6715389545532692463640))) (node (node (node (lf 1335443) (lf 1144027566324695080) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 14027448521) (lf 3457357)) (node (node (lf 3020038157) (lf 6493893499862860808200) (lf 3020038157) (lf 3020038157)) (lf 105015105904807) (lf 876645) (lf 810743601377476654)) (node (node (lf 936828446616682632) (lf 765693304271880212) (lf 936828446616682632) (lf 936828446616682632)) (lf 99517749035156) (lf 16040943787) (lf 864785696119160848)) (node (node (lf 204817) (lf 882803388063350834) (lf 204817) (lf 204817)) (lf 1614019) (lf 1007675) (lf 1144016570134511640))) (node (node (node (lf 13221601413) (lf 1144024268058198060) (lf 13221601413) (lf 13221601413)) (lf 8633913990596238000266) (lf 134704738771141) (lf 3514795)) (node (node (lf 43433863667727) (lf 1044909887320424456) (lf 43433863667727) (lf 43433863667727)) (lf 97318524526737) (lf 1990819) (lf 139651064479802)) (node (node (lf 954846693886673028) (lf 747687701855387684) (lf 954846693886673028) (lf 954846693886673028)) (lf 1405154423310975000) (lf 140203773255855) (lf 7822239221555506102288)) (node (node (lf 125905424130181) (lf 134156257230908) (lf 125905424130181) (lf 125905424130181)) (lf 44535120437257) (lf 3211529) (lf 864783498035396638))) (node (node (node (lf 1122313) (lf 954868686199095348) (lf 1122313) (lf 1122313)) (lf 95119232770189) (lf 1108004269683425430) (lf 3506557)) (node (node (lf 7600842271574581174406) (lf 765688906493804556) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 133602945179827) (lf 16443547813) (lf 6346364587667236257808)) (node (node (lf 31337759285257) (lf 129753378422820) (lf 31337759285257) (lf 31337759285257)) (lf 34638576148527) (lf 1657385142991847472) (lf 1117009265484791824)) (node (lf 8486322024707362447522) (lf 8560262138234951729288) (lf 3277089) (lf 1144009973467299870)))) (node (node (node (node (lf 1106053) (lf 6862963506918730334248) (lf 1106053) (lf 1106053)) (lf 57727112224777) (lf 936862535504150670) (lf 3178809)) (node (node (lf 7379454317793767399558) (lf 139654621364296) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 34637770711055) (lf 1728667) (lf 810737553727979550)) (node (node (lf 82209907429028706310520840) (lf 1062942980077600782) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 64325524332597) (lf 136904835899561) (lf 6715371526736136437776)) (node (node (lf 4228112399) (lf 129753781076010) (lf 4228112399) (lf 4228112399)) (lf 105015642808479) (lf 16712130743) (lf 1144008873553002520))) (node (node (node (lf 1409359877) (lf 7600842279266732589100) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 114912791167120) (lf 3457359)) (node (node (lf 95117487743115) (lf 6493992579054663139336) (lf 95117487743115) (lf 95117487743115)) (lf 131404458746027) (lf 1892581) (lf 837768497676632116)) (node (node (lf 10403094675) (lf 792714902304587796) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 130307833233580) (lf 1144008873016131600)) (node (node (lf 352291) (lf 127550328635448) (lf 352291) (lf 352291)) (lf 1026937276696404162) (lf 16846315707) (lf 136352327991320))) (node (node (node (lf 1006706695) (lf 1144030865128063020) (lf 1006706695) (lf 1006706695)) (lf 33538393350187) (lf 9003002018649834406036) (lf 3285391)) (node (node (lf 87420906365067) (lf 129751499374600) (lf 87420906365067) (lf 87420906365067)) (lf 106114751766697) (lf 7852597349) (lf 16644595904)) (node (node (lf 1237015) (lf 1062942981553995812) (lf 1237015) (lf 1237015)) (lf 105015911276715) (lf 1144045712696787118) (lf 7600896307069098344464)) (node (lf 8412526040113757855906) (lf 99135754527527676485861384) (lf 3326217) (lf 1116985077168144414))) (node (node (node (lf 79791760533807327459983364) (lf 1117009268034928694) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 792728653582860428) (lf 1777877) (lf 774708755769425936)) (node (node (lf 26939175854093) (lf 801717703512834060) (lf 26939175854093) (lf 26939175854093)) (lf 8929043885775664726162) (lf 7047274535) (lf 864774701002719248)) (node (node (lf 972861642219094152) (lf 792724797909237798) (lf 972861642219094152) (lf 972861642219094152)) (lf 1432179320012783646) (lf 2007157) (lf 6346391613663047041048)) (node (lf 1384489) (lf 5033730061) (lf 3260709) (lf 1116992773749653534)))) (node (node (node (node (lf 1597573) (lf 1116987276862521384) (lf 1597573) (lf 1597573)) (lf 57728185999369) (lf 1712209) (lf 3277119)) (node (node (lf 2885804043) (lf 116009617293350) (lf 2885804043) (lf 2885804043)) (lf 97318524510375) (lf 1810645) (lf 927848736225869854)) (node (node (lf 97316511015049) (lf 1071934784022216718) (lf 97316511015049) (lf 97316511015049)) (lf 33538661720085) (lf 1049465172316979368) (lf 7600815242275805528080)) (node (node (lf 87421510402190) (lf 801737494722134064) (lf 87421510402190) (lf 87421510402190)) (lf 9371806279240076607646) (lf 17114783927) (lf 1144009973064646680))) (node (node (node (lf 2483200005) (lf 1116994973712465964) (lf 2483200005) (lf 2483200005)) (lf 90068884532267569981440010) (lf 1990867) (lf 3473749)) (node (node (lf 774698310208405636) (lf 8560027915313891016712) (lf 774698310208405636) (lf 774698310208405636)) (lf 8781505959783715651726) (lf 1876131) (lf 139650057658420)) (node (node (lf 3556974613) (lf 81367887446036) (lf 3556974613) (lf 3556974613)) (lf 105015642841255) (lf 15906668716) (lf 7822203192758487072784)) (node (node (lf 1400995) (lf 129755123269692) (lf 1400995) (lf 1400995)) (lf 1026937276495052932) (lf 140204310388927) (lf 7822347312344609701912))) (node (node (node (lf 10134560903) (lf 1144024268192415790) (lf 10134560903) (lf 10134560903)) (lf 33538124898317) (lf 1777875) (lf 3252619)) (node (node (lf 113811198713999) (lf 666609714691473420) (lf 113811198713999) (lf 113811198713999)) (lf 864788446912544936) (lf 6778560549) (lf 139651400097864)) (node (node (lf 10268893319) (lf 801730897652367396) (lf 10268893319) (lf 10268893319)) (lf 1126002723126591642) (lf 7449944113) (lf 954868683783176208)) (node (lf 1368103) (lf 128107132035269) (lf 3260687) (lf 864785697058684958))) (node (node (node (lf 92919001325703) (lf 1144027567532654650) (lf 92919001325703) (lf 92919001325703)) (lf 1062944631225090188) (lf 2040025) (lf 107215269789712)) (node (node (lf 44531361898505) (lf 129751767810060) (lf 44531361898505) (lf 44531361898505)) (lf 33538930286643) (lf 15638257863) (lf 6198817656675055681552)) (node (node (lf 253979) (lf 129753512607782) (lf 253979) (lf 253979)) (lf 106115691405471) (lf 136905641320629) (lf 7600770210677578252312)) (node (lf 57727112241189) (lf 182524299526156) (lf 3227943) (lf 1116994972772941854)))) (node (node (node (node (lf 1597575) (lf 136352328122408) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 5436465225) (lf 3424585)) (node (node (lf 11476787339) (lf 130849266360380) (lf 11476787339) (lf 11476787339)) (lf 97318524477583) (lf 1802456) (lf 927848736896958504)) (node (node (lf 114908697043081) (lf 9002749779680795328532) (lf 114908697043081) (lf 114908697043081)) (lf 99517816152213) (lf 7449960491) (lf 6420241635954756255760)) (node (node (lf 855771350710796430) (lf 129754183729200) (lf 855771350710796430) (lf 855771350710796430)) (lf 12953567408) (lf 136905708437736) (lf 1144014371111223320))) (node (node (node (lf 11074084997) (lf 954868685662224428) (lf 11074084997) (lf 11074084997)) (lf 129205167038635) (lf 12544308436063486623812) (lf 3473755)) (node (node (lf 1171471) (lf 1062940780651659272) (lf 1171471) (lf 1171471)) (lf 3288670225) (lf 1990891) (lf 927848738104918074)) (node (node (lf 117108257235091) (lf 1098959680723976212) (lf 117108257235091) (lf 117108257235091)) (lf 1107989974220062870) (lf 140203773485263) (lf 7600869285471334072336)) (node (node (lf 88255274378863047984037892) (lf 1071964470836232252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13893165191) (lf 140204243271870) (lf 6346436652957855711262))) (node (node (node (lf 11208351879) (lf 1144030865262280750) (lf 11208351879) (lf 11208351879)) (lf 33538124849165) (lf 2023635) (lf 3375485)) (node (node (lf 113811198828687) (lf 747674507715854348) (lf 113811198828687) (lf 113811198828687)) (lf 864788446778294416) (lf 15638241445) (lf 139652205404244)) (node (node (lf 12282224791) (lf 882795691481956388) (lf 12282224791) (lf 12282224791)) (lf 499771) (lf 860241) (lf 1117002668414926864)) (node (lf 88859811120682653817520134) (lf 128107668971721) (lf 3490077) (lf 864786796570329118))) (node (node (node (lf 92919001391241) (lf 136352865189960) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349391) (lf 16711884953) (lf 136352529252368)) (node (node (lf 1140957193) (lf 1062963870664622092) (lf 1140957193) (lf 1140957193)) (lf 33538661834789) (lf 16040911015) (lf 6862900443329807499280)) (node (node (lf 10671579283) (lf 1098969576328626214) (lf 10671579283) (lf 10671579283)) (lf 106115691307167) (lf 1117027414004498612) (lf 6346436649659320827928)) (node (lf 31338833174537) (lf 100949364644900102929465414) (lf 3195179) (lf 136352328040478))))) (node (node (node (node (node (lf 155653) (lf 1117009266424315934) (lf 155653) (lf 155653)) (lf 57727649128485) (lf 131405666967695) (lf 3244337)) (node (node (lf 7379382255801213173892) (lf 139652205379668) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 25841409253391) (lf 2056413) (lf 927848735823216664)) (node (node (lf 5435957257) (lf 747675607495917582) (lf 5435957257) (lf 5435957257)) (lf 64324987412501) (lf 7047028777) (lf 1144001176434622480)) (node (node (lf 499725) (lf 801734196187250730) (lf 499725) (lf 499725)) (lf 105015911243935) (lf 16712130803) (lf 864785696656031768))) (node (node (node (lf 1597587) (lf 1117009267095404584) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 114912858284177) (lf 3359055)) (node (node (lf 139277) (lf 639585917903945736) (lf 139277) (lf 139277)) (lf 96218744414351) (lf 942181) (lf 927848737299611694)) (node (node (lf 936845489248256136) (lf 9002776801278559600660) (lf 936845489248256136) (lf 936845489248256136)) (lf 134152566751396) (lf 16846250155) (lf 7600833256674315042832)) (node (node (lf 158331687862288) (lf 1098976173398360114) (lf 158331687862288) (lf 158331687862288)) (lf 1630403) (lf 17114816755) (lf 900825488791502872))) (node (node (node (lf 11074183301) (lf 1117005968828907564) (lf 11074183301) (lf 11074183301)) (lf 8633913991695749628042) (lf 134704470204565) (lf 3162467)) (node (node (lf 81604190059559036492267526) (lf 129751499341832) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 106114751783081) (lf 1597603) (lf 109964250579016)) (node (node (lf 954862087250813074) (lf 747687702123823140) (lf 954862087250813074) (lf 954862087250813074)) (lf 1531963) (lf 1144045712696983758) (lf 1116992772810129424)) (node (node (lf 99517413499013) (lf 1062977068562448452) (lf 99517413499013) (lf 99517413499013)) (lf 57729259970569) (lf 3227913) (lf 7379454321087469649950))) (node (node (node (lf 40133852274697) (lf 136352328220724) (lf 40133852274697) (lf 40133852274697)) (lf 97318390243469) (lf 5973385289) (lf 3383707)) (node (node (lf 1187857) (lf 1062942979943383052) (lf 1187857) (lf 1187857)) (lf 102816619585683) (lf 15369543845) (lf 6420151563962208682000)) (node (node (lf 3825410057) (lf 1098968476816998436) (lf 3825410057) (lf 3825410057)) (lf 34638576148511) (lf 7852679219) (lf 1144030863249014800)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 3178789) (lf 1116991674238009374)))) (node (node (node (node (lf 1138821) (lf 864785697729773608) (lf 1138821) (lf 1138821)) (lf 31339370061833) (lf 1071971074416656526) (lf 3277113)) (node (node (lf 7379454317793767399556) (lf 1117009269645541454) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 61027123585063) (lf 2056395) (lf 878304192522305566)) (node (node (lf 79724190736521) (lf 792711603769704462) (lf 79724190736521) (lf 79724190736521)) (lf 31339638464533) (lf 136904835670185) (lf 6862945479326081286160)) (node (node (lf 86441664369572064459407374) (lf 1062977066817617962) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 140200551768223) (lf 17114783987) (lf 864786796167675928))) (node (node (node (lf 2483101701) (lf 1116988376642601004) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 696403) (lf 3539279)) (node (node (lf 95117487743109) (lf 6567779555349635563528) (lf 95117487743109) (lf 95117487743109)) (lf 131403384971407) (lf 1925349) (lf 105565197197364)) (node (node (lf 12013707411) (lf 801722101290909716) (lf 12013707411) (lf 12013707411)) (lf 31339772796967) (lf 130307833233580) (lf 6862972500923845558288)) (node (node (lf 417827) (lf 15838183480) (lf 417827) (lf 417827)) (lf 954873085387358340) (lf 16846250171) (lf 139650862874648))) (node (node (node (lf 2617319431) (lf 139654621134892) (lf 2617319431) (lf 2617319431)) (lf 26941055131661) (lf 9002984002601856041108) (lf 3457393)) (node (node (lf 113809185431691) (lf 6493893502061884063756) (lf 113809185431691) (lf 113809185431691)) (lf 97318390276241) (lf 7047258181) (lf 17047224483)) (node (node (lf 3691241495) (lf 8560081973902582349860) (lf 3691241495) (lf 3691241495)) (lf 855786745484361882) (lf 1144045712428351662) (lf 7822257235954015617040)) (node (lf 8412490009117514285188) (lf 128106595147973) (lf 3162383) (lf 1144006674932367390))) (node (node (node (lf 79791760605864921497911300) (lf 1144030865799151670) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062946280693907620) (lf 16711885013) (lf 878296495001272336)) (node (node (lf 44531361898509) (lf 129751767777292) (lf 44531361898509) (lf 44531361898509)) (lf 8929061900174174208146) (lf 7449927719) (lf 7822104113566684741648)) (node (node (lf 118757524684948) (lf 801731996895559718) (lf 118757524684948) (lf 118757524684948)) (lf 1432179319744348190) (lf 7852433461) (lf 6420178589958019465240)) (node (lf 26940786663461) (lf 5436383245) (lf 3309861) (lf 1144014371513876510)))) (node (node (node (node (lf 1138823) (lf 1144008874626744360) (lf 1138823) (lf 1138823)) (lf 97318121824421) (lf 5436465225) (lf 3350935)) (node (node (lf 9597722763) (lf 129754183917616) (lf 9597722763) (lf 9597722763)) (lf 105015240155307) (lf 778319) (lf 954870333990141982)) (node (node (lf 114908697059465) (lf 6567779561946705330196) (lf 114908697059465) (lf 114908697059465)) (lf 64325524299813) (lf 1117020816129196200) (lf 7822176171160722800656)) (node (node (lf 104464276209814) (lf 96761050234928) (lf 104464276209814) (lf 104464276209814)) (lf 12953567408) (lf 16577781943) (lf 864790094702608408))) (node (node (node (lf 4630814725) (lf 1144016571476688940) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 1728659) (lf 3490133)) (node (node (lf 94567664820362) (lf 6494001586253917896712) (lf 94567664820362) (lf 94567664820362)) (lf 1450033) (lf 1925351) (lf 107215270101046)) (node (node (lf 5704458261) (lf 129752304648212) (lf 5704458261) (lf 5704458261)) (lf 135802505322663) (lf 1957999) (lf 1116988374763552784)) (node (node (lf 1466531) (lf 936856480001851452) (lf 1466531) (lf 1466531)) (lf 5302198343) (lf 140204511772910) (lf 1117009266021662744))) (node (node (node (lf 11208302727) (lf 1117005968963125294) (lf 11208302727) (lf 11208302727)) (lf 33538393350181) (lf 1777863) (lf 3449251)) (node (node (lf 96217938911371) (lf 6567779557548658819084) (lf 96217938911371) (lf 96217938911371)) (lf 797232803100295312) (lf 15906709733) (lf 136353267867726)) (node (node (lf 12282175639) (lf 7231925407792333471780) (lf 12282175639) (lf 12282175639)) (lf 4094124085) (lf 909393) (lf 136352327925776)) (node (lf 30239724216359) (lf 114912455598217) (lf 3293455) (lf 1116987276191432734))) (node (node (node (lf 110511187370119) (lf 1117009268303364154) (lf 110511187370119) (lf 110511187370119)) (lf 1062946280693858444) (lf 1777817) (lf 927848735286345744)) (node (node (lf 3288473615) (lf 1071933684510588940) (lf 3288473615) (lf 3288473615)) (lf 31339638579237) (lf 15638257831) (lf 6346391609265000529936)) (node (node (lf 483355) (lf 882796790993616934) (lf 483355) (lf 483355)) (lf 140200686117051) (lf 136905641205941) (lf 7822131139562495524888)) (node (lf 31339370061863) (lf 182524299477004) (lf 3260711) (lf 900825489194156062)))) (node (node (node (node (lf 1204363) (lf 139650863005736) (lf 1204363) (lf 1204363)) (lf 128104984289447) (lf 663625) (lf 3375437)) (node (node (lf 13624500363) (lf 5239505895649074839560) (lf 13624500363) (lf 13624500363)) (lf 131403519221927) (lf 1802448) (lf 136352529449000)) (node (node (lf 114910844559501) (lf 747678905762365460) (lf 114910844559501) (lf 114910844559501)) (lf 134702322573477) (lf 16040960235) (lf 6641602564839673528336)) (node (node (lf 253977) (lf 1062957276010676272) (lf 253977) (lf 253977)) (lf 12953567408) (lf 136905708437720) (lf 864793393237540888))) (node (node (node (lf 13221568645) (lf 136352328155180) (lf 13221568645) (lf 13221568645)) (lf 6862972516324592599178) (lf 12544182333624451366932) (lf 3490139)) (node (node (lf 25840603766799) (lf 792708305234821128) (lf 25840603766799) (lf 25840603766799)) (lf 11215841098488869093392) (lf 1925315) (lf 954865386523361338)) (node (node (lf 99516071190661) (lf 1062963871201493012) (lf 99516071190661) (lf 99516071190661)) (lf 31339772813353) (lf 140203773485231) (lf 7822230214356251344912)) (node (node (lf 88255274414891845003001860) (lf 129756331376700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8486430125394151096454) (lf 3162371) (lf 6420223629252828135454))) (node (node (node (lf 13355835527) (lf 139654621151278) (lf 13355835527) (lf 13355835527)) (lf 97318390292645) (lf 2023623) (lf 3391869)) (node (node (lf 6420178585566483398790) (lf 747674507984289804) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 32439284441139) (lf 16443613413) (lf 17047683267)) (node (node (lf 1253401) (lf 1044925280483213348) (lf 1253401) (lf 1253401)) (lf 499765) (lf 860209) (lf 7822347307946563190800)) (node (lf 88859811120685952352403462) (lf 128107132035209) (lf 3522845) (lf 7600842271570151194654))) (node (node (node (lf 110511187435657) (lf 139651400073288) (lf 110511187435657) (lf 110511187435657)) (lf 34637904994343) (lf 1007691) (lf 139651064135696)) (node (node (lf 44531361882121) (lf 1062977064804352012) (lf 44531361882121) (lf 44531361882121)) (lf 33538661834773) (lf 16577781927) (lf 864777999537651728)) (node (node (lf 10671579275) (lf 1062953976804655142) (lf 10671579275) (lf 10671579275)) (lf 140200686117039) (lf 1117027414004367540) (lf 1116985076765491224)) (node (lf 57728185999399) (lf 100948774286038799349235726) (lf 3244331) (lf 139650862923806))))) (node (node (node (node (node (lf 90119) (lf 1144030864188538910) (lf 90119) (lf 90119)) (lf 31338833158153) (lf 131405532684431) (lf 3162419)) (node (node (lf 7379454313395251101828) (lf 17047683264) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 61026049810471) (lf 1810587) (lf 136352529317912)) (node (node (lf 44533509398537) (lf 1062940781054312462) (lf 44533509398537) (lf 44533509398537)) (lf 33538930286629) (lf 13282128667113555558440) (lf 6420223621556246741008)) (node (node (lf 1279055281267048460) (lf 9002812842170206535722) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 140200551866543) (lf 17114800375) (lf 7600833261072361553944))) (node (node (node (lf 7158066364012550996100) (lf 139654621102120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 128104984289417) (lf 14027448465) (lf 3408207)) (node (node (lf 3020038157) (lf 1062930885046861832) (lf 3020038157) (lf 3020038157)) (lf 131403384971431) (lf 876647) (lf 139649655005230)) (node (node (lf 936845489248239752) (lf 6567833605142233874452) (lf 936845489248239752) (lf 936845489248239752)) (lf 134152566751380) (lf 15772246187) (lf 7822194185559232315408)) (node (node (lf 303139) (lf 129754317946930) (lf 303139) (lf 303139)) (lf 1663171) (lf 17114816747) (lf 927847086555775000))) (node (node (node (lf 13221666949) (lf 1144027566593130540) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 9003002018649834406084) (lf 3309929)) (node (node (lf 81605370651179753903570950) (lf 936823494652952584) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 97318524493969) (lf 8929278100447367282850) (lf 113262785462350)) (node (node (lf 954862087049461892) (lf 8560036937906308562980) (lf 954862087049461892) (lf 954862087049461892)) (lf 34638576115755) (lf 1144045712696983726) (lf 1144014370574352400)) (node (node (lf 125906229502117) (lf 1071986466840494148) (lf 125906229502117) (lf 125906229502117)) (lf 57729796874249) (lf 3260681) (lf 7600815249972386922526))) (node (node (node (lf 40134926082057) (lf 139650863104052) (lf 40134926082057) (lf 40134926082057)) (lf 130304007577765) (lf 5973385241) (lf 878285499884830736)) (node (node (lf 9346855575561) (lf 1062946278478315532) (lf 9346855575561) (lf 9346855575561)) (lf 6863008549520194945170) (lf 9003074085041038983332) (lf 6715299469142098378768)) (node (node (lf 84122774184073) (lf 1099008062457282596) (lf 84122774184073) (lf 84122774184073)) (lf 34638576082975) (lf 16443662515) (lf 139654620905488)) (node (lf 8486322021408760414342) (lf 647243) (lf 3195173) (lf 6863008537417445982238)))) (node (node (node (node (lf 1204357) (lf 7379472340983537303592) (lf 1204357) (lf 1204357)) (lf 57728186064937) (lf 1071971074416623758) (lf 3359035)) (node (node (lf 1006739467) (lf 1144030867409764430) (lf 1006739467) (lf 1006739467)) (lf 61026049777679) (lf 1663131) (lf 107215269904414)) (node (node (lf 97316511015053) (lf 936826793187835918) (lf 97316511015053) (lf 97316511015053)) (lf 64325255864357) (lf 1117020816129425608) (lf 864783497095872528)) (node (node (lf 105014032031887) (lf 1099008062859935786) (lf 105014032031887) (lf 105014032031887)) (lf 7084410014100092207262) (lf 16577880247) (lf 7822203197156533583896))) (node (node (node (lf 4630585349) (lf 1144009974406823980) (lf 4630585349) (lf 4630585349)) (lf 32438747504683) (lf 1745107) (lf 3391829)) (node (node (lf 774698310208405636) (lf 738665109437841416) (lf 774698310208405636) (lf 774698310208405636)) (lf 131404458746023) (lf 1990885) (lf 107215270084660)) (node (node (lf 7748434236364146507923) (lf 801722101559345172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638441930791) (lf 15906717868) (lf 864786795630805008)) (node (node (lf 1351843) (lf 134148203708472) (lf 1351843) (lf 1351843)) (lf 1026930679425286276) (lf 958525) (lf 7822320290746845429784))) (node (node (node (lf 2617368583) (lf 1144016571610906670) (lf 2617368583) (lf 2617368583)) (lf 33538124898341) (lf 729159) (lf 3482023)) (node (node (lf 96217938927759) (lf 639588116927201292) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766673) (lf 7047258149) (lf 17047249088)) (node (node (lf 10268893331) (lf 1062946280088928292) (lf 10268893331) (lf 10268893331)) (lf 1126004372998078634) (lf 909417) (lf 1116994971833417744)) (node (lf 8412526037914533249156) (lf 128107132035271) (lf 3211535) (lf 6420241643651337650206))) (node (node (node (lf 79791760605869319544422404) (lf 139654621216822) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 8707655931444491223180) (lf 14564368537) (lf 810737552788455440)) (node (node (lf 1140973577) (lf 855760899175579660) (lf 1140973577) (lf 1140973577)) (lf 8929061901273685835922) (lf 16040927463) (lf 1116976280135467024)) (node (node (lf 118757524684936) (lf 91263492096038) (lf 118757524684936) (lf 118757524684936)) (lf 106115691405495) (lf 13724904574675183108148) (lf 6715326495137909162008)) (node (lf 31338833174565) (lf 182524299526212) (lf 3162407) (lf 7600896314765679738910)))) (node (node (node (node (lf 1204359) (lf 864786797241417768) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 663631) (lf 3547567)) (node (node (lf 11476770955) (lf 15838371900) (lf 11476770955) (lf 11476770955)) (lf 97318524510351) (lf 778271) (lf 136352529367070)) (node (node (lf 114910844559503) (lf 738671706507608084) (lf 114910844559503) (lf 114910844559503)) (lf 64325524299797) (lf 1117020815994978472) (lf 1116985076228620304)) (node (node (lf 104464276209806) (lf 936845484885508144) (lf 104464276209806) (lf 104464276209806)) (lf 12953567408) (lf 9372063017957968363702) (lf 1116991673835356184))) (node (node (node (lf 9463472261) (lf 900825490133680172) (lf 9463472261) (lf 9463472261)) (lf 129204361732267) (lf 1744981) (lf 3359067)) (node (node (lf 94567463469188) (lf 747672308961034248) (lf 94567463469188) (lf 94567463469188)) (lf 3288719401) (lf 1990887) (lf 927848737836482614)) (node (node (lf 5704687637) (lf 1098959680723943444) (lf 5704687637) (lf 5704687637)) (lf 1107989974220161174) (lf 7449960527) (lf 1144009972527775760)) (node (node (lf 88253503491431971867082756) (lf 1044942872669356092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13893181639) (lf 140204511772862) (lf 1144030863785885720))) (node (node (node (lf 13355786375) (lf 1144027566727348270) (lf 13355786375) (lf 13355786375)) (lf 26941055082509) (lf 2023641) (lf 3187075)) (node (node (lf 113810124955787) (lf 738667308461096972) (lf 113810124955787) (lf 113810124955787)) (lf 864788446912544912) (lf 16443580645) (lf 139651802751054)) (node (node (lf 10671546515) (lf 9002812838871671652388) (lf 10671546515) (lf 10671546515)) (lf 4094124077) (lf 909361) (lf 139650862809104)) (node (lf 88859811120685952419553314) (lf 128107668906181) (lf 3408145) (lf 1144008873955655710))) (node (node (node (lf 84122371432581) (lf 1144030866067587130) (lf 84122371432581) (lf 84122371432581)) (lf 1433647) (lf 16711885001) (lf 954852740864573456)) (node (node (lf 5435957263) (lf 1098955282677465100) (lf 5435957263) (lf 5435957263)) (lf 31339638579221) (lf 16577847527) (lf 6420178585559972954128)) (node (node (lf 3959676955) (lf 1044926379994873894) (lf 3959676955) (lf 3959676955)) (lf 106115691372703) (lf 136905641074869) (lf 1116979579207270424)) (node (lf 26940786663433) (lf 1695823) (lf 3309863) (lf 927847086958428190)))) (node (node (node (node (lf 1335435) (lf 1117002670025539624) (lf 1335435) (lf 1335435)) (lf 128104447402121) (lf 663569) (lf 3391821)) (node (node (lf 7453250302387237781643) (lf 6493884492663606050824) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131404458762415) (lf 1769680) (lf 139649520787500)) (node (node (lf 114910844559497) (lf 747678906030800916) (lf 114910844559497) (lf 114910844559497)) (lf 134702322573461) (lf 16846266603) (lf 6715389541134645952528)) (node (node (lf 253969) (lf 1099008063262588976) (lf 253969) (lf 253969)) (lf 1581232) (lf 136905708339416) (lf 7822257240352062128152))) (node (node (node (lf 10000375941) (lf 139650863038508) (lf 10000375941) (lf 10000375941)) (lf 8633913991695816810658) (lf 12544308436063486623764) (lf 3539291)) (node (node (lf 43432789811215) (lf 801715504221143048) (lf 43432789811215) (lf 43432789811215)) (lf 97318524526761) (lf 1925283) (lf 954870335869190202)) (node (node (lf 117110136316053) (lf 1062977065341222932) (lf 117110136316053) (lf 117110136316053)) (lf 31339772715033) (lf 140203773452495) (lf 1116991673298485264)) (node (node (lf 99517413531813) (lf 129757942186044) (lf 99517413531813) (lf 99517413531813)) (lf 1646665) (lf 3252619) (lf 6641584558137745408030))) (node (node (node (lf 11208417415) (lf 864793395116589108) (lf 11208417415) (lf 11208417415)) (lf 97318390292621) (lf 1630359) (lf 3416479)) (node (node (lf 7600842263877932630150) (lf 1062940780920094732) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 92487031301390908245950482) (lf 15906676901) (lf 5829855753602429288464)) (node (node (lf 1677893641) (lf 129753378390052) (lf 1677893641) (lf 1677893641)) (lf 499757) (lf 7047094321) (lf 1117005966949859344)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 3408159) (lf 7822203200455068467230))) (node (node (node (lf 110512261177481) (lf 136353267843150) (lf 110512261177481) (lf 110512261177481)) (lf 26941189316623) (lf 12765696389844098957338) (lf 878288798956634136)) (node (node (lf 3288473613) (lf 1099008060846669836) (lf 3288473613) (lf 3288473613)) (lf 64325524299827) (lf 15503777959) (lf 7600770206279531741200)) (node (node (lf 12550660251) (lf 792726996932493354) (lf 12550660251) (lf 12550660251)) (lf 140200686117023) (lf 9150688575524852891828) (lf 1144006674529714200)) (node (lf 57727112241161) (lf 100949364644900102929465358) (lf 3309867) (lf 7822347315643144585246))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139654621020190) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 57728185999397) (lf 1071971074416656582) (lf 3195187)) (node (node (lf 7379454317793297612932) (lf 1144030867007111240) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 61026049810447) (lf 2056403) (lf 139651064201240)) (node (node (lf 5436219409) (lf 765690006005432334) (lf 5436219409) (lf 5436219409)) (lf 33538930286613) (lf 136904835915945) (lf 6641584550441164013584)) (node (node (lf 1302559) (lf 1098971775351849002) (lf 1302559) (lf 1302559)) (lf 140200551866527) (lf 16712130791) (lf 1116987275788779544))) (node (node (node (lf 872488965) (lf 6862972516317008347180) (lf 872488965) (lf 872488965)) (lf 792726454291169416) (lf 14027399313) (lf 3440975)) (node (node (lf 368653) (lf 6125057697579801018376) (lf 368653) (lf 368653)) (lf 105015105904783) (lf 106994141370981130044981282) (lf 139651064381486)) (node (node (lf 1204243) (lf 792714902036152340) (lf 1204243) (lf 1204243)) (lf 134152566636692) (lf 15906717924) (lf 1116987275251908624)) (node (node (lf 319523) (lf 1098976173398392882) (lf 319523) (lf 319523)) (lf 5704851525) (lf 17114816699) (lf 954868684320047128))) (node (node (node (lf 13221798021) (lf 1117009267363840044) (lf 13221798021) (lf 13221798021)) (lf 26941055131685) (lf 8117540287063797563540) (lf 3342697)) (node (node (lf 81605370723237347941498886) (lf 1044909887320457224) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 106114751783057) (lf 1876069) (lf 116561320345684)) (node (node (lf 954862087250813060) (lf 6567806592340562624548) (lf 954862087250813060) (lf 954862087250813060)) (lf 94905178124558541550665754) (lf 1076488969238724782) (lf 864793392700669968)) (node (node (lf 6641602578041397330052) (lf 1099008064604766276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 99135754527527676485877828) (lf 3293449) (lf 7822176178857304195102))) (node (node (node (lf 79790579942186610048679940) (lf 136352328237110) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130304007577741) (lf 5973286937) (lf 878288798419763216)) (node (node (lf 1140973581) (lf 801717703244398604) (lf 1140973581) (lf 1140973581)) (lf 8929061901273753084066) (lf 7449944167) (lf 6862873421732043227152)) (node (node (lf 84122707067016) (lf 765703200144965670) (lf 84122707067016) (lf 84122707067016)) (lf 34638307647519) (lf 9224480056519836713138) (lf 6198817661073102192664)) (node (lf 8486322024707295297670) (lf 13893197963) (lf 3227941) (lf 7600878300367170224158)))) (node (node (node (node (lf 1335429) (lf 7822194198753371848744) (lf 1335429) (lf 1335429)) (lf 57727649128457) (lf 1071970524325265550) (lf 3162431)) (node (node (lf 2885787659) (lf 139654621462612) (lf 2885787659) (lf 2885787659)) (lf 91277957943850287122137102) (lf 2056347) (lf 900827138461597726)) (node (node (lf 114908697059469) (lf 129751902027790) (lf 114908697059469) (lf 114908697059469)) (lf 64325255864341) (lf 1117020816129425576) (lf 7379454313390888255504)) (node (node (lf 105014031999119) (lf 801737494453698608) (lf 105014031999119) (lf 105014031999119)) (lf 9371810785588751548590) (lf 17114783975) (lf 1116988375300423704))) (node (node (node (lf 2483134469) (lf 1116992774689177644) (lf 2483134469) (lf 2483134469)) (lf 90068884478223274941366282) (lf 1728707) (lf 3424597)) (node (node (lf 79174300680324) (lf 738665109706276872) (lf 79174300680324) (lf 79174300680324)) (lf 131403384938639) (lf 1876163) (lf 136351522775092)) (node (node (lf 1220629) (lf 9002812830075578630164) (lf 1220629) (lf 1220629)) (lf 34638307680295) (lf 130307833233580) (lf 7600842263873569800208)) (node (node (lf 1368227) (lf 134156257230904) (lf 1368227) (lf 1368227)) (lf 8412670170696942895236) (lf 208915397509180) (lf 1117002668951797784))) (node (node (node (lf 9597689991) (lf 136352328171566) (lf 9597689991) (lf 9597689991)) (lf 24741897609229) (lf 680007) (lf 3195253)) (node (node (lf 113810124972175) (lf 1062927586780364812) (lf 113810124972175) (lf 113810124972175)) (lf 106114751733905) (lf 7852564517) (lf 136352865214536)) (node (node (lf 10671562903) (lf 801730897383931940) (lf 10671562903) (lf 10671562903)) (lf 1126004372998013082) (lf 7449944145) (lf 900825488254631952)) (node (lf 8412526040113556504708) (lf 128106595147913) (lf 3244303) (lf 6862963501421172195358))) (node (node (node (lf 84122371432583) (lf 136352328269882) (lf 84122371432583) (lf 84122371432583)) (lf 1062946280693907596) (lf 1777865) (lf 878304191582781456)) (node (node (lf 26939175854089) (lf 882782497342455820) (lf 26939175854089) (lf 26939175854089)) (lf 1482805) (lf 16577798375) (lf 1143997877899690000)) (node (node (lf 118757524668552) (lf 1044926379994841126) (lf 118757524668552) (lf 118757524668552)) (lf 106115691405487) (lf 136905641320661) (lf 864778000074522648)) (node (lf 22542605918217) (lf 1495239061718728716) (lf 3211559) (lf 7822257243650597011486)))) (node (node (node (node (lf 1335431) (lf 1144016571208253480) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 5436465169) (lf 3408201)) (node (node (lf 10403045515) (lf 15839420476) (lf 10403045515) (lf 10403045515)) (lf 131403519221931) (lf 14765719760) (lf 139651064250398)) (node (node (lf 97316510998665) (lf 738671706776043540) (lf 97316510998665) (lf 97316510998665)) (lf 64324987297813) (lf 1925227) (lf 1144006673992843280)) (node (node (lf 104464276177038) (lf 1044931877553012784) (lf 104464276177038) (lf 104464276177038)) (lf 1581246) (lf 1121531563521933528) (lf 7822239225953552613400))) (node (node (node (lf 10000343173) (lf 927847087897952300) (lf 10000343173) (lf 10000343173)) (lf 102815948431499) (lf 64327135043605) (lf 3391835)) (node (node (lf 94567664820356) (lf 8560036922513145774088) (lf 94567664820356) (lf 94567664820356)) (lf 3288719377) (lf 1892547) (lf 107215270133818)) (node (node (lf 99516071190675) (lf 129752304680980) (lf 99516071190675) (lf 99516071190675)) (lf 1107986125593821334) (lf 7449731119) (lf 864790094165737488)) (node (node (lf 88255274414894044227608610) (lf 129755525972028) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 15503794375) (lf 140204511707326) (lf 139654620971032))) (node (node (node (lf 10134610055) (lf 1117009267498057774) (lf 10134610055) (lf 10134610055)) (lf 33538393350157) (lf 1777815) (lf 3219847)) (node (node (lf 96217938911367) (lf 1062939681408450572) (lf 96217938911367) (lf 96217938911367)) (lf 864788446912512144) (lf 15638241477) (lf 136353670520916)) (node (node (lf 10671546503) (lf 90163980468260) (lf 10671546503) (lf 10671546503)) (lf 4094124077) (lf 7449747505) (lf 7600959357463881646096)) (node (lf 88859811084653856798556166) (lf 128106595131529) (lf 3391773) (lf 6862972508620426952734))) (node (node (node (lf 92919001325701) (lf 139654621249594) (lf 92919001325701) (lf 92919001325701)) (lf 26941189349415) (lf 14564270233) (lf 954870333050617872)) (node (node (lf 44533509398543) (lf 1062957273594757132) (lf 44533509398543) (lf 44533509398543)) (lf 64325255864371) (lf 16040911047) (lf 6715326490739862650896)) (node (node (lf 3959644179) (lf 129753512640550) (lf 3959644179) (lf 3959644179)) (lf 140200686117047) (lf 1117027414004498644) (lf 1144001176971493400)) (node (lf 57727649128487) (lf 61028331806735) (lf 3162411) (lf 954868684722700318)))) (node (node (node (node (lf 1597579) (lf 1117005968560472104) (lf 1597579) (lf 1597579)) (lf 97318121808009) (lf 5436416017) (lf 3440973)) (node (node (lf 1155085) (lf 630578718649188360) (lf 1155085) (lf 1155085)) (lf 131403519221903) (lf 843877) (lf 139651064365100)) (node (node (lf 792713258540826760) (lf 6567806583544469602324) (lf 792713258540826760) (lf 792713258540826760)) (lf 134702322458773) (lf 15906726059) (lf 6862963493724590800912)) (node (node (lf 2080579601) (lf 97860561862706) (lf 2080579601) (lf 2080579601)) (lf 565315) (lf 136905574121688) (lf 1116994972370288664))) (node (node (node (lf 11074117765) (lf 1117002670293975084) (lf 11074117765) (lf 11074117765)) (lf 8633859947400709554314) (lf 12544308434414017740820) (lf 3318163)) (node (node (lf 43433863553039) (lf 74770817679368) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783085) (lf 1990851) (lf 136352529596474)) (node (node (lf 810731505810817156) (lf 6494001601647080685604) (lf 810731505810817156) (lf 810731505810817156)) (lf 11511025036863824265240) (lf 140203773452463) (lf 7600878292670588829712)) (node (node (lf 125906229469349) (lf 130857722298428) (lf 125906229469349) (lf 125906229469349)) (lf 57729259986953) (lf 3178761) (lf 6862945487022662680606))) (node (node (node (lf 13356032135) (lf 900825490670551092) (lf 13356032135) (lf 13356032135)) (lf 130304007577771) (lf 2023575) (lf 3473789)) (node (node (lf 7600842271574581174410) (lf 6567806579146423091212) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 102816619602099) (lf 16443547845) (lf 6198790635077291409424)) (node (node (lf 3825410069) (lf 1098968476816965668) (lf 3825410069) (lf 3825410069)) (lf 1564735) (lf 663601) (lf 1144027564714082320)) (node (lf 6715398561535624495238) (lf 7969930299079227113608) (lf 3473695) (lf 1116988375703076894))) (node (node (node (lf 110512261243017) (lf 139651802726478) (lf 110512261243017) (lf 110512261243017)) (lf 61026184060967) (lf 1810643) (lf 107215269855256)) (node (node (lf 5435957261) (lf 6567779558648170446862) (lf 5435957261) (lf 5435957261)) (lf 29140480991253) (lf 9076870068535266164902) (lf 7822131135164449013776)) (node (node (lf 172045) (lf 1062946280491581482) (lf 172045) (lf 172045)) (lf 105015911309471) (lf 1103514964915290292) (lf 6420241640352802766872)) (node (lf 31339370061861) (lf 100949364644900102929432590) (lf 3522863) (lf 1117005967889383454))))))
set_option maxRecDepth 524288 in
private def p15904 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfe21fec49307f906ee0d281ba836b06940da45d98c8217622e1c6510b8518f632b864e8bcb195c2f246218c9a188231bc65d0c6d187632e861c8c6b198c31a460d8cc61832309c6130c8d174e31f85d28b8f18fc2e346118c921842305c6490c15129e32a84a6800f1954003460f8caa183a2e5c6550b95129e32184a688fb18f423e46398c7211f231ac63508f918de31b847c94df13a40ecc1a703b10bae1a4823d097208ec00d82ea942b053c0c949db88f2276a045c1b3011527f60d48a1493cf06bc4fe49cd8362279a28fc1b10a3d0f5627c83d48a9306c42a441cf835a073a0e6c1ad03990ea61d083a8875f0e841d7412d886604b20e4c1ad0391072e0d681ca838f06b40e341e5835e07920f3c1af03cd08ee0d8823a83c706bc0f141e1835e07820efc1af03bd111e2168446889710b422543ab87420eaa1d6c3a107590eee1d183ba848706c4121423d836208f2120c1b1048108fe0d8823e85d706cc17542ed83660bb2174c1b305d10dfe0d989cc869b054c1a6419986fe0662218c58b086117e60d785f893d306c44f4460984b61822536c47109310ede1db8460946303340be83830329194e25a850e8c67163c518462f88be05aa30cc30f062e255a09cc16b02da04e452844758902125a15cc83b0c3211d41f4849d084e0ae230cc83b08e220d441d8839107a161430c861f88c610ac24e8411074e10e4319862f0c82194c330861f07e60fb40c1847b0b5d185e30b861c8e43136428846198ad2166a15cc72105b20ae4390852d0166028c47246158ca618622edc6150bb5276e2c4859c80df048c0c8806f00ea05e44ed4a6b83421c82224c3b50846112221dc42b087529a60d6832294cf1674278846094cb16142cd4a63874e0f1a530c323064a010c0e545d78bae175252fc0d113a5297623984988c47198c311464b8c9a192a52dc45708be166a52cc5850b69295e1c38a2c8193053c0c8816d02d6032409b8a508bff18542ff419982b205f40cc4a558bb219043304a2187022882529c40301bd294603a806f0049293e01a80b0949b14ec525c58b0b1e1312314c64d0c5129262da881188be064a0b7c2db02dd0fa61f48810948f155c4cc4a45870e2742409c5890b350fa61f4881294870dc44e843e987d229062c284710b35203e1be848f8b6a123c0c9480b8b4a168c2624567803602d2218c4310b46159a224c0cf08111116216844885cb10b4222408b82560b92044c0890012022a404c4ed09a614423dcc53b0a7e1312316c5710ae613121f4c8130b0a15a42388499090612442da880f101628dc1be862d10121ee40ba85a106b212541f486410cc216ba51fc47902d518ee23c8a2e887f05ec064819087d310ac2ec86330c76061421f83e908f90b7e16f8334947b11ac406c49109311de61da83e28cb7197432d462d88e210ac09781330ef205ac0b3849d08be0184208859d0a020f6c4068463074e10e41e4c3c90c5a185e32e8616947711e45194a3986fe05644e84a378b4e16141b985b4946b11c42da8483093128ce0a7816a946313b42d94a2f82a605aa2ebc65d0bad28b60a789d0945711ac2cd4a2982f6064a0dcc0330371289e1f389d293cf025415289e6944b01ac2f6c5ed0caa16fa27ec4fd09f61182511c5210a8928862d38a1f8b2216d22cfc1af09fa167a50ec03d016908d611a84c4941b0254056428b865a13ac14549ef812a27ba05bc1b3141902ce059800b016d286e23a846093e306cc4f84a1989be15e227bc4f70811285628c8287012208ba2fcc29909e6086c4fe44a1809a0a0c0d284a103ae127c25281b7142a285a250c1a50bda17bc32a86570bc617e40db84a1142d27c6095831d13e1285e0488283045d0a2e0d281ed0516075250ac5f70bc5284e2f885e2942304ac01e813e941f06cc25984b903ce00541764a0d8026006c0f384b505d9282e26a8510941304ac02284430289167e02f81e48b33166422a859e940f17ec2de89e48b7712e429340078b76001a502c2a300b208fc25981e68c03180415d4a03831e036a500c4ed0a2127fe276850e87630e841d849fd80b2078a173c1ad05cd17c632a85ec8b7b16f42f845e18c92178202dc3a300b6101427b83ba93f717bc4f9c6570bf1182610981ad052218240e584a9095627ca304c0090016078c259823e8c0b181432a860893f30e8402384e3075927de1d0804709c60eba4fac3a1008e138c1d845f78caa17da303c6570c0d27ce0f18013047d27c62b282ea93df0a4c11d49ed835a011c27181ca93d7098c01f80ac8bcf19442f349e98a4a026c12049e78a4208fa173c2e505ce003425681ce8a63124423484968a5b14b4255853093cb06a4026828303ad0386276850c81bf037c00980e08eaf106c20e84150ead278e02584e903ad27864088503107d147e04c851f048514562378427092d144e28a84a90a25277e216846908c10f5615289dc87970f541e5846093bb14842a345ab86920bb425c82428b530d442d585a90989276e0bd802493b31dac05f877093af11dc0b643ef87ca0fba4eac3b50819274e1da842108111f862d385b68a970dbc1b987e08a93148412143538a9612cc2a4434d88f205b20b7c17306a60d1a0b3c16f08ae059a1a5c34d091e0d2a4e8c17d0325273e2a789bc939b04ac17449cb834a06e24e4c03d015d) (q (ReplayFast.packedGroup 6 0x90c59885109667029c21c4b31873a0b24110895b033a19aa41ac4bb096e20d42a14ad788e2126424184b7095e29c456b8b25165f2a8428882cf07392b5e2388499090629c43328add08be05b44c18b248ccb11c424c8483093a1994212883515ad2cb625d84af0a4d2cae2c28adc96530dec1cd4b27833a19e2592c19d0cf520d625b858510692c8e23c8a64964303442a28406963f15142074b1d843e072a41ac8350b651a9e29b86a68ccb066c0ce866495af066c3434ad5859a0e724adcad515ad252e1108b10916311e421783a30b12054c23046d1874e1b1a28ec6d1074e1b62233c0870a4e14742d9420388ce04cc1ec41f783ee080c4a5895b041622c24a5c20312952c6e24884468887110c1d74509870a27ba283c5070a1120f6238858514ca16e441e85b48e472c6c41480bb0e452c6e06080bd0e312aee04c852115752c660048013016118fe0d981b106a1069e0d3863e962f014c0404b158362090425d80249627025411d4b1189b22c3e01f81ca961b13cc0f04b0b89b2088c01c81ca83cb08740f24b098b8e17aa583c4b30a552c1611282d896070f6c0424b01833619fa251c4a305b90796279805303c92bfe18c835095fb13e40f04afb80b2077a57cc03701092bde02981e295eb13cc0f14af381ca01240334af1817e02ec3e24aef8312030a576c04b15c12bae27c81e295d30cb40ea4ae780960762572c04d051a2b82571c16300cd2b8627581d68ff706743fd46fb8dd2066c37d4adf805e06d256ec4790b392b6e183830b12c52af601589ca95770aac11f492b957624ac188894e95770bec17c8914954f0de45534983893a04741ce496f858e0e4a4a3c56505d120d625d8abb106a150a0c7c18f0735251601a810b1579021e28d852680a301440b28086927f0f5c26b803b075d10e6231843889b7134c26d8596825304a404b8024918308f4121809504e522de01d84d707ae0eb2459c297047d0e6615f83989153080c4ad894503f222c2101c20303da081445b4203918207bc4b741f79152080c0fb820f114d22a6454820903e222ca454c93f115123a62908a92810f00dc04348df928e23a44c1825911bd23a6126824f11d1251e4a3895104a2234a56cc32702560bb256bc8f112c2093c4c44ad595aa094412c894895ab238c12688d695a7043408d84089497002400a81408a77163c0f081e50a76005c00c8a4a95a313840e448ed807e071a1a2c34511d92b3e00780ac959b0a5c565c52104792b2603b8071004924fe0fe893e958f006c0a24ac5814e0612561c49108d21262560c4ef0b292afe0208abd812602ba55dc4b70976151a55cc4ab0a8d2ade0d981b106961aa255ac46909220b942228045027d0d3e2418485069d2ace00480ae87cf0f9c0124ab1949616e2557c09301b929362da8a4d0b6d2ab60be819482ab05e40aa81928ca305e43284aab86e20652331c035015d0ff61f283fc82af055c33143d988360f62554c19b10052a9e0668194954b052c1d98367153d2a8e446853710b12046408849908aa115c4074811890a120c1be881106fa16d2550c46f084e127254fc0c107ff0ffc0c54439874e10e254ec45709312a6e123825313112a461268998940b010c27081ce87b30f9450243cd87b20f3423044f189e213bc230473d88360f2221ec3f10c6210f20cfc795033e1f8a21dc3a70875067e0cf873c828f2a441ee4143828e00340a14a998cb6177254bc47110252a5604c80248c8f026432343ff906e0ffa549c095047d2a4601d83b0951f13842bb4a8d86f615042dc4a8b8b1229941bb859d0b6a16e42b98a8989da202a41ec59d0b4a168c27684d5098920ee40585b2907300fc0e7483586f616d21cac2c30729187e285859c88930ddc40585b485731124239849909220ae441c883b107a29942c285690b3a142c30f8834950f14f429c84c481ab00940bd80d503212a1605188f087770eec2304a8388e605aa21cc4390c620fca540c5a10c6929fe26f83a894fb0ed42034a7b82a605b223dc47b07e129e615589dc94ef0f9431a4a7580820eaa06bc3b307f1034e06980d7004929ce03c816694e316142d94a6b80f205b2284c5090989289e22f816c8f07053c0b644498f06112453543c9874e0f2421d4a17812602c2041c03b01050e1e1c389ef8b4e16d241bc6290bbd203601e80ac8fa300d405880130105197601d83aa889319743c1841b082a20d441b8515090211243e840cb8196289a32ec65d10751f460cd87d08cbb1974212883707ca109c41a878308ce11c4406865d13de0464296878302be05fc47549ef8cba109c41a8425106e11c41f2878308ce27bc406ca05101a20e2502c3a708760fb4318c6210c6127be296878302be185e0ae88c2878f0f1c30b83ec93c704a40c8466382aa009232ec83b0caf11c424e45818a6e0ffa2bdc581095a15ea32ac4cd139519460aa812c8c9f135c1d64047808e138c0e743f987ca0fe202ac05508c1193620a864987da0fe4311861a827311b409c45ab836616aa30cc3150c3106e626881b88c8f06c4502464384ba27ba320c1a7142d18fe0fe89e28a970dc42a542dd83560b720ebc1a703ad076e0d381da83ab069c0ea422f835208ba118c1a9046106de0d281b687f7124c1fd443d885610f221cc42b0871062e24a818a87ff124c1ff43f98926) (ReplayFast.packedGroup 6 0x57c59b87510cc2120c49986eb0e261bfc57e81e10b1e16ca37fc7510cc2120c49987410e960d64375873103a61cec4b646eb8ea20dec2da85850ec119863a888110dfe297450345d987662a7a224c4550931057e3b0874b02e61c941ab85a10166029c29688eb02be16bc2b48a410ec5057e3a886610bb22b140af84490dd5103623c81530b122a5c2068a5d062a2b741a689f108fe0f3426a84f1066e0874288453f8b7229942da859d0a7e13544054a0783361baa4d3c933107b120c52e444988921d8a39dc751067a1d8422486ea832711cc0c9819685bf162416f467780be078a33ac5691481112623c86770cea2cac59184d50e761d0454584490eb712d42bf473b901e1bfc51b874b02ea2cac59184d50ad219dc33a814b06c6168452e883d09060dec1ac8a710e6220dc2d7875b0cb22a1c306857102de1cea039c15100e6275a269c57309a616624b1c23f06de09024aaca070c8124be02983db0a26022457c8a3f02a607921dbc5850b710c5e15184f313cd0c56239849c8623054c23b83b685ff004c005808485f70bec17f831106260be449742fb862e0bec4b1830312a10bee17d831512a90c5e489891705fa2462188c2ff125a0c0449c42ff862e0c4417f89a68103004c005808085bb158c16e49ad899e0c5c01881ba904700b44d6806a903f02444fe80c70ba617f240ec4cd037500160eb8005045d0f7e55f894507bd05e60a7816d087e044c0bc81908f93209440e8715033a206440887c8903b2c243e4819b0ef611cc5618823093a2a842088425103a207c23183a707660f9432683c78a9a0f1a584c8111031033e21280ce95d3007c00880b095230c741bf4a8f802a006c06e49ad961206924d1c05303cd064e0948192901f053c2c2880e825305b40b5804f006e04a24afc03909b2073249ac099047501be0a7806e8a3f05d40a583630315137618f8b3c84d31374139851f04d1137602184dd039a09bc2558099054e090a3e6c00b01b9094e12987cc922b07cc57445238a460902205c40b12aa269c18289a28817102c4b182f31359102e17882f912bd0ee6203840b0772036a414c4790b35209e026827d03ad094e413825304aa23c2413c8e504b226623e6c94d11ae095c4b044098a4608f2067c0cf15221204242840908ba06420cbc14f032d1dfe2d385b28a930d242a44719926224d41898914819303240bc843e8a4b149411f4325951e0c9224ac4710932127424182b914e214cc2088811146e1f34413849502e216841ac819b0efe2c8c2b485af0cb20fe4414819d084a1c62507c35911e110ee00b801d01b50ff620a83fc8663118c21d40b786620a841a480b7141e090a224c59108910c6e18d85650afd214e05e80bb10a52d3e10d82d6969b13842bf459589ea16525a4c03f16912a3e5478320960b06cc5824b4b8b220ddc2dc43e382ce05b422e83e3008a0f7a54ec4731539110e0228442944f11545134a1983ea2bb249ec93d02fe23ea4e9c03d02810ffe20c83b301820d9429b83fe8b030ecc2c0465f805606ea03bc0770276059a325c48113a508de11b835081af104c06b4447884e14c2200c40108c111162238a190889164e325865e87f70f941fd43b78b260eda5a4c2611419298e20d8a6287df105c1f74779856e1e2a1fdc41707f50ed623783b508420f7a0a3c421076a11bc0a38778968f069c0258a24968b105406083fc906f1054060818b106e0ff21fcc3e50c4618d422783f88af312c42608578824b0494201811e968700fc5964b41935a0c444af492b9256255c4cf82ff126112ce25484b2885f12dc25f8595085d2c7e25b83a309760e9458f4b3f809e036a59ec04303992cee18e835095b30f6c289451f854e147a191cad906452ce604980da914b077c0f0805d09f9185e4528616931f264c17d898e8c9f0f4432744dd89ba073259bc2c907392cd6269850d096712cc2934b31817a0fea50fc04f010124ce1bb8a1e914b057c0b188a489bf057c49b43b189be01041d845bb895a16ea30bc61712652a0624a8a80965b13840e64b2781a2102a3f0c3730fc12c961b9839693df0dcc4f74b2184322c6e0298084960b06b419043fd8a6e0ff256dc0090016036a3bcc46f08421de2484c94d116625fa126c90f12020934484442f874610bc2304ad785260a4419c462f88aa18ba1f1c3e307be135c1d84a8182ea2a0254ec15314d506560ca8197090a2a7224bc46f0842125a1c4c1590712065a548c425092e114c22b8409091a064239ec4630e790f2623183c894a30474582453b8b2214ea521c30f15b522ce1238a908887137c22141b98a4222ca0d2c1a50371190e0d88642940b053c52149af88d22c6a4cdc31f140910360a98a8287cf103420583b907cd19261f286488c9b0f943264965864e0c842b2857692bb05f40c8443f829e05b421f8a50906b10bc1d184790b0a118234dc69b106a0c24189895c906b26ac4e0830d12c11a6e4d78965060a2702332c69b0cca2c9a34dc665165a1a6a172c46909220b921eec3a509760e8c25b84251642102203ec3a1074612dc257846f084e0f741ef807d0a1d1a6e25b84af15862a84286869b0d9e0e9c36b469b8742270c2ad899b0d9e0b3c281869a8ccb11c433284990906127459680110976007c25b84af15ae20d42108425015e2c9451b8b2b0a82))) (q (q (ReplayFast.packedGroup 6 0x2b0c3634361885618e431083ed074e2a8436140bd817a1a340a78760817b22c435980bd0a3e177c31485dd02ea16841f2841706c10fbe238839b062a2974242844f07de18ac332869687df05641cd8471062a2974242844f0ace10ac1f284930cca199c0b983590b42028c23e86390bb618840c283ef025e0e9c465868e8acf2b0c3328692889f007c00c8a15029e1e0c1bc8191022603721cdc1590736113c17285670d26204436c456782b20e6c227856700220b940118141097612bc293813306b224da2b3c67d10221a1a227c2e50d8e19fc01180110282113c236c1a10ce1113e09984bb095e149c20a82031276109c361439b8cca2c021c4c61b07d90d862498637089e2cc2172c3a10022008c4d782e50aea04fa0acc1590d8904f62ba813c82b30564369413d88da04f219cc22312bd056631a81590ce60ce440786d48673068434141598ace1ae456a815906720df436a43398d6a12ec25b84af00320e6c16382cf0a521a8c0f3869906c2074c4bd4159896e00642c4815906ea0e2419c839b059e078a2b3c567140a18d633286908acf1a0c0cd839706e21a4224ac19d0ec9112e14c89e6888f0c3424a443f87660e9c326431b89c20c6a064c25b00ed01be223843f00de0de41be87350192214442d842b0cae168420e842102e6028c42a82b989260f9431a82b8888f01bc1bc837d088e1cd420f885b0342028c21c87910ad21d62223cac306f20df442c443f86e20de41be884c87c722ec1e5c0f311450d360498ab3155d09a60a280090f9901be067806f06f20df442a80c904062a8442840c990b628f442c406f86fa0de4037879080eb29a4530406f819201d40a7837506fa11cc217806e81930de41be86a480eb053c23c898302d901be0a78a8308e610fc0a7847302da01d45358a8306e20de403780c9021609a429683cb038e094a0bcca3d0afd01be0bc843f00dd04f609e844a85c70d3417186608573186c1f8407b888e11cc213807b07c505be01e85670281018e031884b02de0ae21ecc0450cba059a0b7c06310221f4c561816f0a5a06743938aa1059e1b820b7c3d900c605bc421806310221f4c1cd835f06e60ddc334883082df018c40887d303361e1c0b783148cd320bc0ba8605829620da1eccb2907950f26212831482df109441f4063857211c4031856907922b0c32b816f0d3e1a741ec87d5140a053c0bc883315061ca40b985a106b204bc1f4c0a3116616ba1ecc849082215a40ce87291542109442088450872118c0bf83d882df29742418585102219044998a710c0a18ac059808706f60d7c51b816f0de6028c50787ce82df15a40ce871f0cd619a438e83e90b420d6439185af150e19642b8860d02de1c6a315cb2b14ba120c31985850c0a2cba1f4c71d0b420d6439e851e8793018c23886570932120c1e48585102219044998a710b3a0d7c1bd84ed09aa0f2c1f487690f0205c441b8785084a18aa39eca990b5d0fa60d08b2f03361bca1e4c789127a2b0c424813308ca195c550842510820f6442240639482166428083c90a1621041f487890cae2b0c42481330e7a080c0318845084a1ca21f4ca410b320f2428588411586195c42484110eb10f2652084710b36161c2cc850114b60fa4503884914362a0c32b816d025e104403083db0792210250dc8490f12195c20880651082109c49e4a078a620b9426b83d10a2127c614a893492d71594548433b83a60cec4a0896b05f225b24f1c0931391278637f88b4876f16141db8a890b6922862c288a09387120c536497d92d2242c141897c890f2bf4452848714e1011602283aa927b068439447818f02052c3b448478342057a032c06502660f2241fc19d0e4d1b86423883f0a2627841d389c314ea0eac022893c8c5706743704613850601344f2818d8186174c2fa4097831a025c1dcc3b901bd15b608d80b283530a6c5754007835202440248006856b184c2824137809613a40fe81d881ab0cac15a407f886a15b203bc039163901c60a7807700fe05b40b5842900e204dc06a447588de108423a8a7c871303341c445ff8bfe18aa4ebc47314650e0e1c18a2c933f004c05743ef81460fba4a7c585070d232e0b3862f07b62b723acc599105214043ac48b394aa0612278c4d509e21442450c37b08f214fa2cbc4d70b2d227625484ed0afe165a41ac40306a5064e0a7819289bb138426e482d8632022a415c461079e05b2320c585146900162758519050a001216ec5f10bee27942528640856b0bdc16e407f80fe275a147c2b50a6e0a3a3b1c14d026e28fa3b0c8350d991d663178a27025e01841e447518fc615ac40146d18da21b0a3a5c0ed01ce22723a0c5030eb101560a880548cbf12a458344ef910215ac4314495899e197a235c8a101f2232a1e5c82b092a20b21d7c4ef09e20f2c1d7846b0a251cee288850f0b12286a398c9bf0e4b273c4dd471992c22a6c459897c887f053c0b6843f0222278a389c00d05d91bfe10281f91285186638c861916810c4e189894e85fb0bf4205430186020bdc18689508603255c180899e8c0b2b7426a8b2280b711e42c2814f14ba11fc241848508c229c402d819085bb0cfc30282dc8dd7053c4ae46618b120cd20afc15f0ec118ee1b78394869b18ec1a680370289057e3a8815f146e1d8a2c7c0a706ba23c20afc7630ea2) (ReplayFast.packedGroup 6 0x274422b817d093a04540c744078736101c2c0c7b3146e1ed2269c4210939101e1cd819b100628dc402439b873620443da8875108e035e2d0835902e620444478a6d090a033c5508aa7111a0d4c24983e5110e216429b80d70c4a226431b43e98b0a2a321cdc4070ce616042698a6d1542195c241842507d21dcc3da87ad0f621904499837b0f2e0e6c3c643e98cae10942d083590cf60fa432b841114da120c538853307da196433a85ae88cf161426d84668cf7066c3fe467382e205cc3f7466b95aa14b2334c19d1005134e269815e8cc30dec4b7458195521eca269c19d03421dca23ac19d10090e6e0a5839a881703042c042e3881e01f216fc36d02a60b7c17144078fde066c3ce43f382a62b5a03cc0790f050fa60cd880482d311cc0b4434b836206cc1b7834a87b30d6442e43d18902121404e436787460e94203807c861f1c64187894d04922522187ca9b12110c0e04a824084af003c01081411609095612b8255124d095e4c7825584aa0c1c17a899084ab24a417889248497095412b824b0815095e4c4825711c5003600d800c85ef09f44b342db88360e9c1f940b5816a24844c38303130102d605a892305ea261205ac30f05ee247a006c00d0169002e0058ac6859b138441c42c988f2204a134c3d1088505ee02780df01ba05ec50a8080849f13f457b4147861a27fc1a9830d028d021e0438811057e0b341648673029e28142398a830f062974242824f03222514027831515f220d423a88210e2e205c29b8359014623ca043c2cd0592021c1cb866106da10343e4417586ee0e5a043c2c9010e0b34334408782ea09a415f82cd05922c9456183e9010e19841ec819d0f7e1f0c1d3866b06b223bc13389b6810f11bc24e842101be0b6c578819d0f7e1f141ac890f0a6e1f2448884d3010d0b6e0ce87ba82eb09a415f82cd05921c1438482db0de2052c1b38b2515861c2c0af8175106e1c4433d84830cc20c541ac84210e1e0f641d389b70f92134c0438a708cf7297433042db85920b3438b4269872e0b6c1b98269059a0b24334c717033a1f2a1f4c19d0f8d0b6e1348397057e0b34164866907d20b6c1bb871685b71bc438583910e121c5452085690b420b6a1f4c2c9059a09a43348ac3033a1efc3e3835b0b4215ac0b9813507d10516561814484d30afc16682c9158619ec18a8a5d029e11cc2428a83032205b41348037009e1084042467b85920b34339c39706fa1c5c0d0877c8cd7028c37846698e0e06743de466788fe2292332ca15090a2972330c6650cc21d9a332c19d0dbe19860cd81a10de109a654782688ca711cc3c1464d9592059a0b4c14f02d1093e0378a14848f091c4a6897f049e239231cc2ab009e100c089809901b917b603385ed15d9169e2668209139515ee0138b468a1f043455744ef89b20884288444588c2015e02b8a02886b1364110850e86c710945934131890629b441e8635086a13bc4088363107a169c2d18483088a04c43a8819b0f6504c624184450af60d643d98131127110d61b1883d0b4e0d6421a856b026a050c4e1857b127118362d185a50f722ac217dc57f05f50d8e2778811107a120c306819b06c51836536879486c729b43f14347942e002455742db86b205cc16d8363068e183432c85ae89df270c431883d0b4e0d642d1848309de18d6561814289df1114277813502621e9a310c6fb034206743b745a79386169c437848314ba169c3cf881103361fc22eec4570bba296a277c57b09de24e230cc00d0109180e2c284711482177626a859c888b11a422245db854e24d20eac27f03a909ee13d89148b2f085457b41d589d607522bac27f1431159e0b1844e8a930124077806a8683058c1a042bb84fa0aea216c47f08a212621d5c42d0755150e122852c8a4b0fdc28fcae50bea174c063440b849223c212ac8e512fe09444cc4247848e09541258948848f235c12388e2861b12a425585448613006400f80da860318641848a43122e0c3449c42fd85fa0c04205433782a60cda189c0150036036a17ec2fd06250c2630c8a43060a0c2448c42198a320a1457689fb045d06a610c81a88a3b0ea453f8596855f024c087840300b20aba23ec287103d113e0138af2888f08142234417855215221fccb1f00f90f761ee807c87df098c4a5409b813614921f6c49307f10e6601a8a168353014c0d44387871e01bc1c842bb83d603cc15d86030bce16f44e5849f104d0e0e256865282b311e43c14139828a00940a88138817b0e1c22f8a4480fb056405e83830d1601f434b43838706199403e86cc870702f433286b680fb01f425d84b70b0a1dfc284854682b305641c188110cf60e0c40880bd0d8206845028686870719c405e86b707060e620acc07d017a0564366894f0d6d056625784bb0a4e02f40ac83a1096e2044360854315420fbc51886a7138901f603e80bd0d7e11cc1f68695029e28e452b842e87db1994364407d82b20fb4342807d0d9e080c56186d687db19e41f681a10d0905f60be8aaa87db19e41f6819d0d290fb605e86bf0707007c00c86eb0706037205ec0bd07da1b6c40883ff8cca1a521f7cac30a390fb605e86c8873705d41ff4399834219fa157c2af01b90d861bd83988627102c1b0831306010d862058309060102f60ac849307360fbc05e867107ca10542d0817306c2)) (q (ReplayFast.packedGroup 6 0x28540c98393032e28a42428017057e037424b808482971f2424a8473073a29741cb82bf08fe0d7c4528419033a052c0b8874d0e660fe41ac81d309a6144c3a0897489f7037c2108112810f021c1ce4495940a12545928806892b2c9424a4419833a1d0a1fcc4190e65051e2138a5f028e29f2171c6f903361b9a0efc1e103be167c27d8a4b00ba277a11ac30907f1034603e80d105c50716139826f038a08d230cc0150c310b8e25782e2864f04ec0b38039006e0c9a2a2c4dd0d76059a059c24501650d9e25b84bb0a8a0d9a2b0c2ed06490e0e2898383158215820c8cafb03222292170c3590f3504be170812e8d23085c366458388c6298a291c25d0a450aae15586bc85e70c14179456f81ae1fda287c2990a1d10ce10a8690827f160c2b74139827204fa1cdc433073518ae2c38a668a7f0dec29f457b83fa15ea069c0d900fa034a291c0950a45080e3b787f70fea080c3f943ed8e6e06843c9438b871618ac1f684988db7168415c45898b32166c1ed8a2689e3297423f8aa108e2276c1648153153a13c219bc589066d1b660cd87a88daf0674386446b833a1dda07ec0fd0e9611aa07ec10101e603f444d46d58a6e10fa1d7c19d0ff10eae2e3867680a30f5c01d8511075601441d746d3812a293a367c8c703f226a221bc8d111de10dc47a46cd89b21ace3598b0c8d0b13e41528a2281ef1a144cb8993042222ea078c0f701e222ea363c21707b600e458d46b389e62bd402f86b284ef12a4255827703c505860b089aa862300e4029869106220212362c21113551b0e10389aa87c701bc37a416182c224da1e5c3cb07c503c6078899487970f2c076890a8d83289c56e456795ca17d42e385668d7f040c4dd46bd89da100c4ee434782360a7c2018346820b04144be46bb80722cb2347c04b0d1d16de2db88cd01da227a35ac07716161ad235cc1f9135513de04d835314462aec27b46b7842207f44b645b58b0a29c414e85b48d6b13842cc46b380ba1cea21ac4f308691a9e26c8a008d4b161420445238ce61f8432187e10a450b8e25f83a506ca0b8a351c54d137d1a7e0f689aa8d3b0a0c4c446998d3227844b646998d3207bc37f89568d3322bc0f688be8a1f016428742f585e6254417a891685e70bcc185892c8b6f039c07c88a2881316cc3bf84088a47148c2db43b78a4213b426c83b70a8d03c6078890a876f150403e81b105520eda34bc4ed144515be2b78a2a8d2b13b427a859c8d2712d444e423d848a08f217bc26111d109de009823e820b041448382771205041613c82f681ef041446280f7114515261e185488d2300e458b468f804e01aa27fc45308aa13fc41d405781320a9c02b468d92f225cc21b891c80ab0214044847900a91a2e238859c8d0f17dc00246858d0a231c10589a88d0b083c10688be879704041e5468384fe2b8233ec4e709d625d2171c3a305c5041608280ef12190df60d289b682f7047414f840300f220d416b837d02f519ee0158abd0bd6171c025867782062b8a339c2970a4219ca33ac04901e2031a339c25d152519ae11284f305222bda10ec21d062d044e02781128c9f0f6c327466980a60874330c03502322c0a32ec25b157507c60f8865985ba178c0d2411382260212327c4ed04461c82325c32d14dd18de2018a78832b091405840cd819a0e2c0ca42d9848a0b62315c48509060e2c52444d388de134a16fc14f05bd18964ec86dc8c4721e4101887c8c271d940ce88068c1b066c3fc460592c20bcc4d245dd848a14b405985d9814e23c22ebc01d159d169e1e6850c808b1974022816885bf0b7c52e4593808202ba1f3c36707cd0fce2c483f2873300ac2d3410b82160e622c6c45f0bb91606020864e80f30a7c08a8a5280e301e4038456188ee20aa1d7c4a9075d14fe2c2853e8a030874497448d8122184a04bc48d012d13f642987df017e1ffa25cc3a3074a0b8a253c60d14990fee31183fa8927124c53b448f8276070c190401b93a600f400d80ae8917192c24b448988c213f433b44758b36282c2ce4419906e1d72205c4190815101e25385be87db115422b848e877700d417f80ae873700540a683ba86df09ac5a1826e856f12d415b43658a8201f43dc4363901629c219aca8701bd0646244819085bf12140c842b78972151a0c2c54106c6122c538417d81ae22020acc425024504be2c6833481af035c0be812f146e05645028397062a0d7c1b7880510d621640b8814b033a20dc0af842511190566097817d05be035a097c88f164a035e06b8365102221d206bc0d702be05f41b2841d014605cc0a78a5d0cca2044242806f111e064415b83591476056405c812f00c206142eb810881af035c1b2c39b02fa0d940af83ed033a1fba1f6c475083a0d642d08a5d090606743ee8803056e29045958a710ad2140429985af0b2615821b2c17d06ca21d4315887286cb05f41cd867307da201442c836500f6221c20d888f062a1034212886b154622340a585d887db05f4339862b062a269c212880310ae222c43483650c090e6e0be867307361aec35e8875114221ca1cdc39b02be0fb41bd86410cd10fb623a815e873705f41e482c7062a10443308805111a0f941cd861b07e2029c56a806287370f942d083ed150215543358892831f109432b40098012267a0bec39b0b02211c1cd840706e2) (ReplayFast.packedGroup 6 0xbd200bc017035a06cc17e84c1096205e42bc402184d60c3c03140178d5613040d68021001e12c40d980171586051417d4017802e006c03184bd036206b42588529061e052408d86570d5d005e00b86a100fa0dec358407d802e1a841a586a90cda006c03181b1035a06cc2eb807d06aa02841a288de802f005c04e86a906e22ada00bc2750cda007400b868901b602ec00d8063097a06c40d684b10a52093204ec01b00c608b403ec66d0036018c0d885d706aa0284470407589522ae2011c01103622a5200fc32300ea1c4c0e5401982360522008cac30022008c00d84bb095e14a400c807d003e033c1ff401f8036018c00c8ae90cf202942d688f08023006436484af0976149c25f80190aee01f400883a50746007c00d806313820d5c04e823f131a0924128899d11fa2b4c058409d895e12ec29384c3013a03441ee409d8036018c25f8019095e15dc0088ae911fa027405281cb0c7619ba011c6c9003300640c7807c8033006409e867f08da006609e82e5095e006c00880d9039604f4011814101ae05b400c8367082212ec00f823f015a018c03e852902ca088403b84d30b3215a430b8b330d01036625d801b003e004405684af0301006600d8011003e01f4011801902a203641bc8183155a2c520c1c4bb095e006c294801b0022007c05684af02ca0b0c0c1415182da006c008801f015a12bc0c5819102ca05440c14191803612ec257852a8317006c25d84af032214a40c541918036007c00884bb12c612bc1ca81ca8317004400f80ad0139060e0e5809c830314bc04e416d803e006c51b807d07d208ec2c28011015a12ec257852902ca027416982210d1505461618234827b054409e801b00fa12ec25b84af073a14bc269809d0d6a13bc360413d827a054425d84af0ce20d6c2938a84827b05441d086710d5a04f403e83a1097612bc29380a3083a23e447b84210da1027603184bb003e0524129809d047d0596125826f00c50546008801f015d052e0c4848c829309c44ad8062828f0dec1cb41098dae1f02070c90104b2233a06fc25316260c3a06ec253141a0c3a05fc4d901c1027614b82950971019620d850300c9006e56a801a811714542408146810f24ac179830705e2244a037c43b06120cd200dcb370035015617e808b0601006e00d806f00aa0e5c1ba80dd013901be0ba801b810e006c15f839c803701bc06f801b03421d1200dc0df017e01bc02a833d15860e5c1c381d3003606843b2401b94da11c4333801a81bf01bc02a8799017e01bc02a87b70dde0e5c1ce8a6d08e20e1c23f88a503a61e8405183590325006e4b681830302236400d891a817f015403780bf072e0dc406ec19b03421c0a05fc39706e2027623586ee80df01544088b2515860d84037809d0342066c37b409d81ae04cc1cb833d0336068417183e306b2074c4b681df126101be408806f0eda0674372406f90222c941cb835f00de1614536865708e216742338483090e18cc538847514a6134c05f819d0ed61dc4312809c817f1b74371819703a62412037c6ed033a1dd202ac08700de0e5c02a836d08190156037839d057e0acc1cb835f147a035c21586570822062c02a8391070e275c32982df00c200dc02780b9010a134c06e8569017d02760e9809c817f02fc05181090baa187432d83f108f616bc1f2835910e102fe3a281d30ebe02761fe85ff051d01560378a3d01ae10ac0c58a6d08fe0e7415f8397090a120c2408657140a08d406f805503160e5c04e854b073a0afc0ce8734813b0e7453684850906195c46580dd12d60d4412f84d3057e281411a80df08fe11e4452809d02921c0c05f8800829324140e987ea81bb11e42c440558852037402a40df95b6052c27d815081bb18fc23c80dd12d60d4411c80df08ba117c2c6840f1402167206fc47902da18ac01b86190c5a051206ec59b0b32116c2c38511061a103a02ac4790c5e059c51f882908ea01542c6875a813b0e7415f8a05046a29b424284830c7e11fc23c88a50902195c03984d31196037c06e81490b76099c12f809d06a204ac4b582e9064e00920a4c171033a052206ec25b15fe03720a4ca05073a0afc06f88cb046a18fc23c814907b605942cc862b12d60d4411c862d0322030448281d30e8905261ce82bf140a08d41cb835f08f2289c0b68151105205240a68947106e064639c833b0e7d062e536847f073a0afc23c88a5072e0d7c32b84110906180c4088a3714ca16145958a7108ce18cc2888a5309a6232c1e689dd09ba0524138809f031606443eb81c30fb506460b8819d0e561b6c397418b831608dc0c880bf120a074c0e187e483231f9c0c887ec846f1be437e81c382e61b6a0c5c19d02e2065c0c589050bbe074c3148b450e7d065e060873f0e9206460e9835912ed01563b184790c5e232c02a82ff077611d424781c30b5612cc13841518ec618fc23c8167144e05b409d882902a200944b5823682970c4c56d84fb028a059a06ec4790a8a16642cd8339144d01be037839706ea0ddc309406f8f92052c24a8197102221b424a814b032e053c2398811085e03741bc819100de074c43b8359112225b41c18975041a081c4b4894304ca25da0cbc701072e065c1bd8806832f1fc41ac87e908e60e743ef8a5d03a611fc45280a30327236c133897681bb275c3298037029e)))) (q (q (ReplayFast.packedGroup 6 0x1ec52080190b0a11c4054810514da11fc24184850922296453880090ae215cc1b28197010e0c6c18f805b0b3a0edc348816506a200fc059834d015e06f40848a3b01020f2c0d082e0810f08440108095082e2724190405b8b0a0c6c2ce83b70d2205941a8834d010d0026536848314e22964248847f020a02a403d8a410b0a11c4129800913ea04e402d82eb168603c4183405b88e21614004813914da12444fa8105090629c41298a5908fe02a403d805b02ca03c615489dd01e2122c07e813282730ce42ce41338e6e057c1ad89b681e30aa420280990889016e23885850b3a29b403d8009007e02bc0498a4109220c6c241848516920d444fa8a7101520ce410b850b00b615042148757026603c40af89b282670d6c1ec405b94da124403d8009007e02bc005809314820c6c241848516920d4452c80a90212016c099825507d904ce18181a1010f021c3a34109871a0cdc3104009820a29b42418a71092211c41298a59015201ec520821100420dbc04a83b10cc60024154825913ba253c51083b503ce042426a8227140104260fb822902110416238846681531614238801b0152136c05840a9803628dc00c847100220cd403d80b302c901ee1ba8ac3073a11c423383751482161403d894f1542016c06680cf14da127423f848314e20adc03a857f01520c7c2ce83b70d220db43278165037a043c1ae8617020a1e2a054c36f04b101ee238846706ea04cc03d802114da120c52c82a914e101ee0998a41003213840e1807b05520dc203dca4109c204cc238846706ea00640b2807b0ae20d941b8407b807e04cc0c28a410b0a11c45a68b43059a12d4054818f00f629cc1cd8138831f195c213813114e214cc099818506c2080a099c18f0c8211c42338375148200642c2813309e229741c684850efe0adc03a859d0d2a08d4010831b032104ce4e1847108ce0dd4520856914e20adc03a857f06f21dbc3fa856f04060f9420a813308ca10f4213893b013e0c7c108437994e214cc1b0c19b15420d843d1843f0f490dd623884670cae1614238811b084e1094536848314e216d415b80750b3a1a5411a84ef02910dc64e18a7086df148428d802086db29645388a0110121a9c255802105520962043c72d06b2041200cc1b1035a11c400c8467004100660d881ad08e2021c24e84670031021e23881b1035a003c00e8467010d0bf617e86e8804b013c012436784260a6c16b4363859a098a1b0c0d70f4d0946110859c847716c42ca408b811609420fdc23b0d6e07ea17ec2fd003507ee46388bf03f622d21afc8fb11d607ec46e4357935607ec4bb4355937a1b1446443478166006a128c9bd1316094447d42fd81660bf2198c01b062302cc0a443018166176217ec5430b1d0386070890e85b70cc431882da80ab0bbc02a42599182008212bc1fb0c9506be0d78346846b06c411a424d84ae005a123c247049906ce5828016831706cc2b2818a8273005c09c41dd83ba0c42129c4f50d2508461298258818313f43ae870101821cca0a1c30105fa050c0958ab483fb275430c83e6827b22a41aa813d03fa08444a04355827a22a445681fb114d0d2e112811105ad0d1e0498059004908d62768234866b0b2c19a405189ae01420afc15f074e1d3a181c7790dd10916122830281a30914068401f848a007a058c2450161037612288ec80c7091406e401b8036018a1a2c24509ed09de1228276867b091458c433b848a102219ac2450d490c9e12286d2861f0914587430d848a0d1a184c245101905be122816e860f0dbc03142cd848a0b32085c24502150036122800c85f709144f842f5848a176a03bc24500ed0bce122856c808f091402342eb848a2b42174c2451269026e122809a85cf091450642e5848a2c2a171c24514a10b561228b1085a7091447442d1848a2b32165c24515950b0e1228aba8583091450b42bf848a266a15ec2450fa10ace12282ea85430914323428f848a2872139c245139909c612289ec84df09144f4426d848a0b9a0e7c245039d0986130806284c7098c031425b84b6018a12ec25d00c506f60de8062839309140e441cb848a072a0e3c245038d09ae12282d084cf09141694265848a0b5212fc2c100c50906122824084b309cc031424d84da018a125c2cb00c5092615e8062846708cc03140a98152018a055c0ab00c507160e2806282c300d401e8161119108fe1ab879e84771b3c346423982c6068a11bc5f10d0d07e60fc8aec846b14840c54011802214fa0e2c0110389077e00884fe83a7004432641c38022129a09cc011027101c6008807082af00440ab4129802204a20dcc0110a0d065e0088a86832700443164191802216a20c5c0110989009600880248307058c4d5408b8f5e140c3bd40658036018c1ae8aa1073a0b1c0328353059e14b40c1808b0cad060e1ae85130e62022e08d85d880cb0e741678ac3084a195c04584250cae0e741678ac301ae05b441287b700ca22220c0c999137e05e62a889bc82db006c296839d062a046c00d858f00c5054600d835d00c5052e2ae89ba827b04f446181ed117104f610281ef12e1037e15081e281b7006c29640d98036037c03140d180c605240dc82528177098c1098b0e8163004432f8529097a146c1b140ad878615ea050c4e90295027610d86b2810f02bc0a4407d810e) (q (ReplayFast.packedGroup 6 0x24413c80e307ea108c06389f90b9e26dc2e1802d0a9102a627c82a507aa0bdc2cb8124810f01e44bb84f91332015406b890f004208441b782a5012a1a1413980ab0486006c05880870152268c1c089b0810f01e44bb802107aa035c0ac40799332035c487810f00f2021c4b082bb005600cc46488b7136d021e03c80d7121e266413e80e3010e232408f81f504c2262416e8600810f043c327810880f3043c4cc807903ea07ac46482e512c101e6087807911920b941088119021101e608780d7121e013407180610246047c2c089b7005a01e40c1806680f3043c06b8061023e243c4cc827d0b7e183c03c802106de021c1698343055226c40c4836880f31714305807905de0d044d5410f821e26f2088c1190295043e2ad8998821b07d4025827f0bd9035e08680d7021e05944cc8111022715544df41118556156c4de410d81ae04264dd855f1331035e08a89bb01ae2a8432b8513020903f64dd80fd09ae04162ac89bc81fb14c455083a881af03f44b080d70222232408688f1004e04544dd81e904960b0c17d89bf0e6217e44bb89ab009613ac33b85bf0be20a2c57389b106560d244d240fd81ae043447881151376096c32e83eb136e09c4110873081af043447881151376035c07bc3eb136d03c6005826a81af04340a4811501ad038610589aa81b308344d540d78a6227d2069c1f3135503061de83c3075a26da032c1f5041e25dc18b89bc8017006c0058065060102fe0a08324817301840f480f7068e0b6205ac009003d02c60ab895c804b00d40498024815f045c16c40a9850206243ec40a780820b9a052c4270759022e25684b50a21021e12282d10421016602c8b388103058c17e400f8996003a03ec283015901ee0258a25026d01e601f84d9039d01de013806680e7028c3864071812a0a3a007c3c309d2003c282406f8132024c123405b8bea174c577401f803e1d54550888508e2007c3aa887b00b6109424e405b9586220c1d3841b08c621fc21f83e507660f1a00fc01f03421eaa00fcac311062214238805b0d96007c3fd80710629007e442801f14761fea00fc0e30d962b0c441805b110a04ec3fd847114ba053c18a82df0f0604a4241811308e2199451d831505be1e0c3b1801f00e600dc1ed80d30046166459d838e80b7219402d887b026a15ac3fd80a3083a0b7c26980b910fe0f9421e83f1089a0fec30d405b826a028c16d4055835a06c4010401f88e628bc53d82c913b60c5418e8501066d00763aa80090ea50066120825f0485004614a8148801f0f0c32285c7014a1a3a006c4cb0992271a005c0db164a051c007800d0016116c408801b00120364198826f05d2148c168840f01820382007cb25028e002c22a800d0b22162c22d881100122b0c1ce8397093212744fa823b0902003c110821f07c2289c214840f15b60c4c0a08010801f099c00d400d801611542c8845900360024550839d059e0b1c24e8513114a036c179801c8017002c2548019073a0b1c167817503c2036c55080090a2612ac007800d09c2052408b813d0f91003600c80db073a2a8400482cf0a2605d4561816d001612b44f7801b003e29d4272800d02de158406e401f801612a400c839d058e0b3c0ba81e101b62a840048513003600763e480a706bd00661cb801b001612ac00780db06220e741bb837b01b6002c255800f13de204400d8009068e006413384e1037e087c136819f0c6a185c05a878f045a1e7a008c01100350066216837b096212ac2548811003611cc52e8315090616cc2a3807904ce10041e881bf038205340a281d2801f27bc00d801f165208f2005c00b003a003c0d681b10032006c06d8195029100660b68ac30499002e1ce805b08a2114c22b846f08e611a4005839701b6006400f8149003600241bd837700aa126c059816f09022b4c08b89650c2e0adc3ca857d0285015608d8429067a0af4133853d03ce169c1154019803e05244f78811001216cc5a584830b46126c2bb811b00aa0c8c0cf400b803e0064005401f93de006c16885b906f60cea00cc01b061e0b3c059400b80b611a44f7801b0012002c2d98b4b0b4615dc098801f0442084c0ef400b8012016c23780bf01b6006c03d807708d20ea423989ef01ae01f406d881100360e5c0ba801906f6002c037407d803601dc00482cf058e05d457e81cb0f92010c30b823f03f501ee00d807700b611cc23780db13de002415f80110c2e0b3c045405b81b627bc408801b00122b0c24c849d072e05d4241837b0b660b4403c82f302920064167842503920adc2bb801e80332b0c00d82d101b6052403b839706f6035c0ba88110012004415f800b014e065c06088ce8023059c30b823f0bb9002e561814913ea002421880a7105a10dc0b38617047d00262388585003201ec004800b003628dc0088267066a094430180b10621002e32b858508e2006403d800901520b5c0408a71010e180c0cb813f0b3a142c28e8a410a7214f40c981050316094402d85690822100c005873710be21840518438801701f400589c9015e16dc09940af815e03f417c88ad11aa03c44ac40fd91ce22f44d080f181f2057a057c2f1060a22ac469895311fe03940af407d80fa24aa054c009138616d2043c07b00120b5c2c28471093a187c21440818b0a168c2d281b90b39016e112859c8013) (ReplayFast.packedGroup 6 0x17042e285e50bc2207430280b7136206240d140758086004c00681d10455017e0248289031206340d34043800e04744dd80130209006600989bd001a1b0c4b04013801a258403a88c90026005610289aa8027017c00a84a9000e010c4bb821b03c2035c001800d029212ac0f180130032066413b801b00ea232426b89b711e2258448781a50bd6171c3e0819b089d010e03a88c900be005426a89c1001a258402185e5088e26aa021c0d7121e000c478800d12c201d446481ef0b82010a03ac00700be04744dd801509ae26dc00183eb11e1017e00188f1001a25840a480d7121e023400380e3052e0a444df897700b6232408e89bb00bb1a7c058405b81ae243c001800d0292001c1488977009a0a4c4d88297137e09d44b088f1011a038c016c1ef00b62bb200ac003001a05240038897013a25dc00a81e90496089446489ab005a26fc34b84ed01a2277406580090a1900b606b890f0006159c4784015912e001c04e8977001a258434f8007005a232408e89bb112e02744bb8003001a052406b890f11e2023407180b1002a26fa016c0d7121e225c003809d12ee00344b0800311e207bc01689bf15ca17d42e380438306113a016c00d0006052400ac697001227fa007c04d051a147a006c89700be003426c8691001e25da006c05f001a017400188f10142232401380d7121e01240548937008600b400380e3137a0054007897704262bf40e6832905de26ac03a80c100d501d604685bf0b8a172c30580c503360cfa00ac05f001a005400188f109c626dc1f584251375017e02e800311e20284464802701ae243c02480a9126e010c016808d000e038c13a825f058a031c0e582710b9e13644db85c3137a0f0c035405d814223240548937008600b400188f1000e035c48783f5002a26fc006825f058a072c0e382bf04e2131c26c8319138226ac4db89bd134a058c1cf84e70356158c2278535080d00364df80a11192000c47880d7121e038c0068977001e0a3427184d9136e02b44de400d800e084c00680518d4626f200ac0a9126e010c003889700fa01d41a982b7001e25dc109800d15d614ec26e81cd002a017402f8489063216644ef8473017d003e003800f04960142007c00311e20284464802701ae243c02480a9126e010c016800701c6072c15f81cf044227041778319135626f44d2800f09d213241958563136e076403d85ef077a18f403f89f680fb028446480a9126e010c00188f1000e035c48780e304be0b1414b829b04e2072c4c48977136e136403e89bc814300b406b890f000623c4046800701c604744dd80ab12ee02c44df80bb016a0fd4064898901aa097c14e82e5136202844de40d5800e02ac4bb821f00a1032606482970952277205dc0e301ae243c00188f1011a00b4003811d137602ac4bb80b1137e087c13a8283051226244d8825b05960d141b9826a816b035c48780ab12ee0134016800311e2023400380e3018e173c2e685bd13e6075c25284e9137a136417280c9045e2622058c04d051a1492055c007023a087c00681a90e6102a600180a582fe23c2028c00b005a001c06b890f04d6205412d869c805b000c478802d02fe24da016c007005a232408e89bb03d2000c47880a500a203da052c007005a232408e89bb137a153c4df81a906ad011e1ab89bc805b1b144de81e9001a00a635c8976801b136400388970d6610d416380b48007001c08b80a507de0d5400381171192046c4dd80d7121e0124052800d04c6011c0018029005a24dc4db82bf0632138c4d589c1134a02ec0c180d512ed011e003811b1376045c46480a507de26f41e282630016035c487804901c601ac2df85f1008e09ac13a81a70e620a6c4bb404781c6035c4878007022e2324024811b137602941f789bd078a01ac2df85f1042626ac4bb807b09d2095c19589e5136226944c483490c8500361f789bd078a098c1b1804701ba00344db81e9042600b44d5867712ee172427482b4814b035c4878007022e2324024811b1376258401589ab040a19dc2e085e5088e270405280ab05de181418580a90aca24dc54e837e8157029400389ab022e23244b0802b023626ec06b890f0092081433b85c10bca16fc2f8881d037626f424f821b12ee2b944f289bf0ce62622054c007022e23244d5816300161e4c4d589610c0a0c2c5088936814b029400389ab022e23244b0802b023626ec06b890f0092081433b85bf0b96038c13a80a91312024406380c307ee06244df829d136102a600389ab022e23244b0802b023626ec06b890f0092081433b85bf0be219cc14889bf15ca25da052c00b000e09ac4b080d7121e045c4648049023626ec07180fd0cae2a844db8513078226f41048822813f155c4dd40878aaa266203cc2d504c1001e4cc811300aa225c03c8977010e001c348821709b20a94156816505aa006c0e1801e800f26f4043807912ee266405481650222021c03c89770152035c48789890122266413c80e31192012400382ad1362062406185d10bc208e44d540079332021c03c89770152262446480d7024602ac0b2803f00ea001c05289b6800f2664043807912ee02a44c488c901ae048c05584f90a8e145c208820f121e01240b2809f012209e40718895073e00b41e1806b0b7e17dc2e580070462031c0bb86da8157083c06b890f0092))) (q (q (ReplayFast.packedGroup 6 0x17e40144015800e0d52009c00301c226641f780b904c5001e0f480050006013c01c8085000e00444cc80d9137a0f6c00281e9000e00444cc80d9137a00140018039143e013c0428477079e0f7a008c00b015e098a003c1e9000a000c44b8013002223c4002800703d2000c4dd8039009e02141ab89bd07ae03da009c00303d200e450f804f010a11dc44b899902ca008c0a6801301a625da009c2a3049d001e00181e9000a00e4027808507b626f400380d91331001e0f480050006225c00380118532112c0ee8afa800f00140f48003009e00e404283db008d00164b08007000a00440f480131192013c00a82110292002c14a8042802b07a433086c31379004e104820103de0052008c011042200844cc8055000e000c00b801312ee01640158025035e232401e8161020205a417e402b80b2055405b89e30ca1004e009802f00562322017c0110422266400289610aea284c026402b8022001c108806f0006198a00bc013002208440108005000e258429982a3054e25dc4d880170bde17940d289b70b02060200bc99909d609ec4d54013800e00441088021133225840018017136e00cc00982a312ee042c4648101021a057403889368027258400180070422005c4db803300422664174833d167228e415082c1064e25dc0b088c902020432008c0070056004c0178010802713ac2738012802300c44788005000e25842a689bd0bf225dc4d580110bde179456f81a50d360c2c4db8269126d00464d580070062052404c88f100560044464896100062b9c1458329065626c44d285ab025603e40b1816705f900c60158011119200140038961000600bc026825d0bc6262411b89770bf2143c02c89bd006226ac00d88c90842194c0b187a28063000c1e18abf136d00be005802d80060992015c961002223240158005000e000c13a8299052a25dc0a48aed012617bc2f2804d00b6005e02082c08023002c003804f000a005c4de82250cc200441a540178a661a8a002c00712c226ac00281ff040e07b400ac999002726f42fc8976800b001c00a88c91356005c0278961000600b449b81b3006200143928013135a06ec4e084d1136e0f5c49f803b01061104011814d02d5004e00a88c9000e08744bb809912c224dc4dd85330006178c2f485f10bc20a2c4d882a7012e137c59f8013004a0292009c1870006015c49b812d069205fc17a81a311e2041c12e8998800b258401689370062005446485330e6200840058003000a08942f182d9002500b64d58007002a23240278961000600dc01789bd006a178c01680210016089404282d907ae0df2016c015119200dc0038017009e08740118977024e04ac4d2832b00ba26640ea85ef005a181c251405d80160a541a54035805e26f400a88c9000e26ac4dd89610be2001410e8977051626c415385571332002c1a540058bee17c400380031312008400585f9044a25dc16c8004805f153c4dd402d92c206dc0dd802f021623c200bc04f12c20bbc302830b002e24dc01b812b004600940a44013935625840d28655036a26dc4de869b06160f5c00940159376001c4b080610056027c4cc80150e4a17e44bb89ab0d3219ec26884cf136e270401681b505de18141858a09126d00b6025896100560eac2f54015813e26644dd80070a66000c392801501320a5404d83b9005a23c407d89ab00c2000c3298080805b26ec04f89990e4a00540038295000617e44bb804b12c207bc0158abf136e13441e089ab02c601b42df85c10be2179414581bb13620bbc1598604802b258400385f912ee07bc015898903060a1457685f50b8e012c036841f00cd001e00a8999013e243c00a8999006a23240778961040200ac024800700420254001802d02b6019c2e085e5009a029c02dc9b7135613440dd830b061224da016c90f002a266401a88c901de000c016404d873206944de8581136d00d600a8999013e001c01a8015004202544cc890f12c2000c02d8977009a07ac34185ef0bca01740d28593136d017600a800300c5016e00380150a6619a40c04015800e243c4b08003002a232401a805b04ba26244fe85fb0bce16f42a989bb00ba25dc3348b21137a0f4c4d584cd136e081c01989ca80bb1a7c572405b800e000c0594015800e243c4b08003016609744c48091050e27f42fd85fd0bce174c1cc89bd002a06944db858113760fdc33a405180060d1a016c0811355001e487896111e208440a4800700320144464800b01ca000c0168b4f12ee0a34396402d80920394046827505260a444d8802d12ed014610880190292258400183db044a19ac044861915b2022c005897702b60b8c16b804d051a13ac119829307e626c417689a5065e076c2f9860b135618140f6833e8087000c16b40198a660142009c443126d001e29980070e6100360fe8710800f001c464890f11e226ec075808d0cd601744bb4007921e26ec47880eb011a153c4de800711e203dc4dd40079376135c00a890f112e02c44bb821b05221aca001c0431192016c06b890f0092006400989bd000623c40068961005e02340718121082201d4003801b0732178c2f585cb0b8e01ac2278815077e0f0c0cd80c50a6e1922003c0750086232402d80f1000d01d606b80030086232400c8013137a23c40068961005e052448780e300ea25dc4d58163089e) (ReplayFast.packedGroup 5 0x1c16c81e9001a243c07a80ed050626ec46482e304ca26f44d5829d09d226c44f28189065a17cc308836a801b001c00089bf061a26ec081810b1191001e0028977000e2324006800f883a26ea006c26312c200044df86731312000c006890f001e004417f8593136e1a7c32c401187b60f4c4de81f1136d003e4b081e905ba12844d585e30d360c2c0d28937136e0f4c221400d809e0a7c2018aae800f00044df8003020603b44dd890f053e100c1a64005800226fc00181a91192002c0028367000e03b4487400789f20abc31b8148800b00044df81a90d7e2322000c0011376291c0038003002e00044dd80050442273a003c0011376004447880ff000a0034464801b000e000c043821f0e19003600089bb001a25dc523800504b6004c4c4400d801a003c4cc85f90031003e000809e801b004447880011376001c00285330006243c04683f701d6003c4bb800d1192012423e898904b6291a006c1ad007208540064011800226ec0028263148d000600888c90002266408080150006007200ac001073900460058005000214cc0128011009e000400a81650a6619840c04011800200540028999000600444bb86c702f1004648789890a32001c002853309d600444aa4015800a008413088f1000226642998023121e03a400a802584460602011c001000a00e42998003009e06041118b0280430014000853300230b940c04001800a000c008825b0002232410f80168003002c00280110c1225dc025825b000e000c16c8221135626f40b1802104ea0a5414981f9121e26c42fa80ed00be171c0008066804300b412d40118022262200ac00700061c32009c007000a098c10c808f11e1004600888c9000e001400180130442084c4d5867d12ee058c025828503ae17d42e3801501da03e448788f1012627aa00ac00b000601dc39688f105e60922009c00b000e001400182d904c623c407c870c8023001c0028003043e002c008807311e1001e0f48013002a002c0018007121e001400888f101ce007200ac013000a008400a825b13110056002801303d2001c487801500422324478802701ca01240018091050e27f423e85fb0bfa0fd41fb85c30ba626ec0618429077a066c034402183d2000c00bc00b05b10056001826300a20b62009c9ab000a004c01f8999000e07a42998003112e083410581f3137a23244bb8079086607942798b1b15ee0ac423b8153079e0ccc2304013933207a400281ad0006059400988c9135608340f989bd12ee0ce417280530866079427980df15ee054c09781c4802703844cc400783d2001400388c9002600544cc806502c9005600388c9002a)) (q (ReplayFast.packedGroup 4 0x213c0b8819b084e1ea400583b3081614dc3138aa50c2a219c54e80070a06160c0094015800600343a9853111022a840018011001e001442786d500150046001800d0ea6109400887f9062a1b62008c003001a033c3a9400d800606740d087f90f5211cc561849d1102104421580a3110a295c000886f084205cc2d082b9001d001600180050ea60ebc1c5800c800b000c00887a91542002c00283c9001d0046001800d019a1832002c003000a21bc2d081730022004e5618880801f000c43e400d80062212002c003110a00141c28233069e1124284400180060024561817d0002003c3d4400180060024561817d001a0d642d08173001611cc24e82df008a0e9c008887d0002100c59a89b90a9a26d2008c41307ca10ac1d384930711003e0d0801d019e188a006c0bd00060024437400b8006007c0048878800b0d7400240078006206c0048818800b150c000400381b6054400540018002000c005800500121d52002c00300161d4c000c0051332001c000800d128a243a006c00501e62662000c00f000a266400089bf11e205940748639121d001e08088c8800b002c00280071191001600280f911e1001e003890f000a00044df800d0c7205ec10f8148801b001447880ff1375001e00280e711e1001600089bf0ce6262400289770006) (ReplayFast.packedGroup 1 0x8003003d00060048003001a1d4c00a80050ff2109c0008884800b000c00a84110022003c0068753000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15904 : (runProg 6 (evenMask 217) (s15904,get4 s15904 0) p15904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h14 h16 h38 h56 h62 h64 h78 h92 h94 h102 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s15904 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5297 u63 63),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1001,Z2028,Z3545⟩,⟨⟨Z188,(R (R Z5776 u32 32) u60 60),Z188,Z188⟩,Z1156,(R u109 Z2315 109),Z4088⟩,⟨⟨(R u16 Z370 16),(R Z7078 u54 54),(R u16 Z370 16),(R u16 Z370 16)⟩,Z1316,Z2628,(R Z4781 u60 60)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z7578 u92 92),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,Z1611,(R Z2998 u126 126),Z4954⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5402 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,(R u112 Z2080 112),Z3675⟩,⟨⟨(R u14 Z261 14),Z6736,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1185,(R u49 Z2491 49),Z4370⟩,⟨⟨(R Z401 u80 80),(R Z7217 u92 92),(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1354 u92 92) u94 94),(R u113 Z2720 113),(R Z4803 u32 32)⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z7690 u92 92),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,(R u113 (R u65 Z1714 65) 113),(R u62 (R u45 Z3115 45) 62),(R Z5011 u63 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5480 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1093,Z2195,Z3763⟩,⟨⟨Z320,(R Z6843 u92 92),Z320,Z320⟩,Z1230,(R u113 Z2519 113),(R Z4552 u63 63)⟩,⟨⟨(R Z507 u78 78),(R Z7401 u92 92),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1439 u32 32) u60 60),Z2833,Z4843⟩,⟨⟨Z925,(R (R Z7792 u54 54) u94 94),Z925,Z925⟩,Z1850,Z3352,(R Z5198 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z5611 u32 32),Z141,Z141⟩,Z1127,(R (R u107 Z2241 107) u111 111),Z3878⟩,⟨⟨Z351,(R Z6962 u94 94),Z351,Z351⟩,Z1284,(R u113 Z2557 113),Z4736⟩,⟨⟨Z579,(R (R Z7457 u54 54) u94 94),Z579,Z579⟩,Z1583,(R u56 (R Z2863 u54 54) 56),(R Z4891 u60 60)⟩,⟨Z984,Z1887,Z3472,(R Z5234 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5316,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1005,(R Z2044 u111 111),Z3581⟩,⟨⟨Z192,(R (R Z5815 u60 60) u63 63),Z192,Z192⟩,Z1165,(R u109 Z2324 109),Z4202⟩,⟨⟨Z376,(R Z7103 u54 54),Z376,Z376⟩,Z1320,Z2669,Z4787⟩,⟨⟨(R u16 Z732 16),(R (R Z7601 u54 54) u94 94),(R u16 Z732 16),(R u16 Z732 16)⟩,Z1615,(R u107 Z3035 107),(R Z4965 u63 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5424,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R (R Z2098 u102 102) u120 120),Z3684⟩,⟨⟨Z276,Z6781,Z276,Z276⟩,Z1189,(R u113 Z2506 113),Z4426⟩,⟨⟨(R u65 Z437 65),(R Z7229 u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1360,(R (R Z2782 u120 120) u126 126),(R Z4812 u63 63)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7736 u92 92) u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1778 u102 102),(R u109 Z3150 109),(R (R Z5018 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5498 u63 63),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1097,Z2204,Z3823⟩,⟨⟨Z328,(R (R Z6852 u54 54) u94 94),Z328,Z328⟩,Z1238,(R u49 Z2524 49),(R (R Z4580 u32 32) u60 60)⟩,⟨⟨Z512,(R Z7419 u54 54),Z512,Z512⟩,Z1503,(R Z2837 u120 120),Z4852⟩,⟨Z931,Z1863,Z3359,(R Z5205 u60 60)⟩⟩,⟨⟨⟨Z163,(R Z5695 u60 60),Z163,Z163⟩,(R Z1142 u94 94),(R u112 (R u107 Z2269 107) 112),Z3990⟩,⟨⟨Z356,(R Z6983 u94 94),Z356,Z356⟩,Z1304,(R u49 Z2579 49),(R Z4741 u32 32)⟩,⟨⟨(R Z613 u80 80),(R Z7503 u94 94),(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R Z1596 u32 32) u63 63),Z2946,Z4922⟩,⟨Z989,(R u38 Z1950 38),Z3493,(R Z5255 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5324 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1009,Z2049,Z3610⟩,⟨⟨(R u1 Z206 1),(R Z6366 u94 94),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1175,(R u112 (R u109 Z2356 109) 112),Z4228⟩,⟨⟨Z385,(R Z7142 u94 94),Z385,Z385⟩,Z1324,(R Z2677 u120 120),Z4792⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z7634 u94 94),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1624,(R u107 Z3044 107),(R Z4978 u63 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5461 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1068,(R u109 (R u107 Z2140 107) 109),Z3712⟩,⟨⟨(R Z296 u102 102),Z6788,(R Z296 u102 102),(R Z296 u102 102)⟩,Z1198,(R u113 Z2510 113),(R Z4466 u63 63)⟩,⟨⟨(R u14 Z471 14),(R (R Z7248 u92 92) u94 94),(R u14 Z471 14),(R u14 Z471 14)⟩,Z1397,(R (R (R Z2786 u102 102) u120 120) u126 126),Z4820⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7772 u54 54) u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1782 u102 102),Z3255,Z5036⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5558 u63 63),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1103,(R u107 Z2226 107),Z3854⟩,⟨⟨Z336,(R Z6908 u94 94),Z336,Z336⟩,(R Z1249 u120 120),(R u49 Z2532 49),(R Z4620 u63 63)⟩,⟨⟨(R u107 Z547 107),(R Z7435 u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1517 u94 94),(R u56 Z2847 56),(R Z4862 u32 32)⟩,⟨Z936,Z1875,Z3386,(R Z5212 u32 32)⟩⟩,⟨⟨⟨Z175,(R Z5737 u63 63),Z175,Z175⟩,(R Z1146 u94 94),(R u112 (R u107 Z2274 107) 112),(R Z4012 u32 32)⟩,⟨⟨Z360,(R (R Z7005 u54 54) u94 94),Z360,Z360⟩,Z1308,(R u113 Z2604 113),Z4768⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z7527 u54 54) u92 92),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1601,Z2976,Z4930⟩,⟨Z993,(R (R (R u38 Z1967 38) u46 46) u54 54),Z3501,(R Z5265 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5379 u32 32) u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,(R u56 Z2055 56),Z3654⟩,⟨⟨(R u65 Z232 65),(R Z6589 u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1180,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z4288⟩,⟨⟨Z392,Z7200,Z392,Z392⟩,Z1341,(R u49 Z2694 49),Z4799⟩,⟨⟨(R Z776 u111 111),(R (R Z7656 u54 54) u94 94),(R Z776 u111 111),(R Z776 u111 111)⟩,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R Z3100 u92 92) u128 128),(R Z5001 u63 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5467 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1077,(R Z2176 u46 46),Z3738⟩,⟨⟨Z300,(R Z6802 u54 54),Z300,Z300⟩,(R u56 Z1220 56),(R u113 Z2515 113),Z4528⟩,⟨⟨Z489,(R Z7263 u94 94),Z489,Z489⟩,(R Z1411 u92 92),Z2827,Z4831⟩,⟨⟨Z906,(R Z7779 u94 94),Z906,Z906⟩,(R u107 Z1828 107),(R (R Z3262 u111 111) u128 128),Z5193⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5576 u63 63),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1112,(R u107 Z2233 107),Z3873⟩,⟨⟨Z346,(R Z6949 u92 92),Z346,Z346⟩,(R Z1253 u120 120),(R u113 Z2552 113),(R Z4692 u63 63)⟩,⟨⟨(R u107 Z557 107),(R Z7446 u92 92),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u62 (R u14 Z1529 14) 62),(R u64 (R u56 Z2857 56) 64),(R Z4873 u60 60)⟩,⟨Z960,Z1880,Z3456,(R Z5225 u32 32)⟩⟩,⟨⟨⟨Z184,(R (R Z5758 u32 32) u60 60),Z184,Z184⟩,Z1151,(R u107 Z2278 107),(R Z4040 u60 60)⟩,⟨⟨(R u16 Z364 16),(R Z7023 u54 54),(R u16 Z364 16),(R u16 Z364 16)⟩,Z1312,(R u113 Z2614 113),Z4773⟩,⟨⟨(R u109 Z657 109),(R Z7537 u94 94),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1606,(R Z2994 u126 126),Z4937⟩,⟨Z997,Z2017,Z3519,(R (R Z5274 u32 32) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5300 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1002,Z2032,Z3547⟩,⟨⟨Z189,(R (R Z5778 u32 32) u63 63),Z189,Z189⟩,Z1160,(R u109 Z2316 109),Z4096⟩,⟨⟨(R u16 Z371 16),(R Z7086 u94 94),(R u16 Z371 16),(R u16 Z371 16)⟩,Z1317,(R u56 Z2647 56),(R Z4783 u63 63)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z7579 u94 94),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,Z1612,(R u107 Z3028 107),(R Z4956 u32 32)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5405 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,Z2082,Z3680⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R Z6739 u94 94),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,Z1186,(R u49 Z2492 49),Z4396⟩,⟨⟨(R Z404 u80 80),Z7225,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1355 u92 92) u94 94),(R u113 Z2725 113),Z4806⟩,⟨⟨(R (R (R u16 Z802 16) u32 32) u48 48),(R Z7695 u92 92),(R (R (R u16 Z802 16) u32 32) u48 48),(R (R (R u16 Z802 16) u32 32) u48 48)⟩,(R u113 (R u65 Z1720 65) 113),(R u109 Z3143 109),(R Z5012 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5491 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1094,Z2201,Z3765⟩,⟨⟨Z321,(R (R Z6844 u54 54) u92 92),Z321,Z321⟩,Z1232,(R u113 Z2520 113),(R Z4556 u32 32)⟩,⟨⟨(R Z508 u78 78),(R Z7402 u94 94),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1466,(R Z2834 u120 120),(R Z4846 u60 60)⟩,⟨⟨Z926,(R Z7823 u54 54),Z926,Z926⟩,Z1853,Z3353,Z5199⟩⟩,⟨⟨⟨Z159,(R (R Z5614 u32 32) u60 60),Z159,Z159⟩,Z1133,(R u43 Z2244 43),Z3881⟩,⟨⟨Z353,(R Z6967 u54 54),Z353,Z353⟩,Z1292,(R u113 Z2558 113),Z4737⟩,⟨⟨(R u16 Z582 16),(R Z7459 u94 94),(R u16 Z582 16),(R u16 Z582 16)⟩,Z1584,(R u49 Z2902 49),(R Z4893 u63 63)⟩,⟨Z985,Z1888,Z3488,(R Z5244 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5317 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1006,(R Z2046 u111 111),Z3585⟩,⟨⟨Z193,(R Z5840 u60 60),Z193,Z193⟩,Z1166,(R u109 Z2325 109),Z4212⟩,⟨⟨Z380,(R Z7109 u94 94),Z380,Z380⟩,Z1321,Z2674,Z4788⟩,⟨⟨Z750,(R Z7623 u54 54),Z750,Z750⟩,Z1618,(R u107 Z3037 107),(R Z4969 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5428 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),(R u45 (R u43 Z2103 43) 45),Z3688⟩,⟨⟨Z285,Z6782,Z285,Z285⟩,Z1190,(R u113 Z2507 113),(R Z4430 u32 32)⟩,⟨⟨(R u65 Z440 65),(R Z7238 u92 92),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1362,(R (R Z2783 u102 102) u120 120),Z4815⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z7737 u54 54) u92 92) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1779 u102 102),(R u109 Z3151 109),(R (R Z5020 u32 32) u63 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5507 u60 60) u63 63),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1098,Z2205,Z3829⟩,⟨⟨Z330,Z6889,Z330,Z330⟩,Z1239,(R u49 Z2525 49),(R (R Z4586 u32 32) u63 63)⟩,⟨⟨(R u43 Z531 43),Z7429,(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z1513 u94 94),(R Z2838 u120 120),Z4853⟩,⟨Z932,Z1866,Z3382,(R Z5207 u63 63)⟩⟩,⟨⟨⟨Z164,(R Z5697 u63 63),Z164,Z164⟩,(R Z1143 u94 94),(R u107 Z2271 107),Z3992⟩,⟨⟨Z357,(R (R Z6997 u54 54) u92 92),Z357,Z357⟩,Z1305,(R u49 Z2588 49),Z4745⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z7512 u92 92),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R (R Z1597 u32 32) u63 63),(R u62 Z2965 62),Z4923⟩,⟨Z990,(R u38 Z1956 38),Z3495,(R Z5257 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5326 u63 63),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1016,(R u38 Z2050 38),Z3613⟩,⟨⟨(R u65 Z221 65),(R Z6477 u54 54),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1176,(R u45 (R u43 Z2393 43) 45),Z4232⟩,⟨⟨Z386,Z7191,Z386,Z386⟩,Z1325,(R Z2679 u120 120),Z4793⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z7643 u92 92) u94 94),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R (R (R Z1672 u80 80) u92 92) u94 94),(R u107 Z3045 107),(R Z4981 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5463 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1070,(R u109 (R u107 Z2141 107) 109),Z3713⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z6794,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,Z1201,(R u113 Z2511 113),(R Z4476 u32 32)⟩,⟨⟨(R u14 Z472 14),(R (R Z7253 u54 54) u92 92),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1404,Z2787,(R Z4823 u60 60)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7776 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z1789 43),(R (R Z3258 u111 111) u128 128),(R Z5044 u60 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5569 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1106,(R u107 Z2228 107),Z3861⟩,⟨⟨Z340,Z6935,Z340,Z340⟩,(R Z1250 u120 120),(R u113 Z2549 113),(R Z4664 u60 60)⟩,⟨⟨(R u107 Z548 107),Z7437,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u14 Z1525 14),(R u64 (R u56 Z2848 56) 64),(R (R Z4865 u32 32) u60 60)⟩,⟨Z941,Z1876,Z3388,(R Z5219 u60 60)⟩⟩,⟨⟨⟨Z176,(R Z5740 u60 60),Z176,Z176⟩,(R Z1147 u94 94),(R u112 (R u107 Z2275 107) 112),Z4024⟩,⟨⟨(R u16 Z361 16),(R Z7006 u94 94),(R u16 Z361 16),(R u16 Z361 16)⟩,Z1309,(R u113 Z2605 113),Z4769⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z7532 u94 94),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,Z1602,Z2987,Z4931⟩,⟨Z994,(R (R (R u38 Z1969 38) u46 46) u54 54),Z3503,(R Z5268 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5381 u32 32) u63 63),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1022,(R u56 (R u38 Z2061 38) 56),Z3671⟩,⟨⟨(R u65 Z239 65),Z6713,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1181,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R Z4304 u60 60)⟩,⟨⟨Z395,(R Z7205 u92 92),Z395,Z395⟩,Z1342,(R u113 Z2708 113),Z4800⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z7669 u54 54),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,(R (R (R Z1676 u80 80) u92 92) u128 128),(R (R Z3101 u92 92) u128 128),(R Z5002 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5470 u32 32) u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1089,(R Z2177 u46 46),Z3739⟩,⟨⟨Z308,(R Z6820 u94 94),Z308,Z308⟩,(R Z1222 u32 32),(R u113 Z2516 113),Z4530⟩,⟨⟨Z499,(R Z7279 u54 54),Z499,Z499⟩,Z1415,Z2828,Z4832⟩,⟨⟨Z907,(R (R Z7783 u54 54) u94 94),Z907,Z907⟩,Z1833,Z3317,Z5194⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5585 u60 60) u63 63),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1122,(R u107 Z2238 107),Z3874⟩,⟨⟨Z347,(R Z6950 u94 94),Z347,Z347⟩,Z1255,(R u113 Z2553 113),(R (R Z4728 u60 60) u63 63)⟩,⟨⟨Z565,(R Z7448 u92 92),Z565,Z565⟩,(R u62 (R u14 Z1538 14) 62),(R u64 (R u56 Z2858 56) 64),Z4883⟩,⟨Z962,Z1882,Z3458,Z5228⟩⟩,⟨⟨⟨Z185,(R (R Z5760 u32 32) u63 63),Z185,Z185⟩,Z1153,(R u45 Z2309 45),(R Z4048 u63 63)⟩,⟨⟨Z366,(R Z7027 u54 54),Z366,Z366⟩,Z1313,(R u113 Z2616 113),(R Z4774 u32 32)⟩,⟨⟨(R u109 Z659 109),(R Z7542 u54 54),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1607,(R Z2995 u126 126),(R Z4949 u60 60)⟩,⟨Z998,Z2018,Z3521,(R (R Z5276 u32 32) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5302 u63 63),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1003,Z2041,Z3553⟩,⟨⟨Z190,(R (R (R Z5787 u32 32) u60 60) u63 63),Z190,Z190⟩,Z1161,(R u109 Z2317 109),(R Z4112 u60 60)⟩,⟨⟨Z372,(R Z7091 u54 54),Z372,Z372⟩,Z1318,(R Z2652 u60 60),Z4785⟩,⟨⟨(R (R u14 Z696 14) u46 46),Z7586,(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,Z1613,(R u107 Z3031 107),Z4959⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5416 u60 60) u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1034,(R u112 Z2084 112),Z3682⟩,⟨⟨(R u38 Z263 38),(R Z6760 u54 54),(R u38 Z263 38),(R u38 Z263 38)⟩,Z1187,(R u49 Z2495 49),(R Z4418 u63 63)⟩,⟨⟨(R Z405 u80 80),Z7227,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1356 u92 92) u94 94),(R u113 Z2726 113),Z4807⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7701 u54 54) u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u113 (R u65 Z1723 65) 113),(R u109 Z3145 109),(R Z5014 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5493 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1095,Z2202,Z3799⟩,⟨⟨Z322,(R Z6850 u94 94),Z322,Z322⟩,Z1233,(R u113 Z2521 113),(R Z4564 u32 32)⟩,⟨⟨(R Z510 u78 78),Z7406,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1477,(R Z2835 u120 120),(R Z4848 u63 63)⟩,⟨⟨Z927,(R Z7827 u54 54),Z927,Z927⟩,Z1856,Z3355,Z5201⟩⟩,⟨⟨⟨Z161,(R (R Z5616 u32 32) u63 63),Z161,Z161⟩,Z1134,(R u43 Z2246 43),Z3976⟩,⟨⟨Z354,(R Z6978 u54 54),Z354,Z354⟩,Z1301,Z2574,Z4739⟩,⟨⟨Z593,(R Z7484 u54 54),Z593,Z593⟩,Z1586,(R u113 Z2928 113),(R (R Z4902 u60 60) u63 63)⟩,⟨Z986,(R u45 (R u38 Z1892 38) 45),Z3489,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5318,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1007,(R Z2047 u111 111),Z3589⟩,⟨⟨(R u1 Z195 1),(R Z5842 u63 63),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1167,(R u109 Z2326 109),(R Z4216 u32 32)⟩,⟨⟨Z382,(R Z7139 u94 94),Z382,Z382⟩,Z1322,(R Z2675 u120 120),(R Z4789 u32 32)⟩,⟨⟨Z764,(R Z7628 u54 54),Z764,Z764⟩,Z1619,(R u107 Z3041 107),Z4973⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5430 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1044,(R u109 (R u107 Z2129 107) 109),Z3708⟩,⟨⟨(R Z294 u78 78),(R Z6783 u92 92),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1192,(R u113 Z2508 113),(R Z4432 u32 32)⟩,⟨⟨Z455,(R Z7239 u94 94),Z455,Z455⟩,Z1365,(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z4816 u32 32)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7739 u92 92) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1780 u102 102),(R u64 (R u62 Z3171 62) 64),Z5023⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5541 u63 63),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1100,(R u43 Z2212 43),Z3830⟩,⟨⟨Z334,(R Z6892 u94 94),Z334,Z334⟩,Z1241,(R u49 Z2526 49),(R (R Z4588 u32 32) u63 63)⟩,⟨⟨(R u107 Z542 107),(R Z7430 u54 54),(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1514 u94 94),(R u64 (R u56 Z2845 56) 64),(R Z4856 u60 60)⟩,⟨Z933,Z1869,Z3384,Z5208⟩⟩,⟨⟨⟨Z165,(R (R Z5706 u60 60) u63 63),Z165,Z165⟩,Z1144,(R u107 Z2272 107),Z3998⟩,⟨⟨(R u16 Z358 16),(R Z7001 u94 94),(R u16 Z358 16),(R u16 Z358 16)⟩,Z1306,(R u113 Z2602 113),(R Z4748 u60 60)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z7522 u92 92) u94 94),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1599,(R Z2970 u60 60),Z4925⟩,⟨Z991,(R (R (R u38 Z1964 38) u46 46) u54 54),Z3498,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5330 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,(R u56 (R u38 Z2052 38) 56),Z3620⟩,⟨⟨(R u65 Z226 65),(R (R Z6585 u54 54) u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1177,(R u45 (R u43 Z2395 43) 45),(R Z4244 u60 60)⟩,⟨⟨Z389,(R Z7192 u92 92),Z389,Z389⟩,Z1326,(R Z2680 u120 120),(R Z4796 u60 60)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7654 u94 94),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R (R (R Z1673 u92 92) u94 94) u128 128),Z3047,(R Z4988 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5464 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1072,Z2155,Z3733⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z6797 u94 94),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R u56 Z1208 56),(R u113 Z2512 113),Z4488⟩,⟨⟨(R u14 Z478 14),(R Z7255 u92 92),(R u14 Z478 14),(R u14 Z478 14)⟩,(R Z1409 u92 92),(R u56 Z2790 56),(R Z4825 u63 63)⟩,⟨⟨Z904,(R Z7777 u94 94),Z904,Z904⟩,(R u107 Z1815 107),(R (R Z3260 u111 111) u128 128),(R Z5046 u63 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5571 u63 63),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1107,(R u107 Z2229 107),Z3866⟩,⟨⟨Z341,(R Z6936 u92 92),Z341,Z341⟩,(R Z1251 u120 120),(R u113 Z2550 113),(R Z4672 u63 63)⟩,⟨⟨(R u107 Z551 107),Z7442,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u14 Z1527 14),(R u64 (R u56 Z2849 56) 64),(R (R Z4867 u32 32) u63 63)⟩,⟨Z958,Z1877,Z3393,(R Z5221 u63 63)⟩⟩,⟨⟨⟨Z178,(R Z5742 u63 63),Z178,Z178⟩,Z1148,(R u107 Z2276 107),Z4026⟩,⟨⟨(R u16 Z362 16),(R Z7007 u94 94),(R u16 Z362 16),(R u16 Z362 16)⟩,Z1310,(R u113 Z2612 113),Z4770⟩,⟨⟨(R u45 Z634 45),(R Z7534 u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1604,Z2988,(R Z4934 u60 60)⟩,⟨Z995,Z1996,Z3505,(R Z5270 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5387 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1025,(R u56 (R u38 Z2065 38) 56),Z3672⟩,⟨⟨Z244,Z6719,Z244,Z244⟩,Z1183,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R Z4366 u63 63)⟩,⟨⟨Z398,(R Z7206 u94 94),Z398,Z398⟩,Z1343,(R u113 Z2712 113),Z4801⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z7683 u54 54),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128),(R (R Z3103 u92 92) u128 128),Z5006⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5472 u32 32) u63 63),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1090,(R Z2178 u46 46),Z3741⟩,⟨⟨Z309,(R Z6829 u92 92),Z309,Z309⟩,Z1228,(R u113 Z2517 113),Z4532⟩,⟨⟨Z501,(R Z7283 u54 54),Z501,Z501⟩,Z1421,Z2830,(R Z4835 u60 60)⟩,⟨⟨Z920,(R (R Z7787 u54 54) u94 94),Z920,Z920⟩,Z1837,Z3322,Z5195⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5598 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1124,(R u107 Z2239 107),Z3875⟩,⟨⟨Z349,(R Z6955 u54 54),Z349,Z349⟩,Z1278,(R u113 Z2555 113),Z4734⟩,⟨⟨(R u16 Z576 16),(R (R Z7449 u54 54) u92 92),(R u16 Z576 16),(R u16 Z576 16)⟩,(R u62 (R u14 Z1539 14) 62),(R u56 Z2859 56),(R Z4886 u60 60)⟩,⟨Z971,Z1884,Z3462,Z5229⟩⟩,⟨⟨⟨Z186,(R (R Z5771 u32 32) u60 60),Z186,Z186⟩,Z1154,(R (R u45 Z2312 45) u46 46),Z4056⟩,⟨⟨(R u16 Z367 16),(R Z7032 u54 54),(R u16 Z367 16),(R u16 Z367 16)⟩,Z1314,(R u113 Z2617 113),Z4777⟩,⟨⟨(R u109 Z660 109),(R Z7569 u94 94),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1608,Z2996,(R Z4951 u63 63)⟩,⟨Z999,Z2020,Z3524,Z5292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5311 u60 60) u63 63),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1004,(R Z2043 u111 111),Z3555⟩,⟨⟨Z191,(R Z5806 u63 63),Z191,Z191⟩,Z1164,(R u109 Z2323 109),(R Z4120 u63 63)⟩,⟨⟨(R u16 Z373 16),(R Z7098 u94 94),(R u16 Z373 16),(R u16 Z373 16)⟩,Z1319,Z2663,Z4786⟩,⟨⟨Z724,(R Z7595 u92 92),Z724,Z724⟩,Z1614,(R u107 Z3033 107),(R Z4963 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5420,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1036 u92 92),(R u112 Z2093 112),Z3683⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z6779,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,Z1188,(R u49 Z2505 49),(R Z4420 u63 63)⟩,⟨⟨Z406,(R Z7228 u92 92),Z406,Z406⟩,(R (R Z1359 u92 92) u94 94),(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z4810 u60 60)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7703 u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u38 Z1742 38),(R u109 Z3147 109),(R Z5015 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5496 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1096,Z2203,Z3800⟩,⟨⟨Z323,(R Z6851 u94 94),Z323,Z323⟩,Z1235,Z2522,(R Z4568 u32 32)⟩,⟨⟨(R Z511 u78 78),Z7412,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1489,(R Z2836 u120 120),(R Z4849 u32 32)⟩,⟨⟨Z930,(R Z7828 u54 54),Z930,Z930⟩,Z1858,Z3357,Z5202⟩⟩,⟨⟨⟨Z162,(R (R Z5669 u32 32) u60 60),Z162,Z162⟩,Z1137,(R u43 Z2251 43),Z3984⟩,⟨⟨(R u16 Z355 16),(R Z6982 u92 92),(R u16 Z355 16),(R u16 Z355 16)⟩,Z1302,(R u49 Z2576 49),Z4740⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z7492 u94 94),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1589,Z2942,Z4921⟩,⟨Z988,(R u109 Z1931 109),Z3491,Z5251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5321,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1008,(R Z2048 u111 111),Z3606⟩,⟨⟨(R u1 Z200 1),(R (R Z5861 u60 60) u63 63),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1173,(R u109 Z2327 109),Z4220⟩,⟨⟨Z383,(R (R Z7141 u54 54) u94 94),Z383,Z383⟩,Z1323,(R Z2676 u120 120),Z4790⟩,⟨⟨Z767,(R Z7633 u92 92),Z767,Z767⟩,Z1620,(R u107 Z3042 107),(R Z4976 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5451 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1065,(R u109 (R u107 Z2139 107) 109),Z3710⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z6784 u94 94),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,Z1193,(R u113 Z2509 113),(R Z4458 u60 60)⟩,⟨⟨Z459,Z7246,Z459,Z459⟩,Z1371,(R (R Z2785 u102 102) u126 126),Z4819⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7764 u54 54) u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1781,(R u62 (R (R Z3183 u46 46) u54 54) 62),(R Z5026 u60 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5548 u32 32) u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1101,(R u43 Z2216 43),Z3843⟩,⟨⟨Z335,(R Z6897 u54 54),Z335,Z335⟩,Z1244,(R u49 Z2531 49),(R Z4612 u60 60)⟩,⟨⟨(R u107 Z545 107),(R Z7434 u92 92),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1516 u94 94),(R u56 Z2846 56),(R Z4859 u32 32)⟩,⟨Z934,Z1873,Z3385,Z5211⟩⟩,⟨⟨⟨Z172,(R (R Z5714 u32 32) u60 60),Z172,Z172⟩,(R Z1145 u94 94),(R u112 (R u107 Z2273 107) 112),Z4008⟩,⟨⟨Z359,(R Z7002 u94 94),Z359,Z359⟩,Z1307,(R u113 Z2603 113),(R Z4750 u63 63)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z7526 u92 92),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1600,Z2975,(R Z4927 u32 32)⟩,⟨Z992,(R (R u38 Z1965 38) u46 46),Z3500,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5372 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,(R u38 Z2053 38),Z3653⟩,⟨⟨(R u65 Z231 65),(R (R Z6586 u54 54) u94 94),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1178,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R Z4252 u63 63)⟩,⟨⟨Z391,(R Z7193 u94 94),Z391,Z391⟩,Z1327,Z2681,(R Z4798 u63 63)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7655 u94 94),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R (R (R (R Z1674 u80 80) u92 92) u94 94) u128 128),(R Z3099 u128 128),Z4996⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5466 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,Z2175,Z3735⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z6801,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,(R u56 Z1211 56),(R u113 Z2513 113),(R Z4516 u32 32)⟩,⟨⟨Z488,(R (R Z7261 u54 54) u94 94),Z488,Z488⟩,(R Z1410 u92 92),(R u56 Z2797 56),(R Z4828 u32 32)⟩,⟨⟨Z905,(R (R Z7778 u54 54) u94 94),Z905,Z905⟩,(R u107 Z1818 107),(R (R Z3261 u111 111) u128 128),(R (R Z5055 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5574 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1109,(R u107 Z2230 107),Z3868⟩,⟨⟨Z343,(R Z6942 u54 54),Z343,Z343⟩,(R Z1252 u120 120),(R u113 Z2551 113),(R Z4684 u60 60)⟩,⟨⟨(R u107 Z556 107),(R (R Z7444 u92 92) u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u62 Z1528 62),(R u56 Z2850 56),Z4869⟩,⟨Z959,Z1879,Z3452,Z5224⟩⟩,⟨⟨⟨Z181,(R (R Z5751 u60 60) u63 63),Z181,Z181⟩,Z1149,(R u107 Z2277 107),Z4028⟩,⟨⟨Z363,(R Z7018 u54 54),Z363,Z363⟩,Z1311,(R u113 Z2613 113),Z4772⟩,⟨⟨(R u45 Z637 45),(R (R Z7535 u54 54) u94 94),(R u45 Z637 45),(R u45 Z637 45)⟩,Z1605,(R Z2993 u126 126),(R Z4936 u63 63)⟩,⟨Z996,Z2006,Z3517,(R Z5271 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5400 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1027,(R u56 Z2068 56),Z3674⟩,⟨⟨Z247,(R Z6722 u94 94),Z247,Z247⟩,Z1184,(R u49 Z2490 49),(R Z4368 u63 63)⟩,⟨⟨(R Z400 u80 80),Z7216,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1353,(R u113 Z2714 113),Z4802⟩,⟨⟨(R u16 Z782 16),(R (R Z7688 u92 92) u94 94),(R u16 Z782 16),(R u16 Z782 16)⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z3104 u92 92) u128 128),(R Z5009 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5478 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1091,(R Z2180 u46 46),Z3756⟩,⟨⟨Z310,(R (R Z6839 u92 92) u94 94),Z310,Z310⟩,Z1229,(R u113 Z2518 113),(R Z4544 u60 60)⟩,⟨⟨(R Z506 u78 78),Z7399,(R Z506 u78 78),(R Z506 u78 78)⟩,(R Z1437 u60 60),Z2831,Z4842⟩,⟨⟨Z924,(R (R Z7791 u54 54) u94 94),Z924,Z924⟩,Z1847,Z3351,Z5197⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5608 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1125,(R u107 Z2240 107),Z3877⟩,⟨⟨Z350,Z6960,Z350,Z350⟩,Z1281,(R u113 Z2556 113),Z4735⟩,⟨⟨(R u16 Z577 16),(R Z7451 u92 92),(R u16 Z577 16),(R u16 Z577 16)⟩,Z1572,(R u64 (R u56 Z2860 56) 64),(R Z4888 u63 63)⟩,⟨Z983,Z1885,Z3464,(R Z5232 u60 60)⟩⟩,⟨⟨⟨Z187,(R (R Z5773 u32 32) u63 63),Z187,Z187⟩,Z1155,(R u109 Z2314 109),(R Z4084 u32 32)⟩,⟨⟨(R u16 Z368 16),Z7071,(R u16 Z368 16),(R u16 Z368 16)⟩,Z1315,Z2626,Z4778⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z7574 u54 54),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,Z1610,(R Z2997 u126 126),Z4952⟩,⟨Z1000,Z2021,Z3543,(R Z5295 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15904 ok15904)
