import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s38773 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662515) (lf 122606553235492) (lf 57349)) (node (lf 10671579275) (lf 89619861700624) (lf 7674611224670521081870) (lf 10671579275)) (node (lf 93696104730989123407757334) (lf 1008885489824694288) (lf 7674701316454277955634) (lf 93696104730989123407757334)) (node (lf 679955) (lf 116556688949292) (lf 679955) (lf 679955))) (node (node (lf 40134926082057) (lf 8523817025) (lf 7010393326728413020168) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 10939269164) (lf 747687708834709540) (lf 6715398561535624495238)) (node (lf 69823350956079) (lf 83571339952152) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711885001) (lf 116553870213178) (lf 16711885001) (lf 16711885001))) (node (node (lf 96216999387275) (lf 3309867) (lf 8781478916191355863048) (lf 96216999387275)) (node (lf 128654538793122) (lf 954873085252239432) (lf 6272640672762163413028) (lf 128654538793122)) (node (lf 57729796874249) (lf 918821190502973470) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 954873080621727816) (lf 1597603) (lf 1597603))) (node (node (lf 46730922074131) (lf 3408215) (lf 9002758782482003574796) (lf 46730922074131)) (node (lf 35737416622125) (lf 756683905188560912) (lf 8560145025396877279270) (lf 35737416622125)) (node (lf 100949364644899552838074382) (lf 7822338313941447966760) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1925227) (lf 1004399483322499084) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1597579) (lf 16443547861) (lf 1098994318964588586) (lf 1597579)) (node (lf 105014166282383) (lf 1116971880478695440) (lf 1071944682177413140) (lf 105014166282383)) (node (lf 7010591510958326464662) (lf 756688304577249304) (lf 936849884811231288) (lf 7010591510958326464662)) (node (lf 972894631594852500) (lf 954858784151830574) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 110511187370117) (lf 3326211) (lf 9002677715489687502856) (lf 110511187370117)) (node (lf 31339370061861) (lf 95668450885678) (lf 855775199403425830) (lf 31339370061861)) (node (lf 12819218590) (lf 8855364980474223640600) (lf 12819218590) (lf 12819218590)) (node (lf 1827019) (lf 1008922871206674490) (lf 1827019) (lf 1827019))) (node (node (lf 1187857) (lf 3359031) (lf 6272532573176966791180) (lf 1187857)) (node (lf 11068532859376786243596) (lf 1080977173353726030) (lf 9002776810074652622884) (lf 11068532859376786243596)) (node (lf 119311039013001) (lf 9150503881753393463326) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 9150593979034708475980) (lf 16443547845) (lf 16443547845))) (node (node (lf 3691192343) (lf 3514795) (lf 8560081960708442816524) (lf 3691192343)) (node (lf 91882494649641645491191848) (lf 79173293277200) (lf 7010591503803715354666) (lf 91882494649641645491191848)) (node (lf 62127843434573) (lf 927837185984806956) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 122606285127700) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 10000343173) (lf 2039929) (lf 1004403883919212594) (lf 10000343173)) (node (lf 1008894837821472912) (lf 1080947480969371672) (lf 765693307761541140) (lf 1008894837821472912)) (node (lf 8120705081) (lf 1080947480969183256) (lf 1098982770468552766) (lf 8120705081)) (node (lf 1827033) (lf 954863182198292534) (lf 1827033) (lf 1827033))) (node (node (lf 10403029131) (lf 3326223) (lf 6567779555349635563528) (lf 10403029131)) (node (lf 97318121824393) (lf 100066497904694) (lf 882802294725836848) (lf 97318121824393)) (node (lf 97926681115941660810297348) (lf 7379454321087469649950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778271) (lf 927853678659469376) (lf 778271) (lf 778271))) (node (node (lf 97316511015053) (lf 3506497) (lf 666609717912698892) (lf 97316511015053)) (node (lf 61026049777679) (lf 123153758814275) (lf 7674674287159932289060) (lf 61026049777679)) (node (lf 13893197963) (lf 92363272060968) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 9150666041026793046100) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330573011789929414664) (lf 3244397) (lf 8560145011103226118156) (lf 10330573011789929414664)) (node (lf 3959840787) (lf 900799095143661584) (lf 1071950177185398826) (lf 3959840787)) (node (lf 62127843385361) (lf 131948912001068) (lf 62127843385361) (lf 62127843385361)) (node (lf 1076488969238724782) (lf 116009618112550) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 9597689991) (lf 1121530463204868280) (lf 950373883738456132) (lf 9597689991)) (node (lf 92370051022980) (lf 1008893184392585246) (lf 7010591491709087449108) (lf 92370051022980)) (node (lf 136351858360472) (lf 819738703521300504) (lf 136351858360472) (lf 136351858360472)) (node (lf 5973385289) (lf 8265060179407863906358) (lf 5973385289) (lf 5973385289))) (node (node (lf 9731940485) (lf 3440927) (lf 7674611221371986198536) (lf 9731940485)) (node (lf 8560081976655523119240) (lf 113260637044800) (lf 101165808058424) (lf 8560081976655523119240)) (node (lf 5302198343) (lf 783713200473751582) (lf 5302198343) (lf 5302198343)) (node (lf 942183) (lf 1117015860944044096) (lf 942183) (lf 942183))) (node (node (lf 6493974569610265067656) (lf 3457357) (lf 6493992581253686394892) (lf 6493974569610265067656)) (node (lf 131403384971431) (lf 7822104113566684741648) (lf 1071946878650515492) (lf 131403384971431)) (node (lf 114912724082885) (lf 900812289283145768) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915977) (lf 950357387037261832) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 119309428007049) (lf 3449251) (lf 720657313769357326) (lf 119309428007049)) (node (lf 7852204069) (lf 7822338300747308433424) (lf 7231979457584931782704) (lf 7852204069)) (node (lf 114912724066449) (lf 1117002666804314156) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584161841) (lf 134155385176180) (lf 7584161841) (lf 7584161841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2007157) (lf 1004399485067329574) (lf 77978150488493595035746308)) (node (lf 10805747853) (lf 107212047859728) (lf 936826795067047950) (lf 10805747853)) (node (lf 135802102669491) (lf 711652306961285144) (lf 8560172053591711318066) (lf 135802102669491)) (node (lf 1728659) (lf 1117024657037197356) (lf 1728659) (lf 1728659))) (node (node (lf 79791760605869319544422404) (lf 8121098337) (lf 630578721870413832) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 109964249595948) (lf 828752502127525924) (lf 8486322024707295297670)) (node (lf 69823216705591) (lf 8265042148516679974936) (lf 69823216705591) (lf 69823216705591)) (node (lf 778333) (lf 8456241210) (lf 778333) (lf 778333))) (node (node (lf 96217938927759) (lf 3408175) (lf 855758703239348232) (lf 96217938927759)) (node (lf 26941055131685) (lf 109962102554696) (lf 7010510435711887654948) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 1080950779504230430) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852597349) (lf 9150666034429723279432) (lf 7852597349) (lf 7852597349))) (node (node (lf 5704425477) (lf 3539287) (lf 7010528436916257636364) (lf 5704425477)) (node (lf 35737416622097) (lf 8855193839290336739344) (lf 6567833617236861780010) (lf 35737416622097)) (node (lf 131405666967695) (lf 8265096200508301541416) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 950363984375562252) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 1089541) (lf 8523817079) (lf 950363986791481392) (lf 1089541)) (node (lf 8191210140627843104910) (lf 107212048416784) (lf 6493992585651732906004) (lf 8191210140627843104910)) (node (lf 9076653869361651826838) (lf 8264898033328603856920) (lf 1071957873766793272) (lf 9076653869361651826838)) (node (lf 729171) (lf 95665967857710) (lf 729171) (lf 729171))) (node (node (lf 110512261243017) (lf 3178761) (lf 792721504474628104) (lf 110512261243017)) (node (lf 57728185999397) (lf 1080971124630487086) (lf 801734202898137130) (lf 57728185999397)) (node (lf 4362543153) (lf 8855392002071987912728) (lf 4362543153) (lf 4362543153)) (node (lf 2056403) (lf 1117015860944044090) (lf 2056403) (lf 2056403))) (node (node (lf 26939175854089) (lf 3522871) (lf 9002650696090946486284) (lf 26939175854089)) (node (lf 61026184060971) (lf 1008922877850550356) (lf 7231916400593078714404) (lf 61026184060971)) (node (lf 7969930299079227113608) (lf 927828393113272350) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 1117004866230616140) (lf 1892455) (lf 1892455))) (node (node (lf 10268893319) (lf 3228003) (lf 7010564465713276665868) (lf 10268893319)) (node (lf 132503030849705) (lf 819734301314039824) (lf 8781478934883053535274) (lf 132503030849705)) (node (lf 44535523123217) (lf 1116988373152940076) (lf 44535523123217) (lf 44535523123217)) (node (lf 110621361578709332567834702) (lf 950356288330924052) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 11074117765) (lf 8121032761) (lf 1044951123972915250) (lf 11074117765)) (node (lf 417827) (lf 107212585287704) (lf 7010555462912068419604) (lf 417827)) (node (lf 35737953443865) (lf 783709902341521432) (lf 1071971067906326608) (lf 35737953443865)) (node (lf 1728711) (lf 900819985864589366) (lf 1728711) (lf 1728711))) (node (node (lf 13624270987) (lf 3457297) (lf 8560027915313891016712) (lf 13624270987)) (node (lf 101716705222821) (lf 109964249595962) (lf 1098975076840013872) (lf 101716705222821)) (node (lf 112713432342661) (lf 819741997224263710) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 1117004865827602496) (lf 1843297) (lf 1843297))) (node (node (lf 114908697059465) (lf 3195205) (lf 765699906978791436) (lf 114908697059465)) (node (lf 97318524510375) (lf 131954482593904) (lf 9002839860469435924516) (lf 97318524510375)) (node (lf 44535388921925) (lf 954855485616783400) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642313) (lf 1080987064327864416) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10330573028832560971784) (lf 3211631) (lf 7674728317161321299980) (lf 10330573028832560971784)) (node (lf 133602945163411) (lf 1008885487811166224) (lf 7231925414389403238448) (lf 133602945163411)) (node (lf 114912858317001) (lf 112155286831148) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946257) (lf 116010289201200) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 11208351879) (lf 8255266875) (lf 127557509677160) (lf 11208351879)) (node (lf 1368103) (lf 89620801896478) (lf 7231979442191768993812) (lf 1368103)) (node (lf 11585104751532957909034) (lf 954846689523875864) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120967257) (lf 8265096208204882935862) (lf 8120967257) (lf 8120967257))) (node (node (lf 1171471) (lf 3178789) (lf 7010555456314998652936) (lf 1171471)) (node (lf 1400875) (lf 123156241842240) (lf 1098982773421408318) (lf 1400875)) (node (lf 13490512007) (lf 819741997895434270) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 136347898544192) (lf 1925349) (lf 1925349))) (node (node (lf 7674638256168252850312) (lf 3457359) (lf 7674584201973245181964) (lf 7674638256168252850312)) (node (lf 105015105872015) (lf 684626316653428752) (lf 6789167522324991524902) (lf 105015105872015)) (node (lf 114362968260804) (lf 918826688061112360) (lf 114362968260804) (lf 114362968260804)) (node (lf 132506789388457) (lf 1044957718224109576) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 747685508603494414) (lf 7969822186296669536392)) (node (lf 1387172460663029796) (lf 918813497277120528) (lf 882802291236175920) (lf 1387172460663029796)) (node (lf 132506252353737) (lf 1008918473160097836) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 950356289404665892) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 1335429) (lf 7852564565) (lf 950357389318963242) (lf 1335429)) (node (lf 87971266199692) (lf 107212047908880) (lf 792721505279934484) (lf 87971266199692)) (node (lf 101717107859607) (lf 7822131139562495524888) (lf 1044932977333436466) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 819750793988456494) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 92918464454791) (lf 1729451534196801600) (lf 6493893499862860808200) (lf 92918464454791)) (node (lf 22542605918217) (lf 113260637044780) (lf 1044925284241702948) (lf 22542605918217)) (node (lf 34638307647519) (lf 7600977376260437671960) (lf 34638307647519) (lf 34638307647519)) (node (lf 680011) (lf 109959619084346) (lf 680011) (lf 680011))) (node (node (lf 113810124955787) (lf 3211569) (lf 8781532959386884407304) (lf 113810124955787)) (node (lf 59926403964965) (lf 1008918479804039244) (lf 6494019616045590200356) (lf 59926403964965)) (node (lf 128107132035271) (lf 7600959365160463040542) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 8265069198701746569292) (lf 7315693637) (lf 7315693637))) (node (node (lf 14295408787) (lf 3473755) (lf 765688909715030028) (lf 14295408787)) (node (lf 62125695672361) (lf 79168729874448) (lf 8560081977201117233194) (lf 62125695672361)) (node (lf 8781650092566125297862) (lf 1008898683964227624) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 1044951121422778380) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 4630585349) (lf 7986896951) (lf 950373882396278832) (lf 4630585349)) (node (lf 10805829777) (lf 89620398735384) (lf 7674584206371291693076) (lf 10805829777)) (node (lf 3825655849) (lf 819738698689380376) (lf 882809987817570366) (lf 3825655849)) (node (lf 729111) (lf 954858786970566702) (lf 729111) (lf 729111))) (node (node (lf 7379454317793297612932) (lf 3326217) (lf 882793497022201864) (lf 7379454317793297612932)) (node (lf 57727649128457) (lf 100066497396790) (lf 936842191719497770) (lf 57727649128457)) (node (lf 1614019) (lf 9150593950447406153752) (lf 1614019) (lf 1614019)) (node (lf 2056347) (lf 136347898544186) (lf 2056347) (lf 2056347))) (node (node (lf 44531361882121) (lf 3473723) (lf 6272559594774731063308) (lf 44531361882121)) (node (lf 34637770743847) (lf 116561319805012) (lf 9002803831672416895012) (lf 34637770743847)) (node (lf 8560262142083443753096) (lf 8855446048566051340318) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927751) (lf 9150593980134220103758) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671546503) (lf 3178857) (lf 9002812825677532119052) (lf 10671546503)) (node (lf 131953275027624) (lf 79169132642320) (lf 8560145027595900534826) (lf 131953275027624)) (node (lf 53331750395977) (lf 954863182198259756) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 950367283447365652) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 13221798021) (lf 136905641238713) (lf 1004407182856798264) (lf 13221798021)) (node (lf 1466531) (lf 89620801388574) (lf 792714905525813268) (lf 1466531)) (node (lf 136901614297257) (lf 783709906502271000) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023647) (lf 1008906378532094006) (lf 2023647) (lf 2023647))) (node (node (lf 1155085) (lf 3375385) (lf 6789149491433807593480) (lf 1155085)) (node (lf 128105521160357) (lf 123156241842234) (lf 936846589766008882) (lf 128105521160357)) (node (lf 117111747289221) (lf 918821190502809630) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062288) (lf 1080977167783411776) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 114908697043081) (lf 3293511) (lf 882793497290637324) (lf 114908697043081)) (node (lf 105015240155303) (lf 6198790635077291409424) (lf 855774096402137124) (lf 105015240155303)) (node (lf 44535388872717) (lf 92367432810536) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820840) (lf 1004379691844468744) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 101715094462601) (lf 3342703) (lf 936825695555420172) (lf 101715094462601)) (node (lf 133052920774802) (lf 7527172381168909221904) (lf 8781451916583824146480) (lf 133052920774802)) (node (lf 123709085573321) (lf 131948912050220) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211025) (lf 116010826072120) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 7305658333200028598407) (lf 2048244) (lf 5460866824533992112136) (lf 7305658333200028598407)) (node (lf 88859811120685952419553314) (lf 92369916002344) (lf 9002866873271107174420) (lf 88859811120685952419553314)) (node (lf 35738356244535) (lf 83571339903000) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901657) (lf 9150593966940080570422) (lf 8120901657) (lf 8120901657))) (node (node (lf 43432789811215) (lf 3227943) (lf 8781442887394336833544) (lf 43432789811215)) (node (lf 32438613270539) (lf 136350381572160) (lf 1098986071956291652) (lf 32438613270539)) (node (lf 1646665) (lf 819742002056183838) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 8855355999663247949896) (lf 1990887) (lf 1990887))) (node (node (lf 3422724115) (lf 3244369) (lf 9002749775282748817420) (lf 3422724115)) (node (lf 7010555477762724118670) (lf 711647910256951312) (lf 8560081975002093977638) (lf 7010555477762724118670)) (node (lf 114362968211596) (lf 1080956277062369320) (lf 114362968211596) (lf 114362968211596)) (node (lf 132506789159081) (lf 116009215295500) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2080595987) (lf 3441023) (lf 936836692953399310) (lf 2080595987)) (node (lf 34638441930803) (lf 9150512881256066826256) (lf 1071953475720282160) (lf 34638441930803)) (node (lf 8855446076609906966728) (lf 954876376337989676) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507124760752) (lf 1004403882979688484) (lf 132507124760752) (lf 132507124760752))))) (node (node (node (node (lf 1335431) (lf 16443662549) (lf 1044951123436044330) (lf 1335431)) (node (lf 10551960982613777399830) (lf 1008895936393117712) (lf 882793497827508244) (lf 10551960982613777399830)) (node (lf 135802505322675) (lf 711652312464211992) (lf 7674701319752812838968) (lf 135802505322675)) (node (lf 134704738771141) (lf 1008901980485533742) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 110512261111943) (lf 3219847) (lf 6051198663690790535176) (lf 110512261111943)) (node (lf 57727649128487) (lf 123151745310764) (lf 765703206855852070) (lf 57727649128487)) (node (lf 105015642808479) (lf 9150503878454858579992) (lf 105015642808479) (lf 105015642808479)) (node (lf 614427) (lf 112158642372666) (lf 614427) (lf 614427))) (node (node (lf 113811198828687) (lf 3391797) (lf 9002947931467330224136) (lf 113811198828687)) (node (lf 59926672416781) (lf 112163273293900) (lf 7674611236765148987428) (lf 59926672416781)) (node (lf 114912455598217) (lf 900806795349000222) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 8855392030659290234956) (lf 6778560549) (lf 6778560549))) (node (node (lf 14295408773) (lf 3408225) (lf 6789194529629104635916) (lf 14295408773)) (node (lf 35737416572945) (lf 927820693310373904) (lf 6789203553321033809962) (lf 35737416572945)) (node (lf 8781650092016033906830) (lf 95661404307500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144652) (lf 122606285078542) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 2483200005) (lf 16712130791) (lf 116010288775216) (lf 2483200005)) (node (lf 123705863954577) (lf 954870333587488792) (lf 747678909252026388) (lf 123705863954577)) (node (lf 35737953558553) (lf 918817891967926296) (lf 9002947961154144174142) (lf 35737953558553)) (node (lf 581655) (lf 9150666020136072118318) (lf 581655) (lf 581655))) (node (node (lf 1006739467) (lf 3326221) (lf 1098966279136378888) (lf 1006739467)) (node (lf 101716168335525) (lf 1008906383028650038) (lf 1098971778305130538) (lf 101716168335525)) (node (lf 46734412161093) (lf 1116976278928293912) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 1008916274136809536) (lf 6241820749) (lf 6241820749))) (node (node (lf 10035389090457605750796) (lf 3375425) (lf 7010429357724455305228) (lf 10035389090457605750796)) (node (lf 61027123585067) (lf 1117015863829921888) (lf 7674647265562168016932) (lf 61027123585067)) (node (lf 13893214411) (lf 1080950780444147742) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 1117005965742243918) (lf 15638257863) (lf 15638257863))) (node (node (lf 31337759301653) (lf 3309929) (lf 8560117989505461846028) (lf 31337759301653)) (node (lf 1466419) (lf 1008885487811117072) (lf 882798992701292586) (lf 1466419)) (node (lf 53331750395921) (lf 109955995090988) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080995317913796814) (lf 116009483894820) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 1543577607) (lf 1121531563521933496) (lf 116010825646136) (lf 1543577607)) (node (lf 3020201989) (lf 927848736225869854) (lf 7010564470111323176980) (lf 3020201989)) (node (lf 136351858475176) (lf 7822239225953552613400) (lf 136351858475176) (lf 136351858475176)) (node (lf 2023575) (lf 7527172402059630149686) (lf 2023575) (lf 2023575))) (node (node (lf 9887797105876965343236) (lf 3490073) (lf 6494019600652427411464) (lf 9887797105876965343236)) (node (lf 128104984289417) (lf 10939777082) (lf 855785095008075832) (lf 128104984289417)) (node (lf 8412634141899923931268) (lf 1080950779504066590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976446263456) (lf 1080980466318344256) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 97317584773257) (lf 3457353) (lf 1071944681640542220) (lf 97317584773257)) (node (lf 131404458762415) (lf 684626312492679184) (lf 936838889694953508) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 819747495453573160) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205353373736) (lf 1004393985495842824) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 119309428007061) (lf 3252619) (lf 9003056020057410568204) (lf 119309428007061)) (node (lf 3422855189) (lf 8855337954478412857360) (lf 8560118009296671146032) (lf 3422855189)) (node (lf 123709085573265) (lf 927851479636181036) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695729) (lf 116011631378500) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 40133852209159) (lf 69826975227967) (lf 6272523563778688778248) (lf 40133852209159)) (node (lf 100617059377319) (lf 1008913530189774888) (lf 1044916484659019796) (lf 100617059377319)) (node (lf 35738356211759) (lf 954846689523925016) (lf 35738356211759) (lf 35738356211759)) (node (lf 14564368537) (lf 1116992771602710582) (lf 14564368537) (lf 14564368537))) (node (node (lf 43433863667727) (lf 3457321) (lf 7010591485112017682440) (lf 43433863667727)) (node (lf 90068884478223274941366282) (lf 8456265792) (lf 127554087125096) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 1080950779504181278) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 8855365006862502707272) (lf 1925315) (lf 1925315))) (node (node (lf 12013756563) (lf 3473749) (lf 6789149493632830849036) (lf 12013756563)) (node (lf 8781505959783715618958) (lf 8264852992934283558928) (lf 8560118003799113007142) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 7822320299542938452008) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855486620552901755048) (lf 950352989259120652) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1302683) (lf 3277185) (lf 6789140487533087719438) (lf 1302683)) (node (lf 34638307680295) (lf 9150539902853831098384) (lf 7674674294856513683506) (lf 34638307680295)) (node (lf 8855446076609906933904) (lf 113258154016812) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986913395) (lf 1004417077119418404) (lf 7986913395) (lf 7986913395)))))) (node (node (node (node (node (lf 90117) (lf 16577880243) (lf 1098994318561935396) (lf 90117)) (node (lf 1319067) (lf 107212047745040) (lf 7674638246268285353998) (lf 1319067)) (node (lf 105015777091763) (lf 9150666003643397701648) (lf 8560145031993947045938) (lf 105015777091763)) (node (lf 1745107) (lf 1080987063388209196) (lf 1745107) (lf 1745107))) (node (node (lf 79790579942186610048679940) (lf 8523751521) (lf 7231754255613330292744) (lf 79790579942186610048679940)) (node (lf 8486322024707362447522) (lf 4496818220) (lf 765702107344224292) (lf 8486322024707362447522)) (node (lf 69823350956063) (lf 7527172385566955733016) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564270233) (lf 123151745286202) (lf 14564270233) (lf 14564270233))) (node (node (lf 113809185431691) (lf 3326251) (lf 7231979435594699227144) (lf 113809185431691)) (node (lf 1053937981793255562) (lf 1008916280780783688) (lf 6494001601647080685604) (lf 1053937981793255562)) (node (lf 99135754527527676485877828) (lf 927828389891932190) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 8855446071655795523656) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5704425491) (lf 3424599) (lf 6494019602851450667020) (lf 5704425491)) (node (lf 26941189365777) (lf 756683906530738192) (lf 855775195913764902) (lf 26941189365777)) (node (lf 131405666967755) (lf 8265060171711282511912) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449976939) (lf 950357387305697292) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1335443) (lf 1117027414004498644) (lf 1004400585250062384) (lf 1335443)) (node (lf 105014032031887) (lf 1116999919636250640) (lf 1098966279941685268) (lf 105014032031887)) (node (lf 9076653869361651925158) (lf 7527028270378879615000) (lf 9002947957855609290808) (lf 9076653869361651925158)) (node (lf 1098997070630109332) (lf 1008901980485582894) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 92919001391241) (lf 3350935) (lf 738678308946083848) (lf 92919001391241)) (node (lf 26940786647049) (lf 107214061174830) (lf 91270203408422) (lf 26940786647049)) (node (lf 105015575691422) (lf 9150512885654113337368) (lf 105015575691422) (lf 105015575691422)) (node (lf 2056415) (lf 1080980466318344250) (lf 2056415) (lf 2056415))) (node (node (lf 9346855575561) (lf 3408183) (lf 6493893502061884063756) (lf 9346855575561)) (node (lf 1433647) (lf 1117005970372755534) (lf 6567833613938326896676) (lf 1433647)) (node (lf 128107132035209) (lf 918821193858514974) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 1008918475173527628) (lf 16443547813) (lf 16443547813))) (node (node (lf 3691241495) (lf 3539297) (lf 792710507479302156) (lf 3691241495)) (node (lf 91882494582086001678942224) (lf 7822203192758487072784) (lf 7231952432688632627242) (lf 91882494582086001678942224)) (node (lf 44535523155985) (lf 954858784151683116) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856897103) (lf 1004392886789505044) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 11074084997) (lf 8121131113) (lf 950363986925699122) (lf 11074084997)) (node (lf 303139) (lf 1080971123154092056) (lf 9002776801278559600660) (lf 303139)) (node (lf 3825541145) (lf 1116976278525018136) (lf 9003083069142965534782) (lf 3825541145)) (node (lf 1777863) (lf 1008906378532044854) (lf 1777863) (lf 1777863))) (node (node (lf 11476770955) (lf 3375377) (lf 6789140484234552836104) (lf 11476770955)) (node (lf 128104984289447) (lf 107214598553654) (lf 936845490254381104) (lf 128104984289447)) (node (lf 97926681115943859833552900) (lf 8264898036627138740254) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 954875276826345536) (lf 1843423) (lf 1843423))) (node (node (lf 114908697059469) (lf 3522881) (lf 9002677717688710758412) (lf 114908697059469)) (node (lf 61027123585039) (lf 123158389571680) (lf 8560118002699601379364) (lf 61027123585039)) (node (lf 15772246155) (lf 900812289283031080) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 1080980467258097748) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330573028832560988180) (lf 3309933) (lf 855760902262603788) (lf 10330573028832560988180)) (node (lf 7718002739) (lf 918813493921579024) (lf 1098971775352274986) (lf 7718002739)) (node (lf 62128917192721) (lf 136347495383084) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 122606687879206) (lf 1974385) (lf 1974385)))) (node (node (node (lf 10134560903) (lf 2056315) (lf 116011630952516) (lf 10134560903)) (node (lf 125355601207458) (lf 1008913529518686238) (lf 7674674278363839266836) (lf 125355601207458)) (node (lf 34638576115755) (lf 83567179153432) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 918834387998048310) (lf 8120901717) (lf 8120901717))) (node (node (lf 13758505101) (lf 3473695) (lf 765686710691774472) (lf 13758505101)) (node (lf 8560118005452542083208) (lf 113262784528448) (lf 1098979474886524984) (lf 8560118005452542083208)) (node (lf 98531217785703672605851654) (lf 783713200876404766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876611) (lf 123153758814272) (lf 876611) (lf 876611))) (node (node (lf 7674566190327676371080) (lf 3359055) (lf 6567779557548658819084) (lf 7674566190327676371080)) (node (lf 105015105904783) (lf 8264825971336519286800) (lf 1098968476817391652) (lf 105015105904783)) (node (lf 114912724082829) (lf 1008898681950650408) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915945) (lf 950360685572194312) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 7010429358823966933006) (lf 6789122479188201341064)) (node (lf 7852204053) (lf 8265060158517142978576) (lf 7674701315354766327856) (lf 7852204053)) (node (lf 132506252353741) (lf 109959619084332) (lf 132506252353741) (lf 132506252353741)) (node (lf 7583965233) (lf 1004393987374891044) (lf 7583965233) (lf 7583965233))))) (node (node (node (node (lf 1106053) (lf 8121131123) (lf 1004403883113906214) (lf 1106053)) (node (lf 1319061) (lf 79169132453904) (lf 738678309751390228) (lf 1319061)) (node (lf 105015777091751) (lf 711652308303462424) (lf 882803390747803698) (lf 105015777091751)) (node (lf 1744981) (lf 131949851967532) (lf 1744981) (lf 1744981))) (node (node (lf 79791760605869320014209030) (lf 8121098305) (lf 8781280757807751200776) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 112155286667299) (lf 855774099891798052) (lf 1384489)) (node (lf 34638576082975) (lf 8855337958876459368472) (lf 34638576082975) (lf 34638576082975)) (node (lf 761931) (lf 1008916274136809530) (lf 761931) (lf 761931))) (node (node (lf 113810124972175) (lf 3457327) (lf 9002866866674037407752) (lf 113810124972175)) (node (lf 26941055131661) (lf 109964250038344) (lf 8560036937906308562980) (lf 26941055131661)) (node (lf 114912455614661) (lf 1116979577060065310) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 1080973870188331080) (lf 7047258181) (lf 7047258181))) (node (node (lf 10182981044251920580612) (lf 3359067) (lf 7231889365801174908940) (lf 10182981044251920580612)) (node (lf 62126769446959) (lf 9150341744470226436112) (lf 6789194546121779052586) (lf 62126769446959)) (node (lf 131405532717255) (lf 954855488435683368) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 1004407179904008204) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 872488965) (lf 8121147495) (lf 1004407182319927344) (lf 872488965)) (node (lf 8191210140627843072142) (lf 878288798956634136) (lf 6567779561946705330196) (lf 8191210140627843072142)) (node (lf 9076653868811560468630) (lf 9150341748868272947224) (lf 1098979471933669432) (lf 9076653868811560468630)) (node (lf 778329) (lf 7527172397661583638574) (lf 778329) (lf 778329))) (node (node (lf 6198790635083801870468) (lf 3211529) (lf 801728703729385480) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 1116999921649516590) (lf 828755800662409258) (lf 57727112224777)) (node (lf 1441187619047669808) (lf 9150539907251877609496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728667) (lf 123153758814266) (lf 1728667) (lf 1728667))) (node (node (lf 44531361898505) (lf 3359035) (lf 720657313635139596) (lf 44531361898505)) (node (lf 34637904994343) (lf 1080980471888609364) (lf 7674638258362913259556) (lf 34637904994343)) (node (lf 8560226109437932765320) (lf 8265096195010743402526) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 8855392031758801862734) (lf 7449944167) (lf 7449944167))) (node (node (lf 12282175639) (lf 3260771) (lf 7231925394598193938444) (lf 12282175639)) (node (lf 132503030849681) (lf 7822239221555506102288) (lf 9002839863767970807850) (lf 132503030849681)) (node (lf 62128917192783) (lf 95665967710252) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 1004399483859370004) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 13221601413) (lf 113643491687329514818043960) (lf 116010422992946) (lf 13221601413)) (node (lf 1351843) (lf 89620801224734) (lf 7231916391796985692180) (lf 1351843)) (node (lf 66524816023577) (lf 8264925054926368129048) (lf 1098992666073202768) (lf 66524816023577)) (node (lf 2023635) (lf 918834384642506806) (lf 2023635) (lf 2023635))) (node (node (lf 11476885643) (lf 3522833) (lf 738665112927502344) (lf 11476885643)) (node (lf 97318121808009) (lf 112163272884282) (lf 828760198708920370) (lf 97318121808009)) (node (lf 125908377215173) (lf 86865311268894) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510321745) (lf 112158642372672) (lf 6510321745) (lf 6510321745))) (node (node (lf 97317584773263) (lf 3227973) (lf 792721504743063564) (lf 97317584773263)) (node (lf 105015240155307) (lf 136350381621368) (lf 7231979450987862016036) (lf 105015240155307)) (node (lf 59928820162635) (lf 1008898681950535720) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129453998121) (lf 1117015861346893920) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 84122774184073) (lf 3244399) (lf 882782500026875916) (lf 84122774184073)) (node (lf 100067571941522) (lf 1080943082922835984) (lf 7674647272159237783600) (lf 100067571941522)) (node (lf 123709085573325) (lf 113254932676652) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946225) (lf 122607358967856) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 13355835527) (lf 2056435) (lf 127558314983528) (lf 13355835527)) (node (lf 30239724216359) (lf 107212987940894) (lf 7674701299961603538964) (lf 30239724216359)) (node (lf 11585104751532957909018) (lf 1008889885857628184) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288921) (lf 8855392018564662329398) (lf 6510288921) (lf 6510288921))) (node (node (lf 17043571204107) (lf 3227941) (lf 7674638242969750470664) (lf 17043571204107)) (node (lf 32438747504683) (lf 123158389325888) (lf 936856485370658884) (lf 32438747504683)) (node (lf 15503843527) (lf 8264961087021922041886) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 7600977402648716738632) (lf 1990885) (lf 1990885))) (node (node (lf 7674638256168252833928) (lf 3490127) (lf 8560027917512914272268) (lf 7674638256168252833928)) (node (lf 131404458746023) (lf 6198817656675055681552) (lf 765703203366191142) (lf 131404458746023)) (node (lf 936861435992506508) (lf 927833887450071080) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835899561) (lf 116007604420616) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7969822190145161576584) (lf 3416479) (lf 765699907113009166) (lf 7969822190145161576584)) (node (lf 1387172460663029780) (lf 7822347307946563190800) (lf 9002893910262034235440) (lf 1387172460663029780)) (node (lf 123709085524113) (lf 1080976068271767596) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507124957392) (lf 1004399484933111844) (lf 132507124957392) (lf 132507124957392))))) (node (node (node (node (lf 1597573) (lf 13724918087124272316500) (lf 950360687853895722) (lf 1597573)) (node (lf 1302559) (lf 918841536031588368) (lf 801728704534691860) (lf 1302559)) (node (lf 135802102669479) (lf 8264852997332330070040) (lf 8781695112063214223410) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 8264961095818015064110) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110510650499207) (lf 3162371) (lf 7674485120582419595272) (lf 110510650499207)) (node (lf 57727112241189) (lf 113262784528428) (lf 90170691780644) (lf 57727112241189)) (node (lf 69823216672815) (lf 7822338305145354944536) (lf 69823216672815) (lf 69823216672815)) (node (lf 1007699) (lf 1008918473160097850) (lf 1007699) (lf 1007699))) (node (node (lf 113811198697611) (lf 3244337) (lf 8560226073697495678984) (lf 113811198697611)) (node (lf 59926403964941) (lf 1080976073842098252) (lf 6567806592340562624548) (lf 59926403964941)) (node (lf 114912455614601) (lf 8265042151815214858270) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 8855365009061525962828) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268876933) (lf 3490139) (lf 8781415867995595816972) (lf 10268876933)) (node (lf 35737416605713) (lf 79169132527632) (lf 792727000153718826) (lf 35737416605713)) (node (lf 8191291231262545068174) (lf 9150666016837537234984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1126030764498567338) (lf 116007872856076) (lf 1126030764498567338) (lf 1126030764498567338)))) (node (node (node (lf 1409392645) (lf 8523800631) (lf 1004417077924724784) (lf 1409392645)) (node (lf 15100813471) (lf 107212584779800) (lf 738671709997269012) (lf 15100813471)) (node (lf 3825655833) (lf 83566776385560) (lf 9002893917958615629886) (lf 3825655833)) (node (lf 680007) (lf 8855446057362144362542) (lf 680007) (lf 680007))) (node (node (lf 7379454317793767399558) (lf 3178765) (lf 936836692550746120) (lf 7379454317793767399558)) (node (lf 57728185999369) (lf 107214598045750) (lf 1044928582776586282) (lf 57728185999369)) (node (lf 1630403) (lf 1008889887871205400) (lf 1630403) (lf 1630403)) (node (lf 1126021966727823514) (lf 918844280247222336) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 44533509398541) (lf 3506491) (lf 6493920523659648335884) (lf 44533509398541)) (node (lf 25841409253391) (lf 1080987066810892384) (lf 6789203550022498926628) (lf 25841409253391)) (node (lf 1663051) (lf 9150593953745941037086) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1008919574685155406) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282224791) (lf 3211625) (lf 7010591487311040937996) (lf 12282224791)) (node (lf 1080961229026295952) (lf 900799095143612432) (lf 855777394937020458) (lf 1080961229026295952)) (node (lf 62127843418185) (lf 1008906378532012076) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 1044951121959649300) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 7231862348606289805445) (lf 136905641107641) (lf 950367285863284792) (lf 7231862348606289805445)) (node (lf 1351717) (lf 107212987432990) (lf 8781442893991406600212) (lf 1351717)) (node (lf 136901614297241) (lf 819738699360550936) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826967) (lf 1080963973643763766) (lf 1826967) (lf 1826967))) (node (node (lf 42332338626571) (lf 3408153) (lf 7010510420318724866056) (lf 42332338626571)) (node (lf 128104447385737) (lf 123158389325882) (lf 1044932980823097394) (lf 128104447385737)) (node (lf 125908377182341) (lf 927828389891768350) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976446263456) (lf 1117005965339246656) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 97317584773261) (lf 3375433) (lf 936836692819181580) (lf 97317584773261)) (node (lf 97318524477583) (lf 684626311150501904) (lf 8781505953182282924068) (lf 97318524477583)) (node (lf 59928820162573) (lf 783718698434543656) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 950340894362599432) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 88520954912905) (lf 3482023) (lf 9002947933666353479692) (lf 88520954912905)) (node (lf 3825623077) (lf 7600959357463881646096) (lf 9002812845468741419056) (lf 3825623077)) (node (lf 132505178595529) (lf 136347495432236) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210993) (lf 122607895838776) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1122313) (lf 8523833455) (lf 720652915320127496) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 107213658521640) (lf 882786898073387028) (lf 88859811084653856798556166)) (node (lf 35738356244527) (lf 900803493190172696) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272277) (lf 1008906380545622070) (lf 15101272277) (lf 15101272277))) (node (node (lf 43433863553039) (lf 3309863) (lf 7674647250169005228040) (lf 43433863553039)) (node (lf 58827831877675) (lf 136352529055808) (lf 1044949473497514064) (lf 58827831877675)) (node (lf 57729259987013) (lf 86865714036766) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 9150503904843137646664) (lf 1892547) (lf 1892547))) (node (node (lf 82814444134824463330082835) (lf 3375445) (lf 6272640659568023879692) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 7379409277394614468624) (lf 792724801130463270) (lf 8781505959783715651750)) (node (lf 1695823) (lf 1116985074618204200) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 122606285062156) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3959676955) (lf 3473791) (lf 87970460565518) (lf 3959676955)) (node (lf 31339772796967) (lf 927820696531877904) (lf 1098975073887158320) (lf 31339772796967)) (node (lf 8265082710607389065360) (lf 1008919572671741996) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367650955440) (lf 950363985986175012) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 1597575) (lf 16712114405) (lf 116009886122026) (lf 1597575)) (node (lf 10551960982613777399822) (lf 1008885487811190800) (lf 936836693356052500) (lf 10551960982613777399822)) (node (lf 135801968418983) (lf 756688303235072024) (lf 855785091518414904) (lf 135801968418983)) (node (lf 119311307415701) (lf 95665967808558) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 84122371432581) (lf 3227907) (lf 6567707497755597504520) (lf 84122371432581)) (node (lf 31338833174537) (lf 123158389325868) (lf 792724804620124198) (lf 31338833174537)) (node (lf 105015575691422) (lf 918817895323631640) (lf 105015575691422) (lf 105015575691422)) (node (lf 1007643) (lf 1008919572671742010) (lf 1007643) (lf 1007643))) (node (node (lf 6420178585566483398790) (lf 3473717) (lf 1098953083654602760) (lf 6420178585566483398790)) (node (lf 59926403915789) (lf 954876383787122766) (lf 8560054952304818077732) (lf 59926403915789)) (node (lf 128107668906181) (lf 7822338308443889827870) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 9150539935839179931724) (lf 16443580645) (lf 16443580645))) (node (node (lf 954846693886673028) (lf 3440993) (lf 7010555458514021908492) (lf 954846693886673028)) (node (lf 62126769446953) (lf 1008885487811002384) (lf 7010564482205951082538) (lf 62126769446953)) (node (lf 1712209) (lf 95661806960684) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144620) (lf 950349690858405902) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 4630683653) (lf 16712130743) (lf 122607358541872) (lf 4630683653)) (node (lf 10805780625) (lf 1008895936929988632) (lf 6494019607249497178132) (lf 10805780625)) (node (lf 66524279136281) (lf 927825091356885016) (lf 1044939574403203134) (lf 66524279136281)) (node (lf 974871) (lf 1080959576537169966) (lf 974871) (lf 974871))) (node (node (lf 2885787659) (lf 3162383) (lf 6125057697579801018376) (lf 2885787659)) (node (lf 92919941079177) (lf 1008913531129298998) (lf 801737501433020464) (lf 92919941079177)) (node (lf 55531042086981) (lf 756691601769955358) (lf 55531042086981) (lf 55531042086981)) (node (lf 794719) (lf 1080973869248479296) (lf 794719) (lf 794719))) (node (node (lf 10035389090457605750792) (lf 3408193) (lf 7231790286609372577804) (lf 10035389090457605750792)) (node (lf 61026049810447) (lf 1117015860944044099) (lf 801730900873592868) (lf 61026049810447)) (node (lf 15772262603) (lf 1116979577463177246) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 8855446078252865290324) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759301641) (lf 3342697) (lf 828739304498331660) (lf 31337759301641)) (node (lf 3959873587) (lf 1080943082922786832) (lf 936842188229836842) (lf 3959873587)) (node (lf 62127843418129) (lf 112155286781996) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080995317913796782) (lf 90170691674148) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 2617319431) (lf 1121531563521802424) (lf 122607895412792) (lf 2617319431)) (node (lf 6778363941) (lf 954870333990141982) (lf 7674647256766074994708) (lf 6778363941)) (node (lf 136351858475160) (lf 8264961083723387158552) (lf 136351858475160) (lf 136351858475160)) (node (lf 9076798002143725928598) (lf 8265042165009354391606) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 9887797121270128132100) (lf 3522841) (lf 6789167505832317108232) (lf 9887797121270128132100)) (node (lf 128105521160329) (lf 13087260730) (lf 882806692772347960) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 1116979577059901470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 1117009263874179136) (lf 843877) (lf 843877))) (node (node (lf 114909770817673) (lf 3539273) (lf 1098966279404814348) (lf 114909770817673)) (node (lf 131403519221903) (lf 7379382255796850196496) (lf 9002947946860493013028) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 8264961092519480180776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803303) (lf 950352988990685192) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 101715631349897) (lf 3277175) (lf 1071933684510982156) (lf 101715631349897)) (node (lf 7852154917) (lf 9150485859658302554128) (lf 828759095707631664) (lf 7852154917)) (node (lf 132505178595473) (lf 954873077803057196) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584194641) (lf 116012436684880) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 22541666230281) (lf 115457101795695841518534718) (lf 6493884492663606050824) (lf 22541666230281)) (node (lf 127005875314855) (lf 92369916510248) (lf 8781695095570539806740) (lf 127005875314855)) (node (lf 35738356211743) (lf 1008889885857677336) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 109955995140154) (lf 15101272265) (lf 15101272265))) (node (node (lf 81604190059559036492267526) (lf 3162411) (lf 7674674271766769500168) (lf 81604190059559036492267526)) (node (lf 90068884532267569981440010) (lf 13087260736) (lf 1099005863165591656) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 1116979577060016158) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 927851482857455688) (lf 1925283) (lf 1925283))) (node (node (lf 7748434236364146507923) (lf 3490133) (lf 7231871351402665394188) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 8855148803294062952464) (lf 828753598149492774) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 8265042157312772997160) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150634525732254580904) (lf 1004396184787566604) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1269907) (lf 684626312694005776) (lf 7010501416418004992014) (lf 1269907)) (node (lf 93694038668630720082395158) (lf 954842294296150032) (lf 828760195219259442) (lf 93694038668630720082395158)) (node (lf 8855446076609772716176) (lf 1008922871206674476) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7852679219) (lf 1044951123033391140) (lf 7852679219) (lf 7852679219)))))) (node (node (node (node (node (lf 155653) (lf 16846315699) (lf 1099000915631702052) (lf 155653)) (node (lf 1269909) (lf 878301992559493136) (lf 7010591488410552565774) (lf 1269909)) (node (lf 101717107957927) (lf 1080943083862753296) (lf 855781792983531570) (lf 101717107957927)) (node (lf 1728707) (lf 1117015860944044076) (lf 1728707) (lf 1728707))) (node (node (lf 79791760533807327459983364) (lf 8523751489) (lf 7674476113383164837896) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 13086752812) (lf 792723705108496420) (lf 8486285992611741450374)) (node (lf 34638576148527) (lf 7600959361861928157208) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711884953) (lf 131948912050234) (lf 16711884953) (lf 16711884953))) (node (node (lf 87420906365063) (lf 3391789) (lf 7674701293364533772296) (lf 87420906365063)) (node (lf 128654337392778) (lf 1080973874818842696) (lf 6567788577942053109796) (lf 128654337392778)) (node (lf 99135164195684672269221896) (lf 954849988058808350) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 9150593976835685220424) (lf 1876069) (lf 1876069))) (node (node (lf 1677893637) (lf 3473751) (lf 6567806579146423091212) (lf 1677893637)) (node (lf 62125695688749) (lf 7822176171160722800656) (lf 9002866883166711824422) (lf 62125695688749)) (node (lf 114912858300559) (lf 918826691416653864) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 950360685840629772) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 1597587) (lf 2023543) (lf 950360688256548912) (lf 1597587)) (node (lf 8191075032088930599054) (lf 89619862372368) (lf 6125057704176870785044) (lf 8191075032088930599054)) (node (lf 9076653869361651925142) (lf 7600815246673852039192) (lf 1044936275868319800) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 1080959575597252654) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 110511187435657) (lf 3514795) (lf 747685508200841224) (lf 110511187435657)) (node (lf 57727649128485) (lf 1008901984982138926) (lf 1098969579281874982) (lf 57727649128485)) (node (lf 4362592313) (lf 927825094578389016) (lf 4362592313) (lf 4362592313)) (node (lf 1826971) (lf 116556688949306) (lf 1826971) (lf 1826971))) (node (node (lf 26939175854093) (lf 3424567) (lf 7674485122781442850828) (lf 26939175854093)) (node (lf 26941189349415) (lf 113262784921678) (lf 6789194542823244169252) (lf 26941189349415)) (node (lf 128107668906121) (lf 8265069173412979130398) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 9150666036628746534988) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268893331) (lf 3162467) (lf 9002803818478277361676) (lf 10268893331)) (node (lf 91882494649641645491191824) (lf 8264925050528321617936) (lf 8560118005998136262698) (lf 91882494649641645491191824)) (node (lf 53331750412361) (lf 1008901980485435436) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 950350790772703252) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 13221568645) (lf 8121131065) (lf 1004407182454145074) (lf 13221568645)) (node (lf 319523) (lf 1116999920173121560) (lf 6567833605142233874452) (lf 319523)) (node (lf 8120639529) (lf 83571339788312) (lf 1098986069003436100) (lf 8120639529)) (node (lf 2023641) (lf 1080963973643714614) (lf 2023641) (lf 2023641))) (node (node (lf 13624254603) (lf 3408145) (lf 7010501413119470108680) (lf 13624254603)) (node (lf 128105521160359) (lf 10939269178) (lf 1044931881311469616) (lf 128105521160359)) (node (lf 117111747322053) (lf 756691607272882206) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 1008918473160097856) (lf 1827023) (lf 1827023))) (node (node (lf 88520417992841) (lf 3547567) (lf 738678309214519308) (lf 88520417992841)) (node (lf 91276186993368266130636814) (lf 1117024662070427760) (lf 828752498637864996) (lf 91276186993368266130636814)) (node (lf 8634004080183119200394) (lf 918826688060948520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 1117009264277127252) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84628054252196339615170568) (lf 3342701) (lf 8781505939988143390732) (lf 84628054252196339615170568)) (node (lf 63225610002451) (lf 927820693310537744) (lf 6789203556619568693296) (lf 63225610002451)) (node (lf 101553901283135817486237712) (lf 8456192044) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946281) (lf 116009886548010) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 11208302727) (lf 8523833459) (lf 116012436258896) (lf 11208302727)) (node (lf 1026913085091496068) (lf 1080971123556745246) (lf 828743702544842772) (lf 1026913085091496068)) (node (lf 34638576050203) (lf 900803493190123544) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385241) (lf 8265069186607118663734) (lf 5973385241) (lf 5973385241))) (node (node (lf 13758472325) (lf 3490079) (lf 6567833598545164107784) (lf 13758472325)) (node (lf 8560118009301034123400) (lf 116559171977280) (lf 882809991307231294) (lf 8560118009301034123400)) (node (lf 13893181639) (lf 783713205037154334) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 1117024657037197376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7674638247921714299016) (lf 3408207) (lf 6789140486433576091660) (lf 7674638247921714299016)) (node (lf 131404458746027) (lf 8855121781696298680336) (lf 9003083054849314373668) (lf 131404458746027)) (node (lf 112713566560397) (lf 92367432925224) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 950373879711924232) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7969714099905612644488) (lf 3539321) (lf 7674512145478718750734) (lf 7969714099905612644488)) (node (lf 7852040213) (lf 8855355968876922372112) (lf 855780693471903792) (lf 7852040213)) (node (lf 123709085556881) (lf 927853678659469356) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 950352990869733412) (lf 132507192074417) (lf 132507192074417))))) (node (node (node (node (lf 1138821) (lf 7852679253) (lf 1044957720237375526) (lf 1138821)) (node (lf 1319053) (lf 89619861864464) (lf 747685509006147604) (lf 1319053)) (node (lf 105015777091735) (lf 7379409281792660979736) (lf 936846586276347954) (lf 105015777091735)) (node (lf 48933972254741) (lf 136347898544172) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 79791760605869320014209028) (lf 8120967233) (lf 9002641686692668473352) (lf 79791760605869320014209028)) (node (lf 26940786663461) (lf 112161125400620) (lf 882795697656070180) (lf 26940786663461)) (node (lf 69823216705583) (lf 9150485864056349065240) (lf 69823216705583) (lf 69823216705583)) (node (lf 761883) (lf 1080973869248479290) (lf 761883) (lf 761883))) (node (node (lf 113811198713999) (lf 3506479) (lf 7674728314962298044424) (lf 113811198713999)) (node (lf 59926672416811) (lf 927853686511222860) (lf 747687705345048612) (lf 59926672416811)) (node (lf 128106595147973) (lf 86869874835486) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 1117002667207360584) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268876947) (lf 3391835) (lf 7674611223571009454092) (lf 10268876947)) (node (lf 35737416605737) (lf 756683910691487760) (lf 7010555475006696325162) (lf 35737416605737)) (node (lf 113813078204559) (lf 8855446054063609479208) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 950367282910494732) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1409359877) (lf 8121147447) (lf 950367285326413872) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 878301993096364056) (lf 6789140490831622602772) (lf 8191210140077751713934)) (node (lf 1515577) (lf 756688308737998872) (lf 7674728344649111994430) (lf 1515577)) (node (lf 729159) (lf 918829989951537198) (lf 729159) (lf 729159))) (node (node (lf 7379382255801213173892) (lf 3227913) (lf 828750301493657608) (lf 7379382255801213173892)) (node (lf 31339370061833) (lf 95668451393582) (lf 855777398426681386) (lf 31339370061833)) (node (lf 565315) (lf 954846692342661144) (lf 565315) (lf 565315)) (node (lf 2056395) (lf 1117024657037197370) (lf 2056395) (lf 2056395))) (node (node (lf 44533509398543) (lf 3391803) (lf 6051198665889813790732) (lf 44533509398543)) (node (lf 26941189316623) (lf 1117009268907638868) (lf 8560081973902582349860) (lf 26941189316623)) (node (lf 8560262138234951729288) (lf 8855392005370522796062) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986815079) (lf 954876379156611150) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671546515) (lf 3309923) (lf 8560090967907697573900) (lf 10671546515)) (node (lf 132503030800529) (lf 8264961079325340647440) (lf 7231979454286396899370) (lf 132503030800529)) (node (lf 53331750412305) (lf 100059450884140) (lf 53331750412305) (lf 53331750412305)) (node (lf 110620845065368920025317422) (lf 950360686377500692) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 11074183301) (lf 136905775554745) (lf 122607492759602) (lf 11074183301)) (node (lf 1368227) (lf 107212987269150) (lf 7674638249566820237332) (lf 1368227)) (node (lf 66524279021593) (lf 8855220865286147522584) (lf 1071984262045859944) (lf 66524279021593)) (node (lf 1728663) (lf 927841584031465526) (lf 1728663) (lf 1728663))) (node (node (lf 13624500363) (lf 3358995) (lf 9002749773083725561864) (lf 13624500363)) (node (lf 128104984289445) (lf 113262784528442) (lf 855781796473192498) (lf 128104984289445)) (node (lf 117111478853765) (lf 86865713922078) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 954876376337989696) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114910844559503) (lf 3293509) (lf 828750301762093068) (lf 114910844559503)) (node (lf 97318524510351) (lf 136352529105016) (lf 7674701308757696561188) (lf 97318524510351)) (node (lf 59928551710789) (lf 1080956277062205480) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500509225) (lf 1117024657439916144) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 88520954929289) (lf 3285391) (lf 8781532961585907662860) (lf 88520954929289)) (node (lf 133053122240674) (lf 1116971880478670864) (lf 8560090987698906873904) (lf 133053122240674)) (node (lf 132505178595533) (lf 116553870213164) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211049) (lf 116010423418930) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 11208417415) (lf 2056427) (lf 134154579509356) (lf 11208417415)) (node (lf 30239321546759) (lf 92369915838504) (lf 8560145015501272629268) (lf 30239321546759)) (node (lf 11585104751532957843482) (lf 1080947480969297944) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120901705) (lf 954863185017077814) (lf 8120901705) (lf 8120901705))) (node (node (lf 17043571204103) (lf 3162407) (lf 8560081958509419560968) (lf 17043571204103)) (node (lf 25841543503883) (lf 131952334995520) (lf 1044942876427747396) (lf 25841543503883)) (node (lf 15503777927) (lf 8855256897381701435422) (lf 15503777927) (lf 15503777927)) (node (lf 1876163) (lf 7822338331533634011208) (lf 1876163) (lf 1876163))) (node (node (lf 1204243) (lf 3539279) (lf 738667311950757900) (lf 1204243)) (node (lf 131403384938639) (lf 711647908914774032) (lf 6567833615037838524454) (lf 131403384938639)) (node (lf 114362968260748) (lf 954855485616947240) (lf 114362968260748) (lf 114362968260748)) (node (lf 136905372803273) (lf 950340894631034892) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7969822190145161560200) (lf 3359103) (lf 792721504877281294) (lf 7969822190145161560200)) (node (lf 1387172460662915092) (lf 8265069165716397735952) (lf 1044931877821808688) (lf 1387172460662915092)) (node (lf 132505178546321) (lf 1117004865827602476) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507124957360) (lf 1004400584444756004) (lf 132507124957360) (lf 132507124957360))))) (node (node (node (node (lf 1138823) (lf 16712114419) (lf 950367284923760682) (lf 1138823)) (node (lf 34636696838159) (lf 927848735286345744) (lf 828750302298963988) (lf 34636696838159)) (node (lf 105015642841255) (lf 8855148807692109463576) (lf 1071954575231909938) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 819750798149206062) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 92919001325703) (lf 3187075) (lf 8781289765007005958152) (lf 92919001325703)) (node (lf 31339370061863) (lf 123151745122339) (lf 1071946882005975076) (lf 31339370061863)) (node (lf 69823216672799) (lf 8265060162915189489688) (lf 69823216672799) (lf 69823216672799)) (node (lf 679963) (lf 1080976068271767610) (lf 679963) (lf 679963))) (node (node (lf 96217938911367) (lf 3227955) (lf 936823496532164616) (lf 96217938911367)) (node (lf 26941055082509) (lf 1117004870861127756) (lf 6789167521225479897124) (lf 26941055082509)) (node (lf 128106595147913) (lf 8855337962174994251806) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 927853681880711244) (lf 7852564549) (lf 7852564549))) (node (node (lf 14295441557) (lf 3318163) (lf 9002776796880513089548) (lf 14295441557)) (node (lf 62126769446957) (lf 900799095143497744) (lf 8781442906086034505770) (lf 62126769446957)) (node (lf 8781650092566125297806) (lf 1080956278002286632) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 122604942622732) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 2483134469) (lf 113039213253971786519593014) (lf 1044951123838697520) (lf 2483134469)) (node (lf 88521357598865) (lf 918841536568459288) (lf 9002749779680795328532) (lf 88521357598865)) (node (lf 8120639543) (lf 83567179038744) (lf 8560226103384309628990) (lf 8120639543)) (node (lf 679959) (lf 9150593962542034059310) (lf 679959) (lf 679959))) (node (node (lf 7379454317793767399556) (lf 3195149) (lf 1044923083607834632) (lf 7379454317793767399556)) (node (lf 89464347826477860678565896) (lf 900827140072210486) (lf 93469226663978) (lf 89464347826477860678565896)) (node (lf 1663171) (lf 9150666008041444212760) (lf 1663171) (lf 1663171)) (node (lf 6510321749) (lf 927851479636181056) (lf 6510321749) (lf 6510321749))) (node (node (lf 44533509398537) (lf 3522875) (lf 6567707499954620760076) (lf 44533509398537)) (node (lf 61026049810471) (lf 1080987068958376032) (lf 7010564478907416199204) (lf 61026049810471)) (node (lf 5302231115) (lf 1008893186406088734) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 9150666037728258162766) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282159239) (lf 3228009) (lf 7231952416195958210572) (lf 12282159239)) (node (lf 131953275027600) (lf 918813493921529872) (lf 8781505956480817807402) (lf 131953275027600)) (node (lf 44535388905489) (lf 100064014286892) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058031) (lf 116008409726996) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1105927) (lf 136904835801273) (lf 1044951124375568440) (lf 1105927)) (node (lf 3020234789) (lf 900827138461597726) (lf 9002803822876323872788) (lf 3020234789)) (node (lf 136901614182553) (lf 7379517368183718068248) (lf 136901614182553) (lf 136901614182553)) (node (lf 2023623) (lf 1116992771199598646) (lf 2023623) (lf 2023623))) (node (node (lf 42334217707533) (lf 3424537) (lf 7674593206973476683784) (lf 42334217707533)) (node (lf 101716705222793) (lf 131954482479162) (lf 97867273175090) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 954849988058644510) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958062240) (lf 113258154016832) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 114909770817677) (lf 3408201) (lf 1044923083876270092) (lf 114909770817677)) (node (lf 131403519221927) (lf 6715299469142098378768) (lf 9002866882067200196644) (lf 131403519221927)) (node (lf 59929625468997) (lf 8264925063722461151272) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751456828358694338600) (lf 116009215262728) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 101715631349909) (lf 3424627) (lf 1044912086612508684) (lf 101715631349909)) (node (lf 3825623061) (lf 7822320286348798918672) (lf 7010591507102250238000) (lf 3825623061)) (node (lf 114912858284177) (lf 8456241196) (lf 114912858284177) (lf 114912858284177)) (node (lf 7584194665) (lf 116011228725310) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 13745036271623) (lf 8523800687) (lf 6051162634893771505672) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 927848736896958504) (lf 936830093601931284) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 918817891968090136) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 9150666024534118629430) (lf 14564368585) (lf 14564368585))) (node (node (lf 43432789794827) (lf 3326247) (lf 801715507710803976) (lf 43432789794827)) (node (lf 90067113590792198824411146) (lf 8456241187) (lf 114359947591760) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 918821190502924318) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 918844283602698312) (lf 1892515) (lf 1892515))) (node (node (lf 12013707411) (lf 3391829) (lf 6494001588452941152268) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 7526983229984559317008) (lf 801732000385220646) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 92367432974376) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063176) (lf 950349690724188172) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3959644179) (lf 3506559) (lf 6125057700878335901710) (lf 3959644179)) (node (lf 34638441930791) (lf 8265096187314162008080) (lf 7010591508201761865778) (lf 34638441930791)) (node (lf 8855378520966094717072) (lf 1080977167783411756) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506722107568) (lf 1004407181514620964) (lf 132506722107568) (lf 132506722107568))))) (node (node (node (node (lf 1204363) (lf 16712114389) (lf 122606955888682) (lf 1204363)) (node (lf 10551960982613777367054) (lf 1008913528579162128) (lf 1044923084413141012) (lf 10551960982613777367054)) (node (lf 105015642742935) (lf 6715371531134182948888) (lf 9002866893062316474424) (lf 105015642742935)) (node (lf 134704470204565) (lf 900815587818078254) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 92918464454789) (lf 3252619) (lf 7674512142180183867400) (lf 92918464454789)) (node (lf 57728185999399) (lf 10939777068) (lf 801732003874881574) (lf 57728185999399)) (node (lf 12819284142) (lf 7822347312344609701912) (lf 12819284142) (lf 12819284142)) (node (lf 104576584825608356753915930) (lf 1080977167783411770) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7600770206283894702214) (lf 3506485) (lf 720654015100207116) (lf 7600770206283894702214)) (node (lf 11068262641749675245580) (lf 1008919577168183374) (lf 765702103854563364) (lf 11068262641749675245580)) (node (lf 128106595131529) (lf 8265060166213724373022) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 954875279644983372) (lf 15638241477) (lf 15638241477))) (node (node (lf 1237015) (lf 3473761) (lf 7231916387398939181068) (lf 1237015)) (node (lf 62125695639569) (lf 1080943082922672144) (lf 801734199408476202) (lf 62125695639569)) (node (lf 44535523156041) (lf 900815587817930796) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016382146554406048989228) (lf 1004392886386851854) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 4630814725) (lf 16577880247) (lf 1071972721602969648) (lf 4630814725)) (node (lf 15100813465) (lf 1008913529116033048) (lf 6567806583544469602324) (lf 15100813465)) (node (lf 4362543145) (lf 954846689523761176) (lf 9003056047545201262654) (lf 4362543145)) (node (lf 103367511432038938879508502) (lf 1116988373556199470) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 2885804043) (lf 3244303) (lf 6272631650169745866760) (lf 2885804043)) (node (lf 128104447402149) (lf 1080963977066709046) (lf 828759099197292592) (lf 128104447402149)) (node (lf 46734412128261) (lf 756691602709479454) (lf 46734412128261) (lf 46734412128261)) (node (lf 778319) (lf 1117002666804314176) (lf 778319) (lf 778319))) (node (node (lf 10035389090457605734408) (lf 3440961) (lf 7674512144379207122956) (lf 10035389090457605734408)) (node (lf 34637770711055) (lf 1117015865977405536) (lf 9002812838871671652388) (lf 34637770711055)) (node (lf 13758980235) (lf 819747494782402600) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 9150593983432754987092) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759285257) (lf 3178861) (lf 9002839847275296391180) (lf 31337759285257)) (node (lf 3691405331) (lf 1116971880478621712) (lf 1044928579286925354) (lf 3691405331)) (node (lf 62128917192777) (lf 116553870164012) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913600174) (lf 122606553661476) (lf 1080995317913600174) (lf 1080995317913600174)))) (node (node (node (lf 4764803079) (lf 9187586568371679461560) (lf 116011228299326) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 1008893184392323102) (lf 801722104780570644) (lf 88255274378863047984037892)) (node (lf 1116994424628641944) (lf 8855256894083166552088) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1777753) (lf 900819989488533558) (lf 1777753) (lf 1777753))) (node (node (lf 9731940491) (lf 3359007) (lf 7010528434717234380808) (lf 9731940491)) (node (lf 6789194545579406164104) (lf 109964249595968) (lf 936849888300892216) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 86869874671646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827459) (lf 116556688949312) (lf 827459) (lf 827459))) (node (node (lf 114910844559497) (lf 3375437) (lf 6125057699778824273932) (lf 114910844559497)) (node (lf 105015105904807) (lf 7526956208386795044880) (lf 1044925280752042020) (lf 105015105904807)) (node (lf 100344827885064449117683724) (lf 819747499614322728) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404873) (lf 950356287525617672) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 119307817394313) (lf 3375481) (lf 1098955282677858316) (lf 119307817394313)) (node (lf 7852154901) (lf 900799098767605776) (lf 8781478938181588418608) (lf 7852154901)) (node (lf 123709085556937) (lf 1008916274136809516) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194609) (lf 14161281132) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 40133852274697) (lf 8523817073) (lf 6567671468958578475016) (lf 40133852274697)) (node (lf 100617059360903) (lf 107213659029544) (lf 1071938082557493268) (lf 100617059360903)) (node (lf 69823350956087) (lf 1080947480969347096) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711950553) (lf 112155286831162) (lf 16711950553) (lf 16711950553))) (node (node (lf 81605370723237347941498886) (lf 3195179) (lf 8560117987306438590472) (lf 81605370723237347941498886)) (node (lf 129204361715851) (lf 918844288233209928) (lf 130852622024812) (lf 129204361715851)) (node (lf 44535120437257) (lf 86869874786334) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 8265096218100487585864) (lf 1990851) (lf 1990851))) (node (node (lf 1220629) (lf 3539285) (lf 8560036924712169029644) (lf 1220629)) (node (lf 1450033) (lf 9150296708473952649232) (lf 7231979452087373643814) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 9150485872852442087464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579047833768) (lf 792710505801580556) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1269899) (lf 711647910458277904) (lf 738668411462385678) (lf 1269899)) (node (lf 93696104730989123407855654) (lf 8855446040869469945872) (lf 9002839868166017318962) (lf 93696104730989123407855654)) (node (lf 696403) (lf 1080980466318344236) (lf 696403) (lf 696403)) (node (lf 111830139851395719213236274) (lf 1044957720103157796) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))))) (node (node (node (node (node (lf 90119) (lf 9224480056519836713138) (lf 950352991003951142) (lf 90119)) (node (lf 1269901) (lf 79169333968912) (lf 7674701296663068655630) (lf 1269901)) (node (lf 101717107957911) (lf 1116971880881782800) (lf 9002866889763781591090) (lf 101717107957911)) (node (lf 1990867) (lf 123153758814252) (lf 1990867) (lf 1990867))) (node (node (lf 79791760605864921497911300) (lf 8523620417) (lf 8559919828922833928200) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 109962102112300) (lf 801730904363253796) (lf 8486322021408760414342)) (node (lf 34638576148511) (lf 7822320290746845429784) (lf 34638576148511) (lf 34638576148511)) (node (lf 9150593986187708924056) (lf 136347495432250) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 96216999387271) (lf 3457325) (lf 8560145008904202862600) (lf 96216999387271)) (node (lf 1053937981793255562) (lf 1117002671837872200) (lf 6789149506826970382372) (lf 1053937981793255562)) (node (lf 99135754527527676485877768) (lf 1008893184392560670) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 1008916276150272072) (lf 7315726437) (lf 7315726437))) (node (node (lf 5704458261) (lf 3490135) (lf 6789167508031340363788) (lf 5704458261)) (node (lf 35737416622121) (lf 8264898028930557345808) (lf 1098969576329019430) (lf 35737416622121)) (node (lf 114912858267791) (lf 927833890671411240) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960491) (lf 1004403881369075724) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 7158066364012550996100) (lf 8121147507) (lf 1004403883784994864) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 79173293465616) (lf 6272631656766815633428) (lf 8191210140627843104918)) (node (lf 9076626847213796245654) (lf 7822176175558769311768) (lf 8781695115361749106744) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 1116988373153087534) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 110512261177481) (lf 3547567) (lf 765699906710355976) (lf 110512261177481)) (node (lf 31338833158153) (lf 1008913530592428078) (lf 792727003643379754) (lf 31338833158153)) (node (lf 4362592305) (lf 8265096191712208519192) (lf 4362592305) (lf 4362592305)) (node (lf 1728715) (lf 1080987063388209210) (lf 1728715) (lf 1728715))) (node (node (lf 44531361898509) (lf 3506487) (lf 639588120148426764) (lf 44531361898509)) (node (lf 34637904994347) (lf 1008922875703066708) (lf 7010555471708161441828) (lf 34637904994347)) (node (lf 8560262142083443769540) (lf 8855364983772758523934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1099005867796758692) (lf 1080976069211586636) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10671562903) (lf 3195235) (lf 6789203536828359393292) (lf 10671562903)) (node (lf 97318524493969) (lf 783705508455759888) (lf 828755797172748330) (lf 97318524493969)) (node (lf 62127843434569) (lf 1080959575597105196) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438094895) (lf 950352989795991572) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 10000375941) (lf 66528306077753) (lf 950367285460631602) (lf 10000375941)) (node (lf 352291) (lf 89620399243288) (lf 6789194534027151147028) (lf 352291)) (node (lf 8120639513) (lf 6715398552731947221016) (lf 9003056057440805912656) (lf 8120639513)) (node (lf 1777815) (lf 100064014319670) (lf 1777815) (lf 1777815))) (node (node (lf 11476787339) (lf 3440913) (lf 7674584199774221926408) (lf 11476787339)) (node (lf 128104447402121) (lf 13086752826) (lf 96767761547312) (lf 128104447402121)) (node (lf 125907840344261) (lf 783713199668428830) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826975) (lf 1080976068271767616) (lf 1826975) (lf 1826975))) (node (node (lf 97316511015049) (lf 3178821) (lf 747685508469276684) (lf 97316511015049)) (node (lf 91277957943850287122169870) (lf 131952335110256) (lf 8781478931584518651940) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 927833887449907240) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 9150666047623862812768) (lf 1908841) (lf 1908841))) (node (node (lf 10330573028832560988168) (lf 3162479) (lf 9002866868873060663308) (lf 10330573028832560988168)) (node (lf 92487031319406406267060242) (lf 954842291477413904) (lf 7010564485504485965872) (lf 92487031319406406267060242)) (node (lf 101553901350691461164236816) (lf 109955995140140) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211053) (lf 122606956314666) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 13355786375) (lf 8523833403) (lf 122609506025552) (lf 13355786375)) (node (lf 125355399856260) (lf 1116999920575774750) (lf 9002839851673342902292) (lf 125355399856260)) (node (lf 11584834533905444192282) (lf 918817891968040984) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510288969) (lf 927841587252805686) (lf 6510288969) (lf 6510288969))) (node (node (lf 918813498284261508) (lf 3522847) (lf 6789194527430081380360) (lf 918813498284261508)) (node (lf 8560118009301034107016) (lf 116561319460928) (lf 104464342941758) (lf 8560118009301034107016)) (node (lf 15503794375) (lf 819741997492781086) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 131949851967552) (lf 1892581) (lf 1892581))) (node (node (lf 7674638256168252850316) (lf 3440975) (lf 7010501415318493364236) (lf 7674638256168252850316)) (node (lf 131403384971407) (lf 9150269686876188377104) (lf 6494019617145101828134) (lf 131403384971407)) (node (lf 114912724033677) (lf 900812289283194920) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 1004417075240370184) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 738678309348737038) (lf 7969822190145161576596)) (node (lf 1387139474911428628) (lf 9150503874056812068880) (lf 9002866888664269963312) (lf 1387139474911428628)) (node (lf 132505178579089) (lf 954875276826345516) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 1004396186398179364) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 1204357) (lf 8121131093) (lf 950356289807319082) (lf 1204357)) (node (lf 1220749) (lf 79169334018064) (lf 765699907515662356) (lf 1220749)) (node (lf 135802505339063) (lf 7526983234382605828120) (lf 9002947954557074407474) (lf 135802505339063)) (node (lf 64327135043605) (lf 819750793585803310) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 84122371432583) (lf 7584096321) (lf 720654014831771656) (lf 84122371432583)) (node (lf 31338833174565) (lf 112163272884268) (lf 936838893184614436) (lf 31338833174565)) (node (lf 69823216705567) (lf 900803496814116888) (lf 69823216705567) (lf 69823216705567)) (node (lf 778267) (lf 1117002666804314170) (lf 778267) (lf 778267))) (node (node (lf 96217938911371) (lf 3178801) (lf 8560172030501967134728) (lf 96217938911371)) (node (lf 24741897609229) (lf 954875284275494988) (lf 9002758795676143108132) (lf 24741897609229)) (node (lf 110514274869385) (lf 7527172388865490616350) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 7822347340931912024140) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108257235091) (lf 3440987) (lf 8560054939110678544396) (lf 117108257235091)) (node (lf 26941055115281) (lf 783705503087034384) (lf 7231916403891613597738) (lf 26941055115281)) (node (lf 131405532717199) (lf 9150593959243499175976) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 950373879980359692) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 2483101701) (lf 8523800691) (lf 1004410480854859824) (lf 2483101701)) (node (lf 10805829785) (lf 107212584730648) (lf 7010501419716539875348) (lf 10805829785)) (node (lf 4362543159) (lf 783709901133545496) (lf 8560172060188781084734) (lf 4362543159)) (node (lf 974937) (lf 8265096203806836424750) (lf 974937) (lf 974937))) (node (node (lf 7379454313395251101828) (lf 3293449) (lf 855771899257929736) (lf 7379454313395251101828)) (node (lf 57728186064937) (lf 107214061682734) (lf 882798996190953514) (lf 57728186064937)) (node (lf 581699) (lf 8855446045267516456984) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 131949851967546) (lf 1663131) (lf 1663131))) (node (node (lf 26939175837705) (lf 3440955) (lf 6124985642184786214924) (lf 26939175837705)) (node (lf 61026184060967) (lf 116559172321364) (lf 792723701618835492) (lf 61026184060967)) (node (lf 8560262142083443769480) (lf 954849990877544478) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 8855446074954330406990) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282159251) (lf 3342691) (lf 801717706734059532) (lf 12282159251)) (node (lf 97318457376912) (lf 819734305474789392) (lf 7674701312056231444522) (lf 97318457376912)) (node (lf 62127843434513) (lf 100059853537324) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192090831) (lf 950363984912433172) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 13221666949) (lf 136905775456441) (lf 950363987328352312) (lf 13221666949)) (node (lf 1400995) (lf 107212987383838) (lf 8560081965106489327636) (lf 1400995)) (node (lf 101717107875993) (lf 9150368770466037219352) (lf 1099005860212736104) (lf 101717107875993)) (node (lf 1827015) (lf 954863182198341686) (lf 1827015) (lf 1827015))) (node (node (lf 7453250302387237781643) (lf 3195157) (lf 6494001586253917896712) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 116561319460922) (lf 882803394237464626) (lf 101716168319113)) (node (lf 125908377247941) (lf 900806791724892190) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 1008919572671742016) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 97316510998665) (lf 3342661) (lf 855771899526365196) (lf 97316510998665)) (node (lf 131403519221931) (lf 5829855753602429288464) (lf 8560145024297365651492) (lf 131403519221931)) (node (lf 59928820162629) (lf 1116985074618040360) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820872) (lf 950336496316022792) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 101715631349911) (lf 3309935) (lf 9002893890470824935436) (lf 101715631349911)) (node (lf 1089971177395601554) (lf 79173293441040) (lf 801737497943359536) (lf 1089971177395601554)) (node (lf 114912858316945) (lf 123151745286188) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913457) (lf 122607493185586) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13356032135) (lf 2056437) (lf 5239505895649074839560) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 107213658357800) (lf 855765300309114900) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 1116976278525132824) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 8855446061760190873654) (lf 5973286937) (lf 5973286937))) (node (node (lf 25840603766799) (lf 3211559) (lf 792708308456046600) (lf 25840603766799)) (node (lf 58827026571307) (lf 131954482479168) (lf 107762877825092) (lf 58827026571307)) (node (lf 8486430125394151096454) (lf 9150404802561591132190) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 8265060189303468556360) (lf 1925351) (lf 1925351))) (node (node (lf 1543675923) (lf 3211601) (lf 8781388846397831544844) (lf 1543675923)) (node (lf 131404458745999) (lf 711647909854298128) (lf 6789194543922755797030) (lf 131404458745999)) (node (lf 112713499443340) (lf 1008898681950699560) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905372803241) (lf 1004384090159480844) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1269787) (lf 3383707) (lf 828750301896310798) (lf 1269787)) (node (lf 1499191) (lf 8855364976076177129488) (lf 8781695110963702595632) (lf 1499191)) (node (lf 132506252353681) (lf 112158642372652) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 950360687451242532) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 1204359) (lf 136905641320661) (lf 950373881993625642) (lf 1204359)) (node (lf 10551960965571011592206) (lf 1008885487810928656) (lf 855771900063236116) (lf 10551960965571011592206)) (node (lf 105015642841239) (lf 9150296712871999160344) (lf 1098976173398786098) (lf 105015642841239)) (node (lf 102762974708232082422267924) (lf 95661807058990) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 110511187370119) (lf 3195139) (lf 720657313366704136) (lf 110511187370119)) (node (lf 26940786663433) (lf 123156241842220) (lf 1098968479770247204) (lf 26940786663433)) (node (lf 69823216607263) (lf 8855355973274968883224) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007691) (lf 1117004865827602490) (lf 1007691) (lf 1007691))) (node (node (lf 113810124955783) (lf 3375413) (lf 8781587002582412951560) (lf 113810124955783)) (node (lf 59926672416805) (lf 112161125810252) (lf 7010528450110397169700) (lf 59926672416805)) (node (lf 128107132035269) (lf 9150485867354883948574) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 8265096220299510841420) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235077) (lf 3375457) (lf 6567833600744187363340) (lf 117108257235077)) (node (lf 62125695672337) (lf 918813493921415184) (lf 9002803834970951778346) (lf 62125695672337)) (node (lf 8781650092566125265038) (lf 1116985075021316136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 59930162339885) (lf 1098994316951322636) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 4630618117) (lf 16712130803) (lf 1044957720908464176) (lf 4630618117)) (node (lf 123705863954585) (lf 927848735823216664) (lf 7010510426915794632724) (lf 123705863954585)) (node (lf 35737953558569) (lf 900803493190008856) (lf 936853183346114622) (lf 35737953558569)) (node (lf 974919) (lf 1008901982499110958) (lf 974919) (lf 974919))) (node (node (lf 1138699) (lf 3244301) (lf 87970057912328) (lf 1138699)) (node (lf 97318121824421) (lf 918841538581725238) (lf 1071950180540858410) (lf 97318121824421)) (node (lf 1613893) (lf 1080947481909264408) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 954873077803057216) (lf 6510321741) (lf 6510321741))) (node (node (lf 10035389073414974177288) (lf 3350935) (lf 6789068428839538032652) (lf 10035389073414974177288)) (node (lf 34637770743823) (lf 1117015860944044067) (lf 7231925407792333471780) (lf 34637770743823)) (node (lf 7181295691) (lf 9150666011339979096094) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 1080977168723214414) (lf 16577798375) (lf 16577798375))) (node (node (lf 1253401) (lf 3260777) (lf 7674674273965792755724) (lf 1253401)) (node (lf 131953274978448) (lf 954842291477364752) (lf 9002866885365735079978) (lf 131953274978448)) (node (lf 62128917192781) (lf 4295442476) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191861423) (lf 90170691575844) (lf 132507191861423) (lf 132507191861423)))) (node (node (node (lf 1006706695) (lf 1121531563521933528) (lf 1044957721445335096) (lf 1006706695)) (node (lf 6778331173) (lf 918841536971112478) (lf 6789203541226405904404) (lf 6778331173)) (node (lf 101717040758936) (lf 7527091320773662916632) (lf 101717040758936) (lf 101717040758936)) (node (lf 1630359) (lf 100064014368822) (lf 1630359) (lf 1630359))) (node (node (lf 9887652990688889487364) (lf 3473689) (lf 8560036922513145774088) (lf 9887652990688889487364)) (node (lf 128105521225897) (lf 136352529055802) (lf 1098976176351641650) (lf 128105521225897)) (node (lf 7822338331541218279556) (lf 1008893184392396830) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709957996704) (lf 1008922871206674496) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 114910844559501) (lf 3424585) (lf 87970326347788) (lf 114910844559501)) (node (lf 105015240155279) (lf 684626312090026000) (lf 882795694166409252) (lf 105015240155279)) (node (lf 59928551661581) (lf 783718702595293224) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487591464) (lf 1004392885984198664) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 101715094446217) (lf 3178869) (lf 8781695091172493295628) (lf 101715094446217)) (node (lf 7852204083) (lf 8265042144118633463824) (lf 7231952435987167510576) (lf 7852204083)) (node (lf 132506252353743) (lf 918844280247222316) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 122608298491966) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 22541129293831) (lf 8523735103) (lf 6124949611188743929864) (lf 22541129293831)) (node (lf 88859811120685952352403462) (lf 1008898686447255592) (lf 9002947938064399990804) (lf 88859811120685952352403462)) (node (lf 69823350956091) (lf 927825091357048856) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885013) (lf 1080963974583681078) (lf 16711885013) (lf 16711885013))) (node (node (lf 43432789794823) (lf 3424553) (lf 9002812823478508863496) (lf 43432789794823)) (node (lf 90068884532267570048622626) (lf 10939777088) (lf 1098992669026058320) (lf 90068884532267570048622626)) (node (lf 44535120453641) (lf 1008893184392511518) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 8265069196502723313736) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 3424597) (lf 6567788564747913576460) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 7822131135164449013776) (lf 7010591501604692099110) (lf 8781505959783715651726)) (node (lf 61028331806735) (lf 7527172394363048755240) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063144) (lf 1004392886252634124) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3959644171) (lf 3539327) (lf 6272631653468280750094) (lf 3959644171)) (node (lf 65425170178103) (lf 8855391997673941401616) (lf 7231952437086679138354) (lf 65425170178103)) (node (lf 8855446076609906966672) (lf 1117005965339246636) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1990771) (lf 950373881590972452) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1335435) (lf 136905641205973) (lf 1071972721200316458) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 1080971122617221136) (lf 87970863218708) (lf 86441664369572064459407374)) (node (lf 135802505322663) (lf 756688304174596120) (lf 882806689282687032) (lf 135802505322663)) (node (lf 1098997070630109380) (lf 918829986595995694) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 92919001325701) (lf 3293443) (lf 666607518889443336) (lf 92919001325701)) (node (lf 57727112241161) (lf 13087260716) (lf 828753601639153702) (lf 57727112241161)) (node (lf 12819284126) (lf 8265069170114444247064) (lf 12819284126) (lf 12819284126)) (node (lf 1827027) (lf 113258154016826) (lf 1827027) (lf 1827027))) (node (node (lf 7600842263877932630150) (lf 3522869) (lf 6051171644292049518604) (lf 7600842263877932630150)) (node (lf 11068532859376786292772) (lf 1008919579315667022) (lf 8781415881189735350308) (lf 11068532859376786292772)) (node (lf 128107668971721) (lf 8855355976573503766558) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 8855446073854818779212) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080579607) (lf 3490145) (lf 7674638245168773726220) (lf 2080579607)) (node (lf 62126769446929) (lf 1116971880478507024) (lf 9002812842170206535722) (lf 62126769446929)) (node (lf 53331750412365) (lf 918829986595848236) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 116009215361044) (lf 1957999) (lf 1957999)))) (node (node (node (lf 9463472261) (lf 16577781943) (lf 1098994319367241776) (lf 9463472261)) (node (lf 15100813457) (lf 1080947480969109528) (lf 6789167512429386874900) (lf 15100813457)) (node (lf 4362543129) (lf 1008889885857513496) (lf 1071961172301676606) (lf 4362543129)) (node (lf 1777875) (lf 100059853570102) (lf 1777875) (lf 1777875))) (node (node (lf 9597722763) (lf 3293455) (lf 6493992579054663139336) (lf 9597722763)) (node (lf 101716705222823) (lf 1080971125167358006) (lf 855780696961564720) (lf 101716705222823)) (node (lf 97926681079912863791333380) (lf 756691603112132638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 109959619084352) (lf 1040479) (lf 1040479))) (node (node (lf 79724190736521) (lf 3473729) (lf 8559955859918876213260) (lf 79724190736521)) (node (lf 61027123585063) (lf 123156242088032) (lf 7010591500505180471332) (lf 61027123585063)) (node (lf 15772278987) (lf 92362869407784) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 1008922873220038740) (lf 16040911015) (lf 16040911015))) (node (node (lf 10330428896601853558792) (lf 3195245) (lf 7231979437793722482700) (lf 10330428896601853558792)) (node (lf 7717969971) (lf 79173293391888) (lf 8781695107665167712298) (lf 7717969971)) (node (lf 53331750363153) (lf 123151745237036) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080995317645164718) (lf 91270203203622) (lf 1080995317645164718) (lf 1080995317645164718)))) (node (node (node (lf 2617368583) (lf 1121531562716496056) (lf 122608298065982) (lf 2617368583)) (node (lf 125905424130181) (lf 1008895937332641822) (lf 9002812830075578630164) (lf 125905424130181)) (node (lf 1116994424628641944) (lf 9150404799263056248856) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510288981) (lf 7822338321638029361206) (lf 6510288981) (lf 6510288981))) (node (node (lf 13758472331) (lf 3408159) (lf 7231889363602151653384) (lf 13758472331)) (node (lf 8560118009301034123428) (lf 112163272884288) (lf 1044936279357980728) (lf 8560118009301034123428)) (node (lf 1630279) (lf 6715398556030482104350) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1080987063388209216) (lf 876647) (lf 876647))) (node (node (lf 114910844690577) (lf 3391821) (lf 6272631652368769122316) (lf 114910844690577)) (node (lf 96218744414351) (lf 7600743184681767469072) (lf 9003056033251550101540) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 92363272175656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404841) (lf 1004399483054063624) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 119309428072601) (lf 3408249) (lf 9003083041655174840332) (lf 119309428072601)) (node (lf 3825508373) (lf 7600977371862391160848) (lf 9002839867066505691184) (lf 3825508373)) (node (lf 132505178579145) (lf 1080973869248479276) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584161873) (lf 14966587500) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 40134926016521) (lf 8523817057) (lf 6789032397843495747592) (lf 40134926016521)) (node (lf 127005875364007) (lf 4295327779) (lf 1098959680724369428) (lf 127005875364007)) (node (lf 35738356146207) (lf 1116976278525181976) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101272217) (lf 113254932676666) (lf 15101272217) (lf 15101272217))) (node (node (lf 87420906365067) (lf 3244331) (lf 828737105475076104) (lf 87420906365067)) (node (lf 95668988559498) (lf 927851487487967304) (lf 134151156957292) (lf 95668988559498)) (node (lf 57729259970569) (lf 900806791725056030) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 8855392028460266979400) (lf 1990819) (lf 1990819))) (node (node (lf 1677893651) (lf 3359063) (lf 747674511205515276) (lf 1677893651)) (node (lf 26941189365801) (lf 711647914417700880) (lf 7674701309857208188966) (lf 26941189365801)) (node (lf 100949364644900102929432590) (lf 900812292907139112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052578913616040) (lf 950356287794053132) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671579283) (lf 878288798419763216) (lf 6789167509130851991566) (lf 10671579283)) (node (lf 93696104730989123407855638) (lf 9150593946049359642640) (lf 7231979458684443410482) (lf 93696104730989123407855638)) (node (lf 942163) (lf 1117009263874179116) (lf 942163) (lf 942163)) (node (lf 16577896691) (lf 116009483468836) (lf 16577896691) (lf 16577896691)))))))
set_option maxRecDepth 524288 in
private def p38773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1406194f329792256a5a89d70fde0fbc168911322321c2415c90d50e5e0a2c06d90eb21c2526c13888ed112a26f488a830d0fb251a244cc4f109b5204e45189c48ff7279c47647ef849243cc12394b687470e8c125890f04c1097e06d90eb0496097c3f7889904c11fbe12f83a3865e446488a80db21d6092ca66826304c24434373871f001601240269113210a15c484e87d90aae37aca5983dd07c62a2c3f790f321f61014a32432f84961c8c131425f874643cc12f94f521f5097e40982d122260ae486a872f065e0e8c879828b04961fec00780290092014412f804d210a443484e89af21c222cea5f88b2935f443484291150ae2155ca6047fb90260b4488982b921aa1cbc19783a321e6092c13387050e4a1c8c88a910d223212b43fd83dd213a26bc870820f2979227644e88f0a97b092c1338725221a445406d90eb210a15c42ab94bd296526bea62878512061b9445189ae9027036c87594f910264382a7cc24b29e6243c13386e9060922660248898a9e7036c87580c311332264842432f874643cc06d824b065e526c15c94f321f50cbe19180db21d6092ca7a90fb05720cbc86a54f783aa42caa7ac24b29e70f541eb909d2232013439182668747092c1d194f1a13a01340ba82670dd60f42a62c78505ed0e8e1d194b7a1c2275e12589d70dd21bac1e8801d0609275e1258267001a003c1e886f70609243e024908501b643ac44cc31922290e8e06d90eb0746204e1869114874722641f794ef22320f8c87d82d122260ba406d82b929360a2c875824b10261bac392825f296e0f3c88a910d0a8e00743c287d90aae0bdc84288fb01ce2254090890f0745204ea7791190e12036c875824b04ce003c0248051079e421488687f7298a183c47d889513ae210c40954ef84961c8c4008267001e0f3a44cc89921f60f8ca61911891330ba414580db21d60ae416890d52936444c397827111de226447e91150f0a0c3417b54c581760c2c17a54c38496530aa5fc5572229036e12580db21f652fca62909ca9db27a447e54df856e092c1a494ed04ca1b9c37494dea9db002c00682850dde0c0a19ec331067a4382a5cc24b001a099a19ec323067e0cf4a5c54eb8496099aa5ac24b296953a625880510e4a1362a73c4b100a21c9426d54e584961c7c13154e393ce23eaa70d085041242caa6fc285002a0c0aa5fc04d01b643ec12582670dd61c8ca5f54dd8c8e10a2a6dc4b109ba009ca6cc53d0ad9535e00b84e903361a0c29754d58cea188aa68c8b7129727644a540db8592092ca66910d29a2036c13154d386960bfa06dc04d213a01248428029001e0034256824b0dd21bac382871f0e46444c88a91190aae183c26189471296225444e88ed134a22dca6990e101760c4c06d54d386060c8c1a7834d0692445c84990d50f061cac02f82450dca09dc3fd83ef079e43caa68c2c9299f092c13054cd849601443928264a9832a341ea83d921f6431ca60826704c643ac16882b91516444aa65c791019a0c12a64c175298f20041e854c1a9824274a6290fb0592098c13086e9001a0c12a62c3d507c643cc88c94c38e4620041e8800f04cd5306026826104ce0b24375872321f652fe88c83d721e605d41e854bd818e0df43a38a8d04ce1ba4a5f8302951752f486a874706fa0a64397832315162a34007802900924214a5988b321c252fe1b394be916702ec459889511da23ec13882f507de0eec1e590f2916722cc06d54bfa22e1f3c3f98dea935322744d486e4a97b4354546837d1b3e52eea4d832f865a0cbca5cd093222e031c18354b78e0a44543c287d905ee1e7447d89e7137952d61e583cd001e1bac13354b3a10a0df48498165024a2e5aa58c24700be0ccc13954ab918652a64f788dc9df320044114bd397a652aca5485b30b3a2fba5e9cef929522f642d08bd29df352c477885a31df152c62dd85af1dd552be12894ad83f60f42a55c5c10b6a16a478954a997be2f942d38bd0a94f016c3978272a94b3af421f8c8ca947190431f81fd29430334359549f8c720712a4ec9d312b1526e86a90eb064a4382a4cc6c30cf617ac369477f820a52423bec77f0dce1df2a4bc6c30c0619cc32d50c985320a3486454958d86433633e86d4a143525485083d9219952561ee83db2131524e36185cb0a72164aa48c1f90449523e36294748a1b146c286865aa91b3e247c5865a8f7352243dc45318402009a295c5310c8614aaa45c4b10c3a1c8426e54898f161e2435954878d0607a2a42c1fb03fa009aa41c68303d51d664cc875793d625d236dc7590db61d5aa40c5350ab551fe2a08598a8fb4a3416492c0a8f74514164914a92d721b438148a5914a25aaa3cc67b0d86174436854778d8a139429c85c90b2551d62728596a8e71b0c2ee86d0a8e314e42b447bfa19e439c14e90ec860f1e3418347bd8f7e1bbc3de546f838e51b646e89ef11a151ae229868503d507b641f870283c707b432381e292df032c18245c789fa12fc2e3894913d225baa34c7850f35519e39587870f5951961b68288a8c710bc238946187760ffaa2fc3bb07d51a2623d945a8c5717f431586890c2951760fc822698bf317c21f84331ca9317e63f842f18bd516e0d18218a8b3445c88a87cb21d5030606080c50d65515e37d86e928ab0134133545382ea0f3aa28c24304b9) (ReplayFast.packedGroup 6 0x1bbc374800706c20fc487580db218e0a9488982a121f60a2c17b90f307b6446442882f487e30dac87580db218e445418b87130486097401c8f64800f000c88282f721e6118c870836b21d60c8c06d90c7048643541fc828d07e2424c1b391170e6609c447689e7137a23a436e908509ba44543c08713062e001a36ec0db218e0a341218315006a54321f8c36b21d6036c86390d5051a0bdc8798003220a0fe423190e10646090c074805f06f209bc3c688ed11de279c4f488e9112e0fc41e084dd210a00d405c825d0dba002226ec24f11b50fc612780db218e0c54a7e80c321090dae17b90f301b6431c1b583db22310dae1b586df07e2445c453911487e31e0c88a436b8006441417b90f306d613741f783f907e2435487d8355057e445c39588fb222513763948003220a0c8c17b90f301b6431c12184dd222e0d3c1aa835b21c2435484984630e5e017c05e911305f61c6c3f288ff13b223c4137828b051e53d43bb44dd8dc2000c882832305ee43cc06d90c704861ccc39590d522260d241a982c321c2424c23180bd05f623fc4ec8915078e05c41e9909d21f6214426e436ba22a229c1b59116914f000c882832305ee43cc06d90c704860d3c1aa835b21c24354849890f07f2017c47f889d04ed0dae88a8003220a0c8c17b90f301b6431c12188a713d223f448790e1069a0d2484990d500be0fe413b88f113b2272c1b5490f8486118c18894c4914f44540019105064627241b5c8770f8e1eaa17cc8770f9a1eaa001c0db218e000c87088a705f1000e00180db218e0d2c1ae90eb051a435217cc00301b6431c12182f913b223fca2a90eb051a43541b583692a110be6001828b06460bdc87980db218e090c47882f906a20d5c1ac90d52126445c147829300be1ccc87d911304ee0fbc1ed911911f7214422c42f9a982000c06d90c7048643ac14690d506d60da488b90932a0e240c49b89c5134d0bd63f887768007036c8638243000643541a8835d06d60da487590e1222e424c18487872a0e23fc48189d9126e23ac4e294bf000f0bdc87980db218e0f6c88c83d9213a090c12e8029007a443488a94592916151c3ce400386460bdc87980db218e090c48790e1222a1c4c3c2831107b2427417a83bb29c2276447f82f90006001c12e88fb04dd538612188eb11e20974000826e85eb036c86383110e26090c17a89e711d252ce12e803529c1243e17b90f301b6431c1a5836521d6445c399890f11da279c4de88e929f6445c17b90f301b6431c121911528b21c4c3c1879d04ba151c01e94b2aa23032c35954d38186534aa2ac35928aa036c863824306460d5c17c80bd2125543e43b8dd4aa1b52fc12e42f785ee43ec06d90c707be0f8484e91192a170944a645509a22e424ca83c787067602f417c550584a20f2aa81c3530e760b0c13154f990761a043b9885c9ecf01bc1424f65841e42724d7c25110020f3a4a6c995129923ee3fd88e89167094437583ce867b0afc14342f79166094406d90c704860bdc1f78403080a441486a89af11f6444c386872f0526097447489e711da0cf247dc2f70812101c47d82511eca3d9c16b950322322004a6388510e3605d441184610cf253e4310550381b6431c1f2909d041642ca4d7c0db135e431aa80c5650d650cf619e82709167036c863825111664384453c30f114d22ce06d90c71eca3d9ca6588b3210a0c6c88a48b38186081c4598304a9ff13a401354bb895a183c26048fba1d6036c86388fb051a4354145840504a20a94889873b050e01b403780171eca3d9c1e786eb1006196c42a845d0d061dea47dc8fb080a0bda47dd0eb04a2435447d8323297523ee87580db218e090c47d89e711d253fca6089af04b953fe06d90c729f70c5c88a49af807200d4a70909c91f7435487588fb05ed269e88a911728b21e0c3cd40d78172049406b48fb91f623b412880db218e090c1f794fb04de1b7c399800700be445c84989a705f226bc87049a784a2036c86383150612421487080c3134d0bde12894ff07950bd647d88ed05ee0bd436f800704e553fe12880db218e05d484e83cd10020f9488c54fd81b6431c184830521c153ee06d90c704860fbc20290d5051a09c2a7cc50d0cb61ce43bd54f78cea196aa7ac85121f553ce38d8778a9e314343bc54c181b6431ca5fc713222952cea59910ca97b01bc14354b78e86196aa59c0db218e0f641ed909d2232526e027948a90b321643228860a8d327644da54658fc20e82a2bc71f29d551563c391169127224c0044a8b912e00224d7c0c7134f0d9c183490f848a0c8c138827307f2017c88283632125236e061830491671e3c35948a7a10a083485944c3895a1c5430784c29147092ca2a4895914e236a3f7c6ad0ad91376a7b8460874712c426e426780de196a130c24b00920982131c0690509097e125826281b70e8c12580db21f653d487994c322320f8ca7840db85161fbc06d90eb04960ae416890d522261cbc12f872304ce003c014804900a24214886889521c2526c18588b2912b092c3918267001e531c879804d213a0124842805101b643ac88a8319135d097e88c825f112a43ca12fc2d122261c2415c90d50e5e0a2c3f7825f01b6092c1e183bb07ba427402682670e4a445488684ad11464384a4d878504e21b9447789e9134d228ea2b804d0496)) (q (ReplayFast.packedGroup 6 0x196aac5c83b08a6217a311c6231b99562636182391a9955de03f9576ab0f1d3403f84b90a115616aa38952a8eb1b1c08c9474ab07076c8db55818bfa184aabfc80f114d55f603f813caaf71a9c32d55799116382aabbd53b0276255c4f088c6aaeb22044428e08aae713842835571aa8e230aaa4c59b0d8253142eb85e32ade371c6e58dc912a603c4270853513de5522ab7d4c50bae371ca9d8dcaaadb13846e5556b81e2372aab4c17d2acf19dc31155659076114c42d556390be1ce432d5561892e366aa2dd45b1ba9557e6e484b91b995576a3b8dca913f00244ca889eaab7067c0e14d418c063502aacc0a50bda05a2aabc07b038d516e360849528b555564048870aaa7078c0f281ab08b15546360849128b5553e32b81e4aa9b527446b497b934225ea465c9451195552e60d88c6aa93258c2bd554793de258aaa2c8811741550e1cd8399173955063a180b321ce072603d807f186d06fe0e48631037d353e36182371a9d54fe2ef8570aa7b306c49e46238c06188aa45c60329150dae301836aaa771d34336807f09c216a428355399102381aa9bc8871c1954d64448dd0aa67191ca98c65910b554be41c875b10ad54b63b287ecaa57196c42b876d09dd54a643f8dd4aa4f132c30f4623903a188aa92c8851c051efe9b882b30f7d548e2e9948e9217274c48555218a721acaa8fc5330d65108e40c87028843108432c8422aa3b067c453551b832a54660d5867903cd545e3618d4eaa2b0294a4155138d863532a86d4850421542604d808f004d53f60f994f4a9ab180ca6a54fb8d06079aa7ac3ff29c311ac491892d93d624b26a8c5fd09721842490c9ef1241353e33f86d492ff27bc4bf863c9a8319e431147438e86353c6a88d40a98b1b0c2f4867b0da1250e4a2894293e727cc4b4c9d312d1530607194bf8bce15b2a30c07d038d4bae32a852c905b20b421a94609aa322046a84d4d8bde1b5a6a5c1870381351e08780269a8b176c2cb4d438bc61b424b5c76512d534fe03e81c09a7b12e49754a6f90da21c2536c6670b7e1b3247dc79f06ed239e4a288e68e87350447d874310b235445368a6f110e22146a58d4d0cfa1d943ad885b106e25ae4b58870924b27844924cbb9336306e4f088d4970320e4489c8370e051d0e6a087431976244c69e84531836067c5c0896913a634fc47188f092272e044b489d31a7e238ca2c47438e8635044898d509703354435f8887110a352c6a686c30cfa1b442cd85ef0bc6175c2f48b811a8a351c6a1853501e213842bd54bd8c7a23444f7897ea96f27bc49083fe9ecf1aec0f986cd132e27bc0cf848b1ecd424e84988dca96719ac35d81f3222a0862a56c6030c45522e262861ea8cb038c2e785390ad551660d188f0a8ab180c30f499f9342267a88bc23f0da90f2e0ba83caa22b51b40e1510d833e23c205ac23128b902ce059800b016944163a3842d10bd43ee03e8504a1c3061c30a50d58d0a079a866c43307fd424e4f789969ecf237410c4f65813652123cdc6850f351dfe0d8877e9a93080407f8224936b10fc4da48a78cca17f44534929928a24a24f6c99f138b26844a049c18d8608f486649b58bfa19940cf81870386234446989ef13d623744ba82190d1a18524d3c6810eda217a4bbc9ef13d9244e44382331a9523ee47d881d1a9124460c9818d004d23f636186d491f723ec3a1c743292a352a47dcd410bfa202447d8cbb046208bc1198b811836352c33286bb0d6a10fc0c3861512ea27ac469899903920e94039807d111e166c2d68d431a9a351c340876d09ca14ba47dc8fb183608f43a18d4a91f735040cf8d3f11e223744f788d1030e199421f81c291e31b0423a81f3043123b628488eb92ea236e4f5895491b30eec23548b593c225da453c615038622664ba89eb11a5225e0d381e68f3706ac0f3478181e204ea3a1cd41110e35423a0c81510361c0a394c9a111c91c3646e89ef12711b7e2a186b28dbb19dc42d43a58cd61b321d0c6750c410dae262862085eb112c33881c684bb021c47689e71151090e3a187410cb507563c687ba81af09343a194bc807b093401e84130cb61d0c7b3403d849a0a0c22c8839296d00d637b86fb2959000e06d90c706d643aca7d8002800f268446c400385ee43cc06d90c707b60f4c88c90fb01ae435400383ef00060b1447d400385ee43cc06d90c707b242741b590eb00064414191824322260a9438680351226276447594b2806b129ca32400781ae435417b90f301b6431c1e990fb07b6446400382c510a200d4859400781b6431c88a871305ee43cc1ed911907b24274003836b21d6090c88982a50fb207544ec88eb122a26d412e8029000a00f41e3910d0dc212c4390861d11321d4a0eac36b21d6445488987d901b6431c1528003220a0c8c48984a70741035e17b90f3000644141fc80db218e0dac8758323094e445414687130fba53841d089d9122500d617b90f301b6431c1ec846103aa4272003c003220a0bdc879846321c2001c1b0835f06d60bd487580db218e421418a9093024a516401a83230dba0e9448889e9116a035a36ec003220a0dac25390ea87e31c74286877a85eb000c88282f721e6118c870800706c20dac87580db218e137488a94590f021c4c18b82f511d627644e0879a85eb0dac001910505ee43cc23190e109ba) (q (ReplayFast.packedGroup 6 0x274c46448f993a623e23fec9e10ff925464f0895091ef278447b498393d6260a4afc9eb12bd24664f58918920b27ac482498593de26120b9c9ef02e524ae4f7892a926f24dc4e84993926e26ea4a7c937129d138e4ca84e2917f265445f48af932a22ba41ac9cd106926464e689f8931b279c4c6489393ce224a4c7c9e7138d22ee4f388ba906b276c41a47fd93aa1ff2372c9ab0dc926364d286e4931726b4372469d93221a724c4c98f0d39261e4c9869c930b262c34e4983931a1a7231ec9850c7926064c4863c92a3260c31e48cd930e18f2450c9810c79138e4a884e282e723340b940099142002244dc89b0011562e3978275848a09d2ac3c1a304331b0410c556f8cd61b3635d86ccaabf00741e85549900205dc20383cea91719d4a45553783f208bca83c1a7044d1a263608688aa071a14ac554f98d0654daa3ac5d328e91e6e229879a879709441e543a18c060e82261c03b0985532e1239506a98f1144a7c4263849a098a3bfc6c70efd524636394909df31c8c77c547f84a2531a879c6c528fd0c1e127830689ab12c426a44db8962136a403c607100d25be127896e82f718240bd426584960992143c24d050d0a26126828885ff093c17f46d78d861b5a368c6c30da10a161268284850709341414281849a0a02313c6030c4d188630186208c4b180c3124545896a151226bc4b109ad136625884d88b271b142c946d98d861b62277c4b309dd0c061278300860b093c1824303849e0c0a2cac6c50b29164636285908b2f1b142cb45998d8a1662863c0db218d0bde17b90f287a309441e843cf84a20f3a1e6c2510799514e1289452a8d706aca35422b8d8e08aaa2ec6c728b908963638224844f1b1c11342298d8e08a2369c67b0da551ce126950292c7093ca6549598cf651ca46ec23b01c2037436ac0271222187e0d281e481271d0c61a80930d86187c6e9955f298a371c6a68b9311ba1b5436b86470b3655bc2eb85e32a92254c6e58dc9199a27bc35e84e10a6a52444b180e90af523766a68b93298a371c0408671089a1b0c1198957199a234446b819f2a9227bc4e986d111ba256432186732a7637346e594931b9255862da9586a9271b0436194930a7203a42c8821d0f6e55846ea4d4d8d8608fc6a6555f8c3e55066e98dd111ab21f46ea461f8d8630d43a1867d222e1b543688b930466166c03d8ccd0d82187ca628d430bae371c6e48dcb0cde138429a80f10af6258c4f7895311862344283813b055e255a30fcc350e86110c3a186c30cfa445c5c98dd1073a30d403d83b70da21b541198ccd033e56ec0598f5d1b8e1d2c876866f0b36255caa088d511ae21444f089d3118e256409d850901e212dc6e5861f0b96557aaddc6c10b3651cc2e88dc91b9614d4078813b118627bc46e8963043a543c2be4957846657540e348618e8e2162309c85b10b254bc41b896a874b05f410840938c2656ac61a87430126110c6e795b5186a1d0c5c9807b15022a144308dc70b7e0e9441d8839106e36bc0d095b90d6a373440e95ba874b21846e3866b0d76570cadc83a50c72266c4f0895711aa141c0df874710be19dc0c38dccab872a0454286b51b9a438633b95c290c319ac340876d10be218441d8daf0342071c469897593d625d487055b5ab6a3742aecc1b3093208b6363822cab6f12dc06885572a7e3722049cdcf0e86110c5408a852b6a37440498dc7010256dc6e695d78cee570c40e8839106e56ee4b58858ab6f024cadd8dc681272a0454286810eda17b442f88610c96194432a8839106e149c2978721008a024c38194852b6d57560cf8ccc816b1b1c05a559bab36070a309d5ab0c26373aae9c4e70cb5574642b8809085a229e0c388a6ab9f1b1c3bf80dd027e009c0d69490ab9b038c10855cb95022a140be81990322070c0ce819f199a1b1c118877f2b61572610b86990af5571e27285d50a5d57164cc89eb12ea17f4308880910ad56f600b819aab7319ac35d81c719760e92309c42d186a1d0c5408a852b72371c04095bd08ae188c41d8dd511063744ae186131b99570e301881d0c3e215ca97871d2b83564443855bf8a7215b2adecc350e8656e46e38081085a19dc6e695bb830e184e35a85fd0cd61aec0df88d311aa27ac4f089751336184c1d284b70972166c2d28dc928e2372aadcc42d186a115c41d8dd5110656e46e854b3833e52ca311c17d030e188aadcc6810d762a04542876d2b66202440e90e11b9a25d435a818713d6229c4698999033e06fc1d28ccd00e6166c36381f90a5e192427387412b6f52243f555b591063752ad9c6810eda215a870c66b101220746e685fd0d6a4382ad8cd49004d56be01f80aaab5b056c05955ab9b9e56a6a948dd2aa4f180c4109526aaff061cabf55a781c206641085535aa6a374aad2c0dd004d568e36284e50cb556862d68dcaab3f24b446f4d498d8e3522acec5150cb51b4e36185dd0da5566e0d08daeab33202442c4d438d86350a46dc4e12902141446d895e820b23ac28140ff81fe041401355978bda02940f286570a5d5656360819f0431564e0be81beaaf3306c0e35575aaea55e4706559190da21ac381558f910e223c705553993c2255a4e2c83710ad239647289c5095554de0d38235014a0792a3ac7b728e93816a9c95371c0954e64469538922b276448a558d81ae) (ReplayFast.packedGroup 6 0x372a4f4c04509ad03de07b859b25a2543436b41b5836a27a2a86c23f25a1532633e86d0a5ef190c36852d181ee166c0498dcf25a20eb497b8dc90b624b746e352f781ee373c97b8dc70b4a372c2cd94c78a72038c2b652f781264b441d680f70b364b763b887f4a5a354d46e780f70b36024c96895611ba14b462de85ab1b8e372c6cdc0a70d021dccae345d593e615e22acc4b92b0215641fbc96112f106ee3bf814301ba03841fb41058d7212e4082958081ef03dc0dd85d50bde550246ac8d51ba534f633988fc8bab06ec25dc67d13550fdea4881f1835a009a0ddcdcf2a52373c6e992dd186a03dc968899b183619ac0f881bb00e6052469e81c0837712ec61a866b01ee07c45408a8507ee37340cc819125a2266c60d94d72b9610cc6d792f7199a06ec0cf81c083772a1454081f10332064461a866b01ee4b444cd8c1b2b9610cc6d792f7199a024c4cb9547295219dc0dd94c90baa2074aa194548bab19dc2ea8773298e372c40f861d29d614b417384df02ae366aa64c5e10b9e038c6e38dcb09c2366a97bc77f036656c26cdc9db01d203e46cd8160a5a355bc35b94c887ef30d433580930d6a577c36689990eae1854ac08809096e4bdc6e384b91b920fdc07b44bb81ee07c40498a81150a12ec048809d02a2543225dd2d1097630d433580f701261ad436689990eae1854ac08809096e4bdc6e384b929930fdc6e452f78d021dcc41ad5770a5912ee61a866b0126577c22894d71b9a36bc46881a1295220d425d52dd9ba605f47b392d1aace373225dc6770c4203dc0f895cd0422055c25d4d3d833a067ca488ccc906b07bc0fc8db7199a121c10c47f98cf61b6207bc1f10dae30d496e80f7088e374a07bc7f903e2486c07b8dcd25ba30d45408199086636bc41d8835103e53ac94783d329924b4241ac677085a4bdca2a885d07c21c74a75928e8ff330d496e8447012607c461a92dd037a05f485980a7013a024407b8dcd15022a146e98677290a1884a5695cd097b1c8426c40f79b9e30d43358d3d01ee4b7435a86cd13321d5cae740f79b9e374c07b8d3d0d6a30d433592dd085a07c404990b30d9a029c4cc899b1b8e1d5ca9c8c1b0c2a07044048639106903de6e98dcf0d6a30d433586cd012601cc69e89990eae56043fc8dc9132e551ca5481f1097a03dc6664d3d8c164b740f88093186a2a04542817d037a42cc048809d014e52146e395cd1a79579e29c85909a7b372426b8d3ca5bb07c436b92dcabcb14d42bd52dd9b9e4b74ad455e38d3215ea96ed2dd1b9d57860d6817a9a8b23ac28244bd932e2664aa387572b0212dc3fc84bd1b92371c07194650ad635140b18dcb0a6603a42bd52dd83e2024c96e84511b5e577c6e695671b6e0f2c1dd92d0abbf30d433586b5030e1b3465d94d6abbb227c4c555db84f210a2aeac6730da1573e4228614aa6b54d46e755c980a2570e39294eaab77212c4148dd4ab6b1ab443841f1847e373c0f895a8ab3714d42bc55979ece3732abbc65510b9535e0498c35085a1144acd51178caa217a864c0d10ab5351626f84e11b96042c29c85929507070453fc8992b01218613c8420906b218428347f9896e12e46e384bd8ee614aa0f8cc35046208fc6668dcf033e19aca6b815b097a37340f89576897b535c0af815b186a08fc6e78231199a067c33b84bd09761e8640e9454897730d46e486b72ade266c60d866b2a86024c61a877309961334a7584ba897b535c11f83f71b9d12ee173842d2b96559a0f8cc350cd6373435a956f132e26644cd875718360fdc6e487a103e2445c6e341f1aa8e52a42fe8c35033e1b04420812101260a2c5418a7f09e217b42ea86810ee614b46e88dcb09be14d44ed897f0af2015c07a8d452b0218540e184bb097a1fe40f847a19b9a30d425b90c88dcb1c7426a43f78bce56d20f8c7a30f4a1e84372883513160fdc44f81f12b2955de35a956f1336306c6a554d7a9ae024cab0c3ad0ede1fd2aa1c677012630d440e86232ace070c0cc842d086613646d7876b29b720ec42e54d7847e529eada8dcea22f12e4864c1872b0103de61a80f71b8e01cc0cf809301c63d9cac084b709ea51946e589db01d203e40b28d9b874e366a7b3c187186903de0398c35033e0484049828b150629fc27886810ee6571c297852b1b96137c25b89db2b0203d407b8d45805a060404389a511552a2e272852694db164c6e549f98082011431049ef80ce196a4f5c04d0c4927a60d7802693cf15642bc954712b9278602794da92d71d6c4b549db8d7a57222e3c4ad0b8d276611895ce93ab16a4abb49d38016535a4e8c6832b2d27363309560938f19ac7b349b58d8226d217cc72b05f126fe217945e93770e34aa149ad8d8a351235dc6bb14d926ae3619116867b093419e49a1852e43224a2c29f294d086e360821a84df091413743c784920f1a139c24504e509de122827684e3091413842fb848e0bea25fc4ad097d130625684c08c2f17f430b457b8d7a15ea30ac5fd0c2918462fe8610843f1b0410f42178d82085a10ec6c1043921ee35f887a8b031af42c0457f8d7a15fa2bcc6bd0af115f635e857c926b251449a491f928a247a4c3c9a1130d23364d088cc9137276444d48ad93b222b24d2c9e9151525264f48948919f27a4467499593d226fa4b0c9d312c1241e4e989069193)))) (q (q (ReplayFast.packedGroup 6 0x24c5408a8513c21dc4263817d12ae37244e889d30b3656ac3418455134e432632c81ea93a72a14540809313c21dc46e684c712ae37240be86830d6a197c297852b09be139425b8dcb2b02167c29a89732a8e15e43cf87ea93a3024c34186b50cbe08bc11d8ccd172616e436689971332551c3ab92d1296e56024abc5df13a5131e0498683098e07944e88657034e2e4c2978ccd0bbe547a263c0930d061ad432f8a81150a08bc11d8ccd172643246e485df2aba14bc295864f09ca139c2638dcb2b2216b4366895712d2267288cc1a703d527860498dcd0d6a197c3a194d713c254a40be8193299e44642cd94472b57374c4079597ab2e1852a23c59b012605f434186b50cbe2a04542876d288e14b425b95a1ab02565e3ab89990d9955ae31c857aa88f064c32a86490c9e13a427395b31222521440d87412b221b7a88cc17d01261a0c6e686b50cbe55ac6e98445101e18543ab89df22321d1cadd51199b92024c341852f0a561394a4d8dcb0b3e44649ad82ab288d55ae3b6852f0a561954a4d95b2aa53373432f86b529ae27846e480930d0607940d38ccd2a5217b48648b9293c31d0c6e6809315022a142ef956b02fa274c3a3876d1ba6203c22286150eae277cadd49d3831a14ac4e984c713c2037c488556b8bbe54a634181e50cae14bc3b69552a9af024c6e6822f047633345c994d72a3f3724864c5b90cbe1ad436689972a8e52a486494d98ba6372c29a80f10af618e410b81f31b6d43262dc865f0d6a1b344cb954725a2266404986830a52432425b95971ba529b60788a6ca9af024c11d8b931b9a177c86495a8a92712dca4950c981261a0c35a865f0eda432429786cd09ca5682968c4e52ad64b42a5bc4b70a59432604986830eda14bc2958655096e57127b3c4b72191374624381f32b0d35163cd821101be009c304817b0cb620dc1e64c3581be536236ac1a90da9255e295852f0992137c32484e9290a547c2bd48d58d32085a2eec4e50bed03de3b788588127177407b8b93186a374446a8093292a53146e98dc711fa1b5c03e86730b36178c6e68dc90d72203c6a24093812656aa311c6030d661884108804b0aca57d2049c623186a374446a80930ede559c40e867710b2215c0be8db7085a1144a6b88251b5e23446ea81a109120eeca5b46239b9e3734ad4862301ee2e4c46a86811b8e16fcae746238d6a03dc5c988d501262a0454289570b3616fc2dc85ad1b8e37246e587712a52139429c8dd30a4e164431184c70f5e1ecc48949579ece1ad46e886cd1332266c3ab861512ae57f64078dd292af2354049876f12ad37462ee8c350cd619c46e794951ba523566e885dd294e525446a48ed89721ae44769580abf7123caca55f990121852af6c1a108660712af4c04b09b10e9606883a4aba3306caf555c7817e039a6a2c5e30bae37246e584b909c2351430855b18ba6571a3fcc5e90ff12a0e27080f12bd654e428349758cf623f2367c04f0421177661a89751b8e19bc07b8b9300fa1774541859b0d9e374cad88dcf0bae08cc6e58ccd2af31384078819f088e55e4af555b1ab521b3ead885dd1506166cae78dcf0bc61b3c35c8dc88d9f1774049876f0bfa30d44ba8dc70cde2a0c2cd80f717261b3c2eb82330c46372c66688250d7a1384078819f2bd95666356856e92eb177454185e91b9e25d4ad4554184f620fc3a249758bba2a0c2f489751b9d276e068856e8bbb5504a5382330bb9255e61a8665183622d4a6b95990c29188e0498c352ba2217c0d095e88bbb56c461a8ccd01ee17746e48a83294e37442cd8b930cca1ae43118dc700fa12e44ab8825107636bc6ea84951b6e07cc433945b11c21ca4a9c89f50a121f3443d4957986a03dc5c9807d0cca33340cf8a830d9e166cae887470a1257bc4ad8809112a216c21689568c4717746e486b9186a067c54194a70d9e37442cd80f71726024c2e887731b96574429a80f1107636bc6ea84950f4a57e22eeca83294e37442cd80f7172630d42ee85cb1b8e372c03e866f09c2188c6e987490a0e254ca54954713b608cc6664623a94e08cc54194a70bba371c2e58dcb09c230d433780f7172601f4367859b199a067c07895eb1836188c0e049db833e03c44ed55f9843a15f4af9c96911c5574661a95d110bd577eac886b292eb2a0c2cd80930ee625d442c95df2b63550c6e649759506166c40e89751b99565e3ab9493901e184288bd1170a592a0ead895f32baa3734a498dc90d7253146e384b901ee30d45c9807d2992374c3388233199a067cacb8a82a92756c411995b12be657546e685fd0da2190c61a80f7172653146e3807d2992374c3388ccd0d82067c6ea8829088e524c4ab55f7913206faaedc4992bb557d606080e6abe756c46e894c911a9557607480f12ab955b629f87af0b21524e46894a912fe524cab655f1808202b2af7c50911d723ac30855ed92a257ae470896713b523a644988e8abd311446d755b1a94e373cad88dc72bd23734aa195a8abd303dc5c985bf2b52573e049876f12e9572e31c8504ab6356c4ad5458fa912163c2a255c789ca164aad8c0f71b9e2e4c04987732a8637344ba85b90b5a37246e595778a725586106856caa87082cab34975986a19ac35a95df0d9a21644ba8998aa6b068421981c6a5a3137c27292d0aa1b13842bd52d1abca) (ReplayFast.packedGroup 6 0x3fc298c1ad045608a40d88530820f04040838026aca751740d681f90c8e06c411482110c4202fc0258026812307f40fd809d0122009ab28c0bf023d13d62df84f493b35724170416982ce05a407089d8ac9f191c32b852cac9b0c5c98b564b8dee208ab17c0a72c5d5926849956eac8f567c23555a581c25692b0dc5ed02d557860ff95e0835b06b4a2e545f8c2a586ca2f5645862a0c6c92856438ea6021cb1bc8af137158d6b1a96371ba107c60d881f0ac830424114563f821208aab1ec5e50dad58d60d19634ac7707ec2a286b2ac7307eca8256378e52249a1fbc6b909720fda474c05d11d158d6243882cac671854b0d83eaac6346941879396ac5f1dc42f6852aac5b0c2418a9194ab7b002cade551d809a445639194ea93cb003400e819a93bf1ad4a8e4739891e52ca27cc6690e7113ce2fe84f312e625f43ab897f112a277c0e284f9109518ae0cf91152b291566086816889eb01f4adc41058d7214d408287d50ab113ce2fe862b0c2e13d40e288d1112a25fc4f284f289eb13d427f897f13ba212a39cc6630ce2329a28fc6b90c29144628f85110cb51cde39c87370cb558ae35a8614ac5332ac3358f3cac4f1c8c411562587762eb2b11c1a10385588625c9580ac3f175c36b561d904621c2200c401068221eab0dc97b123958662f186d6ab8b122441995c4a11f4474847812f23d9585e27285d30a5d5856054844f0356520ab09c4cd03320e82489d5b32a5e244ab08d0932b51583e03d81beac1b1a043b68526ac171cec1445609801a02b2b03c7731bc5581608c8598ac071e341b08302ac031c8441141c18382071caffc3d508d557f60c38433038557ee2269556ab9f36a443f8daaab8b0eec0e183ff12422342addc7b70b9a1652ad7c0652b5d56de02283a289e713cc42555ab80fe04eaad4c6b50d99566e24880ef043955ae245821aa98f0124a7554a79316253425f48d581e223542be545b8ee6217aa04c0f1042d30f60f995fa898f131c61e866b1bf5131e332865f187d024e26380930cfe23f4049823d098d0446100811104494fde277865aa66f03c4a8643f78c220fdc2af4dd58d7252041fb86109ba712dc2b74dcfaad6085a6e6d4a90435372e39084d4898f024c2638dcf032a559cad44dc981be08426e3c4e50b212e4e0d481e494db02540d489d08a1312e496d44c78a12529c2638a6d1b9d2a060c98685139a1154a8f881b0cb2192c328883903d61d04ac880951222521436f4a6d9b9a1ad40be865f14da18543ab899915021b32542c53513092a066e3859b0b7e16942d88b931b96531c6e44a6d8126064c0be8dc71b9a2a045428809101e374c34289cd2a5e1d0ca6788710d5a21acac8896b0e4e083c25b84d70ada56042f385cd12f22e4c6e5949d00fe13842cd85048a13529c2638dcf0a1229b26dbc6450cb207926d7c5e70fe929b6049945b2b5237346e38a6d1b9212e435a865f2b5618444b989210e8636dc049879b1b5e10c41dd959b102a206c1e6825f09aa37549fb9337091220cc42883fd05265022ad5cdcd2bfa20246e38a6d2b37024c5408a850d0a54bc43886b110d65644108896b04c21c9ca87c04b09ad29b60498a6d28b756a46a2c68508aa547c666c65903cd29b6ad48d45172616fc6db809315022a14342879b199a36bc40a83bb079a29b40d381f9292207940bd821100c202fc07280269a8b57342f380e30d5e15b2666cdb701261e6c6d783bb0d0a1d0c5408a8510e254bc35186b110d65644ae6821112d60f345c980e504c2215c3938a6d00fe196432a856729220bdc0308d448a1337342638dc71b9e529ca878dc909721ad432f85b10d9a26643ab86111012266ca9c89972952024c5408a85045e08ec6668b931b6e07cc28487432bfa273634284550c25142625c8093139a01fc6e9850928b61d1ca818daeaa1f371c6e686b50cbe024c117823b199a2e4c2df86bb132e2664a5495470eae566c4048611096e51c46e584e101e215ec2bf86992a1e086aacdc09304762e4c1178ccd10e236dc356820d03e615b46ea85cd091e372caaec0f1043554a6270959aaa3f1a143b7845510bd53663b7845510b1535e11694b7821e04540135493908e4b82a38c5cd28e1511e22a92d18146078a902c1a71a921dfc488476b8ed61c0a4e8c68508aa07a24abc7250745131ea538dcf1b9a131c4e889572b5130d62dc86cc93a7177c61a495795022a1404980a1012e52140548743014a1db44e981cb03ae24444ab8859134e1b1ca48881b0c9620e406495de93a71db404995031b5e2a145409485042236dc1dd89d301ce007405f950514da069ca484a6d9b5e36dc6ea848913c3127c96649d38eda540ca4285df01be1fac3fa8027075e06940bd87b50f620f343a088032b6527465408a850126028404b948501521d0c0528b9300e61ad432f822f03b633344ab8dd313a237242dc86cd132e26644d194a92a8e1d5c46592d129b2274c40784450c2246dcadb942093a72e4c06880e7026e031405f8a6c93a333345c985df2aba27442d68dcb09ca51dc29c85910ada1edc06f811a93a31ad432f86cd1332268c3ab88cb026e0344a49857092af33345c9809315022a143b6950310b2269c6d788151036192c3288839086256446ea86b30e06125429f85431b960474078849f2409131e6e686b50cbe)) (q (ReplayFast.packedGroup 6 0x3242c75499847e526244bc22f112d5d56033850f09dd279e29a89e6aea714d4b4e5641846207e4b20575190fe2d22a98c6852a615d3e33b9454ae9b19cca2a574b896212cc37986ed0cf617ac2938529014e1ddaa98d53121a9499e25884b501c615ba91ad22b24ce0f4c91a57498f761662b94c6530d6542ee2f69732934342ecb9489a126160a8c86b57478ede0b92ba2c5e72e715d0eba093a7062e4e2aba0c30906224f6aaaec48f2ab95cfe2e69738ae7b166cb0697392e775cec2cf85b115fd5cee58685a515f95ce625884b50ad1433e33c90ceae6f12d4302973583f21acab99c4b1096602943418528ae635cbc446888716995cbe579887f15f55cb625884b50add5cae8cc91bb061a461ab94d0bb21da4cb41489370ac1b12c4259960cae070b34b815723ae46220c4478afb0e055c9e33b8620ae4b1a1430284b3107606ac32d5611ac220862b91c70315d622145a15721a4260f6c905571f911221f45a1571d95be12e4573571b96322c2c25c8b308207040c2a08592ae33176411f86d68c3b174c54544698c3a136a233c4690d36119a3b5c7630ed51e2639a87890e050d9e063878d06cd5c5e2da8eb8ae2b1b143618ee31daa167c76557138f6a1ec4381571195f62bac43f8af2ae1f128413c8426ae1b3b7476b887f1db55c2e43f8d0aa01b3a24741887f1d0d3f8e39d82b70e3e099400582849ed33ba43d38ed29eb31e4c3814945848a25127abcf591fc63ff414f8f569eb340347ac82931ed1403614882ab201956be0a795aeae13093c18286f9004d5c1e06182feae0b32e44438cb0ae071c7c0248264ae03194c320820d03cd5bde7de8fdf062e3f2a80ed01d1fe952360328162a03b193c32886530c825bdca464f7ba03a3dec1888f94a03b0c3c18d901c9fcf3ddc7f3831320015bfe813831920b55bf64438d8e94f329e453b9508adf707ccaca56f98e3e0b4c0218264adcf0b1cb7356b98ca2194c36396b899eb11dc67a56f78636417ab7ac2d90fd20eda6ebc5571bad5bce35186a10f621e4ab78c73b050d5bbe3638ac715f6123c52956ed9a0a12e467f56eb88ea2efab74c0f11f315b0e36396c32dd25b04b5ed6bd1a195ba6b6186c719d2395c805c48f1c7d402680590271fd60a3c804500badd23f8c150900aadd30a541468ff0adcf1cecb72c065050d5b8e36396b72dc6125c2468cf2adc71b1c686848b1d115b867118e2910fe389ab6fc73f05055b660348280ad6f5adcb6c56dd892e3a22b6dd6db20123d7c1488feaadb75b6c14682971ead5b6e7ac82a31fc51e763c1879cadb31b1cb6c8e1b09063382b6cc6c708ea11dc67256d78aee519ab6ac041015d5b4e0328284ada31cec14256cfad9e5b447f182a520195b4614c828d1ff95b3e7f5903705264022b66c057010d5b2e43f8d72ad93199c75b56c38d8e5b0cb63c48308fa11dc67356c38d8e5b0c723847519e15b0e363847108f633f265ec6c7197a1b1cb618cbf2d8b123c6ba56c38d8e11d423b8cc4ad8312542448cf2ad7f1b1c70b8ce3091e38a2b5ec4871d115aee39f8284ad73128424f8351084d5ade363848108fe11cc67e56b580b609d2b59c7cf0e561d4ab56c05f06825ab2b58c065004d1ff63fe8988997b357c65e96af89063592b56c73304e55aae4cb95a98cbe56a26bbc54f1aed5aa613996a78ea65a964c988f4ad47018408e50578e7e098a1fec3fd20ae409c1528ff0ad431a1442f43fd87fa40dc1548fea87fb0a841578ffc87f70ff431d83fa81631a0434280b0a9a300dc25f94d101b15146017945086cf0d9c181569f810e253c458569d89c216942bd53f9ad32498c9a083d927f15a6e1ef83d526455a66b4c925b07be4ce2b4cc3d307aa48c2b4bd69707be0f5499d5697a68a0f649fd4eeb8b6e3baab4ac5a10b4e3bba775c5ab0b7a3baa3d0c6770f415a4e3d984eb0b215a462678568808b147438e804509b520d63408834ad1f08f43fc568d8cae14540f243f78cc20fda849c62d0c721b348498218acd719e404d819703c9569e0ca86790c4252b439095a70422573406e84d9014a1b540f250cf832a18824eac0f113a942ee86782a505320ac485d50cfacd60aac14990ceacd759ac85f568ba50e4a7414992d2ad13210c94b41d383a602aab43c29305324c9ab42c7d50e0e1e62acbc65f2b2d5a0e46589a2ac23197cb0856818b961b42b3fc78d09b959f618c93b2acf70d84b37567992fa247c1f65677a6424d8c1869330aceb45c49b18319266159ce1a7966eace3258c3c6896f0d6559be3c68300acdb0c4490f566b853e4c0a950c48504d64a8296cd2d907a64a2a9fec2cb299d4cf699e93fd06220c3c8d753fda6760c4c8b1533da73a4c4c18d9184a4bf497c99e93cf06124cea99ec30d06224c8a92fd39d27120c5c989522ba7fa497c99e83e32455497e1f083df24bd4ff69fe925707ca4ccab34d66922c60c248cb5669861e0c2c9915667a30a4e2418a9312accb208443856638afa598634586ccacbf1dc4b0b565d93721d4ab2dc7f50b121fb2b2cc04d00a2188204ec09d05c201240b54d478bbe1fd2348c8e312d2238436080f109c22544348857a836306b4b29945d03f208a40cc81b11a8d595e2cb85950cae1abc116436b8cea0daa266c4cd0c415956023804b0c4117563d384e10a6a175443d40ff835a) (q (ReplayFast.packedGroup 6 0x404488587b8b563ad2c3cc6af042161de275865ab0eb013c29450c98c8a4322c39c0e92ad5613e068984eb0e30e9c13c82dcb0df5d14577586d8b4a3b42c35c447088a3082c34c44d30cf35bc43f8d74b0cb12e46534469809e11a2c31c31b258d618640789b4b05f11ecc17585f8e4a136ac2ec93711e9616e0d5849ead5f11d4b5758598c4212f4a565755aeaa196ac2bc04d299d61564ca89c8b0a7068c23d821c899b1a0c0cb84ccb0a30944126842ab09f05840b580e90b3615eab63c4832d8d61362f387f0b09711d42418e9087370e6c1c68d8cb09304343db89acb08f13842ce8504b08b1e7ca945843891638a2c20c255251160fe2f6852eb07b5cac1898319271560ee0cf946f042d60e60308026868b237c471892d1216119c1a283b904d2109ac1bc5672a1d60d6a55813aafcb5f9410d58338bce15c2b87d70f084960c63768026b05f11fc70740918bce0242267c4cf0c4d60b62f38166af0314e42e7856c971326ecbc0839b171160ae0f9955c8123038c1d695cd012205aaa94c59d2a5160a626290ce9727569c33c8195219e07f40fd84d1004e54245c958278c921acac12c44b0c55608e02285709b9b373449c4b5b96b616bc2e08c8496b72d6c2d38b5eb04317b43fa581f89c257ca805c495201560762228d74b03712e4c0b58198a6a5fd2c0bc6630d721842c0ac0a92cbd574e41f95d2abe703c429a95f2b0270e646c6581184f20ea417249f993f207a2c07c1ab089e07a2c03c68304760654b0996f5219e12c4c03580d835602a42279486b0170e345c35809889e4b42c03d4852b4d60163a68eb8b00719cc10594acb003175caea57ff874e1282bfec7b70b2957ce10e95f32fe95fee3c88544aff30e2409c57f781e204e2bfac5a30af54cde2da8535266d5fce03982e0afe319cca5654ff896653fabf7c5d71bf15fb62da813cafd7230c09d57e9918604e2bdcc6732caa5ee2bf3c48308fe386abf2d4ab027118ce3608632afc73afcad88ed48c6714d407885a32efe085c319898311bd5f8613d8426a943528417f57df8a6a0232beec94500b60972bedd7db07160e546d257db9c660e047014d559aaa0e043a157d9904252b2bebc96912f15f56bea8e8309063aaabeac475091e3b8abe9c73f05c95f461218286af9f1bb437987748a8312d42a08910ae931bcc25986f9096a5d22be6c255267d5f2e00580e6af8f02fcbe357c9835610a2be3c06102355f162148421107a0f42b0dc0a52c355f0e613807f16c1255e0288956aa97552c09d57c1809a0992bdfd41b27aa5ef618c91b2af7705d41e8428185020a0c0368242af7319cca5684bd2eb15ede28c89f909b15ed63ca839701aa468abd9c0cd0605157e4b186b28abb1574345855eaf6319143238426af5f1c9445145858b0a1aca274c6450c8e109204cc4e9013214b2bd6c0f10af55eae03080aaaf5332b425c8c8eaf4f4b84bd2d21f037a42da0d7c421085206bc1e85429a7b650943e79428af471c8402583a2af43067ca04579fad2e4994919841987a6497220bc419082e196abcec6410d655e6e06180e6af33095499357978e460992bc6d4d52f1906ee4708c1b03755e463db810d0b29597639294c6895f12bcb2e46ff907a1bfcbc8575d830e203c28f56c18ba65b02a6ec64529b953e62e9975c957f4814a7c4abd957a2afc01345dd8a5a177429557958b0617dabc9c065015d5e4627295a3020606d2bc7c5950b3213942fd578da9d2189a5ecc5b117b15b8e33c96e29c8b07cc722578b81de086abc4c4e917d95e1e175846caf0b1adcadc578393f20792b63c47b08ea391aae1d6c72b8633f2bc0c9bb07261d0abbfc53501e2085caf9857a87370e6c1ca8742aaff1ae4abf577d8322066401342f588ea067cb7d946d05e95dee66e8df901e22e82bbcc3050dd253aabbbc4b30c0a196ab1dc01d0c1258ea30fc679031e187aa01d40324da0f74a1e46d5a19e19e425e96e28a2f191c36a405385a2145c029577586960d2421457738c7e19340f25677acee5dcc18b830927855dce9f98311272d59e6b3c851eaee346943079132a71f4e3c18c830b27714e3e9f48313271d5dbe37486ef0ef55db60d2817a999b1914666576b835201c2bb4c6b1042115661d585db0ab15d9e12f872310e15d960fe8541019d5d8e8a0912d062e44cabb0c251049a109abafc64b0c0e0f44213567d861659f2aa7c6432a9d570e23a95c297db14bc294871d074523ae030803f015d16862dd85b70b422fb2046c5fd0d72260a045c8eb0a0500060458001011923b62d9874911d95d763db8dc6acd7433cb71966b097943ce0d580a3089e07aa089c11321e55bd60d4809703c95b8e0ca94acac971ba4b2556c18f6e523ab5fc1b3093208aab10c1b309325172afdc6b92c41570e238847719e102763b880a70bda58bc170809d2b85569e11d95a6837719c4afd415582aa06ea902c231240923b633088ec82bb0574b7a569588fa5b02b46d6e32d7d58a62d5969483a701040e955978d6a565aacdc6432d19180627c962889c7068cacd41738c0205ca257c4af09c511a63908468ab5f0b04ad756e386465b8a9fec04327f9534e12794d2aeb7061c33586b50c2a25cca549594ab43197c35a95a0aeb319cc3105757847a545aa93c6752a4d1dfe118877ea9ef180ca7b458f8d66) (ReplayFast.packedGroup 6 0x3c4c5b81372b52085c26892dd31660e843cf839d0a6e5aac4438667911e3d0a29bc5df0eda1faa1cecf01110e3ada10bcea5110e3a0209bc0f130d255b434281210d82151c4cb899b134652a4c4b8dcf11aa54e4465846f0cce07cc2688dd106f260ac23a82170bfa197c35a8e5715ea2be4714819d0c72261441d8453085214cc29b82791aea04dc75f89a71dce1e8c1ce97f7027600ac03981e902fa565cb5795a08ccf265cc4b88d530d255b4b63883b08a6205c33389a72d3a120cbaac88f1d5d5abe38a880d294d5a7674487a51d09205ebf388771d11199e4cb956d312e205cc3496c708a620ec23781ab085209e433344d1891e11d42438edd09a2395a96ec21d043618c496e48d5aa8e52a446a4667932e625caa380f109c2199cb4e85331346232cbaa96af2b570e64ad557559346232c4cd9539026e357a40bd84b1cf51346229883b08de06ac21484250d0a180c86796e330520654268881707a207a400b80af04f209ecb469754ad8f5b1c8058e888743238c1d089690c5a15fa09bc07f026e14140688dd2b0d355b408198c7316a16b4c3458b582063b4c4438f38b0d3040cc629869132e56a4c5998b9110e62d2c63ceb1110e3a1ac34c0f103e660acc34821ab18b52a4c15989730d311d477455c3ad8e570ab15c65f2c555bd632f9868abf71984afd48eb827e23aab5bc6832de95a36b5b968caf671e44bd9552baa5e54aa279c66f09e52a065408d44820b169c0824a79814629e2348c5a90d2117562ce85d4abdf1984af748db8b3a236a2e3c0310b8d55b610986c902420902aaec48f03e603c42d6955d212655b2c59c6673165630e31b887ab16716fc07898b2b18314ec3c955578886555ac5ed8bd317f221c4478c04b17b2f3c4418bcaad5762f444185c31daa5aac76e58bd9da23b64c5dc5ad2d5762c4b5558b99e8a60a478658b7832a559ac5acedb30523af2c59c4e12ad962c62d69896b15f625c49c58ad830e565ac55c6bb0b5a3beac54c76f10bd35e641c885e970b2e1403e8d78b14f1c7c45158a58ec2217a267d115099e53aa901d125025e480ac51c6090c0e0f3ac50cee911063b92c4fc8d1038d61eea3b835b2b0561b6c3d986d1d7561ee2de987ab13b40b4359589b80360084259811b0b2562663b28858b12f551ca5480f12bc7087410d86392bc562560cf821cabcf1b1429c85cd304e579abfcc447086a314a3b3c0ef2ff11d763b3875caf370124bcd58938d06593c0f44e3f8c8e10aa245c48b1c7d1d763ae8702b1235214359588f978262362d68eb4b10b62145e085c31d75622e2b785710a7217e2c44c5bf0b4a2f12c43c1ab089e5c3ac42c5bf0b7a2f2ac39c5df0ad1173e08685cf0a721652c34c6b50c215fde2d697f6b03b14e42e6856cb0230e4c1cc8742b01f01cc0f457158ee2149aa90c6c52a41373e2d680f12a8e52a434d86971b9d598e2688620ab7714e4add5661929226ca46ac0f111aa18e42bf437983e60de2adcc07f0a0d560e29c85c91b8d040e444888d10fe040c773557f8c06558630388228cd301f409d450380fa3c2a081c88d10fe040c5e785031daa53e476585b90cd153e629c85cd2ac119a6446887f0a063b547448103179e084c36482410cd23b2c35b86cd132e2664a5487571ba2395cabf86ad29f23afc43796e31dba203cc0d54f983e653e4ad898731c5155fe33486b70d9a26643ab895f0d8a082c101820d0126035443888092afe1acc299855b096e433c76e981b1d7e1a0c2e9980d09ca14a4c0e9582aaff180c7c78edd0ba6606c75f4503911a21fc744888d10fe19a40818bcf03e63d9c76580f10b5a084c364824104160834b1a8e570a0614ccadc82170c7215ecaa389972b523b7486784c5096e55fc75f55b9a95255b44cb84e12b523afc1b58edc8a07223443f866903e63d9c76580f10b5a15bc2b684b70bbe3afc270956d0436122c714957f133654e4a9d85030a0a35d43a38073089e6042abfc4e10b5a21fc44686690d9a56a43458edd2d3a19e44b395392a7614146ba8073301d55b647194a912d2265cb30857aaad73bec1b58f2c938f122c4e34f678b5a1adc36689972952551c7b34c358d6e30d296ec68d0d993d9e29a89df81e2373a4e3c38305d60d1a37fc9972add0e8647194a912d2265cb31437981de55aa081c10310fe223472b96351d11040e11d810310fe2234444884119023b2c773973115ee038c2f394c10ae21a9c35086ad0a7a14ec43888090e42111c0f68edd1032134430c8703036a20fc39b865b0e7a1faa0f6c18713bd040e11d887f111a32040cf887f111a222477386b70cd23a240f981031c520eac0f683a11d7e16c436689972952551c10c821708de03a422395b9010235d413c83790f3e1edca948ed4874321fc44688891dce0eac0cf86b70cd217b437f8ed50a6a167c22386cd2b72265c4cc899b00e652a44af8c1b042e556c074817d02ca3d9c1d041ed90fe223476e81ed1d7e16c425c81872b4107b6446887f1dba067c4448ee70d9207b237fc4e53091040e446887f1d12067c57b88412e62222477386b70a8e1b244e3859b0b625c542cf8ebf1daa1394ab681031dba07b696e98692afd040e27281030c0619d4a939613036a1bfc0f694f6a5bb0eb42f692dcb107067c223957eb0db16f4c365881874e61fe0838160b0fb))))) (q (q (q (ReplayFast.packedGroup 6 0x488a3cecf9f1f4264441f8921b2432153c3ce4283a8e647847cf8fa10e76643cb7382832de201b484b832306920d5402a8855241e4884c888311243604ac2bb94ca88bf0b1422e94e531a61cecc86990b0e361dec3fc96f12d6e117a3fcd90d0e761c6c3bb877b0ff21f94a3995230fd2102c1ec91e725164a5494788770aee641ac89d1e725160cdc94145c58aee1712c88c7e90a221df2c87c647082201b2c86c85132170f641ee9296b2131a8c43859079e723b544468f32b1ef3b4479788871e6d634e16294e507b24a02c50d8a131a2634c444887d1dc5276e39d806c88bb0b1494d845d31ee10144ed92bab1ef1cec38f8287001609924edc71f13b6099222ed211250a117442898f680db035c143806d0cb51176908928525360b1422e840507b24aea22ed2110e760a1c22e96b70ef61c6cc7bc3e52591512616286450cb2213ca24841331ee079422e5449909e196432282c528920794230590589fa153cc81c4bf129a270c3cc590182ae0edaa24d20d058a213cb7c928108b210241ec929c858b0b5c162929a8fc71f4c3f187dd28915c5eb8b8bc8b1ff3ae42d48eceb1fb005400680aeb1f7005400680aab1f3103c42782db08b11e763e4879cb1ef104cb7358f5af560184a9b811cb1e7078429280b2a99702f4a6580fd117e2402b11c4392c45087607c81a3043951863379460b1e31a0ca7f8027012e14a2c77c6b70b7255bac76c833034663ae0f98867077653d2c74c0612ca1639e4af87570749639603096d4b1c708c4a4858e183660464bf4c1f9045959ae07888d52fd157deafb95fa972719e4c03823b172659aac6fc4032a09636602e80888bbb63642ee85faac4b58945dc58dd89ce14b2c6dc7212bd16366340867d0bf5635e29f8598b1ab005c00e811eb1436284c6a8885111e3d2ac6acf47110e3d32c69d8d11dce21fc76f58d19102222c4468f48b143628477058cfaa0a0f2c0bb81e49b27633c6c98d8f1106365ac67d8cf1b2221f46c658cf90fe22246ca5683ad0604e26aacd55070e0e346d25831849660c413258cd8e6e19e441158cb818e0bfabc1c679032e5e0ac64c80107990e9625c95fb074a156aa50c1f90d8e0bfcb558d490c9a5282c16c0e33059631e11f8d3c972708ec5c94423acca108c43858c58e0e1cbc28087d70ea562e63858945097e25244774da383b602aa38cc7191292368ac5ac49d28b962ae3c78304b123078c0f581930c9a194c0d49890b133166cb0857378d8e5cdac42c839106e1c0c3a09898b0d31a1442d58298e3e0992c07c05f065a09cabfbd32526860a64983522da45a0f749a457e783f208a2bd4d2972416183c94656c784864fdab57c44118bd5aae3c78300ab735c4c3f64a8baa8e52a44ef45c98b922a2aac9c6bd0d6e2a12ab6d7a9193519a62df8668a9f3195c11245cf8f6e173a96ec21d043618e431d86990d3616044f9887a874316b4c5883a12127265c96e4da1846651724edc04d24220f74964872304be01248a5804d24220f5495e83dd25921c8c6d092a7017601449608043215200a414582d10572276c962929b1152251c27f870b00b6373e0448da3830e13026d0c04d242205c41248051258201248a58043215200a4006825f05160b4415c92c5253613fc385872f00b6034c1398d9f86460bfa069c4ad11de23cc4a489a5115e12fc069808695eb003c00683050dee0f424edc051258212b402190a9009a4844014824907aa05c495e88930572016c94d49c780561c1c2ab890b89fe12fa365d505079a005c3788288837320a435f86711b3e544c5c788fd298a19cc6ce961f1b4616d425c807d1b4217f435c984709c2254c4aa954712fe1d5c99b95fb198e06e4270807d11b61414068895b112a07e4ac9821089a3369c43e8daa873b07cc23a821a86db134409b8121020655b41ce86cb03e662dc04994f90f4656a42e198851dce51dcac18867091e03a43cf821b11c6239c48589f7138e21ec712882510662bd40d5836c8f473b744418ed886db114c1b64539801e0f42268d56d09a2265ca5487a31ba21a144d188cb133654e44cc8757026e0484c5b809329f22bd40d5883b08a6540c42d87471012276cc42853893b720eca3b95a306da1dcc3b0860904c65d7a29cc5391b9e220c1cb8edd2b2e5bd40be84b703d201cc4ed813c9b9f07cc7738ed91d76123c32f86b52b2e424c0be980f0a0d2bd672b88831ca508660d5883b04311e8e09b86cb9d12220ca7c8e8486db51dcac1836d06de10a2268c13702060e76a7c98a0826f61a4ab681370b5a16fc2e184d10f460e74365888708ea07cc2e185bf0b5a2bd4c558f370d121db4a548d4712720df457cc42f09550e762d6839c8f4761a4ab681370b5a16fc2e184d1132e52a43d188871ba22bd677d8f371cce205e3b695028f4761a4ab681370b5a16fc2e1839d09a339fc75a8ed10eda540c76a8e4d1ba2239c4fb848710ce20cc43d879f0a6d08662299760826f55b4c348137043256a42688887316e3cb2268d8b71d990866ab68137042e61a44cb899b295254e426881f31ba2086431886390f46221c733888f2a063cdc3a3876f0eda361cadc8efa8f4752a46e88ed51c9a220ca818ed10e8e1dbc3b68d6b2b723ad2268c1371cfe0e764438e9e842f085c24784751da9085e73f84831d3d04deab698690242) (ReplayFast.packedGroup 6 0x4bfca4992f8b253598436d4fdfb24e647cc94992d1fbe3f7495a83092526083c024921f2bea039c88a801d25fe64bc1ee92d4b25b0c5c18692831f8e3f14024820f01ce57d400e9115325e64b4954592f900a0f42c96d20f07ba4ae2c94d927323e4a9c9638311250a0124073801d041e484402494c7222a1bac96483d107ba4aeac93d92706320c4c9535927a56a0c2c963591fa296455c18691489e4f54dcac38f15821212725f4c0a3309d20b6c93992d32522fa4bab8c9b1d3220b4691888d05ea3c8c03e94c51de908e611c96be905b2234791823332522fa44168e2d071264bc64d844b1d3211cc4ba8ef500fa222c793961f0dae3c542cd80f3323d20b64168233325920b674c9621325e64a45f48e6308e2326c0d0844b105a248449c8def32630e4c2555929911a64a4791592f9a9e64b64468f22b2571dfcad24625a99a1892c94cd4d324f222c7935925837e54f6a9e84aa9cd711d40f98e6aabc7259446f95e2adfb5bf46cb51178d02445aa2dc68110761144a2d55f1abe202b401f8210adab27bcb6a5917b22e57eab5fc1092d7d53ce41d86852a0653cc42d5921832a19e40f4584f8d0a6482a40c4e10a6a613ca404fc1834620cc24a8fc0b24713842d4857eb24311540f5591f8276232449f84aab23b1274a9b591b845e069ca4881f90d0a43540f28455323323ac108591792e6551ca94591590ae216c3b58456b0071dccc70557d8b5254321c7c38f2af95e2e39b87788ecf39dca5587669cef11fcbc54e7589561c348864e6f80fa5184254813a9ca71e8440e867710b6215c22b871d19db1d8cae04c5d98ba39bc6768e529cd710fc722c1870c5533b64438e7698bb64546768e531cee120c62e8e6b322e220473a881d30053176729975718ba10fc0c386651c8a18aac8bd75718ba394ca4a8d3d1cea618473559159cee08cc7299495110239d25fcc19f08922fe2c87c71d10ad643634280dd01c2642c04795091222069486a590b8a2e07aac83c48d0f4e219c43d549f897216c4afd897912fa527444a949f0a096386340852eaf831c8cbe058d38cb614540f558cd84a20934210490b8e16242ac51c22f2921611613996a50ea157ce241819f2be560be2628568af8716c4ad4559b8152520aac3c1a731c51df63be82d705b2078aa8bc0652da951be0d382249f831a4410f4f59896e433a708c19301c20842707c393143d2e265c4809307230e446b8839717050e461c7839117953676064811e99cf452c09190a899bf36747078ce708e6337a707c47108f233826d4c94f116202126d3c4ff29a136960fc8a5314a252124f7c1a913dd367623a982e9b330c4c9884c2f8a26019c2774b8f9c2e338c2438e108b0b118c19883f91c1d160ea4485830a89088e1118584837336945c78c2f047a06e25c7cb8f1b49331e40489b4971f06e41198cc7033e08fc5c78093087e366423a88f111c252a460d893928c212ac6ce839f298a369a268c07d05e906e60dc84d097f7222c04941b9ac322fec2689517185e06e46d544d1a92a13446d44bfba92a36a25fcc07b0cca51bcb7d4bf7859a53925fac5b5097257ba5f5c02d0e1213fc30784c117c359843aa4bd583be073c32d4bc78592097a01ec281082200f25dbc1a7045e52440fc810f022a244410880e7007e07940f1868508b12eae0d58424974720ec0d5868530d2547c214842528fe542c13e800f015e07a25c2c01728fd2dde5e38b6188ba2fd44438bfa88bb3f045bb8bb708ea07cc7ac975717c22d84b7d819f11be238447194a9125a306c4b48939170a2fe4a64859b17f622144338bf7298a175c5ea8beb0cde138421f81c108d611b429a9529095611741dd82e9065215ec3cf837d17562e8c07494cb84f20dd2a53c5d729913f069108fc0a89301bc14252218cfa486e11988fc843b11e4255870d04393d665fd8f5917ee22145e351e1836636827f0c49931c1025e0d4809729053d665e391e117f63d647f051e197f62f1cb0c8fe1910e2fd27e1c1f3121d3d667ac8be11a8619f47e04f59976e53145ea8233047a2ddc5b084750cde067cb7d843f11c2238ca548c1b12d224e40e384ab07e20df47ac8fc1970a2fe27acd4c90ede175c3f6984517d5321e270866f033e1b0446888952952551caca95290d2a21d643a8980970b22045fd490f885e2394ac34903830e10ccafb479d895a529a3bbc5430f261ac4067445f8c0a181c35386a91eb10fc61f8845d970a020403d8bd487e35f0c64342c58e3a136a141c54f09fa12fa036c2c528921174a7283f10506240c22f879d0e76214442a877707ca4b5c7f0806c8eef3ef43bb406d880a01b23cec79d250e101422c479d88be1cec1f2846108b206ac2028fcf25ae1c6c3ce877a92070a0c94e890310a24a94a7283e52501240ea7292811f823f0c481846108b206ac1f292a50e362004c66877a9207118422c81ab0f3b1a0cacd865a8eef01b4202928688bf3f3420298a2850753949059213241a1014141921e87e30b14a24845d29ca117c905920d243e51cc8f08f9f1f421cecc8787130f3a0a14032806f212e196c017885532220fc490d921909fa04ac2a784bf129625c42e292210fca1ddc3fcc6e90f7517163e485c48f3b0a0c20592170e263e7c7d0873b321e0c8c1a48355241e4884188890f1206204c3ce885107b6)) (q (ReplayFast.packedGroup 6 0x649c953991f0fb2445495c88cf05160aec167929925561cbc4238751136226cc3fd8949301e47ac09f80611fbe02b4b71820f0a8e617c90784c3255d233e02194ce8e27062c9fe928283173f7418b871306220c6c7e392a72292062c853803f029e233c16a83b7075e1f0c19181d12b1a02bc05988eb00aa019c03281d703c2196c94c966d2d3e5354149872f308a21041ec845908124aa2b4fc7e52d51563601f92a7029e0b540e883af06460edc3e18fc71fba13c4ac680e7040e083cc3d98db31ea4a648f5969f256663ccbd141d180c6074405558f586ae63d2c6dc2d5007e093403295af03a20784be8840508265db4bbb8026ab1b13c495382d5029e0ebc19183b70f863f1c7ee8015018a02fcc7d95b123d607440eb81e12f465354b4f92992fa2090c209865b185e5632bd1c7e50a2a01b432d82692d5363e41bd558d86461f0c3a3958d25325a7e149872f00be5aa2ac6c3550fd5147601f80b331f613c428e80e732824ac62a384be919f094cc9d88cf1afb0f7cb3648cf86220c6c455c20f2291062e188831b2292062cca6833c83170c5c18892a704a6062cca0802f0636452438988ab05ae35f41db88cf02ae13f495848cf805e1c4c1db83b1024205040ab88cf23d64ac414882830a9e4a644a5835512e2171495b4d7d8f861f943f492b725621e0cc8248ab86220c6c455993e919f04840a0815723d64ac402b969f050522aea6a87d529aa22ac0c583110636452418b92a70e26094cca084ff055600bc039820f2cda233c15f92990e5e016c38c8752919f1184aa986831ace35fc4408d7c9157094c0c5994109fe0aac01783110636452418b92a71f8e3f744208853109a1f5436d820f2cda1c641ec805b25524a64aa482bf080a56320c5c3110636452418b92a71f8e1c4c7ee88ab031606dc103820f2cda06f495588cf25721c84a7f94d50faa5e8cc6d8565328f21bc35958db9082535401798db09e21b6cca389b902420504457808700ae47aabd1c45b08c20fbc15f92990e5e016cac588f5132663143a992b109e2159caf454ff85ae214423048cf86220c6c8a4820f07ca59b2455c20f32a1062e188831b22920cf4188831b2292012c0178317254e3f1c7ee83d907ca653495492b910de081c0c580c10d66015c2b291eb0282039a0c5c86f2a92094402584b100e6081c06086b30aca636cbd180e709e2182c0a080891156233c0c5816d135e5694a7f840500e1654615582a705224acc03692aab29b094c1ef993ab293081c3595941b2924a32c9dd28906224aaabd3c32f2a3a1c8c88a94c7051600a40288043329a649cca08bf7056e0b24ca892b5243e4bbcc9d92f92f4e4a8c12380bb095a1cbc02d808911521fec44996b502e20fbca7792d4b2a30c4c90792af25664aac94c84ff138e06f402d994f929e22c4044594d851644acc8f915722a241cc5fb82b705921c448aa9147229a13fc397805b037a022445588b1329725244c984bf0f2a1d4aca3c009328e2074bd14fdd9f8a0c447ee5949a5de0c44957566dacda483aca3d1490622455aa6ad2b306224be226cc71d0747012c26c94d507451c664d989b90e3222bc04459458e5e6112ca1c2d503ae1182c9fd14925720f9419ec20f241d0026004993f061e0cf2004c0091fbe4ff4ca0d0b70626429ac9fd28306264a4ac9ed7bb295e084230dd28b06ae479a004c0090c360c4cc9cc30f252564de38488430e9d64ce32a8856a927221c603461b80124a0c19ec31b2569002619e94930c36255c7ef992d062621044ab802b00e64bbc0048723178e2fdc19797a725f264ec14582b70e164a8c397805b106b1d54b1b808880130c4c90f895725de01cc97f80090c1e1c7c5bb993901aa20d4b278681059207946c0807b19250cf630d89571fbe0cf4c96d51d11461c14c96433d867a186ca4988411fbe255c95792b532661c445fb832f05160adc5f0433d8c36255c957802b1fbe0b245e394cf0dce1c1438f8723325a0ebc00592b3256a4ae4907832309fe155cc5c83dd25324aa4202833c801312b405d8247005601cc3078b7701aa130c4a78bc703c6324c03a817f001164ce03981e3256a483c95c92ab255e06f42ab860f1925524e7ef861b326601cc5fb99370e0a1c94c96949305921184aa9868332720c4c90792b925664abc307855709fe3bb2c9cd2ff25de64ec90f860f1dda03545bb592d97ee00ac026992d299e0a2c15b8be106264be4977993b25461cbc02d8755136626e44a488af097e03540434be1a56a4acc9579299138e13fc3978be0a92701cca49593797ee01cc4518bc729d60144a49d4930626483c95c993587c64aaaa49c1e329264bfcbd392ef243e183c6555933aa3a1c8c77c8bc732660c4c970921f07aa4b52c99d20f25560f54954461b80e63f7c30d8723326a64cc5e38bf7326e0c4c9598849255564de97c884925c164d639186772cb253aac99c7232a3a3f7c88a8bc704be59640f194c3056e1914323842718be4aac18992e09de70b2442c461bb2663f7c7799939326e5e34c9a8bf70cea186c5ed993b0626155c957593ba5f213fc977593997ce64de33b99349de703547799935af1a5ebca2a4ef38cea19e433b8c9900fa3bcac99cfdf2f1a64b6c96804d11461c7ca6782c9292564b602683132572228c38f94cf25660b2442392aaa927) (q (ReplayFast.packedGroup 6 0x451c3978333066a44740a3907300620a7c0b9433780d2453c19b911d0676456439f87e7291a0a1219bc747096e5b640a3814d081641cc295915308764532034c33106720cdc8a3915920ae447202cc0010e8e12dc19e83130316451403492810302479c1d98059086a0cecc8992952dbe0ebc205814f02ae64ec851928f0a5610ee1598d76886b01643a384b7075e053c0ab928f0a56153c715405980b206048f380bd0e221e14191835106aa4a2c94a87c50876153c2aa854d251e10d40ab820f24164a54395928b00b23edc7dd84b7095a091c26088ab2f52133c29089b1131e263423288650f55148685192950e564a2c3a7875310820acc944846108b2554c2028683250e21dc2318e90899f3ef47dc803f10de57d2232c24729c6263c4c682fb0f56118c23288790ff910ee388843b097d0ece0c5833d0626451403492810e22151c1d9832306a20d5494592950876016425f443b8f0a10d621a89468767151c19e818b00020c4c8a287110f0a038c10783b324161f0c01d9902886b263c17c418182820d4c1d74069867a0c4c3c2830d048e062c39780690302428c14f843b098652c41768335066205ca0c0c0690e5e062c19e8313228a00043a3814f03024a240a783af078a479c19183b7007e07441348fbd1f721c443c2820f2922482c21a85470a9e039c94798fd0fce1484289837b0cb612be207849e886b017c05e8269095a091c3ce84bf0fee251c3fd8893296209dc0b681712d160fbc1e743c5807e053c05f88eb06b663d4ac180e683030c4c8a2803f0e5e1d1c25b842d053a10eca5891e7017e23ac03097ab01ce1a0c10788970b920472034c18b067a0c4c8a280598076271a000c33d0626062c000803100762f8402c8313061a0b2c1e2405986260c342ff90a880030cf4189830d031600043978059250a452c94d80490572133a02cc0010e5e0cf4189818103160cf418687850626000402c872f095e015c395828b0e2245149409295057e0d54c9d806905064a3c3f38157076901a64a788b1011206f44e340598e561cbc3888059095e10d48a291e725024a540a0806906a659442c4928f0fae641221ac72f03030b2415b929f228e012488a92a5041e0f8c90640598e5e4a148a591ed2536092c02480bf00d20ae488a92bd25920f8c1eb94c724224aec3768175004d0006145833d06260c340c58181086a0004942914b0bfe4a6c02483c50572445495e92c9108e2fac10792108003060421a828b0e220cf41898001056e1a3c8a391e90eaa012405f81411366039c4a492b08003062c0c08435095e0a2c388833d06261e141868247228a479c940814100d20afc1a9993b2ca2000425f894d137221243aa40018ae645148f38fb71f761c44256854f0f2a083c9478753241616244d889b3137206f494a898f131a2524457800131b21ea42608089027220bc306805912fe230a0c0c28b08761c44256833d0626091c0c580bd2962209c4d889b31372252445784c1097e151c41884af00ae02244498181118e0adc5f0d145138f083c90548c7a28e083c906483185160cf4186818b250a4a6c7ef82bb02425b34854482785161c44389c7d50ea51a3e16482b7253e451c4238049222a4a92257c4af214a0adc85144af85820b2c940443b8e2223bcca588f4886b0a2c25784c30e220cf4189830d03160f142ff82cb05aa10ecc9d8547097e251c4a687fb137209c421a87548bff4a148a58043059e133e88a92bd041e4b241f19210895f0a2c388833d06261e14186824703160bb41998335066205cc1e287d50ea626cc4a484bf0a8e153c21d8fdf22960544961443b859645148f3803f029e571a1e2d0a3215241cc1648049215a445410790b907c6425a0b9c711095a016c21d89b1136626e43fd898d1126252445796b50bfe0a0c48584c10112021c0d083c510621e542a68665030204e446188c92a8e05cc2be868f095e18f221dc05b0e2212b43aa8753318a1e54485879d128e253c41387fb112622c4b5a8089010e06841e2843b02720ffc49288c689871cbc27f80310e2262e44a287952d4d0cf64e392ab099e4abc261818b25065e9c5f082cf0592429cc938713067a647a5f0d2b90e2213c4a67825f001e013402186eb0e3e483c85392b31156251c3fd92a8938f062c94189c72f4e4ae4a67804d07c6483a4e3c28b099e4abc388818b2506271cbd38bf727fa0adc95c92b3214e4a64423872f17c22fac19e9148938f062c94184cf255e1c4426184f10516649c953991f0092445495c94c70e3e4acc3ec88470db626cc4a4833d115700eca5d44cf8316572494144c383164a0c26195c9255d130e0c592830986133c4e382c9214e12dcbd392b91f8e64b445549c7899e062c94189c717ee4aca4e3c18b2506615c26190a703164a0ca6692af241e09848a489c7128e1feca67800f065e097c95c86eb1f8e4aa61ee92a9079e0fbc202929923d7016c397829f04e93f1ec9a920e899f062c9419927323e0124a679927323e083c0c59283324e647c02484c3214e483c38992af29d2133cc2f471383164a0cc93991f00924a9c88a92b90e1e1c4c4a689b91f8e64d27eec71f298d3f1e14582b905a24a64959872f09fe1f643a94713805a062c9419927323e012488a92b90e1e52ec27f94572565130e0c5928300865be495987070e26) (ReplayFast.packedGroup 6 0x319c1d6879518d901b614d806d06aa4a02036c28b05660ec43f2929080d30f141d740638e5e0a7402f8333308901661aa96ba80ab0014000833d062657248a892db00924454978820f07c64862002c001067a0c4c186818b000a01548a8947b29990156a6382610e4a51f2002c0550e0e1e147dc8fbd250a4514946804b00d20014947856701ce083c00e80b7018a02fc06091e700b2018c14582bf25021cbc199894511ea264c03684f10e2501b626b84bd2fe261642fd85f30c861f9c2cc4063876e0ebc3e187e706464a54395806d25160d44940805f00c60a7c2789845097a5a2202cd28f2146146402c406d85f22724a7682fb08c664bc943400580d2012c7de8fb9000a428c16a81d100da4a0403295af015e0784287865b08265f42036c2d5075e0f148f383b7009607443eb87070f0a01b44de89b100de13c4c7e80e70a8e1e62037c05f0e5e02f419184b100de09dc47788f529da24dc17d96d7252a0d64945993708c64a5c943872104a22004b89406f8e5e1d3c42082d507de1162036d1e700be1cbc05e83230ff6538c4c7827705f601b4b6b929480db0d64945822b2d2a121c2388d0c800b1f5c034804b0e0e1e1400291e7017e039c2a3806d00de4a04c6289b3132a1e6207dc72b0ea626c43fd8335128901be15f818080db0a2c14f81812501001603980e9017a015c095800480d31c1c3c28121029e05040ab90a323ce4a3c05e80570fae00160029295067615dca33806d01f9001685191e70a02018c94082bf00ae02f47db8fbb1f7a3ee421683550e7e5b7c14283ef08261014208840b00de4a1c94599130cb6118c32e82fb11fe240448a9469115a22fc07e80fb0aea085403486e10e5a0f1c4bf800502e223440e1808480d3012c3a7993710824a5c390861908c2083cb5b84da80c71cbc14f87532d4a52c202ac06900aa4514948806325190cde3e487330aee03f43d6806d926e2302031d28505ae133c9478fbd1f721e1403183b7075e1f0c3f28323252a083c0368733040e05b4437929709b21c3c2a38799137a263c3d687ab0aee21dc30d4283b0ba09da0b6c04b2a0257d2031d28505ae133c9478073024205048f380bd00ae018c3e187e5252a0cec2bb80fd118224dc3d68733041e01b2031c16d05ae018c10788510efa146caa940638e3a018a0b6c71d29fe018e10780e30745015614192c12cba452a000c33d06260c340c5800100aa018c0b6828322963f74962428385922fdc130915482db00c438884ad0f0a4a148a2929105ae133c947854f09fa0a0c4a3894d1296538c4e18971095e0edc1d8812102820c8c8f380bd09860cdc2e282fb036e05b494a83592516118c94394ff07a2201443844af8f861e62031c05500020cf4189830d0316018c942914532764a44257920b037a12fc94082c328e6479c261928f099f1fa4c8044c380ae00c438884fd050604ac6d444bfa41606f41899145061a4a14018871100b60a6c25f928f09fa653c14144bfa4163ef47dc815707aa4a1c1d988010a7210d2257c18b00c60cf418984ce866f091c05e80571125018e000833d0626018c8aa820f0092445497d92df07c64872031c33d06263f745fb991e80ab000419e8313061a015403190a920e65c0c85a4063adf24ff4962405583160cf41868313000201a43888785250a45148519291029e00fc16c80550a4a018c1e297ab041e225cbe3406383160004948833d0f0a1c4418692850626451402a8523251e153c27882d9007e053c256824723ce02f419b80630156072c0d581a524165b9c01d9281097e017c4a3889302e25414943433783160004948833d061a4a14189914505b20cdc0a783b6866f00040c59291067a1e14388830d250a0c4c8a280550a4a3ee428a8fbd0cb61cdc8f38523251e0b6401f814f0f861f9494a85770676083c9058ccd066e00ec940851d0e66251c4c787ac80ab0b6401f814f1f7a3ee42568247016602bc475801700aa01940d491e7041e4a0486a80bd0666482c666877d007664443e187e5251e4a542bb87330f5a272c44e889b135209dc0b887f707de0f3c9434069895e3ee47de9285228a428c94882d5007e053c0e898f3076e0ebc1e28069016602bc032969f13dd01a63b699432f45000619e8313061a062c00084f109fe13ec261806900b30164257c4af04c2533c0219072895f0b2416790a880b33ee47de9285228a428c947805905aa00fc1db83af016602bc47581d10fce078403298a306f612bc4f744c38986133e10791448987130c107914a89874ff4107907288cb19e4a2a4069800213fc19e830d031601a4905909727fa4842034c18b067a0c4c0349145000213fc851803f09f60c34942805932764a3c7de8fb908770ecc21ac86f2bea158cca443b387c64a5a034c00109fe0cf418697a700d20ecc1f192bc876701a49fe83e3215901a696493fd217101660a781572165000619e8313061a062c0008059250a09848a54059800201641308068866f053c03295af050e02bc0d594fa80d30cf4000805900d20c8c38883130f0a5e9ca6793fd22b60134839912b1156251c3fd898f128a451c1a88355229e0be48ac4069862601a413094cf27fa097c00590730dce0a148a38173853e130a034c4b700d209842b883af0bce0ec2034c2ed06261e14186824704c201a41d783b1066e)))) (q (q (ReplayFast.packedGroup 6 0x5faa037d221087501a621d802f0e86024c0378525111e221c7058a9f153a3114c5b84531c0236d40348cdd0a9a378c3b685551bde37140d1847b03e6243cb08837d070e166c2cf8dab0fe61edc6fc455588f6351c6e2837d1f8515360d1847b0e8615346f78dc503e6243cb088387302216946d58ba10b9e37e22a6c5b12c2207cc6e2452580de00bc049843b085a2a5c54d8e07187e22142298e031b6601a4290ccd7074636fa28ec1d7293614b2034c685045e07e40d395371e4e524427a81e50422127405e8069176e1db46a344f5834e08bca489537031a064ca5b849c817b069c117949103f264640f2406f805e06dc27a8e0708ae024c21d8a9715362214701883b21c237ec06281b7017a00bc3a1842d0a362024428885304ae25cc4be8977112a070caad81bf0c76335c039807b01022e6c6ee82312c2e58846f9806f320e36fa12bce030e86147c30b8de91b7e39ac23b8cd70a3a12ac49d893d1232306c1f681bf04ae0aac03d80811736171c6ee82310bc24bca28ec37d302236bc5cd451b952e2a6c8708dfb018a1d0cad98dbf1bba11dc04095f7037e37a460d8871127a1ab4287c4ab298260445cd44f5805e024c21d8743085a223c4438e0b153e2a742878db51076020c27a897d0a364384700451b8cd61ad4afc851889eb10ec0498887005e143c6da808309ea33740d98743085a250c44a81bf00f62e8411880b52c4211bc03783870955146635a866b2b66378c040949f037e37bc60d887113361ab435d94c11741143e0db83ef08ad13d6049866b085a020caad84d991a252a48868dc4899f125441981a131d5132ea7083fa8987174c6e344bf8de21dea25ecdef10fa37aa257c6b917e910ee01784610876024a231cdcd095510eebab8e04878f03c446a97ea867b22640e2422b8e9a57ba02ac07b03e660ea017c055005e0cf422880932aea08ac1e3888123c233721e3d1e119b508ae19e8451089e00bc2168093298a0f1c1158673082508ae622819f0126378c1098d430da226ac2cd85d7174208acbbd84a702ad0f1e0498881188637840cf8d4d173e518446894a9187a370a19ec02f2eae116c049802f0cfa486c13b833d078e302466a81a10cca061cb1188d119ba332c490883328c50f1e216845b012600bc13b83c7082731147008dc50823199473543c78cfa486c4d5833d110a0e8c6de8b911b8230cca628d431b7236ec03e8902874720cc0d1847b31d50cf66188db1199219947358dac85f70eeca7e42778cfa550c47e422b9742378c6f7981f1bf1062e44588851c19060670488811c1500be0498055085a38142288455031600bc44788871b6a382c3b78dc51c0a221c041866b2c46306c49e88d31232234449589210342223c705847128c60eeca598467137e12ac41283fb19ba202419295b310ae01bc6f186772c8238045d086b509e900be0498e0503160a2c54c8a951c0e36cc06286bf110a20cc23e81a11c0602f46df94630776219c491892729ea2464003869503ea07dc4df83e72bda233438b802f11d251420abc07d2a96518202ac22b03020154bab845a80ab08ac049818100aa10b4227840d081e09dc4458881188a024c0ab949709be57542cd8e0b298a60042f785e31bc637e45d08def071201f40798535027655c42bd41579c020bec0c38e0b298a17bc2f18de31742055c6f742fb81261b5c23798610466337213bc0930646310c13b8dff030e38344428e09298a378419e82fb0dad0cf611984a085f7221470485d70bc637dc6f687a7322d09deaea949709be166c70688851c1253142eb85ef1bc237dc5cf807d0f4e03cc2bf83892ae204ea115c0930302381210ac4ab13da56a20c5c093187e221c622418188a20154191849c82af01f4afb40858d6e1b3202ac05508a20214a4a8233093d021602a809308aa1144216806f010a381c02a8451085a1154049806f010a36cc61f88851c0602f40628156817b30fc33784c71bba1e8440e84cb14de02f20abc8330342070c07ec8d11242518c6df40c582fa061cab38dfa817b30fc54b8a9b0cba19bc2638ddd103a244a042c093111e221c705876f075202143f640b78d6e55ba042cdb5188a068433580930106070c60d899b11a2248454e8a9f0f621ed43db87411bf23714a3188252b66394c6f18e010b4a56a2041c17d030e559c700406f8372221c6d5405580aa573c0dc405580aa01b6702809280ab024c0368881110a3824a628de100de336cbab842d1886370c337819f221a39ac4708dff18360154aea406f8932353c22d406d88de5d5c22d84991c1a311466e8dc51116618417a8e0b1c025314aea8de30bde01f45d040558bde17a45cf94611bc100167128e33110e38ea000c18b067a0c4c02a914500024a34025800532760c349428fbd1f72083c905806d251e055c21d406d86264514107920b040e0c349428fbd1f7202dc851806d23ce0504041406da41600b40de84b10626451418692851f7a3ee405e8057025601bc159829b00da4a4494092950e3a1cec126833b0aee564407e86b3117a159445695e909e2021205bc20f2416081c7de8fb9029e020e05b816c80df482c0398057025606f401681e3010622a445d806f016f21bc1d9406f817a0c4c8a2830d250a3ef47dc80c10d6605b42b2806f05d603f42b985770a8a522494a406f983e) (q (ReplayFast.packedGroup 6 0x184caeb8809136a11722e2cb530ae717bca6444c7898e09dc02244c78b92104c02294c9012622142b984c700fa0114a6484130126221426385c51bfa149621f85248b8b104c022867d0126120ca64802f0bae2a4454986171be1131e02285eb098d15ce20980450cfa024c24194c90b3604842a3802f0ae657cc2e298970c5a23443068a89150e376c2fa8617998e184a306c413008a024c44294c51bfa17fe21f81872ab517aea6285d71bb1172620980450b9253140498045110a5d5c62045c9808a1724bab8c368b931724209804529925d5c61d80930bae221462045c98b6a4cdc4b688e71196024c0788413008a19f4017888530a656ac1ce87430b9220ec42f876f1b81172602297571861146e0228e0d19b617246ff95d50bd63824a6285ef0bae178c6f08b9f1bee37b428d85c5012517ae2e78e0c8bc319bc69f45c99c1a172470485cf910a024a2e4c045012653146f086612eae310c7358dc28b8b1384af945899a9a01122bbc97f12e6606a2b2c0f10b5213840cf95d128c11486a3694608a375d5c621450faeae0112284d6592229133e337807d1505131e0228ddf28f237d2209c0450cfa486c66e9757188a067c04989ab17422a7454f802f098e104c42d86131b8a20ec7058475221a36d424f839f11c210e49ea8c1b076e5184b034413808a19f490d8cdd2eae104c04944c7808a19f490d8cdd2eae024c017885908272074209426784ce5b1a045c66109721674270808a80db0d34c654045810601b43428045005e133c12b84c7316e08ec0498887153e2a74700990d0c262a0440d87410e86564421e84f51bde143cc4880a513d214246f1450f84761abc2a18e1104222444047990a89eb14eca6044c7899e131c017806d01061a1412b8045316e024c4438a9f153a2e8470086130e8256a4404886d132e565ca54817d1b8a225c66e8dd106f20e746da8dab01d25dec3cd87b131ae1b1429f8203304d133e022958f0125131e267859b010601b4342802f134e1db4263865510b2149c297881d103656da267c0450aca221c04944c7ae7200bc03680830d0a269c3b685370caa20dc42c87f50a5e206c054804501260ebc4438a9d2e2502f62dc9610808b024c0228db31c0a381c041842f005e2a5c54d80bd2a6e14820dcd51f0ede0ea4c4287b10fd902f6342849f09ea225a022ce0715362a5c041802f035602f40dc80931c0a15dc44286851076540cc348dfb1c06095c3a387650eda202440a87412e26377423484c70f3607a411d820d00e601145cd84af1bd214ec2b744c78356542c107842704fa0da41ae8777122111a6a81876d107661a40d584251746542c11d879a817b0c8c04181ab1c0e00bc6df848d0126381444286851076540cc348e0304ae1dbc3b68743065e35546ee843d017a2e6c11d946b0f365b4c062d50b084d02f6090807f075e439c9ea90252da6128405e9009024201fcb6a80c487d703c4c5998b12125095e41c875b10bd072648c88d281fb10cc26740c5a1ce434414690c28107020c0498e07110a380c61f8a9b152e3814017843f018a03dc30986450a3503160498083187e15dc263886f1536381454b85771c0e2214701802f01fa269c6fd843f018a3774287885f0c7e190432385890e8220240e48dbf03f21acc2348b9b00fa06fc46989190eae26fc1f582571b660ee4bf044698462638c90a8d49021611a410798330a89162643681c903f2522435987ed0fd614fc29d85f3029a638a287ca9b152e1d6c3b787410e8602040df95f71b7e306c6f48477127a14ec28740fd9c0a0314412883b1b66068407e96228a332484a314083812615dc2638e05110e223c6228e011c16162421f80830b8a2e8428c88092b2e15942d686810eda18746fc4519953a00bc54f808301ee184c3a186450a3117164438a9d111e382c0178a9f188a020c70085c52b2e202442c896b0b8f21ac43845c58b363114041843f1c02104c66e85c504624854107914d0aa215c46f745898126221c622888f1c1615dc70084c71c0a00bc25b85890b8b1ad421f80832b4256044be88952c46070c6da819d1076269c6f185650b4a638c0858df88b13024c4438577082633722bbce05005e1e842588577110e223c54e95d71c1515de70287a1096200bc54b8e072bae54922bac6f1107e0f442124565974216fc6f145558062242a2a6d53d28c113669bc82a526dd10ee0f98462870f12e446d41c99b7e335c7358dfa82af01040cd4069809e135a017c09300d25d5c017406f83425182017c069087652541c3888500de19f40178743085a12ec11984d91a86550c0ab8cd1199e302466a80810a49055e21d8069292a01bc216802f0cfa0e1c44294c90b3612ec11984d91a86550c2eb87430906055c5bb8b5317322e5c5ca8661033e020464381c682af1d0cc0881c902ae30dc6ec8ddb033e625c332989e82af055c61d80f1312e230cad54157833e055c0788de51be214960c395f689b3377c66c8c41173a067ca3088d1295244346e0438780de10ec034842d1bc6525425d82332eae2e8466e8c45033e1364a30406f80d210ec017809300de37143a19495299253142cd85d10bd62e844dd823d0466311466e977b221a01ecc1a406f887600bc3a1888500de5254a6494c50b3617442f58cd9047a37d44dd8b9d09063104078989700f6) (ReplayFast.packedGroup 6 0x1fcc51e88bb168620bc433853503e61af437c86fd0e021bcc37686b9011a237cb91868930562cd455d8a1d08a620eca8190bb30d21d1c5818809011522ee13288ad106207cc23a87f316221ea459a9745143a03c4b96973901a2166cbf28393153522b61328083115a1b1cb9292211576009437e83cf034e004c3769537314612741b1835707762a6ca75925e915b488451e4893910a2922418c26514c6020cbab8a2a84cb224c132888714d50996456847503e6221c44788bb1062004c37e80250dda5844ad481a313322b0c3ab8b492e4a114c41d951f30d20f441328a7d101210f4b15904107b23fc245dc7f30b3616942d6973d160a5ccc50f48ad810622ae4438a489127223c44386c701061bf4012883116922924b9e9725034e08bca9b98a3079e2b0c237849d021210bc1dd8a29042a4b2c1cc845514f9020e25886f90dfa1c0437986ed11264884b9180830cd6221c4188b490f425cf4ad4899b1836061cacb95a12c462024561883b2b665c6cba2972d041a22c2041c893244220bc37e87010dda1be4379889324425c8c59a85fd0cca2d0c45587f3160613840db86bd0026006c4568abb0106287405685a900fa22c445d80030be60834b9648bb943a2d0c3f986f900421bcc00d8aa70f82047c3d380f3212922c60d980210036588408f949081072d0c3f986f900421bcc11896bf01060c1455387c105d61e9c95b48ad968611dc0d08833130224a42f548ab88ee12c425986810eda1eb42968abb00e6068421c8833038e234444ec9210bd522662f4960c87d712c43d083eb1626226458743eb89621e8425a83eb113a5d140718b2b313215aa44ec4b10f42287c5bb8899ae7a58421f5c7f30042006c09085ad01e20fac09b811d2b5247c458085df165502162cf8084912722643f98893082220c244cc7f314d6224e443888510ce224c88681f311be23844718c1b11922264208882e9133221435e84b10cfa53244d5859b1132287c3d0889d16562c144ac97df1625226635e84b1298a21e444c889d142614d43d0808d16c122760cf80f11cdd226635e84b115fa1e8429a808d1601224e2588a6314ca1e8425d8805298a296c4ff8a570a36295243cc67d1a8521962f6960c88271144209483189621e84598482f89621e84594482780fa18f23fbc3bb08e24fd23e4c83b0f911fce57187f30fee2c7a3f9c7f3146e2b8c258801300362c94442888116422c8c6a694c5292a20143d08a1515fe02b41198b0d159a2c6c03e8a5908ee2fe425c8a752206171424f48058bc65ce23fec07d21051fce3f98ae30fef221c59247f3aeae2c7a3ebd22b246a0f541ec93488f931b0c33e97768f5b20ec36381b32eed1ea637e87010dda1be437997228d471aa4351865a8f3b1e7418a830f27191e768cd830923111df61da8279076d1dde6028d3901e23cda3a7d165230e0c448dd46cdad061b32396ce3708e63aaa392c31b26491c5e23a8eae8e27095499244cf833e133a387d1bd10924762131c35304c50cde3c183368dc31c2427f88aa8d2b0b3cbcb433d8cc20cf4afd4691824a41ca347d19922ca0c248c3467f817e5f2cb28466daa1e01a4108463d89c212e429a98472b0a15ea2e7c6bd0b3a13842fe86b9097222844bf863d12be254c4b485ce8cbb5a5c93242e785ba582c173462d89324782147c28f27b1186e35985632be9185ea4487c08b8b20ec22885c48c2320ec3b7860d88a2217a2f5c1a1077643322ecc4b921f5172608598e28b8b19f4c5444bd8152613a22ed2d92599062e0d398a28303069c1138f15044901161ad83592fcd00be01784bd008a06040178de3298a2fec70541818302117401780450126220411985eb19ba01f417a8dc48303172401785c5005e2104022867f0da2024c0c588812fde060222ec0451a7a172401797570dae18343088e011bf217642e585d717421174705807d030e23b2308c4bd005d18360178045188a30ec43e85d71881172601780452eae18342e485c48c1b01142cd85a90bd61b5a2e4c5c90bd6024c0178841008a062c44081812a262e822f5c02f008a08fcaa280928b9300bc02285f50bd608cc2e445f580fa19b4abc45eb80fa1384017866d108217ac4b395390a0e14143a485f50302024a2fac0451a7a00bc2fa84b9097a38022f5c4e1005e172402288fd0c8e00bc420949101d215ec29a85eb0beb00bc0229619097a37ba2f5d5750125173ec23807329011726049888119b9171662284bd9102024a22ec4bd005f0114017823308b9162684289e92391117601780451a9e00bc22e80451a7a37fc621809303163824ac489752c322e7c6f08ded0a3701f4292445da4420112209c1b31076576a017c51b0826117401785cf19b1131e4048dd4805f117401780450cfa350ca628ccf19a2293452594c90c26575c2cd85ef0bae202466a8b6d19a61ae425c86610a6a13843088dd512e625e4aa3949d2fea048cc23445d8826011433e802f08ba131c6a18a8f151a024c24186132bae20246f389b52eae30e2287c0f11f81131e209845d0b9e143c20986bf008a19f40178c411bd6067c4ac96810da2377c6fa859b0bca19bc2708b9d00fa03c454195eb0e8e217c412869112a21a54a04445d898e11740498413008a221425d8b9c88bb131c20980450cfa00bc04984830a1e17142c48a031402))) (q (ReplayFast.packedGroup 6 0xc5c18c9144852b4d1418c9164851f0a3c14a87bf055e0ab486b4295851e43449b782b126f10a3e1478295052e0a6487e4295851e439c14f93d8851f0a5414e829b21d90a36147828d2fee0a5414e932c851f0a3c26c82a105524dc2147d30726060abc985428d851a0a4c14748eb8d8e1acc326822691d348a48969233063200ba463c59f17dd22c612f94cf11331ba40068304912744dc8a183d722691fce32686b281431a0c05081e48bdf0f6444945e583665f122bbc0f908fe086a046c6630bfa1af4270857680ab023402a8ac711022b6a2b9c1a7116102364638055149e023402a8ac6811b015456d808d0bca15cc02a88850d865c942588a2f15aa1e84a64887911322b3c2f78acb1592146c5044573811a17943f98013004a008400d88e90ae62af44428ac28ae72b0c43c8ab711322ad42b98a0509c257ccbab8a2c91d3179404680550fe6068c23d94c911d221e444c85ef15962b24c0f8a0891d3015456d888515a9236e00092c691a303548e848c7811a48842f2c0550bca2b4a460c27908a25d1a3a5c88716151d26340852c8d13221c55145e580aa179456345e9800242da2f2c88715b511363a59572846f2d244438aee811b015456b4083850a10aa037c08d2bc50156344808300de01543a482372d1e113211bc44d293212c400984b3003619ec2f285e9118d020e041823700aa020c03794c5100a2d12458c2352c7d209e3d48b45111a2cd2037c06f0d1301540418689168a22045a4468980aa020c3448805910a2d32344c88b00a901be02a868911823534402808300de5d5c4748a4480df020c3f9806f104e112c468859d11612346509856514ad22c646884e10afa2204535482789c22c545118a670b3a15f2037c66f01061fcc11988b124361b5c69e86470b365244074806f162a288c4138b2c80df1384037857b0a6a236a037c44b12ce306c4408a2900de2b0a474c8811491236e4408b1891a3220451448c181062c1c02a88811615228608495868ffb11ccbc34689810608dc02a888d089b22045a14237ae622cf202ac0830fe612c400986f30dda006c579868914e6230450880550ffa2b74057877b0b521d3403f953b2226443c4ad889511425c4425885e32e3a34f4bac823702fa28cc22681be918f02ac29447fd81062284b9894c515d5015652980832e22020c579868914e6230450887f301e21ff4338844d00a923063a48aeb01062bcc57d887d1a9a2bba3a4c0832e611a263448a1101061d24577972f1a9a2baa3a4c6891422020c25886f90dfa1c0437986ed0f861d24b91974b2f9e2b7411f98c72c7a5c7497648bfaeb25474ba647498f861a24508808315e61d2456e974b2e3d1a2634488a195de020c579887d15f51a260418af30fe65c442f28add0d1216a42fa87fdaeae28ca344c09315ba048425880130042006c529823311fa20146a7867315be039c51980ad2e3a03543fe45e5896212cc33d85e92e2915f60f9819f2efd0fae079857c84cb03c443385af04c9020e1f585e501062baa1f5c689010628cc1f58689004a004c25887a103361fcc0418ae70b5a56a44cd8c1b0cd6009437e83d100261bb40c398ad101253ac2bf842d038606fc0d0807b1566114453947d783e65e822bfc7d724560f5c1ed922c87d70fac0418afa87d71a242f280830fe62bac5198a110cd60fac529857f156606844198a5315d61fcc00986f90dfa1c0437986ed003608c46d2926715be5c8c57788652e761af425885350d6e220c57787a115ce17f44328add09c2639c45048bd846202d478a94908aff2bac33586f90dfa1c0437986ed03661eb43408add09c2169411894912d7e03a455187a72e4615fcc37954715be265c04243eb8d12020c51985e507d62baa45dc6b9105d0fae0cf848f03e6084c2f287f30df21bf438086f30dda19acaca94a9132e0214b9183ea8f3b1e7499393170616459a456c2050d651a2645686890d0a179404187f30df21bf438080210de61bb400d8a111176294c36381a72eee628c1179537023e0d5c1b7972315de1fb434280130036213c3b7876d015e07aa45dcaeb0b5a12c40f981a3090e58448678ae6915b1a2434285e501061fcc010801b15d6284455997250f5a2becb778a53023a219cb74862906da2b7a314c6b70a6a16b435e81f301e2578c7b3862913051a262f280830d121fca449c3df25951f2699993c506124e62344c6f90dfa1c0437986ed0d122bac2d284b10f422b9c35a86f90dfa1c0437986ed04765c8cc378adf2e3a14d43e4895d12e65bd41d2880910631ac443847c989621e8457385fd2a8e5d4c074958715f6294c43381f32b251a2656e90bb0c675c8c57745e5aeae020c2f2922114a5179604187f30bca28cc31984bb142118ce25887a115ce1ae40f9863310ce2bea319c19f0c6517960f980830fe617940788adf10f228cc577819f0b5e502447189691192256434445e595be19f42f28a108d132b74270807d0afe1f4c09d426591ce27dc47189690f4a123cc61857e81071fcc2588083115a20c413288bb0d1228b43d087c91472067447888df117a224c51a48bd83e61af429a808d10ce2922449c8051126290a45dc7f3010622b441882652eae07cc35e84b10f4228e45248dd110ce237c4428a4310f25f7c51a45e58bca1b42344d75704cb22b441882650106) (q (ReplayFast.packedGroup 6 0x157a4bfd927323d122e66f897f091612142488cf28917122c6744aaf955e2ad498b831322cd2ad618d831123112abe8e19351061e4eca555c74f06260c6c98a4aa984165172551caa315524f4c1e9933095530f841eb9322954f465c1eb91a495474f7c99283db27892a7e400894c953b06cc24c94d6952f192ca448b8094971f943f3852e8db32f7477d80f11a3115ae32d814d02821a9c2b6865b0ad6052c3558141029a051c367860317da292a2b5c14b029a196c7ed865b152e2a740a0814d0d4e15ac0a3852902961b647aa8fd909fa15447788eb3111e3bba54ec14102963dc254bc14b0cb605047b8865b152e051c0a6852902821a9c2b5814b0db20a6c54e8f551fb213f454d4a9d829605347ed4a9b9d663bbc4438ef4952f196c1d694cd028200bc0368089152e0c4c54cc30f1ffd2a5e7c98f75062200ba403c815100d2a5601597dc952710f42314a8f951e388c719888b1c692a46000915732724ad23bcc71f059a1de2547ca8f1c4a223471c4a8f9112223c71346018d0214a212ed3bb23a20c3c9ac402d80b62514280802d04b913e630084f90cbe19946584a8d8d5a5a42265c4310776121413584ca9513086455c4a8784f610a240fc9652a511c6e33b871b103e215a541c68d29e929ce3238a732a651c6e38e871b28a929f61ef933494eb003c057432d80be1cbc196984494e71c6c42f4a67aa12079252ac70304fe06ba527c04d305128164478c5c913306cc084822c89af1a14ab244d589ae226426a429b8536281483247bf802a1efa501c3633195211e0ed80b288bf117c83447439f6a41b4307906288bf41b4423905885770b7c146874285371544501415785765b4a044ca4f1fca117cb7c8a4f1fca117c044900f0d4e181c301860920320a6c80a8a551ef2299c8108a7302ae0b3c7d3860f203615bc2ab8d8105320f748039011080a0f3a539ca4f1fca117c5339021202629341eb901094cf181c301864b0c7e1c8c34a885f1045295e02182cf1b45117e5278fe508be404c52b8a5b85a2539252bd01914ae293c7f28f5b0c9218fcae490150a5a13fc80a8f790112403c353901b0ade0c646eb4a578112403c7ad82b1149e3f9422f90130092295c130820f29d64454ae482b920363e9c3829021202a401c3ec86e10e5e20d6b30875288bf293c7f2842d106a117c7d348358c061824326863f009a13660cd820b03d5117e52683d5202109d616898288113293c7f28089065e296c7ad8a4f1fca0224a8e8fa7005a0a2c15b82c9059a401c809901900b61cbc14d901509fe136445487fb04ea0fbc1f994ef20210a6e52795c91fc9022652d8a4f1fca408414d845f05160adc16482cd200e404c80c8709108e5ebc80c872f1eb6016c80a803109fe1d544d889b90ff622bc13a84330111117e52798571fc90a6e5278fe50536404c22f90190e3e2f1a22fcfa7149e3f9414d90130592533480a860f14b63d6c324864d0c7e1d1c27f852d08be079441a82611ef120d63018ddb0d4e034441a856f1dd920d606a823b16ed117e324863f14b61d1c2968f5b202a13fc353860307e23f140a9815f1ef2405c2b585511dd90a6e52d8f5b1f4e00b45278fe50c06193431f842d037a07a414d828b056e0b34803901900b61cbc384884717d64054a7384f110690a6e52d8f5b037a293c7f2824b0d4e180c32494cd202a183c613829b0566401c80c871f1fc651cc39d835508be407c2cc8cad19521e9464e4a5b949e4ff47f2445f8fca117a52bc60314ad055e301860903ae055a4b8c4ff12e1296630386030e3621444114a5789e213fc2809015306e405a02bc0570252021a527ca4f1ef229561068fc4949f406c18d802e949b181c30483d094971a9c301856d09ad28e601f86050c1202fcc1c4a378c7e5e7251ac20f004e081c0bd4337824e0cda517c30d114644c2516d83d2e560c2c9d34a2bb07a4f6a50aca15062a0c64185931c942b284c8b683092321284e186831722bd282618a83191ffd27a64f48eca940b155c83047f98dce1fe2501c55320c528062df85c31de127fe30186b28237006c010811a93ef19846a846a3881a103c35149f39d723af40818cfe93db27b42dd85b717ad27b65e885c31ddd163636286490b1a1aca4f4c82d1e51272e11083570941272638d8822938f622c2fd433780be0cda02cc2c100b10cde1a080b9066d0e2e1c58389073e38ca1c5cba507162ff24e1d77123391a3e34789c3264a0c2c98a49c3862a0c3c9c549bd88a20f324d4c9a927de1f549f849a98f8e1f349f6499589aa372cc874689955e26543448aa6932b26544d489bba94e01524d4caaf15562204551499595462aa44428aae898313fc260498f84aa36324bfccdf171d25d611894a092e300c4c5c495b890e63b2082c4e10209022e35c808a874710bc1d14951847638421d0c0f10741242e304890a929f2bd4bbc48bb8d6e22ea4a6c4030799240e25a890292975d2402a469580861a524a1c0cd2ff524a6b9f8054922b0e241c1809292270154a9542db8ce26092029c2db00a505a61188168813b0eb404e41058cc20412485c64d2ebd240ec4d805492031104c3548ff8906402a47dc9f3324523b641c873b2d411efe37782888c4b03a417488fa89b306f404442af865e189202cc06500b105e60bc947e855b4d0c42193488543) (ReplayFast.packedGroup 6 0x27aa31ec6610b3a18f2708c43f182d041e02a8106950b1af45424dcb887a372a67dc477090633ea706c6833029382e3b695b30caa382605285ed31c1381ebe18e5c9c0b16c410a44378e1a10da700ce011c8e11cc70a4e03885e10f46ad4e0188f211c470d49bf88fa11dc721411799a212d4b0280548223069c3638111022e26fc0134dff955a1a240134dfd80aa54bc42b876510e21aa4ac88019122537ee358886b044a25ac6fcc6470cb2215a30ec76d0d0218726fbc45101ed37d624084771c3137ce1c68d909be320241fb4deb910a37aa5d5c83b175537be4428cb29bdb37742134deb911e38da6f4c47d15f1379e1a9842a9bcb09549144de38352023c0f54de1885a12aa6efc4990366089a4dfc9bf13dd377632d82432891311e240847d188d376e270859d2a8e579221bc38d086d376625484a5257d375e00b81a527ed37362178c5a9b970e342554dc58a22099a21bc437095526fe35582248a330eec4df9633122e18c431785188a1b1c74286978a889b169c22641178222045c0134dc392d2543209dc07d0b5204ea6e0d70d1b8222046c08f3e9b833cf44438f449b7f09e422780a3074e0b926dec7fb128936ee4c389409b7314fc3c94db5835207aa6d9c5db2f21175624685d486ef04344b183769663110cb074967af1e17da132c2650fad23ee132982a8a0f1704337807d01e2141c26740f3b20e1e9c07988fa8a0f1f342e084e13246259c4b695391196141c3f0813a965f2cc459780269b6304bc95e4daf9c42221c7184dad910e34ba596c71f0e4621723d1c5e71659199e3d186669b57166402a4d819b56221c6c04dab9db621fc76e4da9875636ba3d1c8870f452cb6a5f87f510e214ec5964d819dba22347a246678cce3b7220fc41f1d85346e11986d68beb16a42fa4c93801204e220fcf1d083e346c44088871e36488478b44bb8356114cbba441f883e3c5c4438f1c883f3c746d48c931b023c6425d8f1b0cfa107c47e94c9298a397c11f85d71dda10e45bb85651e1d36a625d89c11e3506e622a81b89b03221478e44bb91023c7220fc41f16ee220425d8f1a883f360468d841f1b3b0e4c0174d819102488478d441f883e220478d441f890653242cd88851e3253142e285d71dda3604787807f01e2625cbf5441d883a107c133444d8cde0204226458d80d61924359858d1b39369618990fe983b369421f842f183936966ac8433184126b6b6f80d71359368e930933f07b24fd26ccd24727be0f749e24c2b920210fc21e8c2a9aab3554b7e4ba1974222344438e3c974338dc4408e34845308c41144aab910e22345a5474f95564e9c3a7830f268908a66cc87b70216368c32b81b317421abc24e82289b47042ca484d998216176c2ca89ad0d5e53e26bbd8671ae5355644688811b21354695c929706124b226a7c3e527a534fe8b1932306324cea66fc6eb097d237607080a50d062374c03978899bb59a4b334cdba3ba0f748d74c1f97ea307a384c05b0e5e590a196c70910860cb266cc545146d334e25a8cd28b2312cc25a859100a9335e321993286cf1fc41b3967f02cd27de35c89f699ab1fc439a87f499a712cc5d0805499a31edc02a9712999f1af4bef4ccd999a0a6414b9086999b41dc158917c999741ec8ba829f23412e765ce922899932af40174cc784c2533c02181609743176c2c94af597422bd2660c0c32e11327600092e08a6352dc2984af595ea4c92023c047009215fa643c6790a1131160d5886104f22d86be2842902ea3332590cb2116c131060008c3f258e0c249494c3f80024ad2150cc3f05424a4c18a9156987f4a14c31914a957b285455e4c3b85fe632c06582249873010cb7c911510b107260e483e68a1357242844c37835607a4322842498670c649c44c31986248fc9d583dd273130c6618924307aa4e7a618c3e307ae48f2613c3d717f5307e9208c09a4760c648984bfba72e465418c93c297f30c348ee4bf597ea0c2c189925097eb44cc18691409147228c37597ba945b0c0417f86e9297128ae5168a2a8a131424a2a4befa80a506c1eb944097db49bc1ea940497d720eca99842897c32c8c07b4abd957a2ede5db831b1b312ede8b0831123052d865b0932697435d0c5d04ba3a2e20c2c9904ba1a62a0c349a24b9d95b60c34919465d973a2e847bb4419883219725d0cba1062e41341e9905a9743409c1e99022973b5bfc5ce8b9fa0020c647f54b9d87a60c6c8264b9990d6557cc554b97907610a25cac801035d2e4643381f3091e591c61e4b8f8e6e1dea5c5d8ab0d652db65b68b8b248e0f649e24b8b87be0f4c9224b6da64a5a6c9144acf959e466a5b0d3e506224e325a9c31920492b8e5268ae2969b0f7c7bb4b2d8eb61d0214ac29526492c96a0e926107ca4cfa587cb0f27a92c8e40a881b0ede56e2590cb2126a20c249d94b21861a593258fc723298d2c6e4b1830105fe592c06589fe94fb2c6c53e925896370f4c1ea922e961f4f9c1eb93c6961b0af4a724b01897216c4ad04aff879a541437b801d06092bf6188925095eb5d049c54ae382f21aca56dd24124760c5c9134ad786fa04d40949202959f470c18b9166959b01f46604acb8136078a49ac93512f92b261e698c9100661a2561c1a7045e079255eca15265e4e4c18791a2956f0e4c1c68b8a8fef10bc3fb4ab592de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48b62238bcca2a3111c7725149a2924542671c48f091a338a915d03914123e4a8f7d0a9258a0aac94250afa57e453c09790aea29b32fcb628d5e8a1f19840f9850e91a300bc36189ff117e23426d8cdb106ae42b48a6812323dd483e59694c69b6342b46d8914c9caf23fcb5e8e56a3e345f45e751ed869a1d3a8f4cbcd101e2dda8bed17d16e143ae682848f1d0123fe47f90eaa3c3318c2478c0a8a6306b429850ebad2a33a2863c4771eb52dbe2418b6e99eb120c67a509d8b8201f400183b521d530160d9849c85ef431c84e83d905ed140e6028503196d476ea5b835704962af28e4d5c9155d46de338975c91a3258c3a7440d881a116a2ddc5bb0f2a23428c9cb7f177e10445bb43878d720e1a8c1c2eb21b145f62478bb0a24718b422d4487890e2592837d7d71a9104ce096813320dd41fe09891229b4b41fc6d290daa2b742dc851831b20e545662308901218643fc18d907ea2ab2f3475e85b51d9141d683a9089062241e27b4cf691c4d454e18d91b6a2934524188830f23b545469e0919306364c7a8a4d361062645ba890d149231a04ac8905149824604c49005147918e2ff286bcec521ae16c42cf8eb4a2573afc43f8ebc898300c4260511d8b4616e47674eeb827e63a20fdc1fb0d6536560bb9504800b365400245b39dd616ca889c1f9093d388625984b51c4138a671498bd1792221460050fd81aa425684a89e91102221c79050fb802a5822849d09321f622044468c00a1f7301c4438bfe815f1dbc3b680ae904f5c8c4138aeea1af3ae42ce8ecea1ab19340f450d18022008c0cd4e29b17a2ff26f5c5b91ad136566f58e289ae335c46ca888f110a36426cacd8d110e3652866c48d1dc542ee32c96a0a16713fcc948554a14f2124ca249ef80865e5a0e8c84f10aa0744ace89ee97a3016c5e850a58d421cda714ce291106388a84acecb1d8a21fc7645093979a2f3c43f8bc8a11f17cc3f54d719ae235bc4418d74a10f0a7c06d5085815a0b8a83bc3a31e9127b62e089eca0cb075cb504d77920230ac2218c7e9aab35546bb49cfa90a27fa3d5c9cf0f55369e05c81231b4d41863978750a0b707740e6865a96932d244408aee97432e84b705057842e340a5eccbd910b141360f89490a083608c3fa42099a7a0824bdc50259692221c59a502190be20ec62e4e5dad4a2512707c1b5084d2cf6b988b4315d6220459e42738e6609ca028c04900a215ba11fc23f2c79300e72e8c0297cb383c57742fb83460bea5ecc8571076115a5e8c02b010d27be05780b30d0a27ba02bc4ff00ad0526030814880af00c438580572c6e5aca2dbc5b7140316e450048c7918e2f922a8c1310aa253420a4c149015d16de5e885b717b1369e38385571b4d2f465f285bd17a138462208e10a03f1104a524b9bb022602c5cd4dcd887e37324ecc6650bfd029e053962f0ee227622e7c6610b9d3bde7628ed709723ae26bdc07b1af516ceb148ef70b663c4280dc22f2c2940662d98be2937f26fc75584711ce5405e5ac8c7300fe308280acd191102345a5b5c08116d52b3603d8acca0273254c328c88a02302a42f945ed8bda2374b0d4d7b80fa35ea807cd231a5e12e468c4035806a1aca5b7c47716dd33e624196ea930714d44c14cf599ea348a38bccf9201e1c5c7734d0f9a1e2dd403e8c0ea017402c76584751d3133e66848d3908ee33e2807c483091e3a12805c483091e39f22b4d12b22a2183c8ad44dd92c615a42b6804b09b61ba426e4b9d8ade258c4bf4afd80024bf256dcb9d15b60c2457e5009adda3402803cd7118ba218471249df8002487a4c1c6c11306237c4b289de9fcb0c648a64fe3919e533c02681e29fb723b4a794fd984aa3ef27e3d16d07b646ba6e9c5331ba517567428ebb1d8e3b4471288670ba93f167e18b8301022f027e1c07d00f6359a7e0d69d1cfd2a1e41f8a869f7710141b849adadb226b277dc0a5307d0e261c48efa9f6f39ccb1a8eaa9f4f01540858cd312950806100822c84e709ccc2e87aa9ef314443ba4c5598aa12e462b4f7187260e546024f559eaa238a72ec8811809391603e807f1859160e3538582897720ec25d4bb7976e284e18c8a1289831c2c26042afb0ae0aba08bc4b3022d201e41b88069133126444c4a738cb229ca38cc6791cb90e9635c83a4890f1ae4c73446988a611a2069c02b01a50bee24382fa8a3b1a0cc69403980721c6207dc29f01f507660ec851c9beb197ca4f4ce78cca3912396c23b3219088e362822281235d14048457d8b4615f2348cdf50e59133e2d484ce8253423c67381290d213d9e07897e49eb731c423a8c189eab25a46a44bd589de2f5245fd5c9117d3ca665a8f1d910a32e278dc8851a6d3c666018885180d3c5e1d494ca9e2b03a46a44f0f887e06fa77dc0ef08c5063e2ef818f305d3bd6af08a66950b221c69d4635a9522a1431a88f09cd71b1441f9876831f14f41b584c50bbe063cc784d498a6a39aa533c1a7046a35245334a8d8bce21c45468cd52b81045e37686fd022d36ae25984b51b5515d62ba96d2921f11ec4874ef188ea3b0a777d41d267e0f6c9fa4eeda5d24a2c1ed92cc9d87565421f88e4939f227c4e74e6f80aa176c2c84e6b8b3a5432704c76d1c11397ea84987e9cbb065cb314de190ee3782729c39f302538ae028852a9c43164c02a49ebab92) (ReplayFast.packedGroup 6 0x60622bcc265027200bc1c985791b620e4c4428cfb1a6e53142f180d50bea10ec74788c31a2d17d6464893f087e12aa2f1cd2111863a5a2bcc43f0af110ee03e97ec84cb04e421d802f1116220465b882d0882531406a82650b6a31c401783930af230647ad81f308c61d9c07480f118a23294225c7b70bae4bdc2cb443b824204e4361844b005e0e4c4458881105a03542bc85e32baa34f43398509041a080c10597f12eb25f6443797b713fe258c83a807d0876346474892b3118510eea6294791a723abc3bb87170875178e2e094c50bc634bc75284d11e01178ec41851b2029170669c8f430e2e61822bcc3932436159432388c91b4224fc23784aa8acb048468d921b0466166c3238da1292203a45018c9282735d5c09c454d8356371421345079d0e3ba447d8d0a847f20ec0d58453084d04ee3868af8827308fc4ac813902762d645e0866f0a0e532433e88790b36172c90d88fd17962f145b8820b09c2559c5d88b7703e6061c5e791f10f4a2e4461e8ce711be238c1eb875712d215e2283c13902762d645e6922d179e141c43e8bca8a0f2ec42f195d51a362ddc5b891f109bb07cc673413b827204ec43c84dd16ca22145b444dd827619f447e820b243621e409c956716ee11344429192827704e409d8b6711022da2226cbbb08222dea09dc13902760e7c69e8565041621bcbf8439f96ee464c4408bbd08222df209dc1391a36486c11981f90bc6191c11394911806280c94d802f072a236a09cc959027204ec639839f299219f443c85cb2436302c63b80f118fa32043d2992312da239c8f092dc873f0e7c09d81390a9a31fa1cfc13b027231f42f18d1b2c32083436b8c77181657544ac8c7319024784049857109ba4724a73844d13962af209dc13912b204ec36b8b5b0b8219f491094950416559c1cf8507110a329460c8c711eb632b427080f103e6625caf18661073a118c4878973125a238c2168c6112d220ecbd6885b0d2e1a2c40495ff0c29170609d81390b53222c78e4507910a323a226c5a901e2482489283c78626480209dc13912b21b5c01783930276532443c9221292a166c6458cb71942305438b8c6d04162354c1580f103e6219cab3897311be238c2318ca9125a25a4330846b2bfe54341eb8780827700bc1c986d712b2099409d8cb9194a32dc63884410b52178c68d90c7183262bc255413b8dae220465a8ca318de178cb0c85a91a3608342b68c17305614cc078813a84cb323c4408c8c8277370c471413992b204ec09c86d30dae024c1cb83c7299219f4a4a859b0416559c132807d089a067c2838ed51cfe3b3461e946d0fad11363378d031a1a341435e84e10f4a17f40c3844d19d2068441994bd2a691136270866f1076352c40485c1089a55cc3068cbe8b83254c4aa95470eae15e2132ccff1cf63afc1328eb4878f33c42e0807d1a520f1c2fa887d1da50f1e3e183c68beb17d47744d299a1621f468646d3827204ec3e186c31a36486c11981f90da618fc32286470cfa08941138d2900fa024c501929b072e436487783110faa1f1c85f90ed21e21c7c39a8f789a53486c33e813902762564678cebd10fa3afa09cc13b02723a34a64867d0b36172c47e820b110a3bc4442956719e2141c74f84111e5933c603e866f073e34a46978cfd087e061c21c81bf19e2235c41d949d089a55cc662860d8e8e1832778c67d11fa082c4ac8e9c8af31e042bc4e9d9a32559c74884111e013a3609c813b073e222c4428db19a7612fc75845658d86575469e86730406082c4ff85610c4104e690d864703f208cc11382250da604ec1cf87c3027201f494d90a88273486c32381f90466089c237822501d219f43398d1b0b96166c369839f12b2407c255893f119204e406882112b7a279408f862d08b636c2267c565220a133a281cd151d1a12fe0f98ef082773f044ac84bf299219f443c859b0b9623f4105813b1d7634247688565099e10b42198747204104ee38b813b0a0634e209dd567005e0e4c8ac8eff02763a742088f2a827703c446a813a9dff3bfc2088e8ca2b33454696807d030e10fcc9245039e164aac79b44bf9f82256425f8717005e454469b8f4d1a72140c17a8eaea2a33aec8a88e851a1214860cf85212df534de44083931a6e3ab4461c1f31d8512fe4ac85e32c32575410688c3094200bc2b887ef09ba57244388abd0e420d641d48823097e1faa6a1cfc522b1230eb0c820d0bc657546a18959005e15c43f784dd239257244388abd0e42208c40088c3256b570c72b48c38c8e1914274842b057e118209dc8c3027517d62fa8ed4a567612c80a4fc192b208cc3698d1b0bc6486c33e864703f20894113802f140617a4281807d1d76220478448d591aa21dcc4b4d4b8cde215c42d8747085a55ccaa681be8daf172cabb86d68a9b21f4640443988720684238854c81e720a407947818d1618521e3c7811f820f1a3ebc6651a951e063eb94ab0f011b4e11986d321f5383ebb096b11c1d4ac60f9890ea55f083c3cd52ab887e1592954c86708d94a6e1ab83b48e4b4f6c3929198a39315b42b8896323914a6618d9326a51b06ac22781e6a1f707e487d801b2be143ee0fc95f121f6002c00c806120991e062d78780a4c3111c7645247888e3b4a916d22d16b1490e2198e4aa2af00248ab5235a2a231f262fd7f918bd)) (q (ReplayFast.packedGroup 6 0x19f490d97572992210409c839301d6570c24f9139110a03b401c8c5d15f224fc03788c90876140a037cc15074631b201cc0d50726466c2cd85d70fd21f9c8e191c1238a1e5c3958209237e01bc01c8c1118b20e8c6344039887e46cc22b82d505920a2c84091670ea201d427f803880df12e40c3806e8413255c26a8aae81db166ca6285d118ba0fdc57c818712723054c4b8ca081d7023409c8885005e0e4c06a956729920e7c07580ed0e2e0fda076c83b0b3619f42e280b307e204f483d88c90fd21f9c49f885f1bc2422a075c67d107626541c980d50b36112c38b84c7182a31b451f8a41191607cc25c82090ece5f948ce913b237e0e3c62680eb01da1df40c4818306b226948bd82392399131e28d8502889720ec2cd867d0bae1714059844b00de198425c919d21061fa403f8857098e3092037c6bf190a3194606853501e211dc43381f300dd112e0c3851b20e201ec56684111ac10e7e017839301aa559ca64859b298a1744a2d8717076e3df4899839f07ef32a469688c31d450e7e35c8187182a31b4650838790ce07cc4c1423991de5ab2104c8c511921d5c49f89f72bf60f8c25540f38cde03ca0dfc07d09c203c42be863d1d01041674886d91a32612c0f997e48127023433e81392992024cbab921b18ea2d7464d8c0f18ce33d4017888503e60e8c1c98c9718ae175c2e28c91184603c45494093811a525433e81392436082cab3802f083e024c7658d2308223a62049c67d01262f0c6808e7d033e402c0c380fd03e630f47258ce711c220ec21684431836217c6b485e10ee63aca049c88519ea024ca628105176a10445ba41058cca06dc1c9843f030e12ac49e8c1b0bfe343c0df40939a3e104474a408d82720234bab8093293235344d59719318e191c104810513d23d141c38f0c820b041476d88851e8108267948c7e820b0824a4c81870472221467881051da508e60c394991dca3cd47848ead322e10443d38f1b1c7208e445e42099d92221479240938272024c046802f2eae1b0c5f38c0716ce2f345de8f1908ee53145ed839f16ee34f43398509041208cc101820b16fa5fc40f98ec310de28544b189fe873f3c64bab8b670c16061c1cf95fb1a36486c11989730bae191caa38bf11e2a52421c3c1871e9a041479c426589c2279a079c6b9030e12e453f85fe811b04e4bab80f304ca52646a69719318e02344f483871dba3b9c75f8c811daa061c08243879116170465b408d9052220443e8d0918fa3b647638ebb1da2067c407808c84cb04e404980f3005e5d5c36182651a7a19cc284820304160834bf8886f13fe258c50a838716fe2efc5b48bcf19f2230a1c3c6730a1200bc55e888110fa48b48f88bcb11a22abc23083a909410996bab8b7704ca2dfc5df8b6908222f3a132cb772eae1afc414888110fa2dc45ac8bc323d248b42bc819f030e13cc5e040f3aeae04e468d921b046607e432386730cf6089407480f31a9a5c640a18109042205f413289e9070e222c6788edd020a3b521c3cf43196e3cdc785906f236d0996414888110fa1752079c2332436191c0fc822501d219ec09c86731a365d5c0498b7701e627a45b48bcf17ba46dc4b995471a922fccb0f888b180503ce5bb888110fa2d645e18bc1179646dc2eb89731bb62f12049d75704ca024c63f8ee91d0e219c0798ebd00fa0e1c3378d3d0466342c0cf81f3187a123c46f88e1125a306c0e0438784ca024c63f80f31d7a01f4090813922aa3b2476d86650972061cafd897912fa527444a85050c721f5a079c67b298a51e490d8ee50a0e3b4a049c26502721b0c0798c751902318c1c38c730b6a0fdc63c8d3d041208cc101820b18164784bf8975910fa07cca748c7d10de600404989ff18ee03544b180f1142a5f921fbc13918ea16d433186b90972024c40780d513ee37541fb897918ee1e544b08c7d0ab6175cb0f85330da208341018a3710de474a1c3d4c510fa31f2079c26502721b0c04980f32baa34f433988bf0b360834119820304165fc4bac97d910de12dcbdb89ff0a66258c50a83871d963a2468680d503e641d403e8ebf28f20cf476a8795151625742ae4387942a2af42cd812110fa0cf42d487e7229221dc55784a10752350a19ed4c528f23b1c74287171a123b4406a81f31ecd03ce3388265027203cc7658edd088e46dc0c3897912fa527444a83871d7e01f42da84b92b960cf21c3c67b2436556c68640f384ca024c09c887d01e603542bc8565070e3b642238e8100fa04842258d0521d61482225cd1b243608cc0fc90fb0bae191c8398225215a448c33f43878272099443e80f30af215942da807d0126035433884b9070e099409081390b12137422585a98e2e454226ecd03248e39fc82b84dc8b1308cc0fc90fb0cda42c22b2c6711d6e39ec22391b7101e061c35c897312f2517ca5488c91c9239ec0498c3d19fe159431689151c3915e633d94c524363b64c418d0881e720a435f8e7d24c2107c763880f030e531475984f30342067c7258d010c5a346c70f85d701e63b02243c63928c1112eb0f85d7041a1622132c13904ca15e46378c99197211dc621839301aa121c60b81f30b5232d4a628c8d0b6a1d9cbf28c4f01d203c42258ca2890f326468d921b046607e42cd86470ce619ec1128cab191a03a42d48cb50bae328c29a84e1090e) (q (ReplayFast.packedGroup 6 0x1bc437780830852109cbdd83d103d2546400e877b0d8e1a84b8084a1105a5a8c643830511860dd439a82ba905b19e4052815b10951dee41f81ab0de2109cbdd86792ace00e430187370cb61cf431ec7ed314113363e987dd2899065e31e90d6810700bc0cb8d4110de00e42699567099a180c0d58679105a113c0418b8f10325964b2a97830e32004c008800d1726080c4ff8963118a2af438183b70f1614fc84740838cf25964b2a80830dde003418288c3005d020e0d5882d089e065c2699567099a1dec0088d411032004c38186c50d4a1b0c38c800f00162544a3f85f3010623443c687eb3141234636196f33141020e32886c70942020a462c6ef1cd61512461cf7b1fcd22fe40e84d68d171a2c90a48bda262183c8c542a9a2be461c154918e913b43e487388770fce440243cc3db251115d60d585751051212e2b69858905b19e44164839ab92179cc1987f50ed2531a416c19713f120a60d58b610841031641d81ab1fb6031426b44cb83e6132a083c10d020d17d664f80f9189516de2fa85b717ae40645fe42a7a67e43e414882a688cb19e4a6696592f2e11922faca010be9201e7498e8b13ee3a822fac5f51e0616d478f4803b19a2952147c7631af1025604a8db4851b216414789ef05191f5e41c868131491e96214902b20523772077ce19177203bc67b47978d6e1ad420f4781832a584cb5b94848eef20a4425476781de2ffa0ddcc3d033e06ea158c83311390a8e8f782a321460ac494841d58b26165427581d48c2b199430a42a58fea159c39342a3a3de0a9415190b48237046c4a54759aa1651fc38481e88ea34a1c1ea92888e1b42ec0f44709802e29d236cd50b09ad1b5e5d79551174d1b4e49a962a8da35f0c3ac89f68d7b5f044f781e28d170f84905467b84aa3552339c5370eda0d6c6a3463db112623a085c2350216299a0c0c235030107fe02198308217069c36381ff2bc208941e6810b0de2200c2e0462d89ca18b4ad846358eda6082316c6812af5189663f887f190105762dc815c86ef0eac1bb460d851635da053c3ad014d154627e8550831f24a40c7458981c616222bcc3190af105a67108168811b167404645ffad5e317a2fac12113d907ee30481fa80af0ac402b432d8d063bea14cc2990659160e350858289a7208426945e388a62eaa08bc701022d178643588068bab07cc31a45d192522a322e2d6ab1635063e38c818e8b8318246eb45a9853e1c222c6c44f18891626b9988dc8afb194454b4579945e284a2b2c8392ac50cb63f0832c8ab7193c2c64525999a332a290c29f152900b614f802c8a3f58b45d1450f82320154a5b44d389a6189a283c00125cd140e2508aae89e7220c64044e38b622f0226eced510fe3b4a26ac48f10ce52a4495897704364aa4312887a899f567c95444c7845e588206bc5591b66612408687b70146258c06b837481d70bc4075444d8a6636cc64f444b9a1a040c774444986324a62100d8cb04020bfa21dc47719c50dde3db83771b6510de11898e3180a5f9a1fbc1b32c4230ec00043459cee03bc1a243f188ea10dca2c439f88ea0e342248e74870f49449f4860f27e50cf632f96c8854f4ddc98482a721a509961068abc84730ebc1bf9182837f08c4548415d8d6e0354366413b85fe5aaca51413988b6317c3a7410588b65abc3a740fd85aa217a076c13b09c503ae17995dc812711d473a408d89721ae4132407582d65be455e406f83e6236201cc08d0cfa26ac046867d01265254bab921b041608340179567007203ac6408bcf1dba03540c3806f093e395c89c406f805e2f3c06a808d2ace3b74640813901da3b9c03785c5016601d2075c08d292a082cab3867d24365d5c075919316d103ae04694950416559c017820d0cfa486cbab80d50726041407595c3093e44e40c38c1918e24ac463040eb811a5254bab867d2436082cab3802f0726041406a820d299204e407580fc820b32b469784bf1d4903f6046883b005e0354bab859b0cfa03f465b87952f6a0edca2d8451191e37c442d40fd811a20ec017839301aa19f490d813901fa0edca2d8451132a3a7442f807d0972057484140fd81aa061c89940eb907653242cd867d298a175c2e28995020a391405990832ada403c25c84cf1e5900e604694950416559c106867d24365d5c049803916ee03ac5ac8b71176245f43328c3d172207cc0c388df19ce1d5c1eb851e81d70234ab38b77027203ac44281be81d72dbcab38b77005e531407e849f041203ac5a78b5707462d52075cb6f030e03ac25c9268837f11345b240fd96de1ae42fe86bf299253142eb85c501fa2d7c5a78b5716a214d40f988671b76372a07ec0eb0a4a03cc5b540eb96e610445d94039805e0234a4a820d041619f490d9757012604e406a803901d61e5407688ff093e470a076c02f0f2a1f0c06a867d10765ed41db845110be2fdc8a091bb07be45b2075c0d52ace532407588ff093e44e407694c50bae06fc63c8d051d0203f472741bf830e302c6318c7318ee143c62940ed9db2061c63e40eb81aa559ca64867d107601bc4ca80eb1d763b6463e84b9030e44ea075c59b0bae171405980eb18f2341475b81bf1d9903ae2fe86b900ea302c631838718ed01d60c38fc320e101bea64859b298a516c1c8833c807300bc04980d5011a52541059567041a) (ReplayFast.packedGroup 6 0xe346f24233807208cc5748ab9046e08f6127824b15ea00ba11bc441087e2ce410c8a3a846700e4574842f0072093c1258251005e2b441dd87c882371dbc16f411792c65aac11e82fe813708ec00983a708aa028c342872d288e0254c3e81608037004c047809b290a006c108405580261a143968de303c63d94108402185ca629c16e401baeda5692009c01b004201540098b45100a2bca02ac01b002608dc5a440138026600402a40138026015400d961f0bae353411985910f6e240a00dc0211679004e010811700262c4c1a08ad509620154a328a1f00422d142e589592eae346c5828a4315de134453240138de61c0437e86ed0df25c8c02a94790042004c00d97192eae02b408d85cb005e159c11b8b0714464274522423790fa222c57d411b80422c544458ade822f1be437e87010de61bb408b80392e45045e08b8055166a2caca3c8b0509721bb437980210eea2d1433180550962004c00d97192eae287c0568a430b6a01f488788431092605c4bc897d293a225424385d8822f008437c86fd0e021bcc37686c92e465d445a24021896a008437c86fd0e021bcc3768633096a008481286f30e021bf425a86ed0df25c8a012cadb24be0f74b3b402180aa529c11b811b004a00842598055022e61243448cd301d23e9c9338aeb14a62b7c24b88bb0b625924c4a423780422bea08dc02115d6009401084b300aa045cc2486891f4e176c36284b124ce046cb9290cf09462acc56f971d0b6250b42488a528237008451940258042045c4328adc8043045c43280210e962c0a010c4b300aa045cc2486891f4e219436284b1023600845248a6b2e4a499c11d90cf08fe128cb8d92e48043046c2598055022e61243448481110e1afc2598055022e61243448e6f0f3e3e9c2ed86c50962009401086f3003628f45319725219e499c11b8abb09060a242518b291622068c43d85fd097219844fa937d285a233413584f714f2440a08dc4b300aa045cc248fa70236221c5319267162203cc417423790ce2b4a08dc4b300aa045cc24868919a603a47d38b4314d6499c23f9895163252a445d85b10dfd045e02a82372e7e08dc08d8117096a2c0c1948b110e8a2bac28d882e896b26ec11b4329822e08dc02a94a71439045e08b8a290e8a08dc08b8929023612c400980250042006c3d08b2f16162c6428d8afa822f221c08b411b80aa12c430e41178eba1d143358237023612c437c80211422294c08b87a112521a245738adf0b7230d4b9b8ac70606265c4cd8863091a25dca9c83290f3e21ec31b883315661eb434085d915b90ca6508866b186a268c46580550962004c25a801b1b56130c07480ad15ba01f425c866921be0ca4888475d8e8a19ac11b8887142224a456f8c35132e52a461e8ac68e8b08dc08d80551466529c4558a3c846f00e411b473f89f6441a386c1871e1d08de3d48237166913b686496a082371c3402a86c52e4a046c0d384ed31691c36117811a8dab0e04017411b80aa1b14b92811b0026009401086ed003600bca759709256a18f624f8aae8c0b1a14386441da56a3bb208dc0550d8a5c9437e8025079e046c20e860500aa17343db85908c0b107431e80550c0a081c43795208c7b004c00d80251982083410786ed002653ac017953108aa0edc5c4863c8d874c8c99883dd245118f66a892bb07ba48422b3cbe5072e0e5450844ed80260094380850f0315120e55d88331685046e20e80550df21bcc08d84830f76560c107991a890724a420e411b80aa046c2e6890288cb4a7c94e83d325011076010801301cd0ff624f92b5257d0d0637c86fd0e021bcc376882686773a0473d84b91cf90cd619a8ce11c36120c70b4335866a11fcb6e433599fa1204679432d88ea11cc6724111834e54dc117879b28d6114c10c818d03265eec08884271bda406c20e427f84762fa211ec9ff13c907660d095fc827339743a94105820a04e20c7c29d20c105261d7832d076104960a484e70c0619e40d595d3024a20fc37a86f30de21bbc11e875d031e5b8c13f97bb03b25ae4212427f847a052427386f10de61bbc37a875d065a049441f86e7301a09fc3f383410e8909fe3f58cd1075d08f6301867903560524ae986c3117e62820a4c23d02920cd409286f1075e09fc1e887090c3e083419d423d82920cd409281ab107e08f4215834184fe0eba11ec149066a08f422984650cf20d0401c81952dc6081c106886f0c4600bc7ec8d54868308f4205833b8dea1bc4373812502920cd41db83af19a220fc3798083035619e430190cf2dc61b54437833b0fd215843a2864f09da273a19dc7eb214a15b211ec125107e06ac33c8603084e5ae41214149889e20fc0d5827b084e1bc433c97bb251a08f409286f1089e20fc0d5827b084e0524bdd9567075262820a4c44f035609ec54386790292225c250433583561bd43798b9285770aec980833b23e90aee1a0833523ed052641f86f12f76109a092c1ab0c0619e441f81250cb61cf439b82bb08a600e431e41258576113c232845300721bd437986f10dde020c33c83fd0e7e1cd46aa98a12db633543ae81d703b60524c2c8621309a159c8498f731f9604947cc473f80725b3c6aa43fd8e7e1cec31e42bb835619e430182bb04861cfc13d873b08ca0ff4b718039103a1fb46c942bb8cf2180c0d58e6b107e)))) (q (q (ReplayFast.packedGroup 6 0x19a48de83db234d19a61e983e1236118ce5a68f6e8c3b33745b6868f07a60f543004035949a00d2307d7b305fe5aaca884601a44e0c2c89645f79456172c1868313154d17667f292bc8baf0f7497145c38b862fec119860f1811170e1868313138515e62e185cb07aa15e491d45cb986646122e1cbf5061a0c4c1ea91968a4313fc29045a18b4228aa2d7ca2b0b220f54298451f8a3e16bc9fd83dd285516be28f83e307aa505a2d0c59107ae4fcc8ee830b278516469e791af06164e722b3c32b0a4114c65fa92408a3f49fc92e83d724c9146e33b89ea89ef4d44567831527c9134669f93cf062a46ba25ac3d925a912ceb22976289635bfc7c3424f849e0c6c9f98315049d125e4568b9f1eed12462419226890f11cc9904483a4660c4c8964473a6c60c4c8b8441988320f641ef969706224e6220cc419062248fc1e9923c86833fdc7fc86b28653082c15042e19fe23fb41ea8fa285bf3fa45048f74851b0c5418d93f307b64f3a135c24f1f8e0f6c128c317232d093e8ee8317234908f64b180c3040e2e2a11cc23d0472093c2d185ad1e3d093e8a3823d8b4208f42d585af17c508f62d08bdf0b863c4211ccf2f118e16e47894237a6ce0c648b94233a71e462a0e2d37327d225c49f64197abc2143a0b6c51f2c624cc2023c013035a5884a82810f023204240fc9537002214c40d8945d008e05b432b8647005e00e411b8197038a0844072804b007e17cc3b6964e832f004cb1080110a6206b4a8280470d5a21c440d85e119a200bc01c81f90fd608cc428876d032d071610781c4832f08640cb8507094a327211bc6ad10e200bc11b821904662f4c11c8211009600fc3004239808261d211bc013002200e42fb85f90ac2158c29d82110e8201043b098dc84670394367857084534d34a1b8311275d086600092f4838b08440268a9082db56d4017964b0a8a03940b64047a8ba19643239537005e07e4475886d10d621bc08d845b008e05b6108804d0209046e0098011322902ae4b18a03315623aa00fc83b09390066009881d0cee004432c81b32a661c6c42b8ced08ad004600f816d15e208a4055821914a21b1c0e28685034e54dc0c58af7093a0dbc08c835711062bb400887ed109e21446fe4011803e0934125816d15e2071410c8a51045254dc0c580ab093a0d5c57b888315da046c5388f27045e1a140088019223202bc146411b88aa046a0e2c229003e08cc572865f01562ac456283bb02da2bc41288a3121a210cc0c3925708ae2ac40d08433158a0eec125824d04a22bdc419848907fe49644418927093a2bb4003876f07525fcc0e24233803e08a456280ab156205b457898b72ace28c457b81a1086619ac0be95c48433007c56280ab156205b4578822904322b94c5b8a31086608da10ccac5047a07cc1098ab10776092c128821915ee127c433895b266a11ac1f086d2843305f4562823d04262ac4125825115ee127c53e895a8157007c562801f02da2bc410c8a311076093c008824d04a200641198a510366109c2158451093229c4550826b141a02ac03d8239005d09ae5508af70df6093c12586f50b9200bc57087c105d6095413542338452007c0b68af1043228c433586c90426067c0f9823d2b2a08cc46f88e1048224b460d8237085a110c53898cd04962bdc43381c100e661c42504237847a07cca598ce702fa08da11ec48f15ed08ce00f816d15e2086451882290cd620ecaca88e1183608cc40e956702fa556c21686dc8467007c51882290496094457290d1030e5c84bad416d803e08a443f8af6827f06ac2154023845e062c0fc81a70d8e180c33c90cf2dc60654108886f03ca04fc0b6401f8452223c4438b470452221c119802f07020e4c512838d09520df412580230022007c1268019155637fc53d823d08aa1dbc0538451148e36a41708b0915822c5c03985b103425e12119c229110e2b641198229111a221c5a582df110e0ca453484bf148d0ca6523866b06522b040d9849910766142194c0230022007c00c847115f224f460d81d92c4655a459742df910e094410c82df045e062ca9b8ac106ae0eec95d42df94d24ac456042338452221c5568229110e08cc16f8aab14d212fc0f98a47121e086456042df8452221c56c42dd853e42f2119c2330452221c127824b049a09445558ad907762b040d9883b005e109c175845114f60954988928304620eba119c229110e093c125824d04a22aac56c8473005e0bac9cd9313093a09540d9883b046629ea144c6d5097d08a601c8228846f559c572423388a2109a114cae9167e08a423b8ad084532ba459f823306fa08a41448237095624f460d8ab9049a0944440820b1672559c544883b164e28ec4ec818714be08c40d98a19084e2cc42288a76851308dc41984ab127252a44908ad11ba217ac52f822f147508a6119822907de2ba459f8ad10746297c0fc82891476541c0c5835709390a26419837d0bd6248449c8de884532ba4119837d167e08dc37d824f0496093437a8251157222044428b39166600bc5688a89107628ec0498a5f2c4206cc552842705d6114453b83af04aa08a458e87c104d71e9c98f4237885e08dc55c4233846600bc127824b188108ce01c8b3f15d208cc105820d049e092c1288ad1110200bc59c8cdd2ace0eec5938ab91512114451d8a77030e) (q (ReplayFast.packedGroup 6 0x994620477b805e004433b87c9316e2074ab388050a1220ec105820f08ae0a8454883a911b91d8607194bf0bce1ab48e487a307561282377c50f003f196400f945c8db31c1c397829f0ea5186656b92030246467a2e4c78d060916a69f2937306624e4a2c8c65b0c3215c2291c231042114665fd93f30626469227bd3890b220c4c8cb43878b860e1a26dc6ef0a761d82265c75f2fa512f638584ff0b5105ae0fc82310efe0044ae6816b0ef614f4a60416b8462038c2f384bd208205aa25ec02f075a0eaca6097b3046207e4ae6985701c62a421d1c039135a12f47918e931d8a34741d18e60897b128425784bd110e3a646c28e2d2542398a25ececb1cfa35a470f8e4b10ce132a1b3c23b005e004422995030e5a0d9c03a44af9a46221c6804345996e31f444383448903258c456439b8416083c548834b05410746bab80bc8303028c9688279004102f6c5080bd1dce2d1c757802f03a2114c22a8c5d1ae20eec1f88d39045e07e4a838181031605ec1db8a03065e632492f41d1817a3b9c00998a11d5e62dc7a186b5168e0e6c0be820b002a31740e8842f0a3220240bd4015802a00ba238c6d907950e6e05e8ee700266284757802f316e3d0c3428b47112e1c5c69c81d109ae06ac3cd886f03d208ec1068c39317a3dc4c5d98f70d8a0e445268ae30aca14fc37e43918bc60a345b6834b0941074662e8ac9093e1fda05ec0bd0026221cc5098b71db102f600986b531421a1432f88871d0a00bc05e84d70356114ca81883b1012005411d822f04162f2c68481e906da55747638ed10da216e475d980d0a46568c1c883b72061005641d950308a606ac26b879b28d603140c9818d2a16083ca8e85e31176109c00a88ed0efa0b1c3768abc817b3a145768c5d09120eec05e839b02f6342424f895b085a2b24966417b8d0a1b1c0fc81a72a0e06040c5849d021e045437f81e7323607941088455014228e401381d102f6215c41b894c87373a1462e8489017a0eec0178aed31920e6c68481f92a0e06040c5849d1406043c94d811524be1bfc58f821087373a1462e8489017a0eec10989e0817b08ec1178bcb1a120db40d181f3017a3b1a1c5cec70da23aea1a2c0390025031634281ab08a61e6c87980c48027004c01740c5aa2a0312009c38b1d4e3b7c7a498a108ee004c0f9834509520e6ca2d84711e0632bc337841109ee18aa1a2c38b31423a9c76f8f4908ee004c1a28b33097e32bc26b845308e236344c7832f087a4c941db84bb0e5a1d3a238c38b3142540c3a398b71e76135c40a881b101206ac1a28ea71dbe3d2423b88991076621ca2d827f28fe5eec7818bfd001e1e6c4e884db041a01ccc4584af1e3d0e2e1c58d3103f21b1c62e83451dbe2ccc75383bb08e2069ca9b818b045e22840878357022a2ff4c5086ff0726646c3428897042202840f284bd299e28e44c7932303a211fe1e698c9138911c662e8ea7195e3b7c23883bb03423d244199463124624b423389211272246421798a115f20c241f3817d030e559c79d438b98ba3b7c83b8ea681db11e407643459dbe0d147a388811e910d161c583451e9234c462e8edf07463a9a1a2cedf1c660e2c698847f06890e2e7198edf1e9212041a2838a89ef55a479d434590763b7cbed8e331d4e0bac00984bf195e06ac229834517fa09fc11d8d8d0762263c7f1843d26490d160f98344871731741c5991d195d0e2e0d08edf1c663a9c17583bb08ce24bc49284f728c5004e6988edf1d4e06cc7a488991c665f6c1c582eb187602240098caf087e23ec5fe85c91e5e1ef43d393a9272a11441d848fb82420ed4953401390761b1c34284d7102a004a44cc1b303f23b7cb1084c71132104c24c8caf17fa394c6c683b7131e5fa421f807b27aa4c9c08a8a5721d1239623a88e511e10e2e753822f195e08c41c58e330d8e082c01783b505d663447a395671e76061c91d8fa90c1d13de4198f4888932b3c22484f691d70cac0b946f3a99a098437948ddad5621c246cc3b328fe17ba468c0012525106664e80011afa4a4a170c57f05c2651a146d33d0e9e10641ea849084a30f64268831b04a109ae146826a918f1e3437c4111907606d4214401380260442462c0133255200e00988028f03004c3c048bf80263bd2085c013021522ee0098e0e8bdb004c2f648ab8026476a43ec013209921960098e5e90bb004c6fd47a380261e8a425c013164520fe0098b80905f004c54e482d80262f822bec0130af9209e0098a34900b004caeb47c9802643820dcc013037107c600981f08e5b004c39647bb80262afa3d6c0133121108e00984228f53004c5c947898026620228bc0130a2d1dee009977c836b004c0da477580261e223b5c0130ed51d8600995de8ebb004cad347518026594a07fc01301fd06c600981b082ab004c0aa474b802648123a2c01315011d0600989cc8c27004c309470380265642380c01312d51bfe00989108dfb004c3a046fb8026521237cc0130e05009e009802683d718fc32681ea8deb0a748ae46f3ab325d9a376c35d0509093e12796748dbb10c42228e548da73074218843d0886314a367c43b30863432345d86d1d723b3c2d38ede87671a2c36783df07651b3e97183e5251117be36785ef0ea11b3e909921507a6482a345c68b24451b264808c2b1ae51a26342885c8cd3) (ReplayFast.packedGroup 6 0x70e01c8bff1b3a00e4079847503e6044c5ff83891c6a07042558463127224fc07480f1125623247988f4b2552628417495bb2d8200bc84a8fdf00123c142da83a9071e363a0e0c02f0072070400988851e95070601c81c31c6a03cc08981f308ea07041be83ab075212ac2318bff1b1e24fc07480f111923cc4b6095bb1e0a425403f80d52fd9070e0798113007207cc23a8289070232c4231823b0ecd07060798039041a044c59b8b3b01da39c40f9847506463d2c433821d17fe08ec658819f073e2e4488680931b1e0f0446f88e104f224b460d80a708da3c14178830d061619bc0e181c1030a01e444f88f304de45fa10ec0f3007203b47388f4b10ce044c10681f308ea0e4c47284ab08c618ec49c80e901e224ac26a8f3108da1edcadd82e9212a0dd406a840b2331044e01c80ed1ce203cc23a842d087e10f46588d8f03563d2c01781130476082c106820317fe0e4c1bc98a11c6a09e41d4890b04d2321c79e83092f6207a404f821c861357244eb94c3070d09a62168abd16da258c5cc86b31fd60f7c7d5421d805e00e4ae48c8729d61c8cb7c8f3d10e21fb41c38b9906ca2c3a089c03901e603b4738843f196210f46c7802f1e9606ac2168213314212a40108bff06f238d41d4811303ce083c8a580d50f464252089c4a9007210f46c798a101e611d40768e71087e32c40178f4b042600845ff83791c6a0ea47e5842d04f2242c43381f30c865ec41dc846b12661ca41ce982b01d23cc43db98d706ea044cc558ab4804306ac21690f3014660241d686450042376420a970e83df0c8418e82e90001058e1068162834708349574163841e078a090c043165a53aa079c02f02c603cc07681a3047604847238eb10356114c13f8d651fc610f4c204121910e04820d1c1210346221c5df41a382420e4c4438163024203cc0768e471d621a14c5b8ea5034610f46b286112ea9068e22986850356004444781d1102e18443098e910eb216fc2f1846f0429058e446812180723aac09088811d51048601c802f01e6048411d8bb90726083410580ed1c8606ac10980110d0a114c0f48163102e1844309875918720e420b1c0391d5605264428012824300e4079801101da390c0d5812117721ea4750802f04263aacbea8881110a3aa4009879b09ae09fc3b0881702fa20246b18e931d1610f412a86612cf1048607980ed0072390c0d581211d5622044428ea900261a1441d845328d61e6c26b88170c220104a85878c81e700e4079802f18d603b47218eab2faa220444280131d521dec75089d9136a306c404893d1bee372c6b140f381da221c446888f18e2391c7588eaf005e1dec335843f10763a9435a81ed13b2061c40488d311ae306c6fb95b30eae23e44cd8d651d225604ab78255071a020427d82b481df3d146c588c11e8503b6076802e814b08ec052858902c503b610983ef093e1a3407680ef034611ec443888f04d23abc3bd87611d4a3a6432f814906ee0ffc74f8e91010a167c29a80f313325844638895f0eae07bc11d83a4829303bc443821307de127c134868d08f603b44478eaf0ec23a643bd8ea5085e386c1c0821d15f2085474f893d0b62306c74889d91b361db42728635029231c2134c0ef111e221c34680ed085e068c23d83bb03e623946e883f106fa0e0446f88e111c62464496892512d2119c235946307f60ba41848697104a18dc13483e702fa559c1b98e3b1aae38c4a8f841118a10dce01c837106e603a4086879f0b023cb4c7b8d870822547c652468d81de223421781a308f6221c75883bb03e623946e888df123224b4233846b0612218caaa83e88947083455740ed81de1e2444381a3085e23945df88fb01de11ec3c48af9127252a4c2980e91282267c487868d110e068c21788e507de084c44780ed31621aec74f81d11d2238342e996c128ee0ebc2518e2d0b724f8a47dc0ef08f61e2457c89392952614c0748941133e24f460d890f0d1a221c47f88fb01da62c435d88fd18a23294b608c8e91ff03bc3c48887034610bc472975491fb19acab7812b2a691e2607783930f1223ee10998bf0072221c8498b690ef6464a3c4c393071a0e040778011007262fc4439093174e06e45c6469ba99e1d3a140cff31fea0a0498445cf81461e22077c69b01de10bc23d80110072173c1ca801311f637cc75581b903e632cc673877b1e7d23ee07783ef00723edc7a545cf81de10bc0d180390b9d201e9a893270f2a0eac009469b81de10bc0d180391c6e0e042e7c8e51d551006445801287ff0eac31a40ef87fe084c01c8833034610bc44280131102256c23d83ef01de127c7548e1917720ddc3bd83ab0ec23a6c7508e93080218d47454401807203cc2e7823b18d50ffe419842f034611ec1c08de9121e24e434d94a9124225dc200985281df084c01c8833034610bc44280131102256c23d8121072637a449c893b295224843ab985307fe03c4074803901de3aa474d877b2d8256ec7508e8b100e3a4c1ee95fa91db51ac450c20b03d115d61d4882c8a83171446e407d933654e44cb954700fa55f42708dd30a09035e34284530f3651ac879818d0ae9023e1d585591b66023c2a0879b01ad1d860088760899f1bfc1084379891e07cc17584cf06f122661978bf710b11e8e5ce95c905410fae2d687a707d51e36bc9842684cb))) (q (ReplayFast.packedGroup 6 0x23947098463127624f40ce86310c7203a407887572a72399404986c52b7618b47308e5b0b6a01fc4fb85051eb239a204ec0d701da005401c8069011a11546ad88510d0a03cc23a8213005e206c3b0838d04aa097c24f8e61218a4d3c403829f0501024e04e8012811b0234049801500d203cc23a80ed042600e4739849f01a22eb444280130ede1db47018d5b1cb601fc87c40d18426005424f803901da39cc046806901261a1411d8de303c6064c068876f02910346079847501da00e47018d5b2f2e5bc4153408d8072023406840938126035e01c80d180260054076809d910a39ca049c069011a024c1058604812701a4276808d84260054079849f08ea03b401c808d175a08ec05186bd1c06356c99f8255005d0236109801501e6127c01c80ed1ce601a423a8011005e0de47098c390372380cbe68d5a802b01a441d81a308a601d400a808d2a161e6c11d96a128fe003c00b950b02f2293401c96f9015e004c049802f072a09a4392409385b20eda046c4d700d100560348453107661a403481a308a601d400a808d0356084c41d970f084e0d74032835106d2024c3428011013a082c10286ff2eca033c35082670a3a5a8204ec015011a01a422981ab042620ecb87807513de109c1a8835d03460242049c0110c121a9c35580cf0dfe07fc048c61d005d023600a8213094101d622981ab0d0a23b200ac1ab00d2114c41d84290bc600542348074802b00bc07980690bc629340d58453107610a40d1868508ea00e40098395011a09e400a820b040608ec0f4877d119e09a49ea408d8bc629340d58453107610a434280790efa40ac3d293d5048602343cd946b2a160b1c344408d805e178c52681ab08a620ec21481a30416080c4e8815704d101e611d80d680eb20ec26b95032a3e2e14b684069805e01a422080f303e611d401c807900ea02341c4909280eb01a401c840100f201d40798069088207cc23a82130072022c1c988811f6e024c2558463013a32cc49c893f01d203c44b1892b11923cccbfe84672b7656c43db859b0772038c783859901aa19541c798871aa9022e01c909280f303cc03480391102022c08382891c6e03cc03a84750116041c88688df125a119c12481f308da21a4431869311c625a401c80691116004c17a807305b605fc0c2844101260df447382890ce210440cf888101da00447398df31e7e09e40538f0700f2024410680d1212a36a427a875f084503465a080130d8203440b285db1e6613846a49529130203d441587aa8123022c08380f300d20bd422080391116004c44080931be603b47398279014e3c1c03c807503e611d488688df125a11b443184111e7e599416d846707b221a4471896900e605f41be8289073e0044048855901c63ccc068952902c209cca639280811703cc034888100ea11d40768213007208ec4458013021a022c4b18c3e811700e40088e7303561ea479f880f075608ec6d994c11e66038c2f68f0701161d1c3a68dbf1aa904362508fd70a824ab2083c069110200e4659407580d200e420080f305d60ba4034803900ea023404e83931102300204ec0f300d211040f9847501da00e44408c011ce612ac231893f01d203c44648f330f6e56ecb6080e31e0e03542da838f1e2e3552046c039110238da03ac0f305d601a401c88811c6e0eac079806900ea220411d820d05d2110407680391ce632cc049830d061637cc13c80a71e0e023484a8839142901d607982eb05d201a422080ed002200e4440809d0126041c1d5807501c639cc65981ab0bda1ea47838f3f021a06046aa410d901e12e4c0b897911f200e412a874d056a022c03985591e65041e01c8ba0813b03cc17582e900720c341858ba100d20df444080f301da00e403a80e31ce637cc13c809d011a3c1a071c039212901d66d480e30bce01d2046c0d106ea1e7c3db8f332a5202342ce896512da3cfc4af88e70aba443425b90cf19650346074810d073a3d54799406981e607cc23a80ed0d82004401c8e7116762cdc08981c100d232c40cf910d0126237c47088e311ce24b460d8969005e0e4c1c08395071a2ffc71a80131b1e09e47a5809d25522e4478282f1078219bc31581c702fa06140398079012226942ac8f2111de3cc413784e12a523efc43a4069805e00e4c50803900d238d407982eb043a070c0e0811301da39c40f9847501a224c49548f4a81f303e410f83470c722434452858081a3084c48384a101a2113c1d693d481a300e46c78255063a0344083976710e24c5c7fa85c4820f5aacbb49857262d01a610e81c30382044c01c80ed1ce203cc0f984750d8200bc7a598a110ce0eac01c801103561ea479e85fd00d21ab43588db329823cc42f68f210a6a3c1435c869d131216744b088b5074901a601c801103561ea479e8309064261342f68f211e0a12e403495c92ece113c9eb4069807200440d587a91e7a3c1479084b906e6083c0c6819300d2041c432902d205e0bf455a4373807260241b98d8f08061c4a083c011041e06340c9868f020e102c1ba4373807200440d587a91e7a3c1479084b93012006c5b68d8f081609544d086e526510c863cf87b71e620dbcc1695591e423c14667881e861300e42c68d8f2ece5e6210ec039043a1b5471a421d807203b473881c3038200bc1be8039071a363c0c0c44f0301) (q (ReplayFast.packedGroup 6 0x223c44680150426128402a81d100d238f4079801500aa084c2508009111e0744034802f03e611d401c82eb070200843fe846710c60ee403c8d552ece10f412a928b071208ec8494079894201a422798870842194443885c5255a4e349d0820b056e29f2010c02f070203cc00a805504261284004888f03a201a40f98475007224cc4968729127639dc2558dcb2126355411d802080d306ac41d84d72a06178c22980790d0a547c3b6875880ab00240768a0501da03cc004806900aa00540f98475042600444438e6d1c2a1044630808512722504a54899f1cee15dc1ce88f12b521b5c73380e9033a166c11d809d04fe029470383a2810b03b40798009002a01a401788871cda10446308e1507020154109849b08ea00442558dcb085a357456487450ede082c3028c3914f901a63bd8054802b01a4042877b001203b400a8a04810b005400480ed140a01a400a800901e607cc23a80ed0426004404588871cda00bc2088c61010a06e412a838d08c60854074809707562ebcc5d85b91cce56ec7314097893e0ff4993820b041a5724458832f070d022e0348015001203b4008843f087a221c042cc6103723572034c01500ab0024076801b910e223473c4015801203cc0f98475002200e400d80150cd610fc88684bf082252cc443888d11be52a41be817d125a265c02a98a11b0200bc1cf83931aaa424c13c80a700d25994042881919a261343f889e90b3602da042d4ad0ba2190c4f49849010a3ce2034c02f02fa218c356886f08d611b4a60862707ba0ba4a74967680ab006c00a819f001219ac21f80f3221a238460d81c700e611d4a59817d097e0df4447888d110e1044ab380ef073e00ba00dc01b0012223c0e8401b805e006c1d5823b0302006c11d8011075600e4034808b087a355425484d72a060d9c41d8685011e01547e48fcb2a161532045cfd1011901a6079823b001222340f98475085a114c4438d9704aa0e34942846301d2331a00dc00901e607cc23a802f003601a4216844f110e022c55b8c070956239423189410c6203a4078899f1e7230d4add89e88117223400440698012006c01781ab002201a4341808b2a36034404b81e70dfe274c446800901e6221c4f4847500722adc8498d9701ae3d12045c00901e607cc23a81030416603455b808b110e365c21e846301d203c4b608f3880d3002400d802f00d209e41d4890b01a2040c105820d040603e4c0e8137292503e601c9093072643f4899919907c60f5413491a5232e321c77c40d1805e163413c890b0752084c04680d101f20d9411e87ed05425be4c5381e281f312a446d40f587c6277a068c6410ca25bdc94688a3310d023664e8fd325c208f42ec4069805e01a41059857011a545c1cd8828811b00bc0349857041e082c0d590c915225dd415040698012006c01781ab01a2078c0f499210206083455b80692b925d9c45894cf065e21ac00783d1110e30dcbd8851f1e8a0d442e140698c8a0834017808d00d2528cbba8b9916d9035e2dc843d04290346467870931fa2364046c02f01e611d4106820300d2258c2e4830531565dbc53787ed2c960d2c80e89fe80d300e43a7843d1aa9006e01781ab1076038c34281a308a6205c03a84d708d204843ac839b084e0d741464015801203cc0f98475042600e4443888d111e0d1465c802f0ef6038c00a8cad185a09045b4843d04aa0e646e5821508c624ec093890503dd0056004888701e600541a2800908ea084c4468cb90ef6038c1ff8761195a30b46478c9b087a0e347024015911e002601c80090026006c00a8dee8013006c0178069011a20ec00a80f303e611d436082130072035c0048c4b01ea03445b1837919650346017803918960bac00887c9194e17f42ed8cb309421d8443392a9192a24cc35c89870a665a4c07c87af2cde1bf49d795b30a92152c06840f98b2a371cc65809320264eb207acc4b05d607cc23a8c9f0bea03d41a38909121a24b439487fd0d2e03e207acc4b0f4e32ca004c039002a006c034808d107600443e48ca7042600bc079847500121d8464a86b901c630a465988670bfa07cc3608dcb127217542268984801300bc00a8039003601a404680e31852095421e8cb301ae03cc0f98475042609045b18dcb08c624e449d80e901e224ac4828c9f255207bcadd82e90011038e00884510ae9035e008803906fa0e341c08c2901ae312a00dc02f011a01a40798011007212fc2088289073e0df400d83951c5e362400980d788a220b2046c01500d203cc076803918b612fc2088e69003700e4017877b072a004a00ac02f01da00e400a808d175a006c034868501e607cc23a8011072639cc44283790026384c3098741085a356c2558463127e03a407888c91cca56ecb608e611cb616d406a838e81a350c4049d50f0411023607680150072024c03480f308ea084c046809d8ec200ba046c01b00d21a14008861301da005401c801b2dc639a4730806901e611d410984551ab6023432a8e09093e396c25c823b2dc600bc12a88710d62254433694cf2695023607680150072356c730801b2dc639a4034868501e611d4109802f2b66095424f8e5b132a215c25c94e52695006e00a801131920234068823b013a075c00d40d181da005401c8069011a11546ad884d085a202407981f308ea2eb41c483990956) (ReplayFast.packedGroup 6 0x4c62e86db03421adc4d988a712921302119c393222a0034a618139060a1bdc437808d12c628dc28496271082172419782d10516010cae48b1f068e0c941bb8379046640e481d86b286f33d7c7ae86b286ef40bcc4e42338aae08ca192d035206e1aca119c9a9216504e6197839305a20ae41459115008600a4ae48b1f02720d1c27b938f04660c4c11b87110aae4e4486c872f0aaa1f5427f88348467572458f8347271e12b4124832f07260b4415c828b222a010c014951d0a624e4c877937327da05c405d84ff00b61cbc3858377113e034c1df894505de262a09cc13906320c2c1bc812f21c504e609c87dd046504e68c89089239645fc8ea832509fe1c2c39787e1027108ce18682370466463c83c8173122a12f21ccc6451c7d0e4e88a800d163e28acc5584b1071a02343598b1f12c628aa1c6cf8516a64162183c84b0ede0c1c3f64387a22a003458f838714560e3434286790723592c182438d963e0e1c515808d2a3a445402181e90ca60e24437855e871318fc86a4387865e1c8c22a8c872ac20e240ef832f05a2115404691150086003400595c9163e00e4391886f190e592c41186f10ffe0e341c8895107261b14359838731410e4e2f987f531410e462b795210d422f521c6c0390a5a139432786b30a8a54fcc504389811a2c7ca8e8210823b0034005811d023e0dbca8343878fea160c3f6413395ae04ca1c0c30d046e08cc8c4918f11d641e2046c387011a05e435886a50d562c7c19781f9070225bcb38964b0fda142458682d12f62444c95a97be87032c7c1c04387811a03421c0c20312fd0de6185938f277a4dac1bc90e286ef0cbc14591150086572458f834721de4fa49b993ed00b6562c38584ff01a502361978377011a0ae422881f90702080c1fe4381a22a010c01495c9163e080c0fc849f256a42bc1c08319229d0e06884943128764e0c1bcc7e109790236355808c86ef1aac428808c86eb0dcc81386b3011b080c046437386e61acc101921107aa4aea1b9cfab07aa408a1b4c735118d0d9e40e886f068e458455e836710a246641e983df232e542c89943679efe3e04b3891a323421f547bf8f8100721fb400980bd068a199c4b18187115a44ca1a3d5c9233a468c3889115008641eca8e913300520cbc145834705a20ae48d0917509fe1f5402d86d9136626e44a488af1b9d0d1ea8e913323320f54a619196866b202455383e3114644ca167c2cf119d0cb67438e83020633ca190c60d0d910c261758e8685eb10b408842138cd2084a088c57f04160bd408882f50afe082c94b42f58afe082c1f083d325ad04461eb928680cf20ec34281ab0022002c0328067022222ec485947f082e1a24c14900485b74b3494583d9242d0a9e7fa904507a64142144d3c727aa0f54924427f94fa368a139d043209e0f4c7f9426faf8227bc0f441b5808206d2133d0330fba419a121c24304ce4f6c9e783d524a1099e133826f07aa494c3e2924e84df4f643e293dc84cf4f443e293cc8487090c3e587d924f6504c1ea9426848750a412183d524f21f3c93e4243a8221f3ca0a421f8366365210ec4150d95084e8b183d722e1082624284931d1107fe0fc821083df12842f1412d825a049c83d41e78256186209ad203026a41fa0e3c3350d9e10ec19641498d86052492283db24a905261ec8d4e828305240a041ad929a06b41e841c3aa9220040bc894d044d07063428896837307e4291419fa5c621e4965419daade32ec0ec4181a7f263240c041858d8e5cd20c0c18124624d6c1f193408303060493b83e124c506061ef83e5284505fe95a849f287249ac1f2934c82d3190432981e482b7076c0ad824082af4cac9e583d9249905260a4935507ba4cd20a4c3e507b2501a0a0d259245e0f6c9384137826e4d6c99c83dd246104de09b940f07b249da09bc3db07ca496a089c1f902250486287887c8227062c1178115021e133a086d7170b72138a084c10902d1041e01c8cc3001235ba07cc0390d16002407c80131a2a169469340f98072041c07c85a71a25041e2de85ab1a2103e601c8d2500123b3a077c02f0002534c04280ee81e700e46b840ef84c2027406bc23d149a3ee47cf83d91f9902767de8fd704aa32f204bc03916f200245e44085813a00bc00094d301ae0214228809681db3ef47d083d91f9d025e95a8fd71faa08f2042c02f0002035c04b80ed010a0d24b8340ed963e216206bc0d107525c1a068c03931410276008809d016f03740a080e110f9027604e802f076a0004055c34d06965f9a04ec02f07520272053d30f244a0f7498240a5a142430204ed7070001025e16b82c32e060212045c011100251fc37c8db931a9011ebf3810f0156011a042c02f00020ecc2f7880115fe2934a6981af0ca208f203cc06926360c6c8c7406986220c4c8b54055a74a509418991b88043083464e4015885e110467740098012221c00a800901e6223c0108055068a0a2471d405581e600540178009111a0084034877b00aa31442088e3080ab03cc00a802f0012223401080690426128402a847505d60e0425f8079185a114430880f7027613a4a6184a3255901e600480f3002a00bc446802100d21dec1c084bf195a0bac0f98475042610f412a8dcb0712085449d8b69120a1d8418e831f0aa6326a034ce3d19720e0425f40218012))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba00cc03917922834714909316b2017440e95670f42201433b8bb110e205f4027842d2a5e1ce4358870316e21c6c00c954303221bbc112405d941a00e4714909300ba066c42c81eb8eca1d6c3818870833701745ac8b77007238a4849880910de066c0fc818717921ad4404861512fa225450698ad03b22ea441d89a7178204342d28bc3178a0dd4af3419b96b22ddc0c3803917921ad430a897329522dc461e8bb080bb2d645bb818700722f2435a866b21260174404861512fa247c216802f2c660fb45d883bb04aa2ea42288b8280bb00e48498e2916ee2d640c3842d17921ad43358a0b141a0264438802f1762218c358873916e2001c5d4883b08a256cc5c180b302662f0412a8df517861bcc84c820b041e2794ade885d1bbe607408f4007830e17f435f883309120eec0d0945f0bd653d4408880d1246249c49281f503ee24644968007119a27c41f384672bda21ec12c878700ba1cc4aee4099944e02644438a0e82a351ac3cd881731c9026650d8099144219f40a8921b13f9054650d8a0f013228844e089fb04ee2ddc2088a068133289c4408a0e80a74ff4125820d0496012404c86030c1207ac0cd809903d6092cb8180490c06014ca73864b0c7e054488a920f20c641648348f6b08be13fca52424b8072180c02994e70132092c18186a70ade107c14d869f0c92192c326863f0bf617c42b5859907121cd43bc438980a6180ca73824b01320c0c325863f10be6282181c6030d4e15bc20f829b0c9618fc3f4885f0072370214dc29b1f1a3e4c2a78f8e8497293404c824b20b2412c18183d72a3a41b2125c24b07120adca6f8089005e615c197831307810e2604c86030c12193431f8389009a4ff426c4389a7fa092c353860300a6539c2b780990712192c32684270c06014ca738bf7071a414c7c28f631f5a41542ab84ff030e320a1c6c38d08660fc41ef8f8287e30f541f98fa487bf180c02994e7208e3d84824855709fe320a1c6c60300a6539c1c683df030e0f5462a904687bf180c02994e71f623ecc7a9855709fe39621c6c60300a6539c7c68f6d030e3152125c20f0092180c02994e702a244543a1415184c2037e106808481330b2413082c9005e0cbcc2b86070c120f44458824b07820c4c0444053ab92026406f815100a6010c0179115059e0e341f883df1eda0f8c7cb43fd8d2a217a029c63f0c9214b438f852902a2037c04c864d005e53aca728b0d00a61dcca43838d121617fa1f8c38d1f6a0f8c83643df86320e347d483e3207d0f067b68f9707ba3e0a125cfb520da0f74825415184961aa435386030c12192431f804d03360544296827504161eb20a8c6090c0601340cd80a930ad037e324863f27fa2fdc29640998c9218fc04c970327fa14b204cc6490c7e02647ee852c81330264324863f2df2149c0a8802f2f360f0204cc24b0c1218fc1ef804904c2531c38f809901bd0f7e353856e8427084c3349164855b3fc47f786b2833f0ab4422884926bd0446088819e878308347ef43b3893e4ad41e586d316490e9642a865b080e365206fc0df004d0e8e9da91c5061e4d4a1cfc6ff0d0a025211cc59b0472523c2db439d917a46521c9c39323b221148dc439390861c3a1c8c01d001e039a1c5d4cf04be003c4594387a9ca1fb21bbccd10fd90dd63d987af0df90dce262948b30e6549c40c853b0df10da637484da86c70044309420988f208221aec0310979076633281d8864b0b3c61c423580221c0a085c7bb0e96225c0d3823528ba22fc201810a860f0d8c45543058e3e1faa15ec7b305790b9600881f928de279443e42938622447a0f3c4cb0f8104d614990d282673f1480b412d826a036c099812d212104d60f38134857b13ac3af954084874e0c9a88291221104ce0998ad701b508ce62e843306890236437824304660234216911500860034ae48b1f065e00e4a8e824b298616bc18383050b920bfc4b1856f057a0c0c1ba82e51076516c430841314065c3c32986570d66635c10185f12f4a1f8c1a242e590de0b94359820303f2444cbd292b5068a1f4ca1f4303a0960f547da42e58d8e5b0c24f905e857b078c1c489d104065ca2121c233011a10b488a800d163e5474a6185af06060c92119c36906e64454006894f011a10b4197828b00865474125830705ca08cc15e96030c0a090c1a28433087e367c8034233811a10b41b99115065e010c11942e586e6023421691150086003419782ff06ba08ce11982e486e702341819115001a0c962ff8c8707210c0e88a800d129e10b4197832510c213a418185092c950c9688a800d05fe0d741924369811a2c7ca8e8723298615e2192d115001a253c21683052c96321c28497b10bfd08ce88a800d3156253c046832f00725474391824b1012207440a83070ee61dac1b4879100a208cc0e88345002610fc1c58ed884671f741b987c7207907164a288f5132623cc457872f00b61c2c27f89710ea65ed40434139a6e64fb40e280d50a410236437832f07260b441c3808d05164454021800d2b922c7c01c8809298604e418285c912c61bdc3f68051146e1424b13884108a208cc1bb8319073a0c9435986c72d86127c7c543259f220c947c6439d9e9e3d44359437786ee1f841a2801318ba06843cb88a70ccd0de60c3866686ef41ac83486b2864b1f8427f90b3068a) (ReplayFast.packedGroup 6 0x20340c480ea8333061c5984191805e0ea422984bb034622643a7407b875601ec01c8007180101ee03e802f03f20eac1d48199038206dc03d819108ae11846ef81b32bb2126441d835308560ee410681b708ae118441d843d04aa00e43bd81c91276234c6e5870d08ee3a820e4c039123224b41f483e71012061cad98ea1108e11dc2339081062644220c8c02f00fa10f40e0807b04aa0df40e4846f0696372c49e88f7056a1d1c0c88c9c839300bc03e843d03f2095401c83a9008e08340e489bf2bb2066e1a683530335072699f88cf21f107060cc802f03f201f401c83a9028e070422b84610366576424c8fe1107603a41a98c9f08560ee421e8255007231ac23b88671b9624e449d892b2a8e246423583e90d322024abe95b3191107060a3819900fa10f4017825500720ea4635888108ee32c444c933f25120d2c0d0c20d0e9d066601c8199028e32ca0ccc02f03f201f421e825500720ea40db807b033206ccaec849906a60684230883b08560ee43bd8f3f030e072438641a1805e07e4aec8353069a377c106849900fa10f41d4819b8bca003c34d4199807239cc0d0807d007200bc75589bf1b9624e449e89211836518c317955683230834015407d80720ea403e8d91075200bc03e803907562e1c08381471852064421f81f91ac6220423b80471b1e64c4106820b0ef624f46c48c1b030e1c340ec91391af6356c06a95d90ce6360a0c8c43f007211bc24c99311b22356c6b182b1127101f60cc8357033654dc1d583a9032206640cd8119005e07e41ab835b01d20ea41be8887111a361c6cb8c2d0b5a1dec33580471b16057410695a91b0a01f429b8d7e836310b4369832103662e5a0cdc009110e06c20ccc887001206c40cc83a903f2062c11695d908ae35746b2821f0fed06661d483ab06fa0d6444381c1093235940cd81910332357421c85ad1afe548c6c341c1801206c61d48cc48337062c6164199910e11bc1d4800900720df4662818b09321b4c10a8d8b0ef635520c8c0071719051ea9b83570315018603083a9028e056e1d5803907521f9c8a487e91aaa424c222874f02b6054443b887f155e0d440ba80d5212a063c2ef980500f1063e986935d053e432a0bad16b22ba0a7c83a415188963b8a0a3c0391aaa11143a78459098e1182030c7e722921fa42cd87c300c20eac5488ee910ee2abc4e580c90932062c08240c9979a342c74381f315220c8c01c8ee106fa3ba41b6887710e63b2455780d50c520d4424f916b22be5f94a33915d07de1cac032c05f050501863f3914900c20eb45e68e2722923a1c175915f1ed203542e68ec880c30ebc2ed8f6880b34c64189916880ab01545db8311005603248ae805900ca018401c8f751186051c0a883b7075e0d4c1a8800103a6120c1ea933d02f205d412081dd039a5f4420d905b0eb2144c3f54175843e08b20a8cbb702b200020a3c055062200ac23983e3225a082c00040c980c20c445db80c90e5e0a743c28707028e054488f835b06ae45248b383f504e223d449b82f882a30a74383805f0faa429a0a3c29d07620ebc6a987c3028e1104031911e81930c8c199911f028e0eba030c8490faa0c445db82c122ba1cbc14588c30e0e063c03189b1223e1fec03080c904e20fbc1f998c9267903265db83110662459c4e5800080c301840088f7508e6084c1f1912d008205d401380c92f7621ac4564055861a00ac9fe8347066a1462015c74f00aa28ac01593fd1b4900ae015815114561d3c0c8819906264da415b825f0dce098c6d391fe833345e415b832f30ae097ca6791bd226e1bac00783dd07a2469a0c8c02b02a200c425687070e9e0914397805b02e6034c8f583ef0332461c3c282ed296a06448d341998056054414f84ff021e1f5436c41518e9e054418995c9274505463a795c92369034e47a899311de252427f85550f2a1b62015ca2b0e9e4e9c8dd824701764ff4ae48da5283e13fc01584ad0e160544a15832f2a3a0a2c15b926526f6016c0cc88ef01a625240c184c08333016c397824723d625141f782ef29de4fec0c8c3bd077e57720a8d5c9283e1c2c404815130ae097ca67851f0dd614e20a8c4ff095a091c14582b726f61cbc0878755101e202c26089470ff626341778944821f13fc4d989b9129222bc2aa80d517a103f616482d70e4d038e16c80fc81335be41fe406793521f84266405d800e2dfa00ccb69000f026401c90931c5200644438a17143201745d6847d012e00bcb12842f03f22ee40378b77000e2d8c117946f2a6e019c0bd8a03093a0cbcc64835724bd01be40e95670f9221c4aa181990322083c00f885d060e06c2033c22f0e89001e43388330cca0684541800680bb00e48498019110e2864714883b0f922ddc5dc8477012e00bc02e8b63087e061c0338df708a21844071813b174a0bac91f820f2a3a1d3a033ca1910761f245bb8187087e2e6c5c38255095624ec49e891918360fb43868809010256cc5eb405d83f220eca8f822f02a251ba00cc0391c52424c00c868500ba06ac26b950308a6205c308880904de01d40d1802f0eb61d645c198fd0e1208fc2f1825500ce0a1437683511579017601c8019141a424c02e822f03f251bca9b81a7093a044c08a810f0dfe0704c8d817b03860284413405d97522dc45d8804f892a219c6e888df125a)) (q (ReplayFast.packedGroup 6 0x3ae403285d30c363b3c0788f9a830706ac0cf935f200640149b288710e9a21fc43b86ad1d724d5426186832ba61a8c6179552827f116424f92b5267d03be0e79293012f083c077404f805e0ea41d5801b00520184027813f04aa060c4048189012e4a220c4c3ab0036001c01c8241041a082c342819102fe0d8c24f92b503b6459c09890c4830700bc1d483ab003600a4030804f027e095401c81890482064424f92b5267e060c9aa4189a5124a5c0c1c8510fd504fe6b680391ade001c3f580e70eda359c2df934110a2025a073c0391ade1ad465f8d7500221fac3b687650eb6359c2df86bb132e24ac381914d1abe21c443381f3101211ac1ec959680cb1b147ce80f11d9d013e3f48061005200e41d5802f0646013c12a80e710de04941f7950304824a54948929311a21cac3c1834b069a0d2494591e700ca4a02092d2b5093e3fcc7fa928b041a080c2af8aae80cb019417c40e7805e09543f4801b07560ea442c809790e26424354886b012e4ad424f83cd2516082c0a040978072114c41d82412b6623440598133047a456a027c7e90b36006c01c83a91ade35d465f8d6d2b52265ca54804f101221646af895b187a35642298c20809f006c1d48d75007235bc0f68c211abe06440278d5880c31dec03040838cee5b8c5ec407db1fe16fcc46407b9bd635ba030c039005e0ea433d83a9005e00a4030807b0c0600e41a5834912c6355412a8ff1267e4ad42108b99006b00d455a406187521184b7183a9005e01f4230867908b2180c1d5801b000e004401c8083219e0654390812510de206437c96f31b721e4cc6086af2bea188c6aa909504aa035488e806122d1020e1d48461032a0d241a6834b075200bc03e84610cf211641d5801b000e004401c837d2fb2049443788190df20bf43c88083012e194432a89ff31ae080c3c08d5501ce09546858ed301e2479a073cd5504aa039c7678d0701e25f548fd40e790fe44ac26e89d51a19020e40c801108c219e4bec8459024a1be43c8886f07a252bc57180830422554c07383730e11020e01c820d02a20cb480e848f2e16341a03ec46101061162014c3a9299e0cbc03e80290a360abc33c8460805304fc1d4802f075600a413086f302eb00048ab40fbaed221c2014c07d027e00bc1d4825f0dd61b9ca67800f001609841979857119e53345fb83ab0036001c01c837d0482077c1e886f310e200a4431807708a603ec95a849f276d01deb86909501aa0e72014c3a9005e0eac00d807d027e1bcc12f86eb299e003c1e880390482077c38286e70052002c130832f30ae233ca668bf7000e0df43e1830510e2166c431807701f605441968d552e1a425440780d51a163b8424786292b523b4c4d185d311960e3c4f940fb88a6215c14392b5093e1954412837b0a5a03a407d926907ba4ffa07dc33b20123bdc17d833d02ba392a03bc07708a60a1c95a849f287a510ca19938501f6442a03bc247065a3554b86909505e20bcc06a91d9211a450c8e791b123be1cac03b8183095a0f0caee40fb89fe03ea09fc3a9116103ae66d9140800f001c5e7409788b204fc230407d805e0ea41308bf7012d01ee0c4874e803700bc1d5807d00f603ac00d8255087a05d40cc81c90fca1fa40e081b7039f2a448a29293252a4a3c1a6834923ce0cdc94041c1807253fc428886f14b207045489145251e0d34849812723cd07060048039040607044b186b30ada0d0484a8f770aa640020e4c02f075601f403d80eb0036095421e81750332002401c81c90482073c0ed8203036e21bc0e0834b0692258c0ec8f5713fe1accb258ff308a64ad20ecc25506960d244b18f5715c62ad432581d39fe610ac95a41c986462a448a2929325220d3c1a58887252a4a2c5bf878305f20354c2a9684836f00bc1d5807d00f603ac00d8255087a05d40cc8009007209040db81c1910e223469d84532b8618f20dbc3ab00fa01ec075801b087a00e4438820b048200241a58b9902824ad4443888d032234ea0ccd2890416080c3a78fef12c60ab45cc82e083130834944417581d600bc03e8255022b083c10680ef2525006e03d807d087a00bc0fc80eb04aa04549a29289041a1d3c8b2834f06960d249a3933f260e0d3411691f92bb2191c32c833715fe4d0499987e907f2217c00d4115828e01f421e802f03f203ac03d83ab0752115c6ef95d909323f8410680e9069a0d4c1ad811508c2115c41d81b308560ee43638255002201bc52681751012214c43794ff15c60fa432d853322922abc3f58917123a137c43b859b2a8e267c2bd95a91e5905d612a95b3122602cc42a8079831e05d403c831305ba4c02075c07b00120ea4a6694cf30ae0cbc12f800f0dd603ac3138887031206646974189875200bc1d5832f299e003c12f86eb01d601ec443818900122234379826130ae533403e843d00720df40cc84af1a7603542dc8569042a09040c892b4833307e40b7c14707a2115c0b784608313002401c909316fe051c0fc83d108ae05be0d995d9093220ec6f340eb805e0ea41308bf700fa10f404bc8b1005501ee01c800900f634d401c800900f6297453083ab012e01f421e802f04aa33dc440847710ce34cc6e5877b127224ec49e8d2b124224ac4bb891918360664609819119d620cc1dd83fb10f6518c1f483e708ce1ccc136816f1022) (q (ReplayFast.packedGroup 6 0x9542228431009e1fa40a3820d00fe0154728807d19d101fe770806900fd015601783ab007e4ff412a804f075200a4022820d03ba0734105842d0eda12ec26b849107aa1d6499e404f803600e4014843100aa394436e802f04aa00fc1d483ab008a07740e6820b27fa10b40038147041a33a41b68e4b01aa3dd4319804f0aca5b9202ac029088a00bc12a803f07520eac02293fd085a006c0038147041a02841a4809d01aa45ac154805522d9027601c809c8143083422282550072013c06a809daa0601fe7708d0b06da3b22027c6f522d5011601c80a10da500fe0148039075600bc1d48045007e013c369809d00fe028612081f92bb212641a981b080ff095403f409d805200fc027860d085a0ea444c407fa1460acc948404f805200fc222802f04aa10b41d5801b000e0ea402786dd035602747f194831d7a01fc851409d800e00e4770842d028e64841058d0b1db6521c1b689f31d922c041f186d0809f00a4022842d009d01f6034836d1c95018632c88a12191013e30296a10416432201fc03f0752006c0228029085a0d2c1a68349009e018419086d300c75374210883b0852536c0bb947e80c310b47f180c910522bfa027c3a90756006c01c8d6f008a00a4216820b00fa32fc12081030c0a35ca01fc3a90756006c0038029009e1e7c1aa83590f6e00fc0a381b0809f006c1d48d75007235bc0228029005e1f0c027800125f230fc000842d007202746aa887f06a20d5c44c92a323e6234412d8062809f0ea41d580390036082c1068d75008a00a4216802f1aaa013c302835700fa0902027c0391aaa013c44c8aae809f00e46aa887711324522022c0290756006c01783a90fca1fa4a7280451aea013c1a6835700c2027657e88770a0d013e0038d75014210b401c80b3009e0d2c0648aff1aaa02744b18b9915c62faa064c42d0842119422e83f51ab102ce05980391ade001c03e820b197e09041b6810300f635ccb4c807515fd02ce0038d75014200e46b7842d06f60e6c03e8cbf04820db46aa807b00ea0602050c34906a60d440278061841a452443b8aae809f086400085e9025647ca022c06106a600a40178255075253943f487e50756006c03e8045009e0954a72842d0dba5bc434281a9114203ba03ec1f9028e5764369406180520ea403081470da612640d84061875200bca72802904aa006c008804f0dba1d943ad87030249013e01783ab0fca1fa41d494e504aa0114014844500ea0322022c039048203ba014c0290756006c00380390752051c02287e9009e115c2308fe10eda01f4030404f808a1fa43f2804f00520eac00d8007005e03a405080210e9d02860fc801100720d2c1a680ab045a595c1068115014215c42b6807d099214f40f8404581660114078834f0fd5011601480b3008a1faa078c029016603c402781a1005d03a6017802903f20ea46ef95d9093208340cd40b38052051c027802f03f20eac00d800700720ea41be87e70166115c6ef95d909320834074834d06a6452455788771aea3b8c64082550cd601e40ae95ad0bbe3b2a059c029028e013c01781f9016604fc6ef95d9041a47b2059c04f00360eac01783a906fa02cc09990ff21860c4412a90db1aea0d2c44e413f8052013c01794750bbe04540558c9c822b07e4363820d04161d3c1a5834d12862bfc116857f0c9a651a078c14703f20ea422b95d906b61faa050d34122a65082030c0b30266000a027c029005e2fdc1d48261009e0d3401581f904be1baca67800f02dd013e1308bf7116207e4aec802b0316115a014c02f0752006c1d5800700521e7c3db803f04aa1f943f3835906b600e40278d071d9e03c4bea920723f601f4a6688cf0a55013e1d4801b0756001c014879f0f6e00fc3f287b10f6a1f9c1ac835b06aa0d3c0088039005e0df40278d0d1a0621fc2d68d0b00c24ad4234824104310186114943526fe233c843404f809e137410b8e7f1daa1bf4283895b10b209042298e4c809f16b4078966b078e482201fc0391ade32fc6b5914d074100a601c802f0752013c33d8029022a00e4027801b0756001c014803f00c20324b86900d101e198c1d48d55005e0df43f581cf0e8e054405087771a0e5f544ee89e303e652a449588f92552086c15a82e9025601649ac40c9822a00e400d8ee11a160eac003802f00d23b241b681ce80d303542dc9168807f013c03080290756006c0038039005e1f0c2cd87e9022a00fc7748d0b1dc23b6cad489971332241403480d51d92173446a8ed280d30df48b7831d05d2032201fc04f0052006c01c803f00d2028643f815080d300bc1d587e90036001c01c83a911a24a441a689631aaa21fc3a691e71a1a03c4bf1403f809e018401483ab0036001c01c83a9020e341c76b8ee3027e3a0c0dd8c7b00d2083401f4069803600e46838ee30756001c1d4810700c23b5c74181bb18f65f54014804f027e203c3f4802f014201a4461834b203901a601c80690696258c94593550406651a050c01b005e3ee47f9834b02b501a60d5874f155e0d44207807903c2196c2898eb90e9a019698d806926b900fe00d80391a0e1fa40d5880f005e09541d580070752081c107818310de028451b9553007e0f140c480650e9a3fec35940a18b36203c00380390d4e1a842b18435212a028435c8eb91dee01fc11541899a0e) (ReplayFast.packedGroup 6 0x5cc96741e1a5aa487c1ee92fe838b485c1f292e8836b12d490f41a9807206a20d8c6430d02078201bd5c9006d066e0448a991f2501e612a8078832b09040ba413d84822a4209cc3d307aa06d2094d135226244e42c2912e81d704bc075410f821e311c700403b84ca307c01d813e82474794091913c8033001c21f801881a7065433c875d0c45016e1f181b080770fbcae482cf080604f401d812901a60c4c9c782372722436414f805a81a745d429291a1233a41ec02dc05b01a6562a094c319070100eeae48139025233340cd919123aa472c844917f064e00ec0e2413f983e08ac09f812919b508ae60f822b06260c3410d422b97f60f742e542298b161f020aec15d0b4104e68d193e921de16a409c421f9ffe0c347f4421ba32e46941ee9132833f46b489f83dd23b1056e0ad8c310626147a095c19f025507862cb80f883a704ac0f0933d07ba12420e7c6911c464334741403781d6073c0e980370176154493a940d07ba512a10cc02b145a3fc430742178936122c55742138592615a0fbc3dd27cd05762fb802b02ba0f5c18c851883eb4bec1ee92d283e7475c18993be83e3578446241eda596175c90a416182c20c34618411782e64bc2055c06d0d8e02aca37811682a305448d641e184a64cf41ed812a83bf071c28141dd85aa0322043c08703ba505c1ec927e83bb0f941ed925c810f4d8c91983dd267500c602d84ff00620d7404383851b7a22a20ecc04d05ca0894323850881eb03d497f41d3a88a49cc1ee940a839f446c84f83dd21e9073632b86490c9e10ac01ac9630069072636396c3093e0a9a0e0c62518f506ee95a849f04fd064e11d8193159506dec3c856e836b12441058a908257121c095830f06364f0a0d8cbfb0a3204a45fc419f87c2067a0d4cc7b0012304a0d0c71d29e101ae03585110b0e13ba0cfc3e30921066eb3e91c3061a46220ccc0091c21064625081c72e0e1122052c0a5214243dc1f2909a8313069cc2d41838a3e056c18c816182c236620b6c16d16d9056e0ad88928303127c95a8eee82df490c63a416d82da5e7c14a8d3f06320f54bb1416d862a0c5c8dd83d309a105860b083e307aa4f4a0b0d25507ae49120aeca2b0b422a9c1868c270b95056e0ad91b107aa46f20adc3e307ba469a0a8d1ab22ee05cc83e4057864657248d291dd2362450c8e783d5237a0b3c8468a5b23b205cc8c0836106be477c02b9128828f4f249b690e502e64f32097c13f0a3e0a2c16882b9025e00cc0a8911b289e4e1ca228147288104be93c927324de427c91c84ff025e159a0a8c03307ba502ca089375280a43d40a3c32b038904fe9f9925107ba4f3a09ec40505720e2a094c30b063200da07bc16d029233741ed83dd0c01016612e812906360162045caaf199209e416182bf0056230c04581c7045e1294087408b84f210fc22381c7040609e413d82bf049a08c40d9822d0efa04d441d8611084a03dc31f886f10361bf4359878b011504d67138e87091a3ba2087cc4918c612346404037a78600dc920820b187d00deae493b90e2a0f8c1ee93a7273a0b3c871803729ca0e2c9de83ef080a1b849b589470e5e0a7c3fd96b4806f00dc14582d105720b249de936b272613fc39781c5021e0e143a94133862244c2095d19506224772094d16923a20c448c641258b3604ac54889cb22420a4c89340f3811a00ba077c1870031037e0fe854313fd011e07780393142037ca8e886f08a200bc102820b041e0e6c02392b51fae2abc7ea848081bf03bc017951d041e00e4216880902fa040c0798d7104aa0fb448e897b3142037c40e885106b2452408a80132c56199a06fc20f005e54740798aaf007203bc00881031ae2095406f950b31421c5c95a881d109a214422989e5022a45241aa842b036a01e208ac7c70f9a4d72079c01101de040c1be80df005e5474a85820f10de00e4216880902fa0ba44b1834b069203cc12a83ed12366284483884d10a20c7c08688ad1ffa40743ea8716821b19340e94103805e5474107886f007233244b1810304aa35c2081c20f05be125a06fc20b041e037a078d2b5093e1122077c02f2a3a083c00d832881d3006c1bb40e782c204a402ec0070012017206fd6210226115a064c3af00360eda059c20f01bd02860d580a0813b1a1404e40a1aa06114c34287d70ec61cec3ac823e813b1154147407fa75a437427f93b0808b0e5c1ca8006805301140144043808638aa03ed64f07324bac215407b83f220ba039c403080a0dea02ad0952126168c2dc911d1e622204799404fa12616e42da810d1e0a22047834045808a4e041489106808b0aac09a403f86960d24014d34f26120a7c862401b808a00a41d4801b028e5884369401b805e006c014803f27fa011402780730886095402a928b00f64784640407b88d24ad2039c44504aa3ba468580552516123c743405584aa0d2c468404f803600e41d48d6f1aea5b2c00d83a906fa00bc01c80110756001c014842d007e01cc0278d69197e35bc02293fd100a35b48a698bb1ad617343db80e701dd013e6b780d50b7204f4464899d2b5201546aa4045807e01cc014842d0756006c0038011007200bc1d4837d008a013c6b78147197e040c1b68d7300f635a406a813d11922674ad48055900a35b2027c3a9005e0eac0148045007e4ff400d80070072)))) (q (q (ReplayFast.packedGroup 6 0x5d9c021842d32121b9c3828cd7001e1ab4c9785930f7200dc07c8d7105ee02840098717068a199c04082151d7502863ea87c703e5025e1d89621012e098444c832f042603ea04bc3b1007235c412a9293012e2a441a5834f25164a543e38716812b0d641a5914880eb20ec1a4834b08422e545f5403f8ab60892014c01b038d009e0508027007e21bc34280950356114c1379503005220040bc802f034601d4c9e97bb07a22934664823b002e003c01a80af09622e2413440a1804e00fc04a80291002068c03a80c902b264f204ac029319200fa014c03f00521c8c013825e80c344bc8ae83d922ed00a60178095041a009c03080290192114c078822f012b009c01480c90542025401380610052032405080a5007e009c03080290192214415140a5807e205440d802700c200a40648851002200e4620970701d235c2050c1d701da08f46204095804e018401480c908a610b401f80110122083cbb98a390316127c95a80a504aa3fca048c2df24560c6c18b8366805300fc0308851109a114c01386850022206c40a809501d2028401497c10022042c017820f256a2abc80e8091045604347c480a786364172014c685007e01842298011012a028440a881b10a203a42168027117e4ad4017832f014a09547fa934f1fe60a04048803d2d0e053c01440a5820e02940048887198902966ba8d591abe256c65f4095807e206c013825f014a029c01383b10129029e0528685007e018422980a1004e004401c88bf256a00146b8802f06fe09541d89326814b1a1401f806108a602840e88851004e00e42b992b5005e35c412a93510faa4d3a050c011093a127c02388be811f3324044820f15b60f6410f406180c21a1411d8de3007e009c0c997970022042c396808f0376072495a849f0dfe09cc017809f90de2abc06688ac8123183c0ef408f80c2064c00886850476378c37d810b0e5a009c41d80c52a06178c3cd81ab03de109c12b808f0dfe006c08086ed019e059c35386a10a99018601380c9007e009c197868500c2095c013809f112e06ec41d85e30356068c0f7842704fa1bb4048409f805e083c1944061813e009c342806100ea5a840b180a1005e03245c48b6d0416446407840a1807e009c52780f2813f00fc01389ef01922e245b68095807e009c0814045a56a127c0a0403f89ae009c01f8261005e615c05180c9049500fe052802709ae1a1404f80c9256a127c11d803f028202840a798ce807f009c26b8039012a074404f92b51ae200bc12a849f014a0ec4022868503ae083c0538029007e4d3c1aa87cd0745029e7f98ff5109e276c1218aaf0f8e59cc9a940a5805e025426b80a510e221ac1e681d1010e1f740a440a589ae083c04f80f08147533c4188950813f135c008809e812b004426b8095013f08bc0bd4095805e0044342952f004e135c95a809510e21bcc3b0870301921d9415280f0812b1a1401384d7093e4ad453796e3005e54bc04f823b1c16024c051820f04c20252051ca6f0d0a54bc26b8027002202842f087010df21c9cc2b80fa814358e42388210813f0044013849f256a032405083872a5a1be42f0950515fe0e443ce409d814a029c14b81488137471c1ee91a8812b07149454045aa661a1404a802709ae61a442c8837008a514c5278110812b216434284d730d254cc41b820b008b07a4b7c8094804f1a1422a8045004e135cc3488592a6620dc0f482d3012b0f342bf4027804e01d402289d1034a26bc3428455112e091c0dd402788aa1a1402288970072028c05480270ca21b14a8f80e30bf2074407c8266804f0c9402284550d0a225c01382d92a060262013c02f064a01145368011013e1bec054809d08aa1bf44378815012a2db4bb6979f02da009c1868cc10112030204cd8c90375025634283cd07a22b8c41d853f0b81011622a86850416083c126804500ea613c88c9533005e06240468094808b0934008845504160e7c0c68205013a1a140e5804520ca216c04c82c7041e082c008802f0dfa11c4664823f05fa30ec07840458146027422a8011007220dc41d83cf005e1d1405e8325008a026c551424d80221154105839f040a0274342824d05b2038c42c809b9036026a126c01108aa082c1cf809d0d0a613c53995330e061bf42a187ac813719443258011107e1c0c36f409588aa1a1404a801105ce026c126424788aa091ca8e80f2849b4ad4857805c81e703cc5fb93fd0c09091e22a868530d2216416980608143091c101820b2a6e1a1400880a12a3e1154a6c86110afa2b2439181ba8143091c105820d2a6e028495a802f0892092e19788b1071604fa050c83b09ae11a422980a100ea5b4cbe442478496091cb3f820f049a35141308b21005d09360d1820f007202f40178045049a11545648288849b00e413097991ae1092ea9b81c7256a135c234858d02061e6a123d53700ba42bc01783250891036e12380db285a13fca1a4247848e440c280942e848f13f439f424592c62e2a11bc81910421be2115c2ff0f7e0c020fad2f925de42dc4b892a282c3058428f4183811a060c4eb805b811a28ac02d8c1e82e702340b989d701eb000407a41ed9d6e061c63940f581ea32720b9c1ed02e6488c1ea92d682e70f5c1f19212822f045c90e920d212e05cc90c411783ea08ac1ee92a5022e42e2115d0ab253a) (q (ReplayFast.packedGroup 6 0x54dc0c587ed1992596c1b78eeb02c5000e001802e806b0044089849908b500767b68f7507b23e0a001c05700da00e40018871106223743c78b9900360d2c00e80353142006c438886b1062009c04a8047045a191c32c811a808f115c1d380390482107201ac05711ba0d2c1a4857f0842082c05582f503010076001805711ba006c01c88b1014a6282001c05700da59cc4b1803910de0074a61832f145a2c7c028951d05960adc1d382c900360d2c4b3823900d61084001805d256a048ca0c83d528010076437805700da258c01c801d29a65c1c107820700d6006c1a4803500f61accc50820f0132027c05996c320bd00764378047006a0c0417f807d003a037c4f280270b8900d6437805700da258c1a4834b00d6026c0508421006a194404b40a180ae0d241a5896300da01ac04d8aff039222b40dd409b949a242c95a827280d71b1c0fc806a808f21bc02b806d12c6011c00e8349069601ec0c2805700da011c00e8349069601ec00d89630072026c95a98a1013f114404c409b90de40743598ae304060b6a03dc64d0c96293421597e9256a01ec086401d90de258c17f80cb00fa0074359407d8d8e5a34250901c803b0bfc00e83010dee0f44374813b00ae01b4326957f00fa10dc10080a1076a184424e407d8942071c7f9807b9f5e0f64821404780ae082c102804701560bfc25081c7203a027c7c480a71fe5015e0548057011a01eca85896310de01f445686c70cba011c0c8407da4560b7c18d83171efd01ee02b808d015201ec03e809b05be258c43786b304060a8204dc251096501f602b947f10de258c0fd407b80ae0234054807b1eee3e0418b8f9480f701ec18d8315207501ee02b808d173d015e05488711732015c057406f8022377c037845a80af02d443898ab018e00740068b991062237419180a9002200e4458805129d61da43fa87ed06ca59ec3db80bd212a01ec02b807d0416076404d89e480fb57240c1819f059e04bc18c80ba80f720c4b71978d0a12082c0ec839908b617fc95a8b0f2f7a2fba02bc0a911ba0c8c43898ab1732031c05a88b100a20034a7587690fda0d94b3d87b7017a007400880572a6e01ec4f2845b0305015e0288039015221c45cc98ab018e0034a7580b511621da446e83230fda0d94b3d87b7017a42543fa801d0022015c03e820b0137039c2e7901080fb57240c182cf089e03ac95a809a80af014401c80a910e22e64c5580c7001a53ac05a88b10ed2237419187ed06ca59ec3db80bd212a1e7cae4883113ca060c10882cf08b603ac03e809b01760c64253805702a25c3482b89f307ba645a05dc21b028e155c92583dd27d5026e05d809b0632155c9f040bd801a53ac3b487f52b9220c401c8027064a1e8466b8df713ca1d2410880eb0be608c495a94030176026c18c81f7028d02ee9389249246e0a648f140b590e262ac063800d173202a401c80af2b9222c402894eb0e3e628401383250f42216405a89e508a206e40b2849f256a166c07594030faa004c62e83450cce1ad432f819c816b572401c83250bba04b471440af849e09ac69f83dd065223a2054c0c3315621c4107820d011a5bdc106808d01ad01ae3f9822c80a3258cae480510ade030cbbc404d822e078201fc02717b10016026800510a206cc41d81f90d8e0044017881510de206c19780e9014202a403587f5199252440e18143007e497a054c1f90d8e03240b584370ad60534324858f0fd50286017832f12ea30ec064806a812307e4363864904521aca03ac7ed03665244b10965b0f810136002804d005e06cc41d81f90d8e0044197886f008601acb108c3b1992497c10781f1007f023c01f865a80d721bc0fc86c7041a0994048855e809b06cc0fc86c708062934a3f80b5003a003cbcb802f076e09141324005805e20ec42b801103d620ec42b94e5009a06cc0fc86c700720014113822d016a08345c483b7029235c47148a4d074a095439b806b2656458409890bf0a2a211a002c039080612641d88d71000a0dfc0a4404d80ea20ec42b81b30022009c107820b155201344f2962108060bfc2f087010762332203ac83b03661b1c00887c900e901360268274812f20040d798c881270a3c37e4037812e00bc0ac815f0296054c10582310406028401b80a10462082c049802700e615fc02183b2814308c4049815f0296054c1d380a103be02961668ef2812705640af814b02a6009c017820b0462206c40e978101320e9c6cd81c7012602845578253178e0b3415b80530432036c05294c30841029601c98c904662a6c3ca8bec8143258c0ea4099804e010c19784570131025e0178231093e5ffc021409588a2010a041ce8505d63892040d4cf2ece003cc9740758c0619dc041850d2e9d01ce0138457008720ec0138039076e0ec404b8231041a082c101814b02be0564ab3803700e6206c40a8d7104aa010c03a88c300b21f6c3e887df1ffe4d8404a935d291253fc401407590de20ec013803906920d2c1a7896300ea07342ca83410ada28dca7f852f0b6501ce438990910d61aa41d880111ae20954021808107a22e640bb805902561d3c3ed840500e645b4865818f263a1cd405d877503421c142a893568103021c3ed81368087004c38b83450cce061c248834b245d00deab3837d004e00e444c832f178e2fdc45894cf00a6) (ReplayFast.packedGroup 6 0x61c0e08887111a32e201ec0030072127455781cf021e061c6d782091c8212347364013803a011c1be8037000e010401c98a1012a08c4117956700e600f40098065030e3b5c7348efd08723a82032c0391bde31ea01ec667030e0d1444784f2803b001c0238037007a08c406482d7051608bc278820d03f21b1c02080050006004401c801d10821a04228847f00ea074c99e886f00661acc032914929121bf427398dd1496600c2b0979480cb000c0328039022a1b6c4db899100f2006c03dc34506f2004a03cc003093a2abc43b8e01112100760038047006e00f411880c9057e0b5c117820d06fa000c01c98a109f2424c22d801b174200743f591490b36177c84a80d500c22abc0e783430f2e1b32030c0370082001c001840304424cf401982ba803b007431f80470072628400d8037007a08c4849820d03f21b1c00280030fce016403095bf212a03542dc9075039e04945574061a91200e43e080550dce1bc43f7961c803b011c01c98a1003600dc11880c903f21b1c002965f003a292c324873d0c2d00760038047006e00f411880c9000a00e4c50965f00362e84117845b0366424c16b820d03f21b1c02080030fd645242ef909501aa0184526801c80c3001c15f82d7000a0044ae980610a5a01e443880fd0e0501e6001886f2c96156cb1d82bb28fe0f6499e40618082001c001850b0cb620f4204960103a500f61068047006e1b1c0038041000a000c01c86032ace19d41b598a10c42425400d803d1742424c06480d5057e597c02a80590a1608bc22d81b329ee1024207933d00c22abc198807a80e703bc5bb4045807262840138097008a199c0c38344808b00e4c508027012e199c4478883030e320201bc20d000633241068041000600e40418241005e00dc0ef801b074e0264c504037800e00e4041824102be052c017804100f2628401b807308a20b5c1d3804502fe1ef40d8847e80e700e4c508073000d020e01c8027314201e600d820d0006077c017403d8072001cc50801b17420014001802f02960eb44618d55007a095403c82bb0fca4522023c20d01150106001820f04160222002c047041e00bc0238007000a650c1944005808e083c020800703ae000c04195bd1992001416a80b0810719dc002c02f008e083c003800319920b540024047800e003c04182d508c2076c023800301132a44017400f801e00ba041c02f000e020c023820d0111020e041800701160b54017800710a6001600380350006025400d800503bd022e0018cc8810700bc041808b01120774003408b811600ba04bc0390352061c04b8ed68117022c0a7808301f5025e00480391b5a34aa047c00900722a14699408b810602260018c408107001c001820d010605640a2802f01ee08c403e879d256a3eec0e34083800e000c01781dd04c9011e16a804680fb001c201849e80bf2a7c438403380060f6400f831b062201ea016c003005a0c3c03e402d8492124403281710066017c189930d23fa432c09383330059017e98e930123ee1c1c093805f0172036445b88b91136204c371879880fb000c1ec831b248101ee001915f07b244c203ac0030112066c189801c80db0044103820d01a501ae1848e268087100c00b401fa4820c3c8a04017800600044688a91041e06d2003c02f000e003e0018264800f000c021801b00ea01ac036874f001e001cc6481050da6020c3b7820b093a007ca2e864710bd001e03680030e9e01d4007886f0086006c03581b3000e032419081b90efe10dc41d950b029a109ca3996bb0fd5003e001812b041601f2003c043075a000c00d807500da1d3c01c8871000e1104252843f155e2a44105808328fe087400b800f2e0a1dbca2d9084800f21c402183ad00d6000c00d807500da1d3c003807b0416020c1dc947f002e003c047876f28b602b4171821d0115023e001801b03f2230c01c8ba10382403422382eb026a3ba477080890d6614cc2338931126625a44cf83eb31de1374c0e90948107000c036828c80f7000c0368a90808701d4035800300da1d3c021807b000600e4c508413037e0ed203dc06d00061d3c03d933d07966324095407b800604e203ac06b000601b41178a9080d701b403a806b004e0342035c00300da1d3c01c813d1522057c105815900b201ec02183a7042e023c0cc806b246a020c3ed8c7f248206f4871408fa8b600dc07c4083888e22240d440438da6010c190407d90e203ec17a886b2f7501ee03680758006006c0ef406d841a083c001841880d700e454782eb01063a1c4448e8280bb069c206405ba8ba54dc0d9845a80af21bcb258cd880a3083c10680f4808f053c064403588ae009c22c4021806a00bc0018021085a17fc132808d14de01444bf820b00b5008601a802f000609940468a6f008e0084028897f041600ea028c20d298e1b9c03a4021800600845154047811a000c22d94b51456083c0b04035805e011c01c9093006a54dc0c5805107062e841b787ec806b011ca9b818b006a098422787ed06de127201ac22f2a6e07e401a8211093a113cc2b405180063324a9b820f00a205242e3894c80a308bc0c581f9005e1b1c001886f03861fb43fa965b24be0474047861a808f00bc023808d2b92069c01c9537031608bc7f18a6f2b361fb43fa88712cb60dbc35681e70be63bac2b740478006))) (q (ReplayFast.packedGroup 6 0x4017808d31425724ba7802700f500060178007000a000c046800914b60004005820b0019002e00380010015003609f803b296900060008007000608347ef800d041e001c002808d2b920834a6386e90dce002413082b914b61fb43fa82cf000603742ed8143001e116c3e0832306e2100c026400f800a531c37586e90dce098415c8049059e296c003808d000600446fc8cd700e2209c4a683710f810036107820d000200140048261057201240038a5b0fea0b3c008844f2a9e003406e81430a2e5daca5a8826801b083400380031fbd0006004800504c20ae41458a5b059e151c10680052b92001c001800111b64be42f492ef254607d41c180308017000c4bf4009800e001404680030012629c10788a302b900260038005030608340b94007801e0014004800717ee084c5e382c9001a1b9c3918261299e020405181b9001611842508285073200fa007c005005e00245fb80030072003c437885931420eb413098570102056a007c005005e00240038bf72b92000c01c976710e20adc1d6951d222a2c7cc508193005606e4b9384a1038e0114031926d24de1f54119400d800a0b2401a4009800a00bc06482c90006002458f8050801300e4002802f01920024052909305922fdcae488712b32425406a8393001e004c07d800d045e023a009c005005e0024ae488712b32000c1058174801f00140178bf7001203241648039014a424cae488712b32425406a8393000600ac00385ff032a003c035800d2322082c1fb400f807210fcb82400d800a572401c8627000e00bc001806b00ed0026002802f2a3a000c5fb80c9059200ac15b80072b924ff4006800f093a17fca9b81e331264ad400980090029004e01c8007174200140178bf72b924ff4001900d13e60bac03f400f800a530c39184212f62128428481b310461ffc213400d800a530c06482c9056e001c1da800d2f621842006c005005e2fdcae493fd01920b2488b87a1004e530c88a800d00165474001802b056e001c1da80530072127400c800f002603540b7981d023e005c12081b6802f004436381f906d2024c32397e88027001c0028bf72b924ff4001812907aa07b48d691ab09fe41f2007c039085e10fc6e6888718c1001e002802f17ee57249fe80030072006c00382c9074e62847148027014a445c58f988b138e00ac0ca8413046616ec0b7888f1b99001e00d800517ee00e4197800710b26282003c02f003600e401a80953141001601c8005005e003c0098255000e006c1d38d70800f00bc00384a10059004e017801300062342003c017000a004c0208007002206e407081f102aa231407f81ad02120f2424e4017800a004c0208011016e06e2002c02f0006001400b8264800b001401380130082000c01c821103f204f200bc0c9000a004c0208007010a005c437886b137a021a00bc005000e0324228801310e2632400b4005802601040028007000600e4017801d314200a402d80330042007c01a84612aa6100c34180370049007e0148039314200cc0108023002601040fc821101ca001c02d86c7003e0074008875f0ee21da4162870328e221c402f964b14b2578421a81210f821fc2019c013005e00a4003805b0072628400d8043093900a60178029005e004c03e8016804700bc0098041000a001c01c9093212a008cbb9803303f2016c02e9491158608443418391009e637c01e8119174212741c1844f019205240ab886f044500f60038039002600cc02d804103f208441c898df212a008c0028ac30d06013c02e9491017e00742f98057026d00ce0118039314200740178013008200140038033093e062403e84a10816113c0f2801b1aaa1a0c12a89a1013a00de66f89c8806700e4c50802f0026000c019801b1fbd00ce017802d838e004c0018506804700e4c50801d005e004c020800300463f7c00d81c70942485c03280968047001c22d802f0026010c02d401d805e004c02080070006004401c8603003a6284011846108b600b436381f903fe016c02e806f2922571c33f804b09a60af43138237046a52246dc402d805e007401c98a10026000c0008fdf0036071c25092e6804700bc0098041000a000c6db80232dc605a430f867928fe21bc0f29553310e01b40c492b5155d007600880050082004c00e8007005a010c22d402d8022010400987510053004c001800100726284620802925cd007600f87190039007e0fe8dc8803b180c6db954f02d219e428b865a802700bc020800300260834248801f063604ca009c047006e001c02080030072083400e8013003600f430595671742015411880c921260afc0168aaf006645243f38059009e16fc2d6909522566074443956a80670ce419f930126d60c6c8b9402d800e011c01b8041007a559c01c80550462032415f82d7045e116c849801300362e843e1820d000a000c201822100c24cf48a480330fce01a402c802d024a41d202ac037045e00e402380130036001c020803d2ace2e84301820d006e07e436380030022118422d82bf075a06cc0e78aaf0806103c03081d32292208440c94890fce1be402c82bd0e7a164402a403d808e004c00d801d041a00dc36380070082000c01c8231045e032415f803d036611445d0868700ca073c5578403081e018403a81d30cb64524437964b0e7a0242032c0391b02) (q (ReplayFast.packedGroup 2 0x2c0be80010072001c002802f011a21c443598a100062164004813f137a0202004c00b0012001c033800500720004017808d314237e442c95c92e9e01140be887110d6004413094c7009208344de87f9032e5242005c007005e000c005820f041625fa005c007005e000c60f820d13bd002600380050072) (ReplayFast.packedGroup 0 0x1c8011000a001c00098a1005e0234438886b10da000c3b594e48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38773 : (runProg 6 (evenMask 217) (s38773,get4 s38773 0) p38773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h90 h94 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38773 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2928 113),(R Z6336 u118 118),(R u1 Z3 1)⟩,⟨(R u109 Z659 109),(R Z3990 u86 86),Z7101,(R u109 Z659 109)⟩,⟨Z1385,(R Z4897 u127 127),Z7706,Z1385⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5498 u86 86) u127 127),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z161,(R u64 Z3271 64),Z6723,Z161⟩,⟨Z983,(R (R Z4330 u86 86) u96 96),(R Z7293 u16 16),Z983⟩,⟨Z1581,(R (R Z5020 u96 96) u127 127),Z1581,Z1581⟩,⟨(R u107 Z2276 107),(R (R Z5711 u93 93) u96 96),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z329,Z3524,Z6845,Z329⟩,⟨(R (R Z1090 u86 86) u93 93),Z4600,Z7398,(R (R Z1090 u86 86) u93 93)⟩,⟨Z1856,(R Z5269 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2520 113),(R Z5806 u127 127),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z463,Z3718,Z6957,Z463⟩,⟨Z1203,(R Z4784 u86 86),Z7541,Z1203⟩,⟨Z2022,Z5391,Z2022,Z2022⟩,⟨Z2681,Z6056,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z2989 126),Z6442,(R u65 Z30 65)⟩,⟨Z758,Z4039,(R Z7185 u16 16),Z758⟩,⟨Z1407,(R Z4942 u96 96),(R Z7755 u118 118),Z1407⟩,⟨(R Z2203 u110 110),(R Z5545 u96 96),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z182,Z3327,Z6762,Z182⟩,⟨Z1000,(R Z4382 u96 96),(R Z7312 u16 16),Z1000⟩,⟨(R (R (R Z1622 u93 93) u96 96) u127 127),Z5038,(R (R (R Z1622 u93 93) u96 96) u127 127),(R (R (R Z1622 u93 93) u96 96) u127 127)⟩,⟨(R u109 Z2319 109),(R Z5738 u93 93),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z353,Z3572,Z6888,Z353⟩,⟨(R Z1121 u30 30),Z4660,Z7421,(R Z1121 u30 30)⟩,⟨Z1881,Z5289,Z1881,Z1881⟩,⟨(R u113 Z2556 113),Z5829,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3763,Z6977,(R u43 Z522 43)⟩,⟨Z1223,(R (R Z4812 u86 86) u127 127),Z7589,Z1223⟩,⟨Z2052,(R Z5424 u86 86),Z2052,Z2052⟩,⟨Z2790,(R Z6172 u16 16),Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3052,Z6496,(R u65 Z63 65)⟩,⟨(R Z828 u96 96),Z4107,(R Z7223 u118 118),(R Z828 u96 96)⟩,⟨(R u26 Z1426 26),(R Z4962 u86 86),(R Z7813 u118 118),(R u26 Z1426 26)⟩,⟨(R u107 Z2227 107),(R Z5657 u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3390,Z6782,(R u65 Z225 65)⟩,⟨Z1021,(R Z4510 u127 127),(R Z7336 u16 16),Z1021⟩,⟨Z1755,Z5199,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5761 u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z382,Z3618,(R Z6913 u118 118),Z382⟩,⟨Z1167,(R Z4707 u127 127),Z7447,Z1167⟩,⟨(R u109 Z1931 109),(R (R Z5317 u86 86) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),Z5857,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3813,Z7011,(R Z587 u16 16)⟩,⟨(R u26 Z1260 26),(R Z4859 u96 96),(R Z7627 u118 118),(R u26 Z1260 26)⟩,⟨Z2068,(R (R Z5460 u86 86) u93 93),Z2068,Z2068⟩,⟨(R Z2839 u127 127),(R Z6238 u16 16),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3104 u128 128),Z6630,(R u65 Z115 65)⟩,⟨(R (R Z930 u86 86) u90 90),Z4235,Z7249,(R (R Z930 u86 86) u90 90)⟩,⟨(R (R Z1465 u90 90) u96 96),(R Z5001 u127 127),(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u43 Z2244 43),Z5682,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u78 Z284 78),Z3463,Z6812,(R u78 Z284 78)⟩,⟨Z1038,(R Z4562 u96 96),(R (R Z7358 u16 16) u118 118),Z1038⟩,⟨(R u43 Z1789 43),(R Z5224 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2496 49),(R Z5780 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z400,Z3675,Z6934,Z400⟩,⟨Z1187,Z4745,(R Z7483 u118 118),Z1187⟩,⟨Z1970,(R Z5364 u93 93),Z1970,Z1970⟩,⟨Z2662,Z5986,Z2662,Z2662⟩⟩,⟨⟨Z611,Z3861,(R Z7037 u16 16),Z611⟩,⟨(R u26 Z1322 26),Z4877,Z7660,(R u26 Z1322 26)⟩,⟨Z2088,(R Z5478 u86 86),Z2088,Z2088⟩,⟨(R u64 Z2858 64),(R Z6288 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2946,Z6356,(R u1 Z18 1)⟩,⟨(R u78 Z708 78),(R Z4008 u93 93),(R Z7159 u118 118),(R u78 Z708 78)⟩,⟨Z1390,(R Z4922 u86 86),Z7713,Z1390⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5503 u86 86),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z165,(R u64 Z3281 64),(R Z6727 u118 118),Z165⟩,⟨Z988,(R Z4336 u86 86),(R Z7297 u16 16),Z988⟩,⟨Z1585,Z5024,Z1585,Z1585⟩,⟨(R u45 Z2297 45),(R (R (R Z5716 u93 93) u96 96) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z334,Z3538,(R Z6859 u118 118),Z334⟩,⟨Z1096,(R Z4618 u127 127),Z7403,Z1096⟩,⟨Z1863,(R Z5273 u96 96),Z1863,Z1863⟩,⟨(R u49 Z2524 49),Z5811,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u26 Z479 26),Z3724,Z6963,(R u26 Z479 26)⟩,⟨Z1209,Z4795,Z7567,Z1209⟩,⟨Z2032,Z5403,Z2032,Z2032⟩,⟨(R u113 Z2718 113),Z6070,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨Z35,(R u43 Z3005 43),Z6462,Z35⟩,⟨Z774,(R Z4048 u127 127),Z7190,Z774⟩,⟨Z1411,Z4947,(R Z7763 u118 118),Z1411⟩,⟨(R u43 Z2210 43),(R (R Z5550 u96 96) u127 127),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z187,Z3351,(R Z6767 u16 16),Z187⟩,⟨Z1004,Z4408,(R Z7321 u16 16),Z1004⟩,⟨(R u64 Z1643 64),Z5043,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 Z2323 109),(R Z5744 u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z359,Z3579,Z6899,Z359⟩,⟨Z1152,Z4676,Z7427,Z1152⟩,⟨Z1885,(R Z5297 u127 127),Z1885,Z1885⟩,⟨Z2575,(R Z5836 u127 127),Z2575,Z2575⟩⟩,⟨⟨(R u107 Z547 107),Z3769,Z6984,(R u107 Z547 107)⟩,⟨Z1234,(R Z4839 u96 96),Z7594,Z1234⟩,⟨Z2056,(R Z5428 u86 86),Z2056,Z2056⟩,⟨Z2808,Z6186,Z2808,Z2808⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3070 64),Z6514,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4120 u127 127),Z7230,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1430,(R Z4969 u96 96),(R Z7837 u118 118),Z1430⟩,⟨(R u107 Z2232 107),(R Z5663 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3395,Z6788,(R u65 Z233 65)⟩,⟨Z1026,(R Z4520 u93 93),(R Z7341 u16 16),Z1026⟩,⟨Z1770,(R Z5210 u86 86),Z1770,Z1770⟩,⟨Z2435,(R Z5765 u96 96),Z2435,Z2435⟩⟩,⟨⟨Z386,Z3633,(R Z6919 u16 16),Z386⟩,⟨Z1175,(R Z4720 u127 127),Z7451,Z1175⟩,⟨Z1944,(R Z5321 u86 86),Z1944,Z1944⟩,⟨Z2645,(R Z5865 u127 127),Z2645,Z2645⟩⟩,⟨⟨(R Z591 u16 16),Z3820,Z7016,(R Z591 u16 16)⟩,⟨Z1296,(R Z4863 u96 96),Z7636,Z1296⟩,⟨Z2076,(R (R Z5465 u86 86) u96 96),Z2076,Z2076⟩,⟨Z2843,(R Z6246 u16 16),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u45 Z3125 45),(R Z6674 u118 118),(R u65 Z126 65)⟩,⟨Z936,(R Z4250 u127 127),Z7265,Z936⟩,⟨(R Z1488 u30 30),(R Z5006 u93 93),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2248 43),Z5693,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z300,Z3488,Z6821,Z300⟩,⟨Z1042,(R Z4570 u96 96),(R Z7375 u16 16),Z1042⟩,⟨(R u107 Z1819 107),(R Z5248 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),(R (R Z5787 u96 96) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z404,Z3684,Z6940,Z404⟩,⟨Z1191,(R Z4750 u127 127),Z7491,Z1191⟩,⟨(R (R Z1990 u110 110) u118 118),(R Z5374 u96 96),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨Z2667,Z6012,Z2667,Z2667⟩⟩,⟨⟨Z615,Z3868,(R Z7054 u16 16),Z615⟩,⟨(R (R u26 Z1329 26) u30 30),(R Z4882 u127 127),(R Z7669 u118 118),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2092,(R Z5483 u86 86),Z2092,Z2092⟩,⟨Z2885,Z6302,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u26 Z2966 26),Z6406,(R u65 Z22 65)⟩,⟨(R (R u78 Z719 78) u110 110),(R Z4012 u96 96),(R Z7176 u16 16),(R (R u78 Z719 78) u110 110)⟩,⟨Z1394,Z4931,(R Z7723 u118 118),Z1394⟩,⟨Z2176,(R Z5522 u96 96),Z2176,Z2176⟩⟩,⟨⟨Z173,(R u64 (R Z3286 u62 62) 64),Z6736,Z173⟩,⟨Z992,(R Z4342 u86 86),(R Z7302 u16 16),Z992⟩,⟨Z1589,Z5029,Z1589,Z1589⟩,⟨(R u45 Z2306 45),(R (R Z5724 u93 93) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z341,Z3546,Z6866,Z341⟩,⟨Z1102,Z4632,Z7411,Z1102⟩,⟨Z1869,Z5278,Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z5818,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3738,(R Z6967 u118 118),(R u78 Z492 78)⟩,⟨Z1214,(R (R Z4802 u86 86) u93 93),Z7573,Z1214⟩,⟨Z2043,(R Z5411 u127 127),Z2043,Z2043⟩,⟨(R u113 Z2726 113),Z6082,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u43 Z3015 43),Z6470,(R u1 Z39 1)⟩,⟨(R u78 Z805 78),(R Z4082 u96 96),Z7196,(R u78 Z805 78)⟩,⟨(R u26 Z1415 26),(R Z4954 u86 86),(R Z7799 u118 118),(R u26 Z1415 26)⟩,⟨(R u43 Z2214 43),(R Z5576 u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z191,Z3359,(R Z6772 u16 16),Z191⟩,⟨Z1008,(R Z4474 u96 96),(R Z7326 u16 16),Z1008⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5048,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2327 109),(R (R Z5751 u93 93) u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z366,Z3594,Z6904,Z366⟩,⟨Z1159,(R Z4692 u127 127),Z7432,Z1159⟩,⟨Z1889,Z5303,Z1889,Z1889⟩,⟨(R u49 Z2587 49),Z5844,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3793,Z6990,(R u107 Z556 107)⟩,⟨(R (R Z1249 u86 86) u96 96),(R (R Z4849 u93 93) u96 96),Z7607,(R (R Z1249 u86 86) u96 96)⟩,⟨Z2060,(R Z5448 u86 86),Z2060,Z2060⟩,⟨Z2817,Z6206,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3093,Z6540,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4214 u96 96),(R Z7234 u118 118),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1448,(R Z4978 u127 127),Z1448,Z1448⟩,⟨(R u107 Z2236 107),(R Z5667 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z247,Z3432,Z6796,Z247⟩,⟨Z1030,(R Z4534 u93 93),(R Z7347 u16 16),Z1030⟩,⟨Z1775,(R Z5214 u86 86),Z1775,Z1775⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z5770 u96 96),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z392,Z3649,(R Z6925 u16 16),Z392⟩,⟨Z1179,Z4735,(R Z7464 u118 118),Z1179⟩,⟨Z1956,(R (R Z5326 u86 86) u127 127),Z1956,Z1956⟩,⟨Z2650,Z5956,Z2650,Z2650⟩⟩,⟨⟨Z599,Z3825,(R Z7023 u118 118),Z599⟩,⟨(R (R Z1305 u90 90) u93 93),Z4868,Z7640,(R (R Z1305 u90 90) u93 93)⟩,⟨Z2080,(R (R Z5469 u86 86) u96 96),Z2080,Z2080⟩,⟨(R u64 Z2848 64),(R Z6254 u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨Z139,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),Z6714,Z139⟩,⟨Z958,(R Z4274 u96 96),Z7270,Z958⟩,⟨Z1573,(R (R Z5011 u93 93) u127 127),Z1573,Z1573⟩,⟨(R u43 Z2252 43),Z5699,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z309,Z3501,Z6826,Z309⟩,⟨Z1050,(R Z4578 u96 96),(R Z7381 u16 16),Z1050⟩,⟨Z1837,(R Z5257 u127 127),Z1837,Z1837⟩,⟨(R u113 Z2512 113),Z5792,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3691,Z6944,(R u1 Z414 1)⟩,⟨Z1195,(R Z4774 u96 96),Z7507,Z1195⟩,⟨(R (R Z1995 u110 110) u118 118),(R Z5378 u96 96),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨Z2673,(R Z6038 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u45 Z631 45),Z3883,(R Z7062 u16 16),(R u45 Z631 45)⟩,⟨Z1361,Z4886,(R Z7682 u118 118),Z1361⟩,⟨Z2096,(R Z5488 u86 86),Z2096,Z2096⟩,⟨(R (R Z2890 u118 118) u128 128),Z6312,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z2978 126),Z6430,(R u65 Z26 65)⟩,⟨(R Z747 u16 16),Z4030,(R Z7181 u16 16),(R Z747 u16 16)⟩,⟨Z1399,(R Z4936 u127 127),Z7742,Z1399⟩,⟨Z2195,(R Z5537 u93 93),Z2195,Z2195⟩⟩,⟨⟨Z177,Z3320,Z6749,Z177⟩,⟨Z996,(R Z4351 u86 86),(R Z7307 u16 16),Z996⟩,⟨Z1615,Z5033,Z1615,Z1615⟩,⟨(R u45 Z2310 45),(R (R Z5731 u93 93) u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z346,Z3564,Z6872,Z346⟩,⟨Z1111,(R Z4648 u127 127),Z7417,Z1111⟩,⟨Z1876,(R Z5284 u127 127),Z1876,Z1876⟩,⟨(R u49 Z2532 49),Z5824,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3759,Z6972,(R u78 Z503 78)⟩,⟨Z1218,(R Z4806 u86 86),Z7578,Z1218⟩,⟨Z2048,(R (R Z5420 u86 86) u93 93),Z2048,Z2048⟩,⟨(R Z2755 u62 62),(R Z6108 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u107 Z3033 107),(R Z6478 u118 118),(R u1 Z43 1)⟩,⟨Z812,Z4100,(R Z7211 u118 118),Z812⟩,⟨Z1419,(R Z4958 u86 86),Z7806,Z1419⟩,⟨(R u43 Z2223 43),Z5581,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3380,(R Z6777 u16 16),(R u1 Z195 1)⟩,⟨Z1017,Z4494,(R Z7330 u16 16),Z1017⟩,⟨Z1742,(R Z5055 u127 127),Z1742,Z1742⟩,⟨(R u45 Z2334 45),(R Z5756 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3614,Z6909,(R Z377 u16 16)⟩,⟨Z1163,Z4698,Z7438,Z1163⟩,⟨(R u109 Z1918 109),(R Z5309 u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),(R Z5851 u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z568,Z3799,Z6996,Z568⟩,⟨Z1254,(R Z4854 u93 93),(R Z7614 u118 118),Z1254⟩,⟨Z2064,(R (R Z5455 u86 86) u93 93),Z2064,Z2064⟩,⟨(R Z2834 u127 127),(R Z6234 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3100 u128 128),(R Z6554 u118 118),(R u1 Z90 1)⟩,⟨(R u26 Z900 26),Z4228,Z7240,(R u26 Z900 26)⟩,⟨(R (R Z1461 u90 90) u96 96),Z4996,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u107 Z2240 107),Z5672,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z269 u14 14),Z3437,Z6806,(R Z269 u14 14)⟩,⟨Z1034,(R (R Z4550 u93 93) u127 127),(R Z7354 u16 16),Z1034⟩,⟨Z1780,(R Z5218 u86 86),Z1780,Z1780⟩,⟨(R Z2486 u128 128),(R Z5775 u96 96),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z396,Z3656,(R Z6929 u16 16),Z396⟩,⟨Z1183,(R Z4741 u96 96),(R Z7475 u118 118),Z1183⟩,⟨Z1964,(R Z5353 u96 96),Z1964,Z1964⟩,⟨Z2654,Z5976,Z2654,Z2654⟩⟩,⟨⟨Z607,Z3854,Z7029,Z607⟩,⟨(R u26 Z1315 26),Z4872,Z7647,(R u26 Z1315 26)⟩,⟨Z2084,(R Z5474 u86 86),Z2084,Z2084⟩,⟨Z2853,(R Z6266 u16 16),Z2853,Z2853⟩⟩⟩,⟨⟨⟨Z150,Z3229,Z6718,Z150⟩,⟨Z967,Z4296,(R Z7283 u118 118),Z967⟩,⟨Z1577,(R Z5015 u96 96),Z1577,Z1577⟩,⟨(R u107 Z2272 107),(R Z5706 u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z320,Z3512,Z6840,Z320⟩,⟨Z1065,(R (R Z4587 u96 96) u127 127),(R (R Z7388 u16 16) u118 118),Z1065⟩,⟨Z1847,(R Z5264 u93 93),Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z5798,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3712,Z6949,(R u65 Z449 65)⟩,⟨Z1199,Z4779,Z7526,Z1199⟩,⟨Z2017,Z5384,Z2017,Z2017⟩,⟨Z2677,Z6050,Z2677,Z2677⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3890,Z7072,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1371,Z4891,Z7691,Z1371⟩,⟨Z2100,(R (R Z5493 u86 86) u127 127),Z2100,Z2100⟩,⟨(R u49 Z2895 49),Z6328,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2934 113),Z6342,(R u1 Z4 1)⟩,⟨(R u94 (R u78 Z700 78) 94),(R Z3992 u86 86),Z7112,(R u94 (R u78 Z700 78) 94)⟩,⟨Z1387,Z4898,Z7707,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5499 u86 86),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z162,(R u64 Z3272 64),Z6724,Z162⟩,⟨Z984,(R (R Z4331 u86 86) u96 96),(R Z7294 u16 16),Z984⟩,⟨Z1582,Z5021,Z1582,Z1582⟩,⟨(R u107 Z2277 107),(R (R Z5712 u93 93) u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z330,Z3525,Z6856,Z330⟩,⟨(R Z1091 u86 86),Z4604,Z7399,(R Z1091 u86 86)⟩,⟨Z1858,(R Z5270 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z5807,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u26 Z469 26),Z3719,Z6959,(R u26 Z469 26)⟩,⟨Z1204,(R Z4789 u96 96),(R Z7542 u118 118),Z1204⟩,⟨Z2025,Z5392,Z2025,Z2025⟩,⟨(R u49 Z2682 49),Z6058,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2996 u90 90),Z6452,(R u65 Z31 65)⟩,⟨Z764,Z4040,(R Z7186 u16 16),Z764⟩,⟨Z1408,Z4944,Z7757,Z1408⟩,⟨(R Z2204 u110 110),(R Z5546 u96 96),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨Z184,Z3328,(R Z6764 u16 16),Z184⟩,⟨Z1001,(R Z4384 u96 96),(R (R Z7316 u16 16) u118 118),Z1001⟩,⟨(R (R Z1623 u96 96) u127 127),Z5039,(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u109 Z2320 109),(R Z5739 u93 93),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z354,Z3574,Z6889,Z354⟩,⟨Z1148,Z4664,Z7423,Z1148⟩,⟨Z1882,(R Z5291 u127 127),Z1882,Z1882⟩,⟨(R u113 Z2557 113),(R Z5831 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3764,(R Z6978 u118 118),(R u43 Z531 43)⟩,⟨Z1224,Z4820,Z7590,Z1224⟩,⟨Z2053,(R Z5425 u86 86),Z2053,Z2053⟩,⟨Z2793,Z6176,Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3063 64),Z6502,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4108,Z7225,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1427 26),(R Z4963 u86 86),Z7815,(R u26 Z1427 26)⟩,⟨(R u107 Z2228 107),(R Z5658 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3392,Z6783,(R u65 Z226 65)⟩,⟨Z1022,(R Z4512 u127 127),(R Z7337 u16 16),Z1022⟩,⟨Z1756,Z5203,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5762 u96 96),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z383,Z3619,Z6915,Z383⟩,⟨Z1168,(R Z4708 u127 127),Z7448,Z1168⟩,⟨(R u109 Z1936 109),(R Z5318 u86 86),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2617 113),(R Z5859 u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3816,(R Z7012 u118 118),(R Z588 u16 16)⟩,⟨(R u26 Z1261 26),(R Z4860 u96 96),(R Z7628 u118 118),(R u26 Z1261 26)⟩,⟨Z2069,(R (R Z5461 u86 86) u93 93),Z2069,Z2069⟩,⟨Z2840,(R Z6240 u16 16),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3105,(R Z6638 u118 118),(R u65 Z116 65)⟩,⟨(R (R Z931 u86 86) u90 90),Z4236,Z7251,(R (R Z931 u86 86) u90 90)⟩,⟨Z1477,(R (R Z5002 u93 93) u96 96),Z1477,Z1477⟩,⟨(R u43 Z2245 43),(R Z5686 u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u78 Z288 78),Z3464,(R Z6814 u118 118),(R u78 Z288 78)⟩,⟨Z1039,(R Z4564 u96 96),(R Z7360 u16 16),Z1039⟩,⟨Z1807,(R Z5225 u96 96),Z1807,Z1807⟩,⟨(R u49 Z2500 49),(R (R Z5782 u96 96) u127 127),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z401,Z3680,Z6935,Z401⟩,⟨Z1188,Z4746,(R Z7484 u118 118),Z1188⟩,⟨Z1973,(R Z5368 u93 93),Z1973,Z1973⟩,⟨Z2663,Z5990,Z2663,Z2663⟩⟩,⟨⟨Z612,Z3862,Z7045,Z612⟩,⟨(R u26 Z1323 26),Z4878,Z7661,(R u26 Z1323 26)⟩,⟨Z2089,(R (R Z5480 u86 86) u127 127),Z2089,Z2089⟩,⟨(R u64 Z2860 64),Z6296,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u26 Z2950 26),Z6364,(R u65 Z19 65)⟩,⟨(R u94 (R u78 Z709 78) 94),(R Z4009 u96 96),(R Z7173 u16 16),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1391,(R Z4927 u96 96),(R Z7714 u118 118),Z1391⟩,⟨Z2155,(R (R Z5505 u86 86) u127 127),Z2155,Z2155⟩⟩,⟨⟨Z166,(R u64 Z3282 64),Z6728,Z166⟩,⟨Z989,(R Z4337 u86 86),(R Z7299 u16 16),Z989⟩,⟨Z1586,Z5025,Z1586,Z1586⟩,⟨(R u45 Z2299 45),(R Z5720 u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z335,Z3540,Z6861,Z335⟩,⟨Z1098,(R Z4620 u127 127),Z7406,Z1098⟩,⟨Z1864,(R Z5274 u96 96),Z1864,Z1864⟩,⟨(R u49 Z2525 49),(R Z5813 u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z481 u14 14),Z3733,Z6964,(R Z481 u14 14)⟩,⟨Z1210,Z4796,Z7568,Z1210⟩,⟨Z2034,(R Z5407 u127 127),Z2034,Z2034⟩,⟨(R u113 Z2719 113),Z6072,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u43 Z3007 43),Z6464,(R u1 Z36 1)⟩,⟨Z775,Z4056,Z7191,Z775⟩,⟨Z1412,Z4949,(R Z7764 u118 118),Z1412⟩,⟨(R u43 Z2211 43),Z5551,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z188,Z3352,(R Z6768 u16 16),Z188⟩,⟨Z1005,Z4412,(R Z7322 u16 16),Z1005⟩,⟨(R (R Z1646 u16 16) u30 30),Z5044,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2324 109),(R (R Z5746 u93 93) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z360,Z3589,(R Z6901 u16 16),Z360⟩,⟨Z1153,Z4680,Z7428,Z1153⟩,⟨Z1886,Z5298,Z1886,Z1886⟩,⟨(R u49 Z2576 49),Z5839,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3771,Z6985,(R u107 Z548 107)⟩,⟨Z1237,Z4843,Z7595,Z1237⟩,⟨Z2057,(R (R Z5430 u86 86) u127 127),Z2057,Z2057⟩,⟨Z2809,Z6188,Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3076,(R Z6518 u118 118),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4194 u86 86),Z7231,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1432,Z4974,(R Z7838 u118 118),Z1432⟩,⟨(R u107 Z2233 107),(R Z5664 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3399,(R Z6789 u118 118),(R u65 Z237 65)⟩,⟨Z1027,(R Z4524 u93 93),(R Z7343 u16 16),Z1027⟩,⟨Z1771,(R (R Z5211 u86 86) u93 93),Z1771,Z1771⟩,⟨(R u64 Z2449 64),(R (R Z5767 u96 96) u127 127),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z387,Z3635,(R Z6920 u16 16),Z387⟩,⟨Z1176,(R Z4726 u127 127),Z7461,Z1176⟩,⟨Z1946,(R Z5322 u86 86),Z1946,Z1946⟩,⟨Z2647,(R Z5867 u127 127),Z2647,Z2647⟩⟩,⟨⟨Z593,Z3821,(R Z7018 u118 118),Z593⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z4864 u96 96),Z7637,(R (R Z1301 u90 90) u93 93)⟩,⟨Z2077,(R (R Z5466 u86 86) u96 96),Z2077,Z2077⟩,⟨Z2844,(R Z6248 u16 16),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 (R u109 Z3137 109) 126),(R Z6676 u118 118),(R u65 Z127 65)⟩,⟨Z941,(R Z4252 u127 127),Z7266,Z941⟩,⟨(R Z1489 u30 30),(R Z5007 u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2249 43),Z5694,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z302,Z3491,Z6823,Z302⟩,⟨Z1044,(R Z4572 u96 96),(R Z7377 u16 16),Z1044⟩,⟨(R u107 Z1827 107),Z5253,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),Z5789,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z405,Z3686,Z6941,Z405⟩,⟨Z1192,Z4768,(R Z7497 u118 118),Z1192⟩,⟨(R Z1991 u110 110),(R Z5375 u96 96),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2669,(R Z6014 u118 118),Z2669,Z2669⟩⟩,⟨⟨Z616,Z3875,(R Z7055 u16 16),Z616⟩,⟨(R (R u26 Z1330 26) u30 30),Z4883,Z7671,(R (R u26 Z1330 26) u30 30)⟩,⟨Z2093,(R Z5484 u86 86),Z2093,Z2093⟩,⟨(R (R Z2887 u118 118) u128 128),Z6304,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2967 u62 62),Z6410,(R u65 Z23 65)⟩,⟨Z724,Z4020,(R Z7177 u16 16),Z724⟩,⟨Z1395,Z4932,Z7724,Z1395⟩,⟨Z2177,Z5527,Z2177,Z2177⟩⟩,⟨⟨Z174,Z3317,Z6742,Z174⟩,⟨Z993,(R Z4344 u86 86),(R (R Z7303 u16 16) u118 118),Z993⟩,⟨Z1590,Z5030,Z1590,Z1590⟩,⟨(R u45 Z2307 45),(R Z5727 u93 93),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z342,Z3547,Z6869,Z342⟩,⟨Z1105,Z4636,Z7412,Z1105⟩,⟨Z1870,Z5280,Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z5819,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3739,Z6968,(R u78 Z496 78)⟩,⟨Z1215,(R (R Z4803 u86 86) u96 96),(R Z7574 u118 118),Z1215⟩,⟨Z2044,Z5412,Z2044,Z2044⟩,⟨(R Z2731 u118 118),(R Z6086 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u43 Z3018 43),Z6472,(R u1 Z40 1)⟩,⟨(R u78 Z807 78),(R Z4084 u96 96),(R Z7198 u118 118),(R u78 Z807 78)⟩,⟨(R u26 Z1416 26),(R (R Z4955 u86 86) u93 93),Z7801,(R u26 Z1416 26)⟩,⟨(R u43 Z2216 43),Z5577,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z192,Z3372,(R Z6773 u16 16),Z192⟩,⟨Z1009,(R Z4476 u96 96),(R Z7327 u16 16),Z1009⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5050 u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5753 u96 96),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z369,Z3595,Z6905,Z369⟩,⟨Z1160,Z4694,Z7434,Z1160⟩,⟨Z1890,Z5304,Z1890,Z1890⟩,⟨(R u49 Z2588 49),(R Z5846 u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3794,Z6993,(R u107 Z557 107)⟩,⟨(R Z1250 u86 86),(R Z4850 u93 93),(R Z7608 u118 118),(R Z1250 u86 86)⟩,⟨Z2061,(R Z5449 u86 86),Z2061,Z2061⟩,⟨Z2819,Z6214,Z2819,Z2819⟩⟩⟩,⟨⟨⟨Z87,Z3094,Z6542,Z87⟩,⟨Z883,(R Z4216 u96 96),Z7235,Z883⟩,⟨Z1449,(R Z4992 u96 96),Z1449,Z1449⟩,⟨(R u107 Z2237 107),(R Z5668 u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z251,Z3433,Z6798,Z251⟩,⟨Z1031,(R Z4536 u93 93),(R Z7348 u16 16),Z1031⟩,⟨Z1777,(R Z5215 u86 86),Z1777,Z1777⟩,⟨(R Z2483 u110 110),(R Z5771 u96 96),(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z393,Z3652,(R Z6926 u16 16),Z393⟩,⟨Z1180,(R Z4736 u86 86),Z7465,Z1180⟩,⟨Z1959,(R Z5330 u96 96),Z1959,Z1959⟩,⟨Z2651,Z5962,Z2651,Z2651⟩⟩,⟨⟨Z602,Z3830,Z7025,Z602⟩,⟨(R u26 Z1309 26),Z4869,Z7641,(R u26 Z1309 26)⟩,⟨Z2081,(R (R Z5470 u86 86) u96 96),Z2081,Z2081⟩,⟨(R u64 Z2849 64),(R Z6256 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3213 64),(R Z6715 u16 16),Z141⟩,⟨Z959,(R Z4276 u96 96),(R Z7274 u118 118),Z959⟩,⟨Z1574,(R Z5012 u96 96),Z1574,Z1574⟩,⟨(R u107 Z2269 107),(R Z5701 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z310,Z3505,Z6833,Z310⟩,⟨Z1051,(R Z4580 u96 96),(R Z7383 u16 16),Z1051⟩,⟨Z1840,(R (R Z5258 u93 93) u96 96),Z1840,Z1840⟩,⟨(R u113 Z2513 113),Z5793,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z429,Z3707,Z6946,Z429⟩,⟨Z1196,Z4775,(R Z7508 u118 118),Z1196⟩,⟨Z1996,(R Z5379 u96 96),Z1996,Z1996⟩,⟨Z2674,(R Z6040 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u45 Z634 45),Z3884,(R (R Z7064 u16 16) u118 118),(R u45 Z634 45)⟩,⟨Z1362,(R Z4888 u127 127),(R Z7683 u118 118),Z1362⟩,⟨Z2097,(R Z5489 u86 86),Z2097,Z2097⟩,⟨(R Z2891 u128 128),Z6318,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z2983 126),(R Z6434 u118 118),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z4031,(R Z7182 u16 16),(R Z748 u16 16)⟩,⟨Z1401,(R Z4937 u86 86),(R Z7744 u118 118),Z1401⟩,⟨Z2196,(R (R Z5541 u93 93) u127 127),Z2196,Z2196⟩⟩,⟨⟨Z178,Z3321,Z6753,Z178⟩,⟨Z997,(R Z4352 u86 86),(R Z7308 u16 16),Z997⟩,⟨(R (R Z1619 u93 93) u96 96),(R Z5035 u127 127),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u45 Z2311 45),(R Z5733 u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z347,Z3568,(R Z6879 u118 118),Z347⟩,⟨Z1114,Z4652,Z7418,Z1114⟩,⟨Z1877,Z5286,Z1877,Z1877⟩,⟨(R u113 Z2550 113),Z5825,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3760,Z6974,(R Z509 u90 90)⟩,⟨Z1219,(R Z4808 u86 86),Z7580,Z1219⟩,⟨Z2049,(R (R Z5421 u86 86) u96 96),Z2049,Z2049⟩,⟨(R Z2756 u62 62),Z6110,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u107 Z3035 107),(R Z6480 u118 118),(R u1 Z44 1)⟩,⟨(R u78 Z814 78),Z4102,Z7215,(R u78 Z814 78)⟩,⟨Z1423,(R Z4959 u86 86),(R Z7808 u118 118),Z1423⟩,⟨(R u43 Z2224 43),(R Z5583 u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3382,Z6779,(R u1 Z200 1)⟩,⟨Z1018,Z4496,(R Z7332 u16 16),Z1018⟩,⟨Z1748,(R Z5193 u86 86),Z1748,Z1748⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5757 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3615,Z6910,(R Z378 u16 16)⟩,⟨Z1164,Z4699,(R Z7440 u118 118),Z1164⟩,⟨(R u109 Z1924 109),(R Z5311 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),Z5853,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z573,Z3800,(R Z6997 u118 118),Z573⟩,⟨(R u26 Z1255 26),(R Z4855 u93 93),(R Z7619 u118 118),(R u26 Z1255 26)⟩,⟨Z2065,(R (R Z5456 u86 86) u93 93),Z2065,Z2065⟩,⟨(R Z2835 u127 127),(R Z6235 u16 16),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3101 u128 128),(R Z6556 u118 118),(R u1 Z91 1)⟩,⟨(R u26 Z901 26),Z4232,Z7242,(R u26 Z901 26)⟩,⟨(R (R Z1462 u90 90) u96 96),Z4997,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u107 Z2241 107),Z5675,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z272 u14 14),Z3439,Z6808,(R Z272 u14 14)⟩,⟨Z1035,(R (R Z4552 u93 93) u127 127),(R Z7355 u16 16),Z1035⟩,⟨Z1781,(R Z5219 u86 86),Z1781,Z1781⟩,⟨(R u49 Z2490 49),(R Z5776 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z397,Z3660,(R Z6930 u16 16),Z397⟩,⟨Z1184,Z4742,Z7477,Z1184⟩,⟨Z1965,Z5358,Z1965,Z1965⟩,⟨Z2659,Z5978,Z2659,Z2659⟩⟩,⟨⟨Z608,Z3855,(R Z7031 u118 118),Z608⟩,⟨(R u26 Z1316 26),Z4873,(R Z7648 u118 118),(R u26 Z1316 26)⟩,⟨Z2085,(R Z5475 u86 86),Z2085,Z2085⟩,⟨(R u64 Z2854 64),(R Z6270 u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨Z158,Z3237,Z6719,Z158⟩,⟨Z971,(R Z4310 u127 127),Z7284,Z971⟩,⟨Z1578,(R Z5016 u96 96),Z1578,Z1578⟩,⟨(R u107 Z2273 107),(R (R Z5708 u93 93) u96 96),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z321,Z3517,Z6842,Z321⟩,⟨Z1068,(R (R Z4588 u96 96) u127 127),(R Z7390 u16 16),Z1068⟩,⟨Z1849,(R Z5265 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R Z5801 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z455,Z3713,Z6952,Z455⟩,⟨Z1200,Z4780,(R Z7527 u118 118),Z1200⟩,⟨Z2018,Z5385,Z2018,Z2018⟩,⟨Z2678,Z6052,Z2678,Z2678⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3975,Z7074,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1381,(R Z4893 u127 127),(R Z7693 u118 118),Z1381⟩,⟨Z2101,(R Z5494 u86 86),Z2101,Z2101⟩,⟨(R u49 Z2902 49),Z6330,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2937 113),Z6344,(R u1 Z5 1)⟩,⟨(R u94 (R u78 Z703 78) 94),Z4004,Z7129,(R u94 (R u78 Z703 78) 94)⟩,⟨Z1388,(R Z4900 u127 127),(R Z7708 u118 118),Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5500 u86 86),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z163,(R u64 Z3273 64),Z6725,Z163⟩,⟨Z985,(R (R Z4332 u86 86) u96 96),(R Z7295 u16 16),Z985⟩,⟨Z1583,Z5022,Z1583,Z1583⟩,⟨(R u107 Z2278 107),(R (R Z5713 u93 93) u96 96),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z331,Z3528,Z6857,Z331⟩,⟨(R (R Z1093 u86 86) u93 93),Z4608,Z7400,(R (R Z1093 u86 86) u93 93)⟩,⟨Z1859,(R Z5271 u96 96),Z1859,Z1859⟩,⟨Z2522,Z5808,Z2522,Z2522⟩⟩,⟨⟨(R u26 Z473 26),Z3721,Z6960,(R u26 Z473 26)⟩,⟨Z1205,Z4793,Z7544,Z1205⟩,⟨Z2026,(R Z5396 u127 127),Z2026,Z2026⟩,⟨(R u49 Z2688 49),Z6062,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2999,Z6454,(R u65 Z32 65)⟩,⟨Z772,(R Z4046 u127 127),Z7188,Z772⟩,⟨Z1409,Z4945,(R Z7759 u118 118),Z1409⟩,⟨Z2205,(R Z5547 u96 96),Z2205,Z2205⟩⟩,⟨⟨Z185,Z3337,(R Z6765 u16 16),Z185⟩,⟨Z1002,Z4402,(R Z7318 u16 16),Z1002⟩,⟨(R u64 Z1632 64),(R Z5041 u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 Z2321 109),(R (R Z5742 u93 93) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z356,Z3575,Z6895,Z356⟩,⟨Z1149,(R Z4672 u127 127),Z7424,Z1149⟩,⟨Z1883,Z5293,Z1883,Z1883⟩,⟨(R u113 Z2558 113),Z5832,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3765,Z6980,(R u107 Z542 107)⟩,⟨Z1225,Z4821,Z7592,Z1225⟩,⟨Z2054,(R Z5426 u86 86),Z2054,Z2054⟩,⟨Z2795,Z6178,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3065 64),Z6504,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4112,Z7227,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1428 26),(R (R Z4965 u86 86) u127 127),(R Z7828 u118 118),(R u26 Z1428 26)⟩,⟨(R u107 Z2229 107),(R Z5659 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3393,Z6785,(R u65 Z227 65)⟩,⟨Z1024,(R (R Z4514 u93 93) u96 96),(R Z7338 u16 16),Z1024⟩,⟨Z1768,(R Z5207 u127 127),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5763 u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z384,Z3620,(R Z6917 u16 16),Z384⟩,⟨Z1169,Z4712,(R Z7449 u118 118),Z1169⟩,⟨Z1939,(R Z5319 u86 86),Z1939,Z1939⟩,⟨Z2626,(R Z5861 u127 127),Z2626,Z2626⟩⟩,⟨⟨Z589,Z3817,Z7013,Z589⟩,⟨Z1270,(R Z4861 u96 96),Z7633,Z1270⟩,⟨Z2072,(R (R (R Z5463 u86 86) u93 93) u127 127),Z2072,Z2072⟩,⟨Z2841,(R Z6242 u16 16),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 Z3117 45),(R Z6658 u118 118),(R u65 Z117 65)⟩,⟨(R Z932 u86 86),Z4240,(R Z7253 u118 118),(R Z932 u86 86)⟩,⟨Z1480,(R Z5003 u93 93),Z1480,Z1480⟩,⟨(R u43 Z2246 43),Z5688,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u78 Z291 78),Z3465,Z6818,(R u78 Z291 78)⟩,⟨Z1040,(R Z4566 u96 96),(R Z7370 u16 16),Z1040⟩,⟨(R u107 Z1815 107),(R Z5234 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),(R Z5783 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z402,Z3682,Z6936,Z402⟩,⟨Z1189,Z4747,Z7486,Z1189⟩,⟨Z1976,(R (R Z5372 u93 93) u127 127),Z1976,Z1976⟩,⟨Z2665,Z6006,Z2665,Z2665⟩⟩,⟨⟨Z613,Z3864,Z7047,Z613⟩,⟨(R u26 Z1327 26),Z4879,(R Z7663 u118 118),(R u26 Z1327 26)⟩,⟨Z2090,(R Z5481 u86 86),Z2090,Z2090⟩,⟨Z2873,Z6298,Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u26 Z2956 26),Z6384,(R u65 Z20 65)⟩,⟨(R u94 (R u78 Z711 78) 94),(R Z4010 u96 96),(R Z7174 u16 16),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1392,Z4928,(R Z7719 u118 118),Z1392⟩,⟨Z2170,(R (R Z5507 u86 86) u127 127),Z2170,Z2170⟩⟩,⟨⟨Z167,(R u64 Z3283 64),Z6729,Z167⟩,⟨Z990,(R Z4338 u86 86),(R Z7300 u16 16),Z990⟩,⟨Z1587,Z5026,Z1587,Z1587⟩,⟨(R u45 Z2301 45),(R Z5721 u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z336,Z3542,Z6863,Z336⟩,⟨Z1099,Z4624,(R Z7407 u118 118),Z1099⟩,⟨Z1866,(R (R Z5276 u96 96) u127 127),Z1866,Z1866⟩,⟨(R u49 Z2526 49),(R Z5815 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3735,Z6965,(R u78 Z486 78)⟩,⟨Z1212,(R Z4798 u127 127),Z7570,Z1212⟩,⟨Z2035,Z5408,Z2035,Z2035⟩,⟨(R u113 Z2720 113),Z6074,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u43 Z3009 43),Z6466,(R u1 Z37 1)⟩,⟨Z776,Z4076,Z7192,Z776⟩,⟨Z1413,(R Z4951 u127 127),Z7797,Z1413⟩,⟨(R u43 Z2212 43),(R Z5565 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z189,Z3353,(R Z6769 u16 16),Z189⟩,⟨Z1006,(R Z4418 u127 127),(R Z7324 u16 16),Z1006⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5046 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2325 109),(R Z5747 u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z363,Z3591,Z6902,Z363⟩,⟨Z1154,Z4684,Z7429,Z1154⟩,⟨Z1887,Z5299,Z1887,Z1887⟩,⟨(R u49 Z2577 49),(R Z5842 u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3773,Z6987,(R u107 Z551 107)⟩,⟨Z1246,Z4844,Z7605,Z1246⟩,⟨Z2058,(R (R Z5443 u86 86) u93 93),Z2058,Z2058⟩,⟨Z2810,Z6194,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3082,(R Z6520 u118 118),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4196 u86 86),Z7232,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1433,Z4975,(R Z7843 u118 118),Z1433⟩,⟨(R u107 Z2234 107),(R Z5665 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3401,Z6791,(R u65 Z239 65)⟩,⟨Z1028,(R Z4528 u93 93),(R Z7345 u16 16),Z1028⟩,⟨Z1772,(R (R Z5212 u86 86) u96 96),Z1772,Z1772⟩,⟨(R Z2457 u16 16),(R Z5768 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z389,Z3639,(R Z6922 u16 16),Z389⟩,⟨Z1177,(R Z4728 u127 127),Z7462,Z1177⟩,⟨Z1949,(R Z5323 u86 86),Z1949,Z1949⟩,⟨Z2648,(R Z5870 u127 127),Z2648,Z2648⟩⟩,⟨⟨Z596,Z3823,Z7019,Z596⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z4865 u96 96),Z7638,(R (R Z1302 u90 90) u93 93)⟩,⟨Z2078,(R (R Z5467 u86 86) u96 96),Z2078,Z2078⟩,⟨(R u64 Z2845 64),(R Z6250 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 (R u109 Z3139 109) 126),(R Z6694 u118 118),(R u65 Z128 65)⟩,⟨Z944,(R Z4254 u86 86),Z7267,Z944⟩,⟨(R Z1490 u30 30),(R Z5008 u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2250 43),(R Z5697 u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z305,Z3498,Z6824,Z305⟩,⟨Z1045,(R Z4574 u96 96),(R Z7378 u16 16),Z1045⟩,⟨(R u107 Z1830 107),Z5254,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2509 113),Z5790,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z406,Z3688,(R Z6942 u118 118),Z406⟩,⟨Z1193,(R Z4769 u86 86),Z7501,Z1193⟩,⟨(R (R Z1993 u110 110) u118 118),(R Z5376 u96 96),(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,⟨Z2671,Z6034,Z2671,Z2671⟩⟩,⟨⟨Z617,Z3880,(R Z7056 u16 16),Z617⟩,⟨(R (R u26 Z1333 26) u30 30),Z4884,(R Z7678 u118 118),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2094,(R Z5485 u86 86),Z2094,Z2094⟩,⟨(R (R Z2888 u118 118) u128 128),Z6308,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z2973 126),Z6422,(R u65 Z24 65)⟩,⟨Z741,Z4024,(R Z7178 u16 16),Z741⟩,⟨Z1397,Z4933,(R Z7727 u118 118),Z1397⟩,⟨Z2178,(R Z5531 u127 127),Z2178,Z2178⟩⟩,⟨⟨Z175,Z3318,Z6745,Z175⟩,⟨Z994,(R Z4349 u86 86),(R Z7304 u16 16),Z994⟩,⟨Z1591,Z5031,Z1591,Z1591⟩,⟨(R u45 Z2308 45),(R Z5728 u93 93),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z343,Z3557,(R Z6870 u118 118),Z343⟩,⟨Z1107,Z4640,Z7413,Z1107⟩,⟨Z1873,Z5281,Z1873,Z1873⟩,⟨(R u49 Z2530 49),(R Z5822 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3756,Z6969,(R u78 Z498 78)⟩,⟨Z1216,(R Z4804 u86 86),Z7575,Z1216⟩,⟨Z2046,(R Z5414 u127 127),Z2046,Z2046⟩,⟨Z2750,(R Z6088 u118 118),Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3021,Z6474,(R u1 Z41 1)⟩,⟨Z808,Z4092,Z7200,Z808⟩,⟨(R u26 Z1417 26),(R (R Z4956 u86 86) u96 96),Z7803,(R u26 Z1417 26)⟩,⟨(R u43 Z2218 43),Z5578,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z193,Z3373,(R Z6774 u16 16),Z193⟩,⟨Z1015,Z4480,(R (R Z7328 u16 16) u118 118),Z1015⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5051,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2330 45),(R Z5754 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z372,Z3596,Z6906,Z372⟩,⟨Z1161,Z4696,Z7436,Z1161⟩,⟨(R u45 Z1892 45),(R Z5306 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z5847,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3795,Z6994,(R u107 Z558 107)⟩,⟨(R (R Z1251 u86 86) u96 96),(R Z4851 u93 93),Z7609,(R (R Z1251 u86 86) u96 96)⟩,⟨Z2062,(R (R Z5453 u86 86) u127 127),Z2062,Z2062⟩,⟨Z2820,(R Z6218 u118 118),Z2820,Z2820⟩⟩⟩,⟨⟨⟨Z88,Z3098,Z6550,Z88⟩,⟨(R u26 Z894 26),Z4220,Z7236,(R u26 Z894 26)⟩,⟨Z1459,Z4993,Z1459,Z1459⟩,⟨(R u107 Z2238 107),(R Z5669 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z263,Z3434,Z6800,Z263⟩,⟨Z1032,(R Z4540 u93 93),(R (R Z7349 u16 16) u118 118),Z1032⟩,⟨Z1778,(R Z5216 u86 86),Z1778,Z1778⟩,⟨(R (R Z2484 u110 110) u128 128),(R (R Z5773 u96 96) u127 127),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z394,Z3653,(R Z6927 u16 16),Z394⟩,⟨Z1181,Z4739,Z7466,Z1181⟩,⟨Z1960,Z5335,Z1960,Z1960⟩,⟨Z2652,(R Z5966 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z603,Z3837,(R Z7027 u118 118),Z603⟩,⟨(R u26 Z1310 26),Z4870,Z7644,(R u26 Z1310 26)⟩,⟨Z2082,(R (R (R Z5472 u86 86) u96 96) u127 127),Z2082,Z2082⟩,⟨(R u64 Z2851 64),(R Z6262 u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨Z146,(R u64 Z3216 64),Z6716,Z146⟩,⟨Z960,Z4288,(R Z7279 u118 118),Z960⟩,⟨Z1575,(R Z5013 u96 96),Z1575,Z1575⟩,⟨(R u107 Z2270 107),Z5702,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z315,Z3506,(R Z6835 u118 118),Z315⟩,⟨Z1063,(R (R Z4585 u96 96) u127 127),(R (R Z7384 u16 16) u118 118),Z1063⟩,⟨Z1841,(R Z5260 u93 93),Z1841,Z1841⟩,⟨(R u113 Z2514 113),(R Z5795 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3708,Z6947,(R u65 Z440 65)⟩,⟨Z1197,Z4776,(R Z7518 u118 118),Z1197⟩,⟨Z2003,(R (R Z5381 u96 96) u127 127),Z2003,Z2003⟩,⟨Z2675,Z6042,Z2675,Z2675⟩⟩,⟨⟨(R u45 Z637 45),Z3885,Z7068,(R u45 Z637 45)⟩,⟨Z1365,Z4889,Z7689,Z1365⟩,⟨Z2098,(R Z5490 u86 86),Z2098,Z2098⟩,⟨(R (R Z2892 u118 118) u128 128),Z6320,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 Z2984 126),(R Z6436 u118 118),(R u65 Z28 65)⟩,⟨(R Z749 u16 16),Z4032,(R Z7183 u16 16),(R Z749 u16 16)⟩,⟨Z1403,Z4940,Z7746,Z1403⟩,⟨Z2201,(R Z5542 u96 96),Z2201,Z2201⟩⟩,⟨⟨Z179,Z3322,Z6758,Z179⟩,⟨Z998,(R (R Z4366 u86 86) u127 127),(R Z7309 u16 16),Z998⟩,⟨(R (R (R Z1620 u93 93) u96 96) u127 127),Z5036,(R (R (R Z1620 u93 93) u96 96) u127 127),(R (R (R Z1620 u93 93) u96 96) u127 127)⟩,⟨(R u45 Z2312 45),(R Z5734 u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z348,Z3569,(R Z6885 u16 16),Z348⟩,⟨(R Z1116 u30 30),Z4654,(R Z7419 u118 118),(R Z1116 u30 30)⟩,⟨Z1879,Z5287,Z1879,Z1879⟩,⟨(R u113 Z2551 113),(R Z5827 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z512,Z3761,Z6975,Z512⟩,⟨Z1220,(R Z4809 u86 86),(R Z7584 u118 118),Z1220⟩,⟨Z2050,(R Z5422 u86 86),Z2050,Z2050⟩,⟨Z2757,Z6112,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u107 Z3041 107),Z6482,(R u1 Z45 1)⟩,⟨(R u78 Z816 78),Z4104,Z7216,(R u78 Z816 78)⟩,⟨(R u26 Z1424 26),(R Z4960 u86 86),Z7810,(R u26 Z1424 26)⟩,⟨(R u43 Z2225 43),(R Z5585 u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3385,Z6780,(R u1 Z206 1)⟩,⟨Z1019,Z4498,(R Z7333 u16 16),Z1019⟩,⟨Z1749,(R Z5197 u93 93),Z1749,Z1749⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5758 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3616,Z6911,(R Z379 u16 16)⟩,⟨Z1165,Z4700,Z7442,Z1165⟩,⟨(R u109 Z1925 109),(R Z5315 u86 86),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),Z5854,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z579,Z3810,Z6999,Z579⟩,⟨(R u26 Z1257 26),(R Z4856 u93 93),(R Z7623 u118 118),(R u26 Z1257 26)⟩,⟨Z2066,(R (R Z5458 u86 86) u93 93),Z2066,Z2066⟩,⟨(R Z2837 u127 127),(R Z6236 u16 16),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3102,(R Z6614 u118 118),(R u1 Z92 1)⟩,⟨Z906,Z4233,(R Z7244 u118 118),Z906⟩,⟨(R Z1463 u90 90),Z4998,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2242,(R Z5679 u127 127),Z2242,Z2242⟩⟩,⟨⟨(R u78 Z275 78),Z3460,Z6810,(R u78 Z275 78)⟩,⟨Z1036,(R Z4556 u96 96),(R Z7356 u16 16),Z1036⟩,⟨Z1782,(R (R Z5221 u86 86) u127 127),Z1782,Z1782⟩,⟨(R u49 Z2493 49),(R (R Z5778 u96 96) u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z398,Z3671,Z6932,Z398⟩,⟨Z1185,Z4743,(R Z7479 u118 118),Z1185⟩,⟨Z1966,(R Z5362 u127 127),Z1966,Z1966⟩,⟨Z2660,Z5982,Z2660,Z2660⟩⟩,⟨⟨Z609,Z3858,(R Z7032 u118 118),Z609⟩,⟨(R u26 Z1317 26),(R Z4875 u127 127),Z7649,(R u26 Z1317 26)⟩,⟨Z2086,(R Z5476 u86 86),Z2086,Z2086⟩,⟨(R u64 Z2855 64),(R (R Z6278 u16 16) u118 118),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨Z159,(R u64 Z3269 64),Z6720,Z159⟩,⟨Z979,(R Z4312 u127 127),(R Z7287 u118 118),Z979⟩,⟨Z1579,(R Z5017 u96 96),Z1579,Z1579⟩,⟨(R u107 Z2274 107),(R (R Z5709 u93 93) u96 96),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z323,Z3519,Z6843,Z323⟩,⟨Z1084,Z4592,(R (R Z7392 u16 16) u118 118),Z1084⟩,⟨Z1850,(R (R Z5267 u93 93) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2518 113),Z5802,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z459,Z3715,Z6954,Z459⟩,⟨Z1201,Z4781,Z7539,Z1201⟩,⟨Z2020,Z5387,Z2020,Z2020⟩,⟨Z2679,Z6053,Z2679,Z2679⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3983,(R Z7078 u118 118),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1382,Z4894,Z7695,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5495 u86 86),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2916,Z6332,Z2916,Z2916⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2942,Z6350,(R u1 Z8 1)⟩,⟨(R u94 (R u78 Z705 78) 94),(R Z4007 u93 93),Z7146,(R u94 (R u78 Z705 78) 94)⟩,⟨Z1389,(R Z4902 u127 127),Z7710,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5502 u86 86) u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z164,(R u64 Z3274 64),Z6726,Z164⟩,⟨Z986,(R Z4334 u86 86),(R Z7296 u16 16),Z986⟩,⟨Z1584,Z5023,Z1584,Z1584⟩,⟨Z2294,(R (R Z5714 u93 93) u96 96),Z2294,Z2294⟩⟩,⟨⟨Z332,Z3531,Z6858,Z332⟩,⟨(R Z1094 u93 93),Z4612,Z7401,(R Z1094 u93 93)⟩,⟨Z1862,(R Z5272 u96 96),Z1862,Z1862⟩,⟨(R u49 Z2523 49),(R Z5810 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u26 Z475 26),Z3722,Z6961,(R u26 Z475 26)⟩,⟨Z1206,Z4794,(R Z7562 u118 118),Z1206⟩,⟨Z2029,(R Z5402 u127 127),Z2029,Z2029⟩,⟨(R u49 Z2694 49),Z6064,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u43 Z3002 43),Z6456,(R u65 Z34 65)⟩,⟨Z773,(R Z4047 u127 127),Z7189,Z773⟩,⟨Z1410,Z4946,Z7760,Z1410⟩,⟨(R Z2206 u110 110),(R Z5548 u96 96),(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨Z186,Z3339,(R Z6766 u16 16),Z186⟩,⟨Z1003,Z4404,(R Z7320 u16 16),Z1003⟩,⟨(R u64 Z1634 64),Z5042,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 Z2322 109),(R Z5743 u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z357,Z3578,(R Z6897 u118 118),Z357⟩,⟨Z1150,Z4674,Z7426,Z1150⟩,⟨Z1884,Z5294,Z1884,Z1884⟩,⟨(R Z2574 u118 118),(R Z5834 u127 127),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u107 Z545 107),Z3767,Z6982,(R u107 Z545 107)⟩,⟨Z1233,(R Z4825 u127 127),(R Z7593 u118 118),Z1233⟩,⟨Z2055,(R Z5427 u86 86),Z2055,Z2055⟩,⟨Z2807,Z6182,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3067,Z6506,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4118 u127 127),Z7228,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1429 26),Z4967,Z7835,(R u26 Z1429 26)⟩,⟨(R u107 Z2230 107),(R (R Z5662 u93 93) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3394,Z6787,(R u65 Z232 65)⟩,⟨Z1025,(R (R Z4516 u93 93) u96 96),(R (R Z7339 u16 16) u118 118),Z1025⟩,⟨Z1769,(R Z5208 u86 86),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5764 u96 96),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z385,Z3632,(R Z6918 u16 16),Z385⟩,⟨Z1172,(R Z4718 u127 127),Z7450,Z1172⟩,⟨Z1943,(R Z5320 u86 86),Z1943,Z1943⟩,⟨Z2628,Z5863,Z2628,Z2628⟩⟩,⟨⟨(R Z590 u16 16),Z3818,Z7014,(R Z590 u16 16)⟩,⟨Z1280,(R Z4862 u96 96),Z7635,Z1280⟩,⟨Z2075,(R (R Z5464 u86 86) u96 96),Z2075,Z2075⟩,⟨(R u64 Z2842 64),(R Z6244 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 Z3121 45),(R Z6660 u118 118),(R u65 Z118 65)⟩,⟨(R (R Z934 u86 86) u90 90),Z4244,Z7255,(R (R Z934 u86 86) u90 90)⟩,⟨(R Z1487 u30 30),(R Z5004 u93 93),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2247 43),(R Z5692 u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R Z296 u86 86),Z3467,Z6819,(R Z296 u86 86)⟩,⟨Z1041,(R Z4568 u96 96),(R (R Z7373 u16 16) u118 118),Z1041⟩,⟨(R u107 Z1818 107),(R Z5247 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),(R (R Z5785 u96 96) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z403,Z3683,Z6938,Z403⟩,⟨Z1190,Z4748,Z7489,Z1190⟩,⟨Z1982,(R Z5373 u96 96),Z1982,Z1982⟩,⟨Z2666,Z6008,Z2666,Z2666⟩⟩,⟨⟨Z614,Z3866,(R Z7053 u16 16),Z614⟩,⟨(R (R u26 Z1328 26) u30 30),Z4880,Z7665,(R (R u26 Z1328 26) u30 30)⟩,⟨Z2091,(R Z5482 u86 86),Z2091,Z2091⟩,⟨Z2876,Z6300,Z2876,Z2876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u26 Z2962 26),Z6402,(R u65 Z21 65)⟩,⟨(R u94 (R u78 Z714 78) 94),(R Z4011 u96 96),(R Z7175 u16 16),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1393,Z4929,Z7721,Z1393⟩,⟨Z2175,(R Z5521 u93 93),Z2175,Z2175⟩⟩,⟨⟨Z172,(R u64 Z3284 64),(R Z6732 u16 16),Z172⟩,⟨Z991,(R Z4340 u86 86),(R Z7301 u16 16),Z991⟩,⟨Z1588,(R Z5028 u127 127),Z1588,Z1588⟩,⟨(R u45 Z2305 45),(R Z5722 u93 93),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z340,Z3545,Z6864,Z340⟩,⟨Z1101,Z4628,Z7409,Z1101⟩,⟨Z1867,Z5277,Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z5817,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z489,Z3737,Z6966,Z489⟩,⟨Z1213,(R Z4799 u86 86),Z7571,Z1213⟩,⟨Z2038,Z5409,Z2038,Z2038⟩,⟨(R u113 Z2725 113),Z6078,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u43 Z3011 43),Z6468,(R u1 Z38 1)⟩,⟨(R u78 Z804 78),(R Z4080 u93 93),Z7194,(R u78 Z804 78)⟩,⟨(R u26 Z1414 26),(R Z4952 u86 86),Z7798,(R u26 Z1414 26)⟩,⟨(R u43 Z2213 43),Z5572,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z190,Z3357,(R Z6771 u16 16),Z190⟩,⟨Z1007,(R Z4420 u127 127),(R Z7325 u16 16),Z1007⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5047,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2326 109),(R (R Z5749 u93 93) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z365,Z3593,Z6903,Z365⟩,⟨Z1155,(R Z4690 u127 127),(R Z7430 u118 118),Z1155⟩,⟨Z1888,(R Z5302 u127 127),Z1888,Z1888⟩,⟨(R u49 Z2579 49),Z5843,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3774,(R Z6988 u118 118),(R u107 Z554 107)⟩,⟨(R (R Z1248 u86 86) u96 96),(R Z4848 u127 127),Z7606,(R (R Z1248 u86 86) u96 96)⟩,⟨Z2059,(R (R Z5444 u86 86) u96 96),Z2059,Z2059⟩,⟨Z2816,Z6202,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3087,Z6538,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4212 u93 93),Z7233,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1447,Z4976,(R Z7844 u118 118),Z1447⟩,⟨(R u107 Z2235 107),(R Z5666 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z244,Z3413,Z6794,Z244⟩,⟨Z1029,(R Z4532 u93 93),(R Z7346 u16 16),Z1029⟩,⟨Z1774,(R Z5213 u86 86),Z1774,Z1774⟩,⟨Z2479,(R Z5769 u96 96),Z2479,Z2479⟩⟩,⟨⟨Z391,Z3641,(R Z6924 u16 16),Z391⟩,⟨Z1178,Z4734,Z7463,Z1178⟩,⟨Z1955,(R Z5324 u86 86),Z1955,Z1955⟩,⟨Z2649,Z5954,Z2649,Z2649⟩⟩,⟨⟨Z597,Z3824,Z7020,Z597⟩,⟨(R Z1304 u90 90),(R (R Z4867 u96 96) u127 127),(R Z7639 u118 118),(R Z1304 u90 90)⟩,⟨Z2079,(R (R Z5468 u86 86) u96 96),Z2079,Z2079⟩,⟨Z2847,(R Z6252 u16 16),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 (R u94 Z3191 94) 126),Z6713,(R u65 Z130 65)⟩,⟨Z957,(R Z4256 u86 86),(R Z7268 u118 118),Z957⟩,⟨Z1572,(R Z5009 u93 93),Z1572,Z1572⟩,⟨(R u43 Z2251 43),Z5698,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z308,Z3500,(R Z6825 u118 118),Z308⟩,⟨Z1046,(R Z4576 u96 96),(R (R Z7379 u16 16) u118 118),Z1046⟩,⟨Z1833,Z5255,Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z5791,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3690,Z6943,(R u1 Z408 1)⟩,⟨Z1194,(R Z4773 u93 93),Z7502,Z1194⟩,⟨(R (R Z1994 u110 110) u118 118),(R Z5377 u96 96),(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,⟨Z2672,Z6036,Z2672,Z2672⟩⟩,⟨⟨Z618,Z3881,(R Z7058 u16 16),Z618⟩,⟨Z1360,Z4885,Z7679,Z1360⟩,⟨Z2095,(R (R Z5487 u86 86) u127 127),Z2095,Z2095⟩,⟨(R Z2889 u118 118),Z6310,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2975,Z6426,(R u65 Z25 65)⟩,⟨(R Z746 u16 16),Z4029,(R Z7180 u16 16),(R Z746 u16 16)⟩,⟨Z1398,Z4934,(R Z7728 u118 118),Z1398⟩,⟨Z2179,(R (R Z5532 u93 93) u96 96),Z2179,Z2179⟩⟩,⟨⟨Z176,Z3319,(R Z6748 u16 16),Z176⟩,⟨Z995,(R Z4350 u86 86),(R Z7305 u16 16),Z995⟩,⟨Z1592,Z5032,Z1592,Z1592⟩,⟨(R u45 Z2309 45),(R Z5729 u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z344,Z3563,Z6871,Z344⟩,⟨Z1108,(R Z4646 u127 127),Z7415,Z1108⟩,⟨Z1875,Z5282,Z1875,Z1875⟩,⟨(R u49 Z2531 49),Z5823,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z500,Z3758,Z6971,Z500⟩,⟨Z1217,(R Z4805 u86 86),Z7576,Z1217⟩,⟨Z2047,(R Z5416 u127 127),Z2047,Z2047⟩,⟨Z2753,Z6094,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u107 Z3028 107),Z6476,(R u1 Z42 1)⟩,⟨Z810,Z4096,Z7207,Z810⟩,⟨Z1418,(R Z4957 u86 86),(R Z7804 u118 118),Z1418⟩,⟨(R u43 Z2222 43),(R Z5580 u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z194,Z3375,(R (R Z6775 u16 16) u118 118),Z194⟩,⟨Z1016,Z4484,(R Z7329 u16 16),Z1016⟩,⟨Z1731,(R Z5053 u127 127),Z1731,Z1731⟩,⟨(R u45 Z2331 45),(R Z5755 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3613,Z6907,(R Z375 u16 16)⟩,⟨Z1162,Z4697,Z7437,Z1162⟩,⟨(R u45 Z1904 45),Z5307,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2603 113),(R Z5849 u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z565,Z3797,Z6995,Z565⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z4853 u93 93),Z7610,(R (R Z1253 u86 86) u96 96)⟩,⟨Z2063,(R (R (R Z5454 u86 86) u93 93) u96 96),Z2063,Z2063⟩,⟨Z2823,(R Z6233 u16 16),Z2823,Z2823⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3099 u128 128),Z6552,(R u1 Z89 1)⟩,⟨(R u26 Z898 26),Z4224,Z7238,(R u26 Z898 26)⟩,⟨(R (R Z1460 u90 90) u96 96),Z4994,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u107 Z2239 107),(R (R Z5671 u96 96) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z268 u14 14),Z3436,Z6801,(R Z268 u14 14)⟩,⟨Z1033,(R Z4544 u93 93),(R Z7351 u16 16),Z1033⟩,⟨Z1779,(R Z5217 u86 86),Z1779,Z1779⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z5774 u96 96),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z395,Z3654,(R (R Z6928 u16 16) u118 118),Z395⟩,⟨Z1182,(R Z4740 u93 93),(R Z7470 u118 118),Z1182⟩,⟨Z1962,(R Z5339 u127 127),Z1962,Z1962⟩,⟨Z2653,Z5972,Z2653,Z2653⟩⟩,⟨⟨Z605,Z3842,Z7028,Z605⟩,⟨(R u26 Z1311 26),Z4871,Z7645,(R u26 Z1311 26)⟩,⟨Z2083,(R Z5473 u86 86),Z2083,Z2083⟩,⟨Z2852,(R Z6264 u16 16),Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z147,(R u64 Z3220 64),Z6717,Z147⟩,⟨Z962,Z4294,Z7281,Z962⟩,⟨Z1576,(R Z5014 u96 96),Z1576,Z1576⟩,⟨(R u107 Z2271 107),(R Z5704 u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z318,Z3510,Z6837,Z318⟩,⟨Z1064,(R (R Z4586 u96 96) u127 127),(R Z7386 u16 16),Z1064⟩,⟨Z1844,(R Z5263 u93 93),Z1844,Z1844⟩,⟨(R u113 Z2515 113),Z5797,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3710,Z6948,(R u65 Z446 65)⟩,⟨Z1198,Z4778,Z7523,Z1198⟩,⟨Z2006,Z5382,Z2006,Z2006⟩,⟨Z2676,Z6044,Z2676,Z2676⟩⟩,⟨⟨(R u45 Z638 45),Z3886,Z7069,(R u45 Z638 45)⟩,⟨Z1367,Z4890,Z7690,Z1367⟩,⟨Z2099,(R Z5491 u86 86),Z2099,Z2099⟩,⟨Z2893,Z6326,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z2986,Z6438,(R u65 Z29 65)⟩,⟨Z750,Z4036,(R (R Z7184 u16 16) u118 118),Z750⟩,⟨Z1404,(R Z4941 u93 93),(R Z7750 u118 118),Z1404⟩,⟨(R Z2202 u110 110),(R Z5543 u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨Z181,Z3325,(R Z6760 u118 118),Z181⟩,⟨Z999,(R (R Z4368 u86 86) u127 127),(R Z7310 u16 16),Z999⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),Z5037,(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,⟨(R u109 Z2318 109),(R (R Z5737 u93 93) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z349,Z3570,Z6886,Z349⟩,⟨(R Z1117 u30 30),Z4656,Z7420,(R Z1117 u30 30)⟩,⟨Z1880,Z5288,Z1880,Z1880⟩,⟨(R u113 Z2552 113),Z5828,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3762,Z6976,(R u43 Z519 43)⟩,⟨Z1221,(R Z4810 u86 86),Z7586,Z1221⟩,⟨Z2051,(R Z5423 u86 86),Z2051,Z2051⟩,⟨Z2787,(R Z6170 u16 16),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u107 Z3045 107),Z6486,(R u65 Z62 65)⟩,⟨(R u78 Z818 78),Z4105,Z7217,(R u78 Z818 78)⟩,⟨(R u26 Z1425 26),(R Z4961 u86 86),(R Z7812 u118 118),(R u26 Z1425 26)⟩,⟨(R u107 Z2226 107),(R (R Z5653 u93 93) u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3388,Z6781,(R u65 Z221 65)⟩,⟨Z1020,Z4500,(R Z7335 u16 16),Z1020⟩,⟨Z1754,(R Z5198 u96 96),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5760 u96 96) u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z380,Z3617,Z6912,Z380⟩,⟨Z1166,(R Z4706 u127 127),Z7445,Z1166⟩,⟨(R u109 Z1930 109),(R (R Z5316 u86 86) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R Z5856 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3811,Z7009,(R Z586 u16 16)⟩,⟨(R u26 Z1258 26),(R (R Z4858 u93 93) u127 127),Z7624,(R u26 Z1258 26)⟩,⟨Z2067,(R (R Z5459 u86 86) u93 93),Z2067,Z2067⟩,⟨(R Z2838 u127 127),(R Z6237 u16 16),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3103 u128 128),(R Z6616 u118 118),(R u1 Z100 1)⟩,⟨Z925,Z4234,Z7246,Z925⟩,⟨(R Z1464 u96 96),Z4999,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u43 Z2243 43),Z5681,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u78 Z282 78),Z3462,Z6811,(R u78 Z282 78)⟩,⟨Z1037,(R Z4560 u96 96),(R Z7357 u16 16),Z1037⟩,⟨Z1784,Z5223,Z1784,Z1784⟩,⟨(R u49 Z2495 49),(R Z5779 u96 96),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z399,Z3672,Z6933,Z399⟩,⟨Z1186,Z4744,Z7481,Z1186⟩,⟨Z1969,(R (R Z5363 u93 93) u96 96),Z1969,Z1969⟩,⟨Z2661,Z5984,Z2661,Z2661⟩⟩,⟨⟨Z610,Z3859,Z7034,Z610⟩,⟨(R u26 Z1321 26),Z4876,Z7650,(R u26 Z1321 26)⟩,⟨Z2087,(R Z5477 u86 86),Z2087,Z2087⟩,⟨(R u64 Z2857 64),(R (R Z6280 u16 16) u118 118),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨Z160,(R u64 Z3270 64),Z6721,Z160⟩,⟨Z980,(R (R Z4329 u86 86) u96 96),(R Z7288 u118 118),Z980⟩,⟨Z1580,(R Z5018 u96 96),Z1580,Z1580⟩,⟨(R u107 Z2275 107),(R (R Z5710 u93 93) u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z328,Z3521,(R Z6844 u118 118),Z328⟩,⟨(R (R Z1089 u86 86) u93 93),Z4596,(R (R Z7393 u16 16) u118 118),(R (R Z1089 u86 86) u93 93)⟩,⟨Z1853,(R Z5268 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2519 113),Z5803,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u26 Z462 26),Z3716,(R Z6955 u118 118),(R u26 Z462 26)⟩,⟨Z1202,(R Z4783 u127 127),Z7540,Z1202⟩,⟨Z2021,(R Z5389 u127 127),Z2021,Z2021⟩,⟨Z2680,Z6054,Z2680,Z2680⟩⟩,⟨⟨(R u109 Z657 109),Z3984,Z7097,(R u109 Z657 109)⟩,⟨Z1383,Z4895,Z7705,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5496 u86 86),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2921 113),(R Z6334 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38773 ok38773)
