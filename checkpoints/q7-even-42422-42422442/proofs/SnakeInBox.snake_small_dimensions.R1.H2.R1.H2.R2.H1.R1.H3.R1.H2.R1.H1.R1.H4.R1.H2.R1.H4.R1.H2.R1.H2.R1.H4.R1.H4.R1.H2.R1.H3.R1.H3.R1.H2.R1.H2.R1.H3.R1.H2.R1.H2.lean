import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s29921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 792726996664057898) (lf 57349)) (node (lf 88859811084653856798556166) (lf 113259361976348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1024053) (lf 7822347315643144585246) (lf 1024053) (lf 1024053)) (node (lf 1990891) (lf 9445498652451324379144) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432583) (lf 3424585) (lf 8781713125362212110384) (lf 84122371432583)) (node (lf 352293) (lf 1144027564714475598) (lf 352293) (lf 352293)) (node (lf 17181450416) (lf 9150512897748741242926) (lf 17181450416) (lf 17181450416)) (node (lf 16846266603) (lf 8707610877302113878028) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 107214867136570) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995960976) (lf 7379562404179991855128) (lf 105564995960976) (lf 105564995960976)) (node (lf 15906463885) (lf 9298276022413756923988) (lf 15906463885) (lf 15906463885)) (node (lf 66528305913909) (lf 765690005736996878) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3825410069) (lf 864790095440904244) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974220161174) (lf 900822184887795740) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023635) (lf 116011227922488) (lf 2023635) (lf 2023635)) (node (lf 16980598971) (lf 7674638258362913259556) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335435) (lf 3293461) (lf 1044928579018096682) (lf 1335435)) (node (lf 1384489) (lf 810740301567524904) (lf 1384489) (lf 1384489)) (node (lf 69823216705591) (lf 7084360464600666636328) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906709733) (lf 8781532959386884407304) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454313395251101828) (lf 3490139) (lf 1071971067906097208) (lf 7379454313395251101828)) (node (lf 34637770743847) (lf 954846689523630104) (lf 34637770743847) (lf 34637770743847)) (node (lf 1630279) (lf 9298023803242437673012) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 792710503989641228) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403094675) (lf 900827138058944536) (lf 10403094675) (lf 10403094675)) (node (lf 133603213631667) (lf 756691601501437980) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929432590) (lf 950352989259120652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298276040563618513076) (lf 9003056021156922195982) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12550627475) (lf 954870335869190202) (lf 12550627475) (lf 12550627475)) (node (lf 31339638497305) (lf 1144024264971190300) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368537) (lf 1099008065611399276) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975724) (lf 8560172045895129923620) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 8707800044979138199594) (lf 10000343173)) (node (lf 57727112224777) (lf 1116988374764159022) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691307167) (lf 9150449844055423057960) (lf 106115691307167) (lf 106115691307167)) (node (lf 16577798375) (lf 6493893502061884063756) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3506545) (lf 9003074061943710777406) (lf 1155085)) (node (lf 97318524477583) (lf 7379454317788934766616) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120437257) (lf 9371900852629469298742) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712428351662) (lf 1152998479011184652) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 99516071190675) (lf 109964249595932) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639445) (lf 900812289282998300) (lf 3825639445) (lf 3825639445)) (node (lf 14027399313) (lf 116008409301012) (lf 14027399313) (lf 14027399313)) (node (lf 16577880247) (lf 8560081965106489327636) (lf 16577880247) (lf 16577880247))) (node (node (lf 104464276177038) (lf 1135017070347386952) (lf 104464276177038) (lf 104464276177038)) (node (lf 3959840811) (lf 9150341752166807830558) (lf 3959840811) (lf 3959840811)) (node (lf 1728667) (lf 9445363544462503018504) (lf 1728667) (lf 1728667)) (node (lf 140204578824383) (lf 7231889380094826070054) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 1062946276330897456) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 1135009370343440442) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9371810785588483047582) (lf 6863008546213539004462) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 136904835915977) (lf 738667308461096972) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124972175) (lf 3391869) (lf 9003083092232709718120) (lf 113810124972175)) (node (lf 8781505959783715651726) (lf 7822230218754297856024) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262142083443769540) (lf 9150485886046581620800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13577380159482921549904) (lf 8781695091172493295628) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 3691241495) (lf 954870333990141982) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 837768490630152220) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 950357389318963242) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283625) (lf 7674593222366639472676) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351717) (lf 837753103238774808) (lf 1351717) (lf 1351717)) (node (lf 532539) (lf 7822239229252087496734) (lf 532539) (lf 532539)) (node (lf 17181638864) (lf 9445471630853560107016) (lf 17181638864) (lf 17181638864)) (node (lf 8658034753) (lf 7674728331454972461094) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 8560081977201117233194) (lf 155655)) (node (lf 96218610196615) (lf 139647641436188) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564735) (lf 9298113863140357341214) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 8560081958509419560968) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 3440975) (lf 1098976173398360114) (lf 110511187370119)) (node (lf 7315218445) (lf 1135043455203901560) (lf 7315218445) (lf 7315218445)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 6494019602851450667020) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316510998665) (lf 116561319952468) (lf 97316510998665) (lf 97316510998665)) (node (lf 32439284441139) (lf 9298023787849274884120) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906414733) (lf 950352988990685192) (lf 15906414733) (lf 15906414733)) (node (lf 112434676543674628493180980) (lf 8781415869095107444750) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 84122774184073) (lf 1144013272338382900) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558581) (lf 1135009369000722460) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023575) (lf 129756532932664) (lf 2023575) (lf 2023575)) (node (lf 16846315707) (lf 9002803831672416895012) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 1153014971685601322) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 900812294115098664) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638307647519) (lf 9297969753449839362088) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443613413) (lf 9002947931467330224136) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3260771) (lf 1153051255569743928) (lf 1138699)) (node (lf 61026049810447) (lf 7084261376612771282968) (lf 61026049810447) (lf 61026049810447)) (node (lf 13490512007) (lf 9372080995515052818484) (lf 13490512007) (lf 13490512007)) (node (lf 69826438094895) (lf 8560081960708442816524) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 1135014318682636312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061900174174208146) (lf 864777994168942620) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 936862535504150670) (lf 950363984375562252) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298276040562678857908) (lf 6493992585651732906004) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 237589) (lf 900825489529700416) (lf 237589) (lf 237589)) (node (lf 66524816023593) (lf 1144027563506122780) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 5460866824533992112136) (lf 16711885001) (lf 16711885001)) (node (lf 140754468897004) (lf 8781587017975575740452) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 8781695107665167712298) (lf 11074117765)) (node (lf 57728185999369) (lf 900818891184865332) (lf 57728185999369) (lf 57728185999369)) (node (lf 105015911309471) (lf 9150485872852442087464) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911047) (lf 8781289767206029213708) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174300680324) (lf 3342709) (lf 8707908145663846449220) (lf 79174300680324)) (node (lf 131403519221903) (lf 9297915701458217795608) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135754527527676485877768) (lf 7600923351756606799930) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976881) (lf 8707718963693170966540) (lf 7449976881) (lf 7449976881))) (node (node (lf 117108257235077) (lf 136350381572124) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852171301) (lf 1144006672784883740) (lf 7852171301) (lf 7852171301)) (node (lf 942163) (lf 950352990869733412) (lf 942163) (lf 942163)) (node (lf 9372063017957968363702) (lf 1062930883168108564) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 4362330137) (lf 1135020368882270286) (lf 4362330137) (lf 4362330137)) (node (lf 138001528610995) (lf 6862972508620426952734) (lf 138001528610995) (lf 138001528610995)) (node (lf 137453047988378) (lf 6272559592575707807752) (lf 137453047988378) (lf 137453047988378)) (node (lf 1153061708850118846) (lf 9002776811174164250662) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 13355835527) (lf 3277113) (lf 8560145030894435418160) (lf 13355835527)) (node (lf 1400875) (lf 954868683783176256) (lf 1400875) (lf 1400875)) (node (lf 532543) (lf 9297978763947629002798) (lf 532543) (lf 532543)) (node (lf 128108474212521) (lf 8560027917512914272268) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198697611) (lf 3359103) (lf 9445831973799331790956) (lf 113811198697611)) (node (lf 401455) (lf 7379517368183718068248) (lf 401455) (lf 401455)) (node (lf 8560262142083443769480) (lf 9150512907644345892928) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577380158383141290032) (lf 9003074034455920082956) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 10268893319) (lf 810740302842593320) (lf 10268893319) (lf 10268893319)) (node (lf 34638307680295) (lf 954862082686615580) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 950373881993625642) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058410315284696) (lf 6494019616045590200356) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 125905424130181) (lf 954846693550620696) (lf 125905424130181) (lf 125905424130181)) (node (lf 3959857181) (lf 7600896314765679738910) (lf 3959857181) (lf 3959857181)) (node (lf 942187) (lf 7674593206973476683784) (lf 942187) (lf 942187)) (node (lf 17249067257) (lf 8707800042780114944038) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 9445525692740786323498) (lf 1138821)) (node (lf 127004935774343) (lf 819742003264143390) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356211759) (lf 6641611585233067819048) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047258181) (lf 936823494652919816) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325701) (lf 3391829) (lf 1071961172301299768) (lf 92919001325701)) (node (lf 7315267597) (lf 756688302966538264) (lf 7315267597) (lf 7315267597)) (node (lf 97926681115941660810297348) (lf 9297978767246163886132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 7231889365801174908940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 792713258540826760) (lf 107212584484888) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 92487031301390908245950482) (lf 7822347312344609701912) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 129755929673868) (lf 950373879711924232) (lf 129755929673868) (lf 129755929673868)) (node (lf 134706483601589) (lf 9002803819577788989454) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 972861642219094152) (lf 927848737836482614) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558553) (lf 954868679756480540) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 1044951124778221630) (lf 8120901717) (lf 8120901717)) (node (lf 8658067573) (lf 936838887815708708) (lf 8658067573) (lf 8658067573)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 8707718980185845383210) (lf 2483101701)) (node (lf 31338833174537) (lf 1134999474738790440) (lf 31338833174537) (lf 31338833174537)) (node (lf 96111964126363120197550110) (lf 7084387486198430908456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16443547813) (lf 8781713103371979554824) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 3309929) (lf 9002893917958615629886) (lf 10403029131)) (node (lf 61027123585039) (lf 9150296712871999160344) (lf 61027123585039) (lf 61027123585039)) (node (lf 8486430125394151096454) (lf 9371783759039157452854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452495) (lf 9445525676248111906828) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 98966985670684) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 1116979577059786780) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 1071972719187050508) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 8560036929110215540756) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112399) (lf 954870336271843392) (lf 4228112399) (lf 4228112399)) (node (lf 94300641436780481776877608) (lf 1135043453861691420) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1007709) (lf 6493884492663606050824) (lf 1007709) (lf 1007709)) (node (lf 115457138711704186634616894) (lf 9445777891021384646692) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 9003074050948594499626) (lf 13221798021)) (node (lf 97318121824393) (lf 864791193677463606) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551866527) (lf 9298086847040151207976) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266164902) (lf 8559955859918876213260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448981879698046982) (lf 3424633) (lf 8707908152260916215888) (lf 9961448981879698046982)) (node (lf 105015105904783) (lf 7084333434206809341976) (lf 105015105904783) (lf 105015105904783)) (node (lf 128106595147913) (lf 9371810782835944980538) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449747505) (lf 8707745985290935238668) (lf 7449747505) (lf 7449747505))) (node (node (lf 954846693886673028) (lf 139646432731164) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322573461) (lf 864786790262095900) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728659) (lf 1062965521542905892) (lf 1728659) (lf 1728659)) (node (lf 66528306077753) (lf 8781695095570539806740) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 303139) (lf 1135043458626453624) (lf 303139) (lf 303139)) (node (lf 138001260109995) (lf 9297942726354516951070) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 6125057697579801018376) (lf 778319) (lf 778319)) (node (lf 8658083965) (lf 8707655927592038826022) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1122313) (lf 3195197) (lf 9445615768031868780592) (lf 1122313)) (node (lf 129205167055019) (lf 927851484065415240) (lf 129205167055019) (lf 129205167055019)) (node (lf 532529) (lf 7600923345159537033262) (lf 532529) (lf 532529)) (node (lf 1049465172316979368) (lf 9445471633052583362572) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 532529) (lf 9297978751853001097240) (lf 532529) (lf 532529)) (node (lf 1695947) (lf 9298113881832055013440) (lf 1695947) (lf 1695947)) (node (lf 16846332147) (lf 6493920524759159963662) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546503) (lf 1135014319756378152) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 837769590141796380) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 1071972721200316458) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 7674611236765148987428) (lf 2056315) (lf 2056315))) (node (node (lf 1026913085091496068) (lf 86871082516508) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8389091357) (lf 7600923336363444011038) (lf 8389091357) (lf 8389091357)) (node (lf 1925349) (lf 6567806576947399835656) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 9003056034351061729318) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 9002812842170206535722) (lf 1138823)) (node (lf 8486322024707362447522) (lf 954849992085504030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823350956079) (lf 9150368779262130241576) (lf 69823350956079) (lf 69823350956079)) (node (lf 7315693605) (lf 7674701293364533772296) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 3359063) (lf 1062957271447273528) (lf 110512261177481)) (node (lf 1433647) (lf 837753097467166744) (lf 1433647) (lf 1433647)) (node (lf 117111478853765) (lf 7379562419573154644020) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980484325) (lf 8781415867995595816972) (lf 16980484325) (lf 16980484325))) (node (node (lf 936845489248256136) (lf 864774695634100248) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133602945179827) (lf 9371900836136794882072) (lf 133602945179827) (lf 133602945179827)) (node (lf 43435743043599) (lf 950337596096102412) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664461493) (lf 8560226076996030562318) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3959676955) (lf 864793393975787578) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136281) (lf 927851479636181020) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 1071984262045827155) (lf 8120901657) (lf 8120901657)) (node (lf 141304224768245) (lf 1153011673150717988) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 8560172049193664806954) (lf 2483200005)) (node (lf 26940786647049) (lf 837765197866680366) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200686117051) (lf 9371783751342576058408) (lf 140200686117051) (lf 140200686117051)) (node (lf 7449944167) (lf 9445831918823750402056) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3408241) (lf 9002947961154144174142) (lf 11476787339)) (node (lf 105015240155307) (lf 6641584554839210524696) (lf 105015240155307) (lf 105015240155307)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983758) (lf 1044912086343680012) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83417800140907063963435012) (lf 107214866432028) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187605) (lf 810740295393411100) (lf 3557187605) (lf 3557187605)) (node (lf 14027448465) (lf 1071972719321268238) (lf 14027448465) (lf 14027448465)) (node (lf 17114800375) (lf 7231889370199221420052) (lf 17114800375) (lf 17114800375))) (node (node (lf 105014031999119) (lf 1135014321366990912) (lf 105014031999119) (lf 105014031999119)) (node (lf 94300641436780481642561560) (lf 6862945487022662680606) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1007643) (lf 7674476113383164837896) (lf 1007643) (lf 1007643)) (node (lf 141304358985919) (lf 9445804912619148918820) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2617319431) (lf 3227955) (lf 855780690384846896) (lf 2617319431)) (node (lf 128104447385737) (lf 864793392700719162) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200551768223) (lf 9372062974519473537064) (lf 140200551768223) (lf 140200551768223)) (node (lf 8121032745) (lf 6125057699778824273932) (lf 8121032745) (lf 8121032745))) (node (node (lf 87420906365063) (lf 3539321) (lf 8781713142954398154832) (lf 87420906365063)) (node (lf 131404458745999) (lf 9297942723055982067736) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595131529) (lf 9298276008120105762874) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315529777) (lf 8560226075896518934540) (lf 7315529777) (lf 7315529777))) (node (node (lf 954862087250813060) (lf 864780749256523806) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134152566751380) (lf 1116988373152940060) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762089264516544363790356) (lf 116009617260582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955258445950812216) (lf 9445831925420820168724) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351843) (lf 756688309945958424) (lf 1351843) (lf 1351843)) (node (lf 1126004372998013082) (lf 9150395795362336374814) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17181638864) (lf 7231862342004387381256) (lf 17181638864) (lf 17181638864)) (node (lf 8658083905) (lf 1062940778772758566) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 9740205152082650513412) (lf 3178821) (lf 9445669811227397324848) (lf 9740205152082650513412)) (node (lf 1053937981793255562) (lf 1144024266179592264) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12953567408) (lf 9371810776238875213870) (lf 12953567408) (lf 12953567408)) (node (lf 7449976939) (lf 7010510422517748121612) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842271574581174406) (lf 10939924508) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 106114751783057) (lf 7822257240352062128152) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906513099) (lf 9372081002112122585152) (lf 15906513099) (lf 15906513099)) (node (lf 9224480056519836713138) (lf 8781388847497343172622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 878307492130979886) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1116992771199516700) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777863) (lf 950373882396278832) (lf 1777863) (lf 1777863)) (node (lf 8523833403) (lf 9445498667844487168036) (lf 8523833403) (lf 8523833403))) (node (node (lf 30239724216359) (lf 100065222246428) (lf 30239724216359) (lf 30239724216359)) (node (lf 532509) (lf 9371810767442782191646) (lf 532509) (lf 532509)) (node (lf 1925351) (lf 7674611221371986198536) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 9445795906519405789222) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 7010555475006696325162) (lf 155653)) (node (lf 88859811120682653817520134) (lf 116557896908828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8389042205) (lf 9298086841542593069086) (lf 8389042205) (lf 8389042205)) (node (lf 1925315) (lf 792708304966385672) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454791) (lf 3457353) (lf 9003074054247129382960) (lf 92918464454791)) (node (lf 2885984269) (lf 1117009265485086804) (lf 2885984269) (lf 2885984269)) (node (lf 565315) (lf 9298086850338686091310) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 8781397853597086302220) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 105564056191040) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446912512144) (lf 7600923333064909127704) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15906513093) (lf 9372081032898448162936) (lf 15906513093) (lf 15906513093)) (node (lf 68727329169461) (lf 7231889366900686536718) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759285257) (lf 927848737702264884) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107986125593821334) (lf 927843783054671900) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728663) (lf 116011630624824) (lf 1728663) (lf 1728663)) (node (lf 17114816755) (lf 8560081973902582349860) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1597579) (lf 3326229) (lf 1062942977796014122) (lf 1597579)) (node (lf 26940786663461) (lf 819747500822282280) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576082975) (lf 7379508369780556333096) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 1062977062656868408) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 1116976278524887064) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302198343) (lf 9371810779537410097204) (lf 5302198343) (lf 5302198343)) (node (lf 8523735119) (lf 7010555458514021908492) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 927848735823216664) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 783713199668314140) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405666967695) (lf 950356287794053132) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298276040563618382004) (lf 8781713106670514438158) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12550627467) (lf 1116999922454822970) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 954876376337989660) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777865) (lf 1153051261139943532) (lf 1777865) (lf 1777865)) (node (lf 140754468946164) (lf 8707745998485074772004) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 8781587021274110623786) (lf 11074084997)) (node (lf 31339370061833) (lf 1135002773273673774) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200686117039) (lf 9298023796645367906344) (lf 140200686117039) (lf 140200686117039)) (node (lf 15638257863) (lf 7010402336126691033100) (lf 15638257863) (lf 15638257863))) (node (node (lf 1206980094170578948) (lf 3178869) (lf 9003083069142965534782) (lf 1206980094170578948)) (node (lf 131403519221927) (lf 7600815246673852039192) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729259970569) (lf 9298276005921082507318) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976937) (lf 7231979437793722482700) (lf 7449976937) (lf 7449976937))) (node (node (lf 117108257235091) (lf 113262784528412) (lf 117108257235091) (lf 117108257235091)) (node (lf 7852204085) (lf 927833887449874460) (lf 7852204085) (lf 7852204085)) (node (lf 1712273) (lf 1062965520469164052) (lf 1712273) (lf 1712273)) (node (lf 17114783975) (lf 8707655917696434176020) (lf 17114783975) (lf 17114783975))) (node (node (lf 855771350710796430) (lf 1144024269602144328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576115755) (lf 9297915704756752678942) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056395) (lf 6272532570977943535624) (lf 2056395) (lf 2056395)) (node (lf 1153061709118619886) (lf 7674611237864660615206) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 1071953475719856176) (lf 13355786375)) (node (lf 1044928033423917192) (lf 1144016569598197818) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9371806279240076607646) (lf 7084369475098456277038) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136904835915945) (lf 7010501415318493364236) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113811198713999) (lf 3416479) (lf 9445804950002544263272) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 9150395792063801491480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7969930299079227113608) (lf 9298059838636526469184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13577380159482921549872) (lf 9003056020057410568204) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 3691175943) (lf 1116999920575774750) (lf 3691175943) (lf 3691175943)) (node (lf 34638441930803) (lf 864790088797028380) (lf 34638441930803) (lf 34638441930803)) (node (lf 1098997070630109380) (lf 116009885696042) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641238745) (lf 8560036937906308562980) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274414891845003001860) (lf 864774701003046936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362559517) (lf 9297978755151535980574) (lf 4362559517) (lf 4362559517)) (node (lf 843877) (lf 6272640657369000624136) (lf 843877) (lf 843877)) (node (lf 141304359002361) (lf 8560172046994641551398) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 8707655929791062081578) (lf 155659)) (node (lf 127005338443943) (lf 756691608480841758) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244535) (lf 9371900839435329765406) (lf 35738356244535) (lf 35738356244535)) (node (lf 8929278100447367282850) (lf 8707655911099364409352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111943) (lf 3457359) (lf 8707718984583891894322) (lf 110512261111943)) (node (lf 401445) (lf 1144050654458658936) (lf 401445) (lf 401445)) (node (lf 1613893) (lf 7379517383576880857140) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 6567806579146423091212) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697043081) (lf 136352529252472) (lf 114908697043081) (lf 114908697043081)) (node (lf 63225878470707) (lf 9371810764144247308312) (lf 63225878470707) (lf 63225878470707)) (node (lf 129756332376260) (lf 116007603994632) (lf 129756332376260) (lf 129756332376260)) (node (lf 112434676557187076642734132) (lf 9002776797980024717326) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 84122707067016) (lf 837769597188259894) (lf 84122707067016) (lf 84122707067016)) (node (lf 31339772813337) (lf 1144016568389681180) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108004269683425430) (lf 130856044576824) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16846250171) (lf 9445525689442251440164) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3522841) (lf 7231979454286396899370) (lf 1089541)) (node (lf 31339370061863) (lf 927833891879370792) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216672815) (lf 9371756729744811786280) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676933) (lf 9445669789237164769288) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3178857) (lf 1153055653616320568) (lf 1006739467)) (node (lf 34637770711055) (lf 7379409281792660979736) (lf 34637770711055) (lf 34637770711055)) (node (lf 15503843527) (lf 7084387493895012302902) (lf 15503843527) (lf 15503843527)) (node (lf 140203773485263) (lf 8707655913298387664908) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 1144021517937393688) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 900806791724777500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416656526) (lf 950367282910494732) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023543) (lf 6567779561946705330196) (lf 2023543) (lf 2023543))) (node (node (lf 237581) (lf 900827140743299136) (lf 237581) (lf 237581)) (node (lf 66524816023577) (lf 1117009263874179100) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270233) (lf 6051162634893771505672) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 8707908128071660404772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 9003056036550084984874) (lf 13221601413)) (node (lf 97318121824421) (lf 1116991673299042356) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866551) (lf 9298059825442386935848) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040911015) (lf 6272559594774731063308) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3252619) (lf 8781713136357328388164) (lf 1171471)) (node (lf 105015105904807) (lf 9371702677753190219800) (lf 105015105904807) (lf 105015105904807)) (node (lf 99135754527527676485861384) (lf 7822284280641524072506) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8657952873) (lf 8781505939988143390732) (lf 8657952873) (lf 8657952873))) (node (node (lf 117110136316053) (lf 136352529055772) (lf 117110136316053) (lf 117110136316053)) (node (lf 7852171285) (lf 810743593928343580) (lf 7852171285) (lf 7852171285)) (node (lf 1745107) (lf 950356289404665892) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 1098959680723943444) (lf 2039929) (lf 2039929))) (node (node (lf 4362313753) (lf 1144027568137027662) (lf 4362313753) (lf 4362313753)) (node (lf 105015911211163) (lf 7084333437505344225310) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369941) (lf 6493920521460625080328) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678910) (lf 9445498668943998795814) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208417415) (lf 3309881) (lf 7674728336952530599984) (lf 11208417415)) (node (lf 3959808043) (lf 1116998270368809024) (lf 3959808043) (lf 3959808043)) (node (lf 4362592313) (lf 7084387489496965791790) (lf 4362592313) (lf 4362592313)) (node (lf 136904835670185) (lf 8707601870102859120652) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938911367) (lf 3383707) (lf 9445831974898843418734) (lf 96217938911367)) (node (lf 3288719401) (lf 7600878297068635340824) (lf 3288719401) (lf 3288719401)) (node (lf 8560262142083443753096) (lf 9298086860234290741312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990771) (lf 9445795892225754628108) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 878304193193394216) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 1116991671687872540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 1044928579018317866) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1121531563521933528) (lf 6567806592340562624548) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 125906229436549) (lf 1116976280136253464) (lf 125906229436549) (lf 125906229436549)) (node (lf 8389091381) (lf 9297996769550045495326) (lf 8389091381) (lf 8389091381)) (node (lf 942147) (lf 8560036922513145774088) (lf 942147) (lf 942147)) (node (lf 17249067201) (lf 9002947947960004640806) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 801734195918815274) (lf 1204357)) (node (lf 100617059360903) (lf 837756401773658142) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356211743) (lf 6715398561528040243240) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258149) (lf 1044909887320424456) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111941) (lf 3473749) (lf 1153025966801928248) (lf 110512261111941)) (node (lf 303117) (lf 783709901133414424) (lf 303117) (lf 303117)) (node (lf 11953940565910645915652) (lf 9371765743541136310324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 7674611223571009454092) (lf 1941613) (lf 1941613))) (node (node (lf 936828446616682632) (lf 878288798956634136) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031319405306755432466) (lf 9298086838244058185752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 129756332327052) (lf 1044951121154342920) (lf 129756332327052) (lf 129756332327052)) (node (lf 139104933028021) (lf 1062927584633225230) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118757524684936) (lf 954870335600754742) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524816023607) (lf 1116998268757737500) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 1071972722542493758) (lf 5973385241) (lf 5973385241)) (node (lf 8658067565) (lf 1044925280483213348) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 8781505956480817807402) (lf 4630585349)) (node (lf 57728185999399) (lf 1144006673993547816) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405495) (lf 7379535391378320605224) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369543845) (lf 9003074032256896827400) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3342697) (lf 8560226103384309628990) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 9297870665461944008728) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 855760899175546892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46730922074117) (lf 100066497314844) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339638579221) (lf 1134993975837704220) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465225) (lf 1098994316951322636) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 6494019607249497178132) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572064459407374) (lf 1116998271643877440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94300641436780481776877592) (lf 1144050653250650140) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 680011) (lf 630578718380752904) (lf 680011) (lf 680011)) (node (lf 115457138711704186097745982) (lf 8781713118765142343716) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 9445795908718429044778) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 954863186225037366) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015642808479) (lf 9371873823335123632168) (lf 105015642808479) (lf 105015642808479)) (node (lf 1908841) (lf 8707529812508821061644) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 3449251) (lf 8781695128555888640080) (lf 87420906365067)) (node (lf 131404458746027) (lf 7600842268271616311320) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107132035269) (lf 9298059835337991585850) (lf 128107132035269) (lf 128107132035269)) (node (lf 8657936489) (lf 8781532961585907662860) (lf 8657936489) (lf 8657936489))) (node (node (lf 954862087250813074) (lf 139646432993308) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322458773) (lf 900815587817930780) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1071972720797663268) (lf 1744981) (lf 1744981)) (node (lf 70926621024313) (lf 9445777882225291624468) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 319523) (lf 1144052856904466556) (lf 319523) (lf 319523)) (node (lf 855786745484361882) (lf 6862999530218191224862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1040479) (lf 6272631650169745866760) (lf 1040479) (lf 1040479)) (node (lf 70927023841345) (lf 8707664934791293583398) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 40133852209157) (lf 3244351) (lf 8560226095687728234544) (lf 40133852209157)) (node (lf 129205167022219) (lf 954873081829687368) (lf 129205167022219) (lf 129205167022219)) (node (lf 1056833) (lf 7822284274044454305838) (lf 1056833) (lf 1056833)) (node (lf 1117020816129196200) (lf 6272640659568023879692) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7600770206283894702214) (lf 3506559) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477609) (lf 9371765728147973521432) (lf 4362477609) (lf 4362477609)) (node (lf 1925323) (lf 9371900858127027437632) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 6272631653468280750094) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 810743601377476654) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 864791188308672540) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 1098994318964588586) (lf 974919) (lf 974919)) (node (lf 8523849851) (lf 8560054952304818077732) (lf 8523849851) (lf 8523849851))) (node (node (lf 8412526037914533249156) (lf 92368640737308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 532533) (lf 7822284265248361283614) (lf 532533) (lf 532533)) (node (lf 1990885) (lf 765686707202113544) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 9445777892120896274470) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 855777391849963562) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1116979578671136798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956063) (lf 9297942731852075089960) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852564549) (lf 8707718961494147710984) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261243017) (lf 3424599) (lf 1153029265336860728) (lf 110512261243017)) (node (lf 26941189316623) (lf 864774695634042904) (lf 26941189316623) (lf 26941189316623)) (node (lf 15369674949) (lf 7600923348458071916596) (lf 15369674949) (lf 15369674949)) (node (lf 138554371817700) (lf 9002776796880513089548) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936845489248239752) (lf 864780748853870616) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 102816485367955) (lf 9298275989428408090648) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929465414) (lf 950340894631034892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664330421) (lf 8707800029585975410702) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579283) (lf 878307492936286266) (lf 10671579283) (lf 10671579283)) (node (lf 35737953542185) (lf 954873077803057180) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777877) (lf 1099005866588143720) (lf 1777877) (lf 1777877)) (node (lf 141304224768237) (lf 7674701308757696561188) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 9002893906963499352106) (lf 4630683653)) (node (lf 57727649128485) (lf 864786795630952494) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691372719) (lf 7379562412976084877352) (lf 106115691372719) (lf 106115691372719)) (node (lf 7047274535) (lf 6051171644292049518604) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3441009) (lf 8707908142365311565886) (lf 11476885643)) (node (lf 97318524510351) (lf 6715371531134182948888) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874311) (lf 9298023804341949300790) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144045712696983726) (lf 1062926485121597452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840614172431630340) (lf 105564055535644) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7852171315) (lf 819747494782369820) (lf 7852171315) (lf 7852171315)) (node (lf 14027448521) (lf 950349691261059092) (lf 14027448521) (lf 14027448521)) (node (lf 16712130791) (lf 8707628896098669903892) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421510402190) (lf 1144021520621748288) (lf 87421510402190) (lf 87421510402190)) (node (lf 1531963) (lf 7084306415907579953182) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 8559919828922833928200) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953199) (lf 9445831934216913190948) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617368583) (lf 3277107) (lf 882802288551723056) (lf 2617368583)) (node (lf 128104984289417) (lf 900822189719748666) (lf 128104984289417) (lf 128104984289417)) (node (lf 9371810785588751548590) (lf 9372080988917983051816) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7047028777) (lf 6272631652368769122316) (lf 7047028777) (lf 7047028777))) (node (node (lf 96216999387271) (lf 3187075) (lf 8781713156148537688168) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 6715425574329711493144) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668971721) (lf 9372080998813587701818) (lf 128107668971721) (lf 128107668971721)) (node (lf 8657903697) (lf 8707800028486463782924) (lf 8657903697) (lf 8657903697))) (node (node (lf 1237015) (lf 878307491057238046) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 1135002771930857500) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632852) (lf 1044951123167608870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643491687329514818043960) (lf 6272640672762163413028) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1368227) (lf 783709907710230552) (lf 1368227) (lf 1368227)) (node (lf 1126002723126591642) (lf 9297969747952281223198) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1769680) (lf 7674584199774221926408) (lf 1769680) (lf 1769680)) (node (lf 8658067577) (lf 8560145025396877279270) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 8707908134668730171440) (lf 79791760605869319544422404)) (node (lf 1053944578863022218) (lf 954876380364570702) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 140750441922736) (lf 9150485876150976970798) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315742763) (lf 7231871351402665394188) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842271574514024582) (lf 13087408156) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751733905) (lf 9150422813661565763608) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027415693) (lf 9298113886230101524552) (lf 14027415693) (lf 14027415693)) (node (lf 2007157) (lf 6272640660667535507470) (lf 2007157) (lf 2007157))) (node (node (lf 1677910025) (lf 1135014320159031342) (lf 1677910025) (lf 1677910025)) (node (lf 135802505322663) (lf 1135007169977434140) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 1062965522348212272) (lf 2023641) (lf 2023641)) (node (lf 17114833147) (lf 792723698129174564) (lf 17114833147) (lf 17114833147))) (node (node (lf 30239724199943) (lf 102264245534748) (lf 30239724199943) (lf 30239724199943)) (node (lf 1024065) (lf 7822320294045380313118) (lf 1024065) (lf 1024065)) (node (lf 1990887) (lf 8560054936911655288840) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 9003083055948826001446) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 7231916403891613597738) (lf 286725)) (node (lf 88859811120685952352403462) (lf 136349106503708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1024029) (lf 9371873817837565493278) (lf 1024029) (lf 1024029)) (node (lf 1925283) (lf 7231916385199915925512) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3490121) (lf 9003083061446384140336) (lf 110510650499207)) (node (lf 352269) (lf 1135023663994601556) (lf 352269) (lf 352269)) (node (lf 1614019) (lf 9298276001523035996206) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 9002758782482003574796) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 107215269789760) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995911824) (lf 7822284261949826400280) (lf 105564995911824) (lf 105564995911824)) (node (lf 14027366541) (lf 950340894362599432) (lf 14027366541) (lf 14027366541)) (node (lf 112434676557187077582389300) (lf 8560054940210190172174) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3825410057) (lf 1116991674574110772) (lf 3825410057) (lf 3825410057)) (node (lf 1107989974220062870) (lf 954865381221548060) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023623) (lf 127550328823864) (lf 2023623) (lf 2023623)) (node (lf 17114816747) (lf 8707655926492527198244) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1335443) (lf 3375385) (lf 1071950177184972842) (lf 1335443)) (node (lf 31338833174565) (lf 837761899331797032) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216705583) (lf 7822230227550390878248) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241477) (lf 8707800026287440527368) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793767399558) (lf 3514795) (lf 1071984262045827128) (lf 7379454317793767399558)) (node (lf 61026049810471) (lf 1134990677302804504) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893181639) (lf 9150485879449511854132) (lf 13893181639) (lf 13893181639)) (node (lf 8523735087) (lf 7231916387398939181068) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 954870333587488792) (lf 10403111059) (lf 10403111059)) (node (lf 8929061901273753084066) (lf 810734797835190300) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405532684431) (lf 950357387305697292) (lf 131405532684431) (lf 131405532684431)) (node (lf 9150688575524852891828) (lf 9445804900524521013262) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 837756402512576650) (lf 1135014320964337722) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524279119897) (lf 1117005965339246620) (lf 66524279119897) (lf 66524279119897)) (node (lf 2040025) (lf 1153052355081388115) (lf 2040025) (lf 2040025)) (node (lf 140754468946156) (lf 8560226089090658467876) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 9445669807928862441514) (lf 13221568645)) (node (lf 57728186064937) (lf 1144009972528431150) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200686117023) (lf 9371810772940340330536) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257831) (lf 8559928838321111941132) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731940491) (lf 3195253) (lf 9445831948510564352062) (lf 9731940491)) (node (lf 105015240155279) (lf 7822176175558769311768) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729796874249) (lf 9372080996614564446262) (lf 57729796874249) (lf 57729796874249)) (node (lf 8657952877) (lf 7674701295563557027852) (lf 8657952877) (lf 8657952877))) (node (node (lf 117110136283283) (lf 116559171977244) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864341) (lf 1116985074618007580) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027399313) (lf 1098994317488193556) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 801722101290909716) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080612377) (lf 954876383787122766) (lf 2080612377) (lf 2080612377)) (node (lf 105015911276715) (lf 9371702681051725103134) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 7674485120582419595272) (lf 1663131) (lf 1663131)) (node (lf 1153061709118619838) (lf 8560054953404329705510) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 10134610055) (lf 3178809) (lf 1098975073886732336) (lf 10134610055)) (node (lf 1044931881915957384) (lf 900825488254632000) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1581121) (lf 7379517380278345973806) (lf 1581121) (lf 1581121)) (node (lf 128108608430249) (lf 7231862344203410636812) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938911371) (lf 3441021) (lf 9445831971600308535400) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 9297969744653746339864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 9371846814931498893376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13577380159482921353264) (lf 9445777877827245113356) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 10268893331) (lf 1135014319085289502) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 900818886352863260) (lf 31339772796967) (lf 31339772796967)) (node (lf 972894631594852500) (lf 950363986388828202) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445854497302812360920) (lf 8707610890496253411364) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 99517145063557) (lf 900803498022076440) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389140539) (lf 9371765731446508404766) (lf 8389140539) (lf 8389140539)) (node (lf 876647) (lf 6494001586253917896712) (lf 876647) (lf 876647)) (node (lf 17249067261) (lf 8707745999584586399782) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 8781442906086034505770) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 783713206245113886) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356244511) (lf 9298275992726942973982) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 9445525674049088651272) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 3490127) (lf 8781505960878864318514) (lf 84122371432581)) (node (lf 401421) (lf 1144052853481914492) (lf 401421) (lf 401421)) (node (lf 55531042054213) (lf 7600878312461798129716) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846250155) (lf 765688906225369100) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844559501) (lf 138551552508028) (lf 114910844559501) (lf 114910844559501)) (node (lf 92484965266054652776169490) (lf 7822320290746845429784) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114362766885004) (lf 950363984107126792) (lf 114362766885004) (lf 114362766885004)) (node (lf 136905641320629) (lf 7231916388498450808846) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 972861642219094152) (lf 878304194132918326) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279136309) (lf 900825483422728220) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 134154579509304) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501134010) (lf 801730897383931940) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 872488965) (lf 3359007) (lf 7674701312056231444522) (lf 872488965)) (node (lf 26940786663433) (lf 954855489643642920) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216672799) (lf 7084369471799921393704) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676901) (lf 8707908112678497615880) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3211625) (lf 7674728344649111994430) (lf 2885804043)) (node (lf 61027123585063) (lf 7600770210677578252312) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893165191) (lf 9150422830154240180278) (lf 13893165191) (lf 13893165191)) (node (lf 140203773485231) (lf 8781442889593360089100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46730922074131) (lf 107212987154460) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482805) (lf 927828389891653660) (lf 1482805) (lf 1482805)) (node (lf 1071971074416623758) (lf 1044951121422778380) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121147507) (lf 738671706507608084) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946329101) (lf 927847081589628992) (lf 1946329101) (lf 1946329101)) (node (lf 66524279021593) (lf 1135023662652096540) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711884953) (lf 6124949611188743929864) (lf 16711884953) (lf 16711884953)) (node (lf 70927023726655) (lf 8781695104366632828964) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 9445777894319919530026) (lf 11074183301)) (node (lf 92919941079177) (lf 1135006071808557108) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911243935) (lf 9371846801737359360040) (lf 105015911243935) (lf 105015911243935)) (node (lf 16577781927) (lf 6493920523659648335884) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3375481) (lf 9003074065242245660740) (lf 25840603750411)) (node (lf 96218744414351) (lf 6641611576436974796824) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147973) (lf 9150449853951027707962) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944145) (lf 9002866868873060663308) (lf 7449944145) (lf 7449944145))) (node (node (lf 117110136283269) (lf 138549404860444) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 819750793317302300) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 950363985986175012) (lf 1728707) (lf 1728707)) (node (lf 70926621122665) (lf 1153002877057695764) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1297071879068287000) (lf 1135023667417153620) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 138001528610987) (lf 7379481342685233922078) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 7674512142180183867400) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 792724797640802342) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3326265) (lf 8560172052492199690288) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 1135012668878323776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4362543153) (lf 9297996778346138517550) (lf 4362543153) (lf 4362543153)) (node (lf 1117020816129425608) (lf 8781388846397831544844) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477615) (lf 7822239225953552613400) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 9371873836529263165504) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 9445831921022773657612) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546515) (lf 864783498371137576) (lf 10671546515) (lf 10671546515)) (node (lf 93696104703966975552176150) (lf 1135006070465789980) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778329) (lf 1044951123436044330) (lf 778329) (lf 778329)) (node (lf 1153058410315186392) (lf 765702100364902436) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 810740302977712260) (lf 1134990678645768216) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 483357) (lf 9371783745845017919518) (lf 483357) (lf 483357)) (node (lf 106994141370981130044981282) (lf 8707610875103090622472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 8707908129171172032550) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 7010564482205951082538) (lf 1335429)) (node (lf 127005875364007) (lf 864777999537930270) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956087) (lf 6862972514117985091624) (lf 69823350956087) (lf 69823350956087)) (node (lf 7852630117) (lf 1062924286098341896) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001391241) (lf 3490133) (lf 936856480001851448) (lf 92919001391241)) (node (lf 892965) (lf 810731499300290584) (lf 892965) (lf 892965)) (node (lf 14295834821) (lf 7084387492795500675124) (lf 14295834821) (lf 14295834821)) (node (lf 1024109) (lf 8560054939110678544396) (lf 1024109) (lf 1024109))) (node (node (lf 7674638247921714299016) (lf 878301993096364056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816619602099) (lf 9150539907251877609496) (lf 102816619602099) (lf 102816619602099)) (node (lf 1695823) (lf 1062965519663857672) (lf 1695823) (lf 1695823)) (node (lf 136905641205941) (lf 8781505941087655018510) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118757524668552) (lf 1135014320695902262) (lf 118757524668552) (lf 118757524668552)) (node (lf 31339772715033) (lf 1135012667535654940) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901705) (lf 1062965523690389572) (lf 8120901705) (lf 8120901705)) (node (lf 8389566573) (lf 1062939679261130788) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1409392645) (lf 3211553) (lf 9002866885365735079978) (lf 1409392645)) (node (lf 57727112241161) (lf 810743600102408238) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691405487) (lf 9150422822457658785832) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003074085041038983332) (lf 9445795890026731372552) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3285391) (lf 8707800055974254477374) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 9371657641756916432920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120453701) (lf 7600923349557583544374) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143362735) (lf 882782497342423052) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46732801155093) (lf 107214597963804) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864371) (lf 1144001175226662940) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448521) (lf 950340894765252622) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 6567806583544469602324) (lf 8523800631) (lf 8523800631))) (node (node (lf 87421577519247) (lf 1116999922857476160) (lf 87421577519247) (lf 87421577519247)) (node (lf 94300641405253634983526424) (lf 1144052852273938460) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1007699) (lf 7010393326728413020168) (lf 1007699) (lf 1007699)) (node (lf 115457138711701987074490430) (lf 9003074047650059616292) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1105927) (lf 3162419) (lf 9445831937515448074282) (lf 1105927)) (node (lf 97318121808009) (lf 1116992772810670134) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551833775) (lf 9150539916047970631720) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047274569) (lf 9002677717688710758412) (lf 7047274569) (lf 7047274569))) (node (node (lf 96216999387275) (lf 3473785) (lf 9003056057440805912656) (lf 96216999387275)) (node (lf 131403384971407) (lf 7822203197156533583896) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 9298086856935755857978) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315726417) (lf 9002893890470824935436) (lf 7315726417) (lf 7315726417))) (node (node (lf 7822230218758660702340) (lf 139651063988252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517749035156) (lf 927837185984806940) (lf 99517749035156) (lf 99517749035156)) (node (lf 64327135043605) (lf 1153037514090479652) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943320) (lf 9445795896623801139220) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 352291) (lf 83572547616792) (lf 352291) (lf 352291)) (node (lf 1126004372998078634) (lf 7084360459103108497438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778271) (lf 6493992579054663139336) (lf 778271) (lf 778271)) (node (lf 8658083961) (lf 936839987327336486) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 40134926082057) (lf 3277119) (lf 8707800048277673082928) (lf 40134926082057)) (node (lf 837765199679471754) (lf 1117002668415320136) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 4362543153) (lf 9150449847353957941294) (lf 4362543153) (lf 4362543153)) (node (lf 1117020815994978472) (lf 6494001588452941152268) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7600842263877932630150) (lf 89620399390744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106114751783081) (lf 7084387477402337886232) (lf 106114751783081) (lf 106114751783081)) (node (lf 1663115) (lf 9298276011418640646208) (lf 1663115) (lf 1663115)) (node (lf 16577880243) (lf 7674584203072756809742) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 878304193596047406) (lf 12282159239) (lf 12282159239)) (node (lf 135802505322675) (lf 900819985864507420) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038938879508502) (lf 1153037514493132842) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389615731) (lf 8707628904894762926116) (lf 8389615731) (lf 8389615731))) (node (node (lf 1026919682161262724) (lf 95667175669788) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362510365) (lf 9150449838557864919070) (lf 4362510365) (lf 4362510365)) (node (lf 1876163) (lf 7010528434717234380808) (lf 1876163) (lf 1876163)) (node (lf 1157564759124410560) (lf 8781713119864653971494) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 882798990016839722) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1134993977180651550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148527) (lf 9371729708147047514152) (lf 34638576148527) (lf 34638576148527)) (node (lf 7852564517) (lf 7674728314962298044424) (lf 7852564517) (lf 7852564517))) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 1044949469739221048) (lf 6198790635083801870468)) (node (lf 61026184060967) (lf 900803493189877784) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295801989) (lf 7822284277342989189172) (lf 14295801989) (lf 14295801989)) (node (lf 1957999) (lf 9445498654650347634700) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 864774695835664408) (lf 3422724115) (lf 3422724115)) (node (lf 133603213615283) (lf 9372062965723380514840) (lf 133603213615283) (lf 133603213615283)) (node (lf 100948774286038799349235726) (lf 950349690724188172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134705544077493) (lf 8781587005880947834894) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671579275) (lf 900827140340645946) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542169) (lf 1117002666804314140) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368585) (lf 1153049056546455635) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245805) (lf 8707718976887310499876) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 9445615764733333897258) (lf 4630814725)) (node (lf 31338833158153) (lf 900815592649981998) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691372703) (lf 7600923341861002149928) (lf 106115691372703) (lf 106115691372703)) (node (lf 7449927719) (lf 6124958620587021942796) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3457393) (lf 8781695118660283990078) (lf 13624500363)) (node (lf 131403519221931) (lf 6862945483724127797272) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259986953) (lf 9371810780636921724982) (lf 57729259986953) (lf 57729259986953)) (node (lf 1076488969238724782) (lf 1071933684510556172) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83418980840616371454885892) (lf 107215269134364) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64324987412501) (lf 837761893560287260) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 950352989795991572) (lf 14027448465) (lf 14027448465)) (node (lf 16712130743) (lf 9002776801278559600660) (lf 16712130743) (lf 16712130743))) (node (node (lf 104464276209814) (lf 927851487487967304) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228341811) (lf 7379454321087469649950) (lf 4228341811) (lf 4228341811)) (node (lf 1728715) (lf 8707493781512778776584) (lf 1728715) (lf 1728715)) (node (lf 141304358953151) (lf 6567806593440074252326) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 9597689991) (lf 3309875) (lf 936845484885475376) (lf 9597689991)) (node (lf 792726454291169416) (lf 954865385248292922) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9371810785588751548574) (lf 7084360467899201519662) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 66527500509225) (lf 6493992581253686394892) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113809185431687) (lf 3219847) (lf 9003074085033454960744) (lf 113809185431687)) (node (lf 8781505959783715651750) (lf 6862999526919656341528) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311039013001) (lf 7600959383852160712768) (lf 119311039013001) (lf 119311039013001)) (node (lf 8657903665) (lf 8781587004781436207116) (lf 8657903665) (lf 8657903665))) (node (node (lf 2080579607) (lf 900827138461597726) (lf 2080579607) (lf 2080579607)) (node (lf 1098977826827436180) (lf 1144009971319816220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974708232082422267924) (lf 1071972720931880998) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 113643749955258445145505848) (lf 6494001601647080685604) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1400995) (lf 810731505474502680) (lf 1400995) (lf 1400995)) (node (lf 9224227823600260169882) (lf 6863008537417445982238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2097368) (lf 8560027915313891016712) (lf 2097368) (lf 2097368)) (node (lf 70926889590849) (lf 8707718977986822127654) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9740205152083657170950) (lf 3260741) (lf 8781695110963702595632) (lf 9740205152083657170950)) (node (lf 8633913991695749628042) (lf 1117005966950203470) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 17181450430) (lf 9298059828740921819182) (lf 17181450430) (lf 17181450430)) (node (lf 7449960491) (lf 7674593209172499939340) (lf 7449960491) (lf 7449960491))) (node (node (lf 79724190736521) (lf 107212988088350) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995961000) (lf 9297996766251510611992) (lf 105564995961000) (lf 105564995961000)) (node (lf 15906463941) (lf 9298276015816687157320) (lf 15906463941) (lf 15906463941)) (node (lf 68727597867093) (lf 8707610878401625505806) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3825410071) (lf 837768497676632116) (lf 3825410071) (lf 3825410071)) (node (lf 855784546461073558) (lf 1144014369366392860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777815) (lf 1098994319367241776) (lf 1777815) (lf 1777815)) (node (lf 16980599027) (lf 7010555471708161441828) (lf 16980599027) (lf 16980599027))) (node (node (lf 88858040197222780681601030) (lf 105562780467228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8389140509) (lf 9150485867354883948574) (lf 8389140509) (lf 8389140509)) (node (lf 1892547) (lf 8707628889501600137224) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 9445804913718660546598) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 7674638261661448142890) (lf 90119)) (node (lf 100617059377319) (lf 138548129792028) (lf 100617059377319) (lf 100617059377319)) (node (lf 11658900736126495391772) (lf 9150539910550412492830) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 1990851) (lf 7674638242969750470664) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325703) (lf 3359055) (lf 1062947375842525234) (lf 92919001325703)) (node (lf 892971) (lf 1144030863249358932) (lf 892971) (lf 892971)) (node (lf 1630403) (lf 9372080992216517935150) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 9445480640251838119948) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559503) (lf 113262785069134) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 9150449835259330035736) (lf 1466419) (lf 1466419)) (node (lf 15906513037) (lf 950350789967396872) (lf 15906513037) (lf 15906513037)) (node (lf 112434528969722038816768052) (lf 8707628892800135020558) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 84628054252196339615170568) (lf 1135006073083625524) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653868811560468630) (lf 1116994970222805020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 127557509644344) (lf 1630359) (lf 1630359)) (node (lf 17114816699) (lf 8781442902787499622436) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597587) (lf 3424537) (lf 1098971775351849002) (lf 1597587)) (node (lf 22542605918217) (lf 864783497096069160) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705567) (lf 9150395800859894513704) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241445) (lf 8781587002582412951560) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793767399556) (lf 3162467) (lf 1153049056546455608) (lf 7379454317793767399556)) (node (lf 61027123585067) (lf 1143997876691763224) (lf 61027123585067) (lf 61027123585067)) (node (lf 15503794375) (lf 9298276004821570879540) (lf 15503794375) (lf 15503794375)) (node (lf 7449731119) (lf 7674638245168773726220) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 1116999920173121560) (lf 12013756563) (lf 12013756563)) (node (lf 8929043885775664726162) (lf 819741997224149020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071971074416656582) (lf 116007872430092) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298262528114529304756) (lf 6272631656766815633428) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1946329101) (lf 1144021520219095098) (lf 1946329101) (lf 1946329101)) (node (lf 35737953443865) (lf 1135020364117164060) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777817) (lf 5239505895649074839560) (lf 1777817) (lf 1777817)) (node (lf 139105000128748) (lf 8707800041680603316260) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 8707908131370195288106) (lf 10000375941)) (node (lf 57727649128457) (lf 864790094165835828) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309487) (lf 7600959370658021179432) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577847527) (lf 8707502790911056789516) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731940485) (lf 3277173) (lf 8707800059272789360708) (lf 9731940485)) (node (lf 131404458762415) (lf 9150341748868272947224) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135754527527676485877828) (lf 7379562422871689527354) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976913) (lf 8560145011103226118156) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516071190661) (lf 116561319460892) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557072917) (lf 1134999473395925020) (lf 3557072917) (lf 3557072917)) (node (lf 696403) (lf 1153037513016737812) (lf 696403) (lf 696403)) (node (lf 16577781943) (lf 9002812830075578630164) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362330141) (lf 1117005970372755534) (lf 4362330141) (lf 4362330141)) (node (lf 105015911276699) (lf 6641611579735509680158) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056347) (lf 8707502788712033533960) (lf 2056347) (lf 2056347)) (node (lf 1153061709118554302) (lf 8707628905994274553894) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 1153018270220484656) (lf 11208351879)) (node (lf 1044931881915941000) (lf 927847086018904128) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 4362592313) (lf 9150404811357684154414) (lf 4362592313) (lf 4362592313)) (node (lf 136904835899561) (lf 7674584201973245181964) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124955787) (lf 3506557) (lf 9003083094431732973676) (lf 113810124955787)) (node (lf 1450033) (lf 7084369463003828371480) (lf 1450033) (lf 1450033)) (node (lf 8560262138234951729288) (lf 7822347334334842257472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13577380159482652917808) (lf 8781713105571002810380) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10671562903) (lf 1144021518340046878) (lf 10671562903) (lf 10671562903)) (node (lf 34638441930791) (lf 927840484519739420) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070630109332) (lf 950367284923760682) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153058410315284712) (lf 8781397866791225835556) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 125906229469349) (lf 927825095786348568) (lf 125906229469349) (lf 125906229469349)) (node (lf 483381) (lf 7084387480700872769566) (lf 483381) (lf 483381)) (node (lf 942183) (lf 747672308692598792) (lf 942183) (lf 942183)) (node (lf 141304359002305) (lf 8560226090190170095654) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 9002803834970951778346) (lf 1106053)) (node (lf 127005875314855) (lf 810734804009386014) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956091) (lf 9372080983420424912926) (lf 69823350956091) (lf 69823350956091)) (node (lf 7852597349) (lf 7674647250169005228040) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454789) (lf 3375445) (lf 1062953972912341048) (lf 92918464454789)) (node (lf 892977) (lf 711652306021744664) (lf 892977) (lf 892977)) (node (lf 11953940559313576148996) (lf 9150404814656219037748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772246187) (lf 7010528436916257636364) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559497) (lf 139651064135806) (lf 114910844559497) (lf 114910844559497)) (node (lf 92487031319406406334308386) (lf 9298059816646293913624) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 129756332376204) (lf 950367282642059272) (lf 129756332376204) (lf 129756332376204)) (node (lf 139104664576181) (lf 8707655914397899292686) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118757524684948) (lf 878307492667850806) (lf 118757524684948) (lf 118757524684948)) (node (lf 35737953558569) (lf 927847081589604380) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 1044939574134595646) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 9002812838871671652388) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 8560145027595900534826) (lf 1409359877)) (node (lf 57727649128487) (lf 1116985076229275688) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216607263) (lf 9150404808059149271080) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443547845) (lf 8781695088973470040072) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3260777) (lf 8707746012778725933118) (lf 9597722763)) (node (lf 61026049777679) (lf 7822131139562495524888) (lf 61026049777679) (lf 61026049777679)) (node (lf 15503777927) (lf 9297996782744185028662) (lf 15503777927) (lf 15503777927)) (node (lf 131407411798191) (lf 9002803818478277361676) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 29139004497941) (lf 92369915805724) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639475) (lf 954849988058529820) (lf 3825639475) (lf 3825639475)) (node (lf 1071970524325265550) (lf 1062965519932293132) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523817079) (lf 9002749779680795328532) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 927848738507571264) (lf 1302559) (lf 1302559)) (node (lf 94298575369917379513745432) (lf 1144030862041055260) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 778333) (lf 6272523563778688778248) (lf 778333) (lf 778333)) (node (lf 115457138711704186634747998) (lf 9003056033251550101540) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 8781713122063677227050) (lf 13221666949)) (node (lf 128104447402149) (lf 1144013271063314484) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866543) (lf 9150512894450206359592) (lf 140200551866543) (lf 140200551866543)) (node (lf 15503777959) (lf 666609714423037964) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 3408249) (lf 9445795923012080205892) (lf 43433863667727)) (node (lf 131403384971431) (lf 6862972505321892069400) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035271) (lf 9298023806540972556346) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944113) (lf 7674728317161321299980) (lf 7449944113) (lf 7449944113))) (node (node (lf 810731505810817156) (lf 138551552344092) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573477) (lf 837765192095219740) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 1044951123033391140) (lf 1990867) (lf 1990867)) (node (lf 70926621122617) (lf 8560226080294565445652) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 158333969612828) (lf 1144030866671910996) (lf 158333969612828) (lf 158333969612828)) (node (lf 102816351084699) (lf 7600842271570151194654) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369885) (lf 8707529810309797806088) (lf 8389369885) (lf 8389369885)) (node (lf 70927023841401) (lf 8560081975002093977638) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 7305658333200028598407) (lf 3178813) (lf 8707746005082144538672) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 1144019868133081152) (lf 102816082649227) (lf 102816082649227)) (node (lf 532537) (lf 7379562416274619760686) (lf 532537) (lf 532537)) (node (lf 1117020816129425576) (lf 9002749775282748817420) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 113811198828687) (lf 3441023) (lf 113811198828687) (lf 113811198828687)) (node (lf 401449) (lf 9150404799263056248856) (lf 401449) (lf 401449)) (node (lf 7181295691) (lf 9150539929242110165056) (lf 7181295691) (lf 7181295691)) (node (lf 16577896691) (lf 6272559595874242691086) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 878307491728326696) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 1144013269854748700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974937) (lf 1062965521945559082) (lf 974937) (lf 974937)) (node (lf 1153058410180968664) (lf 7010528450110397169700) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1026919682362613922) (lf 1143997877900525592) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1024059) (lf 7379562407478526738462) (lf 1024059) (lf 1024059)) (node (lf 1892581) (lf 6494019600652427411464) (lf 1892581) (lf 1892581)) (node (lf 141304224751809) (lf 8781695105466144456742) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 8707664936990316838954) (lf 1597573)) (node (lf 6715398561535624495238) (lf 900806796556959774) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356146207) (lf 7084333443002902364200) (lf 35738356146207) (lf 35738356146207)) (node (lf 7315693637) (lf 1152996279987929096) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 3539285) (lf 1044942872669356088) (lf 110511187435657)) (node (lf 892941) (lf 819738698689249304) (lf 892941) (lf 892941)) (node (lf 13490495621) (lf 9297996781644673400884) (lf 13490495621) (lf 13490495621)) (node (lf 16980484331) (lf 8707628891700623392780) (lf 16980484331) (lf 16980484331))) (node (node (lf 936845489248256140) (lf 878304192119652376) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 100617462112403) (lf 9298113859841822457880) (lf 100617462112403) (lf 100617462112403)) (node (lf 61028331806735) (lf 1098994316682887176) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641074869) (lf 7674728318260832927758) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 2080612379) (lf 1144021519950659638) (lf 2080612379) (lf 2080612379)) (node (lf 66524279136297) (lf 1144019866924613660) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973286937) (lf 1062977069569114216) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419804) (lf 1098968476816965668) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483134469) (lf 3277089) (lf 7674728333653995716650) (lf 2483134469)) (node (lf 31339370061861) (lf 819750799357165614) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691405471) (lf 9297996775047603634216) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 9445804897225986129928) (lf 1892455) (lf 1892455))) (node (node (lf 10403045515) (lf 3375473) (lf 8781587032269226901566) (lf 10403045515)) (node (lf 97318524510375) (lf 6420223625954293252120) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259987013) (lf 7822284278442500816950) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773255855) (lf 936825693676175372) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801187861) (lf 102265520603164) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 783718697226534940) (lf 3557187621) (lf 3557187621)) (node (lf 1712335) (lf 950352989393338382) (lf 1712335) (lf 1712335)) (node (lf 16712130803) (lf 765693304271880212) (lf 16712130803) (lf 16712130803))) (node (node (lf 105014032031887) (lf 1135012670153392192) (lf 105014032031887) (lf 105014032031887)) (node (lf 94300641436780481776779288) (lf 6420223629252828135454) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1007691) (lf 7231754255613330292744) (lf 1007691) (lf 1007691)) (node (lf 141304358985967) (lf 9445795905419894161444) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1006706695) (lf 3195187) (lf 8707664940288851722288) (lf 1006706695)) (node (lf 128104984289445) (lf 1144014370574942262) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200551833759) (lf 9298275998224501112872) (lf 140200551833759) (lf 140200551833759)) (node (lf 8121032777) (lf 9445399575458545303564) (lf 8121032777) (lf 8121032777))) (node (node (lf 113809185431691) (lf 3506553) (lf 9445777915210640457808) (lf 113809185431691)) (node (lf 105015105872015) (lf 9150368770466037219352) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 9298113878533520130106) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726385) (lf 9445615748240659480588) (lf 7315726385) (lf 7315726385))) (node (node (lf 954862087049461892) (lf 878304192522305566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134152566751396) (lf 954858784151683100) (lf 134152566751396) (lf 134152566751396)) (node (lf 102762974726248130400632900) (lf 950352991003951142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445950943288) (lf 9445804903823055896596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 417827) (lf 711652313672171544) (lf 417827) (lf 417827)) (node (lf 1126004372998078618) (lf 7822230222052832739358) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248755921) (lf 738665109437841416) (lf 17248755921) (lf 17248755921)) (node (lf 70927023808577) (lf 1044926379994841126) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740061028098481635332) (lf 3350935) (lf 8781587024572645507120) (lf 9740061028098481635332)) (node (lf 1053944579064422562) (lf 1135017066924834888) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 141300197744817) (lf 9298023799943902789678) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 747674507715854348) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581174410) (lf 107212585435160) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318524493969) (lf 7379535382582227583000) (lf 97318524493969) (lf 97318524493969)) (node (lf 13893197963) (lf 9372062987713613070400) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 8707601871202370748430) (lf 16846315699) (lf 16846315699))) (node (node (lf 6715326495144419672198) (lf 864786790463569966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 954863182198259740) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777875) (lf 950367285326413872) (lf 1777875) (lf 1777875)) (node (lf 8389615675) (lf 8781415881189735350308) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368103) (lf 98965710602268) (lf 1368103) (lf 1368103)) (node (lf 8389140533) (lf 9298023791147809767454) (lf 8389140533) (lf 8389140533)) (node (lf 1876131) (lf 7231889363602151653384) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 9003074048749571244070) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 936842186350592042) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1144001176435408926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638576148511) (lf 6862999535715749363752) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778560549) (lf 8707745983091911983112) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 3359067) (lf 1062963868517138488) (lf 7379382255801213173892)) (node (lf 61026184060943) (lf 927825091356753944) (lf 61026184060943) (lf 61026184060943)) (node (lf 8412670170696942895236) (lf 9150449850652492824628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960527) (lf 6567833600744187363340) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 133602810945683) (lf 9372080980121890029592) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644900102929465358) (lf 950350790235832332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298276040563618513108) (lf 8707908115977032499214) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550660251) (lf 927848738104918074) (lf 12550660251) (lf 12550660251)) (node (lf 66524816023605) (lf 1135017065582231580) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885013) (lf 1153049062116687976) (lf 16711885013) (lf 16711885013)) (node (lf 141304224719085) (lf 7674728330355460833316) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 8560226092389193351210) (lf 9463472261)) (node (lf 57728185999397) (lf 954858788178526254) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200686117047) (lf 7822284270745919422504) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040927463) (lf 6272532573176966791180) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 9003056047545201262654) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 7084306412609045069848) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874309) (lf 9298113876334496874550) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712696787118) (lf 1098955282677432332) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 83418980840616371656237060) (lf 109962102112284) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639461) (lf 864783491727163420) (lf 3825639461) (lf 3825639461)) (node (lf 1712329) (lf 950356288330924052) (lf 1712329) (lf 1712329)) (node (lf 17114783987) (lf 792714902036152340) (lf 17114783987) (lf 17114783987))) (node (node (lf 104464276209806) (lf 954873085252239432) (lf 104464276209806) (lf 104464276209806)) (node (lf 4228341803) (lf 7600815249972386922526) (lf 4228341803) (lf 4228341803)) (node (lf 2056403) (lf 9002641686692668473352) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 765703199876530214) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 1044931877552980016) (lf 10134560903)) (node (lf 1044931881915957412) (lf 1116994971833925690) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 9371810785588751483038) (lf 9297969756748374245422) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108807751456828358694338600) (lf 6567779557548658819084) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96217938927759) (lf 3375485) (lf 9445795942803289505896) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 7084360455804573614104) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035209) (lf 7822320312737077985344) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047094321) (lf 8707908114877520871436) (lf 7047094321) (lf 7047094321))) (node (node (lf 3691192343) (lf 927848736225869854) (lf 3691192343) (lf 3691192343)) (node (lf 134152566636692) (lf 819754091852234780) (lf 134152566636692) (lf 134152566636692)) (node (lf 134704738771093) (lf 950356289807319082) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955257345633878072) (lf 747687701855387684) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1466531) (lf 819738704729260056) (lf 1466531) (lf 1466531)) (node (lf 4362559541) (lf 7084369466302363254814) (lf 4362559541) (lf 4362559541)) (node (lf 2097360) (lf 8707601867903835865096) (lf 2097360) (lf 2097360)) (node (lf 8658067521) (lf 8781505954281794551846) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740205152083657170948) (lf 3342661) (lf 9445777897618454413360) (lf 9740205152083657170948)) (node (lf 401451) (lf 1135020365459718222) (lf 401451) (lf 401451)) (node (lf 140750441922736) (lf 9371846805035894243374) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040960235) (lf 8560036924712169029644) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 98966986424372) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318457376912) (lf 9371783742546483036184) (lf 97318457376912) (lf 97318457376912)) (node (lf 13624713357) (lf 9372081009808703979598) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867061) (lf 6494019603950962294798) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677893641) (lf 878304193998700596) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161190) (lf 864793387331960860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728711) (lf 1062965522482430002) (lf 1728711) (lf 1728711)) (node (lf 16980599019) (lf 7231916400593078714404) (lf 16980599019) (lf 16980599019))) (node (node (lf 88859811120685952419553314) (lf 109960827043868) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 434205) (lf 9371846796239801221150) (lf 434205) (lf 434205)) (node (lf 1892515) (lf 9002776794681489833992) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 6567833617236861780010) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p29921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc13c879d07962ef2005cde901a2373470881d9027a0d9c70c800b1c46095c313913f03e2387401580490aaa36e440c847705fa0ae48a4400b9c220d9c70c81d30c7608cc005878f0f2a1e447128e2b0c5a11dc34d86770cfe1a147138df9054a20846e280ad224e210c3fe884f07de09b2410c2c5060203fc402c2851b71002e70887510c1e03446e682330c76002c32f84b30ffe1c2c463880110fa1bec0688dcd100a3874241803b092520160688d11090a01443198e208fff154c2aa8e1d0dd712140288633093d002e70887510c1e0d9c70c87ff1c1e03446e681d9115a1ff440b881d10e2231438587050aaa1bac70e800b1c4a0a5c14386c31b7237e471380b3078a0ae4360400b86c214246dc81ad0016101c1dd8285065637e400f83b58d0a09ea005c1ad006a38441c881390016030a09ecde901a2373470888050442095c711860f0ea218ec09e85530aaa387424280510c66127c259865f115e200443483b4827b37a440282571c4618ec70887510c1e088437d80d11b9a34444108e1d090a0144319813d0cbe12cc710c49f0b36159a09ec7510c1e074c45588ad115e1fe43fe880110822074462886909d61c2c1d8800100120ff409e482181a2373401d848b0906201412b8e230c7638443a8860f0442074c41087f9108207fc1da88670ffa21ec46284911c421c2a1dac3b51c2138863c78e210f2a3892710c62d0d3619fc3428e209043120c3078820900b03446e68e11227e3874241861b007615548a68e230ea2201442087f9104321e424948059c2208cc31d81d303fe13ac14c8009100904ee879813a900b373470882fd08ca0ec4879886b0276201441050ef81a237346dc81ad1c3a155437d81d921dd453689f81d90c4e07c40248513227e38740688dcd0aaa189c3ff8e0f03b207bc0f880491b7206b400886fb21df34448779149850a37e28a2c8db109943be342827b062a15ac5bb48198c36120c7088e2b0f221d3c38588c7100221f424947ff83a603446e68e11023a1bb41b2831110aa1fe443c88c30ffe44fc70e84830c3600ec2aa870709221d2c3a884b30ce6388a3ffce1106ca074c37680d11b9a047418888550ff2219411082571c461d441dad0f30769034670881d9009a0344712862d03e207d4110824b04ae0cb41a683531bd2388c7078e2903a618ec1b2860f0dda1ffc3c7869b0cfe1a147138df9054a0f040ff830f0c2b210c46e885681a3013470881d9228a36e4068832d069a0d4c7078e290f2a075c37686150ffe07c42f785f10c4e388c3a8870511861fe44208855103237a4877830f07760f046fc80b304f543be1b0836304320afc70c481983ae08cc1b2914c8fff1bb40eb914f1c2103468a28db9009a38440ec81f503da17cc30686270c6618c41258e231c5237a48778df901a20cd4707812321da055c0a7816b0b42064a068c63b1c521d44110914922a2088406482fb01fe371405682a300b6449c5a58c5d108a071c3ff881901a1454631d801f015e371489388410ff2230c0ab86950aa61c2a8a4c69305ee032405a850aa1df076402681f50c4e388c87791451b7202cc13c82bd0d86389a8a2d1491c220cb41a683531c1e38a43ca81d70dda18548a2913f229f088412582571bd2388c1b287510e0a230c3fc884110aa45362758009062145160609144a297086c00c8278a2930304349804d03b207d43198512a28f15f41c251458d26144a8a1c4f50a1d450637983288cf301346e680491b7200ac0098011090607642f885f30c1a189c316863103d6388c7128e290aaa124c43c87f91082229c33c82891bf119e613c8299057a0aec15b8e271b8a37a433c863900b6074c2f682050dda0d841938e0ea27f0764028863303e144f602480c8a2771a3c05e827aa2730d0470851378de60ca400981f4a26b1b5c7125133a24e3712898cdc51c4e44be05c912d8d1609e2895c323064a004c2f981f4a253166c2ed512783aa016c1518200905b23ac41651258c7e19b207cc6250cd903de07b801901f1448e379834f0e4944861d4839307562aea873c397075a2b9a362c6c5224143965258a830e062a22362d0e721ba1b148725121a1ce4382875c0590c760802873d0e70da61b0c87550e7a1ce1b2c8744bfd84ca0974313866c977b02f42e446758cea2ef432c8bfca23f2354441c8bf110544762d185450bb5388688e82a51c4e12fc710511d9bf212fc6fb46758cb6195c5e046738cea17bc339511b8a96166c2c551198a6e13c429444d781660322266c4d7099a162a88bc68b0d7934a6694858aa22b1a3413c511387b644463c587890c15443e0ce802889d718ec10144e589d615e427246898d121a1c2e4510d8b560642885c5ab032544264718890911b07640ed8262901320244465107894a13c429d8528a20b1e1c3e351038f021e9a880c7450f0e1f2c16a83d8a1ff379470182331c111b06345827c8d7f17ec30086f70d7a1f2a1eac6c10bf21afa0cac5ad0325062e0ca857d03150f4e1ea85c707a543f60b6819b038543ee311866ca1f31a5c34c860aa1ef067c0de430986120daa87ac135030d16be2cc83990eb115b62a3856d0b5e156a1c4c38921ea32e41c58c9e87132c1c577838915c543d61ce8391191d43ce6e681811c2143c605880b50b9143be30285f1009a07d2876c123064d) (ReplayFast.packedGroup 6 0x376a8a5c2bb04f145263fd8838a27314042e45137894e13a289ac2291bd144ce6108c1f07c62ce2898c1232257011c0a750f385260a0414a8db91bf238941dac0b3076943be25480289c57120c2aa84909c53077c2fc8601043e006c1954e218032007c10f85fb065537360018ddb007a00dc70e85091b7123261128e10918f0d8c708485586623842403c06d04391dbe40388c88ecf1d9c2bd876e909f19fc34d48178346068401447fd91ba205a3fcc8eb119919ee33e8e268c2b180435d449383420f5a005c1d306ca0c3a002c62d0d35000e0058e070c2a213c0058e0703b20a3413f828f1b7237e4712804901661a140fa827b04f20eec0018e2906a60d3c6e68e111c1e047400284931bd100160eb8299109e088433d8365061a215c3fe88431c4207fc70c863d05a6389a001c00b1c0e0a3c712827f1bf20a346dc8e1101661a140ec827b077609e442782210cf6000c3fc884110aa001470783c51c3238844638de89c430a640e9836703fe07f431e805b1c4e0b546e248c7909e002c7038493849e0b3c71186cf1c4d00160eb86ed118e0c3a001c00b1c0e11b468880b30d0a142470e861b0906076402481f504f60eec13c82990006213c110867b10ca21e4280886f092637342a9869b069a1e0470785c902420f2c0a88e1902f20d8c1d74003909e088433d80010006001401d8dcd06a60d347148e0f1c22186c376831310aa215c3fc87fd1186210c71087050ea2388c1278de906ca07f2710c78f0d35231e1b183651c320b2c6f448af8d1a1722437c4830c361554249485b89fa1722427c00b1c0e076442781f100920a346dc484f80161854703482b91b62152405c80b105521362e1850e80d301a42c5483780da162a410c63f0ce11c2624184930e1221f445a88c6900b019c10d47ff83b244aa3fdc8db10811fde0ec80510c6607ca383c8b5106d149624380690a4a1924258467b865a002c70381d92272373402681f50c2b189c31691351c4517ae34081b98d06172209ec67f0d7504ee24485c881a305d41c2405583b218c437981f500260c9a005ce1101a237341a0800b0cf237e4125813b1c320afc0ec805503e20124402413b801619ec12581b90bd604ea02ac0d11b9a18c4714800b049644fc31384e50ffe384471187510c1a17bc33c8df90cf6387401d848303b2086410d805500ce3714056813d077e38641b88e0f023a1bb400687070c2a1fda09ec36101a237343188e290016092c89f862709ca1ffc7088e230ea2183433d81b9027638641b8813c8cf3092c0ec82b70cf207c42f785f1229519ee12581b903b207540eb8df91c1e0adc33c81f10bde17c410c8315076519e60078011043617e413c45eb849607641dd83bf1bf20adc1d982750be200440f843b3856e09da0dcd13f1c3a07640f7867903d904ee0688dcd0016092c89f8e1d037238a42aa861b1c22076409d8011003202a40f885ef0c4e18b410d8e231c4a0a6415b87511bf219ec136884d0ff2230c3ca870a82770344005824b227e38740dc8e291c22076409d804903e2189c3168e231c4a1d442f583b2827b383c376813d0e0e215430ac8db11850ece6e685550c36384423387950e1623143fe886721e60eca2f5c62d1c4a17bc005824b03b20d8410c82b70bd504ee005824b227e07646dc813b06c2144c31681f1001e085c15b914882770344005824b227e38740dc8e29027643bc289413b9b9a38a42aa803b1c1e047409e88550ff2206c09d41b98016092c0ec863103e200440248db9052e0a147128df90d0a0adc13c413d823a0c32005c13d1c32002c714863103b206e41dd83bd1c1e0d3c89b41b983b237a409e8e190c2a37e44108e1108ce0d9c0058e290c62074c0688dcd0ff636e40d681b9109e0af415d8e271b8a18f402d820510821fe44378407052e1e3c71284eb8d0a1a6a0dccde91c2204f470c8367001638a431881d301a237340ec8011017207c40fa8dc50442095c1a7805b1c46383c275811d03712006400885a909f076413c8685052e3892410c299055a0aac89847fb9bd2384409e8e1906ce002c714863103a603446e681d9009202cc0f881f50442095c1a78e231c1e18ec08e830d10ae1ff442181ff05320ab413c868b1c4d1856708813d1c3237a41b3800b1c5218c40e980d11b9a076415083bf050a36e402481f103ea088412b834f1c46383c31d811d03fe06e630a830c827b04f471281b90bd70a1c6fc41b9801638a409e86311bd2074c0688dcd1c22076415c882103e207d41108257069e388c707811d06ca06e405480b9016637146dc805b006a13ac42187fd0ff6215c00685eb062106e66e68e0f023a18ec0e98d1104f209d4301868f0d160eec1e58e27061a215c3fe884303fe13ac15780551b8a00a409485870372149c07d482180920144289413d801638a43188de903a603446e68e1103b2344409e8df9050a36e402481f103ea095c1a78e231c1e18ec08e836507820c3442b87fd10860884893884f1b8a1194410484f801638a40ec8631050a36e402481f5069e383c1e08de903a638441b280d11b9a047418688570ffa210c0f882571c4618ec42787531c5611dc4109132909f002c71486311bd2074c0688dcd1c2207641428db9009207d41a78e0f023a0d941e0830d10330ec442a88db10c904f634282b90d36)) (q (ReplayFast.packedGroup 6 0x4452360c1dd0d8107d60ec81f483e707640f9449f890a127a37cc54f0df104a62a8812883df07640f741f183b207c20f6c1d903d908760ed821c843f076c10f427583ba09d210dc1db043508660ed8218842f076c10b456b8a9615aa2b2c54b0ac915a62a585688963121c258427d83ba09f213bc1dd04ed09ee0ee827a84f3077413c4ddb8006376a194c1df06510cae0ef832a864f077c193432383be0c8a192c1df064943b60ef90ec832b05ac0ca52038b46480a8e5c4492395471621f91c4876b07741da480583b6201289dc1dd2275486e2d185dca433038c88c44a7894e162a90bc4f10a1d485606f9213833e11340df5211a3521d62907c03f013948362a084e2a417057c1b748578e86215a904c77b100d477e2c4818e9afb15546be4881a3be220244ac89511cd481e2cc86fd237a46bc3ad520581a6036401451bd8b32173c8de52038a7e176a900c4e509c6188c321866ea3ff161c274519b89e2238e29b850a91231cbc3e785910dfa1d6446788e31122466a8e1c14b238546160ec9184a3fb04ac0c751fb8efe1df430551f98a72142a8fbc5c70f4d47d6469888091d31d7446688eb0ba623a43d851f38e7a47c63898768a3df1de42e984210e6a1ec28f6c7e523b147ae1cb91e98e661d72403c457100d479e06380288ab3151c2ac51e5916e1b9a8f1c4a30991478646891df91a622ea8edc1d906ad200e1ab91db06b1003600688a3100547760d184f50b91476e02681f0912b229444a51d98b4e1772443c8eb110d475e3c087130f4545963c09164a3ab00fc06451d38ba61cbc8e9512d83ba44b28e9c6a50dce1ed48e8ce27116d15c62b8856f06dd22fe2a38591026e1c042e6855a8ac7152c2b148418a96210245ec8bf1179112e3a2844b22e544be2288844a1ff3f3c12490fea20307e41b748e191e2214e45f885286ff0dfc470444b8f0e112c0cf91cb07b2440489751cf8b32173c2a381310dfa156c8e6d1af0eb146f62a38131237905160a681450051472e0b9819f0385472627885c8a38f171428851b18b9646c21bfc8e3119d0df61be858906fd46c63b9872f0a8e164437e91b0a38b1d148e051c382d616840c751c18fce46928dfc547237b1bf42ad51bb8cae1b9a8dcc0db023146de29180f6a36b112c70c51b3812e442a8d8c55b1122225447188a5119e23b447387550f5e1b0c3cb51afa212233a8d6c08d010200a28d5c5a722f9383e3b98e0e90bf23ac42f46ad8d5a1cfa3fcc7f910bd46a671388cc913323ac44c85748e7f1cfc3a1860aa34f23c4445c8bf111546963bd87c4a3471c6c3d151a18df60d628cfc30702be0daa184c733071a0c228cec5912337173c8ccc5470dfa06a42ad51978a8644a28cac7f10bb9464e22890f6a3231f942ee518f8b2a195c3ae518d8c8a19c28c5d0f1005146263be87a2a30f1cf43b451858c4e07ba8c1c43721ed46060ce81baa2ff16948bec5430bb521861b5882791a6218239dc8d3104d1cde39d87370c1545ee3c087a2a2f311148bbc7c50b8e06f28bac7850f06182a8b9c78708a21f2a2b3c54b0acd158e24a8562a2e314e4278850ca2df188434d40a78a96158a052c0a5001e029a8b6c63f22d7188433846b38d5a1acc305470d8e1a1c5430551698b4a1fa42ee5167862a0f4a8b2c31507ad458e2d6818ea2c310f48aac173037945462d6885490b31f3442c514f833a034c0dd487390e62242896c68504f1389e47588e89c3b1cf40b98e19862a0e02707c5d30e6a10b43d84de9842a0e1a465c59f1195344647188e091971fcc2ee48c98fe62162463c44902e643da439c8e311d921462d2885090b316942ee48578c7e1f0a42ac16b031d20ce452883290a31fb42ee484582ce43da420c4950ac90b3e05982cf2259193e03c884111b62032326c64f0c9a162a414c68b0d75201e3a287c48cfb076c3278806815b000c6ed80ad22c119ee45288288bd3011c87880c88bcb188433742058c4619ba056c0031bb60814056861f0c3238747128509052636e2102c2051c4e0af48aa42059a22383c8b18e19077a0a640018ddb03a219ec6f485e51a22383c8b18e1906d219f46fc82bb1b8a016c102884311ba215c2f488548cf70adc161867b1bf102b68b18e191a22383c43988c722c6386414c8d111c1e000c6ed81d110b2389c15e82c3059237e46f48dc50786016c056826d10a2232c42288c903f921662f391631c320a646888e0f0006376c0e8863d1bd20adc1608df91b8a0f0c056826d10a2232c42c885590aa0c3a439c8731c4a000c14a8dda9b9b03fc06448739b9a458c70c82991a22383c0018ddb03a20ef419b8281052637e46dc82bb056e37146f4805b06d20814420884511b6232c41c887303c645448a782210609458e8b19155a2aa37e28b1c0031bb60ae48b0c28b1c0d457e2808526a29b02ec2e450f385721a1413b4e2183be3882688d0f3229a36e40018ddb1a2245546fc83cf07a20a5489c8e24a29f11948a7515d80ce01b4294515b82a205e41dc50f383be000c8798ddaa28316240c84c158c421914129866e9827077c8a048058582191412988049823304c6088315182945660e28bbaa283048c1a89140a2af011c89481508cd71cf42d4866b0ed5452e05c914aa2ab000c1408ddaa2a7190c271515181fe3714234914f836210c28a6c0030526) (ReplayFast.packedGroup 6 0x443a073c0ed01ce00a299fc6fb0ac54cf6026856aa67701340288564a67318fc33693378be21af299ac5b30a354cce0ef81dd07a625f22dbc5b70a354cb62cd932b0de643b499653318de64cbe3148720a653166c05393290acd4cb6390862f0ac94cae2b380a702464ca6027814ea64f1f3c3b993258eb246a43d748418b3a2102991c5f90cd94c86023804b0ac9443e987910ea40b37bc0bf8f32a21f48140b8d30f038206fc0b8910ea63f1cfc3e4531d81aa036c014531b811e020c014531980924b8a3e3c0af01e91ab63e286ad0f8d4c5e2e1850aa62b067c0df53138afa161c27353118c021c92987c19b02da06f2913c73506d5218e0cd92268613107c0b083090332218c41981b2a61b10dc0df530b902622c2984c19b0b914c1e3c083d6a18b1f6c862523782e248da982c5910b2a2c328bcc7eb22f14c0e0af815d164d4c06399872f16f94bfe22080df038145e62ee857b0afa45e2954d2a90eb94bf62d1854509d14bee3ea87db15194be62e985d11501481e3999206a5ef151404c85a309d1473e3ed91cea5eb168c2a285e0a5e7150c2ef52f181de06fa184c161061120c641881b28613107c18452ef8e0212da976c73325bd4bae3c287caa5d31ccc3978cc4956315f42ee48d991b20a2c14082931d11236646c8e5d050a3da246cc27f051a396a44bc11f02ed20962fd872490173abc142900e8adb01342aec63103e912f632b88b48973195c52444b78a8e12dc44788972212226440588cf030e12f43ad44b78a8e15b42ae84b9030e2094405889911b212da25cc4b909862264466875a89b705840af8ab0899f136c267858aa5cf190c320858a85b314a416c8526a5ab188c96a52e585020a2c80852e38c5a07d2970c701149948463b992110f613306397873319814b7e2c886fd0b96473296ed1a923dd218639a886111dd056604d816b2215054e0ac801302a54b6e37e8758a5b3004404f51878b4a461a96bc6a50f694b5631087a8a5a71a14002483190621482968c779084a1ec2967c6f30e494b360598278a597018490752798dfe49e2964c6310e3d12de25b875aa58f15e429352c5884a498a961d1750f8538662be857b08663862960c19f22c94afe02481f4a57b1cbc3ac40938116024c01446698cca19a430552bb8cfe182a95cc2f508f54ade3c383d6a56b1a2c30552b384e20f62833c23920cd1ac635886ab0c154ac6258858aa55f169c0c752ad8d4e1b9246fc8df0f2d4aae2ab91afa35e1d5244dc77711354a6e8fa85750992056c94d52a9913a235a953c1611c1e1cd42ba88eea54b188c87d85fb0e414a8e0b480a0a54302bc064529f871a1d6294ec7870f954a6e0388192a5331294293529782d6064a8a0c57b22814a56025862f093d4a4e06e8028a523127c315850e81d7070c072c0e501d600a2947c65d23d54a3609c881d10cd4a2e04a818aa4671cd491946678cce182a944c4f10a5d4a1e2c48192a50b059c0c952838d3a1f2a940c06104bd49fe24586fb014d48263f29208a4fb1614297527b88ae06f293cc3a50eb147368e6855a912b22543cb52778ba6057c39a889d11e61eba8d3c51b234e1eba93ac5a30bb549ce2e581350e06156a938c5c30a2149be10787470ca149b6022809ea4d71d1422b87caa4c31f6c3b9872f24c149a622892678f0e1f12418c88b106149968fd85c8a4c71a943d952618d461eba92fc50b0096127a92ec04701911d063a083190df1496e2db87aea4b309bc1ec52578b36176292ac78b2295494e3b9872f0f5d49461e885c8a49f007c0a7524d8c4643ec925c5fb0e3d48be0b7922ea493006404f51e9873247a2923c4f50a191476251851ca48b18a434d524389e61722920c5870a5123160ba88c4a47f16943f685d8a47b05fc70a523b8a42469c3d952398b364642460c51b0dc2202640488c0a46f05b401452358e5e48ce3b987b0a46306ec0cf845aa45f0c5c094522da35e155a915c4f10a4d48a625185208e531a9c29047238e5217cc391522782da04a2344c6890d7948968848558a4471de43d851b18fca46c2910c2070709034610680d0a1e743cc3aa51d380a218cc0fa51b18e8a4692879c573098d43ae3bd87c2a1cf0d34127838291d70c541be48dd8d4a10ac3da48db89f21722469c041008a1592468c0630b1523160b78028916b1f548e947098c361c22459c7d5236122a60ee90f2914f0ea487348a5846a43aa1d9c1db076507f60e981fc8623075c188430f83ae0c3a189c1d706250c360eb830c8403074c10041ff83a607fa136c1d504d9123e241848e8923120c248455d8a8e157228ec5d10a39156e2a3855a8aaf151c2ab47b18ba61ec20d9c5d503651ece2e987b28f5f174c3d745218ba2148228dc5d10a35147e2e8851e83c707440f145bb914a16ea44ec8a511392216452888491472374462487b91ba21ea438c8dd10e1207646e881c9077237441d457591a615d2450c8d311a1226e475889a90ef21dc459487f90ee21fa409c8a3102521d645a887490d322d4434481f916a207a44fc8db113d17b645485ec913f229c2f645bb914216ea44dc89f0b7515d644d8574913b22742ba521f8c76080e0e982028ac716742b1521d82ce06f23dac5d30f6916be39985ae90df00ec437514b83ba452a167c1dd059d448e318912280ab0d3c02a511583ba))) (q (q (ReplayFast.packedGroup 6 0x11548d851a58fca4692a35c75506ff0dfc3cb5469816600a2296c5db0af214b2828cf850502402a7dad05105023ed2a33d4670dfe1bf464e546799421c046784f079dee0a047835017a02e40c41e0908aa02f0efc1de9016a8cb408c3a89050a8c7121c2a6858aa45b1644916546185860afc3e5545d86365172a2fc5770b060632757ceaf0aaa3932a2ec16502514f967bf829520dd4d362bb8583031d477e2bd91dea13705a4037505989524f927a6c46f08d211c482c4be5a1563d342aa909a928b10345f24935807e0282499c945128e00a23abc935126600a22f6c657269901fe40085ec80fb01f4000807e8adf1d5c2b7875ea45b48b43af489b8332226a44ac5911129516e1af83550de60caaa2bc5dd0af6515aa2cc44d21ed2ac655881c0a8af1dec22c87c49183128c4605455838215f42ed440b881e102c5be545382e6114c0e0544f8a7a513ca28c5790bb5513e07186b70a59513629e85db0af215f429485c50375512e2ff81db03ba181435c82dc97cb102c2078be4a8930bdc06d80830221262e3a2898aa64f1cbc99354358b3250d29d6c41527594e9611f93a4a71b0cd49c648dd8e6a23720b6c16d037547a62cc91e8a87f1f5ca1f45618c5e1582965c2512595511e31f85e4912f017c44b53898d164e229a5c04326954c162cc9304a30f1fcc8c3527b82e649ea960c449258149ce2c992728d7f1bd435f48b38ba622caa22c1672305510e2cd8564a883169c8ca456d86a615b2a1fc779081e1ec2a1ec16b255d50ee35185b70f651ec639787b0a70b0c540f381e5270950e63a291b4a86f0d7c1aa86f30e3d50d639983990eb550ce0cf9408a863067c0dd488180ea2202a17c7ef285b1c4c3d4541da08209fc83a541b91da34443cb4909a826121430385f511925074484871f0e42166ca0d8564921350744649413121a4ddc24294250baa23ec484890f28571fac8ec490983522422a14c4850912238aa13c43b05c55076a0e9422a84b166c05354198912180c24385fd0a7a50642945423890a12242a1850aa843121424385fd0bea168c2a284e109c60264337541f890a181c2fa85a10aca029c0a58720a83b17d430194130d35506e0a59376a1a71e342e44909921622cc48448958dfa2252364d0d120e61b24869541981c61aec29354178d7614baa0ac25503e1504e3f891d925e64ddaa08c9270cae24829bbc8fb038a23da989d31322154dd69bb9374a81f078414a936ea81b0f2c2e4540b8f021e92a04c7810b91501e12b93dea80b167c2b2540384ae1d9aa00c0b304f54e161be820d041e205c88883d6910314cc8f188810dd113de06b84f70a5122562e588950ab537966f2938528023e4c1218ddca8034e147c153ff840e111c1c245618ac2127a9fec44f24cd199e3318666a7f71a54372539d81721a2c9ce52dd8b324b748f4436d8b321ccc0af91e90732233442f836ca7f3127c28553f788f24fd6059912d086a0ed29f9c01901914fc6322824b0c4e07c4007821aa7df095c0f853ed869a0f5a9f5ccf70d5233a29f4c0b322594f9e0ef81dd07b522960e988a4a7cb082403752cb82124b2a9f1c10b01914d960249364a7c302cc13a53df8c4e4f7602481f0a7b7191410c53d98c4e09649ebc04303e14f5632285e4a7a707144b253d1887611e29e7c1c5123d4f36322821ca797018402e82dea793287c2068a62883f107c5fc53c7884e32aa641c6a319054f163258218a787019c10b53c1808202829dfc06104354ef60308216a7670c5c1c05149a2924eca5eec41b082a103c5ee53bb884e31129dcc40f17894eb6216842117cd334602c93ac883f107c66853b78c96086a9dac059040503ee02e80faa767016c15793aca763106c61c53af830a01da9d6c63d04014eae4f18a15038a27f29d4c0b90d814e9e62183f118614e9611d82411c054e8e2d485ad0145225e0c48896a74302e41668278a73f1a148a5539d85aa09e29cdc87f10293d169cd8f45068e3e329cdc339066e3cb28f8c7ef23e14e663f985e1021e12029cbc72f0faa1eba9cac2f908f14e4e3798326a46b1f3c91a44d989b21894022849ea723048405b8028a58b1de4962538f82e610f40e0538d8dda002a9c5c65712814c963979324a7130af413c5387a70a3e4c7b182311bb94e169c28225047a37aa9c2ce13044e3f5a9a6c6591681308e32b8c229bcb379411d822f048e37426f2d34d048208a46f2534da69a37529c1cf8b05263ac29c0cf8905263aba9bfd37f04fe0a2c7b9537f9f060a04804537d8d164b329bdd37b1d520a2c734537b85260a347c153798d321e927b5c0410145397e72f828105263a2a72fcf6b050a397a9bbc2850502399a9bace9305263dc29b9c35f26e3048c195536fa6de0a141498f74a6df3a5c1408e6aa6db03fc0868528a6d7004400f8150a6d3003c00d81509317262c4c6873ea6cf4d9c81882851d914d9e14382971d1d3df680182811ef94d9631681f0a6c70ef41e0902ea6c314dc2ec535f8c6207ba9aed2d50cdd4d6e02481eca6b3005406453579ebe3f6498c8e76a6ab155480e5353857a4d463458276a69f02440438028a69b08d47ae534b84aa07b28e0d1c10af646529a4c01f02ad4d1e878932101914d1631681eea687166c2ee5255833e0f5c1e99255037d4d060278028a4471cbc91140ed888a) (ReplayFast.packedGroup 6 0xeb459f445f838e117a3d0c85729aa43ec3d048b980e2099222fd1ab11721654259848d035e0724a1c846b08ea195c9438aa70e5e24743da88ef11e2228445e87550dce1b8c37d85310a661a4c8be9129153e440c2bc84f12232143c28580ff01c6031c24f845f0c4a41a2a1cc1c9250e2a9c397841b123a50e22b0c04f0ac15176106806ea87352e48c753b187260eac54b52878fca4bca8cec5790a5146662bd9286a23f0994873825c881b10349d84cd1881a106c5c548e98e5e23a25eec04d03d92ade25185331011247634e86a50d462a4c54f853d01c614b23a0c74121f21e9a48cc39f07520eac55c48b9a35622e2209c14128b90526209841b16f9014e2d5814900a5237e20d8bdc9173072488e81c71539226e38d94e08ebf113c398d1910af64692396c22d19a1155e55b80cf158513de0ef81dd07a513be38d87a6891b1d7ca7d848d23562c22264d11f231d12368d5875f29f62a6c2648ae7091a100c56f44c98ebe53ec9018b010cae2a6ca8b85910dfa172c3998755119e44248cc448d865a1d7ca7d920316021d2c97987f522fa15f42a18a9b12322474a8b81af06c213dc581848d28722bd2246c6570b961bf429985570d2a12342c885470eee226c46f919d099251ac27788b90e621cb4374889f048621941d744f7a2fa540c27b5517a3561d7ca7d9197160949ce476919da2124672916c659167d44060b08429220146fe06591188ebf53ec3af81c5172946d602381508ebf07143af48938a66128c06795168ebf0574a7d874b0baa45f4979857d0fea224c3af8399074a2dcca1c8b628ebf480c5c6865722fa166c5c886fd0b96151c2be857b0b3248b43af88cf221249cc5b18695237e54948da8b72a37f480c5c68657096a128c2b7950d171d224e9018b8d0cae45f42cd8b910b96150c2cc81af16fe226c1cc83a5030206145b98b63237e13dc4498b8f110614cc8f1489b8eee1bf42e58547245a1d7c24588cd119e226c68884ed0f2e1a4c28555298c561a6aa93c7730e5e51aaa92c59907321ccc9545523967e53745b15521885e31baa8fc5f90d3554760b081b2aa3723bca4ac8a10ea921ce91a887329295466302869aaa2f108c35388308e53128c39455158a821254286551387b6111c13c551185f611e2a7dc3fb29f5543e02e8028a5b7164496d528f8b2a4a3aa86c69d29e5542e0ae816115e1542601881e2a8bb0684a2e5291a5221432a83c0912a0b051c0c553b38b0e064a27bd17d0afa15ec2bc857725e6150c27894f309ee1efc3db85c927660692a81c57d2871126603380f080a7126446993212676014a22ac6b308a952562e59494aa03072454a54ff8fea4762a7dc1c9038e53eaa7ec5330dcd53ee50394f9a3562a922cec4950b3a43bc04284e2a9ef165432b84a30a8e4aa2a7ac8890a4153ce29b9451245553c629b85daa9df151489454ed8a6e53ae2d385da8937126ca1243f587ea2e22404c6e710121482a74c9e50a66279aa73c2f127f55396292858aa4ff195c2ca88a124fe15cc8c74adb87260e7c1d58adaa78f10b49e352ab8cb2195c61d4c338cb230ca253c747094d155e2ca855691c31c64387860a856b238415a50f38b224aaa2abc5571126442444188cf21e5538e32b91e8a9c3166c2b350ef890e43baa6fca2d0dfa28c2644c3a507323222a6ec20728d9536e32b8c98a9b31ff4407527f914247d43af927f098d11563a284550f954a0e32b86e891cf081c12e48858b8e4a0a264c79728d6239c2b988850991535e39983930eb15356310866ca9a7229402c864ea9a30d7c3149436a99f16041c146e18dc200a2462c7190e1e1aca370c8c5041a020c06e84ad00dd15be2b791e10dc153361a38f96a99717d43038720a993193410e54c78bfa181c3a49462a1a7181c301848921a553162fb85ff0cd9530e2fa85fd0cd95306973866ca82f17f424386030912505a8e6c591239952fe12a947aa97b0b2c12f54bb80ba03c2a5cc8cd1c4e1ed2648c3a5073232429aec85726b952de2f885f90cdd52d602681f2a9671a9417487b523a3474437154b181320992a57c72f25ad52b602692e2a6e74dcc1ab54ab815e03c2a54c5f10be61e3210cc1230651085e10b821900d61932a53c8cd1c4e2372a52c59902ba061a85fc0bd04f93c8685f81b11e41528e342827aa93b099c334949c9e93036c10482de9b9f373c7a454a18fce5212a4fc57b0afa0e0aa4ec26704ba191487d547f8fd651faa4dd1a9231d308e32c8c22a933048c1eb548fa91e2252a4bc2f508f152562c891bea9271bc43c6541b8ee6506aa48c5f10c021c7aa47c7770ee630e2a3dc63127b9373e0c081851b9d05be1be838502de0ca246fc7771136237aa0dd41b246948f6379947a9e9348f47a4489b8baa226a254c4a909d14a4e342827681af035c949548d81c6045aa45c6290e3d52261cc87331142209c2d7836b0df60c1c1ac5487a0220a2c7bc54858ef61e92a41c43922094a069408266a9031c8c7a551478af6451a940d281013d51fe21c847ca8cb519482352678872499a94fc733253d51f603080a0a8f718c43904bbd8f0e2ef41ec53118be24c42a3cc1d906a94e5621d9394a8ef110c8e0547583ce0d7aa39c6310f4d51c632b865914512f76209840d196125165ee894517d951be007801101e151b622388eaa363)) (q (ReplayFast.packedGroup 6 0x55768c7920314e5556e0e589e88ed311341eb46418f461d9c3b4864123f502260b48089221555668fa818523c5555e39f90eaaaab1c54aa9c6210ecd19ee212867aaaa309e421a827aaa9f14242b5554793d228b403a8a72a6df189424f52318b4e1782267c4cf0ce5452633e821d00d6162a7c7d14903c5118691884609e8f02c40dd434787f6281a19cc0190022028219bc339068e0d2419b8f4686734dbc19c834b1f1d4dbe795833b1e5d4bfe00c801101394bc69b78297050e396a37ac6ef0dea0d7294fc61303c5491e1b29546983308940f144e38b5643bc014808909c5050e0a18a2e97831104978414398322b1c0a18c4103962d120a1cc19158e2d140e28143178142de22291c0986b389c44386a30a3e06c494f4c19a35628ba0a1d44d189e4bcc0a18533240631220a1c7eb18b21a8c28a87f118ae1dcc3e6920322fa150c8cb8c490afa163462a84a30a8e100c93b8c27185e386461a81c517824bfc21e8c1907aa109485b4053812e16ac24a88410a82014c271814321de031492352a3831e4a8c0c5554d823a04e2615c01b003e03d2612cc29184e30ac4598c24aa9707640ed825caa93099c12f8061043d551e3fd882b276a179c18855458c22130c03e9543a736123aaa0c1bd2723064c0c7805d00824e42a9fc04303e7189c0f953579f7e0a1c140828526ad54f605c82749b3f15442a581569b37367c6c3874f1b3554ee0b3805d032554e6063811aa96b0d4ca5a552d80ae54ae0168078a70b1844452848f10f6210a3add52d2a5509ce37e875a841b10cc9c2831507a60df41aa8357041e08340a2871d0e2209cc305538588664e12a9bc68d04f54226a9b8f8f067e4222a9bc32f066e3e5a28fc8871c4e147aa9ac43d08f954ce3f59342895b149c29584ad01e154c62d687688403016c14d8200aa5f3dec7c9822f1ebd54b6145829505263aaaa95d52b051e0a5c72e552b9f0a0a34735464d8c9a4ac2a94c77b0fca1e8a56dc46515b60e22a91c73506dd545e3468276aa2704840a755038a96153c393525b88324b5a880c167246253ea2b9c733072e440228fc5210a3e15cc92d544d81c25132a7dc167038153163c387c2a973130c24754b3878a1b02796cf4b06923cb2347c68f04f1529647787b0a37f46fc1ac5457832611e40308251043545d63f5847ca17f052ca704455a2ea115282cc08b20b125163f2945691bf237c4a2416d833605b2714c68f217d38861b882cb078a3884714827ca537165494d44b78b2e12da9c2c1d927094d1e2a59346a54f174c9535495aa521432a3cc34f0de61c9a9ffc44727fe0e1410980a0a8db113c94e546b8c621c9aa1dc66704cd50e602681f4a5df082c13252c98aa2153c193529f8f6a15cca1d52998d46320292cc7730f6548b62558528a44b441c1648de8a3d7305c0678c3c9913167c2b34ae799122b7c1c68ae6a3a313d405f47418e821c3c30587190e8104ee2a6813aa0230a1480851bfa5920d528dcc21328d946be0ef947890fb1c0494f481f903e21f28c5c2092135127624e8564a2cb033c53f515f8a0e457a87ad1070cd916162c2806ea1e721ec4564e238dfa1d526f4c4f10a6a4a62585c44f0d5924761359000917f1d1421f87c8916b46ac22f48999c463e941138fe6911b0bdc8dc455ba35e156a418c58302d2462a175c2eb116919ee3bc88e88bab205c92c8028896b19648f5448d8d462e3a22fc45f091a19ec44684b515be4474979919716024c143f28b050cae2c2c45f87010e5e46ba25ac88d091a19ec22f85d5232e2c142a385910b9a50e4585872f223a4bcc2a1917d160215ec2be8657237e37a45738161096a1bec3cf875521e6233424588990a16128c2788b02896b117c446848d232e2c1433d85cd28722c2c979854322fa15ec2be911d1602195c8df8de915ce440c34984b515a2237435282e923a112d68df848d2206117c33d888d232e2c14a1c8b0b0e5e447458085cd25e6150c8be857b0afa195c6f48ae7085a05843c085771236247c0cb85d5035212d417b90f50106023c40b91390b92045c27880cb160614cc25186a3106112d65738b010cae16442a3874b157e2474339928f2552427446784b5244937a63c0872f062a37a437d879f21e6122c28585c509ea13cca8991649bd30c543c0891b123e440c3a086931bd22b4421794b29bd3111c6f451bf911a117c33d83ed15e943d68be85770a86046408d80db018e205c89c48d78262156a446c1c50cf7117c24685d50cf62a6c0ae8599223a4bcc2a1917d171a1f9489485790af615f432b8b9717221cbc2a388d716fe22345b990f5074a4bba446c59902ba17541cc842d23d2549447488cd094616e4416888ca1eb2d8c3c0872f127a24ec1109523062a2d441c186a5085e083c3da874111de1beca4a48d78e5e17540cc84270ef21ec447788f30aea20cc251888d836646fc5c74857a98a223233dc45f10ae41a454d8b63167e48b40ae859928722e5c397875d11ae19ec88e8543171a44a403a90f5172150e6943848ca5df04d4977485788be12342ea8a9b167e48b442b815d0b3244745c6807525e61f945cb872f231e233446b8e270cf65294095889b1722151c95484a109462e3ca7991190d3a038c3da842f16a141a68348abf07462b7a834c3a5075a308248ec8a7157e0e6461648579536) (ReplayFast.packedGroup 6 0x321439a91ef0b2a195c47788e911420e341cc875518be563c56c44cb98361de446587b1087a110420484cb18c31104569c7b11481132e9a187cd225214c42cd92350b2a1cbc32b88ef11d222848fa87550df6509424584c70996128c0389285146e0e6429b8ad2983710dc22087b114712d5e5228a4310e62902567c7cf073248423d8c7b1086e10f42208acf18c20fc45a64acf8f622b3c2208445081210145ae87d10e6a48cc47788a111922d642cc8399231e48445a994ef16ad1ec622084450f624fbc64347b1a67610dc22087b127de31b23d8c7b10fe64bca3d8d44d0ef22b3c21e84410f62111422083d5087a319c6428c81253246543f88da50b1a168c93b84a318f51ec6204872f0b321ec447788a1104e4bcc3f88c6902be0e6425a91e92a46463c60d865303ee52c463e4acfa356110456793ef15b12b3e22091ab086e2b3c1f88a92812f1fbc389942f090255543b3918905f6025c401d1db100556a60c08872ab4f1f3c908516382ce055c8b155a5835606a472855a38cae429aad0d1950afa460a398c4510e61567e32b88e88f431dec3d0449789d2139424b90eea72f4c7416f51f38fda16948f945b7894614cc35185b7272d5676112905ea9371cbc1d5949b1e2d12f620c84bcab3717142855599802207d2acbc14b0ad1565622c80df29f5564e0a58c88ab230b24180558f8df642faac6c0ef2425562e09888b2a7df1fc4979533b8f9a4bca41bd33b0ab9193641b864ca6e30aeca9e53418aa24c228d9c1690325025e9b8832b06be004c9f74089812e46cc044818b02ca4d02a5cc033297152c617d94b084773f5c11d8fccab13008c01381a50275561e97987d2ab0b4d149af87a8ab071f348ec44ad895a03da9dbc2c3276d56062d080a6a70b130c01993849c5700ec7155247823a491aabfc7fb118555f602c863b046a080a40fc86f0076155440f518d84a646326e6c0af1b9955ee43f881500f5550eaa1807aaaf30b1c875541580865052abbc6010e4d4c2e32f930b00f5207e40f813eaaeb0b0424c55738fc222d299ec051267955c693d85c724d5514e06f9452a4771aa491d4571904e15c2908c6fd0e5e4842ab7c44d108955b60ae8574a643037c887932111a60442928c3cf24a1235e2e688d699131c5c64445e18fe2177a2b3c5a50fe617820a2c1450acd55ae0488190aa2b010c0c5459d8fd24ff2029d56b0b8a1504420951500a60484a8980c50b3a0512ab5c5c50a82125c063850caad3148c1ea4c399872108c2128bc498732ee42178c38aa83059caa054b58c6252d2ab3c1df03b60df2a5cc611297155960cf878708a20f62ab1c5e7040540de2bc85870afe4b9c12d84d189a219c278ccf191ec208d444c4f1983c2090444c4dc59b8a3c6278bc7d70e5e1ed26e2cdc509863c5a6fcd037098637e27cfc4c31f3d557e22c80ef0f96170c2e3852f0b0e070aa8fc09b2215542607282d1261d533638083a5239952be18a843311d6557c1e95467a2761a148a6827aa6bb1c6c3f89257284a140c3d452e184ce09940f282090ba948c63f8847c9f1b1bfc7c643dd83be07741ee51858ce6096c0c550f380c24f02872c16703752f6637f8bd89f1b3e345ed46ff8dfe30343818c068dff1bfc3808c089f1b1bf45eb4f2d8cb629d270ec5ef2a3d2a1ea48924494e7439453987d2950b519c67a8cef0e06327a541c61d2a1120c60b2883094e71bf49704a698892387252ec1650655294e009832a947f10dc21e832a945b1dec9ae434b9e5a0d2ca66434986923e3219dc33b2111286612b9184940710e48e04491805e183c2618555092243cc32f49e993d23e9c30b8f9e93d3187c30c90c6905b059ca1847d3a95e2a0c52e87d314d2559c21c8a870faa280c54294af150628644f487d314d22974ab3843314a60e6421c8a87086a28fc2049563105a23342d786fb22f5280e2028a0294331f4c534956308fa29cc51687d314d22974a228a19295e2a0c2048435086610e451f8a53150e15cc41388ef246a51045424a738fa629a452e9563295e2a0cab28a3f2ace10cc21c8a53150e1f5435288dd11e2222c3e98a6914ba511450c956314e648c2ab3c7d314d2558c23e5565886a4ae284dc0870412426c171864917f9558e50187d314d21fc42028a84aabf0d5caaec67908f152be3e988c914d14e461cc918ea33f15ec2ee46418b4a1fcca1787132aaa190252eca5d07da280a849c1730876487423c81c127220b042bd8384905b389ca57885f0fa629a439787b125a21ed42dc877114ba424c529882d1432511421b819f13d2467c1eb50938fa629a42199092905b217c41681612a460abc0d954af8fa629a43f387ef150e52bc54152638ee6498a53dc8070b8e49ea3e9c7d32aba2862539c5310a7e14dc5398a7b019e48a2aaec1c71405556e921860a8fa7557c52987d315061f841c987332aba1f4c54187e11406557c5298733119a389cab18a8724b650fc51f8a5d089a556aab1ca032ac62a141f28a5d08a2556e422955aaac7280c3f291d92ab5558629b852caabf280c46383e314b912f617684bcaa83169caa094fa8fa7558452e87d3118e294a3e9ca0322d22a1c20a8851150a1f4c91988f11116558452e85a5039627a40b385db28b2557ca18556187ca2144542555fa406032c2988537147e29cc53d86a52451)))) (q (q (q (ReplayFast.packedGroup 6 0x25ba488c7d50fb624a44e9917927a51dde0518943012e005c0138023003a1ddc4e189110b3225c449989ab2a66253c24294250df6166c4aa872f24c223bc45085db0eaa14fc9c54971812e028c3bb89431386005c30180270bfa0fc44e286b912e227340a889cf0fe21a8c0d48f5692e327141f8809701461ddc4a189c3122216641dd84850a9a009c011801d288650944d58c130df6434c4e98991034a1a8c9928399075a26544b889c7887a05cc0e0837d08f2544416080f4938b0fc405187771286270c48883bb22f20a8c9e949c3a882507c4c1d1ab0fa52446492891113560fc449447779306270c3bb83f112211dde2a98607128617d44e1878f0e3e1bf43bb8017004e260c0a885910146025c1f889c7138a1fac4aa86a303024c924e3c6fd11663d643f589549387005c2a98027130605440518943012e271c4e1892902622434a1094c31382195c29985431e9d270e00b8553004e260c0a880a312860eec04b86030bfa1fc415186b915a60576a6189c3026224aca08815c93873d4c7ab86570d46270a4e3c94f0fe2271690d94c312824e2c29990d70a8623ea4c1c0a32882260c05183f128562554459812b12124abc0b3892c854742dc1514979888a48723abd00d05163dda23ad00705163dc2051c943014650844e280a282bb1a8c87140a39286028c04b847512f205741f183e5129d05760ae87e129860eec2e88017004e008c00e877b0fca562440389c712824e2c4888757094636744e4c15f2a49271e3f287e10396504448a8393214d26ae2428017004e510ca12871b029d05760ae894a92f30f948f683e3129d11d6051894308ea252c0ae91ab121511d623a80a292df4bcc487447588ea025a441c1cb125511d623a83e312a911d6a1f872f0d4623bc47888a1117a11d41f1894088eb1f848c784750a6646ea1e1c1c9122105760e58926814724140ae8943014625e44b789b5012e4bcc3e69421078619644d5898f0b2a14cc94788d51106478c03a836c814746ac04b8943136a26ec0ae896f002e180c2fe85f5003a247ca10866f0d72196435189ab014601d4717497992b6117e49e91ab279d0f0e30185fd28a61af4ab8415d920a05741b6d1ab123d05764828943136a0eec0ae895b116a1f6c3ea89b913760a8e3bd958882bb250c4da815d131e0e640af87330776271c2cc8905012e1744301802308be530c4d584a3054609f406f89c90786361495442a3812e24144a189b50b32271c0ae898f0732117c4d584a32986057c2e882a312f2037c17b89c905b607dc1b683c38f9a2ac21b6c39902be1ccc2cc92a906da35ac1e18d8e9393102422c89bb0ef21f5447442a3936a263c39980970c0617f400e8299043e1af4151445f92865082151c6a70ba2530c4d590491fde36642518533054615d4a7a415d938e24144a189b50776025c30180230bfa272425994c302ba514c4bc827d0d7a1a9c135904882bb256c0ae819912f2117c4dd89cb8faa22d222fc95b02f2117c3ed91b11371224ea21856d284906660cc8892939326ac4a194211209271e4828943136a195ca1089aa938b121400b8489004614fc064850c937b110c23d49afa81e4bc24cfcfdf06ca42421a4d08906920d0c8444943928623242d2917d120926463bc877713a5250e4a189910b4a45f447b499190a20f944c1d1ab1219257e8d588fa928f244c8d588fc9287072c2d2917d11f5248e0e58946920f121400b80272886509438b814e812f025c4d789071246072c4a149078b4e45f448348cb8b42159209dc19f0275025e465809713921e044c189230276250c0cf895e9307320446540979286260c49188cb012e2644463895f838a257a04bc9831246025c46581c52252257c4838437262a041c23c40979306248c04b89c707321ccc8e789c493071e3c4658097138e181c2fa944512be507c4e2871f133e51fc9398982933f005c013943d295e055a4c1c9cb18da48d2465cced1196272c8bc8c849197025c4e394411246267c4c8815f07321fc446589830e66009c303832b002e174c4a18c792686486c4e28151137a468425b4c7b8b42565a4cfc99f18fa510463d894298fb248c4cf894307e227243f881c52a6a257a63dc3f11391232e4cf83e91285025e428809684b30964a9f409798f6264446580970bea181c393918698f7025c4c188cb138a005c30380270bea31ec4918155026a0e2c42889c90e4e1c0c7a54c7b812e232c00b802718f6504c8b1895e98f7025c46586070bea1c9c00b80270fe654c40ab91de812f31f44838c7b012e33b64e483ef133d025e3f79535012d3216a09895e98f731ec640d44518fb24244af4c7b9286248c3f981c508fa10dc4af4c79890a04ac0989443138931b64e5842d132131a618082070609318667686a718f1317e75f87531dc501f6262807c9837442c2d591fe8f6318c4a3c44cb8996110490187b114792b4e2d191948997110422284cb0f622912265c4cb08821f443ea8c5f0996214422087d515a5132e3d8843d088228dc60d91ef11de228439a84cb272223246304c678a6e177a265c7b10882132c4ed94411485317e4648c848997306c8f788ef11421cd426587b10882317c4648a4098bf163c32b8e228997132c3d887d289971ec42208445148a4d0c3e6859b232a232c60d843d088210243bc84cb18d2) (ReplayFast.packedGroup 6 0x3a224b3ceab050a402a4b2c3a7184d03c62f785f10d75007600e802301e1258e05c80f0869305ac1c1433b86760d221a5c34b06820cfc1a18f2e92c30f34a06436984a20da24afc12302a125767578ea492b7067c95b4957a2ca290a4aac4c31c49253e3c38b0a929700ccaa242738b2209ca4a3c087231525062329572927b1f6492d49398cfe45ba46bc59311ad24ce30d8e2a925b1f3c929492b85a652ca494d417004d249ea0c80268d1f02f43474925a852009a491d43b293924860af94888ab716442ad491f8fbe539a48cc59924f1245e0d18bbc922b1f3ca0d49138b4a4e6243ec59110f92236041888c921f2464834490d88364f1a484c2150709241e01f92a0920300fc05993e291ef060c03d436980c24eda122cf991f261d347cb423b9f2608d47af422f854a0ab480d422da10e0da4847422b845608b487f8245048637aa116c22b1bce3f341238fd6845708ac11d822d045e384a11dc22b1c0608d482f422b845608cc1188e08844708ec111952f045608cc7c1423b91ee08ec11b823f1f9d23de7af8f5d048a3d8a111c22304525672441c5c90b0606f23dec5f12aed1ce60ee8011004602e40b8472b83de07b42f8801104f50a7ea9e8275033a06fa14dc29b1fea0a7c77e429b853a0a6c791429185221cac14e829b1c911cae741829f1c7917f673a8ead055e39022b4cfd121020abc787452185aa4ea21e1c181075d0db68cb920327f10a8e3ef841924c5057635b955e8147150ca2a4097ab0622d2013c0270146025c0e381c506da2412051c097127a028c1fd894e8147028c0ae80270546504c4dd89cb1209057601382a3038e1194ab988fa8147028c30185fd0ebe46443f286bd027715ec87540a38146025c4cd88f7004d025e484802785461d2c0518097002e180c01385fd07861cac09d89390ad2269c39c89ab13420544290921b02b9148639580a30276245c49c87390fe2148239cc13b01460a8c1e1872b0ad2269c49c8917134a1ce4ac589a08e73028c09d809705460f0c3958569134e24e448b840312fe166424294250df61ce424280a30276510ca1283510e56245c1e182a3004600741d58399075a266c4c689c712d51ce635193268ad324e448b91790a43072c4cd413b8786231c04b82a307861cac3de857d033e1ce43a58023003a220c09d9179086e4c3406580f50ad2243490185dd0f9a241c480892b0a422482483c9551282148635185209203243c35185212b1626fa47ec6fd264d15a62429425120e15a209dc88302762412441c7bd0faf15f48be413b85461cac44183c3033e1ce409d87d708ca1d2c3fa8485002e181c01385f52686054447e871f17c923f6491892482770f0c3c3813a8faf1f743eb89d28f7b0f0c8c987bc91070eac1c989148f7b0f0c0cf87390e560a8c3a594c70b1a166c3de918321ee247c4dc898f136226ec2048ace8a43128c92988f1111614cc29047bd85461d2c1e194c70b36168c2c6819f0e721cac04b945921ee10243de87dd1106264c48a899707564842441c40908ca220c1c987dd002e009c011801d242224940e589328f7b174449489cd132a25ec97489c113a6151c0af86a9094615d44778f168e570f0c151874b02ce1cac3de85a711f91ef61e1912f0e570f0c0b382a30e96028c30185f50b4e518c39589131336249c8c8898b134a507c1c987dd13424b7c09591410b4e059ca3191d90bb61ef4a7d81051201249e05189a70bfa0a8c3a581670b4e518c30387491226266c2ed8531124e267425e897528a62402444c88911de16da493d11d1201244e0b385a728c61d2c30385fd22f251044d38749134a507ca1e89a1025622ca2b2c0a706a61592485c34d069e15aa483c4850aca0d441e982bb08f115a62428017004e053ca65856891fb231ca6348839376220c4aa459d8b3a45ca2e7d2690b3b16248c943c38786117e4ad892d0396251a1e1c45f12c20f0c4b2944113550f0e242845f12c25094a2186070bea0a8c3a5878f0e420d440518957125a173c04b83c30b3a259a1e1c6030bfa10e43f583c307a611ec15e86bc8b3b1f6c3a5878f283e244c2cc8485284a1bec244872f0ee6498447688ef1a2222843cb87550d26195c285853f12b9117e496859d08be25922cec553125a028c4ab82a30e96025c00b8603004e17f4a2087f11406054490d896702bb1ae43ea815c88bf0a8c0518957012e51fc4b3927324c10f0e3f594828547242c46482a301460f0c4ab890b012e180c2fe859d0d72259c496895b11fa1f6435186030bea117c3f6892688bf46ac00b80271226241c4a5896087870f0c4af845f1209257e464890a8e7312242a694088b3b242c30185fd0e721fa4a62859d0d7923de0e389388787071c1e147b58d461f643da43c392be0f0a151c96f12c6028c48082a311ee072c47d496f92c6242c464890492c745fc485494b82a204c47ab4943848a08fc6ea47af8d461cd43d749118cb6478a485c0a3134624444b1890b09121534a1986030bea249e34d94229223252c48881c5124d244605189a30b4e24444b18167118e44bca6349119296071c48489b48eef1aa42158f148547008c00e882d2ade03d2051c9430546028c3bb87f125e6242a3bbc943054627441f8894a8547028c3bb958307761f6c3ea8911129e0a8c4aa49118faa1f341dd89110546)) (q (ReplayFast.packedGroup 6 0xb0ca308d710a5e2c643518b1080af358c0188d4904aa17042df85810aee015ca5a8d73282a4d2c9ec85ef0c5a0d346b6876b0f4e35bc6b083db0ea21e5462b8cd904660f841de8d5719ea359403093bf0876087202bcd3d1ac600c46a4804304aa152c2c08577282a4f6489f86311ada359c6b9876b0aaa1d4462a82331aae4d3402b42018c7608020f1c29d0e5900de31f8036806300c46b141d1821e176a0e1c57708d5015e2a6855103b6018401485c10b7a4b2c04e8103017d00c6018898e806f153c2a68621257500c619f80371aae076c2a7854d00ae35c432583691a1200c411e81c308ca25c433f860b0c1a188431481e31ada35cc41e875110d206141dc41c388de00dc6ab80571ae20da4684864b03b6153c2a6857f0b0215dc4b8867f0c161884314862b1ada35cc3b58d6709ce1d442618ce0837b19fc35e4057838600dc6ab81d100ae06f44028d6d042a1b346b44215820e0c0a0dec05703a206f434e81c3006e355c2de857f1a6e14bc1858d6d0c8a4efc684823d04290c2e2bf85bd0d3a14bc69b805703a206f40e1823f042b11bc8f5405783a2070c19f80371aae088412882531a1235b4018929f107e1b344098d69042a34dc02b93ae842b041c18041d183a206f40d7869d03860cfc01b8d570b8216fc2c085830aee11dc6b287cb07b206c469b88051ada08fc10a825105f634240c99575030a02bc69081ab13a908560d785810b064f0c61c8361070230742138c1083a308546ba41bd8d3a00dc6ab85bd0afe074429788051ada137c01b8d570afe16f434e81d10a5e20146b6823f0a4e041c0de81c30b7e16042c1857706160944684830d0f9611dc0c9846f030a278a186c0371aae070c2bf85bd0a5e149c4028d6d047e0c2c1288107061a11bc537430d9a1217042df85bd0b0615dc23b81931106061455a430b820e17042df858127860c0c23b91610f962f120e8c1bd03860c3430c8d09047a145c30c8d09047a06f418685e30d3a070c01b8d570b7e16043e5847703a235b49ed926b176e1a9c5df41d18c32342411e8031037a070c19f81d10c264a7c41c846f061518660de830d0bc61a740e180371aae16fc2c093bf277a19146b6823f0a2e1f2c935847708de2eea2f1c69d038600dc6ab85bf0b0215dc6ba87c30bc64efc3228d6d0eda08fc3a98c588bc71a742df85810f86070c684823d0a2f314c3538c1c861b00dc6ab82531ada0c3426fc6cb1ae90c3601b8d5704a635b4110833f04a23424018929f1072184c0de869d038607442e085bf0b7a16042c18577032611bc0c2830b08ee1f2c4418ab4861718e434e85bf0a9e15442c08c610f960c34638897717961a7c44f84572aca318c195830b18d50c3634e85810b7e1f2c2a785510d421a9c4d68bf1113e115cab28cb506563324185c30b1ac106f60de869d038600dc6ab85bd0afe160c2bb830d0a5e149c083830308de09446848193030a1a94568430d837a1a9435181c308de31c210ac7cd042715dc2ee41bd837a35942bb84770bb906f634e81c30b8216fc2c1840907b206f41098425042a1a8c5e74215806e355c2de857f0a5e149c0839575015e0c32109c6a51791070e01b8d570b8216fc2de857f0b02160c161946105820afc2978d371aca070c1ec821303622fa430c8bec842700dc6ab82bf0582359469b81b1006e355c2a785c10b7e0afc1ec85511aca0ef46b0832b042a084c2f182f50b060b040e1857f0b7a0b0c2978d710b02518426f8bbf180a08fc4b883ef0f5a35b42f28c030fde35d226fc5e305f20bd42c180371aae0b042e082bf038634dc1618d710b0216fca3085171ad218645e2823f047a0a4c6b68d091a42137c49a4619806e355c16186a31ae1178e01b8d57057e359423385c10b7e160c16081c31a6e15fc2de82c30a5e35c42c0946103622fc43518bf888d704342ed43c3897e0c3e2838d6880f3130c2628d670a0a35a201ec4c3189100e62de8510806f0cfc112854b061e20fc40980390c3e186430e86131ace35bc6b98d6d0a1213646908d09006e016403c80770966060c2b08d3c80730c3c41f881308d6359c01e82931a420f0c1b28d6103be00e44bf85e280730894187846b1ace00f469b8f8f1ae200e41e18361131a263e1458d5e931b160c2bb85dd08c30b1c23b87bf08c10f0e1498d21061e20f443482250a96154423783c3075e34f40bc91b4878711bc1e1498b8082367a2f1c2250bc63422235c46b061920ee2de854b2521178e02c93ae88d720fc40982250a96012c2828d6908d635b426c936f1a1212cc0188059030a01ea235c5090daa35ba187c577061e306401e80371ace348428285da807300e4187c61f0c32359c6b78509061b0a4c6904039861a211c4348843107616042c181f7070a0c3c6b28367044a152c2a88c19005600e469e846b075e05e40a8430d8b02160c0fb8385061e35941b382250a960c3441588391316487c1018d6d0bc6306401e80311ace1364684498b844a152c000805918324a7c684861f1ada13646b3433180b60aac0fe430f865a0cc49648d60861b35941b385810b0607dc1c282250b8216fc2a78551067e0f641958d61077a0c3418780092ac525fe01f854d0aa202bca87497b8ea635d24bac9711aa20a1c6a44971852a0a046b7496f8aee17224b5d2471019259e4b38297050e) (ReplayFast.packedGroup 6 0x365a09fcd431b4215546ca41399b421d446c4411d8b7a152c37584d30a1d01fe0ee854f0a9a1a14316860a80f321a442340578f9a1d4c6cd403d8cfe00de314879f0d3500c66c685551b05002e3a8836514a900060188d4900ae00041a98d73069a35843768d63042a0cb401e8d5f03b204e4110800b00fe14246b3861b07de00dc4bf93d9049a34dc6b68d5704021d4442188a30e0900de08e813900160fb40188d4900ae00046b183531ae6085468480371ada0c2c3a88079173900de0188d49042a01fc01e8d5f03b200dc6b886d1061d047609c800b07de00c46a4805700020d4c6b9821500fe14246b3861b09060d346b086ed03ae0cb40ec854f0a9a16042bb874b0ed6199c382824f006e19dc4618d571ae218f444f407f807a0c346af400b80fe00c46a4805700020d4c6b9834d1ac21bb46b185bf0b820f6c196803d1abe07642c08583023a4f6412790e71a12355c1b2800b195e20043d38847006e078c6b8411d844200f46af80311a92015c0008d6308da0d4c6b9834d1ac21bb410a8049065a152c2a88d6d0c1e1d44382876f10da456a03fc0311a92015c0008d6306a635cc2c08577080a01fc6b6876b0ea200c46a48057000216fc2e0834d07b62e1a03fc0311a92015c00083531ae608543ca8d6f0a12359c30d84830c5a4d943c7834d1ac21bb40eb8d63065a076412780371aae35c434d800b0c7a19dc03f4001807a357c0aa811d000200c46a4805707de34f42e085bf0b0615dc6b182591ada4f646848191030604fc14e8af484b3085401e8d5f00020a3c6b785090afe15dc32982590606141c27043038272088401e8d5f006235240ec821512fe34dc1268d570402210c43d828f1ade14246b383c3042a00f46af80010062352402b828f1ade14246b3811d07de34f42e085bf198e24cc14ec3db069e35ca12cc6531ac634f42c185771a120644185818300f22c0209cc0311a92085401e8d5f26ca0c3208ec03d1abe0c3410a80311a924d940008057007a357c2c085831ac611b412c834f1ac204749ec824d1ada355c1c1836519761c4c3cf897b1971047669e80311a92015c12c834f1ac204742df85c107b6000410a803d1abe358c23685091ace00ec9b28221065a160c2bb8d090322060c57a8b0907da1c4c3cf8139160e35d440d8753248e35b41278d5684b300f46af8d6308da08542a585091ace00c46a49365000234f42c185771ae609642aa861b160a0da40c840019a7a00c46a482150092015c01e8d5f03b215342a585510b02160c2bb8d6300020d3c6b9829d04b20c0c6b385550c360c449b2836903222c5c8f88b150ea235b4174824f006e2b549cb87d286d3088410a8057065a00f46af80311a9207644bf93d9049a34dc6b68d570ea20804abf870a862334f40188d4900ae00041a78d73053a09641818d670aaa16fc2a587a7269a2c5a181c215007a357c28485051ade1b646b4429d9ae6358c0c0813f842a1e546b785091ace15540d4803b00ae0cb409f882310fe21ba000cd3d000209660c08d6280030a7411082591a7a358408e8d6308ca015c19683031aae0d941d7886510ce1fec415881d062255342f3800104050c0e14e8259042a00c46a485830aee09341278d0903220c2c6b6807915390a7602b80311a920d6431893dd042909660d48d3c842b00f46af828d1a4105562368d6280af00c46a4854b0aa2160c2bb8057042a152c2a8804302ad015e2a8854f0b7e170402b83db064e0f6421981551a4200f46af8d6308da34f41a081ad16c5055601e8d5f0062352498c8d6f04b200c46a48049007a357c6b1846d0a96154468481f302aa34f40c1834115bd07ce2c185770325015e2a785510652015c0f98d631a4235840188d490b02160c1978383053a3424021824d03d907ce0188d490b02160c02483830606093c0f9405780ae348401e8d5f0062352498c830d851e35ba181c03d1abe00c46a49319060635ba185c57f0aee139c28284e884b30964181c6d71ad9015e2a78551065235840188d4900ae342402181ed049a355c6b18365065e262c69e81ad16bd015e2a785510652358402b829d80e200c46a485830aee358c14e8d3d032206b40c18a94853b152c2a885830aee0856026819302a9015e1978d62807b015c68480311a9217042df85830aee00f42b686311a7a08540f8947b26be003c690834f035a35841ed8d630322060c5488a99046209241f083bd1aae35b454d8d6527e210ec9e6421580ae34240188d49007a15b469e802f0442092c12b8d571ac635b402c863b042a359c26188f7101a1fec101836106ca01546b0421580b200c46a4856d1a7a00bc2a586eb23a612cc196834f11ee25ac6b0403d80ae00c46a4854b0afe16042bb8d73042a00f4110824b04ae355c6b18d6d0ed6183c3a8829d0dd613a428185051ade0a5c690429d9ada18ec6848059006235242bf85771ace139c01984c30cbe22ac45887fb1026080c03d838b06ca32941a68d60807b00c46a4804d1ae634242bf85810aee44fc0f88d671ac6189c6b6876b09ce1d44124803c842b358c02b8d091a7a00bc0188d490a96160c2bb818303220854110824b04ae355c6b680590c76183c3a884911ace1bac259930a842b015c6848183006235242df85bd0a9615fc2c0913f1ace155456282310492355c6b693f1100a))) (q (q (ReplayFast.packedGroup 6 0x14fc93d9571038217042e38525100e175c2c549b9923226e2175c65905d5023604695049387170c2e283d6923324644e0c7cd2b0d26fe2658ab09233260c4e08919138626fc46489cd180d26fe48c89c328fe26fc4e289cda30615f44e649c59982480c5578c0b17f630245f09391119a22847138889125a543460049bf9232270c46389cf137d24664e08983240623244e1947f138a2a845d68bab175e2e6c2cc86570e5e274449688ef114224648f4875516d22ddc37d94ae93a31a7435194f31745271690188c9138651fc4e881c5162e2bb458c89c51c1d27464e181c5162e100c57089cf9c3227368be87d2938727044e18b85080a335a21ec43d08f126fe4df8bd6938f037c05149c591de22842028b171a0233ec9749391197d270e1f683ef175a27069f787d2937f2cbc2018c0893771fcc24049b987e20f8c67849b5918e2fca297c52f004d26c627886b724fa51b24d6c6a9125926ae06291e6934707145f945b58b6a268a488c6a3186a479204ac0952509132629983ad0992244240dc81b18ad269e4d38295052e39a24d3cedf05263eaa4d2c2291bcd19361bc837b0c99268e2d991a6934310bc067923a933b469c2d992769223165c03a891093372ed44cbcc0f038a2c7a4cac99319fe1a9c64349938d4a320a1c5c43708f106362d3818c86d30c0c4c9430b87ee0c2a181c30306d104be097838b1535264e64a8ca107e22d8a1cdc965121e0e741cd8ac692cb243c5718965193d25ee4bd828b270125ee7c4828d1cdd11d623a828112f526461409004931f15e42bd8650931b1e041ed498b9d4a0a14802497f84fe0a3474e424392fe3e647c582431bc125fe4bf8e17046e38324bfc23d20cd25ee23a827f1f0125e6a4392e504fe3e2a4bbc4870912149c013497192e225dc13f828f1ee925de7c282871ed125c6145829520a125ae4b58ea1051e3aea4b5c297051a4182249c31b09251be605983b52a6e1e9237ac781063a1c3c37a86f892cf02ccaa8495ba526545c3d24935a7060a2c1468e70926700540128151235d202e405828d04fe3a6a47bc96704fe0a3c1468e969187152c2e448bf8d4a40ca459c01b001e055a458c0e502e122ae2d08334906f20dc0bf81811be520de6e481851e6d0cf613a953d017606ea19ad1d3106d0cce1998f37204e0cf48094333866a3cf41999018866b0d1419a8f34914709dc13a85f12b3120de41b80a690fb049c89c486f803e004c064486d80224d2241fc631257d20e602181ec905717bc925413b82761772411c18f02ca516a40ec14b0315206e32b8c4a900b1f4c4598a32900310fc8ba47e3a94e21f23e3d34302ad18562fd86148f071f443ea8c568edf276450581c513e51cb618e86f88e17167c0534239847208f41218f828473417c11c8f928e0b176c2ef85a50fe91bfe2d392848d4313c48fc45b18b624c9234fc77b0fc61e92337d34f031506360b3818c81eb059ca18943309ea54ec07a464f82a6257c1ab463d84f21a3c13b81a30b910e3e30e9121071d18e681390290e9a40821c7c3a7071e2bba30fc45112b5187630e8abf22422b1a30ec61d185a0e64620461d87224484617461b8c36106420d8bcc8c3731fc20b8bfe8c33041c2ed4613805a534a306c0ff0f8d179e2cf849e863f0c7c37c45e3838a2d2a2a6c62704ae19ba017c059114a1314017864e8a734b1c2ed45178f061e14359931e89cf1c9c19b4445888a283a26fd2450d3618b419d44d38696086419d446ba542003c3e34445838a2772186c5390a4d0c26107838482df05bc18483f1061904de9a18152825f04dc0978b048847004492743c3a35629aa186c30902de0c343c383c3080632521e1c3c30f0e05bc8bc942b17a6071456e43c38612100c0b7c3c30fd647640b78a9506121e1c1f58a9887870c345b183c3061105be8b48309061a1e0c3bd8787088a2d845b18b6b0fd645e459284d30e8a10fc23583ad02de2ce41038b4b08464d0c3918b690dfa4312235c30d088a2d8c3f583090ef654cc2358b6a89a711141868b630fd62dac184877b16be0e64a99846b96d21bf439187db215511160bc877b0f0e11140a9872308d62e1c1a98b8489231fac979446b87d60c22222d53306120c341e1c78707d62dfa1c5c13517210d4e1d281350e023d2a184c38b0ef60c24186917517290c263bd838b0f0e2e241868b9506a61ee421f8443088a2dec5ad8b3322d22ec418480cf0bbe281c29e8ba68717171c1c583c312f20d4c186877b0f0e11b21e1c38b23b20e2c3bd830d078650ac3f48cf5012e29b21e1c77b28562fda1c5c4d307861fac45f849108d60d4c3bd91692a66054c39184df074a0e2c66144df825e071437f8f4a89a71244235830d0ef607145fb449186a60c343bd878722f211b61f48cce88d70d4c3bd878707d22bf21e1c77b0f6e0f0c8ec85df0a8627b21e1c30d0ef61e1c1e18ccf22f20fd60e28bea87870fa41a94381838a28721a9c30d0ef632841a9917917b50d4e3bd8b6d06a61dec186942b19410d4e0e28ae4861b0c341a9877b0f0e0da664b83e316d90d4e3c3830d06050c460e48aa2861f072455191ab14090c361fb87870ef60c2e1ef83f486070ff41f28b60853b14dc278925f242d096622680ea842b0b44a9e4201859a54f20f1c54f0a961e7c38f4155a9a21e7c1af41398272) (ReplayFast.packedGroup 6 0x13a632484e8891321bc0d24487890e12245214cd78d0a335c9494ced80324b62673c433087609da66bc7810c79332e0e28ac8998700940d24cc186de43e265fc6292aa531562f785f118aa086a65bc00f27e516162c4858481f3125407c4c87816644f2642ca3b07f227d2291c10d0592148c23548d180be2342641c0592a551d9e0978ade8cf7189c3b34607a976098a166c607091219ec1664c81821200fca3e46878d0e1aea192d373064931fe487830b07422c1a63ec7c3298a545a63cd3430e4931ce3c6949329521bdc1ac92be98e34f7c0f681f10e2a1d9a29ac5350cd9135626a926c98db29bc3e88a6c98c70b548db4c55803209e25e6cbcd04cd1bc637883cd17cd314e4da857926c101a602480510a210196079806500d129c62c085bf0f8522be2bc857b0ca24b0a297ca2b13ce01d453844998b4a1db2032c06501e50b36243852e840308049d082cd033e22ba166c2cd093131260ee91112a6d30e633f86210c7e096c1828939206e0bfca3b85290d7130be15e937c815700b4055952d29b2030a616c62d282930761b3921e98332fbca908ce49563037c22c8ab0891b12345cb440b9832102c5c5841516e130665bf8b9708422dca608c9f505da27f2603cc070d461a945aa4a5b916a2a8a512ca5b00ea2892607ca151476033c5334c0b9402033c4fa4c099662195c5954a17942e195c50d4c0796ba1a9c5d44c05887611f2601c6851c52453413e4c0197261bf45974a13881e284a5ffc9f113fa07244ea4bfb94121a944fa4beb97d647bc5f14bf3a84a2fb6281912894bb50f452e92ae97d317cc300869a97cf1a343c64be58e72528a5f0cccd116a2f9a5ecccf5116a2fda554c8b515512f5e6658ccd0dfa333a0a7c14f2a2652625e9c4f3227655444e14bcf807e49240644bcd807e4a025e4c1c517a90e6e0e2839a978b071450d4bbf838a2fd25dec83903da01340c549098e8e24225dbd1290a86291a5d7d1ab160d2eae35286a318e1267635189ce8b2f14cc2cb87350d46128c4ce4b91a40632622dac72f0d462e4425185b497231cbc2e986571112128c94d455b8cae156a184c747061112d6399815f08220daa24bc72f25ae46a425a436f80424d620fdc011092d058e0fd816306dd2dde078829c8b6f14cc2db4b69914222222dbc6570b6d06363c0818c9617150c38246e78a664a0a24bc4f52521024e334853f0126125a2dbc6a30dce22dc4438e270b6d241e176893d0d4a0ad21cdcb0b17b10c2e232839a86070c2c181438f88ca0e3a3c4c5912b4d04ee3f2813a8e5b1e2439640fd81fa241a0f1c62903c52d2e1a7923c965f24645c84923aa964b822ead54b1245121627b85d486db150c1b64089890a022258bc7d529352c561cc9206961b01c478c4b0b8e963e3257cc1dd2a112bbe09a94cc95db196440d4ae3a1de13a2570d1d311252b7622c851695ab216ca124ad3a46e0962568c31b10c512760a6849c8d5b1a8c71b45178a2e1ab2567c45905ee4c82563c7ed26852b1635394fc87bb30ac87e41458b3e1c5c0a24259833e11341ee8258956f4444aad4aaf80a21392521c529004d08b61168fd893a317ac34d418d882620b40cf80d927ce06324e6c027263906360b3914f289a009c8d68029028e0632165c2cb04b902060b48081032527063688e92937314dc278915d043612ac325922a936b14dc91549a38a6248a24c1c6a3158525162299154918b1dec9bc87a50f461a5c4629556900f051cab547438aa61e3c38194808e1314dc90b46bd88b2057498780271161057622c815d01de16240e046b78af615f48bb46b389f61722344c01b02ca4ac21adc15106b50ff62fd83fc8cf71adc01386b2898f17040dd44bd821e144a1fec6010d790f8e2a185d8839715dc8e441c78e5e24f2039c98307fa01cc25e81cb162a1f841c98733038e2abc2638ad507c62c6446e89d111dd0f8e33d83e315f1131e58a81c7155e0e4c4a28b19098e2be490a87d28cf7067c3f28451234a44142bd85810e864d8434444bd80e60ff40e58aed162a071c557920916321f4c88e944d28a62c345888ad50a6612f2263d43f11de228439787e11399072e0e58073938224642638b0507fa1f4c6778cb702be1e3c03945498fca177a039c1c517e64474a268cdf25e6339c3f2807319e5131e48c8cef160a0ff426387d519e648244d144c78cf624644da8b0480e71cbc2e985990cae14cc2518889114247d42ba918f0eaa478c2638549074a01cc384467b923233bc582859907fa332c0e287d317e65134a29911d19ce31cc66f86570a66482467988892ab219ea1fec80713720ff458b4a0f8fea4bca4e8c8a1139b463c9018b0c9373072c403c91919de2c142cc8807196e0e6467889b913a233cc3fa8773141e31cc21588e90cae2732507c919196e1f4c0e28bf3141e48546654a0fa5ba195c97a8cde93a324646778807137227423ebc7d72325274e9fe857b0bb1274648c8cb7160a07143e98bf3289a339c4e38c730d4e273c9018cde939f174439983990cae14cc8c784a3119a27244439334938f11644e34807923226e440349b5838a26d24e6d21b19bd26e64dc87e10fbe34024dcccef0fb633c2403c9b907f6201a4dcc9b912321f4c4da88b519dd26e648c89b915f2072c66549c58cae2ada403c1cb162d149622b81730e8a)) (q (ReplayFast.packedGroup 6 0x333666683f9170d3d764c083f9126125b65a08b43168a16dc5a4492f92da0fe44974b3d87fe0f9c1f98b7e964303148a146d997760fe459043df967e0f7c59e46d187d230c2263c4c720e641ec363907c898f131c36a86cd2101131e26390748d931b2436886d921b52c3636786df21b122665868899226a376a5cbcb51172e10bc594420f841e527a77bc2871de5391e7238e3b052e3bda723c2950526391a725c27f1c9615547484f59851a0a1479985552009396e72d8e8d047e3a5215ac2e90d4a09ac962842505693d5e15d82fe9ea70a148014f4f906e0a1c6e74f458dfa1c0c5b54f3d8eb64f844b84f3588020fbc5b04f2f8eb6135c4b84f2ba27e1592665c62722490846108825c94c74daca2d49cd81c6273252fc1972a3915c666581c50ae124a6980887325be0e645be42738b2209cc4944663819e3c72186c4f106190cfe33192ee865f3d1419f8341065e3caa51bca371545287e53187d514bd1f3e3e78a1e9e5b46249b94cfd8cb633f23c4d5a90f113c667ea909d046a384278bc35f06ae193c1ba837306e2010488f4d6996e22e1c1cc8ca489531bf448a408b811612a2222c34b088a27da669cd691765295e04391b2941b0d2c4fb47cf99a6283421587ce943f295c50f8429148938ce1af812306ad383e1d6839514a915c62b88af09acb14c493a4cd591922a2e97d8cd5151515c658d8ad9163e125e1cb81f911ba10ac24b857111dd2fde5e8849717c524a65918b27092e2cd2139c59117ee09cc4948caf16f6125c5ad4caf8b2219646574273976a09cc1cb8b7c99ab1f445444cd3885a1f3a658c579276532be39786fd2a3648d257fd2030ce522469f783eb1761197688e865d112232bc399815f162a336c66987d51aca383ca268cd491232bfc4488afc995f32c4ac58cae9c1f04c497683f48cbb088432e4bf797ee2ec43e88bb297ef1f545fb4ca5970e2e243c48b8a8f271e4c7194c278a5214ac2558828946f1f5455348fd8b2223f2430cb3110c22de21cdc1310b9a1cbc1cd91cc8ae71f5446e427397662d7459a8b7d0ae6217c46693010cb209ca3bbc9f113f227d45048a0118161dda508c5f3064d1f3e51b842f14210dfe39787730f9e1bf41bf92da90c3058421688611c1d24a6217842d1699053e020814e803b00744944c239846309c32d8ca4859b13dc3c382cd09261212166c02701c60b32619c50b27d2143232ec65d18650b362fa82cc9e2b05a482c909a9e1f051c0c58eed808601041af42e3886a0be41ac947506be0c7418d81e5090a4c74041820912460b8c16d863f25693afe3898e9a9d5f10d423c4d61828e3582755c8c714a139be737818a8ac31bac2b083569d37077c8ed4a6187da298274bc441116132b66568caf10e632c2744d4711e5939be0c785ab0142004c021945a898f1b0c83b4217a786131c10b4e3d835206ac72b4e3783be17dc0ec86090e3e0d5a715c54b2391267e352842b133e4232714c3f9274d284e2288a129c4b0fe420283ed199d359e76087511dd935860f2835e99a30e149b94a138b3a359cab244279426109a244c0b1091131fe1108c7e97a713d45e94c71809231c2483c419120d2b6e1cc8d60914f0e9c453438995b60e22640c3f919a105d60ba945c8b6f1f542db414987f20522128c251190103d6ab780f49047215441146898aa21a22309c2350c2500be11a802e81cb03bc01380e48f171e2c95944978856125a711cbe70b912fe659a83f917f1386634a82e90dc533e667c83f91769385e5c388c7166137ae7a1906f0aaa420a60bc2e905de305a6f3c6fb0dfa42fc48c4de1a9b6327a412c5ef104936963f089ce9b3b214450246b788b21adc2ee4c6d87f24eaa3efc7df18d91d9e3b987791711154e2a983f902621d9a675c1c516552fde3ed8bb486931cf41a44ba797620fe467a4b1d974e0fe467548df97ee0fe459948d391a62c6c3e88b1c8fbf1f643ef8a8c883f237c20f48d38fb61f5458f45b1874a1a8c3ea85b08e03166c4698701013d366e16283008e03017c031911a8b6316643978aef0e0216c26ccc1c91661363e90180a49b1b45fc3fa4d85855e29aa6c1ca5907f227ea6baca1507f227c2595cbef07f22caa648ca6507f227fa1c6cc91071935a65b78d69154d2ea688c8ba8871b2b941c68af095cf26ac289438995ce0e22453c179114e0e5465c4d73838a2f8a3a1c74317610e064f68381140d35c64f58bc5140935be75c902105063e4a554caa9160d31862f8932297572eac6304d6d97764eec6184d6b8d2a373a486c10d0601107e486841f19792f7e5378427884e2852486c90d17bd35a60a983528e872db41a98aa4826b2dac5d88aa3026a1d0a6b3d39d262916562ca959e9acb1744a7b48b1a61e22c26b1c5432a712f7e9d68bde862346ac1884d618e66482a6afc5a7252d355e3518a9e9a930fe420d8415164d34f61fc8a0085e70fe417989f29427106c5094c358d4630d445b93fa9a6f17e42fd878c9a430fe44fb4b558b6e2d52684c3f913a934068ce94f0884f109c52c4cff87f2282267dc1c5172533ce453861c99e3106c5914b2f80e62cba157c3f914090aa615482af1bc51aa65ac8bb30d522e9263ad3eb18e933be53a807513d5330e19683b898ab1a1415b8c5519ae1a6a521c079075d1926310863f21ea06f2010c0211985) (q (ReplayFast.packedGroup 6 0x26ec2a391ab080a04b42c881870996065c0d98435038a2f420d9c5911ae61cec0e288ef17d5065e265872f0ba610248d58af115b22acc21a81972a162bf4911877911de23cc2dd8575106613b42508a5f0a322c4c29e82d8830f465c48c91ab08f226ec24087cd0fe20034202812d0b221cbc2e984090a8e0fb496b88ef11e620cc0c38af115fa10dc559950b14be15d406580cf09424464589418788121cbc96b88ef07da164409881c50e7632b421b8be2825b2c6c1f681c519b210dc606400d88f2102424087f10f9a26ec8cb8919235607dc006812d030e2a9455186950265061e26584090b264c0c0b18bb116b62dec21a81870ece52920b1c4090d2a04cc5ac843507de35a2099c5cb095104b614c91ab232e246423c89bb09021f343f881f7001a102417486a5025a0e2ca2682b307aa40341358d69153104b623c840909021fc43e689bb232e24648d580cd154a2ec45bd8593260615cc0c388ee819b1a9417485d3232e24642a391ab0b961dcc34a87b311da23c44798d11117a1e5c9fd8e190dfa194c5bc84db15461cd42c9889d094212ec97b8b9c801b0cb42048aa712a62ed44a88bb316fa164c2e5869512521bf4980839902be04b409985af030e23341f7882f11ca217c5c5879706d610dc21a85b90eea0c4c59a8b5d036621740b180cd001907de24087f108f210cc0fb8bb507de2e2a0fbc479272a465c48c84810fe210248d581f715262d6c3c48b5883ef11e42199395232e246424087f108120ba435282b303ee247465242b3a5264f849a89081052e3ab20fbc6a505d211e42199197123212043f88409235607dc806826b15322e24ad48b8683ef005c23c84810fe24e548cb84392356185407883d50e3e3c5c0f281f702560d6418b884f0dc2031447b41f788f2102424087cd0fe210cc3b386a50f6623c44299197123207dc5c48873170d07de35282e908f2102413582b31e6607dc1a6949f22f935f6831935120011cee0af8187904e1cec4508399030d35de1a683d29a7f0d7ca68949112ce25c200ed07b003a41822fbc5f72a31325e6e98f5b04623db2646c225191a011c6478c93852e3e547b282311bbd089614a8c931c2a08946f64c93847a089c7ec4c8d802e325c64682311f2a25cc1438c931ed9323600b8f65052e0a1c6468c931eb5325e00b8ddf052e0a1c6468dd319270774a344c8f991a0a546de823d1d7532366d58e59046239824d5c0171355256614089589917322c7d58281208d322e14a82871ee531e61198e58845308fc1148e7698ab08847348eb91a5a0a041128e5b18aa39fa633d0d11fd208cc84f4c19852e3b623a2c745052a0a5c7334ae78a22043428544bd821212f256dcadb05160a5483d4adb9f560a3c7c14a53844217b432d8b9c936f09fc6e94985a0c2261483d4989a0f60a5c7544987802e2b9a4c2c2331fa126062028f3492fb161c2be920c92f30f1423c497788020fcc5ca4973852a0a5c7304969935e4e243ad4925924a25c2487d0fd23964e4a185c90f061631022d6c5ad0ed5256611e8dfa929335dc6be8d3e8ad75014997856a836b4c5444181b521ed186e30d8c189263092c9ee48ff88ee23fa493cf7705263a6247fc8ff12370a041428e708f8f1f1c73882971f6d1f1e14a87c691ff11dc45fce9d05263de23e3c2931dd51d167d382931db51c9e0bf8e4e8e4306040c28da8866f40241468e9485b70fe44a440978e8a076c0ef845702e60e1a046c08d05b626040ee81df1276025c4ac840307d226dc4cc819f1319025e04682db12760cdc4d981c5012e246a19bc08d05b624ec4c08851080626da16dc08d1eba0b6c1fc88f885b7465c0ec8025002a077c0ab82db066d159e4b785da89cf07740ec88d885b718242fb872710a21c92046c60903b2009400a85f703be023416d856726861f1c273456785b6023430481d90bee077c3f98721067510e630281dd03b217dc34d897085b710e404681d903be0b6c23b833b0c1217dc4288c7885b707740ec88d905b625c221cc1dd03be0f4c046843907fe24da21cc3e701190b6e28385e0811b07740ed88ff011a4ccc21c91c10ace0be4a2580e305b5159e4c4860503ba17fc4b986bb04d6109445f4439811a4ccc30281dd0bee077c4c3869b0d2a405a046c8ff0c0a07740ec85f7011a261c34d8971135e11dc08686d10fb6159c4c2408d811a262421c897d07da24c2046c9270fe21eac47f860503ba07640ed85ff12f20be417d89730d7625a404686a51f7208947fe49278faa21444c2492588ee1b42482c5ef266d23ee9a281ed009223da301c507023117d63c09516890f0a4c7b9445f991a323c64985b519150b5620283ed0fe2325a046cf99050240a2013d3731006294c0f84023801e059ca229507028e023473740178bea005c301869b124900763a89082802f009c29b8adb124e319c00e8905090e25dc16a82c9002e117c56d892711f64dda00bc01700461fc4064897e91f72b6c493944111f5319e75880270fe2319a758c027289a23ea56dc0270a6e1522482c7cd18ce009a47dc8fb07f224124bfc97f20223ac2490c5070bb122e627985eb0a15061e4908adb23d204ac0fb86531172061a7b1c5a529e12b4e1378ad2961b0b9c58686c88da31b447db82871ef11b46140829520a5025e04b890287bf44cc1ef83f90da1) (ReplayFast.packedGroup 6 0x2a745b285b117390c7e5d18ba5153e0d4c5b3420f8a3a221c45b86e50dce1aa20bacd8d223a1b240ba41b78a3206ea0bad19703b2150c2ed91ab074215dc2bc857d229e1b5c316879f0f3607c4107896f118a50cc0db8083111a05d422d420f8c5a07c4971857d229e15ec0ec83a10b8a06ec06c80df00521a3c18f81f710c6257c4c6820f08b5218e568922f08b51b5e2a185db0afa0764289850b262e1e9c2e2883f0ada0d3c0dd886301b226aa364d1970dd5131e2638b0d0dae1b22474d13f03e24c5ca3948e582da045c08c943100be26aa458c8b116fe0fbc5ca48e182824a2a462d341117f076401489ab117d170e2e18049117f014428648b187f622be1f08b888397072ca78489da8ce0b92448c43322cd21862e085c7016217a48ea818a882b105491344a1996e03241fa80b307b1008e25080230e19201e0b38807031e295c0a080e5230200a242ec60b0ed52156000827f0502352a429c10923a915962b28334906b0a3c76f483395f60fbc58d40c185260afc1468d4b01821d6c46c84810f36335c7579466906320c474f827f1d1520c614682851ffd205e40b828d04fe36ba417ce01050a370240bc8171b61206e90d8672902f0a146f747b399de28ba39fc7b30e7e41ea3d9c27f051e411a3cbc797051a0a3c7688ee90aaa394a3c4c78910151e5e6f5829712b91e267ac8e4b12b91dd600e8287201e40043a890088ae33c6411882491fcd133e2b6863127ae062a15fc1d90fe2465446485e12b0a11f424085770af215ec2be84cf0eea110421a82c7057e19443c487a90f4a1dfc2b84789ab0a076431681f10716004400987a3034a17ac2b84775a7de0bfa3b3c37d228e0d3442a4741a1760a1c817473f850e402239dc43322ce55744754737818e0e82191c127079e516c1914017802e2b4a073c01701cd1c3600b8e9688ab005c22a42e3802e0b8a370c01711611ac600b8cc08cdf005c4574669802e3122333c017156d197600b8adc8127005c0494641802e2b3a12cc01704b1051600b81448c2b005c462460b802e1cda2eac0170cdd03ae00b80ea8a2f005c28b45bb802e4c6a06bc01701ad16e600b954080a7005c0294573802e248a2b8c01711c1146600b923689c7005c57c44db802e20c225dc017129d12a600b86408943005c8494485802e1212076c01701d9083600b820c887b005c2714439802e1d02217c0170ba910ae00b8666884b005c93243f5802e205a1d0c017221d05c600b81708737005c334438d802e1ac21c5c01723f50c5e00b870c8627005c8d642d9802e1cfa159c017222109ce00b911283ef005c87c41b3802e182a014c0170051061e48d88be826b55b4444400da7de0032078c1ab1dc10036901800d05f203c409a82fb232e24648d58187026206cc70e88c90bca10140fb421b9dda30b432794d083ef0f544ca81cf1ea242949b481851ed638ba0d9d203001a0be407883d5026a0bec46486730a8610144ca81cf21b60a5414381b2839f033440d41b39f5a412489f81978d1e30ca0c3d203001a03c417391ab030e2c4c58f8b0f0b6e232458d4187880a04d2078d2030a7a178400682f9232e03c209ac187223a04d400682fb05f20b9c8cb846522fa232497993ef0afa19cc52987cd08ee03c41ea81b3032e1a4c54386a50dc642f485290e1116e10ac21784250686389c0e7883510e2101c4968e1716f106ce5a98b5516b1065e35290bd21b610bc21286951712460c59940f1a9e603c4427829c830f447409a800d05f60be41739197123246ac5488b370b261a948be88c925e64fbc2bd857d168a25b423b8b470dfa4c9c1cc89b9070a2cea0b1c3ad06fd04d6901800d05f62d245d0865b23562a9c03a917d1192150c2bc8bb30ce60eb484e8e130a66040c5d4412d967210045a340cd8cb233f2006d19712320034066840502c612043f889bb235604b462d8cc51a060e5c4cb838b07da1972096c16309021fc44dd8479235604b409a8ac9038a2f0c1c583ed186d058e23c84810fe246ac0fb413588f212043f891ab026a110421a81b2826b164417784810fe21f344dd91ab0ae22fdc1c5944d032e0f544c983ad20c503360068479081212043f887cd1376465c48c91ab019a058c09a8aa5168e2ec45da85930cb20eb44748767086e10d4219827282c752445438163030e18c40f893dd0022554447b41879a7e1d6a0b1d36b0ada55444b84135a356465c48c89bb09021fc423c8409001a03343e68163026a04ac9b48873168a0bbc34a8187009a07c42f7862d0c4e261410d93950439061e8cb91ab0c9e01046b1413586b20c1c09a4163954e2d245d982ef0dfa0eb48324135881204d45488caf154504d6204869502662d141f78b87086e10cc430839516f103360a9872319a61d0c2e58f450d2a24545a28b6b15460e8409a400d88f2102424087f10f9a26ec8cb8919235600340a98723030e334c3a185cb1e8a1a540668915170e22445b540cd8812465c48c91ab086e10d421980cd02c62a4a0c3c7cd07fe101416a8ae5194e32a421b8433071a0e6a006c47909021fc48d5800d030e07de21e8433080a06ce0cb83ed07e9065e1f68afc830f003424087f1137611e48d58187080a340c6628b1f0732266c1c5944d0996110466d899505d209ac6be4187a32e246400685cd08f2102424087f10f9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c3a78ec908ee1f1a395ce1d29a91a4646483a882c70e845b140c182c61cac06043a987421fda060caff01810c2e4288af90ce503060b180c110720ea44288afd15f2308c052810f0bc20c2c7c982931d710ea60b180c110720ea44d789a70d220c1417e810f057a1d144adc6cd0daa244e7d982931dcd1a460608839135e058c34887f3122611f43afc2b905fd0ea60b180c110722fa4901872b18464cbc5f983a912321d7c51048fb814a0184879943d04391d7e5f4932f18aa0a4c0d58faf1e8a2db2248c49100190ea618291ab07511cae2d288c922fa0c120b1c0c1107223643ad8685074205949bd816313761a420b1c163184105968b7885115fd058e32d8b908183058c0b280c10e561d6c342916f24064dec61185a5137645f41d08a468e572b8496991d326be2f743cb83a1047b246464e40c182c603049a2935f22061caa060c165074208f43af81ab01822d8a3afcdab1cc239740c282ef0ebd08f614582931b623a8411e81850ebf3084a208ab882cb05944288163074223ec4ad82bb05721d7c98a9231060a327c5ea89cb1945256e17e82ff28fe003247dc8fb05fa1fc44ad48fb857248c42d6416582ca23ec5728b0d146a51fc00689f6961b10140e28bdb149a45e40064ae595ca101454a4a219852101459c48fb82c60c1417e82bb0a86044a0b2cafd074205943fbca5b16c505960b191ab05fe0ae423e87f302ca1a469018c2282cb058c8d582ff056e169c0c9816902ca2ef40c58691191a2882348d1ab05fe0ae423e87f322ea0adc0c5812b15fa2ef42d386851c3a179492293870bb6140c0538c2482c723ec0b187f71abe062c5de89af15fa2fa470e92030a8643b48ec83051cbe1fcc2f2847718464d8c1e98691183d2bf6a2091ab06092be688e85a3232a0c12243c4871d291fde0b188fb2406150c18288c90ce6308c3fb934517ba3d3cad28a948fef480c47d81630a860c144648c230ce62884348c9af18aa0a4c1428f7282c744a4a7586910fee177c2ed89af0b4a1a4c1d487eb001a293c51087d313ba29340b18a4a87530e841d48b628d2353ac42885e10bb60c2c2d1867318461a449a28d6e8d5f1c24a7984f10d5e5252578c6852aa128460f681ef0026284256ecadd050e0a047ce4add9ede0a548184ad981664752569c03f008e062a568d12d00224b8a567d2931e792b366478225192523ee47d88d8946b26045b645e3a8161be43ad459d946a16748d58acc8b3b28d41d08c5d001a45e42f18bc687430fe44fb83f907422c948d5950087430fe456783f915a22a541d08b5f1a421674979917f223a1f34569459d87f21a743518b6f027616741814ad396d6273c5b24ad187f246ac4fb43a188ca231c1f083a0959f2d9ca268d208c1305b42dd43178c120c5a2b8c0710ae12b26559885c82c7172c0b1401783ba005a269c32d09a52ade20b8b96859b113c166497784423a222cac7d50b29248e1198c1c910f0ffc4bb47299e560cd224bc7d5092d112e299872886ff172c1bf4097812e112a37bc6f71245076e0ed8886926724cc0464ab39d3602323c5d1af01190c8622384f705660f5c3c5832103652a3e0ef86f3036515ce249857294fb1f4461a4201817208022dac7d50b69024e2d1809290fb154443e4a4187161e9250dca7d1436033c52048a7a5ce44da439c5a702ce211420488728c3b33741fc8b98871f33cc1c788a70c392a16000827f050e35ea52fc0731709229e4538b0691db23b489d4a5b87f210141ff8ca0945f33841fc8b9c93732e7c1fc8ce293370a1c6e1499780de00a24c9c34d2959261e878913c930b0d2c19d815302464ca21d4c72302a60fe40398a8507511fde3fb935b268a144a4b2ce3701192576a00913b0be24fe24a9c4bf098a37dc1408dd892a33f6485193852131253e70a82871be524b679b9355204d24a64948f6d052a408a494c281050e3e52491c3d117cd1e4e22391668e5b1cb46a5828f1aa11cb614582951af5154e2a987931c71154e3c887951c690ea61858f4b0696154c5b14317862e1cb21d3c3a9074e2a8a48ec57929e1105e1fc841719e22d7248dca5b151d105e232841708322fe2439d1fd10e523ce1fc93b091db0c544e148c5918a41d211ad38711da089411a82491ebd23b611293871bae08cc6e8430b86162592475c8eb051e0a546ea48eb9c160a2c6ef48c5852a3e02458cc6d17fd22365038a05141204cc3e94887815e019c014486387ea0f6a372c71306bd16b659e83a107da0f845b1439f8e7a16b21cec3f9073e0e74551430b865a31fc18546d7898612fc7084237846e3822123c239048e09047bd45358c7e14d435c46c985c20dc416f46a98aa200a2123c24704711a8616c946c8d23408485182891d71170e34881b28b63474c288451d91322882266c8b517a90e865b083f91929047608e84cc81a703c44e380f1250e4bcc07887bf0a3a034c1a9831f01b2076439b83a1261e014447b8107130d147607887bf0145116e71288b086a71a2c13c40f181e24bca18fc62d109d083e8b893650d4105d6289850d0c5a13cc34d40f1801a1f346c68175001e0044026804900a2010c8b89197223a21442a191ab0dae358c2e188c502261a4c3cf82e709da032c06f83d505fa079412b820f07f20ffc6f08bab01e1083e18f83530a66083a1a9cba11736) (ReplayFast.packedGroup 6 0x31e2032ca77080a27fa031c35f0696030202fcc2d11f6062a011c21d05ea11dc11a81d9227e07ac02f84cf0ece008c78781f10bde17c42f9806300ca017c11a812d03d6018c17a84cf1e1e07c431381d90046087423b8767057e0be415e82bb04a20c6414b832904661b0c74143298d863af218cc2971d7239fc7638ee31c8a0d9c3ca81b117c5094612883192176428c7f68f1f03560d9c0d88b26863306ac1948233211e0c6478943299fba3bf418cc1b113e1094676f8ebb04663a02032c21d05f211dc3f587f30b4e1d242ed85110a6e16f427a86b900ca0b92031c23505ea07ac02f84cf1e1e07c42f885ef227e087423b82f9190e03249508062813b0eb4544405f85ea08d415f913f03b20be402f8695013a0e04128870d1eae013402182f91e9e27b2128c4770702471c0df409d85ea44fc10e82f908ee01249ee8c8701924a842f785f100c70b9427a87eb11c61ae202fc2f905ea087411a812d03d60afc0ec847705ce017c04e8049280e4a843708c6700c61fac3f985d7240653c4556405f85ea0be497f805e813b02740d589d51b9e0d341be89f9072a08b204ecae51d75018e12890ba80bf08d409681eb05ea44fc10e82f908ee010c9eb93d9014a027402f805d00c617bc2f885f30c62319c26e87eb0fe6224c29d891926d21ae409f82e50b1609ec39d874883d70bd45ee935b26be2ef415f913f0fe6224c06083ff123210043a1412d85ea08d415f81eb17ba20e41ff812c83d70ca417a82bf227e076410e82f908ee24243f587f31126170c3b7870d0022010c02481eb06fa0d6492a949104f63d3c9b38acb08422aea0f5c1d905ea0be4484876f0e1a0124021801108ee4c3c89f88931232087415f83290fd6170c1a781eb063224b4195860104f63d3c9b38acb0843108455e492da42656341648f57125a3d3c59989831595170e1a6837d0b86288a484c2f5099e3c3c17c821d08ee1d9c5118329057e169c2e1834d1211170e116869514610ca617a85c3177a0ca417a82bf227e0be423b87cd099e31ec1ac812b12321fac3f98143142228c434a948e942344fc1e989c3190e1442194c32906c20bd417c8a1100aa0d342e18f0f0b4e242690192a28b870ca417a82f90fe6050c1cc89d886530bd410e82f908ee2ae418cc2f505f2288c0f58bbd03da07bc00985f30652231c3b741eb843a11dc17a81d905f21d9c18c81eb0dc21dba0f5c1d905ea0be40f5876f271e45840b982c91eae17142e389090b852ae61be8a2290732ef441c8ab91ad630a2588cfa5052a4342586d5370b91265e2c1857f0aa2265a4b9c5790afa01ba374d09f052a3e4211ac6e905760af417a82e70fe21fac3f9823512e6175c90194f105ea0b9c3f887eb0fe62bce5748aeb880a25b2574cc4b18a2315c2db8c5a92e714b4901867312e60a5434a81cf1f4925ce3398aad21a108d63f987f1043a0bd411a8aff18ce0a5434a9203019a3e9211ac21d05ea1ba43f98aff046a0af44b98901134d25ce329823515d224044b94ae9846608fc7b286c31ecd1ba656087eb0bae1fcc3f882f505ce480ca7886730dd10b06783829505812b0e49482251006325c11882871ec92b065608287052a3dc2560d04105023e9a401cdd3050e377a160cef71e0d087616082c3056e0bd417387f10fd61fcc90194f30ce60874374caad191509467168f1f214606c40c289d6843b0be417a82c10fe21fac3f9825124060e5c89f8893058653cc15b82e7043a19cc5568aaa843b0bd417c89310dd232dc2f7821c872f062c1cb8bbd099e17bc1a68802956b3b6c142904084a30adc17a82f924060944a3e8043135d28ae06480b121e225663cd89d091f718b402681f085830b0490188fb2882387247dc2f505f20e5e2d388fb03e646646af914885830b0416182b705ea0be423b82e70fd61fc43f98e1d27aa480ca7988fb155a19f451589590e520e5c6778dfb1bba0a149b28dba8e53166c89487290a0e121a515c14314662ad40c28e2f0d4628aa55acac30b6e2b02556c1cf080a294c4b64aab95563a5414b904695570a1c1428ede8dd30bd415f913f056e0be4a3d804927ba4d6c2f885f30e761e3443780c9123246d48788001050e04fa33ed021050a0a0475c93651f250e5e34987cd0e960eb41cb867d271e1fc490194f317d2522ca7486e9116e389c5748ab5155616dc5564ae99e422ba45758b1f0dfa2c62575c5b724c229da574cb130dfa2c4233ec67d15e64a2457585b724062ba2243c487050a2c3259bcf6d05263a32599c2851d792c9600687eb0901181e82782811f65080605c868f036a08043034b1b9a5e0a4c6a84afd8a961a4251aca3527c22bf2587ce3f050238ea586c2811cd12bf664587530da12be634789610d212b966de82311d011d363a68ee31d721d3c772474d9ace1d3462f49cb93960a5c142946495073a3413f8ea0949309fc7544a358f8e269c3a9897392e63aec1498f949397272c74682871d75272e4e582871dbe1d4c77549cb9d2a1d4c74e47f79d1a0a0473046918d1e545c8a6827484a7030417d8be9265e2fcc90182531492292c53986571dc60a4c7d742538d22094c1d4d2030e55094e060869107520bec129825704b6088490192a50fee20f634a8a4c8fef1fdc0d589f68fef11946de8e6b1d763a047748185150620f443483af0772)) (q (ReplayFast.packedGroup 6 0xf42838db506ce0a840ff8843109621ec43b8db70c22123c32f803b0ea236a4055c56d1b7d00f601780070c5a0594125825504ae0bec011847709ca00f46da8d0d00f500f61b382a118ca451c2ed402f800e18b40b2825505f6017c6f98d0b050a01ec6d9400782ca088402f8477000e00f40178285035602ac80e84c329724e6c64140aba036016431d84650a06474c80f832d098a54ac309880d101e08bc3fd8871204a080c18f841d0f1e101a017c03d000e059412a825705f6017c0118477005e001c316816505f6017c0008e8d00f70124515402f80f63acc1df82a1270a3ad428191d31d6e00bc51c8d771c9d01ee283850909ca01ec054c4c50dae425203dc0490c5a28f41508d81145500f6003862d02ca092c17d805f26ae3efc6ac81e5050a28ac73b400782ca092c17d822100be008c03d800703c606144a5802d08ca06ac1428fc10a06474c27e8fc3065a01f4262880f102202ac3fe870710d23bec06181cd077202a40d78751095a00f47e441e382ca08840c2807b000e252c016805f08ee119431d805900ee203440887fb10d2248c101836503c6474c661874b0ea20a1481a90150f3e2d2a0f1c285205501ee0c28165044211dc23285070a124c64196807b00b208c411a83b90e961d440f1423590ce21ac43d8813297201f4856423186ce290c49141e38a120594110847703c600f44a590b083c7141c23b81e321721b3486141e3809218b40b282fb03c501ee98c832d0a12012428381850c5a059412582fb0442119403d823507721d2c3a8823103c7078c515423590ce21ac43d8813297201f47f042319ff61b347f5407b8a0e140402480230cfe0c7c3f383d50d7612ac6e68528800f06140b2824b0442017c011847708ca001c33f831f007a1f9c35d863700f63a141a187510772219c435887b102652e403e8e7b0a0639f203dc18508ca01ec7668e8f06861d441dc886510d61fec409912700fa390cab48ec480f7016423283671246210c423887b10d252e41d783b7065a1d448e98ed4800f06140b2824b0442017c23b80071d1e3a6473982ad114a4e1442388491d2221a4409850300fa08c2003c18502ca092c110847700f60594125822108ee1fc4003407b88ca3a0c765805912460d9c1508847270a21a476983af065a474a003c0050cee2fa40c282351cf20efc15380071cf6140c3668e7c800f130ca5c803310f221fc8a2881504da001c03d4235830a119415288a5270a211c4248869102601f411885031d860d9c1d783b7065a0d041a1874b295a4cbc72a423188ca3b3c76291d306ce0cb41d74229893e306c0a8421d8242054210cd08f030a386a106c5f32871063e1a6821882cb008c17f812d8fd6003202fc0230d1e076423b87f10fd6124490192d305fe321c04e80690a22095438481e7093e0f5457e820d103a017c01184770702101407b8776813b1a3c56885b080c7167c564405fa1ee1ce428c4023804614c417c847700be027403187f114fe14cc9018a76813b03bc5e081c10b8a4902031c78f00be008c298821d05ea0be423b87cd0fd61fcc8948695123225942dc8063028627cc4ec958b1465017e3f880230a620be402f8695240629dc2ed85330af229fc4da82c92231017e02f87f30fd61fc40118531043a0bd417c84770f9a018c096809d29d627b2096c7f30fe20be43e6847705ea087401185310fd6018c5448a8d0e5e44a43e985910cb20b9c3ae88d5117a1b8c34e86a329e629fa031d1290fa6018c096837f080a2822096c5db0b46169c3398cef12ee0294709406380c6176c2d391471c1e27aa031d1290fa6172c32c85910dfa0eb4a9394eb13dd017e011853122521fcc3f587f105ea0be40a18a311466282c40294df0fa61a542e5891502560dfc2168181144650f44ec4023831e018c02f8023043a0bd417c847705ce1fc43f587f30bae07ac90194f1014a140c0b292d3025a1dbc556938682cb0294a788165155a37ec1428dba82cb05946778659090e19f439488fb074608c40c28a871fc63cc47f895a5103d063e02f82f505f2063c6c780ac831f0bd40118063043a0be417387f10fd61fcc0f592030ae21abc0b2c9f3080a2ba2096c2bb262a2f92031d20305f20bd410e802300be4d942838cb7241e018c023812d113227cc3f9912902aa1fc41ff8a20825b0bd4339916b0fde3872031c2f90046140428392a11a02008c17c92a1043a11dc26b82e5007a0324283805f05ea32dc907936502ca108c1a5920322da147202fc023043a0bd417c847700be018c56984d701924a8428382e509ea142401e9581025a0594436818b067230e42d584e10b0e063a0b2c03d06de0d7c0b285830b02153c2df84a119a1059633f8a2b0bd217bc3db86b8825b13d48838529067232c2031c2f50046017c10e82f905ce04b415e82bb0d0a08a43f887eb0fe6169c0b292030d364914ab0849b15e61a149228e1d17d24e1c62a833900c60a4c13d93c11a9e22cc46891b90e9108a690182f50fe21fcc2d381cf29e208a42028a5284531fc43f982f5039e1fac1738aea825b008c23b812d0fe217dc2dc412d85ea008c02f812d090e0bd40f5c7f10fe638742f2412d85ea008c02f821d05ce04b43f887eb0fe6169c0a194f12406195c5768675189a29f4623412d825a0a4c1428b3704663d6a096c7f70452) (ReplayFast.packedGroup 6 0x11ca2d82d480cf019c901806d8a6e53cc8948b7680cf387409e94f280cb11dc0118007005a1fc43f587f300ca480c5e780670096011ca21806d140e1a546e789d480db0554543898513ed019e0329203179e301c65b886f07aa0bfc06484d7016202d450386950c0e2fa470e802f0a0e142439585770b3625bc45c8263150e05443c6821f295e2832032c3d505fe2b4c2d38a570c1a53ec01780652ace05640b58d5f287a0c24a2b825b06fa048c01480b315ba0b0464581b11811019630694fb0eed00be28385da805b001c011847705fe00b43f887eb0fe6480c2fb8e1d00ca169c2dc94f1037a03dc03c8777005a1fc40368685248a008c17f80650b4e295c70e87cd08ee001c3f587f3240653c40de8079043e17dc2dc80f70bb614c40bc872b04420ffc03d8067005e06ac696402f88ca00bc2028994805f35746c58d39005e364a03dc3570b3a293c4cf845e80db01942d3802d0fe2387490194f117d21fcc3f584770046001c17f81bd00f21d243448a570bee1cac10f8263012200a425885b901ee121c8e8806d0b82068c1ff82d50b16225c41140798bee169c52b85b929e203dc3958e1d02d6357ca1e945701220df41c281230b0200a4033848723a2068c0368077880a2982036c0f7180e30246058e491df20a0c78440678d0a1bdc31e4065805a480c3f887f30e56001c23b806700ca01b43429245295e2614129406d890e0f4c4489331130a12e452540658046001c01687f10fe6480c3959293090e019432b8a05080a2a22035c6a50d4e2a02033c02d0fe238745f487f30fd61d24901872b00460bfc003847700ce098c3808ced150e44b410d898500d6027c009832707a60b544fb406b80360c9c1e989811499019e70e8be90e9217dc10f806d00d6003c00d8067223605440b88a8706be111202dd4c104c501563e5929d2a2d00d67ce82931d9100b601685d70fd61fc40038035004611dc02d84770046001c4d7805f0fe2480c1c0869500a9017e347829f0e7244540da40558fe6001c4d7802305fe11dc58d869100aa452c3468c61040101560118007005a26bc58d8691006a244c23b87f10fd6175c02d931507021c2402a405b935e077417f85b914ae258c3848e4700761a544898055880a301a01dc957143900d601187eb0e120f52017c05b046100b60038023135e1a3c287400780be059412a8007005e253c23b805f02ca001c0168255049600bc01a863b0442119401d8dfd1bea0a5c1b38daf00aa01dc0ff884710d20ebc1d88f4f0ea215b46ff407780be059412a8477000e00bc1258035007637f46fa82971b5e01241558dcd133501561968343107e37fa01dc02d04aa092c11080350c76119414382851c3636f41b382a1077e01240ff884710ea10c40d88dcd1b8d00d66f682871bc500be23b805f02ca001c016824b04aa095c17d8221004600bc1438285006a00ec7ee8e81030a01544a58fe480ab061423291d30a0a0cb47f4807d102221a41dc83af0ea20d8c7fb834f1fa500ee142828700b2015403b82a100764e1419683431da220fc8664077843200f4857405580b2474c196803b0432015403e93670a0a42d202ac63b08ca203440887fb10d2080c1dc836106ca1d448458055218100ee232803a806b0a141438fd9211e3aec15083bf114a254442491d30a0a204c84f807d147235dc7a7402f800e017c23b8165005a092c01790231f7e0a5c74680350daa407a01ad01b0a0a40749c2822f055640942918f00805f001c02f847702ca00b41108185006a0164017936720621b548168505205600f626194b9006655ea01ac00700be061423b8165005a092c1108fc7052e39cc4a58fc10a0a1b547e1402f88ca18ec02c8367276a08c4421832d06820d0c43d91d329723ce42b6903a805b092c12a8257044211943a08009005a3f148108aab009200d401782ab1b9a3c1201ac32d068620fc825402d88ca0a1c55590a31fda0a84017832d068620fc86e40099c5a0a1c6fd400782ca095412b82fb00be18b400380091bf6344c142807b1b750026004800702ca095c17d822100be008c23b8035050a00b402c8465205e40840d5818506ce01dc40688110ff61c1c4348331039a0ebc78281af065a51bc9714035800e18b40b2825705f6017c01a800100f63a5201ac009000e059412b822108ee119401a94ad2632394475c8ec7068200ee150802e806b001c316816504ae0bec23b81e5006a3b1c6c88a2a806b05940f2832d0012001c316825705f6088423282a1005e3ae46c38a2a805f01640c28367075e01e40fe4009800e18b40b2824b04ae0bec02f8fc51ab60a1403d8e7e800f18b40b2824b04aa0bec02f80070012341c6f1828500f636b2004c02f000e18b40b2825505f6088402f8477007600046fa800900f636ba004c36708ca06ac01e832d001215b41a68dff1be21d441de8819271900261b388371b9208c41d7803500124a3201ed4ad031620dc6e48341152900ee142802f000e059412a822108ee00ec31d846523a614241968db506ce0a840ff884710d20ebc1d887210ea202aa01dc02f000e18b40b2825505f608840f0802308ee00ec01e8ddb097e36dc687807a807b18ec23285071b6a0d9c1df82a103fe211c4348875086206bc0d88da728de4b8c1968657076100ee31d802f000e059412a822108ee))) (q (q (ReplayFast.packedGroup 6 0x499c8bc9169045e54a4a5091a5288251dc949921b27de1e8424085e10a6e141c15094150ada0b5401c82fb8e421c9c6d942d5850a20dc01c429d9c8209fc71f422f845e120212cd36b237d08be12c822f053a0b5449894070cde177214ec2fb05390c6618c90e90ea2437a18cc7530e9e437214ed169243608bc665800723b2073412c91790f8a110c9a192f3053a0ff438f8d71130e272a17dc7c122e90b5690d87c324e24d0c375422f839a096411789ae84b31a6c42787850f8508be0e6917922d245d422192f30bbe14dc28380f70da20b0450d87db007507ce9b98a4a839b499c9a987c9088631f20cccf4f10650586365860681cb0fe40724157944a278209fc22f051a0a4c6a541398d1619fc4b840e59b060fc453640bf87de27ea026c3eb08062dfa01cc03913da10144ea4039807201344f78a0313c251dc4ed90b713ae47144ef81610fce1dec47a83e713ba54a43d286290e1e1a5c16c921b0f8627941c6819913cd01364ea83f913c61fc4026885113d50136397804d13c21e0401785df0bba486c3d1858d13ca1bec32b85370eaa2da44f3407f88fa015e0118478809b0fb44ea40399a12278a017c02f0f5600e442887de807300bc3ec87d514d500be3d58cd50faa36743ea8851005e0ffc525402f805e00c675f84a8805f1eac3ea958313d60fb450f95a11789001e2a580071232480c018802f04aa042419c913c805f15dc2ed81f30062152c2a8810d236a00c4024802f000e07cc2a5805709ae3d3a018c039005f15dc01785810b0600c447d824b295a0d341c1804d185a07642df8577027e01fc00080bf0c32366cac881570f960732018c031000e152c0e187d2806300c417d8304806300c4616945f0aee07948be83011162092c61681d90b7e15442c1825901ca04e2018cc2d0c5a4d1401881f4827301fc05f40078aee001c16a85c1027230b4a2f85bf0b7a160c17d88b10376366c44142fb8aee45f2003c0070bb90be602c803c85ab04e40268c2d0a9615440f98150839b17042a88583060203ac20f41578afe16042c18577050a34a205fc5c10b7a02fa03fc24b04ae15fc2c0807f26a6194209fc5810b0652b41a688fb04960e0c12b856d0b8216fc2bf93ed07b64e7c03f865125a611843d140bf817e265a09cc54b24061bac2de8511027207640248287000219e4059813f282a265c07f8c86827f02cc33c804903b217c48a58853132d00e62a592030dd600e209cc1390a96480c375854f1b12055c09f86310f620d3c392883f1a8616fc3d283410fde07340b141578a961544026834d02ad04e62de854b24061bac2888139009207642e085bf0aa215fc2c183db05aa19e405985f1005250546e6806e82730be400082fb0ada0a1c2c08577280e1dac2df87a705f200042a58d7f027236841e08cd907f61e445eb80071b450bee17c8001280e152c90186eb05f6517c1438d951b12350c6bf8d971a2a130c0c183c115ed0beea5f835926950be602481d90cf202cca0093710be250544cb42d58b8216fc1ed83d705724b32155c1e91a5e0a3c69141e9851a0a5c6bd41cd9a5e06b46a141a78b8216fc2a7855107b20f6c224832683030604000400b8b02160c1c18d331a4e349468f800b1a590606142827f1a45015e48c8b0507f22a82018c1f303d20124028804d03ca0aac16a80311a8a345c699817f034e07344ea40318a96246402b80310aaa06041a28d2b034e2a5202bc5810aee346c6a08d05030a0a344a4802305f6095c6a3876500ae27aa16ac54b0a9e16042bb95030e4a1fbc3b6825709010aae0f2804d009207cc1558d0b1a4e35040d3817f02c60fcc54d42ad84ae1db2155c1e5009a07cc1558181030a3412155c2a708de0ffc54d42a787422b7a152c57712410a8647f848705420b1c36581e08543121c07b82830ea6286c14fcb0f050a0a7a141c7f7050a2cda118c2811a39075e1418f6f052608c20eac285066d074e0e981d503ae3ef214fc2931de50a0e142823081af035c7a9426d851a0a14800425184a23a62129ca491d29094613f8eac848b09fc74c86cf1d2908d606b8ea284633a3c1408e62845f348c1458d1c84370af441442198e9a0a4c12282191f761d4c7d742198ea21d3c7d8420385263e02100c02319ce52f4aa441ff851639920fec8d9267a014402681eb8f1224620f1c12702420d620f0c927050a0a0473641cd85f62c920dacd57154d05c66ee82811bf505960b8816502fe26dc6ea417185160a0490241659e5209fc793415982b220dc13f8f3f030a372a0acc83702fe060413f8e02827b0dc410f84350655018e2fc85ef00c5048e147877481af0a3413f8e8e818709244a14065825a008c46c806501221e7c28492450d0221542f487f328862a1a03cc6df0d9a01e43ab40ab93a21e6c89c409180ca008c09687f10fe63874033937f00f7480ca6a406780ce008c46c850729d6194c9018bcc80f30a047c340678046236428394eb0a1250943f981eb26fe32dc4378067236a483c1af84e51845019e196833b22620d2a032c971004704b4011402d809e035a011c02d000e008c3f887eb0fe6019c03283ff06de21bc2358079012201ec01785a70b3646d4a68807c80f711ac03d82c0812302cc96684d724ba17c40259443286e01f62028a4c80f7101401d4079800e11dc0b89315271e) (ReplayFast.packedGroup 6 0x15c00c8235000a2fa496986810302216c09383c70655006602b806703d644fc10a834d004600145f48e1d25a61a040c0885b024e0f1c51f832b034a0dc400c812d14ba480c9368bfc82db110451f8c2b02d908d6644866b0dd5035e06b823483d7019c10a890b069a02440f5421580ce0244971933d295a474c0f5c02325a607aa048c56d0de60d3c3cf946b23a615aa033c02300ce024401bc8d90eb61a1401b420195e211e2048c023012211e49fa80648123008c23c802312e202cc396806712ce0f14710821512561a349f08c13284e0c8c9214067864a008c09b87f100ce53ac28388d9027e1bdc46d83cf28cd019e04887f1025a1fcc1928023130a480c39580c100ce4dfa060c7f30fe2480c395802308f238749fa868504020302048c35f064a008c23c8bf326d62bc40484325804625c44bc802312e21d6c56794010c024f44192427d84fa1b049754117823603ec08b4289838a2afa135cdf7051236da11fc61104d5027e468809e84674e1c11f8232891f1eeca7244898f7e4f147ed447d9c264e946eb4477800e261a235c8b5165511869dc8bb888bf112c09bc7eb026d112e00689fa874b012431381f4873b0e745c983a5153511261fc82ed16b51116a7585db0bbe22c42d287cd1551005e0cf844d0926005c1ec443f94b6221c0b144318186091a075c51901d509ae261863b04d6197a216c83f11ed0d1e1fc834685b318a43cf851705b255e2124c5830491109e271816c86b72164200402590a2100200ac1df002a00941ad442383c21b2c2434401880210841fc8cf7267600ba210c40108421f645d9442188022e4a203d21b233614dc92b929488031f843e684008807141c2ef4401a5e60ad21f5c2f105690fa60ec81dd12e10f067658ec70d863b221decb1d0a6626e21dbc8c5051e0a2c7d3420384063a9a1d8c65b19c10df688287c50cfe0b6215ac0ef05690bae07788b0856b22c453782b510a253ac53585310b4e53c49018a670b6a299215ac9fd0397101453640ef93fa03bc1f68a5881df3aac4fe81cb0fa60ad41be83b1076e1fb45358a6f01de169c0b388452ade20b4a7584091476032c29882eb11ba289c478951f11162994a78844b14cd03be1d889fd03961f4c1db87ed14d60ad41be80ee876f1e048ec87a300721bec1db885114d50ec615a8a6f13fa072c3e98a6d0806291c1d88a6b14d20f044fe81cb0fa60ad45378a6d07620fa453543b190e6562c01c42b583961f4c4fe916914d60ad453680e50dfa44bc01c91bd2212233c2e787cd0b5e3aaa15ad16914d61f948ec83bc8397072c1f58a6e8397072c20088c714b1072e01787ab13fa29442038a5923de072c47782b511420ec421090bf0071101e3d58407056a108cac994fe88474d0c1f487f4884300bc3d586fb0e2e29ac3fa85af23b200e2203c9fd07fe291a200c7ab13fa072c1d891c300710fae50983ea876305e41d843eb93fa296407295290e36072a1f4c5a500720df45368a6f0ee653c49018a6714ca165c52888c711610f062a38a5113fa0df45368403148e29bc3b989030b4e53c490194eb14ce299429886a30f5e128c2c788ef11e24a9c8fa888b142a48a437f80cb00e244048f188070cb6289a1d8c37d076221440778a6a877b1f4c01c87e52a521bec1db8a51241222c21dbc8d72212233ca1a86572436324215ac71b05690ec653683f113f9039607289fc856b2b1c53594e113fa00bc5f9910314b2072c0a580ee83970fa452340ef93fa00e445882b514de03bc0e58d82856b1f94a9492092686486c37d8a510fa6299439981310b9a156a077c8b100721de49018a650762299ca78853709e215e429480cb01de0ad451d43b18e5e174c2cc853309461a8c44491a7114216cc0bed18f02fa15d20e5c731033e231c3c08a6f14a2480c0e58a65133a299a07cc76101f10ebe3f294848747010c557407580ea29e21cac607050e0a547bb438f884e4f245ef43878f4a0e163c095368707200c14a82811bf901d6519807500710e061c7828286ff0a54736437d805e29ba1b1c73d09310d86024913d1b9a3d1a1a2c1dd04e21a821a1cf61052a3fa21a0d3070572263219dc74d050a18e219bd0a9052e3b02199c405167d00d601a8297052a398a198d13b1c450ca602488e8864f44fc28942d59aa635343d68d54849335341c3841e846708cc1248dd085430a8414b82871d190a8681182851d7509ae456887b297108be09b85df121a1adc2ef81370a86476445841618da6058209bd19f026d07ce2bd83e2826f4bcc09b9174839b154c0e78008826f45a411785f1039a07cc221843f026e1b4449485f324ce09ac51a874f24361e843118fb509a64dcc41e426b826e110c0f9822f0be207348bc91690bbe14dc07b8a1b058104de240843f088607cc11785f1039a499c8b482a128560bfc31386311396079c12a87ff149604dc7a7833315ae09ac57d42a1a3b208bc318952909024d0c21f85f324ce0a82152cf1f050e3c12150c00722d244f4437832b21e209640b741cda4ce07344de827683e708bc316862909361a648ec926722f245a40f9886f0a020a9424491b50b9253440b741f3845e188431686290be6499c10c84d322d220040f9422f845e0054012808d0f160a848ec82d50bee4d740a842d583b207741b789ae854346ac8cb8932845f)) (q (ReplayFast.packedGroup 6 0x476409b867300fe120400e825b124a24a41c1818511a504161d08bb681f70f540f08bab07f2301a03bc2650416099c0f382b30ae501a655a8297050e3a4a033ce130982425a032c333188501767cf8dda803313cc034400b92c22c32002c01900ca04b456c802308f20014011875b00ca002c9eb85f1025a0064aa89203067100762f89551017602f457c89610b92110ca54400b825a006403b8c87004611e400c800b05a610d4032807727b200144b5812b1312017404d806527b2001401187f30fe20074544405d8046019403b93d9000a11e400c800b05a610d489d8443088215b415587f30fe21bc426385c901760694aa8801b024a052c95784d48017008c00c800502ee002c9be82ab004611e400c83cd07961a3c2e4400b8032008c23c806500ee002c021855d0ada05dc1e58437069e1a3c00283e900ce02e402e94bb01f600a408281290b0e149a033c06500ee4f640028067027a04ae147816c80cf008c23c806500ee093400580430aba15b40bb843300320d3c002812b12d6019c0c78e9f1cea39341b281a91699063e14b8fd120ae06ac1b28b4c82ef0064347800500464f8413a9517055645320b6c28d1dce1b3c76f406780ce0a4414b85fc80cf0a6c2b4400b8032019403b824d004611e400582752a7a228c05d816d21ca04dc57e846300ce2be40b594ce82db006413b86012a2e09d40118479000a05b43d387f3026e2bf4231806704b105b600c82750176545c347833d0b061722005c02308f200641e2800500ca01dc095824d27b2008c3f9812d15f207a4005401d8ea20074361908480ef008c00c80050eb60194059812d23a901960968077000a008c032875b02da099c23c825d086a10cc3228cb7043d05b603b8005004601943ad801927c20b2c23c414b8fe2510ca484143938644ea03bc7f30032001401180650eb623ac23c8967025a52dc56d84310286480ca384065825a00646438023000a0064032814b08f101963f8802308f210d414c807700ca281a0a5c2ab15f104f600c812b825a321a091c7bf07a9036614782871e65027e13f8dfc80cf04b421d80668033008c00288f712e22a141f48019107e18c41a7856d0fe604dc09687f1227a027c0589491105643c41398c72818302bc95080d90051028679d827f1e85006600c8023000a23dc4b8809fa2521414449409b880a0fbc22f4065880a27d421a80be8033008c00c84790812246400288f712e2012454287f3026e04b43f8811d227a32dc43792a12406466c05a90f10a1614c42eb809b049e189c1d28c61298214d433682df0bf61e3421b8433079205dc1ac812b00ca0ba45ab40658046001447b897100924a8404f806481370014011897111ee04b4901913d0fe21fcc23c809b086e132c0c782e926d62f3c3ba81988137008c00288f7025a25c408e913d016a142c2eb85312336480c3f881370fe611e4204809b0e7e285c44681c500ca00e204dc69502462a22032c88d080a2a245468a770b6a29fa00cc9190046001447b897100922a143e682bf27be006409587f3025a44f465b920326d602842f4839704561dc40a18775051e225451840198046001447b8971009207b489f93df0e7e0d6423c93dd0be617c42f787f3026e04b48cd913d196e21bc95092030d7205b419c813d03d619d47a7818b04560b7c2ab40058296026c00c802308f201943428af126d61fc43f98a87000a137c1ae80c080cb1fc4032802311b218b40c0814b1232026c3f9811d150e1e244e881fd043905e614e82851dfd052e0a5868502f21a6c922849a82f3008c00c814b17a6152c3cd88c328ce0f2c23c414b80ca008c0a588d882df401c1428ea6829744a428188928137052c0328023013622ac46c81d302dd052e04d80650032008c0bc88d9027e1a145e987f30fe2480c391872b17d225ec9bd814b0b8e02ec31e8af1292e24646118703039d052e09b814b0b91074e05d820082f34b8ca56951482df019404d80190046236409f8bd30b9205bc3cd8be902970cc41e6847881371fc410680650046006410a814b150e0d5c969809b0752075204dc01900ca008c1068215028e052c543835725a618b40f8831f1016001433b809b0282194c12281792626262c40b84c3046905e62818228813708841968179004611949ec809b049a075437581d30c1e08d432b8655048a094c3768830848b0a3412242539316120c44f8865077209b45414235a35629d48d58de714ed08565f4820d003246fc46585a10a06176a0eac1d504a5083601189ba831f2b4c43092a121c9049ea02870b0e2e44aa076c35d0119019628385db0aee04b40768065009218b451540ed80464fda04fc2870d2a00ec77f406780ce008c23c8433013e0d34106818e813f008c23c837506e610cca1e891900ce04743f99123026e0064011879700924f845429203233603b42eb8039013e3d3a08ed2030dd503b61ea87d3098e4f640768797023a1baa076d3e101233d3c01c40198122049c03380190092077c0588029004632dc07681a5078e11e2076c0ed01e1024600c80670122264caa785090c5a008c48c82150156000413f8948842b4c649b2899303be0ed49f483d105c6321a0f5c1eb04fe3c4478685551de107ae7818f0b0aaa3bba02bc4fd0a06230c901929080331fc40338091004608541a681eb227e) (q (ReplayFast.packedGroup 6 0x4a1c8d8830081db077c076420384062e4c1d68a9a84070fe41d34201858e0f520f9ccb3197232d42db8cbc83db25b41fc8c45187631042db8c3c82470b1c09141d5a25253ac8da41cb875e01b6901853709e253cca78806d059246720e3c3f911620abc69e85a729d614c467f85b513fd062654e8a9f0b6e2a9a08fc11f02a2136c0c48856835b150c64583950d9a2b02099c2db136500ce11082f504ae092c0d68337026600cc14b8e35219e437c17c8ff880673b5c7758ee51b823a1c30b84c300660164aa1413382660a5c0c28dc0826738d409981830ada3d520d6c179105e40f48148fcb030252e402c823f10f200f43fd83992af9065676b82852079060682682851dc905e6003862d19ae13aa0b5c16b02f21304700827f1c1905e6838827f207905ae83c827f208903ae00287f481c3038406f93390fd20f52044c1d925162074044834d0ac1015602a85a707f20baa02ac055250e116a02ac05525e602fa02ac0552aca02fc8b483f90f9a1f940c0405581d605ac2bd857726fa2be402a416b81d605ac8b480bf07f248540bc87cd030310145ec4179817e07cc9fe416b83ba1e1c3f287a3075e18a425d93e881d70b9c05f878709ce03ac3f287a3075e4bd431484bb02d6084c66b416b8fca45a4173897f0f421b740ea40eb85ce02fc146827f01d605ac46c831f0a862704128416b81d602fc969868505ce45bc2a1937b0dbe07aa075ca5b080a0b9c05f83f90eb60bbc174806518ee0794a2482cc817f02fc1fc81ca817f02fc3c385a7225e1f943d185d9075e18a408285070fca1e8c1d78301004a18a42ec83f909ce03ac2a7818114e2318c1c68c0f1a6a06b468c40eb8fca0ebc9b080ea820b113c27b84ba81d70fe41808c0f01ee335c0bc82e9190902fe50988b0812f025cab2861f033e11448b487870a964cb448b85c909261a3c24e80ea808345a41fc8a0900fa35d41fc8851140e1dcc20d85a7005e53c490194eb1402324429886a3094649644d088f1190a222c28d85b3008227e4953858f0fa6564c1fb810480830fe40b5819522a21cf402093ff017d01f61fc8a09005e169c100807d182232140e388f1111622f4a78920303da53ac5008c91019614c456285b521ca53ec41691010ca628142e0864d22a20d24609839e838f0fe415181c71b3a281a100d56f07f228242d394f1240653ac5008c910a6216d4502885103df02fc50341ed8b4e53c490194eb1402268c64840258ada04d446c8685027e139c314879f0f3a335c49a9467097609bc012955108fd07ae101815785160a347334135826a1e742b6815703a649720f4c8550bd1074e05980b110aa44e20abc1350f3a1e7c2b681d327d20774062850702ae1544090913882af011c0ab89cd062604620e9c855227204848ec8157a256468c8da41358ada0064922850710aa142434088b90bd204848d59156824f153c42a81dd0d0a06ca066c0ff021225ca026c3690606013203ad1d9026e0034066921b00ea32dc4f9840507da28c40ab803126ba45eca0595a103a6551c982870f1242151c3588579024e457c88c86b52955049e39785d3007228a42978a0b094604d2066c161026e486c03a800d019a0afca05942f0df2074c3ea86d0819b04dc90d807500e207a465b886f019a049c20286950fa219cc52990de83d304dc90d80750b4a074c33987d50cb2437c34a80cd826e486c03a85dd0b4a03340e986730faa437c14a82871f62321c82641278bb2141490d8137001a31c409391b506be0d5438a81e90eda0d8c09e85890b0253220f4c8210ce217e43228ac3044a02cc37b827b12ce0b541e786b283a7476490d87b2839f188c3348a8f07ad06460b488d10321066658d8295052e34720c7c18f20a60a5c74e418f850a0a1c775416d89e62b9a09ec2330279054e123847c827b4e1c09e89a51bad04f6120823a826738d486790df1ff20c6411f412b8a3250c2026c04d08da2e52092c2951f5101f615a83f917f5006631484ea801b232400c8005026e01f42f0921b0a6e052c173800d16ce2dac5b785b716c9003603e812502c200149a1944102a6006409b800d025638f2092c00502da1ea203ec0052686246400c8137001a04f403e8b6d16de1a54099840900fd006600291d9003200149a1812502a62614967832e80330ffc1f380052686049409b808d287207d40f792bf0022004c021814b1232006422585d500fe0bd4219818f106e0a1417d418f946e2a5c5498aa30fc62a9a0bbc423030d05b60029343024a023439187250bf629020b0c0050805052e0028480813b007c3478691222a06842e44019824a07bc0fa8011257e00640a58387013a2bc495c414b824a07bc0fa801128d61ef439186ef2aa21694156847a803304940f781f500224afc8e9891902960bd4896801904f1052e23d8af10f2d0496002813702960494318862d0f52189c8e98ae10be217bc006919b0d7229cc362414b824a18c433d4125824a18a400291d9130a049431486210d3200142ef85071192086409ecca7080a2daa092c005024904ae0178a4e824b0494095412d857201fa092d2d5119217742bb8124825717bc0958635025a14142ef412b8bde04ac096c7c7134e26bc3ad813704361b2c369891282574d0c2f885ef026e101c46486b90e46502ca0086d102c2322a092c0052436) (ReplayFast.packedGroup 6 0xdf2011c24b0442008c0198269050a20bc0ca81811d0e3b0472b8059030600f203dc2f5029501be037809f1c1501be143828f1bdd01ae06c80a0809f013c143827f20c1016e0598852809f4004147902280630e2c018870f0f4500c61c581f70f4900b63a89054804300b40108005011a5104248935d243605844378bcf236a0242016c021026e26bc0108005030e23640469441092200c42f0853700fe080414181e102ee206c60a82f504b600b403584ca805b03dc14f8a1b00721f540c282a91489008604680010e2600848eb91f31e5900863f68000802b15440cd80aa801f40fc1408fa4800300040bd85090a02141c00a879b0f3e0234a1285db12de00840ea81548003003c0bd80150f361e7c000808d0246121c901802d00b6004400985432a5203ec8b8944d2392013c0d2835d078e075c55b84170c36111432b8bbe80b705ec02d8bed02f600543cf942480b700b4901817b002a000434c849f22e201ba016c0012356236400082f7070202343c988d900020bdc901800f090e05ec00a879f0a8654a4a2993750cea1b340f082c703ae083464086590761003e0bd80150f3e0004046807b001e18fca2394d505ee06f43248e3315660d7c27884a526da00b48b8400f80f605ec00a879f0002023400794d50bca37a417b8ab300b601be3f280fa801f003c57f405b8a82305434c80c7018a042407f805b132e02aa007c6430bfe17ec0bd807b182a00543cd879f00021a5c046839b04b638cc1af806f0a12003c4d5406f80f60004321830d05ee4a1c07d400f801e03fc066806f014e047a03dc17b002a1e6c3cf8001011a236442a81a703a644e455980211356016c33994d50b76084202dc79f018e2acc3cd80210a12158c02d91b502a90086090802080b710f40a0802190fa0d7200ad2f3000305ec34c808d0002005402d88d9030e048c180807b08021dec08286150042236a03dc0010bbd016e000840302f5005600085df0002486c0bd8699034e141c1808187080219743d08133090e1f8432b89a8800305ec34c8697011a1e7c3f28001002a069c28385030bae14dc1828301284a016c37f81a7050601ec0f080ef07f20abc1d581b480f70b0c29a826280b73bb4559835f100e193a00ac17b0f3e023404380151dda0d5c0a385da802b021c02d817b00021e7c00a85c50336143402786ff17e6054200ac17b0f36000402d88d9060203449ba81230fca1e7c04691c9002a080422981e10d9a121c9b985fb00f500563f2817b0f3e016c091808d0f36216ca12800111b20c0406883050d2e075c90e801501d205cc184843881d3102c1fc80ee81a3067c22683d8810f05ec3cf835f0119016e0bd879f011a21bc0ea835e80031f940bd879b0f3e0234000830111b221540f481d310de44e41ae8301034a0c541e383eb0f9e3df2000c17b0f36000428385010ace05ec000879b0f3e02342e080ec80031f940bd879b0f3e1a6434b808d11b2048c182800103be477406881a11162169c6b08ab306ae00a418e820902d2021c049805a81a302340bd879b02461f9400081df23ba236418280e90f3e1a6434b88db27ce0f644c69375058a0c6c18e80930cce0ad446c8305011a0a0c1af80f3095e251ca74839107562952000c8d90002048c07487e502f61e6c3cf8697011a31a4559835f06ae38cc21c80d1002213d42e480b705ca0dcc0a384a7038e0ad20a3c5a70b36257a068c74711b20c1406882c506e603cc257806f04b649ba079c029028e22c2068c2e501a203ca000c00101d21f941ea88d9058e075c0468149071e075a0a4c793056a0fe46a48149166900063f280e902f61a5c35c86470c9617ec1ea879b10de06242c185c110aa000418282c724420f64195828104910626046817b0f361e7c076c5e906bd03a63f2817b0d2e14dca7980e906021aec46c8225196e52aa074c17b0f361e7c34c8697011a1ad40c4886f123a4464ac880e910aa07a48e480ed03661bd40d241898a6e13c446c95911a0105ee4b881cb04561fb40bd81ad075e25c44d7920303120ebc15a41ad82f60ebc11582b50f9a25c44d7810923560e0c5548185125105ee11587cd12e226bc1fc817b035a04348d5911d1582246c0e48b2b0a662cb20d6c17b075e480c0e3417b875e25c44d7920302f6062606380ff021a465c8be80a30afa08040dd81ad26de566a0bdd203075e0fe4115897105ce25d44d7808d060208bc37d871b0f3243c42f4885303160e0c1578189075605fc0bd8a090fa64be44ff872f096d08be3d391f722061df44a2937284570234a4286d1285a1002114c5a90cc244da112c4f1245908366b6840d08c1077e20f845d03ad023610681df011a003442891ab07fe0e74494879f1309087e91285a309d21ae20efc00d011a077c1f982b4834f23642838970824700041428230811b08343e6800d03be214410f83a11946327c2d68781044a02340d385c509e20f6464d81230d4607820d3d1ab04522f540d394328453058c0e282a6811b023406380ff018a04ac2664225801a087c0b185ad074246ac15388d912e2215428094331791087e0ef800d07420ad2106c20d042b00342d6420d801a077c3c087a510a21004201818683bf04dc0ef897111b2141c2a441df83be02341d787e510a254a434b822f05b20c048d583890505082e3f283e283bf))))) (q (q (q (ReplayFast.packedGroup 6 0x233446a885f117a0dac2088c8502ba280417886950dcd019600280ee80ab1f5c002803b22d25134666806516fe332425187db0cae14cc8d5807b195605cc22b8a7b2ae249ec0e0869d0b82032c2478055101101ee0029169199a1ccc03286570fb651346648b7f13322bd44e78b1509921a9c5978c3118d6166c3204065800a51341fc8b8322d233343ee80652ae22dc403d86a7138e2d3a03dc9cf23562a62032c005289a0fe45c1853322d2333432b89370fba1a748d592f3232e150c0698a990f7e297ca2a83ab0e6e1bf429080650add01d68b483f9140a001403a87d7199901d61f283f922d22ec43f292f31409019634989ae80770014648800500f601941fc8ba1007645a4517403b800a01943f0846b007606bc03283f9173e513403a403b80ca1f8403d83f9174254a43f283af1562513490486fb0bba177c8ec869316a600ec5ba88f30b1a14c4036873323c21d6203dc06507f201ec1f08b8080f7001403d806507f2058c1f9806480f7001403283f9013e2a7403d81c9165501ee002807b10a228bc03287d907f2027c54e88c716ea057c1c88735033e24fc3c089ff242a51345a9803b127a125c47788f1004a228441388bd0b5e105437d83070f4e2634349826927d201b44838531019644a408981fb0c11027e002806507f2027cab78b53118e2dd40cf90e5082624fc03d87ab10a2169c0c694eb145e55a41c984970d4a0094a8380e71b1603d204fc00500f6019459587d910a228bc45a8c9080f701941fd806507f22e7a032c0051922027c0028b8d19d60014648854300ca338c5c687050fae0fc46634065800a324403d8299171a029c3e687e50fda3394517872f0b3207145f7944d0076019466f85cd02622bbc64c80f1004203642458559111e389c46e80a5196503662a18196814f00149798c90814b00144d6872f19c64b449608cc6814316942ed407b800a29940028c6f235601ea04fd1ab1601005e44d8781029a005a03dc00500f62fbc5c6809f242a0fb4663409f800a2992043c0050b361fd424e86bc80f7001458081c5171900ce22787e5075e54a4314803280eb00141fc803b00ca2cac03a8a9d010e44bc03d409baae2170424740878e961e3c07591d880eb0fe45cd83ab00ea2e8435188fc80eb0fe403a8b75118e01ee1f28b8080eb00141d586fd0b220fe43ee873302be535c1f288cd1702217c30f830706d610445a99215192101960029197192100ee002861c804b001401d83f9144e001403280250f56174c01d83f92356150c55f923f06b63104397859900ea2eec8cb944d223a30fc61e8c3b0a8e128c44488a102f901d6002803b07f246ac1444065800a00943d58b0a80b31f942ec4025a406001401d83f9188a001401d83f9144e001401291690ce600ec1fc8c41255630ec497944f0a8630f429980590f9a1f6c4e98c430c2a0f7a02cc00500760fe486b87e500c90096002803b07f2289c002803b07f246ac55f916918824aac33980251c521f5c8ac4025800a0fe4a9483af182e0bf401281a91e8100ee002892f167e00ec03a807b168a01645a487e5145a486c1f982f10bda0e8483f861505f901fe3c0886280b3001459f8059152246ac17985a70f5601ec90194f103d9016603d8b4500ea01644f9407b90a200ea03ac005167e01d45a291690fb22d2203ac0050fc22cfa02cc059223a2d0202cc005167e0eac397918f1142222402c8b4280db0bb49564059a89a072436c403b968e00141fd8b3e806f00fc021875a804f1d6ca00897080470014458401f800a10fa00ec0371269006668d82931a7500360d581a91a3618f2002c491000a0034011801928821e94a05877f003a17d41c385e30df20ecc14c82f505764bfc56689bf0edd007600c802300410066006802300321b4409b85dd0b4a2a2a00cc01900fe084c57c4019825a052a006c02302c200348ec801f003a009c342801909d609e41af849b26d5009e70e81372436008c013867f02ee2324a6a40279c3a45bc35d8176803b008c0b0801f003a387409b921b23b20bd48b58027030e121c0bb86db0cfe1ae429b9374804f486c70e916b014a1a1400c821b056e009c10c8c53027a31643d98c4f0f061ab200ec47f027e236400e84ea803f4764006816100464d7434b8021007611fc09f8ce715e22be400f826f14c500ee011802100fe465445484350aee2be2018cef5052a3c6a013ccbf0d35008e01d8031004644fc15f800d1126016431688c903e22fa454381fd05fe0014602807f086a009a02cc8c9007600c4002818f026e008c15f8a8a8077008c03f875f029500c6643800523b2001401193dd0c624f7c6389365057e01d490d80a50399008e0a5800d03ce00c403f802302c2092c12b8007009204dc03d800503b2321c950913d016201b42ee8477040215e42bd857d0ca20d84159803a8047052c09b803111922a2c03f814b006200149a1822104ae09541258137023a001c03d8af9001a079490d80590402021c0f389d123b2087401140878542063c5558753010d00c600681e700fe092c12b8137000a07648ca85e1006214dc100898e812317243ce89d0811b161c2c48650810f1b4c3658e31219608fc7fa4059a6c214dc278859b252100ee09b89d1013634dc3438c53007626541528f250da63c8a01ec42b067e182c18b40338f0e) (ReplayFast.packedGroup 6 0xbc0b98033141245a430f912f0e6200041838039140e1ccc05287f925b500ce0178173000a005c3e9854707f2231c4fc846f08e6174c3d5873511ba01f447780391142057c2c98575240600ec8c784a300023d8c500402f800a005c3e9854707f2231c4fc84692ade5164ac6803902b628042c985d11426282439a87b511de15d490184a300750016238847307f205dc01185a7068e46442ed8a090a62001448894f11401001601180050002007632b809e802f0fe400b81ef002e05ec1fc8ac700021f8491c8a0900fa103c3bc943f007223bc2cc83ab1142165495e933f0075005e00b8781068d005e1fc88f9009a00cc504802f2ade11340cf859b0ed203449a38347002e4cac487833505760072019d56f0b3600cc04b404d833e166c1fc88f90a9607143c3804d22d244bc228861f0b9238ac8ee8563092a210429f83dd0d7e13cc1a8814f012648020e2c09f00fa00e40b983f9141210645fd8b1700022b1c50382a311e222f40e28531013507161fc8ac7123e281a0e0d21b007502a6054909c828f051c1fc8b2c808301a455584bf098a09ac70f4005800a01020dfc00503e501f6002807c8377001410140bf800a02fa0dac005088906be002835a81cb001407241ad800a0ad20d4c0050801058e0028162834b001467c419b800a246a0cbc00508b506560028bf8831b00142464189800a2c720c3c00511bd06060028aa882fb00145d5417b800a360a0bbc0051ae905ce0028c8482d300145f0412f800a04ba0b3c00511690586002893a82bb00141824155800a0bf20a6c0050601052e0028b8e829300145814147800a2fc20a0c005161104fe0028af4827b00145b94137800a27f2099c005153504b60028b948247001456f411f800a2d42082c005165103ee0028bca81ef001422e409d8aa2027207acde504c20092077c31d10c5039e023864e81c30fa428484e6805b1d34142833b005a060206cc98f226d034e2d485e6814f0e0c56084c5191501ee2a5811c80e745a43ed800080db139401d400180e601b4053800107f2039c551407380da53b4053406d80020fe4187807300020fe45ac86a700020fe4598807b00da032e299809e80db0004039851500da032ca2a80d307aa11bc85040d3800a000402a84510b4633348c883e5174d01b606980d9000a000403983f916b20bb428a842107aa2ecc83b8f1d0a3e03fc45b8edd052e01b204fd203007501ee00083f90a862812000c00500f60014039809f01de31d407080a714d62e4c09980f517ea44742ed83d5007615dc29980f10356000476e8af90e6d03d60028b9301e700140d781c5088903be2a480e081d34bd401d40e1800a03840748bf501db036404d40e9800a33ec58340e1800a0f0a04fc09f000a513453540d9a4060152039c00501b229ac00280d9175e001406c8b9300e6271c5df40d9855e0fe403980d91662447402640d987f20c3a03ad203009901ce06980e107f201d40028073199a03841fc8bb30ef2034c20080e9014e07245989453223a03645bc40e981c20fe4073c0d3289a3662070c00501a610040398ccd172633dc8d58b0701c2029ca26809e81c300143bc81c517ea514c88e8cb901b3165c01d40d3800a3612053c005174a0fe467440a3800a283a04fc00517ea2e4c0e284450a7a29aa04dc0050e09021e111802480e70014043807307f2026c5fa81c5056a150c222409b800a0fe490a80ee810f01cc00280bf07f248545fa81c5175d01ee2a18a6a80e700145c98073166201ec043409587e60e82043c005055e2e4a03dc00506222e4a03ad1ab154501ce90a82ae80ab001401d807b22d2013402a8b951726195c3ed807316a201d454d8087171e14cc35380ef139e2dccab891970a4a4ce41fe890518021c7c86a4087800a0134a2680ee80e700140268055127611642dc8005009a01540ae8b8f08b201ec5ca916917261f6c01d8a9b01de514c06f8b73038206fc4e7858911090156002804d013600148b4807b009a027c67a803b0cae01540398b090b4e059c0438cbb01465134aca8095163a31dc0128673042e107435381f91fde12247f940a3800a01340774073800a0134039857d22fa03ba039c00522d201ec026809f19ea00ec32b80550776029ca269197229e4bcc8be8543163a0ef4039857b0ba2128c2a389c91976115ca299571014609f4070903f077e42ca053c00500f60134536409f87e2015204dc7cd013d01d6002804d235603ba026c0750fc201541f28005009a01d41fc807b00762dec0b98457140e5134a29957103822c74224869d01962712043c45702e6026a026c3f900f6029c0268075140e001401d8657175a151ca268b1d0ba2128c4e494f8809b001403d80550776013400280750726029c1fc807b0076166c894853124fe22ec32b894d010e11245ad8ac529e22c72043d34322d201ec04340a787ca015204fd2f301dd01ee3f292f3000a03bc3f2916900ea1e848ec92090fc200ec47995a280ab0154398809e80ab027c03d83f900aa1f5c50340a5875612d204fc0051b0601ec03a803b00aa0fe45c483f9289a48248f6813b17062dc454c869d1b4901ee002805501de1f5c9438cce80ab001402a807b1b05026e2d391d9243a026ca7d407b800a015401d861f060e44bc03283f900ea1f7446388f313f200e4399815f29c6)) (q (ReplayFast.packedGroup 6 0x15c0a681550012032c12b853d26e9032e02b814d0a7a015c0a6815500124dd412a80cb094a4bf2065c0e5019600ea019c0e500660a146fc40e59db20a1481f40d3869e1572029c7ed00a5032e32b923f000102467d282931db1015e29b805680e3039c34c838b084a0fd444e405789e2015c010800505ee44fc107406781a62172004c0090009015e15e82bb0a5501064a9817109823e841409038805f0aec08940099aca14c40178b2100ae002404b93890082030c01d8109018e05ec3178110808314c40178b210012025c6b280450c62144c0b6959b257e5004966834f0681002602b8531005e2c840738d65007600840388255008203fc063809102ee566c0338009036e11bc0c281b4812314c40264041804200ec020884d008a1e9a038c021227e0ca425e815e80af14c40178b211aca015c0108257280e0c9a02bc097070a1e943b0867318c20392017cd650a6200bc02b923f0ce60bdc12b802119ae44b4008883a80af1a646b2802f231a039c062810901fe031ca0389970042335c17b830a805f00bc34c80cb25e50116375871b23a500be017879f25e500be3d1804500ae1f346b2803b0a6248fca9480010cae00bc07781fb00e2024400391c881df070c89c40719aca00ec29980010cae14c40fd809101e201c2048c021225a0bdc15b93870049015e0848c2d250e00e68cb8038808b1a646b285310b8a015c084850d008a44a424f40579aca00ec02b8091004244b417b82b7004a196c9c3409180ae171434c853101224c6449881e3117e03a6066917c81231714298804d0a19015e2e08531016e43c4089402d8042095c27284fd0a1218cc1d1800701ce015c21280910ef6032c11481a9005901fe18d807e81cf07640ee80208187256c4d340a393120a3441a407982ba095412b84e4805b500c016800080673b3c6dc8ed909ca00ca03ac9730b0a1daa02ac00522fe0014051920300aa061c03a83f9000a150c0794075825a01f455281c9030e001403a8b5b242a22ba03ac12d00fa2a9400281c9030e51340c4829900ea0694224807922fe000203cc74b0b6e03ac0744075825a01f455281c900ea061a02cc28d05263dfa023c1b3056603ba009c04711b2016407e800502ca040409c80df002601e416e844f0276065a03cc2d71e9a06d202cc5f9002604e4170844f11b225c4283847522d225c403c937f29aa168c02c81968027001409c860511b2004c0618f491355030e0d38139018611d403c937e818717e42f88087a40619c2009c9710c0a006c0098551010e0fd42f540af8246058c098823c810f154404389710d021a0c057930901ed02be4b888d90bf2181430081f7000a04e417081010135011e02389710d0204842a881b8808f001446c804712e2142409a942523560542043c08702724f2c46c80fd05be081c17088d9007e02bc9d1837b06f225c409c85f90be2049c2c584d111b225c49bf850700f211d2057c0250bf225c400085e50cb24dfa043c5f9010e239c05780c3040902be09c88d901ce0d5c719835f0d92011c30280af139a4972073c8e7010e04e42fc85f111b20854190844703420b741e982e103b60ddc023834b074219c488681650245030e04380250c0217e42f8860508aa1d840d78242810f099c0128153018608e411b8ddc806f097c04340278eb6009c47589710166475401b8adb240645fc01d80538cae000201bc75b004e23ac4b880b323aa014c8bf875b12e2009c4758901016647541db80fd006e0fa4000919b240644a4979803b12ba1f3429988e500e3059c0a34053a32e1362013c75b004e012c03885051e5e046c4b8875b01ea0b3c2634027804e1d6ca1280532356039c1af4053804e25c43ad80b324ba0d7a013c1c5038e1c4438e8071035a009c0cb872d07d2510c2af81cb0076014c4be8541114e199a0e5c4c10a860eda0e3c9710eb602cc92e9442838b06b49018027032e1cb44b8875b0076130c2608adb076e13ec92889710eb602cc92687610ec60d541f1925c804f01c44b8875b01660e142778027007607140d684c315b6071c387871318c210bc33941c792e21d6c0598096838b4a543d340278eb6009c025911d1e5d009e013807112e21d6c05983850f4e1c6438787130a7e25c43ad80b3070a1e9c0d6872d07d2566c33385a30389009e3ad8971004e02cc1c287130f4d009e0138001240600ec630865715b507161db88eb098200ec2728665240106b69f2828f27ca0a2c7d1419f89ca00ec588817d052a01720bec955218d05ee0bd84c5097e376414a8e1e82f705ec14a86c71f5905ee71684c1219105de26284bf1c3e0a1c6fb4125824a436207dc469036203ea0b9c187080a04120a0c133080a05020afc4e5008200ea0add06b098641ca0abc10d0009053e07f8004826f095c339854d0a8a168c8a9411b8c4a044627f836c81cb0bdc13c40d1980e0fe40be40cb8b7e171c4ac4015802a030430140bf823602962a18004812f0e143d340938222001203ed1ab00090196065814a809b44a408e403990a200043e6911d02ce00ec34b80210a8645f40fd85790afa528c13c9459243206540a3853302ae16da019c4c3007500be2a58ad4802f033c78d4005800a005c0328022802f169c00281ad026e464405f80e4800b00141f0817a800b0fe4239846f000a005c46387d313f2) (ReplayFast.packedGroup 6 0x56c703401b897e1314702400b89ca002c01d401580b207fc752400ba0e6002c704400f823e0d140c6400b898241b2003c5430042002c0038015004e003c06380c507d20464194801b0182008c037802b0112062c98b856d0f4d00ae003800b001e214494381d5035201ac0bf802a80470084003811900160fa400780c70036273400a80270652079c347836c8037002c0038015004e003c19480210232031c06288e100360e1404b809d0f4a1c4c21382d10f9a00042498f4d02ce05a41f681048037006c010800b000e005400780c707d201bc027818508de04cc1f6807f027d00860058007002a009c00780c7018a0fa408593d9065216ec04c824d007600842ef80530e7d00862a88007004e0ca40f383e9070a025c04e84ef01a61c3c2b6804512ba566c249866702520b4c0464015801e03140058023070a025c010810b00290086003800b001e031c0628023012e157439683e9004226ac1c287a50a8604640ed80db01ea1a3c31e87610a1617e407c93108047002c0038971085a440c10a40218aa2006c00780c7018a001c00583e9070a008435983f504290086007800b018a025c1c28015800e002c00780c70aba447401d87a510a244a4029882521f62b6a005c00f01ce0054062802129460e140058023018a039c2dd89ab010a0184003803710a219ca005c0c52946140401f93652632020c2dd849307ea15440054021801e1a64062801501ce00849b293190b764bcc2a8879f03c602aa00ac00f01ce00540598385225a528c0038507018e04644e680238aa2068489c4015801e4474284803b000e008c283816b223a00ec01088510046003c0638507000e1a64284879b002a00b44c994eb000200ac01782f10756417482d84c11c0500be0008167020a0fb40b483db03420752016d36525160564015c19b07f20602011c8510129004623a937f097e26447bf400f801e001c008911d10a200ec000865701464f6405f40118022003c003911d250e465c2a180f1023a07ec8b8811680231a4c0078007002244744289287007600040d4865702ce06548cb8543023a5234286814709da14cc35188c08023003c00384e701be024c02186bd01e1003e003875b10a24a1c0d480391269003627280330075002600784e5007637e4140805c800f00340108035001200340088023005e00c401680491b9a0764015803b000e042432d865702fa009400091d30dd6011412580751642051201ac009001a0044011802f006200ac01d8057050e001c32d86570d860094000904305ee1a7c1ea4007801200340088023005e00c400381d9005a00ac01d913d08ee02d405893170c661bac0228657084a018c0004031a07e0a1c868402f82ae00b60118011001a2aac015803b075e214402981a9031d00ae006911d02ba00ac12b8020805714fc88e814d02ba0044006800900d22b0403c83a306de03240038255049618cc27f90f1016210943bf877b043e036200cc069280e2b02008c019223a006429f800d004200440ae81e504ae092c0a68019185a001c01685a30116486c07386970b8e168c89b843909ca13f43cf81e30fca2b8c10f80b70346067407b807080330014979802f001a0084008824b004630b434b869901ce1e6c3cf80190056001c284913903c626ac06680810aca4da200cc79f0f3600340108011005e07941258023185a1a5c34c80e706b2150c00c80c510fa03a4014402f804600340108c2d0d2e1a6407393650057150c00c4023801a008412b830a803300ec00480e50066195c028804500ce0002008c00d004230b410a800700124c648e98a19002200ec01984f9286652b40c5854300450046006802114324b8c29f83a2801b00140068543247d003600682f700120adc01280110a86000432c830b0122016c44c40118a86004400682f726ca30b40174011801a004400c8c8705ee04341944019800a004400682f7004a44fc2a18009247e000432c801927b204da00ccc1921a1004600682b7001200443a2800505ee043c5668024802302cc1c287a50f4e00440048057017a0034429815d24ba135c015804b00320adc428853f04c602cc92e82bb18c2461413d92130045006611082bb05720adc1738031024a0d0c28589e9033e566c279913b0286188c3b081cf068a1bcc374866528861c9419688ed1f1e3e6c1b38467037d00460598853001a0adc00482f7021a00941858898801b02f402b8009029a003408693e90022049409d80d08023003496685f127d20534347804906d9003601a81790bea00d402f868f225a02ec4b7801125261a149cf814d017a015c31e88c30b0650c400c819326d6003437283f9000225040a38b230d4e34c41498d52801b17d49b586e5000200340828167012b4a1c0d440199b3e0254a2f8019025e02ba02fc68f225a02ec4b781d1029900d60aa814d001200d408782550e8900d62fa87a7001202f40a680350ada055412b80cb251617d43d287cd15f2017c07982971b9e06ac428819a81e70f0417d846910a2060201ac0cb0e8a041c57c8e4700be00d407d81b108d20ac4082891303560dfa065c007033102f615e814d26a61e049c480bd017625bc02b820b07a9015e02b814d0a7a015c06585f50d1e03bc9ce853881df1a3c61385290a561aac2bf863c8197015c0a680cb021a13c4a28936c8197))) (q (q (ReplayFast.packedGroup 5 0xa41fa855106360f6c0189316801b0284000801d001e01f40068021004a001c02a83fb0132007c01f8073002603ac2278787092601dc03d808109090086000865905de027482f400d801e01e4003805507f600840a782c900be01fc15d80b1011e01940064021800e00b40008079004a196400980eb00aa1a54173807d007e0fec4d8809700a61664440809e8027001c02a800f0bb2070486b857907f614cc0208096801f003c310801300f200e40434013801e1884021800f0026007c01f85f90d0a0084024805100b500860ec80370c4207c412782df00ea0184354801a80271884021804b0025003e0078079004e00ac0338085001e01e41f480210c4e4f640fa824f007e00f498b959b009e02b4002404f800e01541fd803f07d201bc02783db06360d34014806b00ea25cc2c281910306014a01ec00700aa4f641fd802b010a003c127862703ea0084033807909fe1a5401e941d00da01fc032406d801e4f6403c8004807b001c02a869507f601b404a803f00f20fa4138925112c200f411680010732014c209802900ea3c52015c00f00f20fa442685130eb623dc9ec91d300a200ac01f80a3015b01d41688493005102ae0578512801f001c02a800f27be02b40558027029e30bc01f83fb05822b7490981b100ad02b600793df004a02b4013c027003d02b60038055029e020c29683fb0d2a019405680191f4e089c15b8342801f001c02a82990a2644fc312875b135e1a5415d82bd122600fc1fd852d001d023e315913f0096023a058c50f0a2613d489f896901861d1200ac1eb002a12fc9bd40af805e1d6a055c2c705a625c2054c0930d4e025a044c7170111028e47b80b9005500be052804c801f00bc0074065805e019204ec02f037502660178160812f00bc0a54095805e04f2049c02f023d02463158042811f078424386cd26e901ce02a8073035d008e00381eb25a6008a036d4dd007d010603f911880130024020806c811b18b4025408b92e2142446c40898c5e00d2002c119000902160638004810704240024081811e001203fc0e3000901ee041800480f30bdc002407581b60012038c0dd0009019e062800480c30354002405f8206001202ec0a900d9016e003817480b337140364057800e05ca029c0070281012e00384ea808f001c4274045800e45ba021c0070d35007e003801e807f001c0cb403b800e17da01cc0071c3900de0038938806b12cc24f403382920fe454f4031800e2742017c007080a0152016c1af22d200043ed800700a900ae08a8004804705bc146827f1d2500862de807b0a15001e003800480370fd42f580468017139401d800b0036) (ReplayFast.packedGroup 4 0x1764039857715f225fa002c7bf0f72000c00680ab001213c4915850d0afe001401788d8801301f404f8003004614cc04b8147039200ca002c9611805000e0058003000e0154042800d000a1a540088d7920ea00fc00f83fb0c4200dc01d803927d2002483b801b00e202a2004c00700aa1a540089075006e14b40549076800b001c02a8085000a00fc1fd809900ca026c2ed85df09e253cc03887b707ea25ba002c00700aa002c001800507f6002489484d88017000c003805500ce0214006814f007e0fec04c812b00ae002c03284f11a01002e049800b0a5a025c054866280170d4c01b80188013019429680372335000e003805500ce0214006809f0016053c0418155007e007c1fd8093013204ac02b800f0012079c00180650a5a011c8cd4003800e01541fd800300b201740678185012e014c2788cb10a5100260048c2f27d205ec0cf400f800e01541fd803f013204ac02b80930d2a142402680a7222a03bc04b8065002d002e0068011000e015434a809f00ce0214009800b01c21424045801f20f641d489f86330cae131401a800100de01ec0a2400b801a019c0098011001e002a009d3e906a6131a008c2f105d2024a007c00700aa1a5404f800d007e007c1fd809301320ba4008800f004a4d9432d907a801f019c042807b03ce)) (q (ReplayFast.packedGroup 2 0x24140288001006a022403140058012001404f80030016095c003874500aa14cc1fd80968017001400681548013000c278850d0e1218ac02394f2800b001c04d800701da0014001800700aa027c006803f003e0fec02b80930156002406b916708520252004c685011a01140488014800b000c0068005000e) (q (ReplayFast.packedGroup 1 0x6f476e82850526410c0468fa8800b001c1fd80548003002404f8003001a144c0028007003e015434a83fb0152025c29990d121b21d140348657222e) (ReplayFast.packedGroup 0 0x5280010012027c001800d000a02a404b85330072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29921 : (runProg 6 (evenMask 217) (s29921,get4 s29921 0) p29921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h56 h78 h92 h94 h102 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,(R Z7568 u92 92),(R u1 Z3 1)⟩,⟨Z959,(R (R Z4761 u8 8) u78 78),Z959,Z959⟩,⟨(R u30 (R u22 Z1537 22) 30),Z5292,(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u113 Z2515 113),Z6817,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z172,Z3654,Z7682,Z172⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z4888 u8 8),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5569,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2712 113),Z6955,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z383,(R Z4008 u8 8),Z383,Z383⟩,⟨(R (R Z1251 u86 86) u120 120),Z5012,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u102 Z1979 102),Z5860,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2962,(R Z7097 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z577 16),Z4430,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1409 u92 92),(R Z5139 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2233 107),(R Z6538 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3141 109),Z7428,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R Z7592 u92 92),(R u65 Z29 65)⟩,⟨Z989,(R Z4786 u8 8),Z989,Z989⟩,⟨Z1585,Z5342,Z1585,Z1585⟩,⟨(R u113 Z2549 113),Z6866,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z190,Z3739,(R Z7756 u92 92),Z190⟩,⟨Z1159,(R Z4915 u78 78),Z1159,Z1159⟩,⟨Z1784,Z5615,Z1784,Z1784⟩,⟨(R u56 Z2791 56),(R Z6972 u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1293,(R Z5057 u78 78),Z1293,Z1293⟩,⟨Z2021,Z6050,Z2021,Z2021⟩,⟨Z2994,Z7165,Z2994,Z2994⟩⟩,⟨⟨(R u109 Z663 109),Z4532,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1427,(R Z5164 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2272 107),Z6694,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3205 u110 110),Z7469,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7619,(R u65 Z63 65)⟩,⟨Z1005,(R Z4823 u8 8),Z1005,Z1005⟩,⟨Z1606,Z5379,Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z6889,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3831,Z7813,Z247⟩,⟨Z1180,Z4943,Z1180,Z1180⟩,⟨Z1850,Z5697,Z1850,Z1850⟩,⟨(R Z2838 u120 120),(R Z7000 u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z488,(R Z4156 u78 78),Z488,Z488⟩,⟨(R u30 Z1319 30),(R Z5079 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u102 Z2088 102),(R Z6194 u92 92),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u107 Z3041 107),Z7233,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4616,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u30 Z1471 30),Z5205,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2324 109),Z6730,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3252,Z7494,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R Z7648 u92 92),(R u65 Z117 65)⟩,⟨Z1038,(R Z4857 u8 8),Z1038,Z1038⟩,⟨Z1623,Z5521,Z1623,Z1623⟩,⟨Z2662,(R Z6936 u92 92),Z2662,Z2662⟩⟩,⟨⟨Z335,Z3874,Z7846,Z335⟩,⟨Z1198,Z4985,Z1198,Z1198⟩,⟨Z1884,Z5758,Z1884,Z1884⟩,⟨(R u56 Z2861 56),Z7028,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4232,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,(R Z5116 u78 78),Z1360,Z1360⟩,⟨Z2201,Z6406,Z2201,Z2201⟩,⟨Z3089,Z7405,Z3089,Z3089⟩⟩,⟨⟨Z883,(R Z4740 u8 8),Z883,Z883⟩,⟨(R u30 (R u22 Z1521 22) 30),Z5252,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z6792,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,⟨(R u56 Z3282 56),Z7546,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z7573,(R u1 Z9 1)⟩,⟨Z968,(R (R Z4767 u8 8) u78 78),Z968,Z968⟩,⟨Z1572,Z5301,Z1572,Z1572⟩,⟨(R u113 Z2519 113),Z6824,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z3683,(R Z7695 u92 92),Z176⟩,⟨(R u22 Z1105 22),(R Z4901 u8 8),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5588,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2719 113),Z6959,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z391,(R Z4028 u8 8),Z391,Z391⟩,⟨Z1255,Z5019,Z1255,Z1255⟩,⟨(R u102 Z1988 102),Z5978,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2971,Z7104,Z2971,Z2971⟩⟩,⟨⟨Z593,Z4466,Z593,Z593⟩,⟨Z1414,(R Z5146 u78 78),Z1414,Z1414⟩,⟨(R u107 Z2240 107),(R Z6554 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3150 109),Z7432,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R Z7596 u92 92),(R u65 Z34 65)⟩,⟨Z993,(R Z4790 u8 8),Z993,Z993⟩,⟨Z1589,Z5350,Z1589,Z1589⟩,⟨(R u113 Z2553 113),Z6872,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3771,(R Z7765 u92 92),Z194⟩,⟨Z1164,Z4927,Z1164,Z1164⟩,⟨(R u107 Z1819 107),Z5652,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2807,Z6977,Z2807,Z2807⟩⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,⟨Z1305,(R Z5063 u78 78),Z1305,Z1305⟩,⟨(R Z2044 u111 111),Z6070,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2998,Z7190,Z2998,Z2998⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),Z4554,(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨Z1431,(R Z5177 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2276 107),Z6714,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3210 u94 94) u110 110),Z7476,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,Z7624,(R u65 Z67 65)⟩,⟨Z1009,(R Z4829 u8 8),Z1009,Z1009⟩,⟨Z1610,Z5387,Z1610,Z1610⟩,⟨(R u113 Z2613 113),Z6898,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3849,Z7823,(R (R Z294 u78 78) u86 86)⟩,⟨Z1184,Z4950,Z1184,Z1184⟩,⟨Z1862,Z5710,Z1862,Z1862⟩,⟨(R u56 Z2844 56),Z7012,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z500,(R Z4178 u78 78),Z500,Z500⟩,⟨(R u30 Z1325 30),(R Z5087 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6298,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3047,(R Z7253 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u16 Z783 16),Z4668,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1505,Z5224,Z1505,Z1505⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6751,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R Z3262 u111 111),Z7499,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,Z7662,(R u65 Z127 65)⟩,⟨Z1042,(R Z4862 u8 8),Z1042,Z1042⟩,⟨(R u30 (R u16 Z1628 16) 30),Z5530,(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨Z2670,Z6941,Z2670,Z2670⟩⟩,⟨⟨Z342,Z3880,Z7851,Z342⟩,⟨(R u56 (R u22 Z1205 22) 56),Z4993,(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z1888,Z5771,Z1888,Z1888⟩,⟨(R u56 Z2866 56),Z7032,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4262,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1371,(R Z5121 u78 78),Z1371,Z1371⟩,⟨Z2205,Z6426,Z2205,Z2205⟩,⟨(R Z3101 u92 92),Z7411,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z925,(R Z4745 u8 8),Z925,Z925⟩,⟨(R u30 Z1525 30),Z5261,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2499 49),Z6800,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u112 Z3296 112),Z7553,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,Z7577,(R u65 Z20 65)⟩,⟨Z972,(R Z4772 u8 8),Z972,Z972⟩,⟨Z1577,Z5327,Z1577,Z1577⟩,⟨(R u49 Z2525 49),(R Z6842 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z181,Z3708,(R Z7745 u92 92),Z181⟩,⟨(R u22 Z1111 22),(R Z4905 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1755,Z5596,Z1755,Z1755⟩,⟨Z2731,Z6964,Z2731,Z2731⟩⟩,⟨⟨(R Z400 u80 80),(R Z4052 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1278,Z5036,Z1278,Z1278⟩,⟨(R (R u102 Z1994 102) u110 110),Z6006,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2982,Z7116,Z2982,Z2982⟩⟩,⟨⟨(R Z615 u92 92),Z4488,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1419,(R Z5151 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2245 43),Z6610,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u30 Z3171 30),(R Z7447 u92 92),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,Z7608,(R u1 Z38 1)⟩,⟨Z997,(R Z4797 u8 8),Z997,Z997⟩,⟨Z1593,Z5363,Z1593,Z1593⟩,⟨(R u113 Z2557 113),Z6878,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,Z7801,(R u65 Z225 65)⟩,⟨Z1168,Z4934,Z1168,Z1168⟩,⟨Z1833,Z5662,Z1833,Z1833⟩,⟨Z2830,Z6981,Z2830,Z2830⟩⟩,⟨⟨Z472,(R Z4138 u78 78),Z472,Z472⟩,⟨Z1309,(R Z5070 u78 78),Z1309,Z1309⟩,⟨Z2049,Z6090,Z2049,Z2049⟩,⟨(R u43 Z3007 43),Z7210,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u16 Z732 16),Z4568,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1435,(R Z5190 u78 78),Z1435,Z1435⟩,⟨(R u45 Z2300 45),Z6719,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3234,Z7482,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,Z7628,(R u65 Z71 65)⟩,⟨Z1021,(R Z4839 u8 8),Z1021,Z1021⟩,⟨Z1614,Z5401,Z1614,Z1614⟩,⟨Z2626,Z6912,Z2626,Z2626⟩⟩,⟨⟨(R Z321 u8 8),Z3860,Z7833,(R Z321 u8 8)⟩,⟨Z1188,Z4969,Z1188,Z1188⟩,⟨Z1873,Z5716,Z1873,Z1873⟩,⟨(R u56 Z2850 56),Z7018,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4185 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1343,(R Z5105 u78 78),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6334,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3067,Z7284,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4724,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1510,Z5233,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6779,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u56 Z3266 56),Z7508,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨Z141,Z3599,Z7672,Z141⟩,⟨Z1083,(R Z4869 u8 8),Z1083,Z1083⟩,⟨(R u30 (R u16 Z1639 16) 30),Z5544,(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨(R Z2677 u120 120),Z6945,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z347,Z3884,Z347,Z347⟩,⟨(R u56 (R u22 Z1216 22) 56),Z5000,(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5777,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2924 113),Z7041,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4308,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,(R Z5127 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2214 43),Z6438,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,Z7417,Z3105,Z3105⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4751 u8 8) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u30 Z1529 30),Z5270,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u113 Z2507 113),Z6807,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u112 Z3306 112),Z7559,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,Z7586,(R u65 Z24 65)⟩,⟨Z984,(R Z4778 u8 8),Z984,Z984⟩,⟨Z1581,Z5337,Z1581,Z1581⟩,⟨(R u49 Z2529 49),Z6857,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z186,Z3716,(R Z7750 u92 92),Z186⟩,⟨Z1148,(R Z4910 u78 78),Z1148,Z1148⟩,⟨Z1772,Z5608,Z1772,Z1772⟩,⟨(R u102 Z2777 102),Z6968,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z404 u80 80),Z4081,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1284,Z5046,Z1284,Z1284⟩,⟨Z2009,Z6030,Z2009,Z2009⟩,⟨Z2990,Z7158,Z2990,Z2990⟩⟩,⟨⟨(R u45 Z634 45),Z4514,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1423,(R Z5158 u78 78),Z1423,Z1423⟩,⟨(R u43 Z2252 43),Z6677,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3185,(R Z7452 u92 92),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z7613,(R u1 Z43 1)⟩,⟨Z1001,(R Z4815 u8 8),Z1001,Z1001⟩,⟨Z1602,Z5372,Z1602,Z1602⟩,⟨(R u49 Z2576 49),Z6883,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3827,Z7806,(R u65 Z232 65)⟩,⟨Z1176,Z4939,Z1176,Z1176⟩,⟨Z1841,Z5669,Z1841,Z1841⟩,⟨(R Z2834 u120 120),(R Z6996 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z480,(R Z4148 u78 78),Z480,Z480⟩,⟨(R u30 Z1313 30),(R Z5075 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u102 Z2079 102),Z6158,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u107 Z3031 107),Z7220,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z767,Z4584,Z767,Z767⟩,⟨Z1439,Z5197,Z1439,Z1439⟩,⟨(R u45 Z2311 45),Z6725,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3241,Z7487,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,(R Z7644 u92 92),(R u1 Z91 1)⟩,⟨Z1031,(R Z4849 u8 8),Z1031,Z1031⟩,⟨Z1618,Z5416,Z1618,Z1618⟩,⟨(R u56 Z2646 56),Z6932,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z331,Z3864,Z7837,Z331⟩,⟨Z1194,Z4977,Z1194,Z1194⟩,⟨Z1879,Z5750,Z1879,Z1879⟩,⟨(R u56 Z2856 56),Z7022,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4214,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5112 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2177,(R Z6362 u92 92),Z2177,Z2177⟩,⟨Z3075,Z7292,Z3075,Z3075⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4735 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1516 u94 94),Z5244,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z6786,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨(R u56 Z3273 56),(R Z7527 u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3632,Z7677,(R Z164 u8 8)⟩,⟨(R Z1091 u86 86),(R Z4875 u8 8),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5550,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2682 49),Z6951,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z351,(R (R Z3978 u8 8) u78 78),Z351,Z351⟩,⟨Z1235,Z5006,Z1235,Z1235⟩,⟨(R u102 Z1972 102),Z5788,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2942,Z7079,Z2942,Z2942⟩⟩,⟨⟨Z565,Z4384,Z565,Z565⟩,⟨Z1403,(R Z5135 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2228 107),Z6470,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3121 45),Z7422,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z941,(R (R Z4756 u8 8) u78 78),Z941,Z941⟩,⟨(R u30 (R u22 Z1533 22) 30),Z5276,(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u113 Z2511 113),Z6812,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,Z7563,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z7570,(R u1 Z5 1)⟩,⟨Z960,(R (R Z4762 u8 8) u78 78),Z960,Z960⟩,⟨(R u30 Z1538 30),Z5296,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u113 Z2516 113),(R Z6819 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z173,Z3656,Z7683,Z173⟩,⟨(R u22 Z1101 22),(R Z4891 u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5570,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2713 113),Z6956,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,(R Z4010 u8 8),Z385,Z385⟩,⟨(R Z1252 u120 120),Z5014,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u102 Z1981 102),Z5872,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2965,Z7100,Z2965,Z2965⟩⟩,⟨⟨Z579,Z4444,Z579,Z579⟩,⟨(R Z1410 u92 92),(R Z5141 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2234 107),(R Z6542 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3143 109),Z7429,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,(R Z7593 u92 92),(R u65 Z30 65)⟩,⟨Z990,(R Z4787 u8 8),Z990,Z990⟩,⟨Z1586,Z5343,Z1586,Z1586⟩,⟨(R u113 Z2550 113),Z6869,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z191,Z3756,(R Z7759 u92 92),Z191⟩,⟨Z1160,(R Z4918 u78 78),Z1160,Z1160⟩,⟨(R u43 Z1789 43),Z5616,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2795 56),Z6974,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4096,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1301,(R Z5059 u78 78),Z1301,Z1301⟩,⟨Z2032,Z6054,Z2032,Z2032⟩,⟨Z2995,Z7167,Z2995,Z2995⟩⟩,⟨⟨(R u109 Z664 109),Z4544,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1428,(R Z5172 u78 78),Z1428,Z1428⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6698,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7470,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,Z7620,(R u65 Z64 65)⟩,⟨Z1006,(R Z4824 u8 8),Z1006,Z1006⟩,⟨Z1607,Z5380,Z1607,Z1607⟩,⟨(R u113 Z2604 113),Z6893,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3842,Z7815,(R (R Z269 u8 8) u38 38)⟩,⟨Z1181,Z4945,Z1181,Z1181⟩,⟨Z1853,Z5705,Z1853,Z1853⟩,⟨(R u56 Z2841 56),Z7009,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z489,(R Z4164 u78 78),Z489,Z489⟩,⟨(R u30 Z1320 30),(R Z5081 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u112 (R u102 Z2090 102) 112),Z6218,(R u112 (R u102 Z2090 102) 112),(R u112 (R u102 Z2090 102) 112)⟩,⟨(R u107 Z3042 107),Z7234,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z776 u111 111),Z4620,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1477,Z5206,Z1477,Z1477⟩,⟨(R u109 Z2325 109),Z6735,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3258 u111 111),Z7495,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z7649 u92 92),(R u65 Z118 65)⟩,⟨(R Z1039 u92 92),(R Z4858 u8 8),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1624,Z5522,Z1624,Z1624⟩,⟨Z2663,Z6938,Z2663,Z2663⟩⟩,⟨⟨Z336,Z3875,Z7847,Z336⟩,⟨Z1199,Z4988,Z1199,Z1199⟩,⟨Z1885,Z5759,Z1885,Z1885⟩,⟨(R u56 Z2862 56),Z7029,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u43 Z532 43),Z4244,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1361,(R Z5117 u78 78),Z1361,Z1361⟩,⟨(R Z2202 u110 110),(R Z6410 u92 92),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3092,Z7406,Z3092,Z3092⟩⟩,⟨⟨Z907,(R Z4741 u8 8),Z907,Z907⟩,⟨(R u30 Z1522 30),Z5256,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u49 Z2490 49),Z6793,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3291,Z7547,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3339,Z7574,(R u1 Z12 1)⟩,⟨Z969,(R Z4768 u8 8),Z969,Z969⟩,⟨Z1573,Z5302,Z1573,Z1573⟩,⟨(R u113 Z2521 113),Z6825,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z177,Z3684,Z7708,Z177⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z4902 u8 8),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1731,Z5589,Z1731,Z1731⟩,⟨(R u113 Z2720 113),Z6960,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z392,(R Z4040 u8 8),Z392,Z392⟩,⟨Z1267,Z5020,Z1267,Z1267⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z5990 u92 92),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2972,Z7105,Z2972,Z2972⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4470,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1416,(R Z5147 u78 78),Z1416,Z1416⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6558 u92 92),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u109 Z3151 109),Z7433,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z35,Z3439,Z7605,Z35⟩,⟨Z994,(R Z4792 u8 8),Z994,Z994⟩,⟨Z1590,Z5351,Z1590,Z1590⟩,⟨(R u113 Z2554 113),Z6873,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R Z7768 u92 92),(R u1 Z195 1)⟩,⟨Z1165,Z4928,Z1165,Z1165⟩,⟨(R u107 Z1827 107),Z5653,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2827,Z6978,Z2827,Z2827⟩⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,⟨Z1306,(R Z5064 u78 78),Z1306,Z1306⟩,⟨(R Z2046 u111 111),Z6074,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2999,Z7191,Z2999,Z2999⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),Z4556,(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨Z1432,(R Z5180 u78 78),Z1432,Z1432⟩,⟨(R u107 Z2277 107),Z6716,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3211,Z7479,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z7625,(R u65 Z68 65)⟩,⟨Z1016,(R Z4835 u8 8),Z1016,Z1016⟩,⟨Z1611,Z5388,Z1611,Z1611⟩,⟨(R u113 Z2614 113),Z6904,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3854,Z7827,Z300⟩,⟨Z1185,Z4951,Z1185,Z1185⟩,⟨Z1863,Z5711,Z1863,Z1863⟩,⟨(R u56 Z2845 56),Z7013,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z501,(R Z4180 u78 78),Z501,Z501⟩,⟨(R u30 Z1326 30),(R Z5102 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6302,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3052,(R Z7255 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z789 16),Z4672,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1506,Z5225,Z1506,Z1506⟩,⟨(R u45 Z2335 45),Z6752,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3263 u111 111),Z7500,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3586,Z7667,(R u65 Z128 65)⟩,⟨(R u22 Z1044 22),(R Z4865 u8 8),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u16 Z1631 16),Z5532,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2674,Z6942,Z2674,Z2674⟩⟩,⟨⟨Z343,Z3881,Z7852,Z343⟩,⟨(R u56 Z1208 56),Z4995,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1889,Z5772,Z1889,Z1889⟩,⟨Z2893,Z7033,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z548 107),Z4272,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1383,(R Z5124 u78 78),Z1383,Z1383⟩,⟨(R Z2206 u110 110),Z6429,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3102 u92 92),Z7412,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z929,(R Z4748 u8 8),Z929,Z929⟩,⟨(R u30 Z1526 30),Z5266,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u49 Z2502 49),Z6801,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u112 Z3300 112),Z7555,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R Z7578 u92 92),(R u65 Z21 65)⟩,⟨Z979,(R Z4773 u8 8),Z979,Z979⟩,⟨Z1578,Z5328,Z1578,Z1578⟩,⟨(R u49 Z2526 49),(R Z6843 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z183,Z3712,(R Z7747 u92 92),Z183⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z4907 u78 78),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨(R Z1756 u38 38),Z5597,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2734,Z6965,Z2734,Z2734⟩⟩,⟨⟨(R Z401 u80 80),Z4056,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1279,Z5040,Z1279,Z1279⟩,⟨(R (R u102 Z1995 102) u110 110),Z6010,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2985,(R Z7133 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4492,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1420,(R Z5154 u78 78),Z1420,Z1420⟩,⟨(R u43 Z2246 43),Z6618,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u30 Z3173 30),(R Z7448 u92 92),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,Z7609,(R u1 Z39 1)⟩,⟨Z998,(R Z4798 u8 8),Z998,Z998⟩,⟨Z1599,Z5364,Z1599,Z1599⟩,⟨(R u113 Z2558 113),Z6879,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,Z7803,(R u65 Z226 65)⟩,⟨Z1170,Z4935,Z1170,Z1170⟩,⟨Z1837,Z5663,Z1837,Z1837⟩,⟨Z2831,(R Z6993 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z474,(R Z4142 u78 78),Z474,Z474⟩,⟨Z1310,(R Z5071 u78 78),Z1310,Z1310⟩,⟨(R u56 Z2055 56),Z6094,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u43 Z3009 43),Z7215,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z750,Z4578,Z750,Z750⟩,⟨Z1436,(R Z5191 u78 78),Z1436,Z1436⟩,⟨(R u45 Z2306 45),(R Z6721 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3235,Z7483,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z87,Z3540,Z7629,Z87⟩,⟨Z1022,(R Z4843 u8 8),Z1022,Z1022⟩,⟨Z1615,Z5402,Z1615,Z1615⟩,⟨Z2628,Z6913,Z2628,Z2628⟩⟩,⟨⟨Z328,Z3861,Z7834,Z328⟩,⟨Z1189,Z4972,Z1189,Z1189⟩,⟨Z1875,Z5723,Z1875,Z1875⟩,⟨(R u56 Z2851 56),Z7019,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4187 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,(R Z5106 u78 78),Z1353,Z1353⟩,⟨Z2155,Z6338,Z2155,Z2155⟩,⟨Z3070,Z7286,Z3070,Z3070⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4732,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1513 u94 94),Z5236,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6780,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3268,Z7518,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z156,Z3609,Z7673,Z156⟩,⟨Z1088,(R Z4870 u8 8),Z1088,Z1088⟩,⟨(R u30 (R u16 Z1641 16) 30),Z5545,(R u30 (R u16 Z1641 16) 30),(R u30 (R u16 Z1641 16) 30)⟩,⟨(R Z2679 u120 120),Z6946,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z348,Z3885,Z348,Z348⟩,⟨(R u56 Z1219 56),Z5001,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5778,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2928 113),Z7069,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4370,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1398,(R Z5128 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2222 43),Z6442,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3108 45),Z7418,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z933,(R (R Z4752 u8 8) u78 78),Z933,Z933⟩,⟨(R u30 (R u22 Z1530 22) 30),Z5271,(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u113 Z2508 113),(R Z6808 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u112 Z3309 112),Z7560,(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R Z7589 u92 92),(R u65 Z25 65)⟩,⟨Z985,(R Z4781 u8 8),Z985,Z985⟩,⟨Z1582,Z5338,Z1582,Z1582⟩,⟨(R u49 Z2530 49),Z6859,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z187,Z3719,(R Z7753 u92 92),Z187⟩,⟨Z1154,(R Z4911 u78 78),Z1154,Z1154⟩,⟨(R u102 Z1774 102),Z5610,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R (R Z2782 u86 86) u120 120),Z6969,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4082,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1286,Z5054,Z1286,Z1286⟩,⟨Z2017,Z6034,Z2017,Z2017⟩,⟨Z2991,Z7159,Z2991,Z2991⟩⟩,⟨⟨(R u109 Z657 109),Z4516,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1424,(R Z5159 u78 78),Z1424,Z1424⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6682,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3186,Z7462,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z7616,(R u1 Z44 1)⟩,⟨Z1002,(R Z4816 u8 8),Z1002,Z1002⟩,⟨Z1603,Z5373,Z1603,Z1603⟩,⟨(R u49 Z2579 49),Z6886,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3828,Z7808,(R u65 Z237 65)⟩,⟨Z1177,Z4940,Z1177,Z1177⟩,⟨Z1843,Z5670,Z1843,Z1843⟩,⟨(R Z2835 u120 120),(R Z6997 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z483,(R Z4150 u78 78),Z483,Z483⟩,⟨(R u30 Z1314 30),(R Z5076 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u112 Z2080 112),Z6174,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u107 Z3033 107),Z7223,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4588,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1466,Z5198,Z1466,Z1466⟩,⟨(R u45 Z2312 45),Z6726,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,Z7488,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3559,(R Z7645 u92 92),(R u1 Z100 1)⟩,⟨Z1034,(R Z4850 u8 8),Z1034,Z1034⟩,⟨Z1620,Z5417,Z1620,Z1620⟩,⟨(R u56 Z2647 56),Z6933,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z332,Z3866,Z7843,Z332⟩,⟨Z1195,Z4979,Z1195,Z1195⟩,⟨Z1880,Z5752,Z1880,Z1880⟩,⟨(R u56 Z2857 56),Z7023,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z512,Z4216,Z512,Z512⟩,⟨(R Z1357 u92 92),(R Z5113 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2178,Z6382,Z2178,Z2178⟩,⟨Z3076,Z7398,Z3076,Z3076⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4737 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1517 u94 94),Z5245,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z6787,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,⟨(R u56 Z3275 56),Z7541,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z165,Z3633,Z7678,Z165⟩,⟨(R Z1093 u86 86),(R Z4883 u8 8),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R (R Z1673 u92 92) u94 94),Z5556,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u49 Z2688 49),Z6952,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z352,(R (R Z3980 u8 8) u78 78),Z352,Z352⟩,⟨Z1244,Z5009,Z1244,Z1244⟩,⟨(R u102 Z1973 102),Z5805,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2946,Z7082,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z570 16),Z4416,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1404,(R Z5136 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2229 107),Z6478,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3134 109),(R Z7424 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z953,(R (R Z4757 u8 8) u78 78),Z953,Z953⟩,⟨(R u30 (R u22 Z1534 22) 30),Z5279,(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u113 Z2512 113),Z6813,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,Z7564,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,Z7571,(R u1 Z6 1)⟩,⟨Z962,(R (R Z4765 u8 8) u78 78),Z962,Z962⟩,⟨(R u30 (R u22 Z1539 22) 30),Z5297,(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨(R u113 Z2517 113),Z6822,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3658,Z7685,Z174⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z4892 u8 8),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5584,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2714 113),Z6957,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,(R Z4012 u8 8),Z386,Z386⟩,⟨(R (R Z1253 u86 86) u120 120),Z5015,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u102 Z1982 102),Z5962,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2968,Z7102,Z2968,Z2968⟩⟩,⟨⟨(R u16 Z582 16),Z4458,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1411 u92 92),(R Z5142 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2238 107),(R Z6549 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3145 109),Z7430,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R Z7594 u92 92),(R u65 Z31 65)⟩,⟨Z991,(R Z4788 u8 8),Z991,Z991⟩,⟨Z1587,Z5346,Z1587,Z1587⟩,⟨(R u113 Z2551 113),Z6870,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z192,Z3763,(R Z7760 u92 92),Z192⟩,⟨Z1161,(R Z4919 u78 78),Z1161,Z1161⟩,⟨(R u107 Z1815 107),Z5622,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2796 56),Z6975,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4100,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1302,(R Z5060 u78 78),Z1302,Z1302⟩,⟨Z2041,Z6058,Z2041,Z2041⟩,⟨Z2996,Z7171,Z2996,Z2996⟩⟩,⟨⟨(R Z665 u78 78),Z4548,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1429,(R Z5175 u78 78),Z1429,Z1429⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6705,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7474,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,Z7622,(R u65 Z65 65)⟩,⟨Z1007,(R Z4825 u8 8),Z1007,Z1007⟩,⟨Z1608,Z5381,Z1608,Z1608⟩,⟨(R u113 Z2605 113),Z6896,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3843,Z7817,(R u102 Z277 102)⟩,⟨Z1182,Z4946,Z1182,Z1182⟩,⟨Z1856,Z5707,Z1856,Z1856⟩,⟨(R u56 Z2842 56),Z7010,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z495,(R Z4166 u78 78),Z495,Z495⟩,⟨Z1323,(R Z5085 u78 78),Z1323,Z1323⟩,⟨(R u112 Z2093 112),Z6226,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u107 Z3044 107),(R Z7238 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z778 16),Z4652,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1503,Z5207,Z1503,Z1503⟩,⟨(R u109 Z2326 109),Z6742,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3260 u111 111),Z7496,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3581,(R Z7650 u92 92),(R u65 Z125 65)⟩,⟨(R Z1040 u92 92),(R Z4859 u8 8),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1625,Z5523,Z1625,Z1625⟩,⟨Z2664,Z6939,Z2664,Z2664⟩⟩,⟨⟨Z340,Z3876,Z7848,Z340⟩,⟨Z1200,Z4989,Z1200,Z1200⟩,⟨Z1886,Z5760,Z1886,Z1886⟩,⟨(R u56 Z2864 56),Z7030,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4248,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1362,(R Z5118 u78 78),Z1362,Z1362⟩,⟨(R Z2203 u110 110),Z6418,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3099,Z7407,Z3099,Z3099⟩⟩,⟨⟨Z923,(R Z4742 u8 8),Z923,Z923⟩,⟨(R u30 Z1523 30),Z5257,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u49 Z2495 49),Z6794,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u112 Z3293 112),Z7548,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z7575,(R u1 Z18 1)⟩,⟨Z970,(R Z4770 u8 8),Z970,Z970⟩,⟨Z1575,Z5310,Z1575,Z1575⟩,⟨Z2522,Z6828,Z2522,Z2522⟩⟩,⟨⟨Z178,Z3686,Z7709,Z178⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z4903 u8 8),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1745,Z5591,Z1745,Z1745⟩,⟨(R u113 Z2725 113),(R Z6961 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z395,(R Z4044 u8 8),Z395,Z395⟩,⟨Z1275,Z5023,Z1275,Z1275⟩,⟨(R (R u102 Z1991 102) u110 110),Z5998,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2976,Z7111,Z2976,Z2976⟩⟩,⟨⟨(R Z613 u80 80),Z4472,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1417,(R Z5148 u78 78),Z1417,Z1417⟩,⟨Z2242,(R Z6562 u92 92),Z2242,Z2242⟩,⟨Z3153,(R Z7434 u92 92),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,Z7606,(R u1 Z36 1)⟩,⟨Z995,(R Z4793 u8 8),Z995,Z995⟩,⟨Z1591,Z5353,Z1591,Z1591⟩,⟨(R u113 Z2555 113),Z6874,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,Z7797,(R u1 Z206 1)⟩,⟨Z1166,Z4930,Z1166,Z1166⟩,⟨(R u107 Z1828 107),Z5660,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2828,Z6979,Z2828,Z2828⟩⟩,⟨⟨Z463,(R Z4124 u78 78),Z463,Z463⟩,⟨Z1307,(R Z5066 u78 78),Z1307,Z1307⟩,⟨(R Z2047 u111 111),Z6082,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u43 Z3002 43),(R Z7192 u92 92),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u30 Z688 30),Z4563,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1433,(R Z5181 u78 78),Z1433,Z1433⟩,⟨(R u107 Z2278 107),Z6717,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3220,Z7480,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z7626,(R u65 Z69 65)⟩,⟨Z1018,(R Z4836 u8 8),Z1018,Z1018⟩,⟨Z1612,Z5389,Z1612,Z1612⟩,⟨(R u113 Z2616 113),Z6905,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3858,Z7828,Z314⟩,⟨Z1186,Z4966,Z1186,Z1186⟩,⟨Z1866,Z5714,Z1866,Z1866⟩,⟨(R u56 Z2846 56),Z7014,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z505,(R Z4182 u78 78),Z505,Z505⟩,⟨Z1341,(R Z5103 u78 78),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6318,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3063,(R Z7256 u92 92),Z3063,Z3063⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4688,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1507,Z5226,Z1507,Z1507⟩,⟨(R u45 Z2336 45),Z6758,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3264,(R Z7502 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3587,Z7668,(R u65 Z130 65)⟩,⟨Z1068,(R Z4866 u8 8),Z1068,Z1068⟩,⟨(R u30 Z1636 30),Z5540,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R Z2675 u120 120),Z6943,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,⟨(R u56 Z1210 56),Z4996,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1890,Z5773,Z1890,Z1890⟩,⟨(R u49 Z2902 49),Z7036,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4274,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1384,(R Z5125 u78 78),Z1384,Z1384⟩,⟨(R u43 Z2211 43),Z6430,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3103 u92 92),(R Z7413 u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R Z930 u86 86),(R Z4749 u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u30 (R u22 Z1527 22) 30),Z5267,(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u49 Z2505 49),Z6802,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u112 Z3302 112),Z7557,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7580,(R u65 Z22 65)⟩,⟨Z980,(R Z4774 u8 8),Z980,Z980⟩,⟨Z1579,Z5329,Z1579,Z1579⟩,⟨(R u49 Z2527 49),(R Z6844 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z184,Z3713,(R Z7748 u92 92),Z184⟩,⟨(R u30 (R u22 Z1113 22) 30),(R Z4908 u78 78),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨(R u102 Z1768 102),Z5598,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u56 (R u22 Z2749 22) 56),Z6966,(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨Z402,Z4076,Z402,Z402⟩,⟨Z1281,Z5044,Z1281,Z1281⟩,⟨Z1996,Z6014,Z1996,Z1996⟩,⟨Z2987,Z7149,Z2987,Z2987⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4508,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1421,(R Z5155 u78 78),Z1421,Z1421⟩,⟨(R u43 Z2250 43),Z6638,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u30 Z3176 30),(R Z7449 u92 92),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3470,Z7610,(R u1 Z40 1)⟩,⟨Z999,(R Z4813 u8 8),Z999,Z999⟩,⟨Z1600,Z5370,Z1600,Z1600⟩,⟨Z2574,Z6880,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3823,Z7804,(R u65 Z227 65)⟩,⟨Z1172,Z4936,Z1172,Z1172⟩,⟨Z1838,Z5665,Z1838,Z1838⟩,⟨Z2832,(R Z6994 u92 92),Z2832,Z2832⟩⟩,⟨⟨Z475,(R Z4144 u78 78),Z475,Z475⟩,⟨Z1311,(R Z5072 u78 78),Z1311,Z1311⟩,⟨(R u102 Z2076 102),Z6102,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u43 Z3018 43),Z7216,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z761,Z4580,Z761,Z761⟩,⟨Z1437,(R Z5192 u78 78),Z1437,Z1437⟩,⟨(R u45 Z2307 45),Z6723,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3236,Z7484,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z88,Z3553,Z7632,Z88⟩,⟨Z1027,(R Z4846 u8 8),Z1027,Z1027⟩,⟨Z1616,Z5405,Z1616,Z1616⟩,⟨(R u56 Z2634 56),Z6915,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z329,Z3862,Z7835,Z329⟩,⟨Z1190,Z4973,Z1190,Z1190⟩,⟨Z1876,Z5736,Z1876,Z1876⟩,⟨(R u56 Z2852 56),Z7020,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z509,(R Z4188 u78 78),Z509,Z509⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5108 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2175,Z6346,Z2175,Z2175⟩,⟨Z3073,Z7289,Z3073,Z3073⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4733 u8 8) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1514 u94 94),Z5237,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6781,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u56 Z3269 56),(R Z7525 u92 92),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z161,Z3610,Z7674,Z161⟩,⟨(R Z1089 u86 86),(R Z4873 u8 8),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u16 Z1642 16),Z5548,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2680 u120 120),Z6947,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z349,(R Z3974 u8 8),Z349,Z349⟩,⟨Z1232,Z5002,Z1232,Z1232⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5786,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2934 113),Z7076,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4380,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1399,(R Z5129 u78 78),Z1399,Z1399⟩,⟨(R u43 Z2225 43),Z6446,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3111 45),Z7419,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4754 u8 8) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u30 Z1531 30),Z5274,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u113 Z2509 113),Z6810,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3312 u120 120),Z7561,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R Z7590 u92 92),(R u65 Z27 65)⟩,⟨Z986,(R Z4782 u8 8),Z986,Z986⟩,⟨Z1583,Z5339,Z1583,Z1583⟩,⟨(R u49 Z2531 49),Z6863,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z188,Z3722,(R Z7754 u92 92),Z188⟩,⟨Z1155,(R Z4912 u78 78),Z1155,Z1155⟩,⟨(R u102 Z1775 102),Z5611,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2787,Z6970,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z4083,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1287,Z5055,Z1287,Z1287⟩,⟨Z2018,Z6042,Z2018,Z2018⟩,⟨Z2992,Z7160,Z2992,Z2992⟩⟩,⟨⟨(R u109 Z659 109),Z4520,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1425,(R Z5162 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2270 107),Z6685,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3189,Z7464,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,Z7617,(R u1 Z45 1)⟩,⟨Z1003,(R Z4817 u8 8),Z1003,Z1003⟩,⟨Z1604,Z5375,Z1604,Z1604⟩,⟨(R u49 Z2588 49),Z6887,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,Z7809,(R u65 Z239 65)⟩,⟨Z1178,Z4941,Z1178,Z1178⟩,⟨Z1847,Z5671,Z1847,Z1847⟩,⟨(R Z2836 u120 120),(R Z6998 u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z484,(R Z4152 u78 78),Z484,Z484⟩,⟨Z1317,(R Z5077 u78 78),Z1317,Z1317⟩,⟨(R u112 Z2084 112),Z6182,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u107 Z3035 107),Z7225,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4596,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u30 Z1467 30),Z5199,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2322 109),Z6727,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3244,Z7490,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3560,(R Z7646 u92 92),(R u65 Z115 65)⟩,⟨(R Z1036 u92 92),(R Z4853 u8 8),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1621,Z5511,Z1621,Z1621⟩,⟨Z2648,Z6934,Z2648,Z2648⟩⟩,⟨⟨Z333,Z3868,Z7844,Z333⟩,⟨Z1196,Z4980,Z1196,Z1196⟩,⟨Z1881,Z5754,Z1881,Z1881⟩,⟨(R u56 Z2858 56),Z7024,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4220,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1358 u94 94),(R Z5114 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2179,Z6390,Z2179,Z2179⟩,⟨Z3077,Z7399,Z3077,Z3077⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4738 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1518,Z5247,Z1518,Z1518⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z6788,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,⟨Z3277,Z7542,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3637,Z7679,(R Z166 u8 8)⟩,⟨Z1094,(R Z4886 u8 8),Z1094,Z1094⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5557,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2694 49),Z6953,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z380,(R Z3984 u8 8),Z380,Z380⟩,⟨(R (R Z1249 u86 86) u120 120),Z5010,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u102 Z1975 102),Z5814,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2958,Z7091,Z2958,Z2958⟩⟩,⟨⟨(R u16 Z571 16),Z4426,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1407 u92 92),(R Z5137 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2230 107),Z6486,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3137 109),Z7426,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z957,(R (R Z4758 u8 8) u78 78),Z957,Z957⟩,⟨(R u30 Z1535 30),Z5282,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u113 Z2513 113),Z6814,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,Z7565,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z7572,(R u1 Z8 1)⟩,⟨Z967,(R (R Z4766 u8 8) u78 78),Z967,Z967⟩,⟨(R u30 Z1542 30),Z5300,(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u113 Z2518 113),Z6823,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z175,Z3680,(R Z7693 u92 92),Z175⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z4893 u8 8),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5586,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2718 113),Z6958,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z389,(R Z4024 u8 8),Z389,Z389⟩,⟨Z1254,Z5018,Z1254,Z1254⟩,⟨(R u102 Z1985 102),Z5974,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2970,Z7103,Z2970,Z2970⟩⟩,⟨⟨Z589,Z4462,Z589,Z589⟩,⟨Z1412,(R Z5145 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2239 107),(R Z6550 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3147 109),Z7431,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R Z7595 u92 92),(R u65 Z32 65)⟩,⟨Z992,(R Z4789 u8 8),Z992,Z992⟩,⟨Z1588,Z5349,Z1588,Z1588⟩,⟨(R u113 Z2552 113),Z6871,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z193,Z3765,(R Z7762 u92 92),Z193⟩,⟨Z1163,(R Z4920 u78 78),Z1163,Z1163⟩,⟨(R u107 Z1818 107),Z5650,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2797 56),Z6976,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1304,(R Z5061 u78 78),Z1304,Z1304⟩,⟨(R Z2043 u111 111),(R Z6062 u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2997,Z7189,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z682 16),Z4552,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1430,(R Z5176 u78 78),Z1430,Z1430⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6713,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7475,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,Z7623,(R u65 Z66 65)⟩,⟨Z1008,(R Z4828 u8 8),Z1008,Z1008⟩,⟨Z1609,Z5383,Z1609,Z1609⟩,⟨(R u113 Z2612 113),Z6897,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3847,Z7819,(R u102 Z286 102)⟩,⟨Z1183,Z4949,Z1183,Z1183⟩,⟨Z1858,Z5708,Z1858,Z1858⟩,⟨(R u56 Z2843 56),Z7011,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z499,(R Z4168 u78 78),Z499,Z499⟩,⟨(R u30 Z1324 30),(R Z5086 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6230,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3045 107),Z7246,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z780 16),Z4664,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1504,Z5222,Z1504,Z1504⟩,⟨(R u109 Z2327 109),Z6744,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3261 u111 111),Z7497,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R Z7651 u92 92),(R u65 Z126 65)⟩,⟨(R Z1041 u92 92),(R Z4861 u8 8),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u30 Z1626 30),Z5529,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2669,Z6940,Z2669,Z2669⟩⟩,⟨⟨Z341,Z3878,Z7849,Z341⟩,⟨Z1201,Z4992,Z1201,Z1201⟩,⟨Z1887,Z5768,Z1887,Z1887⟩,⟨(R u56 Z2865 56),Z7031,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4252,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1365,(R Z5120 u78 78),Z1365,Z1365⟩,⟨(R Z2204 u110 110),Z6422,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3100 u92 92),Z7408,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z924,(R Z4744 u8 8),Z924,Z924⟩,⟨(R u30 (R u22 Z1524 22) 30),Z5258,(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u49 Z2496 49),(R Z6796 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3294,Z7552,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7576,(R u65 Z19 65)⟩,⟨Z971,(R Z4771 u8 8),Z971,Z971⟩,⟨Z1576,Z5312,Z1576,Z1576⟩,⟨(R u49 Z2524 49),Z6833,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z179,Z3707,(R Z7744 u92 92),Z179⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z4904 u78 78),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R Z1754 u38 38),Z5595,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2726 113),Z6963,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z398,(R Z4048 u8 8),Z398,Z398⟩,⟨Z1276,Z5027,Z1276,Z1276⟩,⟨(R (R u102 Z1993 102) u110 110),Z6002,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2979,Z7114,Z2979,Z2979⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4476,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1418,(R Z5150 u78 78),Z1418,Z1418⟩,⟨(R u43 Z2244 43),Z6609,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3158,Z7442,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,Z7607,(R u1 Z37 1)⟩,⟨Z996,(R Z4796 u8 8),Z996,Z996⟩,⟨Z1592,Z5360,Z1592,Z1592⟩,⟨(R u113 Z2556 113),Z6875,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,Z7799,(R u65 Z221 65)⟩,⟨Z1167,Z4931,Z1167,Z1167⟩,⟨(R u107 Z1830 107),Z5661,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2829,Z6980,Z2829,Z2829⟩⟩,⟨⟨Z471,(R Z4126 u78 78),Z471,Z471⟩,⟨(R u30 Z1308 30),(R Z5067 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R Z2048 u111 111),Z6086,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u43 Z3005 43),Z7200,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z724,Z4564,Z724,Z724⟩,⟨Z1434,(R Z5182 u78 78),Z1434,Z1434⟩,⟨(R u45 Z2297 45),Z6718,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3232,Z7481,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,Z7627,(R u65 Z70 65)⟩,⟨Z1019,(R Z4837 u8 8),Z1019,Z1019⟩,⟨Z1613,Z5400,Z1613,Z1613⟩,⟨(R u113 Z2617 113),(R Z6907 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,Z3859,Z7829,Z320⟩,⟨Z1187,Z4968,Z1187,Z1187⟩,⟨Z1869,Z5715,Z1869,Z1869⟩,⟨(R u56 Z2847 56),Z7016,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4184 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1342,(R Z5104 u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6330,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3065,Z7278,Z3065,Z3065⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z4692,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1509,Z5228,Z1509,Z1509⟩,⟨(R u45 Z2339 45),Z6760,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3265,Z7507,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z139,Z3598,Z7669,Z139⟩,⟨Z1082,(R Z4867 u8 8),Z1082,Z1082⟩,⟨(R u30 (R u16 Z1637 16) 30),Z5542,(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨(R Z2676 u120 120),Z6944,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z346,Z3883,Z346,Z346⟩,⟨(R u56 (R u22 Z1214 22) 56),Z4999,(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨(R u45 Z1904 45),Z5776,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2921 113),Z7040,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4276,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1385,(R Z5126 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2213 43),Z6434,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3104 u92 92),Z7415,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z931 u86 86),(R Z4750 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u30 (R u22 Z1528 22) 30),Z5268,(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u113 Z2506 113),Z6806,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3303,Z7558,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z7584,(R u65 Z23 65)⟩,⟨Z983,(R Z4775 u8 8),Z983,Z983⟩,⟨Z1580,Z5330,Z1580,Z1580⟩,⟨(R u49 Z2528 49),(R Z6847 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z185,Z3715,(R Z7749 u92 92),Z185⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z4909 u78 78),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨(R u102 Z1770 102),Z5606,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u102 Z2768 102),Z6967,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z403 u80 80),Z4080,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1283,Z5045,Z1283,Z1283⟩,⟨Z2006,Z6022,Z2006,Z2006⟩,⟨Z2988,Z7152,Z2988,Z2988⟩⟩,⟨⟨(R u45 Z622 45),Z4512,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1422,(R Z5156 u78 78),Z1422,Z1422⟩,⟨(R u43 Z2251 43),Z6674,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3179,(R Z7451 u92 92),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3472,Z7612,(R u1 Z41 1)⟩,⟨Z1000,(R Z4814 u8 8),Z1000,Z1000⟩,⟨Z1601,Z5371,Z1601,Z1601⟩,⟨Z2575,Z6882,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z231 65),Z3826,Z7805,(R u65 Z231 65)⟩,⟨Z1175,Z4938,Z1175,Z1175⟩,⟨Z1840,Z5666,Z1840,Z1840⟩,⟨Z2833,(R Z6995 u92 92),Z2833,Z2833⟩⟩,⟨⟨Z478,(R Z4146 u78 78),Z478,Z478⟩,⟨(R u30 Z1312 30),(R Z5074 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u112 (R u102 Z2077 102) 112),Z6118,(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨(R u107 Z3028 107),(R Z7217 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z764,Z4582,Z764,Z764⟩,⟨Z1438,Z5194,Z1438,Z1438⟩,⟨(R u45 Z2309 45),Z6724,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3239,Z7485,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3555,Z7639,(R u1 Z89 1)⟩,⟨Z1028,(R Z4848 u8 8),Z1028,Z1028⟩,⟨Z1617,Z5415,Z1617,Z1617⟩,⟨(R u56 Z2645 56),Z6916,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z330,Z3863,Z7836,Z330⟩,⟨Z1191,Z4976,Z1191,Z1191⟩,⟨Z1877,Z5741,Z1877,Z1877⟩,⟨(R u56 Z2853 56),Z7021,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4212,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5109 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2176,Z6350,Z2176,Z2176⟩,⟨Z3074,Z7291,Z3074,Z3074⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4734 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1515 u94 94),Z5241,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u112 Z2478 112),(R Z6783 u92 92),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3271,(R Z7526 u92 92),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3613,Z7675,(R Z162 u8 8)⟩,⟨(R Z1090 u86 86),(R Z4874 u8 8),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1660,Z5549,Z1660,Z1660⟩,⟨Z2681,(R Z6949 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z350,(R Z3976 u8 8),Z350,Z350⟩,⟨Z1233,Z5003,Z1233,Z1233⟩,⟨(R u109 Z1931 109),Z5787,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2937 113),Z7078,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z559,Z4383,Z559,Z559⟩,⟨Z1400,(R Z5132 u78 78),Z1400,Z1400⟩,⟨(R u107 Z2226 107),Z6466,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3115 45),Z7420,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z936,(R (R Z4755 u8 8) u78 78),Z936,Z936⟩,⟨(R u30 Z1532 30),Z5275,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u113 Z2510 113),Z6811,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,Z7562,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R Z7591 u92 92),(R u65 Z28 65)⟩,⟨Z988,(R Z4783 u8 8),Z988,Z988⟩,⟨Z1584,Z5341,Z1584,Z1584⟩,⟨(R u49 Z2532 49),Z6865,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z189,Z3733,(R Z7755 u92 92),Z189⟩,⟨Z1158,(R Z4914 u78 78),Z1158,Z1158⟩,⟨Z1781,Z5614,Z1781,Z1781⟩,⟨(R u56 Z2790 56),Z6971,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1290,Z5056,Z1290,Z1290⟩,⟨Z2020,Z6046,Z2020,Z2020⟩,⟨Z2993,Z7163,Z2993,Z2993⟩⟩,⟨⟨(R u109 Z660 109),Z4528,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1426,(R Z5163 u78 78),Z1426,Z1426⟩,⟨(R u107 Z2271 107),Z6686,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3195,Z7468,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7618,(R u65 Z62 65)⟩,⟨Z1004,(R Z4820 u8 8),Z1004,Z1004⟩,⟨Z1605,Z5376,Z1605,Z1605⟩,⟨(R u113 Z2602 113),Z6888,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3830,Z7810,Z244⟩,⟨Z1179,Z4942,Z1179,Z1179⟩,⟨Z1849,Z5696,Z1849,Z1849⟩,⟨(R Z2837 u120 120),(R Z6999 u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z485,(R Z4154 u78 78),Z485,Z485⟩,⟨(R u30 Z1318 30),(R Z5078 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u112 (R u102 Z2086 102) 112),Z6186,(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨(R u107 Z3037 107),(R Z7228 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4600,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u30 Z1468 30),Z5201,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2323 109),Z6729,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,(R Z7491 u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R Z7647 u92 92),(R u65 Z116 65)⟩,⟨(R Z1037 u92 92),(R Z4856 u8 8),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1622,Z5519,Z1622,Z1622⟩,⟨Z2652,Z6935,Z2652,Z2652⟩⟩,⟨⟨Z334,Z3873,Z7845,Z334⟩,⟨Z1197,Z4981,Z1197,Z1197⟩,⟨Z1882,Z5755,Z1882,Z1882⟩,⟨(R u56 Z2859 56),Z7027,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4228,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5115 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2197,Z6402,Z2197,Z2197⟩,⟨Z3078,(R Z7401 u92 92),Z3078,Z3078⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4739 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1520 30),Z5248,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z6789,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,⟨(R u56 Z3279 56),Z7543,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3641,Z7681,(R Z167 u8 8)⟩,⟨(R u30 (R u22 Z1097 22) 30),(R Z4887 u8 8),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5558,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2708 113),Z6954,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z382,(R Z3998 u8 8),Z382,Z382⟩,⟨(R (R Z1250 u86 86) u120 120),Z5011,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u102 Z1976 102),Z5852,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2959,Z7095,Z2959,Z2959⟩⟩,⟨⟨(R u16 Z576 16),Z4428,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1408 u92 92),(R Z5138 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2232 107),Z6518,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3139 109),Z7427,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z958,(R (R Z4759 u8 8) u78 78),Z958,Z958⟩,⟨(R u30 (R u22 Z1536 22) 30),Z5284,(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u113 Z2514 113),Z6816,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3322,Z7567,Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29921 ok29921)
