import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s29380 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 212253) (lf 3589) (lf 3589)) (node (lf 21650812559) (lf 7470652178059288) (lf 21650812559) (lf 21650812559)) (node (lf 17066905129112) (lf 29972569102) (lf 17066905129112) (lf 17066905129112)) (node (lf 58042572) (lf 6274245542300692) (lf 58042572) (lf 58042572))) (node (node (lf 9808650761) (lf 197963) (lf 9808650761) (lf 9808650761)) (node (lf 14103628297) (lf 12390737405982) (lf 14103628297) (lf 14103628297)) (node (lf 13578312261) (lf 29974110246) (lf 13578312261) (lf 13578312261)) (node (lf 8671741968485542) (lf 16791216646192) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 73231) (lf 21917368344) (lf 73231) (lf 73231)) (node (lf 31859235493) (lf 14041878659116) (lf 31859235493) (lf 31859235493)) (node (lf 5984586550283113484) (lf 5780425768183816) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62247601) (lf 13081977060390) (lf 62247601) (lf 62247601))) (node (node (lf 12389946041476) (lf 17481641819208) (lf 12389946041476) (lf 12389946041476)) (node (lf 25146780339) (lf 17070110579776) (lf 25146780339) (lf 25146780339)) (node (lf 114393) (lf 25274947596) (lf 114393) (lf 114393)) (lf 65918651))) (node (node (node (lf 71303) (lf 197927) (lf 71303) (lf 71303)) (node (lf 84643) (lf 17475181248536) (lf 84643) (lf 84643)) (node (lf 25684694683) (lf 15348104454164) (lf 25684694683) (lf 25684694683)) (node (lf 58987) (lf 25271771156) (lf 58987) (lf 58987))) (node (node (lf 22722978441) (lf 211297) (lf 22722978441) (lf 22722978441)) (node (lf 44386953) (lf 14589760677918) (lf 44386953) (lf 44386953)) (node (lf 20745735) (lf 16246161070122) (lf 20745735) (lf 20745735)) (node (lf 65393353) (lf 26348658756) (lf 65393353) (lf 65393353))) (node (node (lf 2285640201) (lf 17480961031198) (lf 2285640201) (lf 2285640201)) (node (lf 50160271) (lf 13768073445428) (lf 50160271) (lf 50160271)) (node (lf 14919441935) (lf 15964429144072) (lf 14919441935) (lf 14919441935)) (node (lf 125557) (lf 13494294972458) (lf 125557) (lf 125557))) (node (node (lf 41758343) (lf 8947295231422480) (lf 41758343) (lf 41758343)) (node (lf 21181182003220) (lf 14183617829964) (lf 21181182003220) (lf 21181182003220)) (node (lf 31765077) (lf 13494287108108) (lf 31765077) (lf 31765077)) (lf 65089))) (node (node (node (lf 9705989) (lf 207153) (lf 9705989) (lf 9705989)) (node (lf 30780246661) (lf 23110637596) (lf 30780246661) (lf 30780246661)) (node (lf 8740697655) (lf 29977296946) (lf 8740697655) (lf 8740697655)) (node (lf 30724709) (lf 16239850215460) (lf 30724709) (lf 30724709))) (node (node (lf 40704651) (lf 199021) (lf 40704651) (lf 40704651)) (node (lf 31590275755) (lf 13766462832680) (lf 31590275755) (lf 31590275755)) (node (lf 5912387943877871624) (lf 16797529073712) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61707947) (lf 11429465836580) (lf 61707947) (lf 61707947))) (node (node (lf 23794622089) (lf 24201969716) (lf 23794622089) (lf 23794622089)) (node (lf 16380783056014) (lf 8738530559816758) (lf 16380783056014) (lf 16380783056014)) (node (lf 10892382737) (lf 12942114313224) (lf 10892382737) (lf 10892382737)) (node (lf 16868812368052) (lf 15968198250546) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 42283669) (lf 7189451003418640) (lf 42283669) (lf 42283669)) (node (lf 32932981413) (lf 29972566024) (lf 32932981413) (lf 32932981413)) (node (lf 63069) (lf 16789064443918) (lf 63069) (lf 63069)) (lf 206083))) (node (node (node (lf 69127) (lf 208191) (lf 69127) (lf 69127)) (node (lf 48059047) (lf 27405621276) (lf 48059047) (lf 48059047)) (node (lf 66944699) (lf 15348108648484) (lf 66944699) (lf 66944699)) (node (lf 64342725) (lf 25277579306) (lf 64342725) (lf 64342725))) (node (node (lf 4829408839209325572) (lf 217465) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 25413638827) (lf 14591102855208) (lf 25413638827) (lf 25413638827)) (node (lf 54368971) (lf 16247778498628) (lf 54368971) (lf 54368971)) (node (lf 25168269071438) (lf 25275965476) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 47003283) (lf 26894700608) (lf 47003283) (lf 47003283)) (node (lf 90793) (lf 17067426218042) (lf 90793) (lf 90793)) (node (lf 29718055573) (lf 13074975194120) (lf 29718055573) (lf 29718055573)) (node (lf 13237654830239832) (lf 16248984361064) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 49102491) (lf 7472850127589392) (lf 49102491) (lf 49102491)) (node (lf 48058007) (lf 29972568076) (lf 48058007) (lf 48058007)) (node (lf 108187) (lf 12116141563924) (lf 108187) (lf 108187)) (lf 200975)))) (node (node (node (node (lf 5639) (lf 220445) (lf 5639) (lf 5639)) (node (lf 7824008820896910) (lf 11840167893016) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8471209515) (lf 15348102881294) (lf 8471209515) (lf 8471209515)) (node (lf 65119) (lf 8596414117465108) (lf 65119) (lf 65119))) (node (node (lf 4758337233296296964) (lf 210255) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 44388005) (lf 8738252460682270) (lf 44388005) (lf 44388005)) (node (lf 28642218693) (lf 14523476500522) (lf 28642218693) (lf 28642218693)) (node (lf 12674634408839208) (lf 16379168218162) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 38084235) (lf 17480959458328) (lf 38084235) (lf 38084235)) (node (lf 8316454742348964) (lf 17065547169836) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 31867640517) (lf 12939161511944) (lf 31867640517) (lf 31867640517)) (node (lf 62511280) (lf 16243073013798) (lf 62511280) (lf 62511280))) (node (node (lf 14592727393412) (lf 27700019278) (lf 14592727393412) (lf 14592727393412)) (node (lf 32664020627) (lf 17483234322496) (lf 32664020627) (lf 32664020627)) (node (lf 108231) (lf 15964430192652) (lf 108231) (lf 108231)) (lf 33349183))) (node (node (node (lf 75403) (lf 207143) (lf 75403) (lf 75403)) (node (lf 84517) (lf 14588955371544) (lf 84517) (lf 84517)) (node (lf 8809175004832922) (lf 29969391636) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 120549) (lf 13076585806868) (lf 120549) (lf 120549))) (node (node (lf 7047339141565572) (lf 220075) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 61170345) (lf 11842323765288) (lf 61170345) (lf 61170345)) (node (lf 60661447) (lf 16795916888106) (lf 60661447) (lf 60661447)) (node (lf 8741766846058664) (lf 31180509264) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 10876100105) (lf 22591356968) (lf 10876100105) (lf 10876100105)) (node (lf 44912271) (lf 24184389684) (lf 44912271) (lf 44912271)) (node (lf 6020685853485732878) (lf 5851894024521736) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 30714421) (lf 16380513016874) (lf 30714421) (lf 30714421))) (node (node (lf 78361) (lf 19352533008) (lf 78361) (lf 78361)) (node (lf 64318131) (lf 17482160586828) (lf 64318131) (lf 64318131)) (node (lf 25473561) (lf 16380505152524) (lf 25473561) (lf 25473561)) (lf 62049))) (node (node (node (lf 18106885) (lf 205107) (lf 18106885) (lf 18106885)) (node (lf 6345029317903492) (lf 24444431388) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 17062723127) (lf 29980442686) (lf 17062723127) (lf 17062723127)) (node (lf 28625477) (lf 12116950016038) (lf 28625477) (lf 28625477))) (node (node (lf 53288587) (lf 197999) (lf 53288587) (lf 53288587)) (node (lf 88621) (lf 22573776936) (lf 88621) (lf 88621)) (node (lf 31329718981) (lf 28371417156) (lf 31329718981) (lf 31329718981)) (node (lf 28625485) (lf 12942121653284) (lf 28625485) (lf 28625485))) (node (node (lf 23798817421) (lf 24470388790) (lf 23798817421) (lf 23798817421)) (node (lf 8737020457) (lf 14592978747446) (lf 8737020457) (lf 8737020457)) (node (lf 13040392721) (lf 12112902512648) (lf 13040392721) (lf 13040392721)) (node (lf 33353271) (lf 13494568126526) (lf 33353271) (lf 33353271))) (node (node (lf 29167530633) (lf 7190000759236624) (lf 29167530633) (lf 29167530633)) (node (lf 93751) (lf 15347295998984) (lf 93751) (lf 93751)) (node (lf 63003) (lf 8174200843947022) (lf 63003) (lf 63003)) (lf 222127))) (node (node (node (lf 37556871) (lf 220481) (lf 37556871) (lf 37556871)) (node (lf 60649127) (lf 34124382236) (lf 60649127) (lf 60649127)) (node (lf 34275683999) (lf 15349987703844) (lf 34275683999) (lf 34275683999)) (node (lf 29151847) (lf 15965777612842) (lf 29151847) (lf 29151847))) (node (node (lf 23257750155) (lf 212349) (lf 23257750155) (lf 23257750155)) (node (lf 23264578189) (lf 8953895522463784) (lf 23264578189) (lf 23264578189)) (node (lf 54367883) (lf 16248993536104) (lf 54367883) (lf 54367883)) (node (lf 122603) (lf 16792828307492) (lf 122603) (lf 122603))) (node (node (lf 11416121877) (lf 25198627) (lf 11416121877) (lf 11416121877)) (node (lf 46486161) (lf 17479744667706) (lf 46486161) (lf 46486161)) (node (lf 8600134121530516) (lf 16373517950984) (lf 8600134121530516) (lf 8600134121530516)) (lf 65399529)) (node (node (lf 19520230533132) (lf 8950868644239376) (lf 19520230533132) (lf 19520230533132)) (node (lf 48065177) (lf 15347297047564) (lf 48065177) (lf 48065177)) (node (lf 8811378329097370) (lf 13490531108884) (lf 8811378329097370) (lf 8811378329097370)) (lf 213265)))) (node (node (node (node (lf 34315) (lf 217375) (lf 34315) (lf 34315)) (node (lf 42286232) (lf 12527362665496) (lf 42286232) (lf 42286232)) (node (lf 25685227179) (lf 16247764342798) (lf 25685227179) (lf 25685227179)) (node (lf 114335) (lf 12942922768404) (lf 114335) (lf 114335))) (node (node (lf 22720877191) (lf 214357) (lf 22720877191) (lf 22720877191)) (node (lf 23800925833) (lf 8738527338591262) (lf 23800925833) (lf 23800925833)) (node (lf 28642216581) (lf 29979923498) (lf 28642216581) (lf 28642216581)) (node (lf 65393383) (lf 49365072) (lf 65393383) (lf 65393383))) (node (node (lf 41755279) (lf 42778652) (lf 41755279) (lf 41755279)) (node (lf 8316454742345868) (lf 8951009841290284) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 16247378252996) (lf 8595175556261896) (lf 16247378252996) (lf 16247378252996)) (node (lf 30729779) (lf 8387371883595814) (lf 30729779) (lf 30729779))) (node (node (lf 14430743) (lf 33328787552) (lf 14430743) (lf 14430743)) (node (lf 8527424074368146) (lf 7473132521691208) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 126687) (lf 12941310052364) (lf 126687) (lf 126687)) (lf 34290392767))) (node (node (node (lf 99987) (lf 199979) (lf 99987) (lf 99987)) (node (lf 5262036981152760836) (lf 12528165338140) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25416264365) (lf 29973626916) (lf 25416264365) (lf 25416264365)) (node (lf 120551) (lf 11704364717092) (lf 120551) (lf 120551))) (node (node (lf 7048439728771716) (lf 202083) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 10488934528992266) (lf 12392079583272) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 11966648901) (lf 29979926576) (lf 11966648901) (lf 11966648901)) (node (lf 29152811) (lf 16248977021032) (lf 29152811) (lf 29152811))) (node (node (lf 10884489741) (lf 26217578540) (lf 10884489741) (lf 10884489741)) (node (lf 62740111) (lf 7472854959427636) (lf 62740111) (lf 62740111)) (node (lf 15283559959694) (lf 6907425195051016) (lf 15283559959694) (lf 15283559959694)) (node (lf 32947153589) (lf 13081979681840) (lf 32947153589) (lf 32947153589))) (node (node (lf 9857674860046344) (lf 11564216242192) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 32930883237) (lf 17070915895380) (lf 32930883237) (lf 32930883237)) (node (lf 56994505) (lf 11291506264078) (lf 56994505) (lf 56994505)) (lf 197891))) (node (node (node (lf 51712645) (lf 220469) (lf 51712645) (lf 51712645)) (node (lf 8034429470852228) (lf 26862452764) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 17062196767) (lf 31730778220) (lf 17062196767) (lf 17062196767)) (node (lf 26511909) (lf 13491339560998) (lf 26511909) (lf 26511909))) (node (node (lf 72205) (lf 209263) (lf 72205) (lf 72205)) (node (lf 6051088909) (lf 7261747114709032) (lf 6051088909) (lf 6051088909)) (node (lf 14870436743304) (lf 31733938284) (lf 14870436743304) (lf 14870436743304)) (node (lf 62248621) (lf 6697147352768548) (lf 62248621) (lf 62248621))) (node (node (lf 12116140825740) (lf 17480967322678) (lf 12116140825740) (lf 12116140825740)) (node (lf 10700453749739536) (lf 14592981903414) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 108227) (lf 8597237140579336) (lf 108227) (lf 108227)) (node (lf 65400503) (lf 16793103034430) (lf 65400503) (lf 65400503))) (node (node (lf 79387) (lf 13763241607184) (lf 79387) (lf 79387)) (node (lf 10915272581735446) (lf 15349980363784) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 113355) (lf 13494287632398) (lf 113355) (lf 113355)) (lf 208137))) (node (node (node (lf 39657095) (lf 202053) (lf 39657095) (lf 39657095)) (node (lf 6587436581) (lf 8948396622106654) (lf 6587436581) (lf 6587436581)) (node (lf 42966744112) (lf 16385209064484) (lf 42966744112) (lf 42966744112)) (node (lf 62771943) (lf 12255731147824) (lf 62771943) (lf 62771943))) (node (node (lf 27560059533) (lf 210303) (lf 27560059533) (lf 27560059533)) (node (lf 31855040141) (lf 12392616454188) (lf 31855040141) (lf 31855040141)) (node (lf 14649955909) (lf 11013942417416) (lf 14649955909) (lf 14649955909)) (node (lf 66969295) (lf 8600951750447140) (lf 66969295) (lf 66969295))) (node (node (lf 4974933052512019460) (lf 33328787520) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 7932765715) (lf 26868748352) (lf 7932765715) (lf 7932765715)) (node (lf 61017) (lf 5780426305054732) (lf 61017) (lf 61017)) (lf 128635)) (node (node (lf 9998687764228108) (lf 17061789089808) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 65367705) (lf 29979908108) (lf 65367705) (lf 65367705)) (node (lf 25475613) (lf 16789066016788) (lf 25475613) (lf 25475613)) (lf 206101)))) (node (node (node (node (lf 71301) (lf 202021) (lf 71301) (lf 71301)) (node (lf 18979) (lf 13764315349016) (lf 18979) (lf 18979)) (node (lf 25416263323) (lf 15346762271764) (lf 25416263323) (lf 25416263323)) (node (lf 58981) (lf 8597101312237588) (lf 58981) (lf 58981))) (node (node (lf 22720877189) (lf 210263) (lf 22720877189) (lf 22720877189)) (node (lf 31317118601) (lf 14589757521950) (lf 31317118601) (lf 31317118601)) (node (lf 8036632260609156) (lf 28364546090) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65393381) (lf 32798490740) (lf 65393381) (lf 65393381))) (node (node (lf 41754247) (lf 21918941214) (lf 41754247) (lf 41754247)) (node (lf 62743211) (lf 12531120761908) (lf 62743211) (lf 62743211)) (node (lf 8318657665534092) (lf 12116138418184) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 65924851) (lf 8601364335746086) (lf 65924851) (lf 65924851))) (node (node (lf 40185479) (lf 34124382275) (lf 40185479) (lf 40185479)) (node (lf 15717393957) (lf 14595397822536) (lf 15717393957) (lf 15717393957)) (node (lf 126615) (lf 12942115361804) (lf 126615) (lf 126615)) (lf 17556546632894))) (node (node (node (lf 5509637) (lf 208171) (lf 5509637) (lf 5509637)) (node (lf 5263726381305709572) (lf 17475986537500) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 49640620) (lf 29975199786) (lf 49640620) (lf 49640620)) (node (lf 124611) (lf 13078754262052) (lf 124611) (lf 124611))) (node (node (lf 11279883) (lf 201065) (lf 11279883) (lf 11279883)) (node (lf 10492234942923786) (lf 8949360036965416) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 14114132489) (lf 29976731696) (lf 14114132489) (lf 14114132489)) (node (lf 62248651) (lf 5992772710976548) (lf 62248651) (lf 62248651))) (node (node (lf 19499129481) (lf 23128227884) (lf 19499129481) (lf 19499129481)) (node (lf 62750351) (lf 17478939361332) (lf 62750351) (lf 62750351)) (node (lf 10892384841) (lf 6203875186985992) (lf 10892384841) (lf 10892384841)) (node (lf 32943483573) (lf 16243075635248) (lf 32943483573) (lf 32943483573))) (node (node (lf 21649239689) (lf 11564224630800) (lf 21649239689) (lf 21649239689)) (node (lf 47532693) (lf 15343269451784) (lf 47532693) (lf 47532693)) (node (lf 56988313) (lf 25274948622) (lf 56988313) (lf 56988313)) (lf 201987))) (node (node (node (lf 43330181) (lf 212283) (lf 43330181) (lf 43330181)) (node (lf 10351222039006754) (lf 33317486620) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 50165431) (lf 32807665780) (lf 50165431) (lf 50165431)) (node (lf 61196965) (lf 16377557605414) (lf 61196965) (lf 61196965))) (node (node (lf 10346568203) (lf 207221) (lf 10346568203) (lf 10346568203)) (node (lf 14642600485) (lf 14041347037224) (lf 14642600485) (lf 14642600485)) (node (lf 15971962423432) (lf 15972899016766) (lf 15971962423432) (lf 15971962423432)) (node (lf 16317982808236) (lf 12943195399204) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 13380115) (lf 14044994508858) (lf 13380115) (lf 13380115)) (node (lf 10700453749739536) (lf 14043757707322) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 15725791765) (lf 15968187240456) (lf 15725791765) (lf 15725791765)) (node (lf 66973367) (lf 16793908340804) (lf 66973367) (lf 66973367))) (node (node (lf 15481371) (lf 19352551440) (lf 15481371) (lf 15481371)) (node (lf 64843443) (lf 16247762769928) (lf 64843443) (lf 64843443)) (node (lf 128735) (lf 16380505676814) (lf 128735) (lf 128735)) (lf 204045))) (node (node (node (lf 52252295) (lf 211273) (lf 52252295) (lf 52252295)) (node (lf 14105727527) (lf 8948671500015646) (lf 14105727527) (lf 14105727527)) (node (lf 102083) (lf 15348109172774) (lf 102083) (lf 102083)) (node (lf 62770887) (lf 23664304176) (lf 62770887) (lf 62770887))) (node (node (lf 7189451020506244) (lf 26210238480) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 25413638797) (lf 12804924929068) (lf 25413638797) (lf 25413638797)) (node (lf 14651005453) (lf 11014210853896) (lf 14651005453) (lf 14651005453)) (node (lf 66969295) (lf 8174891259944998) (lf 66969295) (lf 66969295))) (node (node (lf 28635900563) (lf 14045667956808) (lf 28635900563) (lf 28635900563)) (node (lf 5516420955310679586) (lf 27405621312) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 36375) (lf 11291505739788) (lf 36375) (lf 36375)) (lf 66975475)) (node (node (lf 10069198377858070) (lf 17062862796824) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 65360537) (lf 15972885909516) (lf 65360537) (lf 65360537)) (node (lf 47693) (lf 6907426805663764) (lf 47693) (lf 47693)) (lf 214297))))) (node (node (node (node (node (lf 5637) (lf 215325) (lf 5637) (lf 5637)) (node (lf 25677872783) (lf 11565298372632) (lf 25677872783) (lf 25677872783)) (node (lf 33333792920) (lf 15346492262414) (lf 33333792920) (lf 33333792920)) (node (lf 114271) (lf 12941580586004) (lf 114271) (lf 114271))) (node (node (lf 9808654857) (lf 211277) (lf 9808654857) (lf 9808654857)) (node (lf 14105727497) (lf 6556821374921758) (lf 14105727497) (lf 14105727497)) (node (lf 5840188786643076100) (lf 15972892725286) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 119401) (lf 25279676466) (lf 119401) (lf 119401))) (node (node (lf 10611335695) (lf 26212335640) (lf 10611335695) (lf 10611335695)) (node (lf 31855037069) (lf 14179318136876) (lf 31855037069) (lf 31855037069)) (node (lf 31863445189) (lf 5991532002289672) (lf 31863445189) (lf 31863445189)) (node (lf 62511336) (lf 13494293923878) (lf 62511336) (lf 62511336))) (node (node (lf 14588969297028) (lf 14183643782220) (lf 14588969297028) (lf 14588969297028)) (node (lf 25146254995) (lf 17482429013056) (lf 25146254995) (lf 25146254995)) (node (lf 111303) (lf 13078212148236) (lf 111303) (lf 111303)) (lf 60013))) (node (node (node (lf 75399) (lf 200999) (lf 75399) (lf 75399)) (node (lf 85667) (lf 7472851201331224) (lf 85667) (lf 85667)) (node (lf 33738815147) (lf 28369299476) (lf 33738815147) (lf 33738815147)) (node (lf 54851) (lf 15968190386196) (lf 54851) (lf 54851))) (node (node (lf 27017945737) (lf 213345) (lf 27017945737) (lf 27017945737)) (node (lf 61166245) (lf 17063668138014) (lf 61166245) (lf 61166245)) (node (lf 54366919) (lf 16247771682858) (lf 54366919) (lf 54366919)) (node (lf 65393321) (lf 16244145182788) (lf 65393321) (lf 65393321))) (node (node (lf 6581132813) (lf 13425306530856) (lf 6581132813) (lf 6581132813)) (node (lf 62750385) (lf 14042952400948) (lf 62750385) (lf 62750385)) (node (lf 14918915599) (lf 16239307053064) (lf 14918915599) (lf 14918915599)) (node (lf 31779413) (lf 25277538346) (lf 31779413) (lf 31779413))) (node (node (lf 48053911) (lf 19344144400) (lf 48053911) (lf 48053911)) (node (lf 49638067) (lf 8739907902151756) (lf 49638067) (lf 49638067)) (node (lf 23374361) (lf 25269673996) (lf 23374361) (lf 23374361)) (lf 33354337))) (node (node (node (lf 18094597) (lf 197939) (lf 18094597) (lf 18094597)) (node (lf 24338844293) (lf 24175994908) (lf 24338844293) (lf 24338844293)) (node (lf 8740697631) (lf 49365075) (lf 8740697631) (lf 8740697631)) (node (lf 27576901) (lf 16377289169956) (lf 27576901) (lf 27576901))) (node (node (lf 44898955) (lf 203117) (lf 44898955) (lf 44898955)) (node (lf 49108619) (lf 14041341788200) (lf 49108619) (lf 49108619)) (node (lf 31325523653) (lf 15349991373874) (lf 31325523653) (lf 31325523653)) (node (lf 8812479994762410) (lf 8174203796737060) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 23798817423) (lf 26219692084) (lf 23798817423) (lf 23798817423)) (node (lf 16380783053966) (lf 8949636793922614) (lf 16380783053966) (lf 16380783053966)) (node (lf 13040393745) (lf 11700585649160) (lf 13040393745) (lf 13040393745)) (node (lf 17075373451444) (lf 16380515114034) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 40184457) (lf 8737563386861584) (lf 40184457) (lf 40184457)) (node (lf 32932981397) (lf 15346490689544) (lf 32932981397) (lf 32932981397)) (node (lf 47643) (lf 5851894829828110) (lf 47643) (lf 47643)) (lf 207763))) (node (node (node (lf 3936775) (lf 209815) (lf 3936775) (lf 3936775)) (node (lf 44387975) (lf 27674057756) (lf 44387975) (lf 44387975)) (node (lf 34275686047) (lf 15348377084964) (lf 34275686047) (lf 34275686047)) (node (lf 64342693) (lf 13079559568426) (lf 64342693) (lf 64342693))) (node (node (lf 4830535838627795972) (lf 199555) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 23801976461) (lf 8951421621282856) (lf 23801976461) (lf 23801976461)) (node (lf 61709003) (lf 31197024336) (lf 61709003) (lf 61709003)) (node (lf 25168269069390) (lf 15968194580516) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 7400970914441363) (lf 27431573568) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 90769) (lf 17479744651322) (lf 90769) (lf 90769)) (node (lf 32939281045) (lf 13487292057608) (lf 32939281045) (lf 32939281045)) (node (lf 33485089513) (lf 16386423315560) (lf 33485089513) (lf 33485089513))) (node (node (lf 49100435) (lf 13763247902736) (lf 49100435) (lf 49100435)) (node (lf 64843431) (lf 15346491738124) (lf 64843431) (lf 64843431)) (node (lf 128715) (lf 12253580518420) (lf 128715) (lf 128715)) (lf 206095)))) (node (node (node (node (lf 9735) (lf 210207) (lf 9735) (lf 9735)) (node (lf 7824008820894862) (lf 12389923711000) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 11056284949046298) (lf 15348371317774) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 48671) (lf 12942117458964) (lf 48671) (lf 48671))) (node (node (lf 4758337233298133510) (lf 216399) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 22726658697) (lf 8949358694788126) (lf 22726658697) (lf 22726658697)) (node (lf 30791799493) (lf 15348110221354) (lf 30791799493) (lf 30791799493)) (node (lf 12673603213496360) (lf 16791485081650) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 27821153931) (lf 26221245468) (lf 27821153931) (lf 27821153931)) (node (lf 8315629705185420) (lf 17477865603116) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 29715958413) (lf 6906325683415048) (lf 29715958413) (lf 29715958413)) (node (lf 62509232) (lf 16380511968294) (lf 62509232) (lf 62509232))) (node (node (lf 14592728181380) (lf 28496937044) (lf 14592728181380) (lf 14592728181380)) (node (lf 6556824359486610) (lf 33317503040) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 126675) (lf 16239308101644) (lf 126675) (lf 126675)) (lf 6885977045520137278))) (node (node (node (lf 83595) (lf 208167) (lf 83595) (lf 83595)) (node (lf 7125357093) (lf 8740313239693336) (lf 7125357093) (lf 7125357093)) (node (lf 8809175004828826) (lf 15972888006676) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 124645) (lf 13488902670356) (lf 124645) (lf 124645))) (node (node (lf 7048438653193348) (lf 221537) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 61166217) (lf 12392071194664) (lf 61166217) (lf 61166217)) (node (lf 54365831) (lf 16797527500842) (lf 54365831) (lf 54365831)) (node (lf 120427) (lf 31717382224) (lf 120427) (lf 120427))) (node (node (lf 10884489743) (lf 26216546344) (lf 10884489743) (lf 10884489743)) (node (lf 62740135) (lf 17066620911668) (lf 62740135) (lf 62740135)) (node (lf 6020685853485730830) (lf 6203737748031496) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6705586425683814452) (lf 12943198544944) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 19244814706696) (lf 6062589015505936) (lf 19244814706696) (lf 19244814706696)) (node (lf 25414690469) (lf 17070110589006) (lf 25414690469) (lf 25414690469)) (node (lf 31765065) (lf 16792822016012) (lf 31765065) (lf 31765065)) (lf 62017))) (node (node (node (lf 37032581) (lf 207155) (lf 37032581) (lf 37032581)) (node (lf 8034429471640226) (lf 24452819996) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 17062723103) (lf 55394384) (lf 17062723103) (lf 17062723103)) (node (lf 28625445) (lf 12254388970534) (lf 28625445) (lf 28625445))) (node (node (lf 44906123) (lf 201071) (lf 44906123) (lf 44906123)) (node (lf 6588487205) (lf 17065010298920) (lf 6588487205) (lf 6588487205)) (node (lf 31325522569) (lf 29982029892) (lf 31325522569) (lf 31325522569)) (node (lf 28613165) (lf 11704343745572) (lf 28613165) (lf 28613165))) (node (node (lf 23798817417) (lf 26220199990) (lf 23798817417) (lf 23798817417)) (node (lf 6588486161) (lf 24452825142) (lf 6588486161) (lf 6588486161)) (node (lf 13040390673) (lf 8174887233413128) (lf 13040390673) (lf 13040390673)) (node (lf 65400563) (lf 25550692414) (lf 65400563) (lf 65400563))) (node (node (lf 56967833) (lf 12388858357776) (lf 56967833) (lf 56967833)) (node (lf 8470160935) (lf 15348101308424) (lf 8470160935) (lf 8470160935)) (node (lf 6237280849675981850) (lf 8385307078052878) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 198921))) (node (node (node (lf 39654023) (lf 222127) (lf 39654023) (lf 39654023)) (node (lf 60640903) (lf 6555859302240286) (lf 60640903) (lf 60640903)) (node (lf 66944671) (lf 29973585956) (lf 66944671) (lf 66944671)) (node (lf 27577895) (lf 16240655521834) (lf 27577895) (lf 27577895))) (node (node (lf 27552717451) (lf 213919) (lf 27552717451) (lf 27552717451)) (node (lf 31855040165) (lf 6556685815015468) (lf 31855040165) (lf 31855040165)) (node (lf 8247326714725514) (lf 16798749354088) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 66969319) (lf 13078733290532) (lf 66969319) (lf 66969319))) (node (node (lf 11422413333) (lf 42778688) (lf 11422413333) (lf 11422413333)) (node (lf 91699) (lf 14045636759616) (lf 91699) (lf 91699)) (node (lf 8599858840176788) (lf 16785836384264) (lf 8599858840176788) (lf 8599858840176788)) (lf 65399513)) (node (node (lf 9998687764228108) (lf 14175564766224) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 65367733) (lf 15348102357004) (lf 65367733) (lf 65367733)) (node (lf 25475669) (lf 21513674772) (lf 25475669) (lf 25475669)) (lf 215313)))) (node (node (node (node (lf 34323) (lf 218399) (lf 34323) (lf 34323)) (node (lf 42286224) (lf 12527371054104) (lf 42286224) (lf 42286224)) (node (lf 25685227163) (lf 28361959444) (lf 25685227163) (lf 25685227163)) (node (lf 12391577405141072) (lf 6908251439390740) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 27015844487) (lf 217429) (lf 27015844487) (lf 27015844487)) (node (lf 31319216807) (lf 8949633572697118) (lf 31319216807) (lf 31319216807)) (node (lf 8036632798268098) (lf 15349989276714) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61198025) (lf 31187877992) (lf 61198025) (lf 61198025))) (node (node (lf 27824824975) (lf 51167260) (lf 27824824975) (lf 27824824975)) (node (lf 46487207) (lf 17065547186220) (lf 46487207) (lf 46487207)) (node (lf 15145852569740) (lf 11291504691208) (lf 15145852569740) (lf 15145852569740)) (node (lf 64875251) (lf 15965226049574) (lf 64875251) (lf 64875251))) (node (node (lf 14433815) (lf 33337176160) (lf 14433815) (lf 14433815)) (node (lf 8527424342803602) (lf 14045642004552) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 114327) (lf 6907425731921932) (lf 114327) (lf 114327)) (lf 17557085609182))) (node (node (node (lf 6836920372497540) (lf 203051) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5263726381306497570) (lf 21223193628) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25416001708) (lf 28363538470) (lf 25416001708) (lf 25416001708)) (node (lf 124647) (lf 12116681580580) (lf 124647) (lf 124647))) (node (node (lf 71179) (lf 207203) (lf 71179) (lf 71179)) (node (lf 10492234943190562) (lf 8949222598010920) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 14114132549) (lf 15349990849584) (lf 14114132549) (lf 14114132549)) (node (lf 28087851) (lf 16386952846444) (lf 28087851) (lf 28087851))) (node (node (lf 10884489737) (lf 14041878648867) (lf 10884489737) (lf 10884489737)) (node (lf 50155151) (lf 7473129837336628) (lf 50155151) (lf 50155151)) (node (lf 16385086166158) (lf 11288268785672) (lf 16385086166158) (lf 16385086166158)) (node (lf 33484557013) (lf 13494296545328) (lf 33484557013) (lf 33484557013))) (node (node (lf 19253271211016) (lf 7189176125509648) (lf 19253271211016) (lf 19253271211016)) (node (lf 49638053) (lf 17483234328660) (lf 49638053) (lf 49638053)) (node (lf 65385173) (lf 11703823127566) (lf 65385173) (lf 65385173)) (lf 199555))) (node (node (node (lf 39131781) (lf 210231) (lf 39131781) (lf 39131781)) (node (lf 85543) (lf 27400372252) (lf 85543) (lf 85543)) (node (lf 17062194719) (lf 31733923948) (lf 17062194719) (lf 17062194719)) (node (lf 62247653) (lf 22322126886) (lf 62247653) (lf 62247653))) (node (node (lf 10339228171) (lf 218023) (lf 10339228171) (lf 10339228171)) (node (lf 14641550885) (lf 7472853348814888) (lf 14641550885) (lf 14641550885)) (node (lf 15969948371080) (lf 32002373742) (lf 15969948371080) (lf 15969948371080)) (node (lf 62245581) (lf 12116660609060) (lf 62245581) (lf 62245581))) (node (node (lf 12116140825736) (lf 25007259706) (lf 12116140825736) (lf 12116140825736)) (node (lf 20899323729960) (lf 17066889363510) (lf 20899323729960) (lf 20899323729960)) (node (lf 124627) (lf 13081969196040) (lf 124627) (lf 124627)) (node (lf 66973427) (lf 26355998788) (lf 66973427) (lf 66973427))) (node (node (lf 8141339) (lf 14038120562704) (lf 8141339) (lf 8141339)) (node (lf 10915272581729302) (lf 28355633160) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 128733) (lf 25270198286) (lf 128733) (lf 128733)) (lf 198925))) (node (node (node (lf 43851399) (lf 204101) (lf 43851399) (lf 43851399)) (node (lf 5513169417) (lf 6556134180149278) (lf 5513169417) (lf 5513169417)) (node (lf 35395) (lf 16797525927972) (lf 35395) (lf 35395)) (node (lf 64869095) (lf 25279152176) (lf 64869095) (lf 64869095))) (node (node (lf 27560057477) (lf 211867) (lf 27560057477) (lf 27560057477)) (node (lf 25413638821) (lf 8949223134881836) (lf 25413638821) (lf 25413638821)) (node (lf 14651005509) (lf 12938087766024) (lf 14651005509) (lf 14651005509)) (node (lf 130799) (lf 12942122177574) (lf 130799) (lf 130799))) (node (node (lf 4974933053048890372) (lf 33337176128) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 7933290003) (lf 17069305270336) (lf 7933290003) (lf 7933290003)) (node (lf 45591) (lf 12939162560524) (lf 45591) (lf 45591)) (lf 65147)) (node (node (lf 19528687036428) (lf 17474107523088) (lf 19528687036428) (lf 19528687036428)) (node (lf 47534745) (lf 14525347691532) (lf 47534745) (lf 47534745)) (node (lf 24422989) (lf 5851895635134484) (lf 24422989) (lf 24422989)) (lf 208149)))) (node (node (node (node (lf 75397) (lf 204069) (lf 75397) (lf 75397)) (node (lf 20003) (lf 14588952215576) (lf 20003) (lf 20003)) (node (lf 33738290867) (lf 14522665423892) (lf 33738290867) (lf 33738290867)) (node (lf 51779) (lf 12943191204884) (lf 51779) (lf 51779))) (node (node (lf 27015844485) (lf 210267) (lf 27015844485) (lf 27015844485)) (node (lf 46486181) (lf 21231599646) (lf 46486181) (lf 46486181)) (node (lf 8036632797480068) (lf 29975158826) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61197001) (lf 13494560786494) (lf 61197001) (lf 61197001))) (node (node (lf 54345359) (lf 26213908510) (lf 54345359) (lf 54345359)) (node (lf 50160295) (lf 12531129150516) (lf 50160295) (lf 50160295)) (node (lf 16247378249868) (lf 12253577372680) (lf 16247378249868) (lf 16247378249868)) (node (lf 64874163) (lf 12942928535594) (lf 64874163) (lf 64874163))) (node (node (lf 48050839) (lf 34142485600) (lf 48050839) (lf 48050839)) (node (lf 15717393941) (lf 8951425916250184) (lf 15717393941) (lf 15717393941)) (node (lf 8670640303869078) (lf 12942920671244) (lf 8670640303869078) (lf 8670640303869078)) (lf 8989227831901374))) (node (node (node (lf 9703941) (lf 198961) (lf 9703941) (lf 9703941)) (node (lf 24338846373) (lf 22565376028) (lf 24338846373) (lf 24338846373)) (node (lf 25416001708) (lf 28366159920) (lf 25416001708) (lf 25416001708)) (node (lf 8530729332999330) (lf 13491071125540) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 11286027) (lf 202089) (lf 11286027) (lf 11286027)) (node (lf 49109675) (lf 12804388058152) (lf 49109675) (lf 49109675)) (node (lf 5912387943877872708) (lf 15972895346736) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62248619) (lf 6203878945082404) (lf 62248619) (lf 62248619))) (node (node (lf 21647138445) (lf 26217594924) (lf 21647138445) (lf 21647138445)) (node (lf 13080367549582) (lf 8953897133076532) (lf 13080367549582) (lf 13080367549582)) (node (lf 13040393805) (lf 12941577440264) (lf 13040393805) (lf 13040393805)) (node (lf 17075377129652) (lf 16380514589744) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 42283671) (lf 8948394743058448) (lf 42283671) (lf 42283671)) (node (lf 64318117) (lf 15343537888264) (lf 64318117) (lf 64318117)) (node (lf 65385113) (lf 13078212672526) (lf 65385113) (lf 65385113)) (lf 203659))) (node (node (node (lf 51718789) (lf 215355) (lf 51718789) (lf 51718789)) (node (lf 10351220159693830) (lf 34124365852) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 25684700831) (lf 15346766466084) (lf 25684700831) (lf 25684700831)) (node (lf 64346853) (lf 16789874468902) (lf 64346853) (lf 64346853))) (node (node (lf 6047408653) (lf 209269) (lf 6047408653) (lf 6047408653)) (node (lf 14642600461) (lf 8950871865464872) (lf 14642600461) (lf 14642600461)) (node (lf 104011) (lf 16247776925758) (lf 104011) (lf 104011)) (node (lf 122479) (lf 8175028430464036) (lf 122479) (lf 122479))) (node (node (lf 40708755) (lf 14594750326842) (lf 40708755) (lf 40708755)) (node (lf 46488233) (lf 14181197185082) (lf 46488233) (lf 46488233)) (node (lf 6128983214411523140) (lf 16243065149448) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8953906156129462) (lf 31187849296) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 15482395) (lf 17061789073424) (lf 15482395) (lf 15482395)) (node (lf 50163367) (lf 16797518587912) (lf 50163367) (lf 50163367)) (node (lf 114331) (lf 11291507836948) (lf 114331) (lf 114331)) (lf 206093))) (node (node (node (lf 70153) (lf 213321) (lf 70153) (lf 70153)) (node (lf 14103629321) (lf 6415946446563358) (lf 14103629321) (lf 14103629321)) (node (lf 104131) (lf 15348377609254) (lf 104131) (lf 104131)) (node (lf 62770855) (lf 15966582919216) (lf 62770855) (lf 62770855))) (node (node (lf 14041896524426) (lf 21915287568) (lf 14041896524426) (lf 14041896524426)) (node (lf 31859237549) (lf 12804933317676) (lf 31859237549) (lf 31859237549)) (node (lf 14649952781) (lf 12938356202504) (lf 14649952781) (lf 14649952781)) (node (lf 62773993) (lf 12943195923494) (lf 62773993) (lf 62773993))) (node (node (lf 28628560517) (lf 14183106911304) (lf 28628560517) (lf 28628560517)) (node (lf 5516420680164066322) (lf 17069842143296) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 60951) (lf 11428944694284) (lf 60951) (lf 60951)) (lf 66975467)) (node (node (lf 10069198377858062) (lf 10878095211544) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 24474898584) (lf 16247763818508) (lf 24474898584) (lf 24474898584)) (node (lf 24418845) (lf 11289879398420) (lf 24418845) (lf 24418845)) (lf 217369))))) (node (node (node (node (node (lf 9733) (lf 217373) (lf 9733) (lf 9733)) (node (lf 7821947101064334) (lf 8948395816800280) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 33333268632) (lf 14522663851022) (lf 33333268632) (lf 33333268632)) (node (lf 49759) (lf 6907564244618260) (lf 49759) (lf 49759))) (node (node (lf 4757210232804084740) (lf 212301) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 10421727417093128) (lf 12528167971870) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 5840189336398889988) (lf 16247770634278) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16267907625) (lf 15966851354674) (lf 16267907625) (lf 16267907625))) (node (node (lf 9501844199707654) (lf 21917384728) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 31859235469) (lf 14591636570156) (lf 31859235469) (lf 31859235469)) (node (lf 27567950477) (lf 6202638236395528) (lf 27567950477) (lf 27567950477)) (node (lf 32005804208) (lf 25276489766) (lf 32005804208) (lf 32005804208))) (node (node (lf 14592728181394) (lf 27431583820) (lf 14592728181394) (lf 14592728181394)) (node (lf 32664021683) (lf 28479367232) (lf 32664021683) (lf 32664021683)) (node (lf 126681) (lf 13490529011724) (lf 126681) (lf 126681)) (lf 26129806186588))) (node (node (node (lf 83591) (lf 202023) (lf 83591) (lf 83591)) (node (lf 87715) (lf 13764321644568) (lf 87715) (lf 87715)) (node (lf 6697975103968410) (lf 29979912212) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 6381115388755739682) (lf 16380507249684) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 27022140041) (lf 215393) (lf 27022140041) (lf 27022140041)) (node (lf 31317117577) (lf 17475986571294) (lf 31317117577) (lf 31317117577)) (node (lf 60658375) (lf 16383600024618) (lf 60658375) (lf 60658375)) (node (lf 61182633) (lf 16381584137284) (lf 61182633) (lf 61182633))) (node (node (lf 10876100109) (lf 22591340584) (lf 10876100109) (lf 10876100109)) (node (lf 62743183) (lf 14180391878708) (lf 62743183) (lf 62743183)) (node (lf 6020685853485732934) (lf 16376746007560) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31779381) (lf 15968196153386) (lf 31779381) (lf 31779381))) (node (node (lf 48049799) (lf 14038120544272) (lf 48049799) (lf 48049799)) (node (lf 47539877) (lf 14595934693452) (lf 47539877) (lf 47539877)) (node (lf 25473609) (lf 15968188289036) (lf 25473609) (lf 25473609)) (lf 33354305))) (node (node (node (lf 9710085) (lf 199987) (lf 9710085) (lf 9710085)) (node (lf 30783396517) (lf 24184383516) (lf 30783396517) (lf 30783396517)) (node (lf 17062723131) (lf 49365087) (lf 17062723131) (lf 17062723131)) (node (lf 27576869) (lf 16789606033444) (lf 27576869) (lf 27576869))) (node (node (lf 53287563) (lf 207213) (lf 53287563) (lf 53287563)) (node (lf 61699755) (lf 14178781265960) (lf 61699755) (lf 61699755)) (node (lf 27030030985) (lf 16247773780018) (lf 27030030985) (lf 27030030985)) (node (lf 121453) (lf 8385310030842916) (lf 121453) (lf 121453))) (node (node (lf 21647137417) (lf 17480966798388) (lf 21647137417) (lf 21647137417)) (node (lf 16380781481102) (lf 13768341880886) (lf 16380781481102) (lf 16380781481102)) (node (lf 13040392777) (lf 12942919622664) (lf 13040392777) (lf 13040392777)) (node (lf 126583) (lf 16792831977522) (lf 126583) (lf 126583))) (node (node (lf 56963733) (lf 8948669620967440) (lf 56963733) (lf 56963733)) (node (lf 32930876053) (lf 15346759126024) (lf 32930876053) (lf 32930876053)) (node (lf 42523) (lf 12941310576654) (lf 42523) (lf 42523)) (lf 208131))) (node (node (node (lf 10228231) (lf 211265) (lf 10228231) (lf 10228231)) (node (lf 60641959) (lf 28479367196) (lf 60641959) (lf 60641959)) (node (lf 50163359) (lf 28369307684) (lf 50163359) (lf 50163359)) (node (lf 60132005) (lf 13491876431914) (lf 60132005) (lf 60132005))) (node (node (lf 4830535840238408708) (lf 201607) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31856089771) (lf 17065010315304) (lf 31856089771) (lf 31856089771)) (node (lf 53843595) (lf 32002333776) (lf 53843595) (lf 53843595)) (node (lf 66969323) (lf 16243072489508) (lf 66969323) (lf 66969323))) (node (node (lf 76309) (lf 27700010048) (lf 76309) (lf 76309)) (node (lf 46488233) (lf 14593518774330) (lf 46488233) (lf 46488233)) (node (lf 8600134121530564) (lf 15961199517704) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65400565) (lf 16793084141630) (lf 65400565) (lf 65400565))) (node (node (lf 49100427) (lf 8950593766330384) (lf 49100427) (lf 49100427)) (node (lf 8668436843023510) (lf 15346760174604) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 104091) (lf 25274951700) (lf 104091) (lf 104091)) (lf 208143)))) (node (node (node (node (lf 34311) (lf 213279) (lf 34311) (lf 34311)) (node (lf 7824008685366414) (lf 12389932099608) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 11056284949042202) (lf 29979909134) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 114383) (lf 11702196261908) (lf 114383) (lf 114383))) (node (node (lf 4758337233298133508) (lf 211285) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 31317118629) (lf 12803045880862) (lf 31317118629) (lf 31317118629)) (node (lf 28641168005) (lf 14523744937002) (lf 28641168005) (lf 28641168005)) (node (lf 12674634408824872) (lf 25550733374) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 38084231) (lf 42762268) (lf 38084231) (lf 38084231)) (node (lf 8316454742348940) (lf 7191378906877996) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 31863442061) (lf 10188757149704) (lf 31863442061) (lf 31863442061)) (node (lf 61984944) (lf 16792828831782) (lf 61984944) (lf 61984944))) (node (node (lf 77335) (lf 28505325652) (lf 77335) (lf 77335)) (node (lf 8527424343074466) (lf 34124382272) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 108183) (lf 16376747056140) (lf 108183) (lf 108183)) (lf 34291445439))) (node (node (node (lf 99979) (lf 216361) (lf 99979) (lf 99979)) (node (lf 13569905189) (lf 17062862831640) (lf 13569905189) (lf 13569905189)) (node (lf 8809037429298330) (lf 16247765915668) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 117443) (lf 15962810130452) (lf 117443) (lf 117443))) (node (node (lf 7048439726935172) (lf 197987) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8174891678910600) (lf 7190003980462120) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8106588688450694) (lf 15348380230704) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29153899) (lf 31985818704) (lf 29153899) (lf 29153899))) (node (node (lf 6581131785) (lf 17480963652648) (lf 6581131785) (lf 6581131785)) (node (lf 50157199) (lf 17478939344948) (lf 50157199) (lf 50157199)) (node (lf 32132402831) (lf 6274106492733448) (lf 32132402831) (lf 32132402831)) (node (lf 33484564181) (lf 12255710176304) (lf 33484564181) (lf 33484564181))) (node (node (lf 9857674860046344) (lf 10877021469712) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25414690453) (lf 17482429022286) (lf 25414690453) (lf 25414690453)) (node (lf 23368217) (lf 11015017736206) (lf 23368217) (lf 23368217)) (lf 49729))) (node (node (node (lf 39129733) (lf 214325) (lf 39129733) (lf 39129733)) (node (lf 8033879178167428) (lf 24981304348) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8471211551) (lf 58540112) (lf 8471211551) (lf 8471211551)) (node (lf 30722629) (lf 25276530726) (lf 30722629) (lf 30722629))) (node (node (lf 53302923) (lf 203119) (lf 53302923) (lf 53302923)) (node (lf 6588487181) (lf 17477328732200) (lf 6588487181) (lf 6588487181)) (node (lf 31329718921) (lf 58554448) (lf 31329718921) (lf 31329718921)) (node (lf 12814616116631596) (lf 6274934884556836) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 6203464102779016) (lf 24470405174) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 8737020433) (lf 17066889347126) (lf 8737020433) (lf 8737020433)) (node (lf 43603) (lf 12943188059144) (lf 43603) (lf 43603)) (node (lf 66974455) (lf 15968469307454) (lf 66974455) (lf 66974455))) (node (node (lf 56963721) (lf 12526288923664) (lf 56963721) (lf 56963721)) (node (lf 10911423350197270) (lf 15348369744904) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 114397) (lf 12942115886094) (lf 114397) (lf 114397)) (lf 201993))) (node (node (node (lf 43848327) (lf 198981) (lf 43848327) (lf 43848327)) (node (lf 8104935117636742) (lf 11566095290398) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17480431529118) (lf 15972892200996) (lf 17480431529118) (lf 17480431529118)) (node (lf 29150791) (lf 16378094476330) (lf 29150791) (lf 29150791))) (node (node (lf 23257750149) (lf 215421) (lf 23257750149) (lf 23257750149)) (node (lf 25412589197) (lf 12392608065580) (lf 25412589197) (lf 25412589197)) (node (lf 105037) (lf 16386969361516) (lf 105037) (lf 105037)) (node (lf 62770895) (lf 13491050154020) (lf 62770895) (lf 62770895))) (node (node (lf 11416119813) (lf 25200192) (lf 11416119813) (lf 11416119813)) (node (lf 7933291059) (lf 14183076237376) (lf 7933291059) (lf 7933291059)) (node (lf 8600133718083732) (lf 12938357251084) (lf 8600133718083732) (lf 8600133718083732)) (lf 65393369)) (node (node (lf 19528687039508) (lf 8951006083193872) (lf 19528687039508) (lf 19528687039508)) (node (lf 48059033) (lf 15348370793484) (lf 48059033) (lf 48059033)) (node (lf 25475661) (lf 16239310198804) (lf 25475661) (lf 25475661)) (lf 198933)))) (node (node (node (node (lf 4650039322884967428) (lf 198949) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 21650550928) (lf 12802240574488) (lf 21650550928) (lf 21650550928)) (node (lf 33738816187) (lf 29972572180) (lf 33738816187) (lf 33738816187)) (node (lf 52837) (lf 12114513125396) (lf 52837) (lf 52837))) (node (node (lf 27017941639) (lf 218453) (lf 27017941639) (lf 27017941639)) (node (lf 44387977) (lf 13765120655390) (lf 44387977) (lf 44387977)) (node (lf 7473132551373956) (lf 14526160865322) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61197993) (lf 31724748908) (lf 61197993) (lf 61197993))) (node (node (lf 54338191) (lf 34142485532) (lf 54338191) (lf 54338191)) (node (lf 50160299) (lf 17477865619500) (lf 50160299) (lf 50160299)) (node (lf 16245364197516) (lf 11428943645704) (lf 16245364197516) (lf 16245364197516)) (node (lf 65923827) (lf 8389845784776742) (lf 65923827) (lf 65923827))) (node (node (lf 40185491) (lf 34124382243) (lf 40185491) (lf 40185491)) (node (lf 92725) (lf 8739769926326344) (lf 92725) (lf 92725)) (node (lf 126663) (lf 11288805656588) (lf 126663) (lf 126663)) (lf 17557085600958))) (node (node (node (lf 68101) (lf 204075) (lf 68101) (lf 68101)) (node (lf 5263725831013024772) (lf 13765120637980) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25416001708) (lf 29974151206) (lf 25416001708) (lf 25416001708)) (node (lf 118467) (lf 12254120535076) (lf 118467) (lf 118467))) (node (node (lf 3938827) (lf 209251) (lf 3938827) (lf 3938827)) (node (lf 10492233063875594) (lf 12529510149160) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 10890807817) (lf 14526162438192) (lf 10890807817) (lf 10890807817)) (node (lf 62773995) (lf 16799269709932) (lf 62773995) (lf 62773995))) (node (node (lf 9575653213215756) (lf 14041901471788) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 62750375) (lf 14592713467956) (lf 62750375) (lf 62750375)) (node (lf 16385086164110) (lf 8174062599686152) (lf 16385086164110) (lf 16385086164110)) (node (lf 33484556981) (lf 25279111216) (lf 33484556981) (lf 33484556981))) (node (node (lf 19253271209992) (lf 7259544870211600) (lf 19253271209992) (lf 19253271209992)) (node (lf 49638037) (lf 17488066179168) (lf 49638037) (lf 49638037)) (node (lf 56994457) (lf 12116139991054) (lf 56994457) (lf 56994457)) (lf 199939))) (node (node (node (lf 43326085) (lf 214327) (lf 43326085) (lf 43326085)) (node (lf 7392742919) (lf 27669331996) (lf 7392742919) (lf 7392742919)) (node (lf 11197297584796726) (lf 32002359406) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 64344805) (lf 15965240741926) (lf 64344805) (lf 64344805))) (node (node (lf 6047406603) (lf 199029) (lf 6047406603) (lf 6047406603)) (node (lf 14641550861) (lf 13766469128232) (lf 14641550861) (lf 14641550861)) (node (lf 8177644761352328) (lf 32804534388) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62245549) (lf 8174890991509540) (lf 62245549) (lf 62245549))) (node (node (lf 12116140824712) (lf 26221248570) (lf 12116140824712) (lf 12116140824712)) (node (lf 20897309151248) (lf 17479207796790) (lf 20897309151248) (lf 20897309151248)) (node (lf 108179) (lf 13494286059528) (lf 108179) (lf 108179)) (node (lf 64874167) (lf 15969274613828) (lf 64874167) (lf 64874167))) (node (node (lf 7616019) (lf 14175560040464) (lf 7616019) (lf 7616019)) (node (lf 50163379) (lf 29966245896) (lf 50163379) (lf 50163379)) (node (lf 113307) (lf 15968188813326) (lf 113307) (lf 113307)) (lf 199949))) (node (node (node (lf 52240007) (lf 206149) (lf 52240007) (lf 52240007)) (node (lf 14103629349) (lf 11840973199390) (lf 14103629349) (lf 14103629349)) (node (lf 38467) (lf 14522670142502) (lf 38467) (lf 38467)) (node (lf 61198023) (lf 13080364874800) (lf 61198023) (lf 61198023))) (node (node (lf 11839114384516) (lf 219519) (lf 11839114384516) (lf 11839114384516)) (node (lf 23801973389) (lf 12530047020076) (lf 23801973389) (lf 23801973389)) (node (lf 10891856397) (lf 6905775927597064) (lf 10891856397) (lf 10891856397)) (node (lf 122575) (lf 12942927487014) (lf 122575) (lf 122575))) (node (node (lf 4974933053049678340) (lf 34134096960) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 15450533427) (lf 17481623703616) (lf 15450533427) (lf 15450533427)) (node (lf 42567) (lf 6906326220285964) (lf 42567) (lf 42567)) (lf 63035)) (node (node (lf 81439) (lf 20417886232) (lf 81439) (lf 81439)) (node (lf 65366697) (lf 15349981412364) (lf 65366697) (lf 65366697)) (node (lf 47701) (lf 6203739358644244) (lf 47701) (lf 47701)) (lf 211225)))) (node (node (node (node (lf 83589) (lf 207141) (lf 83589) (lf 83589)) (node (lf 22051) (lf 20426293272) (lf 22051) (lf 22051)) (node (lf 25416259227) (lf 15347299144724) (lf 25416259227) (lf 25416259227)) (node (lf 54887) (lf 13081972341780) (lf 54887) (lf 54887))) (node (node (lf 27017941637) (lf 212315) (lf 27017941637) (lf 27017941637)) (node (lf 23800924809) (lf 17063668121630) (lf 23800924809) (lf 23800924809)) (node (lf 101959) (lf 15971283161130) (lf 101959) (lf 101959)) (node (lf 61196969) (lf 16243339876414) (lf 61196969) (lf 61196969))) (node (node (lf 7258857692533894) (lf 21918957598) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 46485135) (lf 12805998670900) (lf 46485135) (lf 46485135)) (node (lf 106063) (lf 25274945544) (lf 106063) (lf 106063)) (node (lf 65922739) (lf 12254904869930) (lf 65922739) (lf 65922739))) (node (node (lf 41758355) (lf 7469551592681488) (lf 41758355) (lf 41758355)) (node (lf 15717386773) (lf 17069305282632) (lf 15717386773) (lf 15717386773)) (node (lf 25473621) (lf 12250878338060) (lf 25473621) (lf 25473621)) (lf 65145))) (node (node (node (lf 18092549) (lf 201009) (lf 18092549) (lf 18092549)) (node (lf 23264053893) (lf 22573764636) (lf 23264053893) (lf 23264053893)) (node (lf 49637548) (lf 29976772656) (lf 49637548) (lf 49637548)) (node (lf 117349) (lf 22053691428) (lf 117349) (lf 117349))) (node (node (lf 19682827) (lf 207209) (lf 19682827) (lf 19682827)) (node (lf 45438603) (lf 12804396446760) (lf 45438603) (lf 45438603)) (node (lf 5911824443228325896) (lf 16247773255728) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772907) (lf 6274247689784356) (lf 62772907) (lf 62772907))) (node (node (lf 23794622093) (lf 24201953332) (lf 23794622093) (lf 23794622093)) (node (lf 16380783056038) (lf 12806267106358) (lf 16380783056038) (lf 16380783056038)) (node (lf 10892384785) (lf 11425707740168) (lf 10892384785) (lf 10892384785)) (node (lf 17075377121460) (lf 16792831453232) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 40185481) (lf 6345026066995216) (lf 40185481) (lf 40185481)) (node (lf 64318101) (lf 15344343197704) (lf 64318101) (lf 64318101)) (node (lf 17071611154584) (lf 13490529536014) (lf 17071611154584) (lf 17071611154584)) (lf 204035))) (node (node (node (lf 51726981) (lf 219451) (lf 51726981) (lf 51726981)) (node (lf 5299825683971458054) (lf 14595394670620) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34275686071) (lf 14522669618212) (lf 34275686071) (lf 34275686071)) (node (lf 62245573) (lf 12117486886954) (lf 62245573) (lf 62245573))) (node (node (lf 10342375949) (lf 203659) (lf 10342375949) (lf 10342375949)) (node (lf 14641547789) (lf 14178785991720) (lf 14641547789) (lf 14641547789)) (node (lf 20748875) (lf 16797532743742) (lf 20748875) (lf 20748875)) (node (lf 25168269071462) (lf 13081976536100) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 47000211) (lf 26221264954) (lf 47000211) (lf 47000211)) (node (lf 46488209) (lf 14593515618362) (lf 46488209) (lf 46488209)) (node (lf 6128138514200037396) (lf 16380504103944) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 127609) (lf 31724722256) (lf 127609) (lf 127609))) (node (node (lf 41760403) (lf 17474107506704) (lf 41760403) (lf 41760403)) (node (lf 50163351) (lf 15343538936844) (lf 50163351) (lf 50163351)) (node (lf 108235) (lf 11428946791444) (lf 108235) (lf 108235)) (lf 208141))) (node (node (node (lf 5509489161) (lf 214345) (lf 5509489161) (lf 5509489161)) (node (lf 6587435529) (lf 6556683935967262) (lf 6587435529) (lf 6587435529)) (node (lf 100933) (lf 29979921446) (lf 100933) (lf 100933)) (node (lf 64868007) (lf 16241460828208) (lf 64868007) (lf 64868007))) (node (node (lf 14041895736452) (lf 26210254864) (lf 14041895736452) (lf 14041895736452)) (node (lf 31856089741) (lf 8949635451745324) (lf 31856089741) (lf 31856089741)) (node (lf 5984586550283113540) (lf 9776440286216) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62773937) (lf 8175028698899494) (lf 62773937) (lf 62773937))) (node (node (lf 28635902613) (lf 26886324296) (lf 28635902613) (lf 28635902613)) (node (lf 5516420955041973266) (lf 17482160576576) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6165082517612825622) (lf 11703822603276) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66975419)) (node (node (lf 10069198377856014) (lf 10878103600152) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 33333799080) (lf 16385202773004) (lf 33333799080) (lf 33333799080)) (node (lf 47645) (lf 8174064210298900) (lf 47645) (lf 47645)) (lf 220441))))) (node (node (node (node (node (lf 34309) (lf 218397) (lf 34309) (lf 34309)) (node (lf 7824008820896918) (lf 6415395885439000) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 95803) (lf 15347297571854) (lf 95803) (lf 95803)) (node (lf 48719) (lf 8174201649253396) (lf 48719) (lf 48719))) (node (node (lf 4758337232222555140) (lf 216397) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 23800925861) (lf 12528176360478) (lf 23800925861) (lf 23800925861)) (node (lf 5840189336935760900) (lf 16797526452262) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12674634408839240) (lf 16241729263666) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 9505142734590982) (lf 26212352024) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 6626779844921484) (lf 23110647852) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 31863445133) (lf 6273006981097480) (lf 31863445133) (lf 31863445133)) (node (lf 32005804208) (lf 15968195104806) (lf 32005804208) (lf 32005804208))) (node (node (lf 7471476828873860) (lf 17482178690124) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 32664022707) (lf 17070915889216) (lf 32664022707) (lf 32664022707)) (node (lf 111255) (lf 21511577612) (lf 111255) (lf 111255)) (lf 130687))) (node (node (node (lf 99975) (lf 204071) (lf 99975) (lf 99975)) (node (lf 91811) (lf 7473126079240216) (lf 91811) (lf 91811)) (node (lf 8809175004832938) (lf 15349983509524) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 118501) (lf 16792824113172) (lf 118501) (lf 118501))) (node (node (lf 5921439234722948) (lf 217441) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 46486153) (lf 11842315376680) (lf 46486153) (lf 46486153)) (node (lf 52792967) (lf 16385210637354) (lf 52792967) (lf 52792967)) (node (lf 33481396905) (lf 16793901000772) (lf 33481396905) (lf 33481396905))) (node (node (lf 6581132809) (lf 26216529960) (lf 6581132809) (lf 6581132809)) (node (lf 50157223) (lf 14592710311988) (lf 50157223) (lf 50157223)) (node (lf 6020121941324106766) (lf 16789062871048) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16271059509) (lf 16243074062378) (lf 16271059509) (lf 16271059509))) (node (node (lf 6414433838244998) (lf 14175560022032) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 47539861) (lf 17069842153548) (lf 47539861) (lf 47539861)) (node (lf 31769177) (lf 16243066198028) (lf 31769177) (lf 31769177)) (lf 33342017))) (node (node (node (lf 18098693) (lf 202035) (lf 18098693) (lf 18098693)) (node (lf 30783392389) (lf 17478939338780) (lf 30783392389) (lf 30783392389)) (node (lf 8740695583) (lf 58554528) (lf 8740695583) (lf 8740695583)) (node (lf 30726757) (lf 11704633152550) (lf 30726757) (lf 30726757))) (node (node (lf 44899979) (lf 209261) (lf 44899979) (lf 44899979)) (node (lf 8245948021818506) (lf 14591099699240) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 31325523593) (lf 29980457022) (lf 31325523593) (lf 31325523593)) (node (lf 14657821229) (lf 8596416264948772) (lf 14657821229) (lf 14657821229))) (node (node (lf 23794621065) (lf 13425310200886) (lf 23794621065) (lf 23794621065)) (node (lf 90673) (lf 14180660314166) (lf 90673) (lf 90673)) (node (lf 10891858449) (lf 6697143594672136) (lf 10891858449) (lf 10891858449)) (node (lf 31780407) (lf 15966836662322) (lf 31780407) (lf 31780407))) (node (node (lf 42283657) (lf 6556682056919056) (lf 42283657) (lf 42283657)) (node (lf 8597930391455892) (lf 14522662278152) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 38427) (lf 12941579013134) (lf 38427) (lf 38427)) (lf 209815))) (node (node (node (lf 10231303) (lf 213313) (lf 10231303) (lf 10231303)) (node (lf 48057991) (lf 33317503004) (lf 48057991) (lf 48057991)) (node (lf 66944695) (lf 29979920420) (lf 66944695) (lf 66944695)) (node (lf 118375) (lf 22858997802) (lf 118375) (lf 118375))) (node (node (lf 4830535840239196676) (lf 211325) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 25412589221) (lf 17477328748584) (lf 25412589221) (lf 25412589221)) (node (lf 61710027) (lf 32807643216) (lf 61710027) (lf 61710027)) (node (lf 62772943) (lf 16380511444004) (lf 62772943) (lf 62772943))) (node (node (lf 7121154581) (lf 28505319488) (lf 7121154581) (lf 7121154581)) (node (lf 46488209) (lf 17067426234426) (lf 46488209) (lf 46488209)) (node (lf 7755433910044820) (lf 16236078473224) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65400553) (lf 16793889448004) (lf 65400553) (lf 65400553))) (node (node (lf 12803069781130) (lf 14038125811728) (lf 12803069781130) (lf 12803069781130)) (node (lf 48065193) (lf 14522663326732) (lf 48065193) (lf 48065193)) (node (lf 128667) (lf 13078214245396) (lf 128667) (lf 128667)) (lf 211217)))) (node (node (node (node (lf 9739) (lf 215327) (lf 9739) (lf 9739)) (node (lf 21650813585) (lf 8949220450527256) (lf 21650813585) (lf 21650813585)) (node (lf 25685227187) (lf 29967818766) (lf 25685227187) (lf 25685227187)) (node (lf 130783) (lf 6274932737073172) (lf 130783) (lf 130783))) (node (node (lf 20573393543) (lf 212309) (lf 20573393543) (lf 20573393543)) (node (lf 46486183) (lf 12803054269470) (lf 46486183) (lf 46486183)) (node (lf 30791801541) (lf 28369310762) (lf 30791801541) (lf 30791801541)) (node (lf 12674634408300584) (lf 26356039748) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 27821153927) (lf 51150876) (lf 27821153927) (lf 27821153927)) (node (lf 8316454338906252) (lf 7472853885685804) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 31867640461) (lf 8313700577454088) (lf 31867640461) (lf 31867640461)) (node (lf 124531) (lf 8176265649489958) (lf 124531) (lf 124531))) (node (node (lf 8139287) (lf 17483252431956) (lf 8139287) (lf 8139287)) (node (lf 8527149196461202) (lf 17488066179136) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 114375) (lf 16789063919628) (lf 114375) (lf 114375)) (lf 34291441343))) (node (node (node (lf 83603) (lf 197931) (lf 83603) (lf 83603)) (node (lf 13566757381) (lf 17475181264920) (lf 13566757381) (lf 13566757381)) (node (lf 8809174868251802) (lf 28363014180) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 117411) (lf 11429486808100) (lf 117411) (lf 117411))) (node (node (lf 7048439728771718) (lf 200035) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 87595) (lf 7471478959269928) (lf 87595) (lf 87595)) (node (lf 102985) (lf 28369313840) (lf 102985) (lf 102985)) (node (lf 28628523) (lf 32791128144) (lf 28628523) (lf 28628523))) (node (node (lf 10876099081) (lf 23128211500) (lf 10876099081) (lf 10876099081)) (node (lf 62750379) (lf 7191379980619828) (lf 62750379) (lf 62750379)) (node (lf 16385086166214) (lf 12941309003784) (lf 16385086166214) (lf 16385086166214)) (node (lf 33484564149) (lf 8597242509288496) (lf 33484564149) (lf 33484564149))) (node (node (lf 19253271211028) (lf 6063276210278416) (lf 19253271211028) (lf 19253271211028)) (node (lf 24340417173) (lf 8953900622737486) (lf 24340417173) (lf 24340417173)) (node (lf 31765017) (lf 5850795318192142) (lf 31765017) (lf 31765017)) (lf 31769153))) (node (node (node (lf 43324037) (lf 219445) (lf 43324037) (lf 43324037)) (node (lf 8034428933981316) (lf 24989692956) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 17062196791) (lf 31197053032) (lf 17062196791) (lf 17062196791)) (node (lf 30722597) (lf 13079022697510) (lf 30722597) (lf 30722597))) (node (node (lf 7118946179815563) (lf 205711) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14642600491) (lf 7191378370007080) (lf 14642600491) (lf 14642600491)) (node (lf 15971962424516) (lf 31197067368) (lf 15971962424516) (lf 15971962424516)) (node (lf 62248653) (lf 12942926962724) (lf 62248653) (lf 62248653))) (node (node (lf 12114126772360) (lf 26220216374) (lf 12114126772360) (lf 12114126772360)) (node (lf 8737018385) (lf 17479207780406) (lf 8737018385) (lf 8737018385)) (node (lf 109267) (lf 12250341467144) (lf 109267) (lf 109267)) (node (lf 65400551) (lf 16243347216446) (lf 65400551) (lf 65400551))) (node (node (lf 7610840062175368) (lf 12801166832656) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 10915272581735462) (lf 29979906056) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 113363) (lf 12942921195534) (lf 113363) (lf 113363)) (lf 206089))) (node (node (node (lf 52236935) (lf 200005) (lf 52236935) (lf 52236935)) (node (lf 86569) (lf 11566103679006) (lf 86569) (lf 86569)) (node (lf 17071665) (lf 16247770109988) (lf 17071665) (lf 17071665)) (node (lf 29150759) (lf 16790411339818) (lf 29150759) (lf 29150759))) (node (node (lf 27552717445) (lf 221565) (lf 27552717445) (lf 27552717445)) (node (lf 31859235499) (lf 7190004517333036) (lf 31859235499) (lf 31859235499)) (node (lf 14651005515) (lf 16799286225004) (lf 14651005515) (lf 14651005515)) (node (lf 122599) (lf 15964957614116) (lf 122599) (lf 122599))) (node (node (lf 11422415381) (lf 51167296) (lf 11422415381) (lf 11422415381)) (node (lf 15449483827) (lf 14595394670656) (lf 15449483827) (lf 15449483827)) (node (lf 45639) (lf 11015017211916) (lf 45639) (lf 45639)) (lf 17144231350488)) (node (node (lf 19528687039500) (lf 14587881629712) (lf 19528687039500) (lf 19528687039500)) (node (lf 65367721) (lf 28369295372) (lf 65367721) (lf 65367721)) (node (lf 49757) (lf 16376749153300) (lf 49757) (lf 49757)) (lf 205077)))) (node (node (node (node (lf 69253) (lf 199973) (lf 69253) (lf 69253)) (node (lf 42283152) (lf 12802248963096) (lf 42283152) (lf 42283152)) (node (lf 25416263339) (lf 15346493835284) (lf 25416263339) (lf 25416263339)) (node (lf 54885) (lf 8174888844025876) (lf 54885) (lf 54885))) (node (node (lf 20573393541) (lf 221525) (lf 20573393541) (lf 20573393541)) (node (lf 61166247) (lf 14177439088670) (lf 61166247) (lf 61166247)) (node (lf 8036082504795268) (lf 15350794586154) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 33481412297) (lf 31993184366) (lf 33481412297) (lf 33481412297))) (node (node (lf 41754251) (lf 13425303909406) (lf 41754251) (lf 41754251)) (node (lf 46487183) (lf 6556824327711796) (lf 46487183) (lf 46487183)) (node (lf 16247378252940) (lf 11703821554696) (lf 16247378252940) (lf 16247378252940)) (node (lf 64349875) (lf 8600952018882598) (lf 64349875) (lf 64349875))) (node (node (lf 41759383) (lf 34134096992) (lf 41759383) (lf 41759383)) (node (lf 7126927893) (lf 14183080959048) (lf 7126927893) (lf 7126927893)) (node (lf 102039) (lf 12941578488844) (lf 102039) (lf 102039)) (lf 17557083503806))) (node (node (node (lf 3412485) (lf 207147) (lf 3412485) (lf 3412485)) (node (lf 5263726380768838660) (lf 21231582236) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 49640628) (lf 28364587050) (lf 49640628) (lf 49640628)) (node (lf 124651) (lf 25276006436) (lf 124651) (lf 124651))) (node (node (lf 11278859) (lf 199017) (lf 11278859) (lf 11278859)) (node (lf 5372024290913567754) (lf 12529518537768) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14112033289) (lf 15350796159024) (lf 14112033289) (lf 14112033289)) (node (lf 65919723) (lf 16799538145390) (lf 65919723) (lf 65919723))) (node (node (lf 9575653213215752) (lf 14041878660652) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 62738063) (lf 17066620928052) (lf 62738063) (lf 62738063)) (node (lf 8389164117101710) (lf 8596275067897864) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 33484548789) (lf 15968197726256) (lf 33484548789) (lf 33484548789))) (node (node (lf 40185493) (lf 7470651104317456) (lf 40185493) (lf 40185493)) (node (lf 64322229) (lf 29967820302) (lf 64322229) (lf 64322229)) (node (lf 65385161) (lf 12253578945550) (lf 65385161) (lf 65385161)) (lf 201607))) (node (node (node (lf 51714693) (lf 210235) (lf 51714693) (lf 51714693)) (node (lf 10347921624810502) (lf 25198620) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 11197297584796702) (lf 32804520052) (lf 11197297584796702) (lf 11197297584796702)) (node (lf 61196997) (lf 16240118650918) (lf 61196997) (lf 61196997))) (node (node (lf 10342373899) (lf 205173) (lf 10342373899) (lf 10342373899)) (node (lf 6588484109) (lf 7473128226723880) (lf 6588484109) (lf 6588484109)) (node (lf 15971962424456) (lf 32807680116) (lf 15971962424456) (lf 15971962424456)) (node (lf 62233261) (lf 8597103459721252) (lf 62233261) (lf 62233261))) (node (node (lf 75283) (lf 13770116599866) (lf 75283) (lf 75283)) (node (lf 20899323729936) (lf 13768878751802) (lf 20899323729936) (lf 20899323729936)) (node (lf 109141) (lf 25268625416) (lf 109141) (lf 109141)) (node (lf 66973415) (lf 16244152522820) (lf 66973415) (lf 66973415))) (node (node (lf 7616011) (lf 14587878473744) (lf 7616011) (lf 7616011)) (node (lf 48064167) (lf 15972884860936) (lf 48064167) (lf 48064167)) (node (lf 114379) (lf 16243066722318) (lf 114379) (lf 114379)) (lf 203021))) (node (node (node (lf 43855495) (lf 209221) (lf 43855495) (lf 43855495)) (node (lf 6587436553) (lf 11840981587998) (lf 6587436553) (lf 6587436553)) (node (lf 101059) (lf 15347303863334) (lf 101059) (lf 101059)) (node (lf 61197991) (lf 13492681738288) (lf 61197991) (lf 61197991))) (node (node (lf 14038137640068) (lf 13425300239376) (lf 14038137640068) (lf 14038137640068)) (node (lf 31856089765) (lf 12530055408684) (lf 31856089765) (lf 31856089765)) (node (lf 14654153293) (lf 9639001331720) (lf 14654153293) (lf 14654153293)) (node (lf 66969323) (lf 6697147621204006) (lf 66969323) (lf 66969323))) (node (node (lf 28628560531) (lf 34142485568) (lf 28628560531) (lf 28628560531)) (node (lf 5514450355327091730) (lf 14595931543616) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 42519) (lf 10189294020620) (lf 42519) (lf 42519)) (lf 33355323)) (node (node (lf 10069194215795726) (lf 20426274840) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 65366681) (lf 15350786721804) (lf 65366681) (lf 65366681)) (node (lf 24422941) (lf 12941312149524) (lf 24422941) (lf 24422941)) (lf 213273)))) (node (node (node (node (lf 99973) (lf 208165) (lf 99973) (lf 99973)) (node (lf 26147) (lf 17062862815256) (lf 26147) (lf 26147)) (node (lf 33738290859) (lf 14523470733332) (lf 33738290859) (lf 33738290859)) (node (lf 58983) (lf 13494289205268) (lf 58983) (lf 58983))) (node (node (lf 27022135941) (lf 207763) (lf 27022135941) (lf 27022135941)) (node (lf 31319216805) (lf 17475986554910) (lf 31319216805) (lf 31319216805)) (node (lf 20746823) (lf 15972893773866) (lf 20746823) (lf 20746823)) (node (lf 33481411273) (lf 16793095694398) (lf 33481411273) (lf 33481411273))) (node (node (lf 74257) (lf 26213924894) (lf 74257) (lf 74257)) (node (lf 62743207) (lf 12806007059508) (lf 62743207) (lf 62743207)) (node (lf 14919441995) (lf 21510529032) (lf 14919441995) (lf 14919441995)) (node (lf 8813030826419378) (lf 13081978108970) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 48049811) (lf 10464712994832) (lf 48049811) (lf 48049811)) (node (lf 21181182010388) (lf 17481623715912) (lf 21181182010388) (lf 21181182010388)) (node (lf 23374409) (lf 13081970244620) (lf 23374409) (lf 23374409)) (lf 65121))) (node (node (node (lf 5511685) (lf 203057) (lf 5511685) (lf 5511685)) (node (lf 30781297317) (lf 23102248988) (lf 30781297317) (lf 30781297317)) (node (lf 97855) (lf 28366684210) (lf 97855) (lf 97855)) (node (lf 28627557) (lf 15964972306468) (lf 28627557) (lf 28627557))) (node (node (lf 37558923) (lf 209257) (lf 37558923) (lf 37558923)) (node (lf 61692587) (lf 8949634914874408) (lf 61692587) (lf 61692587)) (node (lf 5912387943877872648) (lf 16385212210224) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65918635) (lf 12941584780324) (lf 65918635) (lf 65918635))) (node (node (lf 21647138441) (lf 26219675700) (lf 21647138441) (lf 21647138441)) (node (lf 16378902432910) (lf 12806275494966) (lf 16378902432910) (lf 16378902432910)) (node (lf 13040393801) (lf 8174200038640648) (lf 13040393801) (lf 13040393801)) (node (lf 8742593090398388) (lf 13081980206130) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 21649238665) (lf 11839094151184) (lf 21649238665) (lf 21649238665)) (node (lf 25414683285) (lf 28361953288) (lf 25414683285) (lf 25414683285)) (node (lf 47691) (lf 16239308625934) (lf 47691) (lf 47691)) (lf 205711))) (node (node (node (lf 6907426824589445) (lf 197951) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 10351222038742022) (lf 26868748316) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 50165407) (lf 15347303339044) (lf 50165407) (lf 50165407)) (node (lf 62245541) (lf 12254925841450) (lf 62245541) (lf 62245541))) (node (node (lf 10346576397) (lf 215971) (lf 10346576397) (lf 10346576397)) (node (lf 23801976485) (lf 8951009304419368) (lf 23801976485) (lf 23801976485)) (node (lf 5948486421909898250) (lf 29981974596) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 25166254492750) (lf 13494293399588) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 47001235) (lf 17480968371258) (lf 47001235) (lf 47001235)) (node (lf 90797) (lf 24989696058) (lf 90797) (lf 90797)) (node (lf 6128983214411523092) (lf 16792820967432) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31779433) (lf 31993158736) (lf 31779433) (lf 31779433))) (node (node (lf 41760395) (lf 7191375148781584) (lf 41760395) (lf 41760395)) (node (lf 64847543) (lf 15344344246284) (lf 64847543) (lf 64847543)) (node (lf 128723) (lf 11703824700436) (lf 128723) (lf 128723)) (lf 197903))) (node (node (node (lf 9804456457) (lf 216393) (lf 9804456457) (lf 9804456457)) (node (lf 14105727525) (lf 12390729017374) (lf 14105727525) (lf 14105727525)) (node (lf 11428729413) (lf 15349988228134) (lf 11428729413) (lf 11428729413)) (node (lf 60657319) (lf 16378899782704) (lf 60657319) (lf 60657319))) (node (node (lf 14041896524420) (lf 13425302336536) (lf 14041896524420) (lf 14041896524420)) (node (lf 25412586125) (lf 13766999703596) (lf 25412586125) (lf 25412586125)) (node (lf 5984022775292528652) (lf 11015016163336) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62771889) (lf 8597241167111206) (lf 62771889) (lf 62771889))) (node (node (lf 28635900549) (lf 26894712904) (lf 28635900549) (lf 28635900549)) (node (lf 5516420955310408722) (lf 27674057792) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 111315) (lf 12116139466764) (lf 111315) (lf 111315)) (lf 65922747)) (node (node (lf 5155429569463331854) (lf 11565289984024) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33333799064) (lf 16797519636492) (lf 33333799064) (lf 33333799064)) (node (lf 58043085) (lf 6203876797598740) (lf 58043085) (lf 58043085)) (lf 211229))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb781ca05b86df7f09a85120ced2386447f120847e17585461238e1911fc48236385466b2851269e8cd611f9a9e1379a867ed9fb21b790623db904612d801a3609ace31f8e4d360dfba120cd8e1519aca1449a7a335847e6a784de1ca848e6a4844249b803200d806a02a80ba12080b267b9ac668688e632187366ab9ad63609a867ea9f7e7d686de41989da27d8f766b391623128d5636c4d830ac9ac632188e63358d8235d858e36c88222769ac21e584b241090463d98f6e436916e422890e34486fe2ab8eba3878e7d360dac667b9ace28a89f6360526f36385466b2851269e8cd611f9a9e137872a1239a9211084a23148c7a32f8cca3319ace6b19ad62398e226ab8e4e6a1915e061858e07a882208f9ac21aa879641f84b245acf76412515f11084a23329ac632f9ace1239a9267b8a2a27d926e4e04e4f7f38d5e41c8c4a3e39169363c72a1239a9211085923639fae6a14d8f36385461238e15363c72a164851269e847e6a784de110866219799fa6b080ce1e584ae41090463d98f6e436916e3da908a4578d8e128806a02a80ba02c99ee6b19a1a05a88e60ac8029363c5466b2851269e8cd611f9a9e1378c7a32f8cca3319ace6b19ad62398e223448c4a1bf8e4e363800a2435fcb36689da27d9f2a6b15fbf0e09a3d296c8f203a8a5a33c895911fc72a110847e68680b27f284a23159fbe7b55fd71679fd37d89a857efc2ba1ca9fbd7f3cd5e1595fcb11f9a1a137872a1109fc26a185121519fb669e9aca1e49fb23359ed64178e2e3d99ad645b8c823448eba68f83821ff4d6f35b8d722f45fb3164848e7ec9a917edda8616484de1239fb66a45fc741091c641d5fbf1f6830111fc47e6a19fbe7f0c5ce6ab5fbf1ca84427ef8c523159aae20b8722014858d7efc72a11084a200c80367d8872231b858d7e3c0aa67b80321239a9211085b66ab9ace7d2c82e7e3447f1ca848e6a4844211f9f4a7ebc59a16799ee6b380aa32f84a17d2c72a7eb879211f85466b2848e1449a7a1379a921109fbe3158cbe33284827d2871e6b39ac6276805235789f615999ee41781f23d9823e41d86a97efc72a7ef9ad63208cd611084a200d806a02a80ba1c799ee6b18c6e2399f5a27689f636c9acd7efc4423318e2e12880361c7447f137872a164847e144854669e9aca3359fba6b38d5e31f85664178f6645b8d123ae8e4a6b58e2e39d5fbb1809aad7ebc4de1239a927eb85927edc5121519a7a6b28cd612c90463db90627ecdf7e15999ee35786066b35faf1ca9fab137848e6a48442144854669e9aca33584b24118f6e4189f7e67b80aa1288cbe6b38d5e16785657dfc16e1668561123df7e1235fa74119fa3472906146ace5642191c646a5f9f0ac86ed7e6c16e15c8d623579ad27d0cdfa6b34f7f3df90911d5c4421d59f417e5c8ee02e8cca24b5f9323b80ba33289317e3cd761635f8b2d98ad53f8cf863f85f87471905d7e0c4b21bc8a3741191ca4224a2b28d8ba228a5f7f1799aad7ded18a7ddd13e3ed5f733eb9f6b46e90e1123c5361109f666b19f6a1239f6f7d48495123c0b268680aa67b806a00d88e61108c5631e8cb232f8cc61239aca6b39ad627d8ab224390da3d99042417915a7db9a8610e8d5e05b85aa15b880e21dc8766ab5f6f18c862e1899ad267e9a7a3568cd2033843631284be38887921c79a9d7dac5361109f521245f6711080ba33284997d7d1ba40c526b325808a11c4d83577926a1cb9a667d784a21259a9215185124999ac9066cd82066858d7d7df5e686853612584923148cc600c9ad616387366a79f6320b9aad7d7c0b214d849149bc68e341926a1288cbe1988e0d499da7a341868e13c9f525778cd6499926a49b803601a80aa02e80b267b93826b19a1a3219f5a6a186623855f5b05b9f563d9904241784b215887921b6880e1c59a9d7d5cfa643681ca0b7890d7d4c7666ab5f4f3dd91623125f4b31e8cbe6b38d5e1599f47366905e47191817d0c81e1c5871a00d8c56128538367b868e67e829e09193817cfc43a03384b57ced1e64055a6f0328cd612d50ff46990fd69ac4f21389a69688df3a688872e69b5f3b1cd87326805f373069f0975cc43610c843a75c596f06185c607a596b26489862cd57eb65b996a2cd57e75f997ea2cd4e332cd8bd238c8c763bd8eb57cccf023bf8c757cbdef610683bf0ef806526cccd612e49a726c8b062695f2b23b8ac63308935347d1d64474d1b3478c2a3465f270ef819d7c8d00247591457c7c9ba27f5f1b71d853673b5f176bc85366bf5f1330689462708a617c3c5761ad86817c2c94629a5f073be8f2d7c0cefa38e87217bfd0164798fe947ad02645491e9213c3b2205483b20e8196163484b2138bce2125efb3348d6236f5ef70ce83ba1065ef330583a67b95eef0f0840d7bac8821e8c6da1e85ee72239ee30c983f17b7cc0a30397557b6c1820628bd17b5c2ba1c75a6310c846967ada62020807667a5a636c9806e6985ed302981ed) (ReplayFast.packedGroup 6 0x4de880e6ab876621a4fab4579a861108d5e3589ace6b48cbe3ea537b10e85661588c42004801e12d8a361be50e34579a867f0816e4384fab128867202a93793ddc43a410905e12d801215a4e4f4728fa9006cf763939a9e006805200c915e69e9a8610e847e1378442151874a6b284a23358c5612c87921c74f773939a9e006816600c915e6a1843a7db84424118f6e418856a3579ace32f874a1284e4f006816600c915e6a1843a7db844239390463db906215a8d5e6ab9ace32f9f8d393c166393801a00c915e69e9a8610e9f6e11f84de072844212c84b67cf87921e5801667e9ac208b86726b48d6215a90624198f6e3dd91964238dba3c388da20386fa7fc8e221288cc66b5401b69e847e4e3915e12381660069a9e7f090663dd908e4188f6e46590464178f6645b907669e9a8610e9f6e11f84de0729a9212c84b67cf87921e5801667e9ac208b854619c9aca6b48d6236e86a63c388da20386fa30c8f4a3445fc34579a8610e9f6e15a9fa73579aae1809acd7d4d06645a9f3d006c01a6ab4e4f69e938e11f401b11f8166014915e6a1843a7db86026b38d5e15a90623db904600687927e9401b1809ace11f84764579a7a6a19f6e13784421c5871e2038e1e38b9ad6323938e10e84b60068e4d575cd626b4538f33585466b24f633d880294ded9ee7db81ca1239a9267e829e0919379457dfc25758d7a7d4938e203847e1519aca7db84421638032061915d575df525755fcb3da8029575c47e151848e4e3880e11095d63838cbe35d84a200c858d575c5d67f5538f11f85461238e167f29a9e1d29f6e07286624e39f62575538f67e81ca1239a92174857667b829e091938d7f5c48e11f854638344071019a3d7f2dfd67fc847e1449a7a7f287966b09fc27fb5ff311f851269e843607287761dc9ad66868e220ac86f97fbdf6e07295d62089aad7f2dfd611f85466b2851269e8cd610d9f6e13781ca11086f27e786ee30c8c423889a1a0059ad602c878a12e8cc6128904217585d23d99ace67b91827f25fd711f84de1449a7a1519aca335908a3db90467e0c43612c84b61e580ce6b0865a67e5f6f11f84de072848e6a484421649f6e3148cb232f8cc66b29ace6b585b616799ee6a19aae061858e2039fd62089a9e6b0843e388851269e8cd61e59f817dbdaae16484427db806a7e35f6f164848e6a484427db9ace16d9fed7dbc5921109f6e7fbd9ee02a9f8d7fac0aa1109f8d7f9c8ee24dca1a24d5fe32398c9a2ac890d7dbc5927f79a1a7db9ad61e088797f7c44202c877e1285f6f164848e6a4859a6a1844235d9f6e7e3c7661284a132848a062f45f6f1239a921669a8616481ca110803202e9f8e1639ac66a7880e2398c9a2ac843e38882b21be90863d98fda43682e606f890d11fc44211f85927db847e1239a9232f9ace16d99ee6ab9fdb1d99fb111fc47e6ab4ffb47190853e4cf923fe5fbb42391ba4195fb77ef8809577c66667e526723b893546bd0e646791ad11fc76611f9ad60728d8e6b18c9a4998cbe6b39fb267b8a2a27d95de173926e6a15fb311080aa17f849149bcd5e10e9fb1499c47e6b58d8e6b18c9a2398442125849e17385fe180806a02c9a8667b9ace686843a05b8d5e27d8ab215a890e41791c6436447f1108cc611f9aae1e085ce1254f873ea8d8347290791b7ccc611086dd11fccc6110847e1b7c776125447f331848e1109fba11f861a02a8776127447f6a19fba6b38d5e10e878217f8d8e67b9ac605b89f63249265072c47e36085921b79ad67ee81c91b7c72a11f84423e1849e02c9a1a02a99ee01a8d821648d8e6b188e649b8c9a6ab85ce1809a866b386de05b89f615a9f867d54f8736090e2360859211f8cbe3e19a866b386de31e872a3639ac649b9fb305b89f6499cd9a4608f664178569360c47e1ca848e6a48442125849232f80aa6b39266360447f6ab872a7ec926e11f886720388657ecc4de49b847e203872a11085927f09a867ec9a9e144854669e9aca3359aae17f860267b9ace05b8d5e31f9fa615a8792417871a3d98e2e45b9ad63928d117ecdfc26a1859249b847e1b69aae17f860267b9ace05b8d5e7e95faf25789317e9da8613785121519a7a6b28cd612c9fa615a5f5b3e3918d4e0d1c6410526f10d9a7a144843a6a1872a110926e3e18cbe175849549bc43e6a7843a6a184421649f8e1244f877f08d8111fc72a1239a92110847e3e18592125849232f80aa6b3926716d99ed3e1c72a11f84423e18cbe7ee84953e1c47e0729ad63609fc26a186de6b38c8e1ca8d8e6b18f86438d9ee17f9aad3e1c16e27d9f4615b4d8f11080ba332849d360dace1ca848e6a484427d984961249ac632c80aa6b299ee28a89f64e0926619b8e0d1b7dace1ca848e6a484423568d5e6b49a867f09f661249ac602a99ee28a866227d9381072dace1ca84423318496127806a02a80ba02c99ee6b19a1a0728d5e1b741cb6b38c9227d88e636691864628f763e190e23ed890e)) (q (ReplayFast.packedGroup 6 0x7e399ee0209aae1d1882e6a18d5e05b856e2b090661ce91ba686903211a84de7ef87f57e3c0227e385f26ab5f8f0069a667e3808a6869aae1d388797e3df8e7eac72a21e9aad7e3c01a69987567d89ad6327894e10c84727f4902a471905e7d29ace0069a66253880e10c9fcd7dbdf8640a5f63113875238b871d7d2c0226ab874631b50eb44f90e94e3d38240a4757253801a69997a65ea805200d82c21d585926ab882e20d9a8616885a667b9ace07e90e32838a1e2f447576ab801a69982ba686808a2538706203802210c97a65ea8f6e20b9a862b0873a6b58c6e6b39fce41991ba40c846a13787fa3b48ed66b2875613a9a7931bc5f621e4ac30069a6610c847240a91c641785661588d6205c9ad219299f9253d38e21b9aad21dcdfe3809ad26b38cde35683cf3c48db903cc59221d4023113801a69984325e997aa6a4802213784e213f9a7a6b287ae33b84da010804603c80ee0f387161c9872a1d387523158c6e38d9a1a6b595e62cd808a32784723b6903a354913e257996a43a9ac6200c8e62ac89090f3da920069a6600884e269e84de1eb844e13f9aca33b84da03b80f201197a65ea9f4a3158e361c28b363b688022dc8d51008da92113801a69984320f387ae253880e7d89a8616590e27db84da6ab852e1d18f6e20d9aca7e38c72387871238b9ad62b0902a471905e45691b600881726b4866e67e4ac30069a6610c97a65ea846611a873a01a80920209a1a0199ac667b9eda2b083117e3c01a699859611384327b59f8e6869ad2022866e11a99fa40a8172471905e1585f6f0069a663198cf633b9ad26b28c8a7e350e320397a65ea802e01180f203b80e67db99fa38d8e2e1c28b364389ad57d8df622535f8f113801a69984321658d62159906646e9032119846a1ca808a7b59a197dbc7ae11380467d2d38e1c754f705c91b5438c01a6998c9e10c859605c856241991ba40c84661ce9a1a0e28301253c3ce1eb844e53d90e2011894d53dc3ce1eb844e319938e1c650e36a483ce1eb844e0069a6610c97aa136852e6b28c8a4389a861659aae1d1871a1c58e1e38b82c20af82ba6b59a1a022873a118902a40b91c6472905e456907a0089ad219a866e6b0841a67e817246d86a6457c88622094f5008cd623348021438c3ce43887ae1959aae11387461c68c6e16385de38350e31eb844e014894f4e387150f3da7a6a4844e0069a6610c97a65ea90e2471902a6ab87464578f6e11a806a0008006024808a0209ac668699ee23b82ba0c083120e2836e0e08ac27d28c5638e8e367b68b36019894e03a892e2828bd220c83ce1c587aa1055f4b0ae844e0069a6610c9ed61c88792203882e12b9a864119fa21584f6f1d1801a6998c9e6b58e2e3db515f113801a699859216b859616c99ee6a19ace0619f493dbc01a6998c7a3228f6e6b2493732d801a699806a024808a0209ac668699ee23b8ac624d50e369e9a92438915e4e3c7466ab50e341790420069a6610c879243884ae30e8cde00480ce6b499fa7db856a4e35f6f0069a66165938f1989a85457da7a6a4844e0069a6645787164e3801a699880e10c9fd24ded05e41085661588c3a00484b5457d05e69e9a9211380520ae9a1a457937a1c68c6e38b9ad65799f6e1639aae1779f8d7e9c9da3665f6f0069a6610c873a41790426a18f76159856a337801205b81726b484ae67b99fa7db9aae1829f8f3c19acd7dbc6726b0888257655e70069a6616485961639a854dec01a699937a4e3c5967f4537b203801a69984321599fd1457c01a699905e4109a7a6a4843230e84b212d801203399fa457880e7f491b710c8596158515f0ae9a1a0149a92113871a38e8e3638b9ad64579ace0069a661ce801a699843235597aa46d9a8635885966b4856219c9ac2220889e3ca965946dc58e1779aad457cd5e3569a861989ad1438c01a69984321e487ae69e84e212c4fab3809ac93e3c7ae1fe4f6f3b48e753d9cda231d4dbf2b18e8528ec48e6b1486703c84d91d5c7ae1118e2e3b2871e01182be1368cfe2cd448f0069a661cb87326869ad611fc0b67ca401b11f851200644073e391b5008c56a0088c490f1d1ba45d41cb0f283c6019401b6ab847e1379f6e4579a8669e848e1519aca33584063dd8f6641d9a92072801a1a941cb11f84de7db915e6a19a7a1519aca33584063dd8f66460916e18085fe6b399ee31f926e3458d9a6b1895e2769f95006c01a07287aa1d541cb006874a457848e7db81ca6a1843a11f9ac219e8a3a2199fa928ec89237995e5101c01a1d2848e7db81ca6a484063ea9ac223795d9101d15e7e99a85006da7a11f85466b28cd64579a8610e84de6a790e24188f6e41184b27cf879667e9ac20068d6219c9ad1006da9e69e847e137915e6a1843a12385466b28cd643890623db904612c87966b09f3e67e84b603091964178f6641d801a7db9a9219c9ad21aa8dbe08f8a3a1018239438da7a11f85466b28cd64579a867db84de07290e2) (ReplayFast.packedGroup 6 0x1698cd228448773b68b3507fc5ca6a180226a782b66b58e220069a661cc800e6b084321e586f2424919e413906a21d99fa1929ad23588cde07f487705c80ce21d8571172c0226a782b66b58e220069a661cc800e6b0843218b862618c99fa69e9ad21e580ce33786f228d84bd0adc01a69985ca0ad8c963228a133ea9acd1decc3230a8432412908e12c845a1bc45cb30e85ca6b48a127d045cb0089a9e0039ac21179a7a1e58c3a3118d560069a6610c8d623569a866b3844a18b85ca24d99fa03384be41191ca3da877a203858e6ab816600a82b268687867fc477b0069a6610c845e69e8c3a0089a9e0039ac21e58d626a1862e67e80ce12f9046472908a3569ace1728c427ea86f1117c62618f95d66a142b70039ac20089a9e0069a6610c82b611787921e59a7a189863e18e851e6a19ad267e881233481726b285724198e0246e9ace40c85a61de445f1179ad218f9a7a3358dfe6b2445f30f800e6b080226a7801a69984323378cd269e9aca189863a1499a8667e881205c857241991ba42386fe1bc82b21ca9a1a3b49fb50adc45e6b38a120ad9ad1284c00e6b080226a7801a699843218c863e1929a8669e99fa28e8796033906645a84bd0adc45e6b3800e6b080226a7801a699843228491ca4188a3a6a1862e18999fa69e80ce1e582b612f4a3b10c88121699fcd284c00e28e9ac1117c00e6b080226a7801a69984323809aca1179a862048a1269e863e18e9ad267e817215c90624728a3b46583cd284c00e6b080226a78e026b289366ab85f61179a86204801a69984321e584ea12c904241191c6472902a418846e7e685721cb99ee059817268699fa02989b309e81e9117c00e6b080226a7801a699843218b862618c99fa69e9ad2033879613a89b20add04a3c491ba4668db907fc4be0048571003c01a69982b607f9a8600385961699a926b3863669e84ea3ea41ff0ad801a699862a1939a921389a79003c2b60069a6610c800e46e906607f9a921389a7a19a86667e3400f0ad84de0089a9e0069a6610c903241291621178a1218d86421919a7a67e9ad213a80ce3588cde6b284be1e4800e6b58ed21de87fa6b3872a24d8471003c4321cc8e2200384711dec01a69984323b48779284c45e40c82b6137801a6999a9213884fe69e9aca19a8a12384477b1fe872a1de926a6864a130089a9e0069a6610c8a126b5873211c808a0209a1a67b9aae1da860a21e4a131ed801a69984323b4893611c872a1fe445f4238f720ad84de0089a9e0069a6610c8c323278c8a1169ad66b2845e68682b21bd87926ab8ed21db87f9264c76e21a445f0069a663279ad63259ace3289ac60ad845e30d8c2e10c80b62b19f2a2768a1a67b816e15a906e44f8fb607189926a486361909a7a67e80ce00a877a0ab8311264c2b60069a6613882465779a790adc0226a7801a69984320ad9a7a18d864e19a86666a49a866b499fa1658d627d2906641c91ba43190324639fee1ca872e1cc9a1a6b5882631e8ca232289876b19aca2b18ed23a148270089a9e0069a667fb87326b5872e686843211a806a02489366b19ace7e99f290adc0226a7801a699843228e9a862099ace3258d5e1698c6e1ca872e1cc9a1a6b582b61b6882a46e906615a8006004846a4e384ad20ac43240c904a11a800212b42b70069a661698c9610c97a65ea9fce4de906647191ba40a904a11a806a000809202084b612b9ac667b8cce335879223b8cc22b19f2a2859aca24c831628283123b48992261836e01782b638c48276ab8a3a6a1801a69984327e0880e20985966a4864219199fa6b481723588cde7d48571209daae7e0882a209880e28e9a860089a9e0069a6610c8c6e4de872e1cc91c66869ad640a8a1224d84697e0df8231b9ff71ca886d31bca3a6a1801a6999fee3dd902a67e91c619c8c6e6b45f831648871003c00e3124a3b0089a9e0069a66112862a1979a926b48cde7e09042471918240a8a3a16b85b267b9aae6b388227f54a3b6b480226a7801a69984327fb872a6ab88227fc9ace3258d5a366846a276809228e5ff317788697fbc01a6998432118846601a809202280823258c9e6b19a1a67b9ace6b58a1a7ca5fd735d8186178858d360cd8240b5fd332d8db1284c01a69997a65ea8a11065c1962f441ff19195d60069a6610c864215a817267e41f707d803207f4a133288c966b19ace02d8a127ca5fc338d8b357efccc239d4c6f3588c6d7e3dad267e9f4b3588f6d3ddc0ce10c8f7612d8c2a30e84667db8f6d3ddc432410904647191ca40a90621198c2e3dbc17215a4c6f3378f75008c0226ab494f30e8d9921dcc3a12f475723989f624340231d587ae1ea894e1c0880e0088f6e20b9a867d28c6e6b3887667b85f221e48770069a6610c9ac269e9fce41891ca465906646e9032020846a13a88766b25f4b1d5894e1c08ac316488791d5c94e0069a667d29ace1d585a67f447577d29ace0069a661d59f626b58c9e253880e0088432))) (q (q (ReplayFast.packedGroup 6 0x6a4801a699800e16c9ace1659a866ab85921128d7620e85ae67b9fd620f90e231e8db10fac0f26a4801a699800e16c9ace13f9aca16497aa5e985966a19aae1128d7620e85ae67b9fd620f90e23298db1007c0a607e400f07f80f26a480226a7801a69984320fa823e12386ee69e845e6b284fe3229fee40a91c64179086456800e1be802600782b246d9a1a6a186561949ad267e8cd20918c4a67b8d5a06180a66b39aae17781e9003c48e03c9a920069a661179aca13f9fee40c91ba461902e472907a40a91c6464908641786ee69e81fe0039ac20089a9e10c8c4230f85666a186566b48dba1a988927e79a1a12386ee69e83ea08f81fe03c9a920069a6610c85666a1865267e824667b80a606181ea07b85e22769ace3258d99117daae12381fe0089a9e0069a6610c845e6b58c9e38886f21da9a1a02282b231146f31179ad612386ee69e8cee11181fe03c9a920039ac200897a61bc8ece237963a576927e3c18d326b39f323688e3e31d46f30089a9e1179ad6388801a6998c9e12386ee69e852e07f87fa14b8cee0089a9e0069a6610c97a65ea87921f087c61bc8a124249ac64678092261445f12386ee69e852e33b81fe03c9a920089a9e0069a6610c97a65ea876e3b487fa1e487c21f18a126b18ca2024847230c902a00782b24719a1a417845e46d8e121959a85123c0226a7801a699872a1cc9ad61239a7a1de879222a852e3b487f922ac01a6999aae0fa823e07f80f26a4800e6b084326b284fe322882a41f907646e91c640c905e11a806a001808246d99ee6a185da06181e91dec48e69e80226a7801a69987326b5872e686872a03c9a920039ac210c877a24d845e6b284fe322846a40b91ca41e8829117ccb624d81fe03c9a920039ac20069a6633b852e3b48d521178e8637d895e6b18aae2379ad22398ca23c4890a22a90ee43190c11dec48e69e80226a7801a69987326b58c6e14b8ed21de9a3d31bc01a6999ace32580226a787326b5872e68681fe03c9a9210c9aca13f8c6e46e9032423917611a806a00280921bf9ac630f88ee3308ac67eb8d1531bc0f26a49aca0069a6613f800e6b0907e20ac8de1a9448f0089a9e0069a661cc9ad607f80f26a4800e6b084321e584e231b9aca3228cd620a84b246e9042411918647191ca40a908a11a800a02489361bf9ac66b38c427e9848d31bc00e6b080f26a488de0089a9e0069a661cc9ad63b484e21e5872e686872a1179ac6328882a46e907e1a943eb03c9a920039ac223783e91bbc0f26a4801a69984e20089a9e0039ac21e581fe10c9fee40a91c6410908612b80161bb4c4711c86fa30dcffa40a4c3333b80226a7801a69984325e997aa1e487c21f186ee28490926b1919e328898740d84711dec0226a7801a699872a1cb880a0e09a190fac1fe03c9a920039ac20089a9e0069a6610c83ea67e877a69e866e1949ad26a18d6215988af41891ca41e86ad1dec79613886a241f91ba1de88290fac0f26a4800e6b080226a7801a69984320fa9a7a1e584e203386a27f184ad117ccc236f43eb07f80f26a4800e6b080226a7801a69989861cb9a1a1179076471905e42f94f66a186566b48f1222b83ea68f8a370e08421261c1fe03c9a920039ac20089a9e0069a662619ad21959a8605c91b641891ca41e845d261c4323c486ae41f907646e91c640c908e464882611c800a1be8c4230f8db9209cc2a30b8db9117c0f21ab9a9107fc00e6b080226a788126a181fe19480f2117829e6a4801a69999ee16b99fa091882613784fe6b28cee2619ace32580826ab880e10c8a361ab907e46e90327fd847128dc00e6b080f22379a91284ccae65a8d51261dac20089a9e2049a861129aae20397aa35d85de20e858e01084da1f0841a4d588864df482703c9a920039ac20089a9e2049a8607f865267e845e67b82460069a6602085ae0a79aae10c882611a8c963229ace6b285de14b935d209c0f26a4800e6b080226a788126a181fe19499fa11799ee091801a69986e316b85cb40b91ca41e86a9117c00e6b080226a788126a19aae20385da21c41ff0039ac20089a9e2049a861129aae20380f26a4801a699843269e879613881fe67e86626b48cde12c9042471918240a845e67b9fd60ad9ace3558c9616c8825117c01a69984e20089a9e10c85ae0209fee11a872a1cb873231e8ca23229a1a2619ad507fc0f26a4801a6999a7a13880226a7800e6b087966ab88126a1880e10c8202033868612b8d7a410904647191ca40a8f6a07f9fee1b882b667b808205a846a30d80290adc44a06185da16341ff112801a69985ae579818667b40f30039ac20089a9e0069a6610c82b66b587323278e2207f880e2049a866ab862e189863267e9a7a6b480ce1e58cde12f904241191c6472902a42286f600282b211c9a1a1da80f107fc0226a782b66b58e220069a66327873210c85ca6a181fe69e863e18e845e6b499fa05c857241991ba40c908e45886fa002802611c8c4a) (ReplayFast.packedGroup 6 0xfc60672d48c273028c252b2cb622ff8ac9818c32e1035ee73059ee5458c44e4585fe30239fe17d2c43a7d25f073079f057c0c44e7c044a311084a1127c442127492723b892524cc8ee24c4e3f2a98e3d20ec44a20e42c72aa82c5125c442125449b1108499124c44212444db11184d92b6ca9e2b64acf2a78acd2b5ca9e2b549d723d89d524ac8ee24a492f23b892d298cc1a298495b23c8959163c44a1634a673068a65297cc1a2974a6b3068a6929bcc1a29b4f373078f353c9cc1e3c94f2f3078f2d699c01a699472311387211c9c44e1c9471f113871d1c5c44e1c5471b11387197b5c44e7b544173088415102cc221025eef3089eed103cc22103441330884113cacc1e3ca4f333078f316b4c8b66b451d33a991d17f5c44a7f5419b11281997bdcc227bd441b3088419333ccce0d7512b30791291eece9a3508ede3078a9e39b8e6639687f63728f323c987ba478a05f2528b35816c3ee2e38a4d815ce423b7430f011830d814c3221bbcb5230283664e386ed4d5ca8a29f96024d59605813cd423b7604b025814d57cc3221e951233cf9615409d60e80e87ee57687e257a8c0a44894ea40995f23cf9616811ce9a80050270e98eea22690256b1d0b240651233cf9616405ce9a42449872638b350fad0164799ac5058e03a261960a58381625048d422db83e9333c32257a43eb0b48b3a2a68bfa3cf96163078e9a3b78e423108abe0c8912257a91be0fa900681095f1058e03a582960e2ce8f3e5858c1e3a687ee33395da80f83a60ec94ea05895f1810cbfa45649872619609447d11e4758fee0d56023394a03d261d5fe583898622e810680e82d22fe8f3e5858e9a800a02257c4987504960e57fa03a2fe8f3e5858e9a33387ee5768b3e80089860ec95f1800cc1e3bea001333ce521fb95d925dccce25d603f2fe898580ed6123d4960d80dd0f60d5458b1628db180cc76a1fd602f305831e0fc602b2fb82d245655d711095d5809c2ca0d550fb46f90f97fedffa23850134359011808c3564389159421d016479869e421601f37a9f097e6c8d67e6508f46e908d806dace0b390063fc835567ed9fa4df601706e9b0d804c41e0cb8c221b182220a9840a047812e0ee83bd803cc1e3788f262ca822a29a41ff30888d207f5f0b3089f09802c1de0195f0b08d9f092aeca9a2ae600706e83dd800c8c23ca5fff0b48c417fec8aa4335ff70da8fcd261c2de2615ff30b783d93e0c02a44f8f817fbcca631d5fd30c7835d7edc6c60a95faf0b283d97b8cc162299ee17eacc1e0fa59fb58081f606e8a926c3512b2a18a9258199fa580511345491293f5cff23f5436b47991110d5c36a2b983557e9cede47489357e6cc1e7e64b832e48b820f64d0b2b98ae21e94acb2a78ac909ac1ba29e8269123ca9e1234b573428b56040893e2a0897d7e6cde63cb5def3a78d223b75da32cd8ede35089596a3da8e77b84e67685f8f31a80657e2c22210b5a1b2d19a197e0de1227c9b2d7d4c2d20f64ad32a78ad17d0cbfa0b395de7cad0e20d75ad70bf82f20195ad330883460f084196b3c3b25775ac73ff83dd6b0cbee0b4831e3104f733088f716a7cbfa2d78e464175a9304b811e01950b347590b1429d1e64294def37b9a8544cc93e2bed1e644c8af96a1cea63ab8c75434d0d64345117469911569ec0fe0d95a1b0b4835d67ecde225189c229759ef1b6884d65acc222319eed2b4c2fa2b455e77cc95e55e9caa62f455e722c8852215870e3ea55df0b383d9575ccb212555532d28a9630950ab46f90a9553c35e4e3d14a3fcd1be3fc537b3948c414d7ce9e3a58c754d5c9c23788a5d40cd03240551e33bd8ef231d51d32a98ef238f51b72a79f89465ca9e2ff8ad1463ca9e2b44acb2448ac945dca9e2b251630ae8715456c3b20f650f70f690e322a8fed1dec3a60c7877a0fc50c37bf835d42fc31e35e41633be88c63ca415f057802e05850933078de62358f3124dcd3224d508b40591e6421d0ca23850633a68e6b3078de63c948bb22e9551397ce5e39a8c75417c2d2261ca9a261504f32a8e81409dee21b69026213915242e504b1b69e7d372cdca410cdd631d50334799141310cb462a68c41400d1e64784fb73508e193eac58a31d4f7322d83467bb48bb3d6954d0fac8ba0fa4f6b0ed8eea30583261b6889a20590b2475901a0fc4e3325189ad36fd1d64744d7b30588860ed83f1333d11e47590f531bd1be4484c471db8879310cabe0d78c3344791d63fb49872af912246f90060f649373a68c1e3488c763bd8dca3c948ab4759001219d01647990c920fc3a67bc877b0f686f340591e63ff46ef2d48c2511ac09211a448f2ff89122b3445f33f8cfa2cd43eb3be81ff3ac8f2903ccc823af8d11008c44633f8865003c0226a7801a69984325e997aa03c9a9207f800e164859616c85ae6a19ace67b9aae1128d767f5818620e883e438801e686808a1cb82b20fa845e11b902a47190861be8e227f49ad5117d7aa5e980f2)) (q (ReplayFast.packedGroup 6 0x32f860612861370c8835d84cc8fe2ae537b2fa937984bdd061cc9c6d84ac57621551131608c75427d11242761277e89079848c3b2847cbfa0f7611b3798f31845c2ce0d7431740390b90c2c31600d8309844cb6e843cd42267537b0c89379842d3567bf9ee1841d0ee00a610302a81e983fc23629b60fb37a8a6583dc0da81260f33799f0583bc10209b60eb2f58c25839cde229760e323f9ea5837d1e23c960db02a84a1835cd6a31d4c4b31290ea24147bb08187ba29460d303ea051833d0ee40f60cb32e892d7b8c3a67b860c70e983f1830c95a2cd60bf3ba8b9582ece520b79c4d504cffe7ce836a50483ed82dcc6639d60b338a8e7582bc17e07a60ab3be8f35829c94629760a30e983d9827c9ba2e5609b3a58e3d825cbca28b50273308931058d026058609324f8a49087c21e019608f24c8cba28b608b106a08708b8232019547f40c8c25409d02651f60833a68f2581fccca499514f445914d583d60e2af607b2ae960f34795eb4518c25504caf22934ccf22683b681a47bb2e383ed058d60e57a941251f960e2d48162577914a3fc8cce1ee947d4dfc8d21034d8302b892d058c162360937d81dd0fa25e60732fa82d63948abd816cbc628c603b0348151809c8c6582cefa3ca56074459021580c3d62e389fd57fc0a607a55db7b681f1554c9ce3738a5d53acd9e288526b0f0841944ac09a054512323e8a293e4ccc24994d832a595fe44a9121281c3220d9498324f8a4d0d2c9c62f4433f0d2833d0d6c31e0e983ed058e03a058926a58394122f795da28180f605295fe29f8a8a5819602270955251f8b52260820208994ea0c783a60d69efe0fb4a07058926a1b48d4650482aa0a981a20808a065818d8208995fe53a8a8a0c7960251f8f920e983d61bc83ed576d60e2f78a06581926a0588d4636095fe2a2960227084220898981554d47e3e4c2d25828bfe5544d830528b6e38c4a075048b5249a816229f8a7657f96020528a0657688fa5828d822ae912e3e48ccd360c16205295da36049772f988fe25d8ab97f3c33a0195fcb2f28a6d7e7c19e0195f7f330892d7d5cd8a3c24e872708a5d39ece863158e79360d60a50482d251f46b36988d821ac5f2f2e38a4d69bcc8a6985a6b0ce82c567ecf823124c3730d86f5585cc320d6526b583926a57a561302e8cca12855eb3d49611292c9ba29255df2f8a065333c16250487de333526b504960e2d49269553d5de45d526b504816249a954d577c0b624b554f51f9412577a06655387bb05894120b387b9577cbe258355db2448a05554cb660b282ce577918d4d5c322686526b0c887de57a52632fba0664528d4f3fc9a19281cd4e269497f3628e091eec7ea576416351fa03a0588b661ee937e25f8a065838a9667e8a8657f89125818d42497c9462674a07281897f10b87bb22e94121ee95fe041947e2fe816280e8b66583897e29f8a8a58196022ff89c24978a2669b8ace0688fee0b288aa0f9525f51f816258387ba57f897e29f96062a29602306925e498891e3cf96164d5a00e25491e125fc97e281d47e058960e22e94121ee95fe0418bfa2a7a03a2d9989a68fa05257a8ea249a815a02680a269a9bd525fc7ba57f897e583842229f8a8a581960208989c2260ca66378912125fd4121ee95fe2d688ba041947e2fe816280e955209f8296583a06645290fa3fc8a06341897e260893a24f88fa5819a6e2e88a61281d5fe2d681062d98e1a3858d6a2819a6e2ff8db232da0262b55a6f2d9a0262b34a0757f88fa0288cba25e892e24e893e2818a625815a6b0b38ad6577ce6e5765553041960e3cf961681188726ab526f02680a22b3526b0d291e70378b35475c91e45d51cb2e991751eed60e51f816280e8b6649792623cf87ba58551c732d8cba3b78b2a267433f0cf806546fc8e67d551bb303a0591decc161de505f2fb905d469cc227cb51a32fe95dd0f3ccd20f3519f16a926d464cc0a554446b32884693dbc4363db4757324875545fc4ee69a516710f9f9d454c4f669b513f10e9f7d435c43a7f34f1710c92690fdcc160fd44af10d84ad1bfc43e1bf46f710f86f51bec43e1be44b710d84b512fc43612f44b310d84b115ac43a15a456310e856115bc43a15b456710e856515cc43a15c49072398905242c8e6242490f239890d119c432119447310c8471293cc0e2934abf2a68abd2adca9a2ad43ff30583fd0fbcc160fb43fb30583f9304cc123c54a573038a55292cc0e2924a533038a5111bc43211b446310c8461428d0d6428500f454900d3e6d1ba3e6513b4729fc9437d1ca437502f472902d443d1a6443505b4699059426d1be4264f8b4758f89442d1d64424b974798b9542bd1e642b50c743191a144dd0c645f50ef43190ed3f1d13e3f14f9f44f8f9d3f7d19e3f749bf47189bd3d8d1c63d8510347191913efd1c63ef4c4b4598c492e5d1362e54f8b44e8b9526fd10226f402b3e280293decf7a00a606f33584bb10d84b981ac3260fccc16) (ReplayFast.packedGroup 6 0x64f577b3278c8a3288c7a01a80760229996286892e5de847e675a2025ed577b5de899661557ef10c859241f90767d79f8611a8462119800601d808a31e8c2e3228c9e32597be178856a64b983a6558a1a2b1a1515efd85a67455bf118846632797fe32297f232897ee01d808a5dc95be5ef611f0338f9983ac6be65859df677997e19a867263c8f7660459df3589f4a15a98120048666670cf9a63c557f226957d12bc4b212b8cde033997e198981155fc88254f540b10c859211a846211980760228c8a3278c96502985a17e97ee5dc97be56f97fd535d576535889655f585b5ec985a67799c256fcac688355a33e698f9502d9d217e97f14ddcc1e30888de4dd4f9b33784b52d3cb4e17495b52d3c5d230895be17497c6502835262f85921ae98c283a823e35786aa41f90763e69f8615a800600481720428b4e601559f56a95a229d959d83ac5d25f198de18298cd5dbc8da63455d305f8239571cc2256fc42661855b73088422618540b17497c617698cd4ddd86263488da40cc7d21084b4f09c97851c0cc1a3088cde36e919a440916a41d84b61aa80c2033823e08e9805174c70217385d25f849df30695ba29e95b11d8cc220e384211c0c7665f8a24211da2261c087623cf89dd27bcbb62eca265277cc1a30795be4dd81e209d95b629d981d1d8c702889860689084763018c1e30895ce5379372078827656c947a608976e60789de27b83a61d8956e229a06a4068ee63e2476330790325734703889847689887020ed876222883f640688aa3cf8b4d40ccf3a1f595c92d3e11e51e47630ed8c1a30795ce56f8a8640c95721d891427ce83f622195991d8cc1e57387622d387d6574503330795ce3339f3a45090322d38b5257487ee502503330795ce30695be2a187632f78c251d7cb3a83a470317f84763068bb62ec8c1e2e68b0289b95ce56f957e2a1885a21587021d7876221f9572463832640c95c589bc5fe11d8bb62ec8f3e55ea26b1d28859899c70221650332cea0ea40c83f9898c47689a62278908476889828a898a26689acc225378c1e3cf94e1899cc1a307820656f8f3e56e6263307a25d889e226890625f4dd8f3e4dc6227308842617f860612284862e68b0208f81e21dd87724639266668979e66699ae665984a03189e6889625b12da257345a25344d9055893c0d208e536730693724da8a764d9624b3088421891cb1e2c88b262c097d65fe86465f962435f085fe6236233358872a1648c2288c816e08f856a10990667d7a23e1d9986188fc0821184af77db85691e7cc2208f842662a479b1e78af61e6623b2db8b760566237334a22d88cc16e849622f322a18a88ac082698612735886aa84985697f1c0ce7f14f871aa8f860715fc73358c2b1aa9fc612d494f30a894d889c07225a9fe20438fa343b8fa1888c16e15a621f3ba889a2fe83a681a901a22a90b236f83de20685aa3c2621b38b871d86fc09609ca1bd885cdda2548a5d884cbfe2708da62478a21883c99632b80a224c5c5b2cb898e0e75a6f1649c2a7109c5a180860a6fd9aee02084fe69b620b3298cb63b762076cd9d9e16e9e71880c0a232b899624b61ff0a28a2587ec5d68715d771c9878d69cc03a695c05607a5a5369584fe13c85066945a57695850213a9a71695dd7669561f77929dc61659e6d87cddc66d285ae79b5cab6909caa1399c7d87bc09a0565d0b71a9c9613a9d0987ac3860c261e777085a26d161d7879a1d66cc85a66c861d716aa1d5879db4e77285a279361e313a84f276761df32f84996bac08a02480826ba560f2ce960d876ccc612561d716e9d91874cfee22a83d157ac8aa57a61cf1699bd975dc4f675d61cb14e84917cacb527ca61c732f84950f9c0a60c443d30f48b860f94a532948b7f2df8c25870cf2e3cc8eae47861bf05f81ed841e10624261bb111844215661b702c8ad986cc0b202e8acd86bcdde385435f2d7835d869d176869918d86ac71a38e8e363ca61a702d8301868cde63cc8f2e2c28eae2e98ace4638cc247849d327480652f2ca6a2998b2e2f28419123cb62123619f32985590efe17a10584120d083bd866da863cc6197084821a019619304c8122019613b02aa139863cb2a8374def3ca8dee3cb614b2a5a149862cd16861d13640f61830f084113f0d0de3f0617f7419bca1cb9c6d85ec3ba0ce840d69ac3ba69a6177345810e3e791797cac2ce2f89f2a6b3617302581ed310c2d6310616f15d88494fcc2d64fc5fcf0d09fcd427c2d22d183a642754630c8831e518616b088841544ccc0e44c61673798e097ffcbee0c89ffd4dec2d64de50c32758bd1310cbea310509f0c990c281a473f2af909e1cf615b856a16a8599e3585ac59616b9b31859c5a26cd615b767a15a764616316585b2793615f1699e71856c59a6c8430f00b830d855ccc612861472d3a145854c0b6499614f08a82a5852c0fe1bb61472d08b5e514614333a8ce62cd613f2f58abd515d4562d4976184be12e74c613b)))) (q (q (q (ReplayFast.packedGroup 6 0x7189da1b2936662644671649946603816a09081c627c993505dc4ae004872a164800688f902a7e1938205d85f618e846663b864a3e6994d119c59205b864a15a8d5e35899d905dc4ae004872a164800688f902e41e84520688616172817611945cb1caa23e40e8f9e7dd80823068c22645940a05b8b4e61e84220d487e604699722a28a7256e44af004872a164800688f903a3e7902a3ef9382020886217085ca12b997e3e698f253d865260454f730880c6090810a0d4842261e4f9b0328f9912bc4ae197996512bcc1e198865660498f205a80c6090820a12b88a6223882b22696c5172c0121ca8592001a23e09685c9004c72a164800688f902e41e8c1a308801253d882a05997421aa54f7172892b308823e109978120ac006068845220a8d8a1ca859256f94f6185801215e89295dccc2208f8246109980124ac72a88f903a7dd80823068c2224a81c65d0c23e0918426893980124ac44a1caa23e40b907a2e68b0227689f227d99be23ba20202899c65d0895e24a892e330918e6b586aa0348246607574388da22e6728cd61959901004c006020872a164a23e40e9f7620a95be53d902a4e099160048b4e27c99712d3cc222d381c5004c01205a98121988652670997d53dc5c25e494f661c55bf164a23e40a9f86568cd5e888482b1e7882a65e97b262994f73088296109482b001879e20a816e1ca859288f903a7dd80822c78b222c98c222c085f65e5940a07189da61e8422109812e051997227aa0ca5fa540b3088b4f08f842661e482b20a85de17d991520ad97a17099451e7c72a164800688f902e41e8c2205d8466172823e174c42662945cb40b907a16486a9119c592177940905dc72a164800688f902e41e817620a859288f902e41e977905dc00605b872a164a23e40b907a40a9f864e088623078c22236879288c856a30e84b21aa823e1e7842619a9869001c5921ca8b4e05d95a217285f218285da119902a4e09f8617494f600197b265199b627798223dd9f4a642866a67654f764599de6594007164860a119902e41e903e7d6902a7e185da5028d5e15a81720598c961aa8d9a08f89da07b802e02580065dd540b30894f5174c72a119902e41e8c22174940a53dc6aa08f842661c540b1ca846640a9f8650289de5ec8a3a1d19799502d40a6088a3a1d19815119c43211a8462119808a3228c9e5d0540b5ea94f635788121d19989174d79665e99162778c9635798121199f6e5ea45cb164977250297d656f902e41e85d1001cc1a3088166001823a118823e172540b1648c1a30885c250285f65f4902a5fd9f8635797aa5ee80d20a0856a05982395eac17215a572f1a385922c78b222c98b025ed55a305d8b4e164872a2c78b222c98b0201d846240a9f86568972e5f585c25f497aa5edd7e68919f4a19097b95ead72e05d95a25f585f65fd85c25f48b4e164872a01d846240a9f8628e87465f6572f568872a2d3859201d846240a9f864e0817617c860a176997a64599de659872a01d846240a9f8628e874665655a31ca8b4e1648076118902e41e902a4e0817656885d2182972e5de86aa3068c2208f824e109980205f8672199823a62a986a0308f995decc221aa823e10998915cbc72a01d846240b907a40a9f865cb8c2208f8426629987228e8746620572f23786a1174c5921aa8c2217455a31648c2217686aa174c23e10997c105dcb4e83a81761ca859201d846240b907a1744cdb25c8d15174c5921aa8266666417705da0ea1a38b4e174872a3368612183859256899a5277cc1a30889dd568d5a237d999d568d79e3068c2256889df05f89dd568cc8a119902e41e86aa08f972d336c1762d385921ca8cda17897fa37d97f2322846640a938256886565f255a333584b603386625ee4cdb83a8b4e164872a568902e41e8cd9568c46632599a1336c59256841771ca8b4e83a97e25fb859205d8cda568d83a308979e568988d5d0cc965ef572f308972e09595a2600572f308989a568c38e10a4cdb1ca859206197ee60e872a01d846240a93823068c221aa824e606823a19480c256841771ca8b4e83a97e25fb868e1748592184977a40a903a4e09f8644090ea5ed81763068c221aa823e0938266607817e08e80c20398f9a6404c07358856905dc59266580923288d8a5fb8c06257985a05d4c071648c0624185923018c1a1aa823e3368a822a58dae5d04cdb3068c223364c073068c221aa823e3018cdb64d97aa3589f4a15a981e059a24d301cc1a2a48a7a2a3972d277c2728934177665895e24289062a68be6276992e3589f4a159856a05e81763018b1e2c086aa33689de2674cdb28091060da8b963bb8dc236e8cda29349df2a48d4a277592f5e4993e64d86aa2a4855627757b75de872a02b8a1a32e892e257985a5ed577b1ca84625de84655edccba02b8a1a24b97b6358902a7e1856a05981ee60ec23e1aa57b760e97b5616cc8a334a18a11958573348d1560ed9365ffc2661aa57b75e48996) (ReplayFast.packedGroup 6 0x1be879220388d92c9ce023b749ef27d9619001c6be00147975e784fa63347633cf92291c1ccf613645c3137986213884fe61a95be627457f3cf9715001c006170988d12bc8da62440071c184ae3078c22001879665940071c184ae00184de2ec8b223078c221d8844689287d20e388da4dd97a233b84fa13698d201380e6122874a1dd8e3e31d857e37486811d8c70612b8c1e30887621e5c796236476300198fe13b87625e847534bb874f3cf92dd1c1cbb21708bb615d885a1c1844e21589ee00184de1d4874a1d3860e18490322c9950661e8c3656dd78213e986130dc9de30d550713785ca54195b66309796140997556dd5b613e84fe5eb550702580da05384da0749f8d2c9cbb62ec85c215d885621687521d2874e183861240c89ee00184de2c98b020e789de6588c3666784fe6334c3737d8c3619f91eb33b84d940ccb9a2c0918e17080061378c2289287ee0e3996247a866a36a8dae10981da38592662c78b0233b89a23544c3703680d219f4b4f30788a33d58f5a3d0976912bc5c22ed8bb221fa12a17684ae170c86217086be2d38c361768c1e2e68b021da876e1f587d2463903222894b65b19712510971e0ec9a9d40ccc22519953240c93f5228c8a252696ba50a90330b4982930dc7961764b4f1768c2240c88de61e4af70819801176cc1e3088b4e176820a20ac82a54f45db2d38c1e308950a5a785d32289679170c8621ca8c1e3089506236879217685c217985f217d86ba19086361748c365718c962bd876e6554c37308842630d9861174cc221744c373278c2210998722bdc5923578c36020816e2bd847130dc68e5cba2465f297ba4198cde033916a12f45db5418c365dc97d6182997a3c18c365f585da645860a65e87666308006164872a5db9982199866a1e1981265f98425ddd7867d2577354187662188c2230788da00197765de97715e1d0667d78f155dec0061388c362188c2230788da1ed97ca3c1860a64257775418c361d997c618298de3c195061d988623088c1e23697720014c371d988623088c1e236800630d97731ed976d30dc7662188c2230788da1e485921ca876a1d187b61f484225dc98c2610995a0208c9e30d577300185921ca98620208c9e138847263d983240a8e220ac8ffa1bd576f1db98e666084e2643519f324919d5d0ce220ac86f5541d5061d998d1541c00613785921ca876a1d1876e613998666e808a38882b2327847240a9f863fe86f61e4950665984fe13884fa66c98fe5e895bf33b95a303684d9541c5922c78b222c98b0217085f217d99265f995a266d54f7357856930dce220ac8c3611c54e38929879535c702623540b61a986213997814ddd7a214199b14d9d1ea63c979613998c147ad1ea13884ee5e151eb5e284fa62d50834ee8f3e4ec507f3568d991e7ca427be46a3633996213898f9172c5ca1a898b613f99051a8c4f213898d9172d8c265d84ea63c429b031810d042d1ea304400b41f9f5e88f40070028006068810a0a686a21ad860e17285761f38b4d1a8c00a2ed8bb21a8887e84a80111a8c10a164872a17286ba1c09892618864218a863660098723dd9869172c5ca042800a00181a23078c2218385761e787aa236429b0a6810a002800606885921ca86b6183857a1a88fbf308892b1f984211a8cc1a308986261ea23e40b907a1a8823e09697728938929172c5ca0a685ca3078fbe5c687ea3ce97153efc5ca3078f3e1fa8f525c746a754f8f3e54d45cb0028bb62ec86a617288526638b4f3088b4e393c896224888a5414b4f3078c222d3968622195152d3cc1e308888222395251e7c00a66346a71a9879730890311c0cc2210945cb2ed8bb23078c2217288d91a9c00a623410b0028bb62ec810a1d285cb15d885912cc422623410b002810a12bcc2240c988d042c476004800a3078c22236998d004cc1e30894d63078c2200494da2289599004cc1e3088011002c7660024013221888a538400b0028012001810a63084ae634867219698e288c98bd12bc012218810a63093762188012002810a63080060a684ae62fa232638866e1f398b61d198c6204879659e44af1648c22177857a194866263798b66388d5a33786a61c0907e45a84b2082c8a62279519002c0121d9800a042d86230886ba109400b00180121d9980605a8862164872a3078c22630810a5dc8002002807e60b93761e1875a1a898e6631907e41d8e224238fbe1bd86fa0828792226976d119cc1e3d095cd0a6cc1e05dd59a3cf9591042c10a004886200185923089806630978605a97724dd86a241e8e4e6188422109814605098d656095922a281c5042c01221880061648176090810a3e790821d998c24dd86a105dc0121d99805042c0f600480060688c1e30880c6090810a0d484220a6986211da25d004c00606885921ca8452020a23e40e8f9e00484ae05d84661858d8a1e794f6604446705d84ae004872a164800688f903a7dd808230885f6119816e1b384266008242)) (q (ReplayFast.packedGroup 6 0x49959731699cc1659c65a09c860d658ccca24c595b4319055655cace7df918d653c2027ed58ef1ae98ed651dfae463593f11384461f25527225952535edf3a35e593708a8dea29a592f0b2a041649cdae1b3862125ec93e29c8979648c682645c0e6136590f1b38161642cba639a59072ca8b0a601cd4a601590306880f60aa58ff6b1881963dc0d201958f32068202129855e19f58ef15d860d639e08e28958e30268305637cbf606f83dd636c1c67de8d992b6ce72247c91e2b658d306d83dd631c86285b58c329ca09144ac30e44a58bf24489a562dcd8e18558ab81d9149627ce7a2f18ba682c891e32d8a2153ccde653c58932b39fbe463541308189ba50483dd623c576185585b0e9831e2d79f41613ca5a2cd562f221888e58b45d322985d1130c8b213086c21a1584b3628e11249ccba249584329e9f1d2bbdf322f44aeb08189ba2fc8c160ed88863ba83f62ba901a2bb8f8960edea627d9b4560ccb163c9582f230a0f1608ceb2233a1192bacc162ba54f33ac8f252bac9ba0818a7a53c83ee2ba8f8a4064e0f3528e0d607c9ba0455817225888e5aa58133e7810d603d0ea242580705289ad292c9ba0da8b962ba8a49600cde229957fb02a97d15fdcc4e82d540311784d94ced40204093393f5c0ba81f426f3f5826d5fcc7725fbc0b212757eb02c821d1c8c2ba1c857e735d858d5f8ccbe12757db034814d586ccc617a96195f5ceb23cc57ab30597a9087ccbe1284217085821d5f4ccc612757cb37a97c708a8a655f0c57619e5687332a0d9588c3ee0808a6d581c0da055552722388865a14e4f393888a54954f326e82060fb9606293538b53c962208193895efcd2a34e91e15eece4a391964d076c8f22a88b35074c1d207680655edcc523188d515ecc32a0b157af1b1a14d2f9dc3a7a48ab27a8488b2218889046c0d20258155045ca9a2f98f89000c11600081195eac3b682f412b0cc812a0e757a322fa1815e7c8be7bb579b0d188ca10555172f9a131222c88222295155e5c4f27f14c433948c415e4cbf6801560f0c8a11525dcb3e25d51c732991c5082c8920824bd72f5960d5e2cb067165787165a15d515e1465154a072d78a0526fcbe282848eb23a89bd53acc1e53a536714893655dec09e872537f0d1937d5dccb4681c446b10c84691d5c0861d549d32ce8bd681e495729a8a6625589d15dbceae3a991e23728f2d5cbcf5a3d492e553acaa223c8b763a68b354c1c53a126517f69494ea45f9d8613e9a7d3b5e1e67914ecb2a888f23b58eca2cd52f7114a1d5210c8422f4505f3ac905d4bcd2f229d8a8a4bd52f34c18a7e4bc55fb23b88f20518b7226855b729ca0e1560c8f623ca0e553ada526a59daa1399df1539c8ee23ca111538c53e59e54d70ec8929502cb662b351532dd8aa223c8ea2417c3362cd50335779f226b34fbf1b69d0530ac2de2fb883d2e0dbc61cc9bb52c7c8aa36f8b823c24b0336d8d06382492b2d1905d214d96240c99211e5c79665845c300b804207c44b317080120018162214950630a84b2535988e0a2879512ccc2212c842662344b3004892a5648c1a5628c1e5668b1e2c0999a29f958212c814626b8f46350959530ac5c26584baf02b8cba7f94b4f2a396e124acfbe6234853308885224a988d216cdde3748c75214cb020019f662e687722b387760048c2262384221fb885261299ae2ac9995214cc1e5c4970a3d1970d12ccc2212c45c31b194d512bcd8631d44670338c2910dc436454401300487ea2d3401311994e217084ae00180120a38292216401311994e2170801212b80062eb8b9a214870207d986a502986202584ea07a989e0108e02055899628848532ed8bb21d9874a214485b61a978250284f659e989d214c85218a8859538c5c20048bb62ec863618988561d1885d4d9c28e83d45cb036814d170c4662d387ee5388b4e1f587ee172936689285c256d53670048bb62ec87661d288521938859172c4ae172809602a936611945cb12b80062d38466172967a4d98ed21fb84ae0018bb22c88b9a2c08d323508d22057828a623876a1d1918e38f89322eb8b9a0568042012804e07e94ea31d45cb2c88b023b78776172503316598cd004cc22307903200445db02aa1dd004c01257e84ae0018c2266394e6176869265887d2623829210a401357e998e17687ce004567b32c961b02a849957ec00621c503340c88d9539cc1e30894e653c888657e54e7225888a53955c7176998d56fce221be55075f895be63344af54184ad56fc5ae658550730884221fb8b4d119cf5a1194143050842130dccb2152809e126453314c95bd2c9d10245b44af5f08c362c88b0212b988e1d9876e61885ba6298b262d344af12b988d40cc7d62d344af1ca8c1e30887661da87461db986260a988262c808232784720ac8e2240a8ffa1bd86fa1e4880e22084ad30dd7c21ca8c1e308987a237988e62487661da87461db986260a988262c808216b8c9e11c82b2388902a3fe86f6) (ReplayFast.packedGroup 6 0x72d85ba3c6408757680860919b7e3c19b81119c5563b381b21ef81ae20183860e387fa1ca87661db8746339823e05186c65ed8d527c7867e31e8ca620882b6021dae2576802a1199c8a6c786e216b84e20219cad1b8cf861b8846d119db0a71d9b7a7529ca216b8cde138846500adae23c19c827439d466f69cae6df9b160ac80ce00a55db7408f0673e4b4f2d393b120ec04200c815510cc8221128b3232985de35d858e20e805a1029a8623641af1ef81b23b38ce615581ae3298e0219f844a35d88061fe83860e395da10c8c764bd972e49555db1758c354bddc6e439dce61389c993dbcf6e6fb9dd21cd9db13dbcf6e70d87327134f6f1ce872e7a2478f010803205341af1ef8ece155880606b87be06c8ece33985560e18f6e5ed8d523158cb232a8eb623087fa1e38726011805200d81561b18622163867d3dbc9960e3838606b87be06c8ece15587fa1ca8e1218a86be30d9ae271b92f67309b727269d2a3c6cc9611c902a7e18d5e3db41af06b8e11389de6676f84e278141af1ef8ece15581ae20187fa0e186be0a380963398c3610c8eb62308f1a38990e60558d520118caa75d50e710c9a56671805a07a4e272c88b163618ba227195d910cce2638d878d06cc7c614c41af0a381ab025996d00ac73a2ac843232688e606b847206a802a3de90ee3f79fe206f82e506ac1aa06c90e60b941af2ac88e640a903640e8f623f790ea0b981ae7f85faf0ac82e17e3ce221bd5f7f327873a022846d7dec1727d2820e3f1906d7cbcbce1065f1f32b8d5169ecb5a69e5eef2f68a928195e3337a8e11447c2d6447977178ac2e2439d0e62434057015803a07c4fa339499d1000cc8625b80023e88905762c09e6e4ccb21275b878508b6a39f57ef2aa8a9e0c443ff0ed832622683fd57acbf206e95ea848478b1e297ed336cc7e3358cd96d7cc8610d8906437904569fc54e0e3814d636deee69f589b0408a8e0064ad32da8ad135fcd7e1635897625989a2f456230889ad13ebcbea5884e773a0940a39d475732498da15580860278cb2788849e1d9877278a9e19021c55632489f60218fae3568d9a461918a7d79f6a7dd875607181ce2ab816a6e184721ca82de87a9b5d3ebcc9227d80866e48fae7629f6a1ca87562418e52257856e78c5d8b3eb8fba7d79f5a11c8d9a3569d8978acc9227d808678a91864629f6a7dd9fe2071816a6d75e2b3668d5a7855e231dd97d1787c7661245b9713fa2296e4de226e5808627d816a07158db78a9b927878d5a05a808627d98d96c9c0ce12d5aeb03685160564f877198f867205ae36ba9f1e6b8808e6c95f1f01f80866fc5eef7bba20616b9b4d7bbc5ba16c9b3569fddca69fa2053e1db6271d9af205a85b627d8f85789dc8a6ed8ab271d5df31af885a38257f70b3877946fdff609a513b2a78aa63a046bb08886ba106829e7bd83420744f9737a99c1173ca862bc8a520fed1420fe456f3b48caa5fd8d51159cd6215941a700d802e1c78c6613641131ca80ba73b88e602a9afe0279a3202c9bc201a843e1cd82b27409ce633181a672e816e0448496164860273e8d5e46f9f863d8856e03180ca2049b6a724866673a411302a9afe1ca80b26f09ce61cd9d0233181a672e816e02e9cee0279a3201a84de151851277c9cf67248f96436896e32180ca04482d624241a702c9bc20ac843e02e9cee02a9afe0279a3201a85ce12584de151851273d9c9225b8c8633580ca12d88e64119052437913a3e78906069810d77cc0ba73b88e60279a3202c9bc201a843e0ac8f6214480ca72451bf32489f646f438b01b8c7e27d830f25b8905038c0e203a8b360e2830e2d987fd674c3b280f56230b48779445c31a2cb962134fc7e24a44d2f34f8d2e47850233d68f3e5c44b873cf8f5a5ba43fb0fe83f62b98b851eec36a7ce87b92b7c69e83b4a534088a524458ade29555273d699d1475ce662d991d5393d52639351c72db91c5777cb3a84f55172cf9515046c272046412b2dc8129768ddee76851bf02191bd2c7cbfa2c75dab0c89f412dfcb4a2a582062df5d872718d85716ce2e3a05ad73bea0812dfc93e2df4af32a18af16b2cd2e252899d641cb6e3508ede64187f56b1cda63865a97230a0a969fc5b66c8536f4db80fe5695a5302c84a1677ccb63a0491f855891e12859db2aa8aa61c759d73a68ede35187f5161c58606759d33cf971d672cb6646559af041a0512bcc36a7ce82060fe83f62bc9f2d579c8b266b95e5671cd363498c75670c22a29950e73f790e566fc4d219e4a672708a652bbca9e30689c28858aed66ec9222b359b7270a0f966cd7be3698e0966bc4d21a159a743791711eec2061ee8af229559a3270a0a52dfd0227ce91164508b7e2934aef8848aed5e9cc767cc97a52e1cb863094a534089f3a4459142294599b0a48e19665c6c68594a6b2548a69663c94664d598b6b29dde1399e25661cdb619f40b702d89a1660d1d2372597f0b48abd65ec03a017830165dccba))) (q (q (ReplayFast.packedGroup 6 0x3bc63a33b8446265875614c91ea18d862618f802e010804601380ee1fe812a0ef8d527c786c61afa11a31e8caa25588060e78b6a0ad846671c9a2671d9e2671e8f1225a9735119c08a11985a6730874672f44673568d8a11c816240a903e7e19f5a36689da07c846622285666d98f124e242b77219cda6929d6e7529d5a169896a0ad475718e87ae71a9b6e189863e1d54997339863a33b8ed23b6862618f899614287ae71a9b6e1d5dcbe74485a65dd41ab26486fa72581aa1279c5e619986a37f9cb27268746284880a1fe83361ea97d67278f121d5873a72d8caa38b9b863544a131d1880a1fe833610ccb725e28b350adcc9602282b610c49931be849e284899128ecab220091ae3954a132848ce63ad8a393b0c50a1eb9c693adce026294ce72aa8aa62ef8bc261f87ae18d99da1c986261d1885528eceda33b850a1eb8e027434a1318e8cee3809c8274398a26299b7e02287ae3c6853247a8a12691862618f80460309d567519cd67599f6225a825232881722909d6a0838fc220046fb1279bb66f19bba1eb86fa339443f06b8086044849e10f9bb66ee8a3a339ce026f64a3b1be87b66f38c96609982a33b8f1a189863e6ef9bde1698a3a41c9f5a3398ed23c19be1339d82660a8a126f59bd2279907d1bec63a6d6853247a99fe189863e0309bbe6f785a66f582521bdca427de443f06b8086044849e1bd8cee1be8ec210f8caa3548ce604a91e9339cec233b8caa3548dfe18e9f361ed8f321898eb66d89c727219c7a3c48a423394eb71cb8eb67319cda3c487561db9cc13adc72e3c5443f1be8ec218e8cee0ac843e3df98ae7229b8262c8f1a284808a3259d4e2399d5e2798eb669380c625a89064368f6205c86267374eb714c87b61898eb53dfcf061be4f1b2c387c21424f173e18d5e169902a7e18a3a15a81726dd4ec33b486361898f063adce7e7229d3e7378f867db8a3939fc72e1cd9c89265cf0662c46fb265863a0ac8caa3299d6a7209b7e1ce8e2218d862618f9d3a7359d66358817220485727ee86f9265c63a33b82b23809c826df872e2658d5237f9f367599d5629086368469d3a3c48ce75d797063d79759265c63a6df98a66288cee3b48eda75a850a1e487b67e39d3a3df862618f906a7359d66358817220485711bdc1121bd89933809cad1bdc11206b8086726849e717872e1b581aa3c19cb632a876e1fe880a1e483520cd87ca1bd8f8618a9c8d1bdc72e02282b240a90363fe8fde1bd9fae3878aae39f41ab3b481a9127ccb21b8849e72646e31798766125449f380862632c86be1259f6659e87667479d2a730919e6c0446774e9cc66c1919e74d411302181ae6f09c9211986e212787ae0449ce1127ccee32c8d52136812b04a8805044ccb20448cee1b88d52257987a61d87921f08a12264899a26141131ca8112127499373b808e0ac89921dd9d027e38c9a2ac980e425499368c9cf273b849e12580aa6bf82aa09789ea4e4896336b8a291b8ccee61e98763ae8ed23b69d0214287921eb87d67388d8e1cd82b23889cee7e38c9a2ac91a9119dc9233b987a61d9bc202181ae719808a1198ed23b69d02327873a14287921eb87d673882b27e38ffa40a8472164887a739450b00884da03b8b35119dbc27199c9233b808606b850a1368466201450b33b987a61d87921f087b61eb8a1273a9ce273b872e1429d0232a8d522579cf21b89cfa37d9cfe3cc8f121d5876e73947bf3d497191d5d6765968f5e59c46e3328872e02289e624190da43a8ffa40e916611c880e1648992739450b32882b21cb808a2ac9f8e4258ffa43a902a7f8890a11c895e3658d523299cf9119c12a3548caa32995d9021c1ae2c28b323b380861f181b20e788050add03a2ac980d021cece2cc8b0a06b9c923809cae021839e0ad44331ce8f150addc9a202876e06acf0672d40877249bba37f81ae3398ece7248e0272b9cb2356802a7278086728808e0ad8c9203d8e8a34186be7298c362798f1271781aa41f88ba460918614291027da905a37089067f891c22a089623b0938506ac5ba1699af606a9c8d0adcece33980867288e0272b8d0608f82820a39af637f86ce1d58c3616e9c5d00ac642191802906bc55214b9c9104ed72e4b78f564c940872659f1d00ac4661558ece06c87be06b88060e1838e1fe872a1d9876e1d182b6257899604e843219f8e021b8867e380808600a81677208f06722402b02388e619f86be75c8ca200a816675a9d0e7359cae7599b7e38882b20338cde358817267e41673c68ca202385a63578f8640a903a7e190ea15a890605989da07c40876ed8092021443318a843238440876d69bba19f9bbe38080866f642b711981ae1ef8ece15587fa1d1876e1d9872a201838e0e181b233997b63549f1e20e8c5631e8ca63ad88c200a80960ad867e1af81e93e1c5a63c54f1b3c19cdd1b8dc767519b7a6f49ca2732808a021c5a63c6402b021802a6c740876b8808618a802a75a9cde6e09c8a) (ReplayFast.packedGroup 6 0x609851608f829a68c44bb13784b914ec53a68a850e689453b148853a717477f324a2551dcc4de0c3801e16a859e00a85921dc877e14e9af26d88803025828e82b477f1649c666bf9b6a0278ac11dcc5926899a3267899f202a89b112ecc923454087007859e00a9c6e7398536021430f335896e324a25610d4087362802a71b986602a801e1679ce63248592124967a586872a7499d320219bca023874a7418e220c3895e3af8a390c3cebe388808e2ac8c920c38e5625b91b268e8fe20a39fae0d4815d0c3c08e324831228e90ea30f917a343408716480aa1dc401f730830e7328c92021802a7188d8a164876669584ba15085361519a2e5ee9cd232597b6007987112edcde1d98c9225784927ec849600b803602c809e6be8c4e3158cb26ef9a2e27d9cd22ac831243693823fe84ba737877e13d9c8e13687921eb974272f477f5568aca557401f45c9bbe02a801d0c4c08e200430f00a9c6202e85923328312128408700a9c620c38536021401f437801d021c30e00a9c6236285921df9cd214f967a021477f00a9c62164877e1ecc0b21dcc772124477f1ec9a2e00a9c621649f66732896e3629bbe1df98666be89f60e290da4e09e1e00d876687684967378c562ac891e12ec73672f871e1e487ae72380ca33584f612e491f598965e2ff97891dfc0aa12483131d99cc10c3c02a7188d8a16497ba5ed80aa7309e1e164802a7188d8a5ee97b602a9cc26039cde32387b268b891e7f7877e32c8cca7349cca67a801f01e896e242830e2ab89da0c48052007491f164802a7188d8a5ee97b602a9cc21ec9a2e6ef8c967329f966588a161d9891d325c59200a9c6236297ba5ed80aa730980e7378c8e32599eb43a917a61c58a332ca0d961cc4de14485467239cd2335896e3454c9701c859200a9c6236297ba5ed80aa730980e7378c8e200896e1519cd11ecc02a7189cc215087b12b0c27282b47b3164809e78740871d9986500acd8a62885b232585a616e987272e9afa2b09a2e025828e153868a0218156057811a03080de03683860e68b3672399fa022802a67a84ea33584b642290463ae902e11b872a1cb87fa1ec9cbd00acdfe00a40870259cba0a3859202181e91a2c0d60de814d021c95e72e854e0a39872628817e1e39b660de83860e680866dd99e9021cdfe26380862cd84a600ac02a1a25b773419b6e72384ea33580ce8965b6f18f8e056c5c0966b8c83a07a5a4b7b681e92b0c592362997216c85a66b89b1667e8c46692873a7df902a3fe8ac21d19cbe56f9b5b20388712b0cd8a2b0997156fc2b256f5b171648d8a6c599716b8dae26c5c76a21e5ae314084e60219cd126cc17e26c5a57164a1da331a0da69585365ee5a5714d97b5619d8666c05a4b73785a675a58a361b85a662859fb8739bbd67adcd21699d6165cd97274a598b33590894c1c09e4c1597f028a0c965bcc823af8d0d62bcb2a3b758ab3b78ea2629ce961c7587f73085a271b58771dd8536871544f27d8ab2513586b14d9f65619dd2a16a9cc1609d82672e9afe1689c6673985921d98879609c59207d580f1e0a1555eed7ba16d85aa72e57bb735859a73e57b76bf9b161679af95e6e0ce11a53c34f095155e2c0ba86d57874df8bce07f577708897995d7c42e109832e49a5737223909d5a0cbee0b488861de56777f38b35576c93e2a08a55511ce9a7e954133cf8f5a59653df2dd8e9a1598edd2aec2d22ae53c3446836a63053af3a696094e4c31e0e99f414e2c2ca47953872fb997d4dbc912267533b39b918d479ce6e67251c322f926946fc096054804207b51af3a6a02546adffa0f751870e981ba29e9411219c8e221990bd460ce2a2f44d4f3539005459cb6e26b478b33187890c3cc860c3514f0f08efa2318855425d09676084f666250971148502662508b12da252344507f26e91be293506b01e99e9417c566381505b23582363cd8bc62f38a6e2cb84193f0d9da7b58e3a2f4458f856860e058419b53a92ed065c19a35d8196163418306081ed3e3c88e2219681102c32e1024f87307905d0ccc3324794f7f136837a1174f175ee970e39496553b0c446112867d3adc8de746480b6308b4a2f68809366cd9a858978678d4d9b7679dca1679d9135ecdfe159453f14f95d5339c3a68088ce62b98d7a3ff4ce72fb9ff1312c52e47a4a130e583762cd46e314d86e1265c5e65de4993026831112bc4ae4eb488b3908f09213ceea213480b4538c251d5c34a31d46fb1a38e15159c9363bca08112bcf5a4f7449f1578615119c64219c8e1510fd08a81a44333698c75103cb4a24f8a7e62a8c250e7c3460adc40e7e2841906bc8e631241ab3a68f3104acaa22a98bba2ef84ad044c1124db810603e93c1044d33a51140ef32b8931021c1ae0218112127843e1be899206a8ce603b812a33b8ed23b6839e1ce9d1662c82b50e7d8623b042b71eb850904ac0ee1ca812a3e39c6904ac72a3398cee1ce880a1fe83361eb98827458caa10c8d51)) (q (ReplayFast.packedGroup 4 0x6c5430f2da91750a6c28e68f41af021801e16a859e00a829a06b9c667f69afd06bc29a02181ae7f6801e021829a06b8c9216a8d5e36285921d99a5612489966c780b26789ade0c490da4e0910210d9af618d863e6c183ce6c641af00785aa00a85926bc81ae71785161dc863618f9c72721830e2799c790c3cc920c389051dcc07a689828e07d451700a801e16a9af206b9c5e32489da18d863e71c9c860c3890601e808e6899bb60e193650c3cd5e43691020f341af00a81ae68982af13d830d06bc516335802a00785aa6bc829a34180863248d5e164828e02588026d881f607a89da1e381ae0e19bb506bc0ce05c84a6239843a06b890638790da4e08f627cf84be0ab82b274287921d1871d14ee0ae6d8451700a801e16a9af20a6859201a807a0239a266ed828e07a83861e3429b007802a0a6807a145853a1539a2514ec536145c59e71984bb1509a310a6c01e167802a0a68cd614e853600a829a33584b90a6c01e167802a0a68772145853b7198512724451714d802a0a6877212ec51e717429b137877e324801e16a802a1649f3e12e917245e90de3e78906276829a14e80c6043823e145850e07d9af1145c1f66bd429b137801e167802a7199c92) (ReplayFast.packedGroup 3 0x33581724e09f8644084be15c84161e79c85105c80e379864671c8416082957d0f3c27a02b8c7e14e80f6080817203182520f3427b31f823e0a3827a6899b6271e817203183cf0f39c862909efa12e820d0f3da266d889720f3863e71743cf33584f6345a2527cf41af06b83cd12ed0c63f241af1d984ba73b96866bf408700785aa167802a164808606b83ce1d984ba6bf98a273d44bb1d9853614f9fb26c443cf3c18c46722429b2ac8c920ac8d9678a41af021801e16a859e00a859206b895e25b89660a687660f39fb2124809e67843cf14d84b90a6dc666bc9a260a6854e))))) (q (q (ReplayFast.packedGroup 2 0xf39a26153868a1059c5e0369366055839a2628b361f19401105c54e2009b6202b868a31f8d5e105916e12e895e6b844bb0338cd605c88ee12e84be41190567e890c615c879e721864671c996e2049c8a71a8cc21138e2e21644bb3358d0e3ae854e1e487fa1db996e72244176d880ce) (ReplayFast.packedGroup 1 0x16a859e00a859206b9c6e747827b61a9ce506bc1ae09e9b0a7c59f6509ec7668369fb23329f1906bc1ae7199af271d9c7a09e80ae618985e)) (ReplayFast.packedGroup 0 0x9c43a15c90664239f4e00986fd00accae360401f021801e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,969825588630150713860),(1,58550957),(2,10734812815968781),(3,35692552),(4,58550849),(6,22181617672),(7,22859012653),(8,26757124263),(9,539329297474124327441930),(10,16039071025805),(21,14041901506701),(45,7613663600251013),(56,2272956118784661593735),(59,16040144767620),(60,24754742676520),(66,10106658568592446),(68,3826100923738925065),(69,7516303142908367898),(70,13766481484425),(74,4295746193206367394),(78,127171),(80,11635242115721),(87,13766483845257),(88,45121580),(89,16799270780964),(93,34135375912),(96,14039614823044),(101,2310120247737564354731),(102,8774329522781248),(105,6415949295079045),(106,34290916542),(108,33212944009),(114,6838640511356036),(116,3500891359399975558),(118,16934844335766),(125,27425579149),(127,34291150495),(130,12803062398519),(133,3735817411837107844),(135,16310720350852),(154,4902701257823887886),(155,9892312562015240),(158,6944263691911216),(166,553523470874360902855172),(171,7504533933577),(173,13078081646742),(177,12252775786643),(194,28501422229),(195,16797136160921),(196,11407790176242197),(197,161565),(204,4439367835569164935),(207,6838365632402564),(210,4511883240118262426),(213,37587527688),(214,19657938711054),(215,19257700396052),(218,211791),(226,11407241090701833),(231,13081304183960),(239,3501489495608204420),(241,203625),(244,38125447180),(249,14592727393421),(250,19734845469708),(251,19657937923086),(252,19662099985430),(253,19662099985422),(254,7432001592866913806),(255,19661703626254),(257,208757),(258,11016497345166),(259,3419216906848264),(260,13078217176206),(262,13078081645710),(268,4367839246761165986),(269,39487557129),(271,2291252187905562),(279,8142874722520726),(280,10277415978813956),(281,60915343),(282,20075359784997),(283,10280715587439108),(284,10280715588487684),(287,32936921749),(288,33484560560),(291,28642218644),(292,12392635386500),(293,15692245061797),(294,15691170269828),(295,8315629703600171),(296,15692245060228),(299,28491950096),(300,58554549),(301,20217226874374),(304,16380382237326),(310,15829951401606),(322,2273100658525699920039),(332,31320526473),(344,20486200251914),(345,8989158037357730),(346,20492642702858),(347,16867597052072),(351,33319350336),(353,7120114410920075),(354,8354391655274667),(355,6626779440683072),(368,14041896524423),(370,5922471102452356),(371,1985002157303931406),(372,6556817215749663),(374,16309645560461),(418,11565176787588),(424,7859057903355945),(425,34132754462),(428,923491852253352173572),(430,1792763008916935746184),(439,32928518309),(440,30651277989),(443,3419217028459528),(444,147229),(445,2002451198124236294),(446,62509105),(448,58540688),(449,16448426692230),(453,12806297577106),(454,16655125670067),(455,16654588274322),(456,16655125145237),(457,16655125669522),(463,2092913248068461588),(467,51183168),(468,66684480),(469,310071218169265385156247110810),(471,47270111824),(472,34142470684),(478,3241227008094740),(482,32927468181),(483,11565311006345),(485,7859057902817321),(486,21311373730854),(488,5588619562386745878),(492,23129574037),(494,14538715573272081),(495,34124395072),(512,12186470390409),(514,3876957477182025),(521,49156775525),(522,4582212389222514231),(526,13766481745545),(527,3241436388276756),(528,2309849960702910756523),(530,13081982624938),(531,21586252686365),(532,7859057904404525),(534,16662251275426),(537,2291252724776473),(541,4494256625884433558),(546,26146316539996),(552,66711617),(554,213789),(555,20555726346256),(558,23129511976),(570,13694015496033802),(578,11406619797654020),(579,11406619798702596),(585,16315023724741),(586,7982875423769),(587,15695473642116),(588,15696547383940),(589,8989158574228642),(595,25028546304044),(597,4294723363639204996),(598,15833181032070),(600,27566103180),(605,1876493624525753364),(606,5911824375046506504),(607,32004726893),(608,11757088458445326),(609,2273154701721233337481),(612,14592727393417),(617,31191304328),(620,12186470390404),(623,19529358653972),(628,6677218756628),(629,16108059989642),(631,29968112265),(635,1885176834432374691853),(641,19257708261896),(644,8670639495398041),(650,31729223820),(653,42286229),(658,1951464593711159725300250),(659,11757088458443790),(660,10105486972067342),(661,11759150178274318),(662,32130567823),(663,31998186694),(664,27836124302),(665,31998188174),(666,32004480654),(667,16383071587470),(685,11970670340647492),(686,6128138514196347417),(687,11970670340647444),(690,32805067465),(691,15147331848340),(692,16797136153241),(693,16796599290004),(694,8072368135432852),(695,4902736169602916878),(698,2784865534361105),(699,2032986212269172802714),(700,14537822081400337),(701,7857129171729937),(702,7444104811786046486),(704,31721578089),(711,28671619381780),(713,188265),(723,7046782928591424),(725,11548799724179985),(735,10104591201091089),(736,3212344186721561108),(737,34143781448),(741,7444245549811274778),(747,31865277069),(754,16383068421774),(757,7984500744212),(761,4402422455215368766),(769,20493313791498),(772,13449173917031486),(777,24202299093072),(778,2995145789423133),(780,174873),(781,31317904009),(784,11422413334),(785,64322220),(786,31320526470),(795,215893),(819,38401764895),(822,6489025786398395913),(825,2995146326294045),(834,21314999447078),(838,24755145314344),(839,213845),(843,4602520039787431074),(847,17133067337782),(851,19596466991638),(859,8354875116201114),(862,8989157356036770),(863,17273598334602),(864,15695473642125),(867,26488164517),(870,8316454741559341),(879,213885),(882,8988677133927586),(891,8989225404431522),(899,16386963628201),(905,3537448886762244137),(908,15971963998856),(911,17212950832818),(915,8949636802314815),(919,4494221511301360290),(922,66974966),(925,4422057950488651924),(926,33350330548),(927,8596278272615957),(929,31998188230),(941,13081975489073),(944,31990040206),(946,17144091346582),(949,6626366312194093),(965,17070931634752),(966,4439649722866683543),(969,34291182830),(970,34291182782),(971,34291178686),(972,34290130110),(973,17557085609150),(985,4367838971611929250),(986,7933291039),(987,8597929985124405),(988,25146769567),(989,938299795181423119),(990,7172055114212445188),(991,1050361396995831907029638),(992,7298155903778819076),(993,8986886527348377),(994,7516303143849202714),(995,4474127646628019743),(996,16864779537028),(997,54368913),(998,20218434833929),(999,207625),(1000,6058737953309),(1002,4367592539003115170),(1003,5849485163033),(1005,33482183344),(1007,6626915509890613),(1008,2051558879628159169685),(1009,207631),(1013,28507736741),(1015,204565),(1016,207637),(1020,215833),(1022,199475),(1024,211839),(1027,219933),(1028,221981),(1029,66974367),(1032,34146927188),(1033,16864778488452),(1035,201509),(1036,1750639123142818329),(1040,4602202693385159842),(1042,3429362619158130229),(1043,16868813678772),(1046,17556546625183),(1047,8989158038144162),(1048,66974969),(1050,6907425749733893),(1055,739295614444095414798),(1056,34129084432),(1057,19731230249489),(1058,2165429203026071046),(1060,66972831),(1061,4185192348235354633),(1062,215861),(1063,2994939625224729),(1064,222005),(1065,211767),(1066,215863),(1067,211771),(1068,213819),(1071,19662509981209),(1072,1182753896725525078029450),(1073,208751),(1076,222017),(1077,20493049026603),(1080,146201),(1081,6626778902712869),(1082,207685),(1083,208709),(1085,19322528609300),(1086,215881),(1087,217929),(1090,213837),(1091,217933),(1092,2236207379969595496098),(1093,5160506106352254490),(1095,11422413320),(1096,31729195077),(1098,3826101748373987465),(1100,7444104398663094806),(1101,208745),(1102,32943220404),(1103,20486201562637),(1107,17548748608671),(1108,17140997254809),(1110,19528694905364),(1111,3284964582119732788),(1112,12806297577109),(1113,17142341012616),(1114,203559),(1117,16797136956100),(1119,8174891275718697),(1120,4422092722547561626),(1121,3242401413741073),(1123,16797136956052),(1124,24202299085329),(1125,16796599294612),(1127,14647842317),(1128,19523452548121),(1129,1792762621681473227908),(1130,1659615914115740684),(1131,34290890399),(1133,17143954770068),(1134,3085761198471216114702),(1135,7191376240384649),(1136,25140472974),(1137,33482459849),(1138,17281394518724),(1140,34289608370),(1141,17141943347917),(1144,8989294401258658),(1145,17139791915668),(1146,16036109831814),(1175,15971963998916),(1176,3418735993172502),(1177,15696548432516),(1178,13081841052814),(1179,15147331818117),(1212,7262026318266961),(1213,6626778903822377),(1217,15691842407049),(1230,8776055981959828),(1237,19252876425753),(1239,8777913827689634),(1241,12185801661065),(1243,8177646373802694),(1245,4187199644146098729),(1246,11422951961),(1247,17548070436506),(1248,199463),(1249,11970669802961433),(1250,17139791915541),(1251,181017),(1252,6054435633689),(1259,34290891963),(1264,3876132708717076),(1271,4602449328115106969),(1276,4472927112668657685),(1280,2051487103507484191878),(1282,17140733544596),(1284,34138538548),(1297,4602449325162325154),(1299,1003026004576527825512973),(1301,17070924280404),(1304,12528158519831),(1311,19735533105232),(1333,7982883289625),(1336,16035439790733),(1337,65376963),(1338,17556937978518),(1340,66974903),(1341,20493045356042),(1345,7859057902819373),(1349,23376050819604),(1353,34156376161),(1363,2254617815286635663509),(1364,61710022),(1376,66952899),(1383,3718157471324606504),(1384,15829951401609),(1389,6909067620293193),(1391,10774465836246549),(1393,15349994058934),(1396,7258857692535430),(1397,16035842445477),(1398,11759150042456590),(1399,24202295917081),(1401,576527182422131912787702926),(1402,1750498388071954961),(1404,10915272581729305),(1406,27028959889),(1407,11839786261130),(1408,1570446770115902140852236),(1409,7048441742037636),(1410,34290105531),(1411,9857678894709273),(1412,26488166565),(1413,12003921557465096),(1414,16860072462989),(1416,25146769041),(1419,3357094056730322975),(1437,595841864647958121852769412),(1438,16034767653517),(1440,2995146320525849),(1483,65111649),(1485,2995145783654937),(1495,13081841574030),(1499,8989019246001314),(1500,45656336921),(1501,24603868817),(1502,12393307523721),(1505,34273575071),(1508,19526673773585),(1509,3697732239499279),(1510,22343102517285),(1511,25140739734),(1512,25140739726),(1513,566865534806481813436712090),(1514,14537478889829919),(1515,27825087112),(1516,12252776573075),(1519,8989294794986146),(1520,8386962402663078),(1521,31998186641),(1522,54367377),(1524,16860475116164),(1525,34288008375),(1526,5921439236297348),(1528,16310719302276),(1529,16311525660298),(1530,16310720350869),(1531,28367202948),(1532,30645766805),(1533,3241229961411097),(1534,16860475116173),(1535,10701621980844041),(1536,34279888014),(1537,14870436729489),(1539,16861684124292),(1540,7298367422059514884),(1541,8949350357302815),(1543,7516303142908893722),(1544,130743),(1547,130747),(1548,34291178707),(1550,6909075010134093),(1552,5984022706571452940),(1554,62480493),(1555,2273262788112289967247),(1557,12674015933009960),(1558,8322178365977),(1561,8316453933619245),(1565,16868127889573),(1567,6626366317419021),(1571,8316386022869132),(1572,4476100595728869524),(1573,8811238461092944),(1574,5814777597415953),(1575,17281938987700),(1577,8777906835777170),(1578,4494186187607598738),(1579,17143959761095),(1581,2180270982508963254412),(1583,15971560821384),(1584,22967089928777),(1585,13081846834349),(1588,9998689912501265),(1590,8316454739974189),(1591,19526677969434),(1592,14588969297033),(1593,3970640873626081412),(1595,6627535757582988),(1596,1485021412996739634050063),(1597,3500503231390880388),(1599,10106306902643738),(1600,12116140759561),(1601,4494184052740403345),(1602,66972893),(1603,23794581548),(1605,15829951401615),(1608,2199312553989926113447),(1609,7225738802569868),(1611,38156924445),(1613,54365329),(1615,16930540701334),(1617,2623840927136948959770),(1619,21512917007),(1621,3970782161138690180),(1622,188199),(1625,1765056970319051693705),(1626,17548607307414),(1628,8316453933570597),(1629,16315023723140),(1630,24201998485),(1631,16313948932745),(1632,4602273061315110050),(1633,12117488508015),(1634,4229353627995654),(1635,54366865),(1637,34287505553),(1638,16248977302157),(1640,31998188233),(1641,185157),(1643,1750639125022396953),(1644,1206522815011190120469154),(1645,54368910),(1646,7755433908709509),(1647,8389780305698986),(1648,31998188177),(1649,8530729728574626),(1650,17143954774676),(1652,4087445900257821),(1653,4602449325159180440),(1654,28367743155),(1655,16868814727348),(1659,5660817893913029149),(1670,19252869607958),(1672,4401293662086260232),(1682,2309849960698871880324),(1684,15692245060245),(1688,10280714513697284),(1689,18274600968),(1690,23932512403),(1691,2697502222100552785940),(1692,23128252557),(1694,19251257945105),(1695,6238717058813060),(1697,8989020060222626),(1699,1755617073034107052073),(1700,3500503712831706249),(1701,34290130107),(1703,8326472807449),(1712,7982875949593),(1713,31198649008),(1714,17142210728644),(1715,9998691797842457),(1716,25146769038),(1717,34290916539),(1722,7048372756222596),(1737,20217226874383),(1750,49633339),(1751,1894190812847936004),(1755,31736292007),(1764,16035841395332),(1765,5263905602373962253),(1814,16866929109171),(1834,4185192351471292457),(1889,8812479994763946),(1890,16035841395337),(1896,603209014832459006557629574),(1898,3100011436192793),(1911,23380216818196),(1915,33484295896),(1916,4367803924678793890),(1928,32927468164),(1932,61972144),(1972,14038809516682),(1973,16654588274325),(1975,33340059743),(1976,19670830431773),(1977,19662508932634),(1978,5588619768545176086),(1979,24202295128593),(1980,19662508932637),(1981,25543124622),(1983,147225),(1984,17557202495122),(1985,34288008379),(1986,31998186143),(1987,8386962401874574),(1988,27836912270),(1992,181021),(1993,7118946850904203),(1994,3416945662898710),(1995,17274131786894),(1996,8847113526539938),(1997,31998186126),(1998,211743),(2001,10527631930857516),(2002,20493313791503),(2004,9998695281210393),(2005,26145242802268),(2007,203557),(2009,26486067365),(2010,203589),(2012,166669),(2013,207629),(2016,4258024136435341862),(2017,199467),(2020,28506688165),(2021,27432946341),(2022,66974879),(2023,489323741118994167041690756),(2026,66942647),(2028,13012184418957),(2032,4385324640052536982),(2034,16383070516878),(2035,6836922120737924),(2036,19253272785428),(2037,31858448013),(2038,25411275405),(2040,22280833894933),(2042,15693453019789),(2043,4367839247170372770),(2046,38269123632),(2047,7982882241049),(2048,66972859),(2050,1894291770786889143430),(2051,34291162769),(2052,13353363518097),(2053,5639131018574353),(2054,3241023802454536),(2055,54366879),(2056,6058736368154),(2057,34290103967),(2058,19527755381273),(2059,19662099985433),(2060,13012452847765),(2061,3238958593222664),(2062,7047339143139972),(2064,38133316116),(2065,66974395),(2066,5921439235773062),(2067,17144231342281),(2068,3419217036325384),(2069,17144228196469),(2070,8847524772546700),(2071,4439684908055106198),(2072,13078217176217),(2073,24202299088921),(2074,19662106279450),(2075,10351428197436934),(2080,34291184366),(2081,6836922119429764),(2082,1792762621682012202116),(2085,16247378228876),(2086,17213353486002),(2087,3811453721503374023194),(2091,11839114910340),(2094,8597925937834525),(2096,1163827537165161588665478),(2097,19662099986966),(2100,1750639122602799633),(2101,4367909821669803170),(2103,4602343361617167522),(2105,34279888070),(2110,54367374),(2111,16383071587487),(2112,11841933744778),(2113,242182508035591543275916292),(2114,4474263800920601),(2115,17140193529028),(2118,66972862),(2119,20218434833935),(2120,38133316108),(2121,2001325298223685642),(2123,8597929985130549),(2125,19253279076884),(2126,31856872077),(2128,8213862748890262),(2129,28494066265),(2130,3419216088935441),(2134,6626779440683053),(2138,13078217174161),(2140,14038137640073),(2141,496791068624948602080260),(2142,25543392915),(2143,6626916073285685),(2144,13081841319566),(2145,185125),(2146,10316250283544616),(2147,4602061336608605346),(2148,3500750621911618697),(2149,6836920374337156),(2150,4602061611485199522),(2151,4277481785309874312),(2152,8986678219326612),(2153,4403268670215762066),(2154,8985096595531955),(2155,60935856),(2156,15147331832453),(2158,15966585308808),(2159,27417975433),(2160,8988400770710690),(2161,16310720352421),(2164,37722793996),(2165,8316453934667821),(2166,16860476166309),(2168,6626778619859495),(2171,7048439730082438),(2172,4185967232828887085),(2173,4185967233640484909),(2174,16310720090277),(2175,3970394376047501961),(2176,31326309001),(2178,17144229513944),(2179,31328406153),(2181,60661450),(2182,16860746704530),(2183,4085449005219357),(2186,10280714513697293),(2189,2003297547340237325),(2190,8775843361131652),(2199,17477333438480),(2202,4510227164203403930)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29380,get4 s29380 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29380 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5482060f384c22f68a76173853a53991ae4c08b4a2bc962248492a248aa06606684bd14ec11614e45cf3c387b9130c1164ac85ce46b930d0f3c1522fc81160f384c248b9ad61d344c342d81162fc815253992f20f38c0e14e9ad613086ee4b092c64bb929624f8b4a0c988a63a484ba4509f3a2be8b8a81a46ef0548bf253992f23d3930e4c092a22f68b4a30991427ce9ef248a44c36b594e61d88b520c787721bb8f4e4c3930212e893e4509f3a0da91ba08084c11bbc31e3d3930e4c0925a2f686ed1dcc31e2d492c24b1893e2f684ba4509f3a0da91ba08084c249386ef04186ed1d8c7621f892051d8dad63d387e248443cf0f3811629485cf3d392c50f3d4e64bc90b636d880a53992c23d08de64c043072d298c20da8f85081c1522fc811642d83ce22482061d8853a36d90b60c18e9a582887e17390e10c1cdb642d83061d347633cf876248b9ad6490476314e9ad64c387721d84a534aca0464c34207081922e811874d224cbf20458a5214ecf5a4aa43cf3d691f1054c1522fc43070f38761054d1062ad811653992ae48591ee00f8062013895e4aa889247f853a054842e03f83064ad82d267f48932f8919245590d24509f3a1f887f24a392467bc869e48b88e21c988924af4ab744181162ad91fe42d803e018921614e83064ad82d223b94e625892ae21c8a7e7104ab7441811642d95fa4ab8b4a29f92162ad92aa30991427ce87e24a39ef248b87261ee516f0a48a25454cbfe502510781187b9438cf5a48d4a5346b87bb3d68f3e4bb419b0b3819a4a243cf2f883a62a1820629487ba0f350bf2f89f512bdd04606b41170458f562bd5033107832e40c41170458bf140cc8d685a4fab107a169102c22210249630788961371c6ce06b4bf35cb93252bdd2de045972d066c8ee0b282d2438931d045c19a04592064b790b64878ab62fc88ee29f8dc657790322d9914649f88aa39b8af53e1d14212e4dc74b382d2577914622aa0412bdd92e2b54a4b87581ad1d3cf3e490419b04590b62bd8a4a47c8dc648d832e1d38199371d2de2a1889a0fe8bf353992c12bdca4a2dd811642d805a01391f24a591523ea923608e84262bd4aeb51fa0c5292d0b60458a492adcbde2fe9225292d2de57e92c22d28a7e29292362f7947e33387e24a54a4b0cb8f3e06649fb29c89f90fdc87e14f411742f8a4a3d6811642d88ee2a888f24838b760fd89ba3d093363a68f864a78aea2fc91fa57e92fe39a8a722e989fa4c6940a48982ca20f49fb2fc8a9a23f8b3e5ea910644689fa3c18ab50fdcf5a4c290be2928f5a489811648383b622190b637191fa08183f67ce90ca1fc92561a788e1371cb762a888f257e916e4a78f86371516f2fe803e23d8cce20f8f6a40682ca4a188aa479a1223d081a24cd98e63a6990942fcf5a045920e1c98dc73d09335292cf5a48f47270cb94e9045c11630887260c6832242f83b23d6929e3ea81da2db931a4bf8dc61f592851c9d0be45b8c7242d81160d4880e00f80623d6931a3d08b664cd8faa1c9929e2928e6e0c0886e4a182ce1b69c35292ce9a2d98bfa3ba83b230388ee45d8ad63b78ba62ff82ca350a0824c2a0424bf8db629c8a4a3ff516f1e690bf3d69225045cf5a48f8f5a42d8f424cd90be40683b63ba8352045930a45c916e4c651730d4853b23b803e0188b662ff853a45d41173a68c1e30389ba045931a2d9982210e516f5a0922512eca7612e51030e990f67f441db2d98ea207650e32d98e6e2b550b742d9311437cbfa20f50b73d692c9423c1b66c0504b1529d89411d97271b4fab3a88c220d181d9371cb3e8084dc32ef8bb22cd4c3b3708c3a3714f67041a0353d8cbe240c47bf1ef95265da47bf3d587bd22ec5e622e4e2336a8f65343cc8225b8311330c5427884c972cf96165454c937888edd323da463c19a4d315cdae3844c3f69784ee75f47a30c887a12dfc2fa4794af30cb841e5e74aef0cb979d2b3c8d25f54a3b7bf9a790facbf606e83a60fa9ee526fc87e3eb43f30e989be1bc83f10fec2062df8af20fe48bb1e0a1d921acfaa1a0481705f9ed11e6cd4e80a46fb34d9ac514ecace39b830110ec04e018834e07643cf0fb91422b98c2506bc43a0f3853a3a6a00206b81623799822424a11a39a887e3b88ef23d6927249d94ee24d83b61e68a3a7ce90ca1be88e11e6d27649c893657b88ba1fb93de21a871a578a1da1b69db27a0881613a87992b0c6c638541af0f3853a3a6a00206b95f528ed0be333940d265c38611f89a9262cb52583491f2ff8aed241cbfa5fd479b42d90aa1e648e72fd81ba0fa47c72a4a0d11e7c0fa80d477f2f8a0191dccbf646146ff86a8647220904915cd356438a02910ec3ce14e843a14fcde606a453b14e816109bc0fe09b9a7914ecf5a3d09629145ce5a37244bf4e3a13512ecbda309443b0f387ea1f781623d68f42578962a57b88d660b94ee3da95f5105c95e24995b50f3c1623d68f5658941af3d68161021c81e1d18719) (ReplayFast.packedGroup 6 0x62e80721b7801614d98b901cc01662e995201c853600587b262e407300598ba01c993a32c86e2647407360d801662e85367d9992a2ac80f25e380722a78b122bf8d0625b89aa587810e0d481125f380aa1768492650872a1d2829a64641132a7961e2ee8b9e06881122899721044c1be52e410f2c48afe03c8d0626a978e64a896e2ee8a9e2e7811261b82925f3993228989ea5c840f300598ba03c977a1d9991d03cc01662e8093179991d022d92a01dca2e3f54017005810e60d401761b808a024993a32280760e380161538296057895e03c98ea13a8cd6862846103cc0760a5838e153815e0248b122bf8b16028c0a2267401701d838e0a0980a0059952022809264e846e114991203c84fe025828a118902a4e082e663a852a17242e73359b250a0c016654808a024993a01d846e11482820ba986e0e3831264484fe118903e44d80f202591ba80e844625782e663a431301d838e114846e0a080d2024993a164854e05791fa25797ce192863a65298ea13aa2350bac0760059952034808a2a780a2409895e1ef809264e8c8a64484fe118903e154913663a98563e642830a0827203cc60e3ce8615005c07600580f209f986d04ac0a265d40f3005846e164808a024993a322873a11c903a43a80f204a992a0c4896664c412b01d846e2f08bba2a88aaa028855263a844603681d27e740f3005812a01d401711b8592022809264e8c8a1ce847240f9136005992a0ba80f263a4553024993a33584ea01d80a240f913640a938211b84522a79b26602855224c895e0b945533178cba46e861503cc09264e8cd613a80f10bac076028852a03685b205342e732284ea3fe401711b8592022809264e8c8a1ce847240e90ea40d8fde40a938201d84522a98a9e2aa8ab27f8831212b895e0ba84de153852a63a8cd66c9980a154a03a02597ce06e82e600582b281b991a1e4871e1d1860d154c07614a854e0248452230986d0bac9da2a782ea12b409301d846e1648a9e155a20e64a80923288552043983664786ee6548ab212b873a11c903a43a8fe27f88312276895e0bac15e20e83520ba81ba85c97cd1bbc76e1bb410f0438075154c0761548a9e883992a61b845211b807628898365f3823e02485920a5827e64c8616183980a27a8f3a05a99520719f727f84a232a78aaa0e198e1154d1d601d412b0a5986d043c99264740772ee8b122e78afe5e3810e64c8c46602825233680763298cae6508a2264a89a2279896a4ef4077043978e01d84e663a8cee111902e6448e0237f812901dccda64c978e311980a09480c62c48bba298902e644810e1548076118936a4dc903a29f9811336c46e40b86ce6444c475e3902e644863a63a84e601d846240a9382311410f64e9932043978e01d8502118903e44d902e644846e09782525f3980a17e9942336904d043d78e01d8502118903a3e7902e644993225c810e03180ca602904f18e98e940bd78e01d846e16484fa118902e41e97fe64c4ffb3358d153e6c66e652446311b859269884623278c8a1ca99521bb9939311c64a18e994a3e698e92c5caa22aa844603680662f08bba4d9814e0a0819d264ca9e2aa876a26447bf438986d11bcc4611b904e3908afe2c5857e3b78e023fe457f1ef857d413c46e3118bbe2c58f2637e8ffb3c1994101ec96e01e4f3b1db8f39311d952311991d1bbcaa62a7904d16cc38e61b446f644991e11b99521db8f3a1bb994111bd91206b85ae16c97ce650846e13f84e213e993a63a978e1118cee14c91ba47f8baf1ed868111bc46e1ca873a029983511bcbae327991e11b902a3fe887a1d1876a64698366d690b547fcaa62a88ca68354baf2a78092020992a2eb97cd47ec0962c48afe267815947cc97264c51ef18581ad029c0a65fb51d70a2986d46ec0962a88aaa05f98f5414c41e0a84fc74148fc608351b379c9b3616a9e353ceccb644e47bf3ae8f3a1ef51873d6954515fc8a215f971d45ccf5a5ce4f232ca8f2229751575d391073d596f1211d6f63d496f1210c84621050f71fa87de1c64f1b2cc8f1901ec07a6d7400301e80012f6ca9257a4b5f2d7a1351f1cbda1f143fb2a083f92aecb462ae50e30a59a7d434c5ae6e5490f328890d1d8c59e1d850b71cd95bd021c7aa021506b03d9069326cb464e143133268311416c09e6ba4cc30278cc13eac5ea53845db18185d93e1cbfe4754ec356081152fcc1167684aeb3b095e52adc2826594a530789925225cb527f445d322585d1243c09224348c30e38559224cbe22ba480b025a0ad1dcd41e0b4948d188d8da18881ad1d8c17253d474f2ff99b91bbc5b206b45cf1128032016818e0ef453b5228f3e52344c337c832e2358236416841a2ca9fc90f3cb2a45941532fb82d243d9a19045c1520f3811512fcb3280943cf3d592dd081c32e3ea419b5d7a181054c1163ae972d045c15204592ba0669336230815204592ba2fc819a4eb9335066c1523d092dd042c8a63a4810a7b841532fc90b6)) (q (ReplayFast.packedGroup 6 0x524871a3ef482701894851b4c6d201894ad1b4c0623d494b117fccae32a917516cc036055454f2f89191018c0621538f5a3d5901659b454f0188f5a5408f5a3be8062608854e16c948a3d58f5a3be8ef21c68ee22fe96367bc901a7ce8dbe43292864a0966e3798b76511893639088e23c2868e25f45b3608806216c8f5a58d45b33be80622e98ee260885b221b8ef23c38f5a3d5948a50692864a0966e4058de624d8bfa0c88422540879a7499d2e333883e59a87f6334901a0b28b6613786d236f888a46345b33d6963d153d15e58b94f90a6cf5a59b406316c8e9a8468efa21b806217f85b2153829a10b46d331f8d5a3448b2636e429b3c78efa21b806217f85b2153829a1fd8d461b48e15128c0ce662429b0a68efa21b806217f85b215384a22348421128c4a2108429b3be886e01885fe16c854e3bc871a7c087221ea87ae43d804600d9c3a0a68f5a50182ce51e454f15383823be8ef23c787e21c687a23a68eba2ef8ba63078f0e0e387f22848ed200886de230894e75f9a5e7739dc633784f603284b642290564318825253c72e7129c067119a1233484f60328839230de866a69e8277d8cd213d80ca76c883b32290891e8cb763a68ef23bd8bbe3078ede0dd94ea029454f3bc8efa0e09c3a1e89ea21cd854e79f47a33a68ef23be8bbe30787e20dd8a123b2871a06a9e7e33c872e76e844233191e116cc5fe16c87a23d68f560188efa21b883a70e94ce0b3945920ecefa1e887fe17f84223bc872212847bf410a1991e8c5fe1e887be10847a317f85b33d58f5a1e88ef22e985b25d847bf23487fd1e8cf5a3d585fe3be886e2ab8e5239e87a253382de0e09c4d1e8caae0c29c4e0b793f10c5e0420c5884d17fc5fe1e88bce4df87fe235a0611e8cf563be886e01885fe4618f5a3d59d1a1e88f6a23396a51e8cefa5b346473d6864517fc0623be886e17f87a21ef9d1a3d6946e3da88ce52547bf3be87bd1e8cefa018886e20e45ff0188efa21b883a3be886e0188f5a3a68ef274688c21e88ce62418f6a17f87e2482920e51489362d99d261f787b650189331809c9917fcef23be871a5a894262da87f217f956d230cf5a3bc8efa547890650b87e22dd87f21c685fe55e42e70b99e0d1e8c0623be886e1e8883b2359d191e8c0623be886e3bc883a1e88f5a1c89d061b69822543483b3bc8efa3d693fa2dd87f21f894de1c685fd1efcf5a52747a30b39bc9018c062379887e5f544a32f383461068eb212846ef3d68f565d846473d594cd0fdcb6a62440630fd8efa21b8ef21c6887e1bb86463d68f565a9403f018803e23b830250246ef1bb8efa1e88f5a54747a33be8f5a4058f565b346ef2238efa2218f5a59f46e33bc8efa15346df3638cc639d40a73b4a1423db844202945ff1378e9a2ef9d1a3c79d2e17f9ce618d9c9a1809d263b4854684b861302c9b91180cd0613d84ea3b79a3a3309c6d17fc4de3078f0e1a485fe7268666193850a6dc9cc233b817201d9d2517fc4ee13c84e268e9d264129c6d16cc3960e09891154c3960e087e2624454f1f88719151dd066f2873674c44a31f2866e5f54473183846f85681ad118ccbe86744371848d9a06b438b5838ae21e843130b59c390bada8a13d9e6d0b9c50275f429b780829a4389aa613984f676e80927a6429b7809e6213884f213b9dba7a6904a6a9428322fa089073c38e057411317781ad043c44a2a98aa235d9fed03cc4f20b940a732c8c75022c86205840773588c0633490724318db901ccbbe60c401718081ad000c01662e991e00080721d9904901cc01662e8002027991e01c99122ee8aa62a78aaa2e7993a01d992a02297ce3309952264876615098365f88ab26508a3227d95ae59984f21cd98ea64687ae1c7408b00598ba647876600598ba000991e1509fb101dc01662e991e332807617f9fe901dca9e00598ba3f5991e2ee8b9e28b86021d99611000d91e01c991200598ba2ee8a9e2e7978e01d8352043993a03c850602986025f39942096808a27d8001043c01662e991e1d9978e01c99122ee8a9e2e78cb21bb854602499527ec95d636397f200b97ce180992a28c983665089f62ac95ae59984ee1cd98ea64687ae312407700598ba64787665e380726448bba2a78b9e01d8cb21bb854602499527ec95d636397f201a97ce164860264a8a3260d825a65089f62ac944e7f8966643b82ce3ee81cd01dc01662e991e5e38072644993a14180a65f380f216486026508c7e01d992a25b838a27d90ea462917a2538d1501dc01662e8bba2a78b9e01d40f364e80a600598ba64787665e38b122bf961264a89aa25b810e3ce97ea65480f260d410f64a97ce01c99122ee8b9e6508a3216d89ed03cd78e00598ba6478766584992a25b807264485062a78ab234395a643685124e0843663a40a701c99125e3850600598ba647876602a85fe47c9fb202984a26039612144983631e995264a98ea3438cd66698d15024c5466e4407300598ba0248016) (ReplayFast.packedGroup 6 0x1b4840e0ec8bfa0188ef23bd8bbe2e98c1e0298d3e1f8871a5a5929640583f65a4899231d83da37087f2284836e151837a85f43db5428e9a3b88cf22548cea25281aa5a38ede5a2887e3908b4a29f83fa309939a451999636f9f55029c31a0d7803e3be886e10383da2358bbe3078b760cb87263be8ef21e4871a1b68eba3bd8bce2e9a06206a841a19b9df61fc83820e387a20299a9a0de9e8203284f676c8cd620e43db1038efa1e4886e0c686da00f835e0188f6a3be8ef21c68b763a68ef62ef8ba6307923248d87f251189365369e822228dd606a894e76c837b1e286dd0c6c06200f835e3a68efa21b86d22ef8c1e594831a0de96320f6887e23594fe10983260fc82ca2848efa3bc871a49e927e2dd8ba61fc893651186c655580221b7838e45f42e70b99a750f6c53e0d7437b0d787e200f431b0c687e258c431b1e48efa3bc871a49e927e2dd8e9a2e987f224d94465559d261809c9a0088dc20db837a1b79a3a1409c6d00fc0620f6803e58c94163be886e1b485520c2964e0b48319154c03e01883da58c927a49f835e3a68efa21b8ef22e98b66264893637281aa2b387de1ed84225559c9a1809d2500fc3da0d78efa21b86d210383b20188ef200f942250e83f615494362d988c248092063a689363729d2606a87de1ed89324ff4553018803e50e835e3a686d210383b22e983f626494350fdcb3a808403f0f6835e3a68efa21b86d210383b20188ba60b391a200f900631b9772264830a5a4831b2309bc900fc0621b4840e3be886e0f682ce0fd8ba60ec835e00f8e9a0c6969623083b24688ffe7ce8ef23bd8c760b38bfa3be8bce2f18ee2621988a6f2937e2e5872254d89060c783ee21f8dca1349d2e1f28a4644596fd0c6c6d210383b2468900631b97723fc80623be886e0f682ce0fd8ef23bd8ba60d7803e31d8bbe3078f621548b66163901617f82ce6f287de7ca877e22597f20c680f65369c6e850845e1409ca917fc896542458f0d78b6610386d201883da3a68bbe30784227ca831a2cd8cf225289522b3968e29f9689154c30a5a49bca3728ace108403f4b7803e2d4a0224b343f7113844a4a4997a7059bca70d881210888d270e43db10383da1b68efa3bc87921c6835e3a6886e741909210843db3be8ef21e4871a0d78e9a1b4840e0ec8bfa0188ee22e9941649f927a0c896520f6964e2d985fe51189363728e4206a87f621f83f622a90b236f83de2068f0a36285aa38286ca05843f70d780621038e9a4068cce42494fd0f6cd4e42f435f1b480620fd835e25f82ce50e8f5250f435f01886d210389960f68b622c183f62f1897e0d7971650f96e63d88a7e83997010f6c3f601886d210389960ec8bfa3bc8ba662482ca0f690063fc897e0d7971650f898a60896990d7c6d22fe840e0ec83da4018ff24268efa21b80622f38e4a3d4943a0d7985a2d7831a54d87425a5937e2348ace106845210b866209d828616343f701886d210389963bc8efa2e983f62da872215449973c5897e1f699d22ce8b425c547db5c286e33d4970d154cba63be8ef2018840e21b899625f86e239091761548e4284b87da36346e301886d21038efa21b8a225c58c0a2fe83b22e98ef20fd82ca0f690124778ffe3b889963c289ee2b186e26219d1e2e589e262796f5288cbfa0ec8ba63bc83f60b283da25f90124778ffe3b88efa2658e4a3d48f0a27b8ac615483b23b898866229d1e2e589e2627910527bcef22e9855274c49971c689963c58e7a7a289ee3d496521b6969527bd6561b69699265c71a0fd897e26586da0e09d05265d6963d4969925fd6563d496511b8cba63bc8551103c0623be840e5b08f525af440f0188efa5af80623be92aa3bc92a624d8e9a58e886e1b48bfa3bd8bc63b88bbe2e98c1e27b96ba2d985fe3b78c7628889960b282ce502942a23e87f21b895761b7a17e284838e25f8cfe25496ae5ad909610349972f18efa01892aa3bc92a624d8ba63b886d258e89ee5ae8b663bd8e9a17f8c762888ede3908dca21b8bfa2a896b2265939e2bf8b1e45195de309942a2d296ae25f9d212bfcd8a365990e38249973be96b23a68ede06e83d222a9146577854e50a96ae252897e2659bc92a8cbc63be80624aa8ef24a989362e98ee21b4963a27b96ba2d98ef63a685fe31d8a223728ede21b8bc62e99d227108e160e08ac645b842d288e2165ad8a7e29d96ae5ac894a4db49ef2fe8e520b79dde2f5912e31b901247683d23c281a236289f228b96b1264cb6617f497f3a68bbe307894a28445ff17f8e663b746d301886d2209d4b23d494ad1b4c0625218efa52686d24fa921e486886e3bc8ef62ef8ba63078e9a2dd882651d86e224d94461f894921b69e823798f322228c4e3a0894e76ca1b2788494f13a84fe77d8636795488b31d850a3319df613a9db1209c0621b487f24fa46d301886d23be8826526888a5248f6a4059465222c35222288c32f38422234839d222c0622098efa3bc886e608949a))) (q (q (ReplayFast.packedGroup 6 0x3908fee1fa9dee3b788aa3c68d3235686f21af98c65f0844e1c28859356cf5a4f94c2b3d08c220f588be08886c62258afa39087d62de9ffe305cf5a5aa4b7b3d6945d2becb322c68b0e1fa9dee3b78f1a34c86761a1844a2169f321c84acf58a86925734a3f1f896a926dc7d65aa477359c954a30a96a91bccc0606b455308d8d050fdc2de1dc439f232839d0f5c3c222f82b507fc1fe00f94f207f83d60fd81fe00f9f990fdd1860e9829a30a83f65a941ff07f87d2154458f0e99ef21bc98d1154cf5a0f596a616395467bc901a22a8bee60b96ce33c888e1548eea1e2855e55183a63058a9a2fb8f8a26d88aa1af8a3e5d3979220e93e25d5822a6004a3f0688dae185876618645533d6858e0f5982e15496a655183d62fb83a606b9ef240688aa63493e2637974e0f78c165b38a9a21c8eea3e2878a37986c63e5859a79d975628f9e6928bd9225f0497724f8a7225d458f60b81fe0f58bee40c84c223581163798f5a4249f9a34393224f888d23ab976e2f3a06216386be28b87e6122869e645838e6a3458f3d696ce0ec858e06b4a2f1f995c9234d6a622096cd231cf5a4f843fb00f94f107fc3d623181fe0f58afa28b41ff07f83d623483fa23148d33ac88d20d18f2a2f3937e365841907fc3d623181fe0f58ace2bedfaa3d696ce5a095452b3c1fe28bc3d63d68dda5a941ff0f581fe231cf5a51641ff0f581fe23188d228b41ff0f58c1e2ab83fa3ac83462b381fe5e1993e04e8dd62ef8bce478842e1068b7a09f8d363868cba26943fb0f583fa28bcf5a5b385725a943fb0f58aae0fea02635684be28b8b0a2ca8e8a378842e09f8f5a7b782d22a696a65d5832284d8c323fa88fa2be89a224f9739376d7365514b7b2de984d30ccbee6868c322ae4d9b07f87fd365c28610b4d5f6f29d1e2ac9d31356c8c67c14d0f3cc8f2e2cc9f2d28be0262318b3249a43d728b83d52b0c0460caa0c10f5c5fe1f58d0e2b08e9a81187ea0f5a11a21f8f5a50994064219ef10f5cb460b4831e5a097367f483d659f4ac33438e9a39a8ec23bc8e9a846887e3eb8f5a379920a4cf89362b04d0f3a690168468f5a34393f917dc5f606b4d5337c81163724d4f478a08134fc55e19e46b71ad81ad345cb6e3b749e325c89e1054c31e0e98151343e002233951e15c950d1f6cd5e7d190d51bbc6ee1f64d070cb91c133cc3b20f749cb27296a1339c4e277049cf2738d85336ce223844ccb36a8d363864cab80591be68f4c7f0ec98dd1b8d8d206b435f0d78ded0c6cd8a0c6458f1a6858d09ec27a40886e228bce9a39a87ee00f4a2736b89628838e190f2c3b2634427b0f28bba0ec8be220390226088de627286e206a9016820887e1088c7e2e98ee22f18cce1e2901a15788aa0f781a228b8a2636b887206b987e166827931fcf5a54c4bcb16d8615272cf5a5a4458700fa0810f2cc7e2f2421307589ca0f2821216144333678431320cdae29486ce25881e220898b531fc6e28119021294c9623638a5129bca6e0454c6336b8e09317c2220a78c47075a009309c86215d914d301c1b60f446e33d686e12f2cf5a5ae4bc306d86966cd4bbb2ee96ed12fc4be65a426f2a0826d2eecf5a5d2490f5e6890d29acdda29a4b9f02a9b912e5d4865059646594964259382d21df4b5f3d0967282e97652d2cf425344b4322f8dea2f2417705d8f423d695cd2c7cdf61854aff2c58b124478afd2c5d4423cf94392c4d0225c24aff14e96325059ffe5934ac72b192ea3cf92d52b1cf423d6932d230c8c21388aa31399a89298ddd279e85ae6d5498b2629dc1291c73a7974a2325b89e127bc02e01081f9278c0ca335a175265cc823af84a1225c8f6225451b1468cee64549932228679262de461659e6925fdc6e7308596739494f23c88f62978115167c59e06b494b3778d2638547bf06187bd24ccb0662b48e72228e11230dde61659de9225c8f22988115222cdea045885920ecc0e60745b70a78662384459f46c859e16d859a6d345b7793859f16d859e6cc43bf82183bd1efc09607e47a38508d5100dc05200d81e91e7d8de7c884b91e2c3b663f8ccd1dfc8fe2a289d11c9cc4e318a1991c8c70a38f43ef2ff8b6645d43d72f883a63fa8fee3fc9f3a22a914a0fb83d60928c251c6c8e67b8460318094de3d694d9180c6021c695ca3d595911c6c6021b4cf523d69595180c60255b8f5a55a460318086d21b7d47a3d694751b4cbfa1b4957a564883e0b28f425738e9a39a87ee2e994065a086de57046d31b48f3e0c9889a0fc82ca3d6959a3a68e6a1fb8ba64ff8fae56386df2d99339180c60255895563d385fe55946031808f6a55e86d33d69575180c72a55b956a3d3957217fc03e418458f7fe98d1154cf8e544888254845472db8e9a813453f73c9a3e0969b0d127cb6e1fd876e3b7440f2d98b350fed4568518b3a2d194590f6dabe3c19ab50d7cef23bd87bd0c6c1a212740a70688d8a18540630b3879d00fc31a0d7803e2dd8e9a3be886e) (ReplayFast.packedGroup 6 0x3b79dee4638ad63508b9a2e88d8e24b8a12185802e2568df65f146db122838e15d8a9e1b68e5a3b489924dd802228446db15d8b663b79dee2b5840a3638b1d122cb663998d323b7444f3619d862e8954e463441f22288690f2c08e0f281d9102c57628b435b01284220f28f5a3d083a659c945e0b38bfa468a0363ff80f67ce994e0d643cb3d6804a01743af29c89810d9d672241945d084c7d6084434f39b8b664798d822b542131fb8f5a02381da012805e1c29ef27ce90ca6058e6e1fa88e240790aa3fc901a22a83260e984222d98bfa3d0883e0f7821251795ce2b382ca068918e2e986f22368eb61d99c7213884fa3428365017cf42552404b17f8ec23a68c1e2d98a9e39b87d61fa8ede1519dee1fb8d3210883aa012803a017815a0d397ae2fc43ab4788e690dfcd526a541db02981da3d68f4217f9765076c08e02987d63d681da27295424c696ca4c58f422239ef22fe8eea1e297664069f3a1578e9a22a90ca39a8cf23bc81a224d88e21a3859a06b8e163758dca38883171228615076e04604fcf42232408f3d08f5a023813e40581da0ea8a3e5b48eea2fe83b24f9932e4cd8b661e488820df96721b699ee0c590ba42c82ca40390ce5e483ca238975258a869e3e18dae46595ce3968d4677c43ab023813e4058bfa5b483b207693e651783aa5aa87d659c80622be43ab5b48792220837e2af96710dfcbfa2b997521fa81ba573869e113426b4e2975104fc0a64058f5a5d9408f076808e46b840a46b842e3dc870903aca9e3e18bfe7cc8755023c0a60768f5a03a91ae107813e1b882024f981ba4cc932a2fd85525d68a7a26e837e1fc95ce1a7826a41f8fd225088aa44297920f48a0227f83ae0ea8d92023a1051b8cd0604fc79210b97a210b91ae4cb93362d983d608d822e2cb8b327f386e2350891a3b789aa39b813e1fd46e34f9975a29e945e276973e03f8ca90dfca7a24f907e0d2c69e1fc95cd03acf5a03a426f0bb82f682140eb46b87921078b662a783c230893364cb97524f98f862ff891e0d2826e0cb8b7e1fc8b360088d0608080ea2fc8e5a0de91ae30883c22a793364cb8f862ff834a1fc95ce2d9832e2cd891e5d68aee0df86e20e0848d1b8c93a5d68bfa5cf895a2b78d223f38fd20e3836a22a917e29386be2e386e109bc41e46b93e610b945e0c897a208091ae51783c24cd932e5d4891e5d68bfe2d988be0f5822e2cb9fce248a1b249b890e2b8826e5cf4ae335089ad243c8de1a6869e74d890e71c434b3a7935e7cc83490dfca825cf8d4212389120df89a5216cdae383458b2468ad5107d1ae232440b1f88709084cbaa0e89945076cf42405821202988ca3d6858a2fe97525b481da10787ee21b96721f8870a1b6840a74183ba1c541db5b48b7a21696726b38ffe40190a63fc8ae207696a92bec7de5734ae32208389216cb7a1f58e6e1c287ea0c8932e4cd8b6608886c62b88d423868e163b791c63a588592b8d5ce5cf8ae22d681060b283664638ad63fd8ba223e90fe25ea0fa5d6458b3d696222bc8afa4cb933608888be1b183d62cc87f62d98d463b78e5a399885a7c386821628e092bece6e1fb8f5a2be4b1b2a299ad2bed336308822222f86c62be83d5232d0225d941db0d18c220768ea22d982221b188ca0e79ef664f8baa8698e5a399885a245ced238547732458ad5084c0a627690161dc8f5a0848ae64cd932e59c8b1a8048b792c6d6d22fe83b20b3a03603d89b65cf8ae22d69daa1f796a92b9d1e639b8b7e1fa82ca2b28b7a3d68ae35b495ce5cf83b22fe8f65084cb660844abf1b682ce0c549b735098bd084cbfe088821222f86c6225926a7bd834222d806649b8c5d22dc44611286751dcc27a5d945bb36b81ad07fcc0e82740a707f88a23d085ba02981fe1dc47cb3678a291dcc7e21fb8f5a1dc47433a78e9638845bb07f85ba3d08b791bcc86215da26a63b45bb02981fe3d08b460b48bee4408f5a552444f5aa96d2220844d115c88a23da0fe045428716e9b01029c28607f80a622d8f5a3d08bee59c96d20b78e52674915a2b98ae23ff90a67ba8a3d029c2861f887ca0a181fe22d8f423d6832e30893e62bb8d0608c87f259c82de2dd8aae573869e0298b3e5cf8d42573838e0e084561af9a0a60f9c2e13d94026ff4457573967221e962a7119c222d79a12115863a87684f66f940a739482de2fba0222af8b9244b8c6e428901247687421bc83d23c284521af857602948b71fb82851f2caf20a1473f3d08f5a5d446d73d08f5a5cf444f0ec91a90fddeb677084ea782428707f82860fd8f423d6945e59c96d22d18fa10fdc1fe0a18f420fd8f5a26d43f73d08b7a15c8f5a5b4428707f844e2c68f420fd8bee2de8b461c28f5a3a8834622d9ad23dc967210b8e525dca0220a1873e31b8b921b591da1f28f0a19b98492c6c44e07f8f422de83223d68c4259c444f07f87d6113870b3d08c15113c8be30a819a08d83d63088f420458b322c68b0e2de82d27ff9356)) (q (ReplayFast.packedGroup 6 0x26acf5a4e5499b3d6933d263d3423cf933d260c8d223f8b1124dc9367aa49572348b124f089435bf893f3cf970524ddba25e59e05091db420919ba1248d0823d68269246c44239797f9243d35e31d8ede2a99181241ccc23b7484330896751d4c7ba4cd8f421d4483f210883d231db4a13c9b2d095c2660969b45083c20e6ab825667d486b75f9b8a771899677445cb02785c90dec7760de473f1cf88c51b4c86a1b4959123dc0aa02e8a31233c8ce5f548f32c18b0a340a0dd238c7ee05748d32e196e1228c8a2232cf5a2d248c75be8f3e5bc48a77869e062ac9c05186d9e66ad89f66aa42636798262006424f09399e609199f5167c61a167424f093825a6b643330969ab9055c1560578b760cc48a352b8f3e52d488f14184ee78348833a98f2521acf563d695c9216d9aa6648ab261148433d588c520fd3b63d493b11baccee3b686e91d8da826ad876267d47571d58621202c28a71b47871e19a5e1419dc51e1c4fe13e9ab11d6cc3e13e84e269d47570a29ce5083c2660939ba5031c0c6094820d1d3ca1e2839fd621087220fa86851c8cca611280da14c86520259fd60728ae9053c0da14c8156053898e26683362cd8eaa239470b0e1a1ed1bfc38e10b416b32f85ee4c140f305a80f20338fc51bcccba36046eb3b385091b6d8165c688a65a546ab2358de6343469b02597d917cd33e0409449173c5ce5f9401f0079d29163db0216b9c6d0a1dd2a0a19c6d0f9c2ba0f945830028581161c59200281f66d5858306d81be4e9457b7739b521689e5115dc57a1a0870619d456b4ee80fa56643bb06891210cec33a0ee82b5145da8a79a896a799414705189ad12dc6be31844af6a282426e742830f08281123cd62032c0ca115ccde12d995a36e443f36b8a260788bc910ec5f206b44172538955101c2362d0431f23c831d012c75a01243fb3bf87210fac27220243cb17b98750ebcbee2ae43ab32290d10e2c9da105434b253905d0bfc48e1e18ac90bec45e26442f31af97c10acc03a0d7400b3d580090a6c8d60d742132358de6868821234340a70bf874d017c6be623401378c864266d400b004857e0be834a0048f5a5b38eea2fe83b200280a65d88b6a0ac829a0e296a623482f255183ea1639ee61e2974e589901a157919636b86be22a805e0688cf10bcc0123d682f10e2c29a1f480090a6c34a0048f5a5b3966e0fe96a63da829a23595450bec01215f834a0048f5a5b38eea029976200282fa59b8bfa0b2915a3ff90ae0fe834a0048f5a5b396a623499ed0a6c86e1bf82990acc01200282b20ea857d0acc0125a9801200280a65d8834a5b393e20e295467bc901a36f90b222a88862da83522fe8eea4378f6a848884e1e282ca0ac807e05b86ea0b88fda3f98fde7e184063ec83ae5d38c7e15a94f630b8e563c243af27691960718e4288743ab53c87d200f438b4c8932680443673738582273435b26e83ad0d2c0120d28f0e15f434b3d6801260b9769002c00a00488a103ace923bb90a642b90021e9881a03a8c110c7cc5a31c8455002cf5a6088012516834a551831e5a9888e7bc901e7ce8ff243288e21a3800a4f8869a0fa9a7a1a796265d3973a5728de6216400b00496a60d295467bc9f3a432888e23880120d295461088de660b96ce004945a5a9888e7bc901e42a8ff20e2966e08f901a22a8eea848878a1669626201816e16684de11d86aa849800a721431736a83150d2c0120bcd3224c980a61bb88d63799f9a8688d0e00f82130bf82f282141db23c88f629b40eb129855e661408f07280e9017c61a1e08615012c81e4584013023804a0048f5a1f5805e17f826a1f887de2fe83a63d096725178062573405f1f5805d004c04a02380a60048f5a08481da17f98161c2826a0e98f420d2843d09acf424f942133d6805f17f805d076c1da09a8f5a0d6870a4a682110d6c3a62239ef240688aa0d682123d08365084cb663078e9a16199d610e82110d6d20a468928109ac1da3d68b66017923a48f8e9a16199d6084c48a14541db0d681d9004c08e01280a61fb8f42084835a3d6801251796aa60593e62fe83ea09a8779004ce6e2d980123a6854610e848a77b83aa47d920a4a692fa0c78a3a7bc435b12b8f5a5a894522fe888e0c99ef20fa858e4079f3a2ee81ae3fc90ca36b9a7a23897321a38fb5084c1da3d68e6e2d9805e48e923e3a6848a77b83a9076cf5a550404b02381da084804a1f88359012cf4202381da084835a15d83ca1b687f21b1804a3b38f5a0e998165aa93364cb843e2b386e31d08e191b6cf420128f5a1b183a62d996aa4cb9ef22fe901a20f88aa12282ca0f781a21b68ede39686f11b6c6c62d98ed22b599ca88082a915dcf4202381da084835a0f28f5a01286c60e98b6660596aa4cd96724cb843e7bc8f6a2fe901a5b4883e22a82ca0f787f20688ace15d8e961d0988e3638ad63998ec677c457715d95ce4cb86c612286da32086e23968ed21bcc88a38546e312286c62d98a9e) (ReplayFast.packedGroup 6 0x1828638640070018d460a582ad0c7c35e15f42eb2899e690abce120a1c6c2001424367985aa6a040d70a49d29004c0126d182426e9401309782526b640070048e1a00180d63798175035c012001831e2808262002924e159817502ecece3b6868a2618155013c2ea13c84ee6ac400701380120019e120a180ba33085c502ec62275f828a439404f004800677a9e120a19a761d6888e17a801216d8cb20048a0202a8b9e788874a0d240070048e1a02e82ae330809e0048a0232c8c3641297f2001874a0f68d423b68ece1fb815a01380d603794461038b36883885a04f43db0ab80ba412874a32c8cc20048a020d2c13a15f998238442af004828602e82ae138880a18842af79c8756330834902ec2860048036106826200282ae13c84ee6ac83da788877602e80aa5758a5218688450abc26279c9a8a13d9e6e0d2800a788877602e80aa5758a5279982ae6cd4287161828669d86fe7264287004858677a9e120a1888e16f85eb3b485c73c19e1916fccb20048a0215f813a0a6842672645870a180120c7841a386904a35088e1106c41a13c84ee6ac8ed20f6441b79c9a8a13d9e6e3b4834b3c19e790c7c0123848297379857d0a1c0120a19dea75f875a1bf90e50a1c01200d828600d86fe71b428713886fe73940371d68aa2767401f2e9a059004c01200780360a185be1b182950abc9f6211429706b862a18b863234381aa109883e42386450a1c01e11282861b480361b7800a4938d7a18c8e050a1c6c6007863200780360a1801228a8ec21128e0632b862a0d7428700d801e004828620f8646002884606e82962799b2e8808b490a1c44a18c834900dc01e004828616f9f6600d42871b1801205d88a200290820ab801e0c786be0a1431f2eaa0950abc8a21cf81ba6cb8b4a37f8e06279a2020a5cb867e082961399dca27c9b210a5dab627c99e50a1c1ae18a862e0a1842e109806f0cb8419007c012007861e1b39f6628a81ae2c7823e11080363b082ae35e8a22321834a0a5806d0abca2a191800a279884500dca2a279873d007c6be00481ae00d801e05d8de62358b8d007c012187844206b80360c7801e190864a0ab809e5f6a0860e3a1790abc61e11081ae00d831e7d98aea2c782ae0a68cb238142af15f88a2002908206d9b4e67982ae0408a2235086d5007c1ae00d861e1aa85c64c1977a331801e22885821618f066d345c706b80361aa88a2002908206d99e66b682526d140371099865004c6c60048186171863284081ea02580360b9849318a8b8d00dc012171818607d81ea02580ae57fa10218c862a29b8b8e15f88a22e48b8635091520028ed21b5813e4208be62a58f125c6401300485ea06b8b1200485ea02a89b258681f6124801f06b80361aa842600740377d9857e0fb87ee1ec813e10b8d5d004c036004478f00e81ed0acc2e61bf8b41004c01237f86be37981ae28e8ae205d8ade02581ea411838e1e340370a486ce2bd40131af86c669c8e06004894e350856606b8afa00d88a205d86d600290820408a962a08b3e4b596fe025880210540131af81ae1b181f62538afa15f80122348d36303a0ae19082b1303c6aa1099045004c0122f2ce862caa1192eec63e18d81a90a3c28e02596052e1cb866ab4b937859dce1399ab92e3c17606a86d1234c83e2348a962a08a123d596fd234cb8e5b68a865b846d71b588d12e3cf5645c4b8777084e678247a315f8c1e1e845a777385a67944b7f6ab99e609299f52dedf4a6e24abf2af9ab9288dec279285aa6d249e325a9eaa25c9aa9209cf5e5d1406f01b9ea67aa9b427819aaa29e89e101bc9a620981763788b7a7ad801a7829b46321806e2884b7b25a959d209c9a62098b7a5b58f5a5c942970a598652dec96a2de9eb525ac96625a9ab12dec01a13d9e09293ca4e2d2824a2d7dbaa13a9b892d2db2213a9b492aedada6e39baa2ae9b89278c06e2784ae32b89ec12d1deb677085026ab4b4371b9c9a13a9d252cfda5e6ad85a66a04b130a4801d2beca3e7ae4a4b78f9dba1699e9d209ca7a2be882678449e72799eba2929b4d04fc13e2c44b1f7ab9b4216a9e412beca7a18684f67b089f66d24aeb7799e126cb919e7814ae72dd87f52aeccd63228d12861a2290b9caba0b9472723386361c984d928eca3a7844ae377185a67924abb2ae8adf13a84f66974acf6e285a66e64abf6a09f4a67d45f317c898e0418b864f145f304080fa2e185f12aeddc66ac84e6783440f2a7840d29edeaa6aa84f6781498326088fe04f4a6f60b8d7e3cb4a4b27a9ead187c61e2924a4f6cb824a6e349e760e89f22799b4128fde461699dc128edd7e1699de5098c2623844a331089ce5128db9e1289de928be1e266244af12b9b35289c2526e74a135c08f5a5d543935c98f525ca43730e483722cd4a03110844a10d45b716d859d27fc04200c8159209c9f66cb426337988a1095c25609846471918825273c9ce13884f277149cf75f84fe78349cb5a596524de9709)))) (q (q (q (ReplayFast.packedGroup 6 0x1a88d761128ca6253935e348810e3508d4636c874e09a812e0478b760a1805206384160a8895a0dc42871129a926708ac109ad2f609f842227f82865f9415735086d6329894e4d78d4605580960cc8dae1cf8a8e2a2826a42043332538e0206b88a22f082910cadb366cb84e26c8428722f868505cd8ca65785ae5f740ab02a803615f815b351817502ace0200140570158172027828602a867e0348e163518d4241287ee056421b150817f0278cbe110849a88e8742324417305c828638541730a180aa001805632f84423518d42348894e35381761b597f23b48eda05c8dae1cf9f961458ad604f898222984ee6aa417332f97f205d85da06b9f6687185162b587ee1a4813e2c581720418219013c04e05f9de90bade6627a9e690a1c0aa01580060a18cbe1108e9a380894e23c83ca3b742870158536015800605a85ee1148e027d989a61b5817629e896a699896e7ad425f150849905fc04e05f42570cc9b51086c59a6a0417f2239a7505cdae66d08ab26d540cb095825d02ac172001805615f821a25380aa38584de3c38cbe110854a07c82863558da206b817e1669de679480ca6a0417f6d49b2e6cc848e67940ab015844215f800632f894e0ba821a05c80aa181817e38581f236781f90a1c28677a431f07c8e150bac17219f421b001805615f8cbe05c813a110867e0ba83963689a863c9803e12191e236b8072307821a865831e385894a056832a0e6a1410c7c2ea0888e16001844204e8cbe6a18f263bc85da67182aa7e5831e1084397015817215f80060ba8cbe1269f6602788ce2018e160c7c13a17680723078cbe11082aa0e583761e8a14286389a10bac4420018cbe04e835e1b485da20f831e36b8da26a18f262f18ef2191800a21181ba6cd88c66719b460ba88d10c7c5da32f81ae1268696027825f6a29b360979e6905cc6c605c42eb2978f22254a0dd05cc05605c80063808cbe2538442119a1c215f4173001805605c816a004883d05cc6c2176405705c82ea0c780550cdc4720788335015c0560ba847205c800615f867e09d82721188e1600183362538da207c864600292d63d492e10d2d6e229c96fd0cdc97e06b428778d9e761239a89015c2ea05c831e0cd82ea11c817200180563678da636b813a3859a7207c405705c82ea0cd867a11c867e86f8006235813a0158daa368817e156878e07cda860a1405705f805607c85c2025823a15684625ef8db23c98b2a55443370ba817215f831f3518e150bac6c205c4003632995e16580010b9ddc66d285a279242b376e9e3e1689b3d090d87e6c0417305c82422538e1605d86d2159924a3d69251090c17219e867e00d82422ad827211b426379a8ce678242532739dea8789e6d090c172090860e00d867e0018dae86f403700d875a77a424305c867e19e81ae856824205f80d2046809607c99a2385823a35088d615f424300d88c275f417305c86422e386c60018e020ac41cf2d79b8d05cc00638086c60739b8e6ec9b8a6e99baa3378c8a13a8172002824251e8f4e3d78a8630e8b26344417356481724d841cf1b1800638080de07382420949e167b19dce0338c8a3d59989094c2527829dc27919eb60338d62322998a3d28455094ca4209495ba66d9f3656c8a8e56a42532908f4e3d78a9630e919a0f1916a346a11e78342433d69371073d5924d881727829dc27919eb60338c8a6628f467af8d6211541732a48a865618a6656240df1b1800638082e60fd81ce29081720378a4e2d0838e10a815e1aa9f0a4f68f4e4f541cf7859ec613a9dcd05cc00638083f60b986c60378a4e4ea9f360738b41037c00638082e61b186be0258b42438838e03785c210a815e28686aa2678b6e15f4093024802e312414f79d9e366e786f679a40d733e9915031c7867679a8a1409e6d001c0c6386800614b82420318006035865616740d70908de6090800619580c610d8b9e12c967a16480aa05c8006090866e33d82620028446374888a37a8aa631c814e08f857e05d8d42246935e1b580d60368532416a23a0cd8bf1035c57e03581061fb8b15053caa62e784b202a80c6098800a0018446420814e083c20e0ba9a89090c0c6384417334c857d035da8a22b8761004c0122df40c70018626031800618780d66d3863a6eb9eba09286be14381ae7d989e628a86c61609349035c00618f86c6381800618e81da1af80c61878cb2001863a143844606b9f6630d86360d782422798a2a00493ce4f48f4e4e940c703180d603181726db800505cc006111863a37f81da6eb81727ae9ab60948291031c00618f80c50abc57e45986d5031c0c6381429320f856624840c7031828f1af81ad031cfaa0018dfe05c80c62cf417318e8dfe0768526111828e3508d3618d831d031cfaa001863a2b38a3e09485a6290829276481720318fca4318c3a3c486362924293164863a0ab800a0a481f6299934d0abc59218e82ae0a4c29265c42af07d8a664ea424f09384ad0a1d7be3c94007) (ReplayFast.packedGroup 6 0x1f8a20a3b78c763908e5e38b8e5a212813e0c2a17e03340731b1812e076803600084460018072608807a04e835e1938472126809e0a7413b3138cbe1368472010824901ec0726088006000844604b81da00d8daa368835e6a1864e3c984722e98bc62f38ef2478819e13597f20de803e1d2848601982c65ec8b0e77b880501cc12e01c8e1606b812e0008006329829e0368c3614c81b211c817254187c235d857e36c8ed23b68a662fc407304b8036000800636b857e1cf8e1636b8ed23b68d420a782a203685321c2a2020e387b61eb87d62b5807a01c905a3db88de2e541330368b763df412f00d80020018dfa2258df60a780da379865611c817e15f4037000851e00d404f01399e500dc00200d812b14b8e15048c00a232411f0d28a8a29d96d9043da821659a5d034ddce2de9d91033c53a0339ac224a83b253e40cf5078f3e5064037379857e225800635a800237d851214a829e0a984c6379865619a84461fc80d206b898a00d8db20338c4500dc00632e803627882ad034c1d2033def610840372c18b2a882400300d8de600040ab02a9221032c2a2050829d028ce9a345405b25b9ea5015c15e5f68b6e028404f6a085a26974003000800600d8df637a811615f804e034821a000804e00d80060158dae1988dfa86f8471013c0060158dae1cf857e36a803637a8116000867237d8dfa36d804e05d855a11e847686e87f2181888a1d080de499813e269807201e86d6237838a2c589560b59649015c03600086620018dfa01680ca32f8055032c3ea11c405b00d8dea045800219c800637d8dfa35a804e016844232f888a033935e037817604f87ea1fca13a5849a5203289a61b5851603c822210882a903cd08226a899a2378311033c29600d407b0ba9b3501cde966cf89ea7a4405b001803637e8df6013855a05d4003001803637d8dfa35a8896000844232f805a1818dae15f873e4d7888a0378fd601c8b6e24189a501cc6d601c89826e8405b15f80060008cbe016809e08787ea126405b00d800637d857e000844235a889632f935e22280de04f8db22768dfa01381761fa87f284e9612694824e0a7908226389aa0b59c067119a1201e9c3d015c09e0974003015800600d8dfa37d889615f87f21f787ea3ae855a03d82523778002112805a16485e236b87423888aba1cf80de04a80722db8ede39088a20028afd01cc13e1b589820e29e666d09e067aa824603c405b00d8002197844a0018dfa37d889615f8eba0338dde01587f21f787ea15680f635a81ae01c8da610c935e2a980de016810e04c81220a888a2108800a4698afe2c3a055043c7f2001842e043819a173405b1129fd606180962838a1e7cc805a04881e901cc1ae001803637d8dfa015855a35a873e36c8cba32d80721ef8252047a1f101cc25205582e9000cac60018036225800236b873e36a859237e847237d857e3ae80ce37780561fc87ea15682521d08e22037812a01c823e05286d6260893679940733008071037cb663968edd01cc592025818207b818a01c40cf63e98ce667981a0338c8a28b40732a98bd21cf857e001803635a8bce38e8e2a2438b6e2d986d665f912a04f89823db88a67909dbe3dd9ba1000c00600d8dfa11c8df6015855a35a81ae01c8db22868a0e287800269ca1fe25f40ab00292d5000c00600d8dfa11c8d6a06b807236c8a1e2838a1a00088522628df687d8dde015855a22280aa87f833502ac00600d8d6a36c8a1e2838a1a37d8dfa015855a0259a4a015800600d8dfa37d889615f87f21fa855a0948d6a2f38e2a24383ee2db813e1b5912a25988a66e889967ac4073001803637e898a37da1f615f8eba0948c7a32e8cb647184a21b5886a2598596790405b112819607297a5015c0360018df637e812d00dc05600180361758cbe03780aa35d844a01c824a0768032016849900dc0aa015800600d818e01c8daa092403700d800601580aa0378d7611281da016ce1632981f100dc0060168daa02a805601c81da1128d766a18f2603785e236b8ef22f1980207386d209480360ca99c6880826238989ea0e488464558a7e209407301c813a19681a901cc44a196a1c1016c00601580aa0378d76112824a0168186063815a01c81ce1b440730168072307825200d8ca66a182a23c98ef247899c633a837227f424b60b97e5056c0aa60b81da06b800601580aa037844a7f5815a073c566385415b1b4883e1a5832a6e7824a79a40df02a8006015815a32f80dd056c62e076844a18aa1c1037c6c2001805638080de124415716b8869047c15629840ab02a8e161b1811e14d8006015862e047816a1768012248411f02a811e38541576cb89966b6412f0948175047c6c202a80de05d410f1638a31037c05618b80de07340ab01580aa001894e15f85d63298d761128d46348935e87e849a31d8e5e00c83fa5f940ab15f80aa001805635d844a3488e02043815a1a88262055811e1788dae880873e38989ea0ca411f0018e02)) (q (ReplayFast.packedGroup 6 0x56cd421274157563857255a403b3a68e6e2d9848a151a0321d18039050cb1a5b7403b4798ad623b892e00e9445039c806007c7ce00780121fa9715007c7ea00480d650f969a05886460c888625b0879a1bb801203581621b292e64b8801e3988e723548e12368831d007c01203581621b2876a1d1801e36a8d3a03980f238288465b98db63788306284401f47486ca4b992e26608e1638485de34a97be35281f23888f262c2844d004ceba0048f563ae8f52235815608193b213096fe035816230996be3ba94ae0ec8bfa4b792d6056970a2a6801e3ff900607f90fa5bc835e0a581421af86fa2e38b565b8401f3ae8f52035816252b8c265af83b2235815608193b22fe92de4b583de5e481a25bc835e0a59f9a36b84b632b801d056cf524b792d60844157035816221896be52b83b2004943a4b792d66a782125c240130358f5606b8f52608982e37992da4b495365af969652b815600483522fe83262268eea60b98221ca878a333901a40788aa42c8dbe42aa122810884e01f816e1b9815a05a87e6180416b3a384aa1e9415b3e08f7a41b8fde53d82e23918f09004ceea52b969654d86be50e84220048fea3ff8a06640a121055d4ae54d83a6608969660b96be1af8de620f8cce40688aa5e48c565bc414f0028645052e00e2f197c9050df9a0a68de61b099b104eca9a2fa8f8904cca962a496d5004c89a0ed9f3a42990ae0ff98f2004412f5f296fd036cde20368f226a540d716480d5043cb6216240ff23a8fa503ccb621dc40e72ff8ad9036cde22f240d760b8871034d12644b910e4049601033c9ba27e40c71af8cca23940c321c86ce2589f9210f4043393804102cceee206406722d8576019409f54a800a51a409739f9d161ce9c69022da3273d85027194043010882a5a74043174804101ddaee1cb9b3901cc72e7a3405b510815254f404f85e83bd010c20a54240370b48bfa0ec879a80d832203f9689009c2fe5ba401b0b4a1d268640133a395f1001c08a5b04003000801218e8026000801200680e61118652199800611c89de09c91ba1a6811a2dc803615f98228468b32500403709c869a1f882721a6844646e89de04c400700080120068026199800600d9822035a11900dc09e5f880e615f875205f87d614640270008012006866e1118006194866600985da01088ce15f8b8e1d480c635086d6013805a06b80360408291016c00600480021948666009801a176804219b88ce2e3804e15f80c63508ea21d484d21118dae38886f21eb87e23b48eda01d91ca38f404f15f80c635086d609d822a1f883361cf86f21458eb60478b160419aad010c006006802617680020048666039844664591ea3138c6a031835e05d4027000801219b804e233857e1f5805a0138002004801a19b88ce1948472134857e3a887521998b8e1e48446001a1c65f88d8e1648dae38880b21cf8e1e1eb87e201c80de04f804278d9e626cd9e7679b9e56799816e35888123348902009404301080f101dc5f200b9aa901cc57e3508ed23b686d617c8ad62609aa9016c04e000801219b88ce15f87d6004822a0138002006866e233865211c84d215f8ea21d480e611180068718e221eb87c23858d423b48eda2568dc238f404f0048002006866e03991ea3854043095804209685066d240436ac99e66a09aa605b8f1201d402f01e873d006c002004866e04a4013000844601c863e18d8626076801203685221c9857e006936602587e22ec8bb621595c5006c07200080121af81ae001816a189802e1bf8241004c00201c863e076863600b8446001801217e86c2006857e1c9a1c236985c1006c00600480721b085da010800218d863e2e38b462ee801a28689a627886d5006c006004807217e802e07d4013000807218f862618d804200b86c21af801206b883e2eea25e0139f6626986d62789eb60168019013c0120b98ed601382b215e850225c8f126e293ca2909f364f6407301080720a58e15025c0da1f88b761368c4e77b87ee44e813101cc00201c809600b804238580da19587061f8a04a1728471025c00214a807101ec9821b540730108e1600b8de60838921010c02e00080063808df6010883e0838532233857d010c042000802e350807205787e214c40730018e0208380021118df6076856600b8921010c52e00040370439a8900bc6c601e8e1601e889601c803600084460018cee329809660891e247a8f2600b80423a98e2210c81f9025c57e01e88960008446073807a385807a225800600d8072176800205d809603087222eb40c31e584ce3508cee11188a200280c206b80ce35d8d9e35c898a1cf97ca04740cf3a88d42329889631d8db22a98a6607581de256833e21d40c31788bad025c89608f85da05d85321e58cee13680c211188a2002809627b84322a986e9025c592178814e1ab90767e18abe13e80d101ec296000866a1958de60018df633d8d6a225803601c85da111817603180da025828a1c1a23a5dd8ea2) (ReplayFast.packedGroup 6 0x22a87f277b8c0613681ae0bc8db65768a561b5893a84340df1fb803d035c80e03640cf4f08b0225d40b31b38fb5015ce9e817403f015803e10b80dd015c0b201580e61ff4057033803e02c80e603082ce0028be242080d63fb8ff222a914a301a0661539eee06b8a861b5873e24f8d422db9f1236b8e322518e1a1b28055039c03e10b8f7203640cf00f842e03380df12f80d9033c0b2504405b2d98916465403f02c805a00f8d9a405805b03780b23088be20028b1615f87ba03180da2d480ce24f80e640880d63fc914a81984ba29f873e01686d5035cb523cf80d5039c00a2c580e650440cf00280b25048b160b38b5203680c61ee857e0378be20898a6a03a873e03d8f3e0358ff2000914a00da0660338a8a1b540f71cf857e04f877e1b58d422db8e32497990604d8f9103ac3c200280c61ee891e04f80e73cf937a5a7408f08888be1a0405b26d8aca244812604d8e5a016808d037c3460f580db0098001035c00a596960e5a740cf1b38d4200e8e2238640c73cf92e9030c00a2c540b30018001029c52e1ba40a33c08365027cb72051405b2db9ac900ece9603740370018879009c00621b401f314844d006c236045a085004ca8a4e84007009801a004800600294d1006c01200980065c64013004800615f40131fb801200188a1004c026001800a2fe943a1f5969600d908200695360e986da1c6a10a0048779006c00a001803642080261f5969650e803a5af801e06d842e002943a5a583224b792d61fa801a5c28b660f588be5e88b320138236056848a1da80a65bf96e20d396f229c9b0d00ec00600e8e4239b94d604f403b0ec83222fe800a00980061fa817603e879a80d970a0b28b664798ad65bc88fa5e481ba401900a3fc910e69e98425b8a01e5bf4037002802650e87d65a583223a48bfa3b9800600d95360e986da80ba10a042877a406901e5c28db60b288aa42a91e60f796f206f81ae00787a621886ce1e284a62368d3d00dc76e009800a00d96be4b792d60f588be08886c62c38b3277b8ede0fe8d321074037002802650e87d65a583224b792d6001880e0ec889e21c86ce00e87ea05d879a5c2822203a90f23fa8ffe81082ca47980365bc403b20388720ec8bfa3b980063908e6e1e0813e0b48c9a446912e31b90ae40491da02c83e20c68f0900dc09e5b88b5a04180c20d88b660b28ad646388fa2e8897a04b4027001857e1fb8f5a001857e0018f3e51094b6009803a00d8e4239b9ac25c4403700180363cf802600e94b6510886205887d65a78b520e98bde1fa959a01691025c482ca67296fa2c6879e1f196ea5c1998e420403b51c800a54f402700980061fb857d009cf5a001857e0018f3e00d944200e842e3dc969e0c894b621881624ee8bde02897121fa959a1f1a14a00996f9028d3ba06d801900ecf5a001857e00180363cf92ee4ba803a5c48b6639b9dee0f588be08886c62cc848a0fe841d00ec0063cf803651087d65a7832252d886205892ee4ba8bde1fa959a30c9a1a006926223e8fee06881be22a8d1e5be80a21f28da64d7815a00e96e900dcf5a3cf803600196c5028c2d20eb83ba0f44037001857e1fb8006048800615f9b5a3cf80065108b5252d80a24ee8bda5be8dae4ba842e00d87ea15a8c8e05787d60568e9603140a30018122001857e0018f3e5109b5a2f787d65a787ea05d80a281499ae03d86d635083ce05640a305d969e4bb92ea51086ce00e86d6027cd421b8815900ecb1a29f873e3e5970500dce4239b94d65c4401f00d800a05888625af40130b2970a47996f1001c01e0018012002982e527403752788625204013004880e0078006002922248988721fb93ee00e946e1fa888651e88661a3869e4d490623799822315814a028803653094c652f80ce532403b405801100dc7ea00e401f3d68005004c14e001c01e00480061fb9715001c01e1f4801e1fb801252c80060ec80123ba8bde03581625a6801e1d9876e00d953a333889a406878a15788aa0f781a24b992e21af83161858dae36896f66a1979239a93b62e9814a2b4970220e970d00dc7461db91d200480d605886be37992e64b890923ab8cd9001c0120358005007d82200780e6027803603640a334b876e02840db54d943a52b815200e970900dc09e039803646b96bd00dc09e50e801e0398e9a00e815a5c280da4ec803652b40db56496e2041880e5a58322030d6e25c294ae03082d232596f1027c0e63a6801e027942200e815a50d943240593f660b93ea0e983262ce8bde302887250a85923ba8cce226878a40683f222488aa04e82da29f8a8a2a583de05e8d6603f81c5027c0e63a6801e2f7803a0569016027949251d946252899ae2c6a14a29f94a64d194aa03089c2036409f4058bde3a6815605a81726b5960a378887e02796923eb9509027c1420c8909e498809e29f952d05cd51a05496b905ad576536958e26f9609055cbde0ec815605a96925a282d23d9416b2f783221e681430508279))) (q (q (ReplayFast.packedGroup 6 0x698b7601482be1178b9a306823a027995602d8edd01cd8d6614873a673404301088da7b29c521ce9dd501ad17e05d400f006801217d806a01c807611f8026203801a004811200581720018a360038386065830a7339b0e7508aae44f808232890667d79f6a0ea846a2429d52137895e15b400f004801605c85f6003906a71e9d4214f84fa328814e1ac407728d9cf101cc01200585f603d80720269da501cc0160048026203806a006811205c80726ca9d966fd816e44f807e41b9f867dd907671e808e070800a1ab407300480f6203815a057811205c800602a8076031872e78e913e4199f5e02f8071031c80e056815e004811217d800602a9c1a44f90667d7817e02fcdf63b481ba15f409b796872e70a408f08f825a10a838e003407317d80f60ea807205f406b00180aa01a808e15f8152348814238f8efe009408f01a815a00180aa0238142009800602a80fe826857d023c5f686b406b056815e00180aa474810a0df8025019cb760c2404f3388cee19e403303d81967339cf26c39bd644f873a4199d5e7d78ed20ea9d51006c17217d801a00c82224144033006832e00c804e249801605c800602a80660098c020668aee154822e0e0808e051806a02f408f0f08c222aa9a6a35b8836430406b00680261bf8aed019c8be009401b0138066009811200188be0f0801a6778cb67168efe217406704485f600180aa00988be0f083d6066812e0d0802622f86826b4867614a8705013c0262a78032308811217d800602a88be0f0804e341832e1548b6a08c809a3198efe2569fc2217404f0f088be04485f600180aa0ad839e0ce8b0e056804e869a21a2178e2a04980fd013c8be0f082b60d0833a0e7811205c85f600180aa2e88ba6217a21a006868219d8412066819e1c180de0a7401b22f833a0f0839e0ad880e0048112005817200180aa100801a01a9d5e7339b0e71e8c9e05b85624199f5e1fd84de69840330198b622a780260f088be308811217d800602a8032341832e055808e2e9885e026870e1c4804d026c15a0be8141013c0aa051a21a0434033056815e2d88a9e00983c222f8c22044817217d800602a82b60e7833a2cb8b320d080320328ba6217a21a026810e031804d026cb620268301032c3c230880aa0458d2637780ca340406700983c222f8c2217d800602a8c02057815a02382b60e7833a2c38b2e0d080320458c6604c403380788be27580320648066601819904cc15a04485f600180aa050812726480cb13287f5023e01e056815e0f088be308811217d800602a8d060cb8b7208b89d60458c66377899206c845e2ef99da2174013053808e03281262d38a9200440cb052808e16e815e17d96f24e980ca04c408f02381aa05385ba5bc41ab053814a044817217d8126047822a0a7868219f8e1614c88b2009412705285f605780cb00180aa3858d42049857e3bc8881023c5f6044814a009808e05c800602a815e05681be06e8a7607288b2071822a64d81aa0328021072c00602a8026057815a06e85f6044868208a81c7071800a24f41c705394a906fc5ba00180aa009815e056873e06ec10a6a5414b37a8de616e8d6a0448d8a00180aa0098dde0568df605080fe009800602a857e04888a21cf814a00e811e04f8b6e2a68ede3908e2e06e8a7624f41bb2fd96fe5c68ee63c291ce07f83a20e9885e22f953506ddd8e6f9873675e41af6889a59053c12206b814d06ac67e208868503dc00606a80f506cc28e00180aa04499be05041ab3d6800606a8f5259541ab06a81af00185fd06ac00650441971089c79063d6be002949d062c9ca50e40e703981ad02cc0b206b405f01781ad019c06606b40a302881ad061c40a06b41830bc81ad054c15206b414305081ad04bc12e06b417f69b81ad05ec5e606b417318281ad05ac1e606b41631648495057cda206b415b36a81ad00dc59200d40f307881ad039c0f2039404f03c804d019c0f2019415703c826d054c0f21d0414b03c935d051c0f20a0414303c8e2104ec0f2085413703c944504bc0f21ae412703c99c5045c0f25e9410b03c9a8503fc0f27cc40fb03c8c75031c0f22cd88421009f2502dccb6716409b02680b502ac0fa02a80c603f85fe4b840ff3d480a903ecf5a02a40f7594800a52240f30458dea25340eb7669dae1cd9be9039c44a44440df09f8896864408b2da8d8e86c97d20c3405b022805a689850671f40db676868219d8cf61c1850a01198a5035cbfa018405b02284fe13e9a41015c04616c403f015982e00f405701580d60028f525b0405703691ae00fc00a031857e00f832e308800a2dd80de03687ba3cf800200d80ea4ee8d06039826e2a7805a1b58d42015803a3889df239980f1016c00a03780da00f855224f87ba3cf80ea4ee80e6341826e080800200d86be15391420da835a576873e36d805903ac0da2bc803d039c00a036803e154893e2a18d0608c820222f94122dd90221f882de1d78bd627491424518e4223e836a) (ReplayFast.packedGroup 5 0x46580f22858fc224887020e1989661e82665e0402f00d802620b806a00391ee3508b7677b881e00187e267680aa00b91b60fb91760bb82f67b58b9a3a580a60db8676205813a025402f00d802620b806a00391ee00b89da03c816a009881e4eb8922001803620b806a00391ee0f98d421f899da004880e1fc80f605d88a21b5813e04082de01c811a01b842660a807d01cda026819a1e11687d900bc00600d802620b806a00391ee0f98d422dd9dee20793ae1f887f203d802e645818637a80da01c8122047873d00bc0f605d88a204f802e0b79c2670284e26fc406b00d800e00987f22dd80f60019fda363817a022881e4eb81762289dee02e892202c8a2a024806a41286122b5813e00b82de7099a1613b9c09024c7e21fc8b760018092136804662a40bb009808a20793ae00d817a1fc9fda05d800e0018d8e02e40cf2968e11022cb7600d87f2003808a01a80063639fda1848ad628a8c01022c00602a8b7604d81222289dee00d817a00380261fc80f6022813e0b7806a32c9b9235080fe1b5a09a03e8082034873e0338941034c9c623d406b00d817a01a40cb03d82de23f80d254540bb0018e1a28a8d42412873e62686d502ddc5e725873272d40a302d986100cc03a00c81b613c80a100cc03213f84e202e40c768d9a2602fc73269340bb7039dfa1cd9e2d02dd8b21cc9881028dde26fe873676d409f4fa803e50e407701d80f5026c1ae6889aa21ce9a0d01dc14e01d4097038a0c101dd39a01d935a4ec8f523da93b64e7a046420408f0018189021c086000407b01e9591021c0360a3408305780a101fc55602e407b00f947501dd3b200f934501ac00e386406703f80e621740532b98edd013c4de45f83861fd404b1568069010c426005403b03a803300c9c1e1cc9c3100cc72e291401b0e380170258b826f8400f16e800d004c00620c82c21c5400f004801600180aa056800e0068df6379888a38b8e3600c80f615f873e00e8ede2db892601e9c56776873a7b34033003815a00180aa006888a38b8de637d82ba15f98aa00e8065006c5f6044800e00c804e31980060069162012818604a818100cc7ae1ea8679006c00e0138e3638e801a00c8f26010403300c800e0138e3638e8f3615f404320788d900cc00e0138e3a4188e2e319801a0048112005817217d80f6010880e20781861fc842200c404f003815a006811217d800602a8142021804e264868206c84d633f8cfa13299da1fd87fa7b5871e)) (q (ReplayFast.packedGroup 4 0x180aa03e808203986d603f800e37191ee06880f21cf8bfa04780ca04f888a007401700a801a004806a00d800e1f887f22dd800602a80f63b3802e00583760e3809a010803a00c80223708dc68268d32239404300487f22dd800602a813605d403b03d84ee371803900cc1b600c873a1cb9dfd00cdc121cc9c0100bc04203d402b006801200d80262dd800602a83c277b8d3203fa09a22f8065006cb7624c801a00a838626b402b1fc87e201a801200180523a78e9a00b80f6010801201a87e200187f20148e9a05d8e9e0098d06021991600a401b1f880061fc80523a6817601a80123a7802e24880f61b5810200c801a02640331f880061fc80523a6806a0048e9e00b892205d86d604080f60e08386031402f00d800e0098176371802a568805e666805900ac0f6001804e00c401301a803600380261f887f22dd800620793ae00a805262a8e9e01184da004802e3718e1900bc05601240131fc87e2001802a0148e9e2dd98aa01184da2c8802620793ae20b801201a8036003802e01ba06201781820218dea57480d901bc6fe012c086012402f00d800e02c402b0218d42009881e4eb882e20d87e2004806a00d800e2dd800647b802e02b802a03b8a0a) (ReplayFast.packedGroup 3 0x6c07a00f809e10b908201887f60ec8019005c12200288a200f80121f7808d002c8a2002801203d8036003802200a801e005908202c86d62d6939100ac012030402300d800e35186b6386401b3dc818d005c12205d88a20078b160e980d5004c012005801a00d800e0178025007c1221a9401b0048ed200d800e10e8e19005c7f20018cc605888ba0038482004c0420068016004806a0e0838600d800e03d816613980be68d401b010801600a801a004806a00980361f88b7600180aa03d9dee04d8d3235088a204880fe1b5a09a0078076109810202880b60e1977e029401f))))) (q (ReplayFast.packedGroup 2 0x4842e0098f7200887f5003c00a003803e228400f0098012002809e00594ae008807a00d8dc60038fb65b8810603d82ce3088bfa80d83562e28fea00696963a883466b480ce103401b2d6971a0c88e9244c84065bf4017004800a04888a200f800603d80165c28bee0068026588808d) (ReplayFast.packedGroup 1 0x800a001857e002d82e0094007048800a0038006)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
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
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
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
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1848:=zu 35 0 [33,39,43] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1957:=zu 37 0 [39,45,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  intro h16 h30 h62 h64 h78 h87 h92 h96 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29380 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 13 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z755,(zp true [11,19,41] [] 0 0 (by decide)),Z755,Z755⟩,⟨(R u92 Z1463 92),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u92 Z1463 92),(R u92 Z1463 92)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(zp false [9,18,24] [] 0 0 (by decide)),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z160,(zb 36 0 (by decide)),Z160,Z160⟩,⟨Z1005,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1005,Z1005⟩,⟨Z1748,(R (zp false [18,39] [46] 0 1 (by decide)) u104 104),Z1748,Z1748⟩,⟨Z2626,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨Z300,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z300,Z300⟩,⟨Z1139,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1139,Z1139⟩,⟨Z1967,(zp false [3,9,17] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u120 Z2879 120),(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [35,62] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1281,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1281,Z1281⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.1,(zb 18 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1506,(zp false [9,23] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z184,(zb 47 0 (by decide)),Z184,Z184⟩,⟨(R u92 Z1029 92),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨bk43.1.1.2.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R u120 Z2671 120),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z354,(zp true [14,62] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R u87 Z1182 87),(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2006,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2006,Z2006⟩,⟨Z2946,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,11,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1333 u28 28) u30 30),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u64 (R u62 (zu 63 0 [62,61,31] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 23 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z925,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),Z925,Z925⟩,⟨Z1573,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1573,Z1573⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 53 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1077,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1077,Z1077⟩,⟨Z1863,(zp false [23,57] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z385,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),Z385,Z385⟩,⟨(R u87 Z1198 87),(zp true [26,28,59] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2056,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),Z2056,Z2056⟩,⟨(R Z2997 u126 126),(R (zp false [24,29,51] [] 0 0 (by decide)) u30 30),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u92 Z603 92),(zp true [7,21,37] [] 0 0 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1351,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1351,Z1351⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 30 5 (by decide)),Z88,Z88⟩,⟨(R u87 Z967 87),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1613 87),(zp false [17,23] [46] 0 1 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z268,(zb 59 3 (by decide)),Z268,Z268⟩,⟨Z1123,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1123,Z1123⟩,⟨bk109.1.1.2.1.1,(zp false [33,53] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u120 (R u87 Z1234 87) 120),(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨Z2199,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),Z2199,Z2199⟩,⟨(R Z3076 u28 28),(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,35,41] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1394 92),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 13 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z774,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z774,Z774⟩,⟨Z1477,(zp false [6,23] [46] 0 1 (by decide)),Z1477,Z1477⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,18,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z165,(zb 38 0 (by decide)),Z165,Z165⟩,⟨(R u92 Z1017 92),(zp true [14,26,59] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1768,(zp false [20,23] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨(R Z2650 u56 56),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u87 Z329 87),(zp true [11,62] [32] 0 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1143,(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),Z1143,Z1143⟩,⟨Z1986,(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),Z1986,Z1986⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1299,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1299,Z1299⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 18 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z883,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z883,Z883⟩,⟨Z1515,(R (zp false [9,39] [46] 0 1 (by decide)) u104 104),Z1515,Z1515⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [9,30,39] [] 0 0 (by decide)) u104 104),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z189,(m.conC 10 (by decide)),Z189,Z189⟩,⟨(R u92 Z1033 92),(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨bk107.1.1.2.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2678,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104),Z2678,Z2678⟩⟩,⟨⟨Z360,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),Z360,Z360⟩,⟨(R u87 Z1186 87),(R (R (zp true [25,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2020,(zp false [3,17,18] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u62 Z2965 62),(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z565,Z565⟩,⟨(R u92 Z1337 92),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u64 (R u62 (zu 63 0 [61,59,47] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 24 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z930,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z930,Z930⟩,⟨Z1579,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1579,Z1579⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 54 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1095,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1095,Z1095⟩,⟨Z1877,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),Z1877,Z1877⟩,⟨(R u62 Z2751 62),(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z393,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z393,Z393⟩,⟨Z1212,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1212,Z1212⟩,⟨Z2064,(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),Z2064,Z2064⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [29,30,33] [] 0 0 (by decide)) u30 30),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z609,(zp true [7,25,37] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1360,(zp false [3,20] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,18,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 31 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u87 Z980 87),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1617,(zp false [17,30] [46] 0 1 (by decide)),Z1617,Z1617⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z276,(zb 61 1 (by decide)),Z276,Z276⟩,⟨Z1127,(zp true [19,59,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨bk109.1.1.2.2.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z472,(R (R (zp true [31,47] [16] 0 0 (by decide)) u96 96) u112 112),Z472,Z472⟩,⟨(R u120 Z1246 120),(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2204,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),Z2204,Z2204⟩,(R u92 (zu 59 1 [57,51,27] (by decide)) 92)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(zp true [7,37,62] [] 0 0 (by decide)),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u92 Z1442 92),(zp false [5,20] [46] 0 1 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2328 109),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 14 3 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1494,(zp false [6,53] [46] 0 1 (by decide)),Z1494,Z1494⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z173,(zb 41 2 (by decide)),Z173,Z173⟩,⟨Z1021,(zp true [14,28,59] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1775,(R (zp false [20,29] [46] 0 1 (by decide)) u30 30),Z1775,Z1775⟩,⟨(R u120 Z2659 120),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u104 104),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u87 Z334 87),(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1147,(zp true [21,38,62] [] 0 0 (by decide)),Z1147,Z1147⟩,⟨(R Z1990 u104 104),(zp false [3,9,57] [] 0 0 (by decide)),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨bk49.2.2.2.1.1,(zp false [18,33,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1305,(zp true [35,37,41] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 20 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z904,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨Z1550,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1550,Z1550⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z193,(zb 48 2 (by decide)),Z193,Z193⟩,⟨(R Z1063 u23 23),(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1848,(R (zp false [23,29] [46] 0 1 (by decide)) u30 30),Z1848,Z1848⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z369,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),Z369,Z369⟩,⟨(R u87 Z1190 87),(zp true [25,35,41] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2044 u104 104),(zp false [3,17,33] [] 0 0 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2982,(R (zp false [23,29,30] [] 0 0 (by decide)) u30 30),Z2982,Z2982⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1342,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1342,Z1342⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 25 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z934,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z934,Z934⟩,⟨Z1588,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1588,Z1588⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z247,(zb 54 5 (by decide)),Z247,Z247⟩,⟨Z1101,(zp true [19,35,38] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R Z1885 u104 104),(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u120 Z2764 120),(zp false [17,23,30] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z403 u104 104),(zp true [26,62] [32] 0 1 (by decide)),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1222 u23 23),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,24,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [29,30,57] [] 0 0 (by decide)) u30 30),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z618,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z618,Z618⟩,⟨(R Z1383 u28 28),(zp false [3,30] [46] 0 1 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.1.2.2.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z990,(zp true [14,19,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(zp false [17,54] [46] 0 1 (by decide)),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z289,(zb 62 0 (by decide)),Z289,Z289⟩,⟨Z1131,(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),Z1131,Z1131⟩,⟨Z1949,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1949,Z1949⟩,⟨(R u120 Z2821 120),(zp false [17,51,57] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z483,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z483,Z483⟩,⟨Z1260,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1260,Z1260⟩,⟨bk43.2.1.1.1.1,(zp false [5,9,17] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z696 u30 30),(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u92 Z1449 92),(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1498,(zp false [9,18] [46] 0 1 (by decide)),Z1498,Z1498⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z179,(zb 42 0 (by decide)),Z179,Z179⟩,⟨Z1025,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1025,Z1025⟩,⟨Z1781,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),Z1781,Z1781⟩,⟨(R u120 Z2665 120),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1178 87),(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1994,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1994,Z1994⟩,⟨bk113.2.2.2.2.2.1,(zp false [18,54,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [47,62] [32] 0 0 (by decide)) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1316,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 20 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z908,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1068 u23 23),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1856,(R (zp false [23,39] [46] 0 1 (by decide)) u104 104),Z1856,Z1856⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z380,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),Z380,Z380⟩,⟨(R u87 Z1194 87),(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,(zp false [3,18,23] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2992,(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),Z2992,Z2992⟩⟩,⟨⟨Z596,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z596,Z596⟩,⟨(R u92 Z1347 92),(zp false [3,5] [46] 0 1 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 28 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z958 u23 23),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1609 87),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z257,(zb 57 4 (by decide)),Z257,Z257⟩,⟨Z1108,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1108,Z1108⟩,⟨(R Z1889 u104 104),(zp false [30,51] [46] 0 1 (by decide)),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R Z2785 u126 126),(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [28,37] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1227 u56 56),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2175,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),Z2175,Z2175⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [29,33,57] [] 0 0 (by decide)) u30 30),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1390 92),(zp false [3,53] [46] 0 1 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u30 30),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 5 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 35 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z996,(zp true [14,21,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [18,23] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z296,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),Z296,Z296⟩,⟨Z1135,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1135,Z1135⟩,⟨Z1959,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1959,Z1959⟩,⟨(R u87 Z2833 87),(zp false [18,23,51] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z495,(zp true [35,37] [32] 0 1 (by decide)),Z495,Z495⟩,⟨Z1276,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),Z1276,Z1276⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1459 92),(zp false [5,51] [46] 0 1 (by decide)),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [9,17,33] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zb 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 13 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z758,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z758,Z758⟩,⟨(R (R u92 Z1464 92) u96 96),(zp false [6,17] [46] 0 1 (by decide)),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨Z2382,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),Z2382,Z2382⟩⟩,⟨⟨Z161,(zb 37 0 (by decide)),Z161,Z161⟩,⟨Z1008,(zp true [14,26,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1754,(zp false [18,51] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨Z2628,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),Z2628,Z2628⟩⟩,⟨⟨Z309,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z309,Z309⟩,⟨Z1140,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1140,Z1140⟩,⟨Z1975,(zp false [3,9,20] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [37,38] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1286,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1286,Z1286⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (R u62 (zu 61 0 [63,57,53] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,35,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1507,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),Z1507,Z1507⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z185,(zb 47 1 (by decide)),Z185,Z185⟩,⟨(R u92 Z1030 92),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨bk107.1.1.2.1.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2672 120),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z356,(zp true [19,28] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R u87 Z1183 87),(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2012,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2012,Z2012⟩,⟨(R u62 Z2958 62),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1334 92),(zp true [37,38,59] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 24 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z926,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z926,Z926⟩,⟨Z1575,(R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u30 30),Z1575,Z1575⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 53 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u87 Z1082 87),(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1866,(zp false [24,30] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨Z2731,(zp false [17,18,51] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z387,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z387,Z387⟩,⟨(R u87 Z1199 87),(zp true [26,28,62] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2058,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),Z2058,Z2058⟩,⟨(R Z2998 u126 126),(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [7,21,59] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1352,(zp false [3,17] [46] 0 1 (by decide)),Z1352,Z1352⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,17,18] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u87 Z968 87),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1614,(zp false [17,24] [46] 0 1 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z270,(m.conC 0 (by decide)),Z270,Z270⟩,⟨Z1124,(zp true [19,41,62] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨bk109.1.1.2.2.1,(R (zp false [39,51] [46] 0 1 (by decide)) u104 104),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R (R Z2812 u23 23) u56 56),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z455,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z455,Z455⟩,⟨(R u120 (R u87 Z1237 87) 120),(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z2201,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z2201,Z2201⟩,⟨Z3080,(R (zp false [29,51,54] [] 0 0 (by decide)) u30 30),Z3080,Z3080⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1395 92),(zp false [5,17] [46] 0 1 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 14 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z775,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z775,Z775⟩,⟨(R Z1489 u30 30),(zp false [6,24] [46] 0 1 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z166,(zb 38 3 (by decide)),Z166,Z166⟩,⟨Z1018,(zp true [14,26,62] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1771,(zp false [20,23] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨(R Z2651 u56 56),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z330,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z330,Z330⟩,⟨Z1144,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),Z1144,Z1144⟩,⟨Z1987,(zp false [3,9,33] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1301,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112),Z1301,Z1301⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 18 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z894,(zp true [11,41,59] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1516,(zp false [9,51] [46] 0 1 (by decide)),Z1516,Z1516⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z190,(zb 47 5 (by decide)),Z190,Z190⟩,⟨(R u92 Z1035 92),(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2681,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z363,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z363,Z363⟩,⟨(R u87 Z1187 87),(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2021,(zp false [3,17,23] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2970,(R (zp false [23,24,29] [] 0 0 (by decide)) u30 30),Z2970,Z2970⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [7,14,21] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1338,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z1338,Z1338⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u64 (R u62 (zu 63 0 [61,59,31] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 24 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z931,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z931,Z931⟩,⟨Z1582,(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u104 104),Z1582,Z1582⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1096,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1096,Z1096⟩,⟨Z1879,(R (zp false [29,33] [46] 0 1 (by decide)) u30 30),Z1879,Z1879⟩,⟨(R u62 Z2754 62),(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z396,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z396,Z396⟩,⟨Z1213,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1213,Z1213⟩,⟨Z2067,(zp false [3,23,51] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u104 104),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z610 92),(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1371,(zp false [3,23] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨(R u45 Z2312 45),(zp false [6,18,54] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 11 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u87 Z981 87),(zp true [14,19,28] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1618 87),(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z277,(m.conC 7 (by decide)),Z277,Z277⟩,⟨Z1128,(zp true [21,25,28] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1939,(zp false [51,57] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨(R u120 Z2818 120),(R (zp false [17,30,39] [] 0 0 (by decide)) u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z475,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),Z475,Z475⟩,⟨Z1254,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1254,Z1254⟩,⟨Z2205,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),Z2205,Z2205⟩,(R u92 (zu 59 1 [57,43,27] (by decide)) 92)⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1443 92),(zp false [5,23] [46] 0 1 (by decide)),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 14 4 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1495,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1495,Z1495⟩,⟨(R Z2457 u16 16),(zp false [9,23,33] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z174,(zb 41 3 (by decide)),Z174,Z174⟩,⟨Z1022,(zp true [14,28,62] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1778,(zp false [20,30] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨(R u120 Z2660 120),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z335,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z335,Z335⟩,⟨(R u87 Z1175 87),(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1991 u104 104),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1306,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1306,Z1306⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,17,33] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 20 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z905,Z905⟩,⟨(R (R Z1566 u78 78) u96 96),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z194,(zb 48 4 (by decide)),Z194,Z194⟩,⟨(R Z1064 u23 23),(zp true [19,25,62] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1849,(zp false [23,30] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.2.2.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z372,(zp true [21,37] [16] 0 0 (by decide)),Z372,Z372⟩,⟨(R u87 Z1191 87),(zp true [25,37,41] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2046 u104 104),(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2986,(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),Z2986,Z2986⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [7,19,37] [] 0 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1344 92),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 26 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z936,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z936,Z936⟩,⟨Z1591,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1591,Z1591⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z251,(m.conC 9 (by decide)),Z251,Z251⟩,⟨Z1102,(zp true [19,35,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R Z1886 u104 104),(R (zp false [29,54] [46] 0 1 (by decide)) u30 30),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2772 120),(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z404 u104 104),(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,29,30] [] 0 0 (by decide)) u30 30),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u104 104),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1385 u28 28),(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z992,(zp true [14,21,28] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,57] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z292,(m.conC 6 (by decide)),Z292,Z292⟩,⟨Z1132,(zp true [21,25,62] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1955,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),Z1955,Z1955⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z484,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z484,Z484⟩,⟨Z1266,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1266,Z1266⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u92 Z1453 92),(zp false [5,30] [40] 1 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk45.2.1.2.2.1,(zp false [9,17,18] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1499,(zp false [9,20] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z180,(zb 44 0 (by decide)),Z180,Z180⟩,⟨(R u92 Z1026 92),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1782,(R (zp false [20,39] [46] 0 1 (by decide)) u104 104),Z1782,Z1782⟩,⟨(R u120 Z2666 120),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1179 87),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1995 u104 104),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1317,(zp true [35,41,62] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u107 Z2241 107),(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 23 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z920,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z920,Z920⟩,⟨(R (R Z1570 u78 78) u126 126),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2521 113),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 51 2 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R u87 Z1070 87),(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1858,(zp false [23,51] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.1.1.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z381,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),Z381,Z381⟩,⟨(R u87 Z1195 87),(zp true [25,59,62] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2051,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),Z2051,Z2051⟩,⟨(R Z2994 u126 126),(R (zp false [23,29,54] [] 0 0 (by decide)) u30 30),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u92 Z597 92),(zp true [7,19,62] [] 0 0 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1348 92),(zp false [3,6] [46] 0 1 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.2.2.1.1.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 28 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z959 u23 23),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1610,(zp false [17,18] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z261,(zb 57 5 (by decide)),Z261,Z261⟩,⟨Z1111,(zp true [19,37,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1890,(zp false [30,53] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2787,(zp false [17,24,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [28,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u87 Z1228 87),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2176,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),Z2176,Z2176⟩,⟨Z3047,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u104 104),Z3047,Z3047⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1391 92),(zp false [3,57] [46] 0 1 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 35 1 (by decide)),Z141,Z141⟩,⟨Z999,(zp true [14,25,26] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [18,24] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1136,(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),Z1136,Z1136⟩,⟨Z1962,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),Z1962,Z1962⟩,⟨(R u120 Z2867 120),(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z500,(zp true [35,38] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1278,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u92 Z1460 92) u96 96),(zp false [5,53] [46] 0 1 (by decide)),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨bk45.2.1.2.1.1,(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 13 3 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z772,(zp true [11,19,62] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R (R u92 Z1465 92) u96 96),(zp false [6,20] [40] 1 0 (by decide)),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,18,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z162,(zb 37 1 (by decide)),Z162,Z162⟩,⟨(R Z1014 u28 28),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1755,(zp false [18,53] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨Z2648,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨(R Z321 u23 23),(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1141,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1141,Z1141⟩,⟨Z1976,(zp false [3,9,23] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1287,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1287,Z1287⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u62 (R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30) 62)⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1513,(R (zp false [9,29] [46] 0 1 (by decide)) u30 30),Z1513,Z1513⟩,⟨(R u49 Z2505 49),(R (zp false [9,29,54] [] 0 0 (by decide)) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,(zb 47 2 (by decide)),Z186,Z186⟩,⟨Z1031,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1031,Z1031⟩,⟨bk107.1.1.2.2.1.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2673 120),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z357,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),Z357,Z357⟩,⟨(R u87 Z1184 87),(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2017,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z2017,Z2017⟩,⟨(R u62 Z2959 62),(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 Z1335 92),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 24 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z927,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z927,Z927⟩,⟨Z1576,(R (R (zp false [15,29] [46] 0 0 (by decide)) u16 16) u30 30),Z1576,Z1576⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 53 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u87 Z1083 87),(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1867,(zp false [24,53] [46] 0 1 (by decide)),Z1867,Z1867⟩,⟨Z2734,(zp false [17,18,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z390,(zp true [25,62] [32] 0 1 (by decide)),Z390,Z390⟩,⟨(R u87 Z1200 87),(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2060,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),Z2060,Z2060⟩,⟨Z2999,(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u92 Z607 92),(zp true [7,21,62] [] 0 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1353,(zp false [3,18] [46] 0 1 (by decide)),Z1353,Z1353⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 31 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u87 Z969 87),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1615 87),(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z272,(m.conC 1 (by decide)),Z272,Z272⟩,⟨Z1125,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1125,Z1125⟩,⟨bk109.1.1.2.1.2,(R (zp false [39,54] [46] 0 1 (by decide)) u104 104),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2815 120),(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z459,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z459,Z459⟩,⟨(R u120 Z1240 120),(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2202,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),Z2202,Z2202⟩,⟨(R u92 Z3082 92),(R (zp false [30,39,57] [] 0 0 (by decide)) u104 104),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,35,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1412,(zp false [5,18] [46] 0 1 (by decide)),Z1412,Z1412⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 14 1 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z776,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z776,Z776⟩,⟨(R Z1490 u30 30),(R (zp false [6,29] [46] 0 1 (by decide)) u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [9,20,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z167,(zb 41 0 (by decide)),Z167,Z167⟩,⟨Z1019,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1019,Z1019⟩,⟨Z1772,(zp false [20,24] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨(R Z2653 u56 56),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u87 Z332 87),(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1145,(zp true [21,35,37] [] 0 0 (by decide)),Z1145,Z1145⟩,⟨Z1988,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),Z1988,Z1988⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨Z512,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z512,Z512⟩,⟨Z1302,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),Z1302,Z1302⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 62 1 [60,58,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 19 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z898,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z898,Z898⟩,⟨Z1517,(zp false [9,53] [46] 0 1 (by decide)),Z1517,Z1517⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,39,51] [] 0 0 (by decide)) u104 104),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z191,(zb 48 0 (by decide)),Z191,Z191⟩,⟨Z1038,(zp true [19,25,37] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1833,(zp false [23,24] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u104 104),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z365,(zp true [19,62] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R u87 Z1188 87),(R (zp true [25,31,62] [] 0 0 (by decide)) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2041,(zp false [3,17,24] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2975,(R (zp false [23,24,39] [] 0 0 (by decide)) u104 104),Z2975,Z2975⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1339,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1339,Z1339⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u64 (R u62 (zu 63 0 [61,47,31] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 25 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z932,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z932,Z932⟩,⟨Z1584,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u104 104),Z1584,Z1584⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 54 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1098,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1098,Z1098⟩,⟨Z1883,(R (R (zp false [29,39] [46] 0 1 (by decide)) u30 30) u104 104),Z1883,Z1883⟩,⟨(R Z2757 u56 56),(zp false [17,23,24] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z400,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),Z400,Z400⟩,⟨Z1215,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1215,Z1215⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [29,30,51] [] 0 0 (by decide)) u30 30),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1381 u28 28),(zp false [3,24] [46] 0 1 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z986,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z986,Z986⟩,⟨(R Z1621 u96 96),(zp false [17,51] [46] 0 1 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z285,(zb 61 2 (by decide)),Z285,Z285⟩,⟨Z1129,(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),Z1129,Z1129⟩,⟨Z1943,(zp false [53,54] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨(R u120 Z2819 120),(R (zp false [17,33,39] [] 0 0 (by decide)) u104 104),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z477,(R (R (zp true [31,47] [32] 0 0 (by decide)) u96 96) u112 112),Z477,Z477⟩,⟨Z1255,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1255,Z1255⟩,⟨Z2206,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Z2206,Z2206⟩,(R u92 (zu 59 1 [51,43,27] (by decide)) 92)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(zp true [7,38,62] [] 0 0 (by decide)),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u92 Z1447 92),(zp false [5,24] [46] 0 1 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk45.2.2.1.1.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z828 u96 96) u112 112),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1496,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1496,Z1496⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,23,39] [] 0 0 (by decide)) u104 104),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z176,(zb 41 4 (by decide)),Z176,Z176⟩,⟨(R u92 Z1023 92),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1779,(zp false [20,33] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨(R u120 Z2661 120),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u87 Z336 87),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1176 87),(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1992 u104 104),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [47,62] [16] 0 0 (by decide)) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1307,(zp true [35,37,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z35,(zb 20 3 (by decide)),Z35,Z35⟩,⟨Z906,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨(R (R Z1567 u96 96) u126 126),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 48 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1065 u23 23),(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1850,(zp false [23,33] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zp true [21,37] [16] 1 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1192 87),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2047 u104 104),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2987,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [7,19,38] [] 0 0 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1345 92),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk107.2.1.2.1.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 26 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z944,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z944,Z944⟩,⟨(R Z1594 u23 23),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z255,(zb 57 0 (by decide)),Z255,Z255⟩,⟨Z1105,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1105,Z1105⟩,⟨Z1887,(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),Z1887,Z1887⟩,⟨(R u120 Z2773 120),(zp false [17,23,51] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z405 u104 104),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u92 Z1387 92),(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 33 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z993,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z993,Z993⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [18,20] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 62 4 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1133,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1133,Z1133⟩,⟨Z1956,(zp false [3,5,33] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z485,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z485,Z485⟩,⟨Z1267,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1267,Z1267⟩,⟨bk43.1.2.2.1.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨Z724,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z724,Z724⟩,⟨(R u92 Z1454 92),(zp false [5,30] [46] 0 1 (by decide)),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [9,17,23] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 17 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1500,(zp false [9,20] [46] 0 1 (by decide)),Z1500,Z1500⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u30 30),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z182,(zb 44 1 (by decide)),Z182,Z182⟩,⟨Z1027,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1027,Z1027⟩,⟨Z1784,(zp false [20,51] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R u120 Z2667 120),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z348,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),Z348,Z348⟩,⟨(R u87 Z1180 87),(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1996,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z1996,Z1996⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [20,24,39] [] 0 0 (by decide)) u104 104),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,11,41] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1327,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1327,Z1327⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,24,39] [] 0 0 (by decide)) u104 104),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u64 (R u62 (zu 63 0 [62,61,59] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 23 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z921,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z921,Z921⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨Z2522,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),Z2522,Z2522⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 51 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u87 Z1071 87),(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1859,(zp false [23,53] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z382,(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),Z382,Z382⟩,⟨(R u87 Z1196 87),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2053,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),Z2053,Z2053⟩,⟨(R Z2995 u126 126),(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u92 Z599 92),(zp true [7,21,25] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1349 92),(zp false [3,9] [46] 0 1 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2294 u112 112),(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(zb 0 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 28 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z960,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1611,(zp false [17,20] [40] 1 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z262,(m.conC 2 (by decide)),Z262,Z262⟩,⟨Z1114,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z1114,Z1114⟩,⟨bk45.1.1.2.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2809 u23 23) u56 56),(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u87 Z1230 87),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2177,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),Z2177,Z2177⟩,⟨Z3052,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u104 104),Z3052,Z3052⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1392 92),(zp false [5,6] [46] 0 1 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 35 2 (by decide)),Z158,Z158⟩,⟨Z1001,(zp true [14,25,28] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1731,(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),Z1731,Z1731⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1137,(zp true [21,28,62] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z1964,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),Z1964,Z1964⟩,⟨(R u120 Z2870 120),(zp false [18,24,51] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z501,(R (zp true [35,47] [16] 1 0 (by decide)) u112 112),Z501,Z501⟩,⟨Z1279,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1279,Z1279⟩,⟨(R u43 Z2225 43),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk109.2.2.2.2.1⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u92 Z1461 92) u96 96),(zp false [5,54] [46] 0 1 (by decide)),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u62 bk45.2.2.1.2.1 62),(zp false [9,17,51] [] 0 0 (by decide)),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,(zb 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 13 4 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z773,(zp true [11,21,26] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1466,(zp false [6,20] [46] 0 1 (by decide)),Z1466,Z1466⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,18,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z164,(zb 37 3 (by decide)),Z164,Z164⟩,⟨Z1016,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1016,Z1016⟩,⟨Z1756,(zp false [18,57] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨(R Z2649 u56 56),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z323 u23 23),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1142,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1142,Z1142⟩,⟨Z1979,(zp false [3,9,24] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R u120 (R Z2889 u104 104) 120),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨Z509,(zp true [37,62] [32] 0 1 (by decide)),Z509,Z509⟩,⟨Z1293,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1293,Z1293⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 18 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,37,41] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1514,(zp false [9,30] [46] 0 1 (by decide)),Z1514,Z1514⟩,⟨bk113.1.1.1.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z188,(zb 47 3 (by decide)),Z188,Z188⟩,⟨(R u92 Z1032 92),(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨bk107.1.1.2.2.1.1,(zp false [20,54] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2674,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z2674,Z2674⟩⟩,⟨⟨Z359,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z359,Z359⟩,⟨(R u87 Z1185 87),(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2018,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2018,Z2018⟩,⟨Z2962,(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),Z2962,Z2962⟩⟩,⟨⟨Z559,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨(R u92 Z1336 92),(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 24 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z929,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1578,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30),Z1578,Z1578⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 53 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1093,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1093,Z1093⟩,⟨Z1873,(R (zp false [29,30] [46] 0 1 (by decide)) u30 30),Z1873,Z1873⟩,⟨Z2744,(zp false [17,18,57] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z391,(zp true [26,28] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1201,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1201,Z1201⟩,⟨Z2062,(zp false [3,23,30] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [24,39,51] [] 0 0 (by decide)) u104 104),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u92 Z608 92),(zp true [7,25,28] [] 0 0 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1358,(zp false [3,20] [40] 1 0 (by decide)),Z1358,Z1358⟩,⟨bk45.1.2.1.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 31 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u87 Z979 87),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1616 87),(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2575,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z273,(zb 61 0 (by decide)),Z273,Z273⟩,⟨Z1126,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1126,Z1126⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [39,57] [46] 0 1 (by decide)) u104 104),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2816 120),(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z471,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z471,Z471⟩,⟨(R u120 Z1243 120),(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2203,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),Z2203,Z2203⟩,⟨(R u92 Z3087 92),(R (zp false [33,39,57] [] 0 0 (by decide)) u104 104),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1441 92),(zp false [5,20] [40] 1 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 14 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z808,(zp true [11,25,62] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1493,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),Z1493,Z1493⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,23,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z172,(zb 41 1 (by decide)),Z172,Z172⟩,⟨(R u92 Z1020 92),(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1774,(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),Z1774,Z1774⟩,⟨(R Z2654 u56 56),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z333,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),Z333,Z333⟩,⟨Z1146,(zp true [21,35,41] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨Z1989,(zp false [3,9,53] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨Z2893,(zp false [18,33,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [41,62] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1304,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1304,Z1304⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 20 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z899,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z899,Z899⟩,⟨Z1518,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1518,Z1518⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z192,(zb 48 1 (by decide)),Z192,Z192⟩,⟨Z1042,(zp true [19,25,41] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1837,(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),Z1837,Z1837⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u104 104),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z366,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),Z366,Z366⟩,⟨(R u87 Z1189 87),(zp true [25,35,37] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2043 u104 104),(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2976,(zp false [23,24,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [7,19,21] [] 0 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1341,(zp true [38,59,62] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk43.2.2.1.1.1,(zp false [6,9,18] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 25 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z933,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z933,Z933⟩,⟨Z1585,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z1585,Z1585⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z244,(m.conC 3 (by decide)),Z244,Z244⟩,⟨Z1099,(zp true [19,35,37] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R Z1884 u104 104),(R (zp false [29,51] [46] 0 1 (by decide)) u30 30),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2763 120),(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z402 u104 104),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1218,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1218,Z1218⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [29,30,53] [] 0 0 (by decide)) u30 30),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z613,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z613,Z613⟩,⟨(R Z1382 u28 28),(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z989,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z989,Z989⟩,⟨(R u64 Z1634 64),(zp false [17,53] [46] 0 1 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z286,(zb 61 5 (by decide)),Z286,Z286⟩,⟨Z1130,(zp true [21,25,37] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1946,(zp false [53,57] [46] 0 1 (by decide)),Z1946,Z1946⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z478,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),Z478,Z478⟩,⟨Z1258,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1258,Z1258⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1448 92),(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1497,(zp false [9,17] [46] 0 1 (by decide)),Z1497,Z1497⟩,⟨bk49.1.1.1.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z178,(zb 41 5 (by decide)),Z178,Z178⟩,⟨(R u92 Z1024 92),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1780,(zp false [20,33] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨Z2662,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),Z2662,Z2662⟩⟩,⟨⟨(R u87 Z340 87),(zp true [14,28] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1177 87),(zp true [25,26,28] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1993 u104 104),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,51,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1315,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1315,Z1315⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 20 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z907,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z907,Z907⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 51 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1067,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1067,Z1067⟩,⟨Z1853,(zp false [23,33] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zp true [21,37] [32] 0 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1193 87),(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2048,(zp false [3,17,57] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2988,(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),Z2988,Z2988⟩⟩,⟨⟨(R u92 Z594 92),(zp true [7,19,41] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1346 92),(zp false [6] [40,46] 0 1 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 28 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z957 u23 23),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96) u112 112),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1596 u23 23),(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z256,(zb 57 3 (by decide)),Z256,Z256⟩,⟨Z1107,(zp true [19,37,41] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R Z1888 u104 104),(R (zp false [29,57] [46] 0 1 (by decide)) u30 30),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2776 120),(zp false [17,23,57] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z406,(zp true [28,35] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R (R Z1225 u23 23) u56 56),(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2155,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z2155,Z2155⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u92 Z1388 92),(zp false [3,51] [46] 0 1 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk109.2.1.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z995,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [18,20] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z295 u78 78),(zp true [7,28] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1134,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1134,Z1134⟩,⟨Z1957,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z1957,Z1957⟩,⟨(R u87 Z2828 87),(zp false [18,23,30] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z489,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z489,Z489⟩,⟨Z1275,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1275,Z1275⟩,⟨bk43.1.2.2.1.1,(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1455 92),(zp false [5,33] [46] 0 1 (by decide)),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 17 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1501,(zp false [9,23] [40] 1 0 (by decide)),Z1501,Z1501⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z183,(m.conC 4 (by decide)),Z183,Z183⟩,⟨Z1028,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1028,Z1028⟩,⟨bk43.1.1.2.1.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2668,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩⟩,⟨⟨Z353,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z353,Z353⟩,⟨(R u87 Z1181 87),(R (zp true [25,28,47] [] 0 0 (by decide)) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1999,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z1999,Z1999⟩,⟨Z2942,(R (zp false [20,29,30] [] 0 0 (by decide)) u30 30),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R Z1330 u28 28) u30 30),(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u30 30),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (R u62 (zu 63 0 [62,61,47] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 23 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z922,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),Z922,Z922⟩,⟨Z1572,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1572,Z1572⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 51 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1072 87),(zp true [19,28,62] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1862,(zp false [23,54] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z384,(R (zp true [25,31] [32] 0 1 (by decide)) u96 96),Z384,Z384⟩,⟨(R u87 Z1197 87),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2054,(zp false [3,18,51] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2996,(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),Z2996,Z2996⟩⟩,⟨⟨Z602,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z602,Z602⟩,⟨Z1350,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1350,Z1350⟩,⟨bk45.1.2.2.2.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 30 0 (by decide)),Z87,Z87⟩,⟨(R Z962 u23 23),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1612 87),(zp false [17,20] [46] 0 1 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z267,(m.conC 8 (by decide)),Z267,Z267⟩,⟨Z1122,(zp true [19,38,62] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1913,(R (zp false [33,39] [46] 0 1 (by decide)) u104 104),Z1913,Z1913⟩,⟨(R (R Z2810 u23 23) u56 56),(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [28,62] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u120 (R u87 Z1231 87) 120),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨Z2178,(R (zp false [3,29,57] [] 0 0 (by decide)) u30 30),Z2178,Z2178⟩,⟨(R u64 Z3063 64),(R (R (zp false [29,39,54] [] 0 0 (by decide)) u30 30) u104 104),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,35,37] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1393 92),(zp false [5,9] [46] 0 1 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 35 3 (by decide)),Z159,Z159⟩,⟨Z1002,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1002,Z1002⟩,⟨Z1742,(zp false [18,30] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zp true [11,28] [32] 0 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1138,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1138,Z1138⟩,⟨Z1965,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,⟨(R u120 Z2873 120),(zp false [18,24,57] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z505,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z505,Z505⟩,⟨Z1280,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1280,Z1280⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z750,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z750,Z750⟩,⟨(R (R u92 Z1462 92) u96 96),(zp false [5,57] [46] 0 1 (by decide)),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨bk109.2.1.2.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 13 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
