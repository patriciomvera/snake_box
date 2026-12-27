import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s39858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 936825693676175372) (lf 57349)) (node (lf 10478020865789331144716) (lf 116561319460910) (lf 1071953475719888944) (lf 10478020865789331144716)) (node (lf 105015642841239) (lf 900825483422728220) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288921) (lf 950363984107126792) (lf 6510288921) (lf 6510288921))) (node (node (lf 79790579942186610048679940) (lf 3457327) (lf 765693304540315668) (lf 79790579942186610048679940)) (node (lf 88859811120685952419553314) (lf 774698303697944592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638307647519) (lf 1116979577060163614) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876163) (lf 950373881725190182) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750411) (lf 3440993) (lf 1044949473497514064) (lf 25840603750411)) (node (lf 8633913990596238000266) (lf 8265069165716397735952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 7822257251347178405932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150634525732254580904) (lf 639585917903945736) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 1008889885857701912) (lf 7674638259462424887334) (lf 12013723795)) (node (lf 35737416622125) (lf 9150449835259330035736) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412305) (lf 8265096208204882935862) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007283) (lf 666609714691473420) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1204363) (lf 3457297) (lf 8707800028486463782924) (lf 1204363)) (node (lf 105014166282383) (lf 1116994973108994106) (lf 7231979458684443410482) (lf 105014166282383)) (node (lf 66524816023593) (lf 1008919572671741980) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 950349690858405902) (lf 1007709) (lf 1007709))) (node (node (lf 110511187435657) (lf 3359035) (lf 765703206855852070) (lf 110511187435657)) (node (lf 57727112241189) (lf 9150296708473952649232) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356260913) (lf 864783491727212584) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258181) (lf 1098994318964588586) (lf 7047258181) (lf 7047258181))) (node (node (lf 927828394321764486) (lf 3342701) (lf 6567806592340562624548) (lf 927828394321764486)) (node (lf 33538393350157) (lf 711652307095502872) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 7822347323339725979692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726061) (lf 7674584199774221926408) (lf 15906726061) (lf 15906726061))) (node (node (lf 1677910035) (lf 136350381572124) (lf 7674701309857208188966) (lf 1677910035)) (node (lf 4362477585) (lf 819741997224149020) (lf 4362477585) (lf 4362477585)) (node (lf 123159329751240) (lf 7822347331036307374138) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130743) (lf 6272631652368769122316) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 747675607495917582) (lf 4630814725)) (node (lf 123708011454617) (lf 927851487487967304) (lf 936853181466918972) (lf 123708011454617)) (node (lf 94902964506261946789871642) (lf 774706002426953758) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321693) (lf 116008409333780) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624254603) (lf 3227973) (lf 1062942981286101034) (lf 13624254603)) (node (lf 57728185999369) (lf 8264916043329066860560) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 7600923341861002149928) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 116011630624824) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457605734408) (lf 3424633) (lf 7010564478907416199204) (lf 10035389090457605734408)) (node (lf 130304007577741) (lf 774702701878804504) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 105558217064494) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909417) (lf 7231916385199915925512) (lf 909417) (lf 909417))) (node (node (lf 1253401) (lf 819747502097350696) (lf 8560090984400371990570) (lf 1253401)) (node (lf 11289920815357025861650) (lf 1116985074618007580) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704738771141) (lf 8265069192104676802624) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905708437736) (lf 7674593209172499939340) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 882783596854083598) (lf 10134560903)) (node (lf 10773096719422698307588) (lf 1117015863829921888) (lf 8707800055974254477374) (lf 10773096719422698307588)) (node (lf 35738221912093) (lf 7600896314765679738910) (lf 35738221912093) (lf 35738221912093)) (node (lf 1013430876934635680) (lf 950350791846445092) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 81000834017453136196747268) (lf 3440975) (lf 107762877497400) (lf 81000834017453136196747268)) (node (lf 1044931881915941000) (lf 9150422809263519252496) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6912811079) (lf 927836086473179180) (lf 6912811079) (lf 6912811079)) (node (lf 7047258185) (lf 1044951125180874820) (lf 7047258185) (lf 7047258185))) (node (node (lf 114910844559501) (lf 954852740864573456) (lf 8560145024297365651492) (lf 114910844559501)) (node (lf 61026184060943) (lf 1116976278525034520) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405532717199) (lf 7084387493895012302902) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 7674728314962298044424) (lf 1990771) (lf 1990771))) (node (node (lf 972865490711134356) (lf 864785690951942188) (lf 8707718980185845383210) (lf 972865490711134356)) (node (lf 134152365310100) (lf 116553870065692) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023641) (lf 1008922871206674508) (lf 2023641) (lf 2023641)) (node (lf 1949886) (lf 792710503989641228) (lf 1949886) (lf 1949886))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 936825693676208140) (lf 155655)) (node (lf 85837127663780156267462668) (lf 837769597188259894) (lf 7674728336952530599984) (lf 85837127663780156267462668)) (node (lf 855784546461073558) (lf 1008911876090232860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272277) (lf 1062965519663857672) (lf 15101272277) (lf 15101272277))) (node (node (lf 79791760605869320014209030) (lf 3309873) (lf 1062930883168141332) (lf 79791760605869320014209030)) (node (lf 100616656707719) (lf 864770297587531792) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691405471) (lf 9150539910550412492830) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892547) (lf 1098994318696153126) (lf 1892547) (lf 1892547))) (node (node (lf 81605370651179753903570950) (lf 3539297) (lf 1062977066146562152) (lf 81605370651179753903570950)) (node (lf 33538393350187) (lf 9150593946049359642640) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035271) (lf 864785691555921964) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 747685508200841224) (lf 7315742763) (lf 7315742763))) (node (node (lf 46731190542357) (lf 107213658325020) (lf 7674647266661679644710) (lf 46731190542357)) (node (lf 26941189333009) (lf 954846689524023320) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535388905489) (lf 864793388137316410) (lf 44535388905489) (lf 44535388905489)) (node (lf 2040053) (lf 792721504743063564) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597587) (lf 3195157) (lf 738678309348737038) (lf 1597587)) (node (lf 855771900802187414) (lf 105564055633984) (lf 8560226096787239862322) (lf 855771900802187414)) (node (lf 11511308769138242404392) (lf 1117015860944044060) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1007643) (lf 116008006647822) (lf 1007643) (lf 1007643))) (node (node (lf 7379382255801213173892) (lf 3277117) (lf 936839992696242214) (lf 7379382255801213173892)) (node (lf 31338833174537) (lf 6862945479326081286160) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738222010417) (lf 6863008542915004121128) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693605) (lf 950373882396278832) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854093) (lf 3408241) (lf 7674611236765148987428) (lf 26939175854093)) (node (lf 59927477723173) (lf 7822131139562495524888) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769480) (lf 9150539918246993887276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960527) (lf 747672308692598792) (lf 7449960527) (lf 7449960527))) (node (node (lf 2080563207) (lf 878296495940796446) (lf 6567833617236861780010) (lf 2080563207)) (node (lf 106114751766673) (lf 927828389891653660) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329702032) (lf 9150539925943575281722) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023607) (lf 738667308729532428) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 6494019603950962294798) (lf 13221568645)) (node (lf 1008911880453079192) (lf 116559171977292) (lf 936856480001851452) (lf 1008911880453079192)) (node (lf 105015911276715) (lf 819741997224280094) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 1044951121959649300) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476885643) (lf 3375433) (lf 96767761154096) (lf 11476885643)) (node (lf 97318121824393) (lf 954842291477266448) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412161093) (lf 9150485872852442087464) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 134154579509304) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059469) (lf 3187075) (lf 855774093315080228) (lf 114908697059469)) (node (lf 1062946280693907596) (lf 774702703892070424) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114897932) (lf 1116998268757737518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449747505) (lf 74770817679368) (lf 7449747505) (lf 7449747505))) (node (node (lf 10330573011789929414664) (lf 878307491728326696) (lf 936842186350592042) (lf 10330573011789929414664)) (node (lf 16308986035) (lf 864785690750451740) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834406036) (lf 9150593972437638709312) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905574121688) (lf 6494019602851450667020) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 1071934784022216718) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 5829855753602429288464) (lf 8781587035567761784900) (lf 10773348923200854310916)) (node (lf 1423171021246398492) (lf 7379562407478526738462) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 843877) (lf 116009483042852) (lf 843877) (lf 843877))) (node (node (lf 774698310208405636) (lf 3391829) (lf 130852622024760) (lf 774698310208405636)) (node (lf 58827831894059) (lf 7822284257551779889168) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512007) (lf 6863008545114027376684) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 1099005866588143720) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114910844690577) (lf 1116982327450206224) (lf 8707908128071660404772) (lf 114910844690577)) (node (lf 34637770743823) (lf 8264961083723387158552) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071971074416656526) (lf 7379562420672666271798) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880243) (lf 9002947931467330224136) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 954857689941966892) (lf 8707800044979138199594) (lf 1269787)) (node (lf 34638441930803) (lf 864791188308672540) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728663) (lf 9150539936938691559502) (lf 1728663) (lf 1728663)) (node (lf 8120967233) (lf 8560081960708442816524) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 1098955282677465100) (lf 1138821)) (node (lf 10551960982613777399830) (lf 1008913531129298998) (lf 8781587024572645507120) (lf 10551960982613777399830)) (node (lf 1107989974220062870) (lf 954873077803057180) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272265) (lf 950349690724188172) (lf 15101272265) (lf 15101272265))) (node (node (lf 110510650499207) (lf 3359031) (lf 792723705108496420) (lf 110510650499207)) (node (lf 1035927981128999074) (lf 954842291477118992) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953575583) (lf 6862963506918730334248) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 116009885728810) (lf 1925283) (lf 1925283))) (node (node (lf 113809185431691) (lf 3309923) (lf 6494001601647080685604) (lf 113809185431691)) (node (lf 24741897609229) (lf 819738698689249304) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 9150449846254446313516) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 87970057519112) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981046451145187332) (lf 107214597963804) (lf 855775192826708006) (lf 10182981046451145187332)) (node (lf 3288719377) (lf 8265069170114444247064) (lf 3288719377) (lf 3288719377)) (node (lf 6510223433) (lf 9150449853951027707962) (lf 6510223433) (lf 6510223433)) (node (lf 2007269) (lf 855771899526365196) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 936836692953399310) (lf 1409359877)) (node (lf 88521357598865) (lf 954870336271843392) (lf 114354578489400) (lf 88521357598865)) (node (lf 1531963) (lf 7379454321087469649950) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 1044951121556996110) (lf 1810587) (lf 1810587))) (node (node (lf 7379454317793767399556) (lf 3375425) (lf 792727003643379754) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 8264898028930557345808) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 9150404808059149271080) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 116010422599730) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398543) (lf 3178869) (lf 792723698129174564) (lf 44533509398543)) (node (lf 97318390292645) (lf 756688303369289752) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181279307) (lf 954863182198259758) (lf 7181279307) (lf 7181279307)) (node (lf 13503516619794991923246) (lf 6494019600652427411464) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268893319) (lf 1008895937332641822) (lf 7674638261661448142890) (lf 10268893319)) (node (lf 97318323159184) (lf 774711497837576220) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728707) (lf 7822320312737077985344) (lf 1728707) (lf 1728707)) (node (lf 8121131113) (lf 8560027917512914272268) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 792711603501269006) (lf 11074183301)) (node (lf 319523) (lf 136352529055820) (lf 1062963868517138492) (lf 319523)) (node (lf 104466155454634) (lf 1008893184392413214) (lf 104466155454634) (lf 104466155454634)) (node (lf 778319) (lf 116009483894820) (lf 778319) (lf 778319))) (node (node (lf 42333143932939) (lf 3375437) (lf 1044931881311469616) (lf 42333143932939)) (node (lf 128104984289445) (lf 819734302119346192) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377215173) (lf 8265096200508301541416) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 127557509644348) (lf 15638257863) (lf 15638257863))) (node (node (lf 97317584773263) (lf 3211649) (lf 855774093315112996) (lf 97317584773263)) (node (lf 34637904994347) (lf 9150359763266782461976) (lf 34637904994347) (lf 34637904994347)) (node (lf 100948774286038799349235726) (lf 116553870311470) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 893009) (lf 1098953083654176776) (lf 893009) (lf 893009))) (node (node (lf 88520954929301) (lf 1116985077504344104) (lf 882798990016872490) (lf 88520954929301)) (node (lf 8929061901273685835922) (lf 954857684640038940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974937) (lf 7822347338732888768584) (lf 974937) (lf 974937)) (node (lf 16376496348) (lf 7010528436916257636364) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 8781713106670514438158) (lf 7305658333200028598407)) (node (lf 11342749829) (lf 7084234350616960499728) (lf 11342749829) (lf 11342749829)) (node (lf 35738356244527) (lf 8265006123018195828766) (lf 35738356244527) (lf 35738356244527)) (node (lf 876647) (lf 1044951123033391140) (lf 876647) (lf 876647))) (node (node (lf 94567463469188) (lf 3359063) (lf 114359947362364) (lf 94567463469188)) (node (lf 90068884532266470469812234) (lf 7600959357463881646096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 7600878308063751618604) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 6272523563778688778248) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7674638256168252850316) (lf 878294296514854936) (lf 7231889380094826070054) (lf 7674638256168252850316)) (node (lf 61027123585063) (lf 7822257240352062128152) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523156041) (lf 8265006136212335362102) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528306045013) (lf 6272532573176966791180) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3959676955) (lf 1116987276527599660) (lf 882802288551723056) (lf 3959676955)) (node (lf 34638307680295) (lf 1008906378532012060) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108004269683425430) (lf 950340894362599432) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3187075) (lf 801717703244398604) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 7674728317161321299980) (lf 1138823)) (node (lf 88521357615247) (lf 954865386523361338) (lf 855781789896507442) (lf 88521357615247)) (node (lf 31339772715033) (lf 116553870311452) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564270233) (lf 116007872462860) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432581) (lf 3211577) (lf 936838893184614436) (lf 84122371432581)) (node (lf 1384489) (lf 6715326490739862650896) (lf 1384489) (lf 1384489)) (node (lf 12819292319) (lf 7822194198753371848744) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 1044928579018317866) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 711647915559436422) (lf 3309929) (lf 7010510435711887654948) (lf 711647915559436422)) (node (lf 59926403964941) (lf 1008889885857382424) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668971721) (lf 927836086473424940) (lf 128107668971721) (lf 128107668971721)) (node (lf 1071986469458493610) (lf 6493992579054663139336) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14295441557) (lf 10939367452) (lf 936839987327369254) (lf 14295441557)) (node (lf 3288702993) (lf 9150593950447406153752) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573321) (lf 927843783054819386) (lf 123709085573321) (lf 123709085573321)) (node (lf 13798705064518622167094) (lf 1062937482385784844) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 2483134469) (lf 3473689) (lf 6493992582353198022670) (lf 2483134469)) (node (lf 123705863954577) (lf 1008913531800387648) (lf 936853181466918968) (lf 123705863954577)) (node (lf 33539064422427) (lf 9150341752166807830558) (lf 33539064422427) (lf 33539064422427)) (node (lf 120960373571738) (lf 950352989795991572) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 2885804043) (lf 3522881) (lf 855777398426681386) (lf 2885804043)) (node (lf 57727112224777) (lf 6862963493724590800912) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953567392) (lf 8264979106917989695528) (lf 12953567392) (lf 12953567392)) (node (lf 16443613413) (lf 1062965522482430002) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398537) (lf 3309941) (lf 8560081973902582349860) (lf 44533509398537)) (node (lf 130303739125925) (lf 7379454317788934766616) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 954865381221548078) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976937) (lf 7674611221371986198536) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671546503) (lf 1116979577060089886) (lf 9002803834970951778346) (lf 10671546503)) (node (lf 1466419) (lf 864783491727163420) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 954868679756578880) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643491687329514818043960) (lf 6272640659568023879692) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 8707655914397899292686) (lf 1006706695)) (node (lf 1368227) (lf 1008922877850550356) (lf 1099005860212703292) (lf 1368227)) (node (lf 855786745484361882) (lf 7822239229252087496734) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517712) (lf 116010423418930) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932933) (lf 3490125) (lf 97867272749106) (lf 42333143932933)) (node (lf 1044931881915957412) (lf 7084387473004291375120) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1026930679425286276) (lf 837764092583591980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 950367286265937982) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316510998665) (lf 774708755769425936) (lf 1062939679261163556) (lf 97316510998665)) (node (lf 26941189316623) (lf 83567984361496) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 1117005965339246638) (lf 114912858300559) (lf 114912858300559)) (node (lf 860209) (lf 1044909887320457224) (lf 860209) (lf 860209))) (node (node (lf 119307817394325) (lf 878301994438541356) (lf 1071950177185005610) (lf 119307817394325)) (node (lf 16443023509) (lf 102258474074140) (lf 16443023509) (lf 16443023509)) (node (lf 974871) (lf 9150593976835685220424) (lf 974871) (lf 974871)) (node (lf 16376496348) (lf 8707628891700623392780) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 22541666230281) (lf 3375405) (lf 87970862792724) (lf 22541666230281)) (node (lf 8412490009117514285188) (lf 8264825971336519286800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356146207) (lf 9150485867354883948574) (lf 35738356146207) (lf 35738356146207)) (node (lf 106994141370981130044981282) (lf 950357389050527782) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25839664226311) (lf 3391835) (lf 134151156957244) (lf 25839664226311)) (node (lf 129205167022219) (lf 954842291477512208) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729259970569) (lf 7084387488397454164012) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 7231754255613330292744) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82814444134824463330082835) (lf 864780748853870616) (lf 6567833615037838524454) (lf 82814444134824463330082835)) (node (lf 91277957943850287122169870) (lf 864774696439644184) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412361) (lf 1008906378532192310) (lf 53331750412361) (lf 53331750412361)) (node (lf 1675405039932047444) (lf 8781289767206029213708) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 12550627467) (lf 105564055535662) (lf 882802288551755824) (lf 12550627467)) (node (lf 93696104703966975552176150) (lf 927843783054671900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901717) (lf 950352988990685192) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 8560090967907697573900) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 1044912086343680012) (lf 90117)) (node (lf 10478164980977407000588) (lf 123156241842222) (lf 1098975073886765104) (lf 10478164980977407000588)) (node (lf 135802505322675) (lf 105558217064476) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901705) (lf 950367282642059272) (lf 8120901705) (lf 8120901705))) (node (node (lf 79791760533807327459983364) (lf 3522863) (lf 7010528441314304147476) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 79167924437008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11732417495893935570990) (lf 7822347315643144585246) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1876131) (lf 1044951123167608870) (lf 1876131) (lf 1876131))) (node (node (lf 43433863536647) (lf 3473761) (lf 1062963872007028816) (lf 43433863536647)) (node (lf 1053944578863022218) (lf 9150512881256066826256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485861384) (lf 8264979109117012951084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117020816129196200) (lf 7674485120582419595272) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7748434236364146507923) (lf 1008913529116033048) (lf 8560081975002093977638) (lf 7748434236364146507923)) (node (lf 26941189365777) (lf 7822320290746845429784) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436465169) (lf 9150539923744552026166) (lf 5436465169) (lf 5436465169)) (node (lf 16443662549) (lf 738678309214519308) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1335435) (lf 3522833) (lf 8707908114877520871436) (lf 1335435)) (node (lf 105014032031887) (lf 1116999922454822970) (lf 7674701316454277955634) (lf 105014032031887)) (node (lf 66524816023577) (lf 1117005965339246620) (lf 66524816023577) (lf 66524816023577)) (node (lf 761883) (lf 950350790370050062) (lf 761883) (lf 761883))) (node (node (lf 110512261177481) (lf 3178813) (lf 792724804620124198) (lf 110512261177481)) (node (lf 31339370061863) (lf 6346436645261274316816) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592317) (lf 900812289283047464) (lf 4362592317) (lf 4362592317)) (node (lf 7047258149) (lf 950357389721616432) (lf 7047258149) (lf 7047258149))) (node (node (lf 927828394254614662) (lf 3285391) (lf 765702100364902436) (lf 927828394254614662)) (node (lf 59927477755949) (lf 7084261376612771282968) (lf 59927477755949) (lf 59927477755949)) (node (lf 7969930299079227113608) (lf 8265069181109560524844) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676909) (lf 8560027915313891016712) (lf 15906676909) (lf 15906676909))) (node (node (lf 2080579607) (lf 136352529055772) (lf 8560172046994641551398) (lf 2080579607)) (node (lf 91880723694654925561987088) (lf 864777994168942620) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912791167120) (lf 8265069188806141919290) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023667) (lf 6493992581253686394892) (lf 2023667) (lf 2023667)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 7674593210272011567118) (lf 9463472261)) (node (lf 123708011454609) (lf 1008916280780783688) (lf 1044939574134423612) (lf 123708011454609)) (node (lf 94905178124558541550665770) (lf 7822194193255813709854) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 950363984912433172) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3260741) (lf 1098971778305130538) (lf 10403045515)) (node (lf 97318121824421) (lf 9150359758868735950864) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 7822284270745919422504) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 127557509644344) (lf 15369543845) (lf 15369543845))) (node (node (lf 79724190736521) (lf 3449251) (lf 7674647265562168016932) (lf 79724190736521)) (node (lf 130303739076749) (lf 6715389545532692463640) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 927847081589604398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944113) (lf 7674638242969750470664) (lf 7449944113) (lf 7449944113))) (node (node (lf 31337759301641) (lf 878301994170105896) (lf 8707664936990316838954) (lf 31337759301641)) (node (lf 12550856883) (lf 94561087356956) (lf 12550856883) (lf 12550856883)) (node (lf 134704470204565) (lf 9150512907644345892928) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708437720) (lf 8560036924712169029644) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 936826793187835918) (lf 11208302727)) (node (lf 10773348923201055662114) (lf 1117015860944044099) (lf 8781587032269226901566) (lf 10773348923201055662114)) (node (lf 11658630518499585654812) (lf 7822257243650597011486) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 123709823844512) (lf 950352990869733412) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 81000834017453136398098436) (lf 3457359) (lf 114359947362360) (lf 81000834017453136398098436)) (node (lf 1400875) (lf 7379562399781945344016) (lf 1400875) (lf 1400875)) (node (lf 4899528711) (lf 954857684640055340) (lf 4899528711) (lf 4899528711)) (node (lf 8121032777) (lf 1071972723750453328) (lf 8121032777) (lf 8121032777))) (node (node (lf 97317584773257) (lf 954870333050617872) (lf 8707718976887310499876) (lf 97317584773257)) (node (lf 34637770743847) (lf 6863008534118911098904) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532684431) (lf 7822257256844736544822) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 8560226073697495678984) (lf 7852679219) (lf 7852679219))) (node (node (lf 972861642219094152) (lf 878307491996762156) (lf 7674728333653995716650) (lf 972861642219094152)) (node (lf 134152365310100) (lf 123151745138716) (lf 134152365310100) (lf 134152365310100)) (node (lf 1777815) (lf 1117009263874179148) (lf 1777815) (lf 1777815)) (node (lf 16510730430) (lf 792710504258076684) (lf 16510730430) (lf 16510730430))))) (node (node (node (node (lf 155659) (lf 3326217) (lf 1044912086343712780) (lf 155659)) (node (lf 10478164998020038557708) (lf 878304194132918326) (lf 8560172052492199690288) (lf 10478164998020038557708)) (node (lf 1107989974220161190) (lf 1116998268757737500) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368585) (lf 1071972718918615048) (lf 14564368585) (lf 14564368585))) (node (node (lf 79791760605869320014209028) (lf 3162419) (lf 8560172037099036901396) (lf 79791760605869320014209028)) (node (lf 127005875314855) (lf 900799095143366672) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575611) (lf 9150593953745941037086) (lf 12953575611) (lf 12953575611)) (node (lf 1892515) (lf 950356289807319082) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723237347941498886) (lf 3162467) (lf 1071984265401319528) (lf 81605370723237347941498886)) (node (lf 26941055131661) (lf 756688302966538264) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 7600923344060025405484) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 765699906710355976) (lf 7449960491) (lf 7449960491))) (node (node (lf 46731190509573) (lf 94568939094044) (lf 8560090982201348735014) (lf 46731190509573)) (node (lf 3288719401) (lf 1008889885857775640) (lf 3288719401) (lf 3288719401)) (node (lf 6510223437) (lf 7600923351756606799930) (lf 6510223437) (lf 6510223437)) (node (lf 16712114405) (lf 801728703997820940) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 792721504877281294) (lf 7158066364012550996100)) (node (lf 855771900802187406) (lf 107215269232704) (lf 8707800049377184710706) (lf 855771900802187406)) (node (lf 11511308769138242404376) (lf 6346436652957855711262) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 104576584825608356753915930) (lf 116008006680590) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454313395251101828) (lf 3309885) (lf 1044926383753330726) (lf 7379454313395251101828)) (node (lf 57728185999399) (lf 7084306408210998558736) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362575929) (lf 7084369471799921393704) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 1044951123838697520) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898509) (lf 3457393) (lf 8560054952304818077732) (lf 44531361898509)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 9150593961442522431532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927759) (lf 747672308961034248) (lf 7449927759) (lf 7449927759))) (node (node (lf 3691241495) (lf 107212987285534) (lf 792726996664057898) (lf 3691241495)) (node (lf 106114751733905) (lf 954849988058529820) (lf 106114751733905) (lf 106114751733905)) (node (lf 696403) (lf 9150593969139103825978) (lf 696403) (lf 696403)) (node (lf 16577781943) (lf 7010501415318493364236) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 765690005736996878) (lf 10000375941)) (node (lf 1008911880453079184) (lf 116561319460940) (lf 1044942872669356092) (lf 1008911880453079184)) (node (lf 105015911276699) (lf 837756396002197534) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843421) (lf 1062965520469164052) (lf 1843421) (lf 1843421))) (node (node (lf 13624500363) (lf 3408201) (lf 855780696961564720) (lf 13624500363)) (node (lf 128104984289447) (lf 1008885487811018768) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 954855485617045544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 116011227922492) (lf 6912794663) (lf 6912794663))) (node (node (lf 88520417992841) (lf 3219847) (lf 936838887815708708) (lf 88520417992841)) (node (lf 1062944631225090188) (lf 7600833261072361553944) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 954873077803057198) (lf 1695823) (lf 1695823)) (node (lf 893033) (lf 855758700152291336) (lf 893033) (lf 893033))) (node (node (lf 10330573028832560988180) (lf 954870334661230632) (lf 1062942977796014122) (lf 10330573028832560988180)) (node (lf 16308920467) (lf 900814488306286620) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 927851479636213832) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8255332411) (lf 6567806579146423091212) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 7674701296663068655630) (lf 13355835527)) (node (lf 11611218085) (lf 6198790635077291409424) (lf 9003056050843736145988) (lf 11611218085)) (node (lf 1423172670715166748) (lf 864777994974527518) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 876645) (lf 116009483075620) (lf 876645) (lf 876645))) (node (node (lf 79174300680324) (lf 3424597) (lf 134151156957240) (lf 79174300680324)) (node (lf 90067113590792198824411146) (lf 8265006115321614434320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503843527) (lf 7084369473998944649260) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 720652915320127496) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 6493974569610265067656) (lf 1116999919636250640) (lf 6494019617145101828134) (lf 6493974569610265067656)) (node (lf 61027123585067) (lf 9150404799263056248856) (lf 61027123585067) (lf 61027123585067)) (node (lf 1071971074416623758) (lf 864791189114060854) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1108019665060905138) (lf 720654015100207116) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 2080612379) (lf 954870334929666092) (lf 8707908131370195288106) (lf 2080612379)) (node (lf 31339772796967) (lf 100060658843676) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 9150593980134220103758) (lf 2023623) (lf 2023623)) (node (lf 794689) (lf 8707655913298387664908) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 7674701295563557027852) (lf 1204357)) (node (lf 10551960982613777399822) (lf 1116999922186387510) (lf 8781695110963702595632) (lf 10551960982613777399822)) (node (lf 35737953558569) (lf 1008916274136809500) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711950553) (lf 950352989259120652) (lf 16711950553) (lf 16711950553))) (node (node (lf 92919001325703) (lf 3424567) (lf 90170691354660) (lf 92919001325703)) (node (lf 1035920284480454790) (lf 1008885487810871312) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 105015911309471) (lf 7084324435803647606824) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 950363986388828202) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365063) (lf 3342691) (lf 6567788577942053109796) (lf 87420906365063)) (node (lf 59926403964965) (lf 864774695634042904) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 7822320301741961707564) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 936836692550746120) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876947) (lf 107214866432028) (lf 1044926379994841126) (lf 10268876947)) (node (lf 3288703017) (lf 9150512885654113337368) (lf 3288703017) (lf 3288703017)) (node (lf 53331750363153) (lf 7822320309438543102010) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007253) (lf 882793497290637324) (lf 2007253) (lf 2007253)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 1044923084010487822) (lf 2483101701)) (node (lf 106113677910169) (lf 1008911876090232867) (lf 127550328635448) (lf 106113677910169)) (node (lf 34638710399027) (lf 756691603917439006) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 1071972719321268238) (lf 1728715) (lf 1728715))) (node (node (lf 1138699) (lf 3408193) (lf 801734202898137130) (lf 1138699)) (node (lf 57727649128485) (lf 9150341744470226436112) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691323553) (lf 7379535391378320605224) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443580645) (lf 950363986925699122) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175837705) (lf 3195253) (lf 792723698397610020) (lf 26939175837705)) (node (lf 97318390292621) (lf 6715371531134182948888) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772278987) (lf 1008906378532012078) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 765686707202113544) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282175639) (lf 1008913529518686238) (lf 8560081977201117233194) (lf 12282175639)) (node (lf 105564995944592) (lf 92362064068636) (lf 105564995944592) (lf 105564995944592)) (node (lf 1990867) (lf 8265042170506912530496) (lf 1990867) (lf 1990867)) (node (lf 8121131065) (lf 8707601870102859120652) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 792711603769704462) (lf 13221666949)) (node (lf 352291) (lf 1008919579315667022) (lf 1071971067906097212) (lf 352291)) (node (lf 104466155454618) (lf 1116979577059917854) (lf 104466155454618) (lf 104466155454618)) (node (lf 778271) (lf 116009618112550) (lf 778271) (lf 778271))) (node (node (lf 24740957921293) (lf 3391821) (lf 1062946279820984368) (lf 24740957921293)) (node (lf 128104447385737) (lf 7822239221555506102288) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111478853765) (lf 9150539916047970631720) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 129756532932668) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817679) (lf 107212047613968) (lf 882795691481989156) (lf 114909770817679)) (node (lf 26941189349391) (lf 837753097467314200) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 123151745384494) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 892977) (lf 855758700152324104) (lf 892977) (lf 892977))) (node (node (lf 84122774184073) (lf 1116999921246863400) (lf 936842186350624810) (lf 84122774184073)) (node (lf 12013838485) (lf 1008900880973791260) (lf 12013838485) (lf 12013838485)) (node (lf 729111) (lf 8265069196502723313736) (lf 729111) (lf 729111)) (node (lf 1999084) (lf 7231889365801174908940) (lf 1999084) (lf 1999084)))) (node (node (node (lf 1122313) (lf 3260715) (lf 765699907515662356) (lf 1122313)) (node (lf 15369314469) (lf 684626313297985552) (lf 15369314469) (lf 15369314469)) (node (lf 35738356244511) (lf 9150449838557864919070) (lf 35738356244511) (lf 35738356244511)) (node (lf 942183) (lf 1062965521542905892) (lf 942183) (lf 942183))) (node (node (lf 94567664820356) (lf 3424599) (lf 127554087092284) (lf 94567664820356)) (node (lf 90068884532267569981440010) (lf 7822320286348798918672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259986953) (lf 7822239236948668891180) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 6493884492663606050824) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7674638256168252850312) (lf 774708756306296856) (lf 7674611237864660615206) (lf 7674638256168252850312)) (node (lf 61026049777679) (lf 8264979098121896673304) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 9150449851752004452406) (lf 53331750412365) (lf 53331750412365)) (node (lf 1675405039932162148) (lf 6493893502061884063756) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10671579283) (lf 1116999921515298860) (lf 936845484885475376) (lf 10671579283)) (node (lf 93694038668630720082395158) (lf 1116992771199516700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 116009215262728) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 801717703512834060) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 8560172032700990390284) (lf 1204359)) (node (lf 105014166282395) (lf 954870335869190202) (lf 936846584397135922) (lf 105014166282395)) (node (lf 66524279136297) (lf 123151745384476) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711884953) (lf 950373879980359692) (lf 16711884953) (lf 16711884953))) (node (node (lf 92918464454789) (lf 3227961) (lf 1044925284241702948) (lf 92918464454789)) (node (lf 26940786663461) (lf 7084261372214724771856) (lf 26940786663461) (lf 26940786663461)) (node (lf 864796144299327646) (lf 8264916056523206393896) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876069) (lf 1044951123436044330) (lf 1876069) (lf 1876069))) (node (node (lf 7600770206283894702214) (lf 3342697) (lf 8560036937906308562980) (lf 7600770206283894702214)) (node (lf 33538393350181) (lf 1116976278524887064) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311039013001) (lf 954857684640301100) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 738665109437841416) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 116559171977244) (lf 1044926379994873894) (lf 14295408773)) (node (lf 35737416572945) (lf 756691601501437980) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858284177) (lf 954865381221695546) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712130803) (lf 1071944681640542220) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 738668408241160206) (lf 4630618117)) (node (lf 123708011454623) (lf 1116998271643877440) (lf 936856480001851448) (lf 123708011454623)) (node (lf 67624059232299) (lf 774706000413687838) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810525) (lf 950356288330924052) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3547567) (lf 882798996190953514) (lf 9597722763)) (node (lf 31339370061833) (lf 7084324422609508073488) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115624206496) (lf 9150422822457658785832) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676933) (lf 1071972721737187378) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035244958226898321416) (lf 3252619) (lf 8707655926492527198244) (lf 10035244958226898321416)) (node (lf 130303739125901) (lf 7822176175558769311768) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 1008908577555300398) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 8560054936911655288840) (lf 909421) (lf 909421))) (node (node (lf 12282224791) (lf 1116999920575774750) (lf 801734196187250730) (lf 12282224791)) (node (lf 11289668611578869858322) (lf 900812289282998300) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762974726248130400632900) (lf 1008911876090331200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775554793) (lf 6494001588452941152268) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 7674647253467540111374) (lf 2617319431)) (node (lf 1400995) (lf 1117009266760155220) (lf 1071986461069115452) (lf 1400995)) (node (lf 35738222026797) (lf 8264961087021922041886) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890896033) (lf 14161281080) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 42334217805837) (lf 3539277) (lf 97867272781874) (lf 42334217805837)) (node (lf 8560081976655523119240) (lf 837748700628860944) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 864785690750468140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 1044951124778221630) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697043081) (lf 878296495001272336) (lf 1071946878650122276) (lf 114908697043081)) (node (lf 61026184060967) (lf 927825091356901400) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967751) (lf 1008922871206674478) (lf 131405666967751) (lf 131405666967751)) (node (lf 7047094321) (lf 1062924286098374664) (lf 7047094321) (lf 7047094321))) (node (node (lf 119307817394313) (lf 837764099630121004) (lf 1098971775351881770) (lf 119307817394313)) (node (lf 11946721428) (lf 105557411610652) (lf 11946721428) (lf 11946721428)) (node (lf 103367511432038938879508502) (lf 954876376337989708) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577847487) (lf 8781415867995595816972) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 40133852274697) (lf 3457325) (lf 87970862825492) (lf 40133852274697)) (node (lf 1368103) (lf 9150269686876188377104) (lf 1368103) (lf 1368103)) (node (lf 34638576148527) (lf 927828389892030494) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892581) (lf 116009617260582) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 3318163) (lf 936856485370658884) (lf 25840603766799)) (node (lf 837764100167843978) (lf 1008885487811264528) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874249) (lf 7379535393577343860780) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425608) (lf 7674476113383164837896) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 792724797640802342) (lf 10134659219)) (node (lf 91277957943850287122137102) (lf 7600923333064909127704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465225) (lf 1116992771199696950) (lf 5436465225) (lf 5436465225)) (node (lf 16712114419) (lf 720657313635139596) (lf 16712114419) (lf 16712114419))) (node (node (lf 837756402512576650) (lf 107215269134382) (lf 936845484885508144) (lf 837756402512576650)) (node (lf 93696104730989123407757334) (lf 954865381221548060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 950357387037261832) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 8707664920497642422284) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 855760899175579660) (lf 155653)) (node (lf 10478164998020038606868) (lf 123158389325870) (lf 7674701315354766327856) (lf 10478164998020038606868)) (node (lf 100617327796375) (lf 927847081589604380) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 950373879711924232) (lf 5973286937) (lf 5973286937))) (node (node (lf 79791760605864921497911300) (lf 3178801) (lf 792714902304587796) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 819734300642738192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11732417495893935570974) (lf 9150512888952648220702) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1925351) (lf 1062965521677123622) (lf 1925351) (lf 1925351))) (node (node (lf 43433863667727) (lf 3490145) (lf 1071971071261786192) (lf 43433863667727)) (node (lf 1417261) (lf 8265096187314162008080) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 9150422824656682041388) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020815994978472) (lf 7674512142180183867400) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1220629) (lf 1116982327987077144) (lf 8707655927592038826022) (lf 1220629)) (node (lf 3288719405) (lf 8265042148516679974936) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 9150593966940080570422) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712114405) (lf 747685508469276684) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597579) (lf 3522835) (lf 8781695091172493295628) (lf 1597579)) (node (lf 105014031999119) (lf 900825489529700416) (lf 8560145031993947045938) (lf 105014031999119)) (node (lf 66524279021593) (lf 1008922871206674460) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007691) (lf 950352989393338382) (lf 1007691) (lf 1007691))) (node (node (lf 110512261243017) (lf 3195197) (lf 91270202982438) (lf 110512261243017)) (node (lf 26940786663433) (lf 756683905322778640) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356228145) (lf 1008898681950552104) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 116010288349232) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187857) (lf 3342703) (lf 765702100633337892) (lf 1187857)) (node (lf 59926672416781) (lf 711652309108768792) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 9150512896649229615148) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833233580) (lf 8707601867903835865096) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3691192343) (lf 878294296917508126) (lf 8707800042780114944038) (lf 3691192343)) (node (lf 106114751766697) (lf 900806791724777500) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329751184) (lf 9150512904345811009594) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880247) (lf 6567779557548658819084) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 8560036925811680657422) (lf 10000343173)) (node (lf 864779649745617040) (lf 1117002671837872200) (lf 1062953972912341052) (lf 864779649745617040)) (node (lf 94905178124558541550665754) (lf 8264916051025648255006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 950367283447365652) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3293509) (lf 801737501433020464) (lf 11476787339)) (node (lf 92919941079177) (lf 864770297587679248) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663171) (lf 8265006128515753967656) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 129756532932664) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992845) (lf 3506553) (lf 8707664933691781955620) (lf 88520417992845)) (node (lf 792728653582860428) (lf 7084324427007554584600) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827885064449117683724) (lf 954868679756480558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909393) (lf 8560081958509419560968) (lf 909393) (lf 909393))) (node (node (lf 31337759285257) (lf 837761900606865448) (lf 93462515351594) (lf 31337759285257)) (node (lf 12282388627) (lf 819749693805658140) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 8265096213702441074752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 8707610877302113878028) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 1044913185855340558) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 1117015865977405536) (lf 8560226106682844512324) (lf 88255274378863047984037892)) (node (lf 1423172670715281452) (lf 8264979101420431556638) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 123709823778976) (lf 950356289404665892) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 95117487743115) (lf 3539279) (lf 127554087092280) (lf 95117487743115)) (node (lf 32438747504683) (lf 864770298393133072) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181639) (lf 1008900880973807660) (lf 13893181639) (lf 13893181639)) (node (lf 8121032745) (lf 1062977069569114216) (lf 8121032745) (lf 8121032745))) (node (node (lf 114909770817673) (lf 1008895936393117712) (lf 8560226089090658467876) (lf 114909770817673)) (node (lf 25841409253391) (lf 7084369463003828371480) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071971074416656582) (lf 8264979114614571089974) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8255365235) (lf 8707800026287440527368) (lf 8255365235) (lf 8255365235))) (node (node (lf 972865490711134344) (lf 94568939356204) (lf 8560172049193664806954) (lf 972865490711134344)) (node (lf 16375906452) (lf 136347495284764) (lf 16375906452) (lf 16375906452)) (node (lf 1728711) (lf 1117015860944044108) (lf 1728711) (lf 1728711)) (node (lf 991329) (lf 7231916387398939181068) (lf 991329) (lf 991329))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 1062926485121630220) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 864791194952532022) (lf 8781532981377116962864) (lf 1302559)) (node (lf 1107989974220161174) (lf 109956263641116) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885013) (lf 950337596096102412) (lf 16711885013) (lf 16711885013))) (node (node (lf 84122371432583) (lf 3195187) (lf 747687708834709540) (lf 84122371432583)) (node (lf 127004935774343) (lf 79169937702928) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115691372703) (lf 774711497971826728) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990891) (lf 950357389318963242) (lf 1990891) (lf 1990891))) (node (node (lf 81605370723245044522893318) (lf 3228003) (lf 1071986464424575084) (lf 81605370723245044522893318)) (node (lf 59926672416811) (lf 774702701744455704) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147913) (lf 7822284272944942678060) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 792721504474628104) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182728842672787832836) (lf 107213926793244) (lf 8707664934791293583398) (lf 10182728842672787832836)) (node (lf 35737416622097) (lf 1116976278525280280) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 7822284280641524072506) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712114389) (lf 87970325921804) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1089541) (lf 3277077) (lf 87970460139534) (lf 1089541)) (node (lf 855771900802154638) (lf 927848738507571264) (lf 8707908135768241799218) (lf 855771900802154638)) (node (lf 11511308765289750265880) (lf 6862945487022662680606) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810643) (lf 950363984509779982) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793297612932) (lf 3162431) (lf 1062940782262845478) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 756683907336044560) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575921) (lf 7379517376979811090472) (lf 4362575921) (lf 4362575921)) (node (lf 7852564517) (lf 1071972721602969648) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854089) (lf 3482023) (lf 8707628904894762926116) (lf 26939175854089)) (node (lf 59927477723149) (lf 9150296712871999160344) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663051) (lf 837769590141796398) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 7674593206973476683784) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893331) (lf 878304192522305566) (lf 792726996932493354) (lf 10268893331)) (node (lf 864788446778294416) (lf 1008893184392282140) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 679955) (lf 900825483691229248) (lf 679955) (lf 679955)) (node (lf 2039929) (lf 7231862344203410636812) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 765690006005432334) (lf 11074117765)) (node (lf 1008911880453030032) (lf 123158389325900) (lf 1062957271447273532) (lf 1008911880453030032)) (node (lf 105015911211163) (lf 864777994169073694) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810645) (lf 1071972719723921428) (lf 1810645) (lf 1810645))) (node (node (lf 7453250302387237781643) (lf 3424585) (lf 882802294725836848) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 1116971880478523408) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 1008898681950797864) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 116011630624828) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015049) (lf 3416479) (lf 1044925280483213348) (lf 97316511015049)) (node (lf 1062946280693858444) (lf 7822194189957278826520) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028331806735) (lf 1008916274136809518) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315726417) (lf 936823494652919816) (lf 7315726417) (lf 7315726417))) (node (node (lf 10330573028832560988168) (lf 1008898686447255592) (lf 1071950177184972842) (lf 10330573028832560988168)) (node (lf 133602945163411) (lf 94563100622876) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002017000365523092) (lf 954873077803089992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255266875) (lf 765688906225369100) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 8781587005880947834894) (lf 11208417415)) (node (lf 95119098552453) (lf 6346364587667236257808) (lf 8781713136357328388164) (lf 95119098552453)) (node (lf 1564735) (lf 7600923336363444011038) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 950363985986175012) (lf 942181) (lf 942181))) (node (node (lf 774698310208405636) (lf 3473749) (lf 104464342564924) (lf 774698310208405636)) (node (lf 90068884532267570048622626) (lf 9150449830861283524624) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893165191) (lf 7379517379178834346028) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915977) (lf 6051162634893771505672) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7674566190327676371080) (lf 107212584484888) (lf 765703200144965670) (lf 7674566190327676371080)) (node (lf 61026049810447) (lf 7084387477402337886232) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071970524325265550) (lf 7600923349557583544374) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 6051171644292049518604) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 1008900885470511148) (lf 8781695107665167712298) (lf 3959660571)) (node (lf 34638441930791) (lf 927841584031383580) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 9150593983432754987092) (lf 1630359) (lf 1630359)) (node (lf 211114286383168) (lf 8781442889593360089100) (lf 211114286383168) (lf 211114286383168))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 8560145011103226118156) (lf 1335429)) (node (lf 10551960982613777367054) (lf 864793393975787578) (lf 8781713125362212110384) (lf 10551960982613777367054)) (node (lf 35737953558553) (lf 1117002666804314140) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 950356287794053132) (lf 15101272217) (lf 15101272217))) (node (node (lf 110511187370119) (lf 3506487) (lf 90170691387428) (lf 110511187370119)) (node (lf 8486322021408760414342) (lf 1116971880478375952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819325111) (lf 7379472340983537303592) (lf 12819325111) (lf 12819325111)) (node (lf 1990819) (lf 950367284923760682) (lf 1990819) (lf 1990819))) (node (node (lf 113809185431687) (lf 3178857) (lf 747687701855387684) (lf 113809185431687)) (node (lf 33538124898317) (lf 83567984214040) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668906181) (lf 8265042159511796252716) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 1044923083607834632) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408787) (lf 105564055535644) (lf 855775192826740774) (lf 14295408787)) (node (lf 35737416605713) (lf 8265096191712208519192) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436416017) (lf 8265042167208377647162) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 936836692819181580) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 1071944681774759950) (lf 4630585349)) (node (lf 123705863954585) (lf 1008911880586788928) (lf 129749620326456) (lf 123705863954585)) (node (lf 34638710399019) (lf 7822176178857304195102) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728667) (lf 950349691261059092) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3440961) (lf 93469226237994) (lf 1006739467)) (node (lf 31338833158153) (lf 774698303832293392) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115624206496) (lf 837761894768394280) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638241477) (lf 950373882530496562) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 3228021) (lf 7010555471708161441828) (lf 44531361882121)) (node (lf 130304007577771) (lf 6862945483724127797272) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893197963) (lf 1116992771199516718) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 765686707470549000) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546515) (lf 1116979577059827742) (lf 8707655929791062081578) (lf 10671546515)) (node (lf 105564995911824) (lf 819747494782369820) (lf 105564995911824) (lf 105564995911824)) (node (lf 1728659) (lf 9150485886046581620800) (lf 1728659) (lf 1728659)) (node (lf 66528306077753) (lf 8781388846397831544844) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 7674638246268285353998) (lf 13221798021)) (node (lf 417827) (lf 1117005970372755534) (lf 1062977062656868412) (lf 417827)) (node (lf 104466155389082) (lf 6863008537417445982238) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843297) (lf 116009886548010) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 3440973) (lf 1071953479075741744) (lf 42333143965709)) (node (lf 128104984289417) (lf 8264961079325340647440) (lf 128104984289417) (lf 128104984289417)) (node (lf 1026937276696404162) (lf 9150593959243499175976) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577847527) (lf 130856044576828) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559503) (lf 756694357259911184) (lf 936838887815741476) (lf 114910844559503)) (node (lf 61026184060971) (lf 864774695634190360) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929432590) (lf 136347495530542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315529777) (lf 882780298319200264) (lf 7315529777) (lf 7315529777))) (node (node (lf 88520954929289) (lf 94568939110444) (lf 1044928579018129450) (lf 88520954929289)) (node (lf 16443138213) (lf 1116987273641295900) (lf 16443138213) (lf 16443138213)) (node (lf 974919) (lf 8265096218100487585864) (lf 974919) (lf 974919)) (node (lf 1999068) (lf 7674611223571009454092) (lf 1999068) (lf 1999068)))) (node (node (node (lf 40133852209159) (lf 3309867) (lf 792721505279934484) (lf 40133852209159)) (node (lf 11611185285) (lf 7600743184681767469072) (lf 11611185285) (lf 11611185285)) (node (lf 35738356211759) (lf 7822320294045380313118) (lf 35738356211759) (lf 35738356211759)) (node (lf 942187) (lf 1071972720797663268) (lf 942187) (lf 942187))) (node (node (lf 1171471) (lf 3539287) (lf 129753110380604) (lf 1171471)) (node (lf 102815948431499) (lf 8265042144118633463824) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 8264961094718503436332) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 630578718380752904) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7674638256168252833928) (lf 878296495538143256) (lf 8560054953404329705510) (lf 7674638256168252833928)) (node (lf 61027123585039) (lf 9150422813661565763608) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465229) (lf 8265042165009354391606) (lf 5436465229) (lf 5436465229)) (node (lf 13724918087124272316500) (lf 639588116927201292) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10671579275) (lf 100060054863918) (lf 1044931877552980016) (lf 10671579275)) (node (lf 93696104730989123407855654) (lf 864793387331960860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 950349690455752712) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 7010564465713276665868) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 9002893890470824935436) (lf 1335431)) (node (lf 88521357582479) (lf 1008908582051905594) (lf 1044932977064640562) (lf 88521357582479)) (node (lf 66524279136281) (lf 136347495530524) (lf 66524279136281) (lf 66524279136281)) (node (lf 9150593986187708924056) (lf 1062965519932293132) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 92919001325701) (lf 3277113) (lf 1062939682751217700) (lf 92919001325701)) (node (lf 31338833174565) (lf 7822131135164449013776) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 9150359772062875484200) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1062965521945559082) (lf 7315726437) (lf 7315726437))) (node (node (lf 927820697673220230) (lf 3178861) (lf 8707610890496253411364) (lf 927820697673220230)) (node (lf 26941055082509) (lf 6198817661073102192664) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 1008900880974053420) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 738665109706276872) (lf 7315497005) (lf 7315497005))) (node (node (lf 954846693886673028) (lf 116561319460892) (lf 1062940778772791334) (lf 954846693886673028)) (node (lf 4362477609) (lf 774706000279355420) (lf 4362477609) (lf 4362477609)) (node (lf 123709085573265) (lf 1008908577555447866) (lf 123709085573265) (lf 123709085573265)) (node (lf 2040055) (lf 1098966279404814348) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 7010501416418004992014) (lf 2483200005)) (node (lf 106113677861009) (lf 1116999922857476160) (lf 1044949469739221048) (lf 106113677861009)) (node (lf 34638576115755) (lf 6715389548831227346974) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 950357387842568212) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403029131) (lf 3178821) (lf 936842191719497770) (lf 10403029131)) (node (lf 57728186064937) (lf 774698305845559312) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953452704) (lf 7379562412976084877352) (lf 12953452704) (lf 12953452704)) (node (lf 15906676901) (lf 14160461880) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605750796) (lf 3277175) (lf 9002803831672416895012) (lf 10035389090457605750796)) (node (lf 97318390243469) (lf 8264898033328603856920) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 1116994970222805038) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976913) (lf 792708304966385672) (lf 7449976913) (lf 7449976913))) (node (node (lf 12282159239) (lf 92369915854888) (lf 7010564482205951082538) (lf 12282159239)) (node (lf 11289920815357227327522) (lf 954855485616750620) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762089264516544363790356) (lf 1116998268757835840) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641238745) (lf 747674507715854348) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 936826793187803150) (lf 2617368583)) (node (lf 1466531) (lf 1117009268907638868) (lf 8560172060188781084734) (lf 1466531)) (node (lf 35738222026781) (lf 9150404802561591132190) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709622460577) (lf 114359947386960) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 80999653353768227677749252) (lf 3359055) (lf 10737909816) (lf 80999653353768227677749252)) (node (lf 1044928033423917192) (lf 7822257235954015617040) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1026937276495052932) (lf 900814488306303020) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1071972722542493758) (lf 15503777959) (lf 15503777959))) (node (node (lf 97317584773261) (lf 864780748316999696) (lf 1098968476816998436) (lf 97317584773261)) (node (lf 34637904994319) (lf 954846689523777560) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858267791) (lf 1117009263874179118) (lf 114912858267791) (lf 114912858267791)) (node (lf 663601) (lf 1071931485487333384) (lf 663601) (lf 663601))) (node (node (lf 720660063086346376) (lf 864785690750451747) (lf 7674701312056231444522) (lf 720660063086346376)) (node (lf 16376021156) (lf 5100650524) (lf 16376021156) (lf 16376021156)) (node (lf 1777875) (lf 1008919572671742028) (lf 1777875) (lf 1777875)) (node (lf 2015470) (lf 9002776796880513089548) (lf 2015470) (lf 2015470)))) (node (node (node (lf 40134926016521) (lf 3506477) (lf 936836693356052500) (lf 40134926016521)) (node (lf 30239724216359) (lf 711647907975233552) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148511) (lf 954849988058906654) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925349) (lf 116009617293350) (lf 1925349) (lf 1925349))) (node (node (lf 43432789811215) (lf 3375457) (lf 1044942876427747396) (lf 43432789811215)) (node (lf 1053944578930204834) (lf 1116971880478769168) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877828) (lf 837764093791649836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129425576) (lf 8559919828922833928200) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10403094675) (lf 1008889885857439768) (lf 792724797909237798) (lf 10403094675)) (node (lf 1450033) (lf 7822284261949826400280) (lf 1450033) (lf 1450033)) (node (lf 44535523123217) (lf 7822347328837284118582) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114419) (lf 6272559594774731063308) (lf 16712114419) (lf 16712114419))) (node (node (lf 33537051025421) (lf 109964249595950) (lf 1044931877553012784) (lf 33537051025421)) (node (lf 93696104730988573316399126) (lf 1008908577555300380) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288969) (lf 116007603994632) (lf 6510288969) (lf 6510288969)) (node (lf 3318163) (lf 76969840934924) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 882782497342455820) (lf 90119)) (node (lf 10478164998020038606860) (lf 136352529055790) (lf 8707718983484380266544) (lf 10478164998020038606860)) (node (lf 105015642742935) (lf 954868679756480540) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 1044951121154342920) (lf 8120901657) (lf 8120901657))) (node (node (lf 79791760605869319544422404) (lf 3211569) (lf 7674647256766074994708) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 837748699420655632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691405495) (lf 8265096195010743402526) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990887) (lf 1071972720931880998) (lf 1990887) (lf 1990887))) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 1098992669026058320) (lf 81604190059559036492267526)) (node (lf 26941055131685) (lf 9150539902853831098384) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 7379562415175108132908) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 738678308946083848) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509587) (lf 1116999920173121560) (lf 801731996895559718) (lf 46731190509587)) (node (lf 35737416622121) (lf 9150485864056349065240) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436448841) (lf 7379562422871689527354) (lf 5436448841) (lf 5436448841)) (node (lf 16712114389) (lf 765699906978791436) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1335443) (lf 3178773) (lf 9003056020057410568204) (lf 1335443)) (node (lf 720663361889681550) (lf 900827140743299136) (lf 8707718984583891894322) (lf 720663361889681550)) (node (lf 11511056563710617518104) (lf 1117009263874179100) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 614427) (lf 950357387439915022) (lf 614427) (lf 614427))) (node (node (lf 6198790635083801870468) (lf 3244349) (lf 91270203015206) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 6715371526736136437776) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592313) (lf 1116985074618056744) (lf 4362592313) (lf 4362592313)) (node (lf 7315693637) (lf 116010288382000) (lf 7315693637) (lf 7315693637))) (node (node (lf 9346855575561) (lf 3375473) (lf 7010528450110397169700) (lf 9346855575561)) (node (lf 33538124849165) (lf 7600770210677578252312) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262138234951729288) (lf 8265096202707324796972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 6494001586253917896712) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 774708756708950046) (lf 8781713119864653971494) (lf 2080563219)) (node (lf 97318390276241) (lf 86866519113756) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229322158224) (lf 8265096210403906191418) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 738667308461096972) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 8707610878401625505806) (lf 11074084997)) (node (lf 1008894837821472912) (lf 113262784528460) (lf 1071961172301299772) (lf 1008894837821472912)) (node (lf 94905178124558541550600218) (lf 9150359766565317345310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 950373880517230612) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624270987) (lf 3342661) (lf 96767761121328) (lf 13624270987)) (node (lf 128104447402149) (lf 79169937850384) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 9150449844055423057960) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 130856044576824) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316511015053) (lf 3539321) (lf 90163980468260) (lf 97316511015053)) (node (lf 1062946280693907620) (lf 7379472332187444281368) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947084) (lf 1008911876090232878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909361) (lf 7674647250169005228040) (lf 909361) (lf 909361))) (node (node (lf 10330428896601853558792) (lf 864783498371137576) (lf 855777391849963562) (lf 10330428896601853558792)) (node (lf 16308953267) (lf 837764092583575580) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 9150539929242110165056) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905708339416) (lf 8781397853597086302220) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 10134610055) (lf 3260711) (lf 1062927584633257998) (lf 10134610055)) (node (lf 10773348921001831055364) (lf 684626310076760080) (lf 8707800059272789360708) (lf 10773348921001831055364)) (node (lf 1423172670715281436) (lf 9150422816960100646942) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 123709555343520) (lf 950357388916310052) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 95117487743109) (lf 3375445) (lf 129753110380600) (lf 95117487743109)) (node (lf 32438747488267) (lf 7600923328666862616592) (lf 32438747488267) (lf 32438747488267)) (node (lf 15503794375) (lf 1116987273641312300) (lf 15503794375) (lf 15503794375)) (node (lf 7047028777) (lf 1071984268823871592) (lf 7047028777) (lf 7047028777))) (node (node (lf 114910844559497) (lf 1008913528579162128) (lf 8707800041680603316260) (lf 114910844559497)) (node (lf 61026049810471) (lf 7822239225953552613400) (lf 61026049810471) (lf 61026049810471)) (node (lf 936862535504150670) (lf 9150422830154240180278) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662515) (lf 8781587002582412951560) (lf 16443662515) (lf 16443662515))) (node (node (lf 972865490711117960) (lf 107213927055404) (lf 8560226092389193351210) (lf 972865490711117960)) (node (lf 1499191) (lf 837769590141796380) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 8265096221399022469198) (lf 2023635) (lf 2023635)) (node (lf 991297) (lf 7674638245168773726220) (lf 991297) (lf 991297))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1071933684510588940) (lf 1106053)) (node (lf 10551960965571011592206) (lf 878307492667850806) (lf 8560226095687728234544) (lf 10551960965571011592206)) (node (lf 1107986125593821334) (lf 927851479636181020) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368537) (lf 116009215295500) (lf 14564368537) (lf 14564368537))) (node (node (lf 92918464454791) (lf 3227955) (lf 765702107344224292) (lf 92918464454791)) (node (lf 819747502366670982) (lf 927820693310242832) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12953575607) (lf 6715389554328785485864) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 116009885696042) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365067) (lf 3260771) (lf 6272640672762163413028) (lf 87420906365067)) (node (lf 33538124898341) (lf 83565970948120) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013061) (lf 8265006130714777223212) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726091) (lf 87970057486344) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981046450943836164) (lf 100060054863900) (lf 91263492096038) (lf 10182981046450943836164)) (node (lf 4362477615) (lf 7822347312344609701912) (lf 4362477615) (lf 4362477615)) (node (lf 5436448785) (lf 8265006138411358617658) (lf 5436448785) (lf 5436448785)) (node (lf 16443547861) (lf 87970325954572) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 872488965) (lf 3293461) (lf 87970460172302) (lf 872488965)) (node (lf 855771350710796430) (lf 954868685058244672) (lf 104457765879864) (lf 855771350710796430)) (node (lf 11511308769138242289688) (lf 7084306415907579953182) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1810635) (lf 1044913185855528974) (lf 1810635) (lf 1810635))) (node (node (lf 7379454317793767399558) (lf 3350935) (lf 1071947981517602854) (lf 7379454317793767399558)) (node (lf 31339370061861) (lf 7600815242275805528080) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362543153) (lf 8264961092519480180776) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 116010422566962) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898505) (lf 3506545) (lf 8781415881189735350308) (lf 44531361898505)) (node (lf 90673421238059478307651596) (lf 6346436649659320827928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 864791188308672558) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 8560036922513145774088) (lf 7449731119) (lf 7449731119))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 7231916403891613597738) (lf 10671562903)) (node (lf 105564995944616) (lf 1116979577059786780) (lf 105564995944616) (lf 105564995944616)) (node (lf 1745107) (lf 7600959383852160712768) (lf 1745107) (lf 1745107)) (node (lf 66528440393785) (lf 7674584201973245181964) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 8560054940210190172174) (lf 13221601413)) (node (lf 303139) (lf 136350381572172) (lf 1044949469739221052) (lf 303139)) (node (lf 102816351084699) (lf 954849988058660894) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1098994317488193556) (lf 794719) (lf 794719))) (node (node (lf 1155085) (lf 3457353) (lf 936845490254381104) (lf 1155085)) (node (lf 97318121808009) (lf 7084369458605781860368) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115943859833552900) (lf 1116985074618302504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 116012436029500) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059465) (lf 3383707) (lf 1062939679261130788) (lf 114908697059465)) (node (lf 26941189349415) (lf 8264916047727113371672) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 1117002666804314158) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315726385) (lf 1044909887320424456) (lf 7315726385) (lf 7315726385))) (node (node (lf 10330573028832560971784) (lf 1008913530189774888) (lf 855777391849996330) (lf 10330573028832560971784)) (node (lf 133603213598867) (lf 927836086473162780) (lf 133603213598867) (lf 133603213598867)) (node (lf 729159) (lf 1008916274136842312) (lf 729159) (lf 729159)) (node (lf 16443613405) (lf 765688906493804556) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 8781695092272004923406) (lf 13356032135)) (node (lf 125905692598437) (lf 684626311284719632) (lf 8781695128555888640080) (lf 125905692598437)) (node (lf 35738356244535) (lf 7822284265248361283614) (lf 35738356244535) (lf 35738356244535)) (node (lf 827427) (lf 950373881590972452) (lf 827427) (lf 827427))) (node (node (lf 94567664820362) (lf 3539285) (lf 107762877497404) (lf 94567664820362)) (node (lf 90068884478223274941366282) (lf 900799095412162576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 819749695282135084) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 6124949611188743929864) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7674638247921714299016) (lf 756694357796782104) (lf 7010528451209908797478) (lf 7674638247921714299016)) (node (lf 34637770711055) (lf 7379535382582227583000) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 7822284278442500816950) (lf 1712209) (lf 1712209)) (node (lf 66528306159701) (lf 6124958620587021942796) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2080595987) (lf 1008913530458210348) (lf 96761050234928) (lf 2080595987)) (node (lf 65425170178103) (lf 954863182198259740) (lf 65425170178103) (lf 65425170178103)) (node (lf 2023575) (lf 950337595827666952) (lf 2023575) (lf 2023575)) (node (lf 3162371) (lf 9002803818478277361676) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 8707718963693170966540) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 878307492936286266) (lf 855781789896474674) (lf 86441664369572064459407374)) (node (lf 66524816023607) (lf 113254932774940) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885001) (lf 76971384438796) (lf 16711885001) (lf 16711885001))) (node (node (lf 110512261111943) (lf 3178809) (lf 855774099891798052) (lf 110512261111943)) (node (lf 1035927981061849222) (lf 6198817656675055681552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819325087) (lf 774711499985092648) (lf 12819325087) (lf 12819325087)) (node (lf 1597603) (lf 950373881993625642) (lf 1597603) (lf 1597603))) (node (node (lf 113810124972175) (lf 3211625) (lf 747687702123823140) (lf 113810124972175)) (node (lf 59927477723179) (lf 954846689523630104) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 9150485875051465343020) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 6125057697579801018376) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876933) (lf 107215269134364) (lf 882796790993616934) (lf 10268876933)) (node (lf 4362477613) (lf 9150539907251877609496) (lf 4362477613) (lf 4362477613)) (node (lf 6510223377) (lf 9150485882748046737466) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 1044923083876270092) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 6125057700878335901710) (lf 1409392645)) (node (lf 106113677910161) (lf 1008911876090257472) (lf 130849266171960) (lf 106113677910161)) (node (lf 33539064487979) (lf 8264898036627138740254) (lf 33539064487979) (lf 33539064487979)) (node (lf 1663131) (lf 950350790772703252) (lf 1663131) (lf 1663131))) (node (node (lf 2885787659) (lf 3473729) (lf 93469226270762) (lf 2885787659)) (node (lf 57728185999397) (lf 6715389541134645952528) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953567408) (lf 7600896320263237877800) (lf 12953567408) (lf 12953567408)) (node (lf 15638241445) (lf 1044951123972915250) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398541) (lf 3277173) (lf 7674638258362913259556) (lf 44533509398541)) (node (lf 95119232770189) (lf 7084306412609045069848) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053955576127045770) (lf 864793387331960878) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407344877774) (lf 7231889363602151653384) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282159251) (lf 1116982328389730334) (lf 8781442906086034505770) (lf 12282159251)) (node (lf 864788446778294416) (lf 837761893560287260) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1744981) (lf 927847081589702720) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 9002749775282748817420) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1105927) (lf 3195173) (lf 8560081961807954444302) (lf 1105927)) (node (lf 1351843) (lf 1008922875703066708) (lf 1071984262045827132) (lf 1351843)) (node (lf 102816283967642) (lf 7084369466302363254814) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510288977) (lf 116010289201200) (lf 6510288977) (lf 6510288977))) (node (node (lf 42334217707533) (lf 3457357) (lf 1098975076840013872) (lf 42334217707533)) (node (lf 792726454291169416) (lf 9150404794865009737744) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 954873085387358340) (lf 819749693805674540) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 134154579509308) (lf 16040911047) (lf 16040911047))) (node (node (lf 88520417976457) (lf 878294295977984016) (lf 1044925280483246116) (lf 88520417976457)) (node (lf 34637904994343) (lf 900803493190025240) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967755) (lf 954876376337989678) (lf 131405666967755) (lf 131405666967755)) (node (lf 860241) (lf 936823494652952584) (lf 860241) (lf 860241))) (node (node (lf 88520954912905) (lf 819749701120606252) (lf 1062942977796046890) (lf 88520954912905)) (node (lf 16443138197) (lf 100059182383132) (lf 16443138197) (lf 16443138197)) (node (lf 581655) (lf 9150539933640156676168) (lf 581655) (lf 581655)) (node (lf 1933532) (lf 8560054939110678544396) (lf 1933532) (lf 1933532)))) (node (node (node (lf 40133852209157) (lf 3326251) (lf 801728704534691860) (lf 40133852209157)) (node (lf 15369347237) (lf 7822104113566684741648) (lf 15369347237) (lf 15369347237)) (node (lf 35738356211743) (lf 8265042151815214858270) (lf 35738356211743) (lf 35738356211743)) (node (lf 942147) (lf 950352991003951142) (lf 942147) (lf 942147))) (node (node (lf 25839664226315) (lf 3359067) (lf 130852622024764) (lf 25839664226315)) (node (lf 129205167038635) (lf 927820693310636048) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 9150404810258172526636) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 630578718649188360) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3422724115) (lf 878304192119652376) (lf 8707628905994274553894) (lf 3422724115)) (node (lf 91277957943850287122169894) (lf 7379562404179991855128) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523155985) (lf 954863182198439990) (lf 44535523155985) (lf 44535523155985)) (node (lf 1675403390463279188) (lf 8559928838321111941132) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12550660251) (lf 102265520603182) (lf 855780690384879664) (lf 12550660251)) (node (lf 93696104730989123407855638) (lf 102259682131996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 950350789967396872) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 7674647252368028483596) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3440913) (lf 8560226075896518934540) (lf 1597575)) (node (lf 105014166282391) (lf 1008913531397734458) (lf 1062947375842558002) (lf 105014166282391)) (node (lf 35737953443865) (lf 954876376337989660) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 950340894765252622) (lf 761931) (lf 761931))) (node (node (lf 92919001391241) (lf 3309881) (lf 1098968479770247204) (lf 92919001391241)) (node (lf 22542605918217) (lf 8264852992934283558928) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356260921) (lf 837761893560336424) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852597349) (lf 1071972721200316458) (lf 7852597349) (lf 7852597349))) (node (node (lf 927828394321764490) (lf 3244397) (lf 6494019616045590200356) (lf 927828394321764490)) (node (lf 59926672416805) (lf 6346391613663047041048) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 1116987273641558060) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429720636300764741676) (lf 7231862342004387381256) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 123158389325852) (lf 1071947978161750054) (lf 1237015)) (node (lf 3288670225) (lf 86864505847836) (lf 3288670225) (lf 3288670225)) (node (lf 123709085524113) (lf 1116994970222952506) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 6125057699778824273932) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 747675607227482126) (lf 4630683653)) (node (lf 123705863905425) (lf 109964249628744) (lf 1062963868517138488) (lf 123705863905425)) (node (lf 67624193450035) (lf 7084324430306089467934) (lf 67624193450035) (lf 67624193450035)) (node (lf 6510321741) (lf 116008409301012) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476770955) (lf 3195205) (lf 1044928582776586282) (lf 11476770955)) (node (lf 57727649128457) (lf 7822194185559232315408) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 864783492532666408) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 116011227922488) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090457605750792) (lf 3408249) (lf 801730897652367396) (lf 10035389090457605750792)) (node (lf 130304007577765) (lf 9150341748868272947224) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 900825483422728238) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976881) (lf 792708305234821128) (lf 7449976881) (lf 7449976881))) (node (node (lf 6715326495144419672198) (lf 107213658374184) (lf 7674647268860702900266) (lf 6715326495144419672198)) (node (lf 11289920813158002606098) (lf 1008898681950502940) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632852) (lf 7822347334334842257472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521933528) (lf 747674507984289804) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 855761998687207438) (lf 9597689991)) (node (lf 1351717) (lf 1117015860944044067) (lf 8560226103384309628990) (lf 1351717)) (node (lf 33539064438813) (lf 7084387480700872769566) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709823844560) (lf 130856044986478) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 81000834017446539126980612) (lf 3408207) (lf 104464342564920) (lf 81000834017446539126980612)) (node (lf 1044931881915957384) (lf 8264979093723850162192) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5302198343) (lf 94563100639276) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 1098994320306765886) (lf 1908841) (lf 1908841))) (node (node (lf 114909770817677) (lf 878307490117713936) (lf 7674701308757696561188) (lf 114909770817677)) (node (lf 61027123601455) (lf 1008889885857529880) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405666967695) (lf 1117015860944044078) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577299093589848621104) (lf 7674701293364533772296) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 7969714099905612644488) (lf 864785697394393132) (lf 8560145027595900534826) (lf 7969714099905612644488)) (node (lf 16376021140) (lf 113254932529180) (lf 16376021140) (lf 16376021140)) (node (lf 1777863) (lf 1117005965339246668) (lf 1777863) (lf 1777863)) (node (lf 2015422) (lf 6567833600744187363340) (lf 2015422) (lf 2015422)))) (node (node (node (lf 40134926082057) (lf 3359023) (lf 6494019607249497178132) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 756683904920027152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576082975) (lf 1008893184392658974) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 950367284655325222) (lf 1990885) (lf 1990885))) (node (node (lf 43433863553039) (lf 3408225) (lf 1062957274937262148) (lf 43433863553039)) (node (lf 1053936882281627786) (lf 7822347307946563190800) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 7600896322462261133356) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1049465172316979368) (lf 720654014831771656) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013707411) (lf 1008895936929988632) (lf 7231916401692590342182) (lf 12013707411)) (node (lf 26941189365801) (lf 8265006119719660945432) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510223439) (lf 8265069186607118663734) (lf 6510223439) (lf 6510223439)) (node (lf 16443662549) (lf 6493920523659648335884) (lf 16443662549) (lf 16443662549))) (node (node (lf 33537050976269) (lf 13086851118) (lf 1062946276330930224) (lf 33537050976269)) (node (lf 105015642841255) (lf 1116994970222805020) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 116007604027400) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 855760899175546892) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p39858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218c140837105fe1c547b3530f831e3d3417c8f5f093e3cb41f693071ed21b0412892ed1e0a095c1b1843526063bec026827905320b441ea8f631e8e1b1c0bb828126034c041dd530383fe02dc18a846325cf0bac33bd30911450be69838f6926063d5c7b282f91e720c5c3848f2d04a24bb47828f4d07aa3d1c0bb83eb086e0eec44787f910e24b9c17842f9a60e3da49818f570d823cb412892ed1e0a063c7a6825705f209e414c82d107aa3d8c7a3817707d64c3c05980c5017e3c0c77d805d006e14ac43187f50fe622340068677077d4c3e7828f4702ee1b1c1288e0505fe0bec34787170e2a10c42268f67077622343fa8863050214ac1b980571e0600ac0c185ed044a159409142f99eca095c008804d00aa0bfc77d8f610e2a14fc19682f91ecd4c0e7ab93071ed21b04796825125da3c140c78f4d04ae381498793151e720c5477d804d04f20b441ea8f631e8e1b1c0bb83eb086e0eec44687f510c60a6496d9303260e3da40c782570d820c5477d804d1e9a09e41688f630f6e4c1c7b48f2d04a24bb47828f4d07aa3d1c0bb83eb086e0eec214888b1292225a987c18f260e3da496982571c0a4c3c79c93158e220bf417f87cf089a4b1a987d2e31e5a063c4178f0306ca336a983d2ed1e0a063c12b8f57261e3d8c16886b725d209e47b0804d0b723bec0ff9306a6274c2440653118982015436184d8a61f063c987874b1ec94c3e35e87250e1a1d047b3530d8b6e16e47b0930b8982015436184daa5f7130402a86c309b920be97d8f128ffb1ff441753059df63c140ff93051ec14c264a4886ca60f3d5c3558f4d25a61ecc3bc89350ff2229c235832d062a3d9479c87110e494c167b2853f065a2f32981cf13093a3c0c97dc15107654bb60c7825700a24bb47b286bd04f20b441e983d91ec63d1c7b4869f25f54c0643192ff92962232976c051031e3d3412b92ed1df60f4c1ec8f571e8e3da412a87630d4a4bec13c867b0cfa1adc7b187b50ee624c43f8886111164be479692ff077a10c421b8f39017e0c0297fc3e705214bf612a800900ae0efc1f38294a5f3095415583eb25f14bee3b1825525f63d3297ac15d1e254bb69768f3900a2063c7a683d307b23d5c7a38f69065a09543b186a525ea4ba497dc29905860b447968f6307d61ed43b989310fe2218444592f98a564bde00483bea5eb3da47a3818f1e9a095c7b0853f25ea09e416182d11e5a3d8c1f587b519de347c3d0840f0bc61f1297ac18f1e9a095c33d867d0d6e09cc7b18c9705563cb4979c29325e3006417f52ed816e0c649768f56923b0884122418f923a3d84361833f1eca3d5c19e8efb06623ce413a80b70e120c149768f05031e3d1c1ea8e0525e1204e47d8812a5e3130426c84dd0c1619342e452ef843e092a0c7c03703fe130405b8253086e05dc178886d0fe2209c0c785b709b94bb6384825307a60f647a68f471ed210dc352876305e221b443887f10ff2228c498888f08ca1dcc20b83bc923b0cf477d83311e7202dc19f8f650e12094c7ab83050d4e14fc9768f47086e0bc448e886ca5db00ec25f83d307aa3c147b481ff0b72038426792eb901e230649d88c0923b1fc448e871ea5d3095c02a86c304f14b9e05c8f03016e3bec0a3833d01664b9602680eca5c712cc78942f999be27941b383731e723c0c17c80c505f50be638a8f6719be0be479683711ebe11247a38d19092a33ba68cc3eb1e99310649d885885f31c5438b8cdf18820be47b387111eca1a144f28069052e0a4c68c8f5f06be3d0c16587391ec53466034848709263d5c7a68d09023212a47a181511e2531067b38f030ad20dd468c8f5f020a125c620490d8ff2243433c52e19e063d9c96fc0c525bb1c5417f52db84a601741b28282a5b3206c968c94f1091048635d87d0823f047c00c812095e32bc42ca858725a12bc696c92d10aea2bc296cc58f0b06372a96bc421082e108c59952d5883610945b244a3a5aa48e42519230a5ab129c2559240a5a73d5c2558f4ca5a32bdc2bd8aeea59f016c3638282a59b32743738d16a5970b7c16b86b70df54b2637d82d10d620d2a963c0cb0c713d463db87b11ea14b16062871106054b0e184843719b14b0649688cea57f3cb47a1834f1e711c16308859f0cc11c0e382867b0e054af6153829b1e454aee30986628a2b02fc19980e88a0f145428385f0a5731c5439b52b788920f443468302a56b1a3417e517fa2fe0d941ac91aea2ff45fc1a99170a5134a2411792b383ea00aa958c4a9084d14ae36382848a4b14ac2ef8524a55f13042e186bf09b94ab63898638a55718640f14b27964203fc59352a98c320792953c8ff254b253447452a38c8a16f410192a191d64a7e4a18842a53b190410186591082253447f529b8a5e150a94cc5350ad94a5e308859925224a56317865ea52713942b5529189ca16642b3528f9e4e3cf41558f44a51b1c54181528b839a079e424894f106507760f385e303b94a260da81f3045d4a1e399811ca50b1acc37d445ba50a2ff422d8bd2a50b11742308d02a5070e842c7928181aa04f293fc65303d649da93ec7210e461a6293dc1f7045149e62f585e1014a149a93bc47724eb06ac10852739ece3d9439f8f42a4e302f406086389f5b094c1b5843505d93c7e12782649df33c7c01c80331df13c7e7d6802f1e3d) (ReplayFast.packedGroup 6 0x1c92243cf4d031e3d0c243892189523d5a243d3452602063c7a1825712423d7c95a8f2d25c2006405f80c51df605bc7818129156a2aec1b08f670e2a1b6417e8487052d4b8695a934d1e594ad64908f5f268a3d3412b92e107d63d1c22482fb12423d7c7a692e107d63d1c22483e7268a095c01092b507a14b869a29301031e3d0c97080bf018a3bec0b78f0302520d6455a52e192423d7c9a29301031e3d0c12b82fb05fe1c547b3835b19b6121c66b4921a68a3d343378299031e3d0c12b89210fe221849a48f2d04a20d5c1f6828104fe1b2402e92e0a6934d3405f80c526914d3633782c71ec64d140c78f4304ae1d3c9878f64a69701a417f8685052d4d2677d93452602063c7a1816f1e0604a41ae8ab49243221449093010cde0a640c78f43017e031477d8f0306ba4d1e09483a29243228c0c7934712421c549394921a68a24829a3d34504ae1c441809301086211947ab534584d619ba9a1c25107d60ef2998c861129222141d147f38fe60032996c93b114d4c761108f12a633089408c5301860a063c7a182571eae0c8418483231df63ce47b280bf261d248612b82fe899f12fc35585b9099d222e30585c88cdf063c7a182570cde0c144458279009a3bec1908f56911719bc182818f1e861af47b28325061a3bec79c804d100302fc07847ef9292222a3bbc801107919be7a68f5726023da40c78f4309524cb477d93190eee19ac33786ab1ec24ba419c8f39124202dc177886d0fe2228c98e8f0507a61fba98ecefb1eae07fc2354777a6321af49968efb031e3d0c7ab84a926023da43f79343263a0ce41e98f3912423c1412980b703fe11ac45188a70fe21fe4436893505de19d49988776a6874cb477d818f1e863d5c25493011ed201540288f611e0a07fc2dc846b114e1fe449a93418f661de23f7d3011e8e1fbc98e805107bd1fbe12a9319031e3d0c7ab84a906723ce449087eea67f01bc2f85319831e4c6299ec6cd0dfd4cee3d98772a6731b3437e533791864cd64918936a65b063c7a18f570952013498e83371e722484129932d1e0a0f4c7a387ef886e1fbc999c67708c94cb6026931d26023da413b932d266316dc2dc8f61265f130426e532d831e3d0c7ab84a9009a4c741a18277066e3ce4490932d057a0a8c7b18f2d0da64c047b48f650d4a1c2412982570dfa1eb43bc89310fe221b417780b926523c0a996d3011ed23d94352870904a601340c78f430e9e49cc7b186cd0dfa1eb43bc893112661fc43fa886d110e0bbc1d180b326570494075531d831e3d0c12b82790d6e1af47b1874f1ec94c067ab9301031e4c7419c9318a65301a414953279296221a992cf671e06031494653239e5a0a3c14880190d0a0c0a990c291263f1b4c7b1531da6021b040c78f4304ae09e41ec83d5002201347828f4d1e8e3bec0ff84a904aa4c7c23188a30fe24c744458f2d07d64c1a98fc25708620bea980c6c1031e3d0c12b8f3904a62484980827907b20f540268f051e9a3d1c7ab8efb095210dc9815301831e4c6479c8f57263e10dc980531f86863bec7ab89211e72094c0c78f4307b23c147a684a92605248679c818f1e864afc1a9892100d23c0a490cf39031e3d0c12b92bf06aa0a4c36c8f668fff1ffc490531b9292218298ccf650ea63d0a432c7f910c94c5643b89138cf21ffc489530d8e1e18e23f7c305031e1fbc7a152ed837a10423f7c7ef05da3bec38483431ec91fbe05b830b05d5119e43182f9929621ba0c7c18f04ae0be416192f31e72119c7af87ef04f2003c14783ff1e8e4bb421b8f56a5db063c17c92f31e720b0c2338f5f04ae1fbc13c800f05261b647b3870b051e0ffc7a3804d1df602dc1f3931f25da3c14983888f1eae1fe418a887105e1119e17c931f2636119a3f7d2ed1e0a1b047b4818f05f20b0c97486b70a4a4c347a68f630f6a1a6c33d92f31e724c7c7b0803f097e095c148829300ae01a478180b926324c147af83ff1e8e05dc3b1800d0eea4c543f7531987ce4bb478286c11ed2063c17c82c325d21adc292930d1e9a3d8c3da869b263e119c7af83ff26314bce1618257263a09e433d867d25e54c7e161818f04ae094c12a8f391e8e4c7413c867b0cfa0a441e182fca63b003c00882930d0a0bfa98dc2c3031e095c21893051e720bf417d867d002209e2982c4351ead119e0c782f90586095c2338011003209e433d829288cf119c0269304a6333d1c3b193070eea222c98ac94912614c16789815d01d54b9e973846488cf3bec9768f05031e0be416192e91ec24c547b485b90d563d347ab849f260a07fc35e8467114e1fe449a87790f5a1ed47b193178da61bf298ac2f905864bb4782818f1e9a095c3608279002201341ea8efb1e8e3d5c0ff817708660fa424f83bb11161fc44518463065a0c547b28f39261f1c4417f42f985f23d5a983c177077514ae1b193171e710be617c8f5f260e3da4295843326030f547a3452b831e3cb417c930f1e724bb478293151df607fc98c8f2d031e3d3417c8f5f07da4c1c7b486c104a24bb478282570022031413c8f0305320b441ea805d1ec63d1c295817726014c6612b8f5f262e0bfc3888f65065a2f0a98bc37106de4b8298acf2d031e3d3417c8f5f07da4c1c7b486c104a24bb47828257009a02fc13c829905a20f547b18f470d8e05dc1dd888d0fea)) (q (ReplayFast.packedGroup 6 0xffc36c9365052e0a64165806f0e6e3d8c2b3862f1eae3d343db87d71e0b0c147a684dd10b224ec45384ab06823bec235846503fe10c49808f048cdb247c79c80b9123a3cb4202830504ba063c790824f1eae4db433683ff09ba21544a4886d102e0bbc175870b08623d9c36c873726ca0a5c2a583a500ae0434106849a89bb063c790824f09b919b6182818f1e42093c7af843505d621c4436893b1292216433682631df61aa41a08f64a6db3d340c78f211eae2474796891f1e720c141278299056e3d8c36993651ebe4b9e24f843525cd247648f8f39060a3d340c78f21053a1fe448e8f0326d701741b2824f26d60a0c334867104c64d449b4536b849e218443189491296215443782630cd64da23fcc18f1e420a74182824f1ebe0fb47ab93571292215426ec2630ff209843548f6909ba3d9248ed2e3123a3c4a9b3c5e10fb922a649188a8a60305fc12e818f1e420f443b087671ed21ab498087f88897112c111849a8cdf093c35187b704c610a442b894b1131101648f8f39060a3d340c78f21049e1c1c2028efb06823d947ab86a90cde3cb414e826310aa2524430886d000e3d7c9708f6726d23c0c0a393671e254da605c836505dd4d9e1108733023d4b861b386c925c14d869698464800f0fb4003466f9e9a063c79084051df63d5c1a08f650d521c1c342891f1e720c14127936104d2098c001829926ca3d7c24f84350cdd4d9612e83ff05214d867ab8707060a063c790824f10aa2524436936505e210c49b0536590b224ec4538f4d1eae1a14182825d01723c0c034829707fe3d7c24f9363886a11929b0c707031e3c8412782f1086a4d8c7af44058e0e247c79c8305031e3c841278039016e4d847b2870d1eae3d9c2028855129221b417882ef1f5a10c41b38f5f1e5a4d8e1ff92c2880b0c147a6818f1e42093c13482610d460a747b184051e594d8648f818f019e1c6c1a5491d82a224729afc6490b914d763d093418c2e1be43e2491f923e3d861998efb1eae3c140ff8305066a3d940c78f21049e1aa401c8f5704d2216449d88a725a611aa48fc18f1e42093c18283351eca1aa41998efb00723d5c134935d10b224ec48f825d07ae3da47b09340a56f09741ff83d1256e1a1c00c8296a68305fc0c78f21049e1aa401c8f4d04d2216c4918937033a16dc9a04f61831e3c84354801100a63d8429f871f0e0e0c0a99dd33b1ed14d760c78f21049e1aa401c8f4d04d2216449d88a7086211247af849f08c94d6e06282fea6b319343ea535790c221b400353558da2148a98ed31d02314d4e93880f0a6a34c2442a534f801e0462462c8fb11894d360c78f21064e3d5a9a4d31b10a94d1636386ea850f0c9c18783291df63ce47b280bf0e224d12003c363086a0bb41758671000e0a1a9a2c33306014cce274802aa603216c49189370ee54bde25f85b909994b0e12e86850d1a0a5c00d83d0a55f3d9c7af8fad8e163eb268cc1ff0fe91a6e12e869b1243006401082970d0e0f4234dc25d12420a5c00d806907a23c0c34683530d35248634286d906063d9c1aa8f3889bb1ae40c78f21005a010401e8f611e0a13042e184dc8ff3093c35682628feb02d409480dc8f93216449d88a708c91a6e1818f388cdb02dc0c78f211ebe093c336930505d519b643887f9111e19b4796886f0fea218c42a818f1e4200e47af818f1e42093c34d8f1f0cd20a041f68f4c8d37063c790829d1e9919b642a818f1e4200e47af87c91ec619b47a384058da609640c78f21049e381413482610d361ab435782991ed23d8437e86ff0f76141c202806d052919b642a818f1e4200e4127843d04d219b41de83e91e991f2642a818f1e4200e43518f1f056e3d323e0c053255d19be99982f0890f1f042f087c8831f121c0c78f430cde0b1c3ac8f62911b01a414b47f184a610d42509302890f121c0c792bf1e5a3ce412993010cde0a647a68d190fe23d1c1f5828110c61fd4437888d1eae10dc9a1867505d91fc60c78f4d1e8624849a28d192586121c0c792bf1e5a3ce4980866f05323d0c7ab827107a63c1497b8f650e124b843f8888511460e8c9a4846aa5ef19bc0c782df0d6e4bdc38693450e494bde7b3818f0e8e3d0a970c25310c221b4141800705dd3466337826b0cde09c47ab8d19031e19c47a68487257e3ce412993011e8612a497082ed260a3d7c66d848f19ad4b860c78f431e9a12a468c866f1e5a121c95f8f3904a60a64436886f0fe21fd444b8863085209fc00392e11e8e0f543d98f689a33121c0c792bf1e9a19c47ab8f4309524b0c79c8253260234643f8886d05de02dc05c8efb1e06336c25e814501d934660c78f431e9a19bc7968f570952346478292c3090e4afc9808299110a228c1d192f7269304940ff80e91df54bde0c78f4309524c0423552e1890e063c95f8f2d1e72094c980866f053219c433982ef10de21c43fa87f91e9a218c44783eb25ee09fa961c66f04d602cc243818f257e3ce412993011e864b0c21882eb10da1fc44518f4d1eae12a42324d1987a634647a352c3a602121c0c792bf01663cb479c82530cde0a647a18f4d25863d9c38586c905de21b443787f10fea228c431828125b60fac7818f4701760f4c77d8f051eae07fc254846aa587063c24392bf1eae121c79c866f04e6063c7a192c31e8e0f543e992b58e1a) (q (ReplayFast.packedGroup 6 0xa3a179cf5706ba3ce40798f43050e120c1f3869b0ff20a2c42a894910da09740c78f21049e10d417982eb05c202e41ba8f028ff303cc7a1818f1e420c6c7ab435f9e9a063c79080f31e860abc1af448381e63d0c1ae8f3906a23d34252818f1e420c1c1458855129222b4982848286bb3d340798f43094a063c79082af06ba101478187f9017e3bec1afc31d02520a2c1af83a28ff30a1c079825d251a0c0c3889272880b0a1c079825d018a4b14946927286bf4c9c42b435d850e03cc7a1825d06be0d7499242879e9a063c79080f31e8610c41438f5f094a3d5c18d87c905150dd6369888c85173d340c78f2101e63d0c15784dc850f10c42248f4d031e3c847ab80f31e863ce418384a9055e1fe2079c18f1e4203cc77d80391c0a093c1438431269a098442c893b114e4d847ab428784ba3d5c1438e0509ba21544a488611f5a3ce40c78f21080a3cb49b58f0306ea0a2c78984b3105d101612e8f57050e381426e8855129221847d68f39255e3d9c1ba83ff080a247a957c3751c0a1c2c9708f2d080a1d047b14fad9c0a0dd4145825d031e3c8412782fb05fa0084062868d0e2a0f4495b8f031ece0f9c796837300ba09fa7b2c0c90c713d8636682dc92430974490491f9ec61b6414b801b123d38161ba8f4d031e3c8414e82b71e5a10147b1442b8d721f521bac375269a3bec079c28b25ea03be077801101e50dd621583c306e93246996885886eb0dd464882990856063c7908f611df600e47024f619ec20dd464883ab053210ac2188f5f05163d340c78f21049e14540748f39016602ec781836919ae0bac1f688711e5a24ec16588591ec61a8c1314f6186ea324414c842b005a381624e8431031e3c8412782610f923d5a648c375093a10ac2188c911eae1fe63e484dc8cdb185c2f843759ebe0a2c7a6825d031e3c841ba866d1eae127c6758c9307da1fe2648cf4d04ba063c790829d0ff30adc9908f2c8cdb0f0c215437588563d7c1458f4d06ea3cb41f683c31e9a129c675437585320b2c0c78f211ec61a8c1ba8f3908560a2c1e184311ebe09740c78f21049e19b414b86d91ece1c2c1b582ed10e224ec42c82628cdb3d7c7a680691e060da466d849f1ead0dd62158f5f05163d3412e8f57093e0f0c67583ed1e5a336c2958f670fc60dd436d87f88a571b6438a92f1052d10ae7af842b1eae0a6412e828709ba21544a4886d1e9a127c0c7852b05ba3d8c1458f210cda3d9448e8f39086a3eb466c8f6706d21b647818069052e0f9c337466d8532097414384dd10b224ec4538f4d093e19b49b18f388cdb14ac7b1828b04ba0bf438a866c923b1c4417e452b85320b2c7968f5704ba0a2c2958f4d07da063c790824f050e137442a894910c24d5c1408f390d923d9c38a82fc88573d7c1458f4d04ba063c790891d053a0adc2158f2d1ec63ce49b68f0306d23d5c143843519b124767af828b04ba247479c8f57050e10d4648491d9ebe0a2c12e818f1e42247417d82fd017e1c4477d832b1ec92476145825d191a0bec17e852b00321a141498f2c88570a2c7a6825d031e10ac79047f9911a3c0a215c29d05fa3cb4342842a850f063c1438f2088971ac436982cb0df910ae17d80190525101612e83ff0da60b2c148428b85163ce418283351eca0ccc77d8405038210ac2258f688857063c790824f1e9a3d5c354803904d2216449d88a710ae252c44c825d25a61ecc232842f085610c414c829d07ce4c8a225c28b1e720f5c7b0428b9e9a063c790840503820c14702828b1e5a0a743fc936b09ba3c0c42a88571292252c44c891d074a0b747828f670d9a4b4c213842f07ce1ecc2258f69255e1c1c38487371eca15843e78638a55f0a2c0c7891d05ba0c147968f4d1e420a747ab84dd10aa25247828f67080a070442b894b11324b4c21787b31ed21acc3b3842707ce1b341d388591276229c436936b1e060b8c12e824f255e3bec1a580b70e1a0bc434c843100520f42957c30504ba02ec232843101d6004c1e84f058e164b8248ec3051eae3d340c78f2105163cb414e84dd10ae252c44c8405038224741b38f67095610bc3d687b30f6e3da47b186b3267124760c78f211e9a0a743fc92d325c63282145cf4d031e3c847ab830504ba093c145891d056e3d8c369936d26ca3c0c7af80b906d24b9a48ec40503820c1426e885510ae25244a5886d11322474179c25d031e3c8412792af0522006c03486870db20f447818f67086202e4385836d05e50a2e0c78f211eae0c141278299074e137442a894910da3c1436c828b1ece3c0c7a8c70b06da02e41774f05880a07047ab8299060a3d340c78f2109ba215c4a58899123a21544a4886d05963d8c12e824f052e006c0348f030172247c21882f10e123d943db8f04923f063c12e83d10ece0f947a89300923b3d341f383ff084e127c7af440584ba2474796840526da3d8c034931f123e3ce41828f4d031e3c847ab92af074e0a2c14b83e707fe3d7c24f866e851701a4957931f09ba21544a4886d0d0e0a2c36c8f670e163eb47af936f00424c729b7c25d031e3c8412783d108620bc4059931ca55f4c7c26e8855129221b412e8293051e1b641ff92aea6db1b4c1659328a63f3d3412e818f1e420a6415b931f052519b639c8f66880b24747968405123e3ce412e8f030cda0da41b68f5f1ece) (ReplayFast.packedGroup 6 0x2a8c1cd80ef1fc203543f38d1e875b2a8c0e781f7261e08e496f83ad0c963a949e0c6390faa1f5c35c93bf8e1e1c92987caa3073a0ebc863483d84b64c3a0e7c83d1a22192c30989df13c607dc3c493bf0fa1071e0e785d3038d4efe3e184870bce1e7c3cd86b10c721c3c34c483d83ee192c55193bb168a181c21284970fbe1f8434d85e10bde179c3938ceb0cbe08bc31c81a50ade157c07a852d2696342c41e86510aa622ec47253bd84722aea9ddc64b277308d461552df87360e1c55a519181aa15dc09e4f05870e26fe23a84b0912324b449543f987f231143f58c3e8b8b0f0c78243f9892e07dc229845504ba4b7c1fc89bf154633d4209889119c9134626885c4937f0fe424b81f708a6097496f84550fd22a8c9ab8cf70826339c448c47504fa464429587e087f3125c9ab8d0f1a2207dc24b845304ba4b7c67583b9154617fc4df841b0f2e2d140d2934b1066253c44883f904fa336a9a5c1cb039a06140c4807f1a1a341c445c5af0c9a1e4c44552df8f524b7c9bf49bf892e26fc11881f708aa06bc11780c508a609745518ceb2696106c55d8aa319b60eb41c4827d22f54ede4a788330f121f543268d27274717ec9d153b581de03547f0539f8b5e19349cf528fa3060b0494753b38312343449bc789126d220e45d8882a76309f41fd4c93925a2202551caa3192a324a96fc49503ee4ea496f8454a75f072494fc64701aa20dc94f8202a75b1db43ea53ab8336065401553a983764dce0fb822ea64f19343ec440b81aa080a204c4090bde102a991c6450312068c970486f90de4c9c1d14c9d8c62114a2e4c5af0f26172264dc55f023d32663189322992f0284954408d813202340154c958f52123c3ef4c8f8b5613242dd4c8d929e2242615c6150cc523c64a788f10bb52ec63d187a70d312cbe1dc83f6917322ec45c48e3925a238a551cc8f176232546498c9718564ea45518c8d193609045979373193a107430381ab03d6194c64c531f80f60732646c1eb0ca64dcc64e85ff0c824c7c32c8c8d11f94ea60d581eb0ca64dcc64e8243047a326c59785ff083a326664c81cb106632364a7884924ea12046464c99831232649d3c79326b1325e9b98c9d04761f9464d4c9399264dcc3f38c9c992b2ec46479373193a325461581ab192e4eac64d86150c122cbc64c841d0312191497093a58eda4dc29d1c1890395325e9d593a4992b2ec49b98c9d191e4e8c2f993a71936184430a8609192a2cbc64c81a5083a16ac3228189039620d44a688e90b7a132464b53a78bc24e0c9d353a3a75212449d193aba6e61f9464e53a9a74a4e9e9b98c9d0fd2324a9d2cf2d19354e8e64d86630c621f7c9d0c5ef045149ee24b927aa73f06642e4539d87860f7a9cdc7a10f854e6628093978bae07229cac07b03914e4e0f9802aa72317f42c98658a71f122493d49378b5e24da9afc5af26bd214e45d8852a71b250c449538b92024e264a18836a70f1e7c3cd8698a70b176c419894f11e124d649d8934a70712443ef53258c9e07c432c88fd129e068c23f9324a65b4cb4424476b8b661daa9c0c36d24014dfe24b87e2a6fb045c2b350df8b5e1722865d0df0952432a9bdc5af0b8924164838904a6e71e243ce93730f850a1e3868286840b07b422e8204a6e717cc30d860d0c26185c9b953799ebe20d29bbc1eb03463c0c108537583ce072a9b9cc9b19323254597864f0c7a16ac5d88c970312161426485bd254e2182058c4e90be102be057800f01614dc632587d4a6df1b349b1c6b10dfd4d860c492918b564a429abc79d0fbd4d3624884b8a6770f0c229532d929e23f2992c84904214c8e0dd822883eb07d40878226a5c317ec2d592e0a643049c101531f8b1a325a98ec493037649ea982c4950d354c062728528a5eb194c23981f104214bc628192e791d24b8e4a688ca91d7250c47552e18b7e072c96ec8e9129a20d2969c79d257f122c3ef52b791d2253442552af8c263cb2948c5bf11d6250c4218204a4e71b343ee4fad836607827b3c77b0f0a1a62428c90710a13d7e4a688409e5b192c3314f2180e604fa782c1b30f521032781c2051c0b21244a7883e937f06bc93d49378c9a18342e4491f8f3a22363c6886d8c1a1f0a430c6010cb10996020826490b314d4948483b817e4b72417c0850ff321844a488028dbb1b7436d85f08d371ea43ef44838d221a140318292880b012c078435f920e20ea1aec7ef10a90bce35886fc85171acc37e42878d621c92079c14701d1001e0c782f31e5a1fe41458855129221b44308f4d1e42093c1ae8f3901e63d7c0038f5681e70bcc79687f9051621544a48f4d031e3c840798f43055e0d7479c8f051ece0b5c95f89bf191a218412e824f068e1c3414382830d8a1b1c7b187db0d621a6437e86ff0ece185c3e14287850e3c0c7a6818f1e4203cc7a182af05e60b5c3fc835d257e323414584af068a02ec42b894b110e0e8c092805726390d7614384051e050a1e1798f2d050e1fe41458855129221847a6818f1e4203cc7a182af04ba093c1ac936b00ba3ce414186c91ece4a3405f8efb095e0d7a179c2870ff20a2c42d8923126e21544a4886d01e63d0c7a6825d031e3c8412782f31ebe0ffc34d92c312420d741818f031e7202e47a882ef1ece19ac33a86d9052e006c1e8876726750d76034837505c2)))) (q (q (ReplayFast.packedGroup 6 0xa42147c259051d17362d785cc8b8f16bc2e345cb8b5e172a29bc4c50a6d135e26084d689b3130426c430384b60c0a17ec25b05f90c0612d830085ff096c17f4f47800e3d1a1e8c25d07a14ea624993a8a82b1e8c3b5536d84b24db2979c33125e5504e36f8486a8233d9c243540f841e189c2a8540d89ca166c294540b834a2186300864f039a4e2c43054098086029aa03c165015d326624c8c98a80706941fd44d18b5e1e3c26852738f4e49caa00c4e50be14ffe28685f0a77b1e743e34907919620d40e485d70346140461f85952779236648388d8a7f71db424352e3a5c6234a9ccc6b70dfd4d2e0d981e29d4b4b9c27e492b821e044c0154849835e49ea420c0d51f1d073e55181cf103a21249ff8ea51082183430986172695210675293570f3a1f74393846d27fe212440e81cf15464fec1ce939908ba12c445b892d12562104325865f0ade4fce3c487bf0fa21b7c38d875e90832a8c40e8ea510924fec9ab846d039e4ffc1ce939908ba12c4459894d10821e745a788811a4e1e1c3e153999a064b3632583ac9d4b4ffc424881d039e2a8c9f994011d4a4b343f38d2b0c2218249cc52cd8fce2d42752c81d15460e749ff88490fce2d44695864b1e5a197c75282450b3e05940b487031a2e4b3403f8f449d4b4ffc6958239076e3a929e1c65303460842752d3ff1a562a8c40e884927e608e47528ac2910319140c4820490932074424861b0c2a1faca024849a7d2207455187eb280607b4a048421082634ac67b839d0c963cb43d48235047e197c3ef87dd27862b0c2b7846d0e4e194ca038ce704262124427894f125a206c440813f05520deaa04c81d280611740f687eb15460e74a028f2d046a08fc9e1865308e612c4458894f1092084c3f39407958603ec67354058fce34aaa01c1cf103a50063f38d04a7ff1fac40e48cd928623322dec5ab0312081495085bca69734546818d27169e01fc20f934aa7fb1a647b3879b0f7d4fee209841f27c62d0a9fbc8930961232646484fc908f22ec42353999a2e34a403f934b8c8a06240e39379040904ee0ff813a9e0b035468f48cf835e08c405081de911f104c78248379276223a40ecaa3119e4fec5a288371a1e192c309865f0ade4d2c2cf85991a1203bc55d83b71a16191c06a852f00f20e7c0a08ef3103a14744a68fe911a61d2c2a3534b906e343c46786130c961e743ee87890fa24dbc3df4837a7f62d144678aa30c9e1904300934b0c1a185c6868d07031201fc2c886e710c224044a188cd106e4e629a5caa3119e4fec5a293f70c0219043278419034a4d2c41b8943120221842c58d08a7f74f6446753f98c364f829fbd3e319d54ed63c48486919f2a8c68893f7168a10943f28d0f0c961b944678c3f276a2a8c6888425047219943828d070e0601fc7a7816719b60e2c8fa53f7a7f230fc6888aa30fca343c32586e50c2a198c32f823f0ade2aec1cf93fb1a1603f46848647232220744a688d327ed4fee5518abb073e0edc2cc87031a1203bc06a8fe8a7f34f149dd8d0ea6fb13942cd937ca7ef035429793f58a8e1c6c3eb53e59a1a4e7e307939ea4eb126434d48c991ba23222e8c5ab0b790fe606a8206839f0fe432583ad154649d42e893f3039e0fe4325820d27ea4fdc308870327ca345c37383af23e94fde55186630cbe09140b481650b3e1c0c3f38b511a2e01fc3738f44a7eb0e7455153f38842107c5a853f18c8a4b7e0c492e08ba30fe432583ad0ba1224e7af88b28ba3073c93a81eb0ca62a8c96f85d30ba24f949828cf7082649dc23b884d1286224c1fd827d19cd4fbe3868bb0a5bf0fe430a864b0cbe15bc331823f039e49d40f5865315464b7c9f28ac3260a33dc209927708ee21244a788b11036239c25887d50eda1e4c69485ab0c8a16fc0ff813d028203f403e8d250b32345a9f2c7e724e94ede4668943103d49d61fc864b039e2a8c9db88cf075a3442467cb45034607ac329820d0c0e49d44198839129e24b442488cf042211b45a286070dca192c9f293eb8bc21f7a9f2cb450cc6197c122856f0b3e16746838d0b00fe137c28053b787f2192c1d693b6a7a3237440d53b795460fe468886151e5a4c1411f8ceb08364ed65518abb073e0edc9da8d088817191c20543f9839e2a8c9e883f927d64f945a7841f03464fbc9db8848a7df49fc9828cf4a7db1af43e953eba7b24f429f4c78927a94a463229290a7cf186c3e153e58fd60fe29f1c7a127c31e243e153df84ae0f729eec4c909f94f6e3268d09099234321fcc9df1a1e4f440e78aa30f120eb43e9864d1a1a17d49ec8b4507f210642438ceb0d620f0c9e3c3dd278e0f7a9ecc78927af186c9eac79d0f854f4655181cf03d64f249e88d2b0842194c9828ce519ea11e413e92770f2e06ac9e9c84d271a0fea9e8c7eb27911fee00688fb0ff5171624a85c4a73f1e4c9cf53cf8d621a629e6c29b218d33be55b80d519dd4f2e2d581850b7d4f269e28d0ea78f014413c53c58fca344293ac1a3084a4d2a474c653090249d21fcc64d1a1a16ac684864103d6194c0d18189269620d441b894d128621044748901040616f429d8860839f0fe432583ad07f2073c9e1cc470fce30fa411c8bb1045073e32583ad039d4c3e9c4881e91bb253c46e43ad8f121f520e7c1cf03ee2a8c1d68421082633dc249933a9d4b) (q (ReplayFast.packedGroup 6 0x2d14300876f00ee137431e865911fe4a949b040779a1e3444394876f0c7a2d143008007103a3c4c32c80a311fe240468392a5119a4e242df81c90eda175c03b47299a221dbc687863d168a180440e80730cb223fc95285bf0ba21db426387291a0e4f6c3ea4f4d83d624b410780cf01ea05b2479c64b0cc9218639785548f5f184c333476f968a06245e446e18a5e1542329c6270aa1137600390e280eb1b6414b4007800e2f245a280751a22181c26e841d19d6503c32d82390b3e167432e8c3f1a12341c68581eb0dc6137ca1293c3109a233427e84c7099234342edc79326f517262e6931107c913fe38d87d289bb001c5e48b4500ea3444303940f0cb608e42cf859d0cba30fc6848d071a1607ac0d1852f09be0d7468683c5039620cc96888dd0422153c23687270fc10f160c285c886bb191c0c493a309921b820e3c4c91a11063e3fd88f2800f2f245a280751a22181c2ed80070472192c61f81eb0346063c20e8ceb284a4f0c4269389039206140d0c1891a1a18242e4418f800e2f242ed80751a2208e461f8b450346181c3cc81cc800f176c5e48b4500ea3444303881d1a1e190498188ff12024a944669389038e10741e281c90bae06841ae8d0d0f26001c0518d070f6e1402003c007031e0f721aec2990b7e1dbc3da85011a0e028c7a384dd06ba0efa1e2cb4500ea344468781c7083a33ac5e493031202233412485db0c0e20744ef89e3030a0624686864d0f26437c2e685df0c16131c68384ff0a06137c3da8d0b26223da408b856707c2023c04d8535078a00aa0e3cb4517924c0c4809389119a19042ed80751a22181c40e8861038e175c0c281891a1a1e4c32685cd1e9a131c05184ff1a0d176e5e480751a22503c11c8c3f272213c65a281a303d6194c30385ab0c8a06243cc93a3083a33aca118d07284a4f0c4258853254a17442df84f10f5e176aa12c46d0d35508e32594218c22197a3ccc1eb10664b443cc541f8d6a1362976c1bb09321ea49769289021e4eaaa09c7390a9d503e03a93c8a8174b740e45391a6ee3432976c28925d94dde32486090cbd4da6a0c863f1a114d863d985bea64b14bc2a7530787a60b1c20753038c82506267cc3c30811278605186f919f214a24eed37b21be1bd41f7407580ea1cae306881d0f0e1d9424386f5126e193439547658df2121a395d37b07df014c26c41ef8c1a06143c690de80eb2f245a28d0d0bf619140c4807503de05940b48d0907de196468782390b3e30fc68381a309920724370d2dd0ba107be03a8bc9168a34340c486450bf62074684872b0146341c26485d111da23bc9608777272e13fa03bd4130a0101d65e48b451a1a062432285fb0b561eb44f089dd00e63424395816907de196468782390b3e167461f8d071a16194c0f581a300ea01dc26484df0a5e24cc2e880d111ce23b447792d111ba18ac47892c10eee153c3b284fd27461b840f743ef9a122d1468681890c8a17ec40e88ff254a17442df83ef09921db468392fd8c2e1be42938cf98bd61f12395cbc9168a062432285fb103a1cac2e888e7254a4b4447f86591a1e08e461f81eb03461e661088cdb090211fc675930519f11cae26384c91a0e1ca637c852487df20741f782e10df219e635a84d487df09cc138932e83df1cac39486790f3223cc1f787fb03de4f0a96ac00d101d4b3e3d087c4903b20745e452c98832502a95ec0450092171a032c0650be14a8e2728522a53b1ae435d87bf0bd614824a7c5410a9e2374468494da5921c0a4a5c651281d252639987249287194c9bb49418c8a4d82337c2b70cdd24f612c92fc9277094c98149338b564a8a496c64f25391fc6300932486a30d443f849258c9e4e42132c6af04c9247612c891c9247096c48e491b84a24da2295c25b0a55244621092d4921f0a9495e490b84aa4c1a45dc2ad259d084e329821284ff094413f43bf84aa0efa1dec25507790f0612a83c0877709541dd428384a20a0a140c25105010bbe12982ee85d7094c17542f184a60bc2176c25305d9132e25f84ca899b12fc2664263849e098a134c24f04d1154632885508b7f16ac2df45bb8b5616ea10bc653042d083e329820e842b194c10a45558ca215522a7c6510a9d154e328855284cf093c1334261849e09820bcc8bb02f1003649d800c905724ec41548079276201a44dc93b11351fce4a587f291f7252c49948bf929622fa452c94b114920a64a5882890af252c42b48d7925a235a43dc92d10f5208649688208fef250c3fb48f992862502412c94d1049234e4a688d28c57253c31548a1929e228243fc94f10fd22be457892491ef22bc48d48c7915e231a40cc8fb1031202647d88088f33248c3cc489d92462272416c923105923d64a488f4915b252445648179292205a3ccc93d0f3119e6487867891eb242c33c48f3922219e2315c8f70c55209647c862a8bb723d42ed47f791e6176a0bcc82502f100363fb800ca83b1b1c142c2510509506e0d582118ca60842a0cc6010cb3193c32c52778ca649da268c64d09a1233e30c88ce899f00fc267437584b20dd27a8c2531ea14d6e12d935aa6530964994483b84b620ea962c25b2589505e36c92b8a51b096c94644d58982135226dc4c109b5060e2da818284f3095c13c429584b20a5214bc259052d0bee12d82fa85270964149429184b2) (ReplayFast.packedGroup 6 0x4fbe3f293e917a9341e0fb933a8de3341c37886f70d314f963eb86b90fbe4fbc3f04d118d72343e38686989a1b4bac26543c581fa0f142a94d0b8df21f1a684c6270a8d341e03981c51a1930fe0d281a3156e08dc61e4bc997922d343008d26979317ec2fa8b4e957701e496448cb918e217a003cd0f000e18547968d0f000e08fc55d8bc91a12035411a8c3f0c2a163c3258d0b1a0e510c68886030dc6232c9f254698e6a1ccc34c54678d761362465c64703d61324499818528ce212c46584fd0a06175c039821103c611b42f787dea8cf4a949d685ba9a17001c68786150c96197c11f8bc9039e2aec684858f01aa191c11a8c3f03d616640528d0b0a5e03f4a32819f0bae4aac2a8818525fa237aa32c58f0a5e03f4107884b109e234c47185470e76154aa2ec7dd0fbe1c9c236945d0aa9518e0f582109e9b03f47a654618b7606842a4545f8c864a6c0d085baa8bb23944298212a8b720fc96888dd26d34da41075459a3221cfc2a354578d7e1352a2ac18503c5514e2f58528a8a313942b2544f8c4a151aa26c79b0ed5077e2f085ef03bd512e02784d6a893137c9925447822a00aa9e2c069052d252e26f894a9a1f343ca2193c4a88b4cb432c5443a7b2001aa20c09f03b950fe3ce87dca87b027c0f2543b843618e2a1cc6f50d3150de05281dca86b029495554338b1a1962a16c5ef03c9343668685d0a857238c4815429835e07929e4d3c90b7d4fee2e893c9a54a23fc32c53698bae1542686c4c70a4d2d1623e81f128350f16313820e83df13942d24007800e2aec0f7858f1a1107be0f783c50c964f241e281ef255e3444a148b45000e2aec5e48d0d03124da4683807b0dc64bc46845369878a07bc9aec64b120d4bf67af8202903b4e2c98141ef9a1e4f1440e8d0d0c9a2d145e480071576343c2cb930311fe1e1c30681ef26f6131c68480d526d133ae0d2841d2745207668793c5168a343c3008bc9031219040038abb0b2e4c0c47f92a50ba2131c2df876d12024e2446693fb168a207497e935d00e633ac0d281c8a7f7341c03d8cdb0dbe4feaa14c3c5168a18043038d0f255e3442978c4c90c864bc42e8540b809e13629e4c6090cc54ece05d80eca72f4a942df4e5da81616fa66dc5030a0216e49cb49078c22198a2edc7a909321f8a1e2d3b30ade001c55d8b451cba196c32e8d09285634443038cdb1a1a16bc5e4864701aa0f14a1688451ebe235c2ed8d0b0b32341c03d86e3120d176e94d84c70bb5336e5a2942b1a22181c68493b31cba196c0038abb0c86336c2f38bc901aa0624a16884311d616fc3b693b31cba196c3ea4cdb968a50ac68886071a1239749d9856f000e2aec5e480d50312336c683807b09921b8ca144cdb9cba4f245e480071576342406a80ef276616646858abb0fbe088466d83b3072203fc7b9542ba766397432e865b103a50ac68689370f0e4dec0299431890e50be37c86f509b150ae0038abb1a1239745e480d50c8e4ecc32e865b168a0624a1587c70bce4fec421942d840607a49e053fb968a17ec47593fb0b7d50ae72e8bc9168a06242fd80071576342406a93b30ade207436f86f91a0e01ec2649429a6d2241aa13c05f0151252e07e894aa84b125c3ef540f8fbe1f742368727042a154c9edc8e3109d02c603380b0a7971db49e553c9800e09129d9cb451cba192c9768d11000e2f2412293771a1a19140c4927519d606949c9c41d27234eb497053698c8e3d7c46982030c4e150a9b0c7a5078e1daa973d2e70b753976003824c93c7010c07680190151277e95685610a6d21662728566839b069420e81cc8f33012426b44f18d721f12003c0070ade39744798d091cba2f245a28239187e068c003881d13be278c2c385751a0e342c30880a309ca503437c8d110c0e216432584f11a1a0f143cc81cb083a33ac3c990df275606f4144811500e121660888858a5db184c32f44f1968a181c72e8239187e068c5e480070ade13c40c48799039141f60d181eb041d397672e93c89ed323f4968820e9cbb343c0038e5d10393d361018ea59c0a083a72ec5910afe341c68589e18146185c37c940c8e5713242e881c78a82068646b88ec80ef190c72e4007800e071c03b8d090b3e341c2ce8d0b168a18143958d110dc6068426f8bc90c8e278472ec4c91d4a17420d0c1850c9606845e449e19a1a27763048f2c8edf13f497185408e57071c00392ae838f343c3f281c689e706d401541c7968a343c3008077000e20744ef89e309e64da44809389038e01cc047809b029e07240cf81a3187e07d49c98226838f343c27981c71a1a1cac68841c79a222f243208b450c024da447f92a5103a16fc2e8876d098e4bf40e38d0689e734445a2818527662f2226ec0cd005501de03b864b000e199403bc76f00ee34345a28d0f0c021374003881d20fa13cc688841d19d62f2498188fd12024b449c489dd187e068c7a68073039127760cd89df13c64bb2279c76f000e41f403b8d0d168a343c300881d13be278c5e4930312024e242798f130392023c0cf81a3187e07d49d544f3968a343c00384dd00ee34345e493031202233447e86010c9e20740e1864d0c1a1e344f08d071cba4dec26384f311e213f43ca86df0f8913ce683878d0c1a13cc4ee91008edf343c3f2818500ee343449b8d108e531afc26c40779a1e))) (q (ReplayFast.packedGroup 6 0x3e1c1878f8297ef2a1c06b8bf695a3036c0698ad0a9fb0cac8924d179a2e212a090c64d0f1e04849bd54fb8fca2842a7cc2ad2221451638a82fc9ff753e48a2831306223fea8a2d14506323e92a7cd1c322420cac7e554f79446284c8de8a06845749c411580e8a9eb1f9469954f38fca3592a78cda917fe359c5708dab18ce34f46cf81eb0356531ca3954ef9fe21edc7fc54ed804e00a45d853c5802a005c5d8420b8db24f12100c2010c46082aa75c5970b1629caa74c0530055539e2a9861f0cb1539602794e3817603aaa70c6890d1e1cdaa6fc2970f4e1b643f154dda8ee23faa6dc45108a607e417f52fda5fa212aa6cc84b01aa191c97e54d7841a091aa65c63108a94ace29a802a92571a1437d422b8096013c2e341b9a99624aca65822d045606e4959408f8136023c015481d903a4e8a46ac4c909be18f446a54d5a18a432421b90b0a9a707dc22954d183ee08aaa67c5e30bda149aa66d3490505532e0f981b50451232e46584caa993122411554c78bea190442592d11ebe4a9447e82030ba214ec32c54c58bea19142c680d50cb224b447f862711a64a942a389a70b7d24664048918a987157c2d254c1808603aaa5fc52f0aa5504e5d887de89e706e4279472b8b0e14bca09872aa6eb06242fd81eb26e952f62ce8664a8bf06ac26f848129612e0e2fc860317054e0e0d281a317414a6e94d86630bc24e0a9d0c6110b3e14a294dc63109224e849c148d5a536517c46a94bb919a1ec427e54b98c22167c33352df8c8a069496f54b783d64f0aa5ac60700f60732a59c68d0e4952c60829487a90e085aa30c643099251829bac1ab26ea506aa57cc41101d46f623d82e5237952a6a5494b1295e46b41938fc8a9630c1c18e831b1f9d52be18783111fc552a6a5491331f460c5488f54a9a9523e841909124a95b0c1c18f831b23ad52ae187831323fd52a618583091f5146e69018fef062a46e2a4fc5ff293d529e0d1937527855296029932ea947190c29780770e961caaa50c1ab034a2cb2a4fc5f90c0e2e52284c5190a1217c2a4ec6d10d9e17c2a4dc58725e152565cb86011bd952460d19374a8ef234c2a3546f8c86151c0d085bea8cb1acca4a4c9184c6324423553e581460b6a9d6c1a503954e4e26485d0a723004417f5321867620f27a6c3a50699397617c88869a4b3dac77f81332055345e7af8206987b4cb45ce4b498b1a03544964949a8561552378c6d3052d0d7e1af80070de225245a68b49192a33ca5a4c64b0476310c0d18243157e2d24689860500f6192c11d8c4313d227ac9c58b1f1a5234040e681e716892d260f586110cbe346c2cc864701aa51946904b1f89164f943ea4ab7802202a24a4c0070de225241af4a6d8c264f8a4a4cc951291211e0d181eb0bf606243228e5d0b7e239c47792d1108e4c8410749a985960ec24d3c76d09fd252e2fb872a929308ec4d38b1f03d62d0c0d5824314da25d44b9864b0c8a4e2c5a885f913522d1c2ca864b0faa1f5c3b687911292239c2dd84c9169125260d592d111ba506c4a5846d169625243f049a983d6184432f8b490b320354a328b4a934f0624325864504762adc4d389a9187a06949c59393188d2ade2fd81890c96191412181a31a2e1eb455b93911a4a3d346765391834606243229392956f06243228ab727214e2e325946e9a4b068c0f586110cbe33bc2cc8203292233c268bc1a30bf606243258645271651dc6928d171e9b01ec9d68e5c9a4b07ac308865f1a3e166406a8f4d1a49524607e8ea4a8ef068c0f585fb031219149ab949108da1db410892b70b7d4e2e325824312b2256ca378ac28de31bc461fcd27292651fa5e4d477107d1bc60038c9529262f241af86f1169e1f945a846f1800e30fc11b938b156e527c0c486450fca165c4f989f119ee12443ef8b9d034a10643f085e10bd61e8c47f890115464a949c485bf03921db403d87d31a2e1c34378538b831219149c58cf51a562b040d28ceb25c220e43b687b1092222443f087270fa612dc38d837d1a3a163c3af538b8fca33dc56181a50b2e4e2a61fc007048e049461f949d2936527e67a841d1a55526e32287e5188e33dc0f5841915460eac25b846d04224b4447e949aa93b062432281cb10664e2496889012936311467a81eb11d23392a4dc6590fca162c68f5499818a00aa55bcab7083a2b0aa4bc5672571525635887d2a9271e24a48c4870fa61ac43e9879d256a1f72a47c3ab096d52362489356a9170e4409f54898e2a0bfaa43d3db0aa9521694a8564a9071e443e9538b83964e2c5ce5481a7120722a3ec0bf05fd50260319408a7df131431c53c1820a083a5cec63d0cb10d7e00393ef04862a045868bd10bf6192ca3e8bd5173a2f2c03d86e306be251664a8bc486bf10743cb81cd06be25149d687b8973b192c11d8b9d04862a04308865f0ade16645e780fd179a14bc0d1940f0bce4f040f4820f109e238c5e1872f0aa551f6325898d131651be309879d0fba4f543e387d70f0a1dec3668d0ea7df2f4c00393ef161a51f4a37547f8fca34a2a3ecbd1179618f42c8935725a612445e38bc30fe22e72a3dc39101f604faa3cc4c9249151de9688b44a8eb1b343598698a8e7120407d8214a7df4fbc30b947197a651be3f28bd4a8db07c4a35c47f04254fbe9f78bd2a8870fdc3a0843706f1) (q (ReplayFast.packedGroup 6 0x1d2ca855127a91e09e24c8c433087a03bc8938fcf04ae33bc5688991176128265048a0b1761449e077843d08663f3c8eb9125065633ba80bc7e10e1a000c1dc91a30fc21c3400183b90fbe420c1ee8fc18f221c927a5c2a1054e44ca66ccf4b19b23f043f0870d00060ee48a590170e493eae10c8faaa07b53cc6b35017a8ca1af480b4fc18fc21c3400183b9093a452c7e094650d7a1aec81e91de9f831f8438680030e493eae061811899b33d2c00183b90fbe1e9c3f09357192a1f5c3e98c9d0f223f447e084b71f560eaca818aa32a1633a413e8cd89f831f7c3f0800307721f5c64e87d30f223f443d39357217203bc7e0948f2a0609e480b4fc1a1721f7c3d39357009a3f041d59503202f477c8b0830f24853f4612d8715247e0c027d5c0030fae03bc1dc8c9d0c961f849ab8c951f56451480b8fd1086e443e68287e51a05405e8a2910e9f57000c0778c95224d3d2e00183b90fc232547d587d7193a45147a580ef2172405c893d00519de0fac91750178e96405a887ccef07d62ae421b91c6a02f03bc8f09017086e2ae655c8bc701aa33f285cd0b9221e478418a9016a21f0c5c1968fd0a17349148e7831920093d2e3f08003096e0ee47d587d7193a45143e987910fbe17ac2f09357192a0eac7a590b9221e458c8a88317224d443e36f92e904f2013402391750a4e0fac1558cb10dc632b27a5caa305560ab4150910f04f2011c7a5510f8e96458a7d5c4b700061f7c3f0870d1f5646941d5908315460aac15091489f571f841dc8003096e1c348a5910f0fbe46941d5908322a2449c18a8fab02c21d5c8af51a58fc212dc38683b900060ec48d1c725232f09cc3c883dca2eb471c91783151ffd45c696888fd173a1f9452e514ba9b6451289ac1fb0c7144660eb80a6a21f097c3f084b70e1a1b7c13d800307721f7c85c83b107b60f7425c82dd0f221e4c0eb804529da067285cd0b9239e0c44802815d21d942e6193830f1fa2057485c50838d7a4f1413c4fc19f82420c8b1832322a1420e18d831f24893f0689a9207065247da4e1c0470f931af413c4003a1061f5c0018335096d000e64a87df0f461e9c84187d7247244649ab82f30faa544c39187930fc21c349e2932f060a127400187c922ea45bc8b6910f234a45c23e4c3b908a21f5c3e48fc1224e0a844e183eb238d3f061f8914b0866449415089c39382270c93e47c9877211448ef950b24c1000e1dc8451192a1f7c3d187a721061f5c91c911926ae0bcc3ea95130e461e4c3f0870d278a4cbc182849d1f821f2400195110eae40f681e916080071d5c0015037886e10f48ca4003a346466c001911a9f830ee422891190e1a0c147e090372a16452c81e83f12346000c8cd503da4864974001c6af000540de3518003207a215498487ef206e10f48ca82a126d6417c8b2c55f0e6d40de81b8675077a0f0400582eb0e6e157c8b283f105424dac82f5165a32a0da4820503d8d4609a413180410542465a81bc2f105da02e439b855f20be0d8c8204003886e11948b288a711463104984826900060bc27e0d1190e1a0c14a8a843708ca40dc45388a3106e4c2417882ed001602e41dd87370abe3f0481e5515a2a2445ca88c43d24c30fc48a5ca09141649f288cc259052a007c93e50378cea19c421b8465114e228c41b886526120f041de800b05d61cdc148855f1f82446481e827d25b53f061f88369206d1f2691c9513060a12743e48fc10cea49848aa915f086e11944538837077a0fa48a552618cea19ac182849d22ca49249208041087a09a442a87ef05220ef41f89198a2cb19d4335843708ca229c620883704d200141e047c9a4ca493c8b280410d5e09a4a8587c8a4730e9425b51a5886611943518041114e31041344fc1aa260c1424e84b7074a0d041488fc122be48e48d083eb0cdd3f0612a843d1f8221c44398c4111521194924923122aa0adc1325083860a0ee43ef87a70f4617ac2f087e126ae325424e864d0c9654448d2826b04ea09dc9979083176249f4a3495030e0e1c5414884b707520cf42d2852115e2497c93094f1a49e1d2c92852618866119445193091f8247a43a591e69f830bc417680b706c63f0292fd25f0e964982841d1a504d60ee464e864b0fbe1e9c9ab8c95003e0a54a8a83d9096e0cc419e94f12a06542ca8c9517086e3f448b79083238e07fc3db83eb17e5545e8ca922f07d6545aa8cc43d086645b48e283f12a2f0aac4e15515a34a1f4ca89c33f096d53c651187e5143d46961dc91a527931f3c1ee51a587721f7c3f087d30f2246949e287150696012c1ed51a5896e1f4c3c883b92a2232743f087df074a0ea48d2834b0e2a4a3491fc0251761469664a87df0f4e0a449ab95030fa61e44326932f0eda0ee464e864b0c7618c43d185eb0bde17843f0851501d6009405d9469045e16942908af107b606148d2923d0fca53c4a858cd30dce375a91ec5f52791469657885a5247a4694a85925f29e20fa4a7951a58e961edc8d2926107e2361291ed23d0e9648faa88c023002a095c12d93df0f9e0d1c1a583a901d5543e3db8ffc99df33bc5e2550d8f6e4712a85d50b087a10cc8ea550ba48610dc8ef550990462422114c233045130f62fa8c3caa0f03540a05505875212da5fbc2411e592b6e5fb80db01a62b6aa81d4650df954060c494c4a9ff) (ReplayFast.packedGroup 6 0x114464a89c1138a425c9ab89d104ba000c3db9216a12f11ec4de4d05a10e096412e82a11a09421e12d825d08a209648c5921d244a470421a836313ed113e22784b6a0d717ac2f0906aa0ef1aec35f87d2a0d7149c29081650b492eee3728bba9f831b8c5dd4f279e4e0acc15382bf1e2d3c9e7e082b905423c9a7e0d4f91e313ee689e83271fdd2c7e9a780ea95732ae48ea9157060e47f255ccab906120c6c8954ab9a2720c3c8d944dd89ba455c805831d23f9137626e8fe906363ec226ec327064244e2227c7df0f4e1e8c26e8fc1089d26463f28bf091ab1f945f1444f889e137446a87df0bc2048456d84b8889f13743ef87a3192a113c4c884510f221f4c35e8fb90761264622784dd0fbe1e8c64a87910faa1f4ca6586bd1f21113e4c884dd0fbe519433e85ef0fc2452c8a2935b089e0ec458f822f0c9612e43c88273048e0f940eb82dc91ab137433e89910fbe1e9c2f587e1060a520c35c87d50c5e2ae446a80ee9f4b3e9483591bb064e3f2a835c30f06223fca7d2d121227e0c547d24ab9a9061ae433e94650fbe178409086bd0d762ae4835907702d212e283bd077202e421c84b83270eae475284bc7571fad421e3ab912aa0ef40a483b8315061e1d5c7d85077a0ee1d5c8ab507786221d5c8055029a05245541889008a0d732543ef87a30bc20484a4186bd0d721f5433e94650d762ae4a658fb9206f0c141d85029862a0c3c7d75017a3a63f5419391289f73465c7c8c3e515e305fc1e84ab98faa192c31783050fbe1e9c2f587e126ae4d6c17f87370022008405f856715720ec42d49279033a0f9255cd48f02d2059c5788ab89e0f16e46694ab9a14e43b484a902f21e62ae487c4af195e20c9c846909b212e40a4783836f055a329c3d8909e95e33e747c18f851f223e5c7b58ab985420dbc3d88ca691ab3f4439b44dd9322000c3ef87a70f4617ac2f087e126ae32545d894690e0e1c3438a87d70fa6532c326864b09ba1bf446a8ab907a212e401080131f72057456d8af12003400480b8fcf06263ea280bc31929f9400680691590622475a578caf11fef3fdc18a832722593fde7ec830f1f652bc6578831706523e827dcc3b119df03ac1a54adb893a0ea456d4af1893a033c196834b07622b6e11e835e9573235424e8cef15722b6c067834b0762443c67e8cff0d5200e4134885b10be22a43ff846b0e3e07fc29e8af10b42059c0b48527294a41da677d21d0e96487a56dc8d5093a2ae456d8af119de1d449164cef99de1d3467e4d05856e461a67fd141086a448267ed227086a470a677c46511464c243a69227231a470c64ec36305d92bc69119143231248a48df8363054210d464f4adb8b4a05841d4910f1fea10d47e54ab9860a3fec80b815d0971235624e83d907aa12e455c83a9047a05740b4835f11aa2bc456d87571ff12bc63ab921c95b70cb418a91c295730ec42d28275067a4cbc2908af124363fdc9119189237e421c1b18435127513763ef87a326ae1f845d8870d0fae19343e9864b0c621c54a6594691322000c2f585ef0bc2325424e83a50756169407784b909ba0f541ec82cf05a214a40f18af106be235690d8ff7065a48aa26ec4b901de1c543868713093a327446a8ffb07b613740cb835e91ab03bc2d282990e2a1c341eb83d100424a1c117824703c6029457888d521722ae456d8cef23a633ee18c925099df0cb4193843522592b6e8108fd5062e402255cc0ef15b63ee480083ed207923568358cef206e341467e8d01157233fc6818cfb0bf22352677c0ef248240249188cef233141ae07791c91faa45cc8ee8cef87da33ba81bc4352342457c9b5906a89bb12747fd83db06be08cc0c9811f09b9327624e801b07a23fec1af82330126047c038499180061f7c2f585e10fc2325464e87330e1a1c544c887d72996537c961864b001e0064031948f247203c425b85a505960b0c2948ffb15e2486c7fb9223237e10d455c4c9d8fbe1e9c3d18bb1193a3f0693e9482993b1f7c3f08c950f4e1e8c295829129be006c3c891970faa532c1e843f18dca460a001c3b90fc21f7c1f88c9d00061c348418fc107b9405e07783b129513f460a381610acd3f063f083f1000633663868fc0993b1f841f8870d00060ee48d14a09802200840ce443d801e006c0ce43f180060ee49ab87d70c96327480b910f00064e9c80b84b70fae32549ab87df0fc20fc43e9864b077232743c88cd91fa21e8c24e8a0904b2264416182cb07b6537c25c94a5003e0d7c93c94690b4e2bc492f843d0866474a80bc0030fae32549ab87df0fc20fc43e9864b077232743c88cd901de3f4485c901715b6282421e84331322475c19584b70586449280bc0030fae32549ab87df0fc24e9c1f887d30c960ee464e879119b203bc7e886310f4617bc7dc82590416264411784b9096e091c16182cb07b6537ca52801f24f251a42d38af120423ebc19490089f733f147dc83171f7d33667e8948f132228248878cd90e3a36743f28d9e99b345dc8ce8315062e0c3c7e2911d009a449a504d03722de10cc8b649918f4e0a421f8c00307721f7c3f09357192a336480b87d70fa6192c64e87911fa20fc43d389910e6628242d2903d087a10cc8eb875123a528261f8948f0dfa40f421e84332a161d2c8eb499187e21e9c504843d0866475c4c8948f0dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x7c3f387e51472000c248848b13660c0c502896728724a043978a530ada159408c815302aa12f24b3c7e50fce28e40018a05003e325414b849113661eb426284c30e4e538494080f501f6159c4b3859b149a1bec52191350756271289ac0030916281424884c1098a16c4014802522fe132452c864d22694a063f287e71472000c2458a1f092226cc0f88c9529f606ac502846d042e213442793891042324c9d38a5929ee12f44cf8ceb130608f452689670b1e0e4494054f786fa0de41bd82e504fa27bc1d289cea873131426180f5020a15b4529472b84d60f72314c1110a6a159a2e3c4df0c8e181426481890ba201dc47388dd0e55170e32485c68887170c26d4441888618a422046ef8dde50e24a0c5fb128153ce2fc85bea9df185479654e3818a5222076c00f003203b2a6fc04f29b71aec997548f8da60b0c35b8279001e0a4aa41c2d104f14d2617d82fd00224d22990c0bf2641518612e825b08ad502638c86989177094445d53c582b250229a7c6bd0fb11f2602687c8a69319f413c5287809e4cba93cc0bf05f5498635b925f809a09e292ec2d7154548fe0a8811ea4731b4c148522f83e24f0a916c6b705a648ae0238278a44f489c42e4bcd8a7a2f32913c80901014896404885ca4471a143924d19806e3462910c51d015548763c08698a43710649ba42958da60a5290cc0630529485e36c8290a40f204c45551f780d20a3a8f0cd4301fa2b128c3c03703fe461a8efc06305254776031828ea38f018c8e1c6d3052547060938059010146fe1ea87d4a37b4c6c8b051bb87d62ed28d2c4ef0b41468e9a49160a34317f46d8518d8d5a462e3b18772a3130a4c00f8698a30f204c06e517780b6452a8bac6d9052545ce1f68280a2e30da405c82eea2df016c142516582b616928b1c70b05dd458602e83732295457e031802aa2971b2414151498e1639728a1c15705ad4506062928ca24f07ac3208202973b17d45ce512191ee21aa889c3531cbb39741d1510f8db24ca285cc03904c11766372838b083647d21fac61b0f8d0fce1fa85d907e5427e15982b91e79425e30b861b0159421e0198f1e9ff71c4419a935a9feb1c3436c91649f8b00e478f4e5d9cba0bba7d2c8c71015372e05b834f05dd33fe397857f0aa5101e2f787dd0fbe1b64203829699fb010c0a194e293e7162c4f949f78aea15ec6e749f38afe16446e549f18aca15b40a785a893cf1834326878726f5279628b86b50092136a4edc5bf2542102a4eac5f728c113c635884f082fb05f4061802a93a7173c2eb8659265a08424e5cfe322660cac8ff498985fa0c0c05f834c8977012435a851709b1114638886bd06721c92227d10d21aa1d3c8854229866e013407840038fbe1e8c9ab898908a2113c3eb864b003e000c3d38c9504520a54a818017004a12dc25d83a901d627143f28a1314a2268c4e98a0712d609f406a8fc50e963f0a4e2ca651422273c50289c18dca106c4adc27d232512ee00b868f0052009434080f104f20bfca6583d11ff612ec4f942298fbe1e8c9ab898908a2113c3eb864d0c961a3c01480250006325424e923909720bfca6583d104520d7ca7b87e5138908a6228844f005232543ef87a313121f5c32692390d1e009425b82ff29960f443d387e10e6e005c078948f0c9618c426084c5003e000c2f585ef045204642b385a924f2029416892ab1ff606144f3898d13d627bca62895a93131144227868f0d021c9491c93570fc21f7c3d382f31312114422786810d1e1c942f78631139608a43e7864b09821314012801f0bd6178439b84b7075204642b385a90a4e12e40eb89c093971144227868f0d021c944c4864d08a2113c0148017033a1f3c25b89c1867e0f924c4c7df0bc226245fb8451089e13142f3863903d21a3c0128681003e1f843d385eb26ae32549d384b9047a08cc392923905e61cdc08c85670ade009400b80eb13821f945088a4d133e273c4b380d50dca106c80149c1942629744dd8a65140e17d48b888e89313114422787df002e1a3c01486810f4632544c483d1274e1c94a89819d07b526269d3935708a2113c26287df0bce18e40fb87d50eda005c3478681003e1e9c64a87252a2648e414a9503138212dc1d480a713121b944d2c9a5229a446c1548f22934b269414e82b51e5d26967a7829f232526264ab89cb134a2624423897093a328444c1899f25be29624e2ca11143e46f450249c19426261c52e89a32942274c20c93f089771f944f744518d06005434884510976256439287d692b3193499744bb84b6095c00a80232a0a27dc3ef87a726ae0e94a8189c088a3096c12b82590d06000c3ef87a70bd617849ab845112b20ea41a284bb0486055c0af85230df60b6c8438f2713a21f944e6495992b2523c9ab89f100061f7c3d3950315461b94843495984b6097412b80031f4a005401180f088a31f7c3d3935712b2540c12d825d08a21a4412b8683000633fc4e28fa513b6275491092191fea279429f872519f9341627786fa93ab096c12e845113b632544eb847b13a925664e0895919ff096c12b801500460e944fbc0eb0689256612d8257002a008c12e800326ae03b47d2895913e227944c580d529dd271600a802301d12706001908704b60974228825704b227046829121227e4504889836319fe27da4e0c25b04ba) (q (ReplayFast.packedGroup 6 0x579e025819cabcb2394429820ea90f15ec26f8105290d578e2998564abc31c9ca24548788fe1cbca4343798e5e0de2430c4df10c14a2e0d1928b041d577e02f802aabbb224c10355db81aa132449955d98066099aaebc09d032e0772aeac64701b6081aae9d2d9027d5696ad282128b27164c0a04d2d88f234b2ae8c6a304d1573e586826b161557360698206ab9701a408c558f8992563ca24c571289157262ad85f0a8b703f4297945b040d1b862b986e0ab8b1b943718cbcab1f563cae255c7899257162fc86430b754b1e9638638ab871b7c0f744958f5212543f155c18d761352adfc49b0fbd56f6272859b2a6956ee07d95baa43b1e4490e55bb81fa2d6aadcd2730df556de082945ca7bb161c9ee55ad8b1e035cad695a6ab3f1844acf52c7a58e1154adac7170a6d56ce1c6813cab63179c3ee55af8cf61cda9afc60926bd4cce2619332ab5b04f446dc82311b556ae35d86b10a4156a607d88212915569e2c780d70e3a151aad2d2d9027919e687d86792201568ea3487dcab431ea43ee559f8b32197aacec0a32b371ac437d55998a5e2092417c8bb00b620baacbc38f073a3292acac7fb10d1564e2ba81052a8956462ba8105042e4f6caa2558f91c623b2ac6c6810d121beaac5d49d0df5562616b837505c1561e05d958580be0462ac1c3a50979560626490fcaaff1c44181557da0ee1352abdd2732a0555e635c94aaaaef1474381557581460b7a4e2c2e50e3a2712ab9c1852ae309ac1f24f919f220f72ab7c0bb02311a0e34186910e491ca6147829100da1b722e1c60926be1ca42e1556d852601b4206556b8a264af426c54b381960c0a30fc67f29650c0638883008a93095c12d83448a8b151430f8548aad314242d445c98f261722ab3c2e105ae1b4c9424f4d84d63d32a0fc511283d13a607d839102790a262f185e1081e546c144409789d2025c293556580be029aab1c6c1067a497aab0c3ff07a14a1e35f9286aabf1ae435d85ccaabb04540b954478222511aaadc2e523890a26144802aaab3122c3f0555788fe48baaaac48b0971554e24784b8870703ec1c1813c83df149c0f78524a94b1aeca52555189ca18a2aa7c063015555362b4856d09ca16a2963d2c708a9172686f860b0b91552e12b83daaa9303ec109444785ca111aaa3c27307c9551639794beaa87003c0088118aa8318442cc9300aa7f4f6c2a8530fa61e0502a27c39d072e2a8a310c621289d54f689d9495236954ee13582d69f83130c2d885f097772eec3748fc081cb0394073802aaa730bcc35892229fdf3fbc2dc8f7e830706b40c155378bba17a40f0551b84ba09642075085a3f2480c2dc9084aa270284a8d9512aa6b14a429192e78d6a4cba580c58f0b1615d458048258b56190c412408ba5ce13f2044c0890002022aa99c1b3287954c61f283db0ece0f42a97c59b10b154b630885990cc154ae2ef8660aa4b167433085df0bc6159c31b8226a727190c9c94b398dca1b8c59c518984b246221fcc64707f1526e2fb949a93bf18bc4ef52f18bee4bc203bc5f700ed4a76358929ca9c3181ca9254ab8e2253826e5c30b1b9527de2bf89f6a233011488c509f856e427a91ec63d2479525618394aaa8e7527ca4a533b835651ca2d6c4952675073630381cc82f316b40bc44438d7e110a9e2c2c9278954a636682f2880f01b42034229817e08a25c1c6071705341e06282fa8927184c9ea42658926341a127c24f04c9247619a891ca7f70cd449152ed8bea18f49fd45c38c12170a5fbc61517ed4a6e11d929aa567192c97644d18c1613422b5c3c9282913b62b5856909da4acaa93c63913bf031c4ef494f8a5e253aa92c797083a1ee2a7ec58d0a9253f45ce552383ee089aa45c07b2915432e865849f0942431aa90c0a30b41547e3c487d2aa3b0eac25e551b8d121a0437e5519813e1bfaa8bc6090c924deaa8ac4c109861a2434086110b3e148429180a30df94a063ce83f49e4f0b3c13c461d8c3a17c2487cf272502243c88d82b11e5d544e26084c30c32149a814d4cf2551405e8149016aa230ea425e550b84be40041948ff6889b113431c55058b122752a7cc989068d291e2d884c314831ea4a7c4a3fa3f241841a991d08af315e42b98585148115e65238579147d537631f85730a5e53745ce54fd91ae240a9e1c4c10986028430c8522a03b40743d8901aa5033c9c7a29139053e460a526c6990982005c0148967149a1fac9408a3d13ce4d5c3c493d9146211b44bd8997033a4f0c4d78499092e0f441ef53c3831207ac9e194c714554a0634c93a7250153ee1689260a5034a040018491091611b464a8a1314ba288c4dd81ab29f607c461e54fb8b162942a7cc1b30be145fe2488002987b30f41084a4d8d3245fc52654f783761042a70c3350e4950e630b8d0aa2ff259c532917f14724a063c484c113ce005c0148c9525a64f641e8819d07bd45fe4cf84c113ce296400b84c50052130c24e935727b250fc4c18249049a06740c484970442287c50294e10ace11741c781692109293634c896714ca130400b8029149a28e44f38a5927b2260c4cf819d031241ec2559078949b1a64526896714ca00a425c92d3091e0f42526c4bd0d32259c5328a4d13de1e241ee9135867e1f4a526c3050f120f749e38a4385a2121a4e2c3852369259e26284c3004a) (ReplayFast.packedGroup 6 0x2a465798b0515ba43b45748abf0c962fdc9668a77160e2a4422f8c9515a61f5c20e8ac91246556a66cc64b26e21f7466c87d695e74fcc56e90ed15d212445648a9d152219043f28b0727b21e7453b93e10fe2185c57953f3a1da000c574444783da117c22350eda1da1fac58250eda1da12743f38b07255e4f6412253b3892e1f7c3f085ef0bce549c9b950eda1da1f9c58352bd80de0a4a876d0ed09324d5a876cad30f3a184c9ab87dd27764acc325846d092e1c9c53b8ac90ade2b7420a8a9108ba0e3c25888b711224fca86cc5b30be12bce2c88af2812b06c404a92a88397069420e81caa197192495e85c2a05b1e2c3588486893f43b4865849f21b922ee86e88bb218e0c241918321205922ee45d909306520c3c193902da1ce42d49908f8c917722ec8168f8d062a0cb485a845121cd40b6026969304f20b0c1d590a5276614548168365216922ee45d907903fe3e34026969304f20eac07748bb80a20f64875969304f20f4c16182cf05a243648528f0f21ca1d8c45d869f10c623ec3d88772ad2719f435e90e7062e0cb485a947d1f19580e22e9602aabf557c2e690df0c16502ab48c6d3265150262d885b30c66502299bc6ab266d5a3e35a84daa2e31c248b8568d8a7213dc265568b8a221352333c6150ccd5a261828724a66f16e497b93370ef11dd62dc92f7266e1dd2b43c16101dd5a1638482f0a347468c1335683ad061d143a8910cad07441439d9102ad03006400880aaa0030ce49164ff782563e227d0d0011fee0cb418b8fa0acff1d8c1df5127806a449c042567d8d46099ab2fc3eb2cbd59ee14e8266acf3539467e8522a75b10549d6567783560852a10c59f284130ae11f8c2aa63f181498f53338c324ccc01580950a4559d60f98226ac170904615553f91ba4b440f5960a8bdb16742f649d3820a11e410989d32a7d59ce0bb818cace359b40f785a8acdf139c293566d8c2e184c2d4566b8a6615b21cec39f073a2b12b34c63d0c7e190460c5127a44a093a752c1eb1d4a449aaaec59b2ab9599e0628302accb08f4a88470584721c12b31d5090279594617082d900c60a5a4e5d6511395598624b81f70fbe1f842f794e3045d597e98d87ef22de19cc1df40898d4213e40448fa59f4a132ab2ec2eb08ce0a02b2dcec30f663ba2b2cc1f1035611f410b565780b200bc0938084917f1a8445d84cb117e218a7d1c05f0152004408e431f863e3e8a963c49703ee4b1a280c5d30bae14020e1c6050bae070c2805173854645caab6cce519ae339cab68c3a891b123425c565580320a4a06ec03703fe0372b29c0b501bd58d602e835905053ece898914d054e44524e5d09121260af484d431f863e272c18d831d2019272e18f8feb064e272a18fc32906560c7c7f14fa39f6658d47d1832d139558d619196349f6744ec7d9832122b15946b2882b3055e4392b28d0d1056e431a119c1af04664aa29b4c8dd25a24da22a9c52f0aee03fc2a993d1a7a24642a45c595291555060529540abcb1634a22933a93bf1e5c20d93b08bdb045c4ef82390c5e18c42b385ed044d5166297857701fa191c06a81eb041e5794425884f11a62084a2c564f8e160dac176564d805e1a7429f84f90995592e224928cac930494b0e85951b65591e3c387d49193337ca778f2d0c962774a5c8b830bc219946718cdd0fba15bc2ce86e309921c9c670944909be232238bc71705fd55b65e181eb0bfe000c236956d274e2d04671841d2c8b0624a53564388da000aab6cbf70fca3392204c4090d0e1e94ab641bd837a1032b20c1891285585e0f884730425583610a82130ba658321e2c8dd25a20f12a73c84f29ce238c2e78554ab5300740118118aa8b56a442755258aea55124b3c68112cd277e11c95248c6f18dc4ef529d8c2e4a72a59c5f52c2d4e4e2fb9392a5871c5ca59492187fe112449092c30605336e3028cda93b719144ed422b8b5e08aaa51c57b29450d762fd835c92cf1a244b345c78aea171ab1fc6ed0f7d4e6e3068787273558f63f58aecac771fac6e1563981fa03ec6ac563788ee11e469a55e581fa57942a95635864a3ea2b11c1052c4558cea158550ac6315fc082872f29ce0852b17c59715754b2603f92c8ac5b007c01284c30232159a329c2150426175c329562b83460852b14c6bd04d61c92ad9c0fb2b65589e0cf81e2aaa3166caa856258c32533c0f1562388f20852b10c26b07b5587e23f8d60a7df16c49f7561d8b22165c571561b8dae1cdaaa5c25d2a95586604a92aaac2f18f42dd5615917e245a1e2c0fd078a175c2aa561381f6522aa35c1f128d5584631f87f0ac1f160431f865911fa4b4446e960aa86718fca19560d8c461962b05c52f26d303f49b454e7909e4b4447188fd29cd51ae07d946aac13117c6c744eb89d617c2b03c48103d6506ab02d49d0df950b62f0942cac07117c0035601831216faaeac45f2ba957fe86f85cd0c164c42afec5910b1636b2afdc313216d57e698d82828fa349ccacd92850fa157de20b842316d10396072816aabeb49cc942444380a6110a696c4771a5957ce2ef8566abe30b7c98382d6abdf1e4c9af53eba7d63cb2af6c74921c512961529176893f127c25290c8a1db432c87655eba0ee4cba993c793264d172632685c8abd31184aea53b1835612049d853d383561204474827d27a5))) (q (ReplayFast.packedGroup 6 0x430c35596b30d7a50c43d696a9060a5adcb52805104f20f4c14c82c305a242cc85090bf2d7b1b1c1f584f92d795a96b5b90b700e641cc0ee96a4ad7742dc03996bea86301cca1890b72d76430cb5fc3d920e60774b5b96a583fe0714b5256bba86242d418296a92d6650c4b5d90bf0f6a290aa18d6b3062a0c14b5496bb148650c487956bda2de448689086eaad770b44a9c56b1838a57feaff80d701b6299aaffca7301a62c522e5c7930b9550c63db96b68b975aa418295ff2d66172c521d6b101a6035c60e45cb8c1a290c2e592e900aa50c2521c6bd00a2290c13c55ffad5257fc18280512d661af413c82d12d6e5ae43da90c3062a43e2b5cd0bf062a43cab5bd0b5062a4372affc64d2bfd5ad63da90b4ad675acc860831521e95ace1968319216d5abe3d987b121c95aa6b5396af2d515ac657e80db15295abeb5583212d5b0c2c85b56ab9f1e0c247c356a9ad4e42c47c4831521915a9e18280eead4b299c06b8b14ad47029416e56a183324d7a94ac6110b324a54a28465391be212c329569fa146424414f8f0cad3b01a408e569b849a092c0d79372928711dc20a9374903f19140c4847308ba250a280c59528f603ec40d881f25a2233428082148afb1e749ea943f0ef61f1c3eb870d0ddd155626f857d0aa93b9e39f874f1dcd5a66230838109615a5e0c485d0ad2b090c95d56938c8a5802b21c7932a2d56ce0c485fb13b54e3e11d938f0bc656cab0dc0430152585600c80eaac0b19140c48202abb3185c9ea55b384763cb2ad1c64d0c71556e93e951eaa4706bc11895228ccf08fc333409d813a078aaa4d27d0fa5549ea2692d92b65516e0f580d50aee516aa64d53f107d52c6a35858d288952567b393d4a89f027c0f1544d88f255222c9c07b0b251c4e26492088a6f1c4c29b543b8c2e1bfa3c5c6170f3a4f543c5877d2b4550de30b87c6a7e7185c29453d18d6e58129d7c1f7092e1152954c673050919c698d930925b619c448d51e3a3aa466c1b290648aa314bc9e885509e73478c27c8f389df300d477c523f892e4d5a876c5851739437e05292a89a5b049c0e44ce18e060b540ee4393a89e001c1c98399155531567c481271e19312e6708c4b18aa11c46244c4b88de11d46254ce7a5d60382672c1b100c933862398d2c99bf1ab4aec4cdd9a6e313423e8d2e987717c4956961a8f1b06cc0d7849a839f33940e7878d16812326325865e8f1b2324120800727b21f9c67341cf99ca2f0c8768ce70c26337c67080071192073c11c8c3b21da339c30981eb082a11dc93b9375109a338c9c493770c921e342cf90df19ba061430293ac99bf4f8c66b41cfa1da339c95990ed19ce338446481c1048a073c32d8007156a0e841d98cdf0b4603bc06a8e150f3a1f749ab85572875073e309879d1a16073a670c1c111921274121823b06be2ad461d8bc326ee068c67090ed19ce48fc4648bc3047630ec0f581a304862ad4302807b275e337a91fc1c1119212741af81850f1a4d7a876c1c1119243ac24e824304760d7c55a8c3b17864ddc0d190ed19c333742cc8ce128b2337a876d0eb21da325466b50ed9192090c55a8bc3047630ec0d194b510664b44b219462a1d71f9c00348c999be53bc5a092af19ce232455a858f0c9627744838ce319ba1b8c03d92f103122f0a57fc615047e54ca45dd3050cff45143ee466d8dfe1bf43d0866c846708cca569495235908ce8999159061a4492100c2331abe1e241004233a47e19fc5f1823309661b9465283a51176339233fc48f1a662f8c0f58797046608043b6846d2836213447c87b90bf21e4c6ad423384662b2c1d5867e84671edc57f90eb21da08cc5af50ed883a43b2119c233247f1244628423399ca08cc10084b30eda1e4c6ad85f9247e077416a8be308be43ca91fc1f1030a2f8c22f9290a1d72bfc09283b095ff0e9433fd23f19490806100913527e6121c6af84b319ca19fc87287b121d519fe9f984871abe19fc57f53f3840244d410082d1194a12cc672922d291e2f8c45d867f214e49661548f10a47f106c876c48f1a652bfe3db8afe84030f741008af907c93ccea328b0697930ad41549116960f1b343868a4c960b466414e915495f3122c64a8af08cff2f8c22f8233891634ea100c67f19ca08cc100467f95f2357c343867f09660e9465286fd0dca439420d83c71a6508ce1e48b051a75080610083c91a75080610084b321b908061e38d3315f2357c3b386870cfe12cc20d841d194a2d7c10082331a9a1b8c57fc7b324b108ce04a9437014a0a5c1e982dc8403357c20d8ca507562b2c20e8b5f09660b5437d81dd046606145f18c5101a62f241004af98ece1da434686870cfe1f0c436848727ce185c6ad86df16be35341e383c91a662be41f2818515fe106465283ab159601eca4d8d52960b117c5f14aff9a9a2d7c2438aff07560e9416a8acb19ca0bf403d8f331e920c3c78d4aff8dfe121a57cc48715e70b4437f4ae987ea1acc9eb4add84622122569c6990dfa2b263be83c928992afe110923e899b00c434f84f90b721334b0a86ea953b1aa41958fc4952308eca644a778916000a4b0c96121da2ba424593f292c7137ca58496195ba2bcc58290ed15d24a6c54e81f11522258c4b0864b17ee000c9b88a7708da1f5c3c0879103462b243908af9176256443ee946915fd) (q (ReplayFast.packedGroup 6 0x51c40d5800308da07ac61e858b27b2347a4b9c0a1192e02540ee81ad29d125163f2917f27b2311a31ec88d0fca27b4003917f0c7a524c623463d93da1e142db835f111a1f94003800308da29dc64a863d0bea25144c5897319ee275c4ec8ce91686068c3f896310b2233c43c58cec92e73254001846d13161f942fa81ab13d258c42c585910b2e26344ba897316a22d2c3c58b46931b4dd420c8aa3097a0eac55e498b83d6335c5a081ab26ea30f420c8597154612f41d58ab4928b27b40038945178627b43c28007000611b453b888d0c7a17d40d59471178e26344c58b0d287e1fc4b188591179e2f2c39a87330c2e52524f6c7eb111921b620e92de8f0b22343c2886d0f2651fa4f5c63f2bc927a632081eb288a23a2436d359187d1e16446879d0f0a21b49ea86171a264f9c5a687eb0b22001ca468a771886338c6808bd10c821fc23c2d43f26ae11b43c2877b0f0e27ac4f487eb28d2001c6718d21192a523453b8cf3188634040d581f12b22346a446cd231a561e744468d231a5627b493a8cf522fe001c9788d0327b22d3c5e98d15882a3452691c9ed22fe43aa68ed4bb11c134560d28c4591024de49d14ac1ab2215d42eb945c93db31149788d0313da1e749ab93d90f1211b45a78bd310da4f549178d270c2e212c0c48d15254a4e4c68e49ed95821f746958c450fce001c64a956d19ea34744f68aa3242e55ec4e0495b8dca256a57cc3ab2ae927b664a8cf503561f7c23687dd25e2340c0f889ef13da564469187350e6648743e992b50c3e551c57c9196958334ac9788d03188a07c42f085ef0bce17ac3d487a719ea11f40d587e7000e000cab687db274e349cb2c8d1d2b22348cae187d517a618bca0285650ada15bc07a8217109a4e344ef8aa32cfe2b0411e943cacff0e4406a95a4ab8731140d58d1d2b22348c32185f913de27b43b6921d0f9e4c3438785650ada03d406182171096213495288f9271a16fc2dd95c713be06142638d15154650d42cd8b4f2b0a570ca7056599a0607c44f789ed0fa61f5c90e862f0e32347468395910ada348aa02cb4f083a2252978ca77000e4bc4a025645acc24eba978d2f127b22d3a978ca77000e4c143f38d2b0f3a48fc62292f119ea001c4a1888d911a349ab20c01f005206fc7e055fba3260acc8bd54bd97923caaa2dc20f11fa4cde2e98658a5f345f48298365235945e613e916b22fa10dc8bc52f78dae158c39b52f18fd62f4a44ac1eb0bf65912428c89510a25962945c291242e1e9c3ee41fb804a00a40fd93eea43301fc0c492f09577163455d518b848652f2890c07903e24a2a859c6452c814286323945a92734e9496f49318c7e1962079c36500ba4b6c083881910d10016afd80050e365aa2002c0f3000a0c3418b871b060a5ac487790c925d20b4487996870e9a43c2041c1c10105230e21883d0917f1ed436144ff828e03ba079c005061a0c5cafd871b060a5aa4b5890c9009a13fc16782d105863c4487990a7117e0d94079902e917f13e401a871d117d13fe38d95fb2d525ac427f80048d8700fc99b44ff862e0c1493080e98e9643ca002d0b50e3657ec84780e909de1b0c85d86a709fe448486183052d6242dc0269261064609e485f90b10cf61ed4461907307a642cc3b18773126224e498d87ef118a4be4850918b0996001401a967f1e160f9c90c518b8e361b0c85d83052d6242dc19190b10a725aca461d261217e00fc4615121860a1b0413c804d2d6113fe36190bb01d213bcafd908f053242dc19190b1059e0b0c78590a1006a016cb6084fe901700fc97b46c3abf6423c18286c310163c2c9168f272241202e85a95fb211e0c14974829901d213bc40590c307b20f5483990b7216600c40e2832302ee42c416190a100b6462a9a2c803010d202eafd908f060a4ba440590a105860b1c890d0b10e9e42fa405c6a52bf6423c18292e9053203a4277805b224241cc01881c5010e202c47b90b7064642c416890bf0f6a4d12b2fc1772cbd448635295fb211e0c14974829901d213bc1e990b721660c8c1f590b105a242fc3da86c722425072074d5fb211e03a4b5e4917a63624c2074d6bf2bf6423cb5a82d1217e0b0c85086c701d23c2c02d90b5053200d427c891721865b061ec83d520e642cc0e281772317021cb2f8802922f13e434e87b5099a1bac839891707a623ec8c590b2ad6b57ec847871b060a5ad485f92612d615ad6afd908f0e365ad41ec87d2ad6b03a478595fb211e0c1497490bb09f200d4b5f871b20e65ac4461d2e921761a9cab190c30b724bdc46193352d6a1de2b5fd0b1064642dab5ed311217503a6afd908f060a48b485f80e90e9e42c2074d5fb211e0c14023871b059e5ac40ac968101d15aee0b096a6ad6f071485a40f3817603cab59d68721795ac6b598f8f1f0e0c5c7cc56a9a11e427418b909499bf1ab427c82b919be216c42f933511ee1dcc33986eaad4b5a94afdc3292bf55a96860830f21e9172e86d96b30b965aa418286bd1e4e3c2c18a8f109e4f011c79354318092519a2e5c5cb21b7436c8478327216d436e18a83112129172eb5483050b964beca1887ad2d4a0c54b5990ef0d7a5ac402883d904f243e41e9829905860b4435590db2d6e429cb5e96b8ad635a9418a807320f65adc0ee96b092331bac48c8086ad4b172c97d90bb2d76) (ReplayFast.packedGroup 6 0x268c98188fd25a223742448a070aa226ec67f80f51ed115460d181eb278112264c38a51145a046c1e28a650ae6268c98188fd25a2122411b89bb034607ac1078105140d12264c38a51145a0b9c511811b078a29942b989a3260623f446e85b1147a09242448a13034a105440e8a5d0c9a4b1a244d3a901ea52fc3938494878b268c4c38a512a2a29142e3904f14b9046e1738a23145a005c012896b078a261c4d1811b147a160c2448a5101d6154406a89bb263a284c20a8f8c89130f1408d824512d628f451682e7144612241d085831346005c0128a5101d603542c086110fc6196c8cb47e38982005c261801f1fce148c29082d5014d16064d1896b14a2035400b802501d628b41e28583130e007c52280a90b4641ba08dc489003e00942c0811b05ce4e3c5114581945a0b9c511896b09120f144c389a30b0226ec0d1945914a116060fb8a9089131224516896b01fe281a244c025003e04741738a23158626ec0fb83c50b023da41268489045e17bc3f1458194ca268c1e28987145a25ac2c0930311fa237439394bf14a13da624b94d0958725ac1e2898714ca28b42c080fd0346268c0f58f6926050f161738a23145a009400f90eb023644844dd896b13462b0c1258a65078a1c9caac43c58c8207ac2c080fd29ce0f14a2d4ac3934625ac00b802515862942890c96b21d626ec51680fd140e53bc1208a3d13460e340f5944d109e20848c88a50a1d70b9c51181af03ee009400f8497023a08ba173c68f0d261a5c3448681149a10c48f882e6958703ac561506f80f63bea81ad17f03f53fc611e84bc86ff09f41bf916a9f83474c8d8831b2251385e397903493931864a99951292cf08c40d78c968dd31864520462b8caa3c1221fc6e709f90b9e78292f105ce4f0c3f384310982268c4c3864b03f649d45098415034a3114b218a5c85d3105498f42e785ce0ba44af92f1147a28b43478967277610fa173c9af03e20ba44af92f1147a28b41738a390bfe583c51542e7a5e228f417389c905d2257c51680fd0c564f0c4bd462b8c0e109489042e985ce27249788a3d002e1a24340801f05d228e45a1897b084a54545138701015a1ba47e042e9a5e228f432a90ea85cf3fc4315895f05324bc42188a2d0d1e00943448e1709de15ecac689fb06061cdc39791ed24de0b9417482e7000e0e9c909911320de054c8854fff83e2521a70bd2f1147a18ac4af868f1c2d3fc6315895f25e228f434786e31c2f289ca8a89668c574bc45169395278610fe51e897b0862192c0fd9275141e1074014869307a2265c26285b10c7207a40928651002e009451580eb0a5e03547f88e17087e3e3410d8ffe887f191c21f84330c554f0e218864b277607ea9cad2f121d628f29bcc8fd12613e860cd950b1f414d6ea229462958703f4561535984724aba978c6930d2e1a04347868925e22934529c79d14a6412a978c4311e0a27be32581fa926315cc49849cf87c627bc13589cea55b13044f38a589f8301fc7a74a558eda124a529d357043e4aba516d2ad14a628b434786930d2e1a2434087e7149a295430992af0f3a4d5c3258fc125e2087c0fd52f1a60a5094b2052ada55a4f6452a52ad94a61f9c516519783ee4fba529ca77232e294c8f8c64b253607ea8cbc655075a2954875c68f12cd413e2609642a097184c7e0448dad4a5aa2009c237091a004a1d6c3ad0c963c1634786930d2e1a243408a4c8af315bc9e185789a5707aca6c94629a471c449ad4d21acc6196268fc45f2b99345e31887d69a2703f440d91909a07413c3db904a9a03057c0774cf58d721a62679c4b7097a052c110958499e35ae47cb462b8c5620fc1fc4ced82523baa5abc0db01ae2a0a2a1c8d70a8524ce0f68605099203540c4893280f301e4598807b194501e603c807d16ad004e3c4951f2a2212f481684870c3e0eac0098cd9a7be4f1a489c2510d92244a623cf1d054a445a61fc38b23051bc616b86f105c12f4e14b92ca97a34ab45d84bcf81aa27525e5d54526752d3e14e91f496971e049b0455181fa0e84a2c85d70aa12d1e46885469687192c6154af183d6532420548f18c0a4e52446c8f111ce571a10bc1a301f6223410b4ac381aa3daa4f6c59d0ccd18f638695af2569066e31e819b000e2fdc4f6863d1e5a178466c49eda74e0d7a0cdc9ed033508ae32380d503d6345c93b419b8c7a1f9c5ea819b188e4eec93a8b5119ee10541158609127234a2115c7e70c7a066c62393bb16a249d467b841517aa192c24e8f2d04722b0c1d08af11a5208ac1d98f051fc12bc631e93bb16a249d467b81cf882a24e20cdc7e717aa127431e820d1686066c69481cf08da11dc34d8cf68337192c32f8f2d0f264c9c9cf95ef03364dec122859f28cd073e31e864b0fce2d0c32f856f1e5a195457890b3039d2bc63f3863d0caa12ac44a81cf96a2073c11f8af0968718f42f086090c2a1f7c6948b5108da2c3644a84ab21652bc668f8a8115852af63868736956b088408f408b8bee13242b884df01152a060f580fb2cfd27b6966863c93b314742d449d7859a471a4c6cce50155262e85582b7211925d679e8f2905363c6a4a2c4c923e1004e57883d107ca004ca41488da5b2522a3c2c23d150118f64f68007192a22343f2863d0f0a4f6467b47858c7a4f64446878513da001c3f2863d128a)))) (q (q (ReplayFast.packedGroup 6 0xf487dc6af0d523a5474e94df1c2642e41938e90807b19a44318857005b59ec0168033007a37e471c90eba0e23952334ce9307da0a742d790eb0fde215487d941d050a3a6c334967b008200cc74a89e51bf143ee14e85af0002016cb3d967d1bf21abc74d89e51d2943ae7488e9307da179c2f4827b08220a7431a85b30b6a11541e88e8d08660eec1de80092551432e02185b10b6a02ecaef508789561192838c5af0b6a41be0eb819ca0b30ca41878e9ca09716bc2da95e6a08f390c0e28e009fd739040e28dfe9f5737dc0e28e36957f177431c4a55853e00cc0e292272cf52536b2f88028a9b15348b088691032042a2aec309201915662ac855d1f920c5c7f1455d865a0c648d645599fd646d418a91fe89274b64a3d426facb61edc7644093803e009408c406ba08e253411084b3157e15740a8824b0cb6179c12286150ab217bc52a83b50766326c03584931f56007400f806901260b7419f826f0e322ec2823c22102a2253464d87dc991f17dc6475035a65a51aa6e7cdcf0b1e162c57a4dcf95de165c6e74fc78bd640d2540c58f1501253611084b302a21e36117824a892718e42ac865e80d712cc0a883b505aa0884122824b0c2a01ac0f185e900ce3eac08c80c71f8d01ae2598151044201ac06180c70f1a3f1a035c4b302a2088412281d10f1a08840a8811900d6124c25982450496185455f85f1293a2534317865b206b1f6c2b2494d8f3a0eccaa1894c9fdf00cc1309225010d253632f85590b321134075894c8f1b179c31684b302a20884122824b0c2a40d43ee4493896605441108245049618541da82d105aa0ecc9b68abf09361e349a587a9081e0f5c2498fef0c5a568481acc9b0cbd3fbe3d48a4128025274035959b023202ec062834a9f8f092c32586389f67568424d4a55889a17c43d4849a94a7093c4e8924c940f2b143f5864b1595119e385836722ee119c1774a01826a0212437c2c910dd27fe807915b0656496a4fec17f033927ee1d0838f159526ae7f78fe48b7751a4a1f421193fe3c1408d84c10c964fbc0f489fb0f3a4acc52989e726ae412c2cc89ab140211b40cf89fd0c8617dc10884c910964a9452a85ba93f7281c782864b0fce3cf44fd4f798dc63c52173c39905cd230e214846507ce230a7b7c0bb0292157cb4e4cdd98963372044c035011128b626f8a2c919701044654f69805e47020e5c60703953cf653b90348117190c0454abb8c7e2aea797c5fb2d2d3c6630490ca91771ea445d4ef98d4e5a32574c79d15d10246048955c9c2f01cc77c4cff8286561a5c1c5fb2d25202e355880a942f131450b46378c6618da5a7c33d29f51f261a187c89587032cada471781961c5a548c3992b5928e631f94fc945b17dca51494b8c86252a50bd62d0235284e3cf86d307e91a163428296942319049ad4a0f88c25732505c31f140b0d340cd49ef838a021a465c6af1196093a437c06322e90bb6385835510de0bb24e8c6a91e3d14f629e94af153914f601c853d0256037a4e7d14d055a44524bad69f12ea273c8464975854a0a8c4ba49cf855e42923bac6ab0ee926b64d689cf251e0af415d8f2e939f26b4794917b057e464a4d6c9ad139e0a941538f4e939f26b479e82ad23e926b615182ab05523d124c9c9ad13263ecc15182ab227126b64d695fb055e0adc8c149ada22a444415e911a93270a6c1508b4e92ef53ac53c858f171524e6881853f21f51ce63549086889f113c39c873f0e86442239cd0d30e724342446c88d234e0d84823488d86b60d6483847e3864a1f8c1ad83591ef11f8e7e383611edd18ae7dd8fed06e63dca2d5d185242a0dcc82c4423a4f617bc9bf42658bf216ac32884df111908be325866511921854122411d883a4c8a08dca1308460994117811d023628b451c89970f5a19449828a0f0f2e06ac315895f16865454827897b144e28c45c184df0b564e14675462ba8b228aa211c7e502350b9e069813c84cb29dc117c11d041a0b9c31589ef143d047608d82e7135a08bc08e8265143e264c4bb929b142e108c8279275143624e45054265845e04743f189ad02362a4451c8265133e260c21189af14b2062400b8029033a181c50889d10f2e06940e5876d10664e2464688b5140a11d41fd83f72d3209f41dc89ce952345fc4d647e38fc626b2522c41d27e1288e2f79424823b26b451181af004a007c24b8add023a4dca511c9ad045e0b9c9dd8a1e845f08bc4d649af8c9a465a2bcd69b29a108be08d82e7145a13042618025003e1fa48bf8a1703ee465c24b94250fc228ac32685e10bde1c9c2b9927b045e04740a5857902a6148a4d6c9ad135e284e3f3811a935b0b9c53b89ac93a7090ca5c49c98bf6191442592a514aa58024ddc245255d046e78292cd023523a600290d28fc7192c8cb45fd81424aaa2c0c2bd056e3c622bcca2714625124a158b9c891317f4a2488dd26f10f16236946282370f1408d82e7144615e4532848915ba26ea244c11b047e28b41738a23140e122434780250d12007c10681230e6e385a2bcc9a305ce288c08d83c515ba26ec0f58025003e28b41738a23023629441e28a0715ba048c4dd863f0af21954244852f13a628f411e90310b0227242d04581940e284c47493db19fd122607a81052a4626ea1e2ca2d14a214bc08d82e71446261c1e28a650ae6) (q (ReplayFast.packedGroup 6 0xb473180511d4237e42f285e70bba4ba413c8e951d1e1adc74d87c50a4e1ed416083d687d33a3c0068df91c7200c40168e630b5e17a42ee81c503c60fa414c82c305a239dc74d805b0d8e1a7c3da84cd1d2a4c2c277891887d300346fc81c5005a398c2d792e91d2a16e459d825185520b0473b948f1d3500360168e6304ae16bc2f385dd059e3a3c00690cb1c26263c71c82511e4e48b497486bd0d823a6c3e28e951d3a3a843da85b90a7e378a128c00d00be00b47318047059e0534053898f2a6e01ac7498e3904ae432c7098e8f0c6a179c2f48e9108aa07fc12883d51d1a10341f4843317cd094601682511cc5263e0168e63001a017c167814d22323952006c02d1cc618b400683d9131e4d3c793498f805a398c00683d904a318b419f87d8801b3894747802d1cc6011c16782570c6a18cc2d885af0b6a179c2f48e39163e0c1419e833f1c2603347488e9d016a00dc0ff802b00ae018c73b825119220f542078e8d07d605dc5da898f001a0aac4078e9b01c2279429f8e94992318b43ec4b1f9c723a3c0168e63059e16bc2f385dd1e4e48b4974867b0d823a6c74a8ea10f8a16e43da8cd30556477c73b4a558d8e58d2354c0b501b919a627780ae894b0d6c25244d78d9a1d32221c6b50a4510be2d7844284c716e429f8d1a805b3a3c12f802d1cee096474884d71d1612a418d82af085e1b4c131885b10ae2274443866907461aa471283611d3e29543a6c5b30b621ac468746a98da63a4474584a90b5e0dd499483e7059a109c6fc81c1038a38e472a904b068a0d7a334ce8b0d5238940348e91095219a2354c125025204b40988e131bf23a5c0218063059a4882334c6d305260a5c16683e71bf2109c09981c1038a1d34709426389ae3a2c1578e910636098413186690d523a72217c4d71d163a4418d825f085e29561a3819a885f10bc72a46698b5e010401c8e9529be384a217c42f1bf216bc33488c58092536a334c42f1bf2135c7458e9106363a6c12f8e950cd21ab61a2819a8cd300b473b806309ae3a2c1578e9106361a8c131885b113a010c0ab90711c7219a427780a9038200f2334c4d71d160abc748831b0d46098c42e88c5005a39dc12c85b30b621d0c4058e9f1d421b64688442f9d36135c74582af1d220c6c12f85af00e60b84551842f068a13e4a6f8e9489af00b473b82590b6616c426b8e9f0db221bc6fc86690e1a1a6435886b90d763a6c7508e950f6a337a334cb1f093a00b473b84d71d3e21bc6fc82b500663a4412f905904c2216c44e866914aa0b2c356923894ab097c0168e7709ae3a7c4378df900660ad458f8e9120b20984334885b266a22a444e849d0b6616d474d8a551d2a324475087b5231a230c7464c918b5e4a1a52ac02d1cee135c74f886f1bf200cc15a8e9120b2098442e8809118a3a7427c964d1df2384c74b8f6f1c4a016452a4b1f9d2212ac0168e7709ae3a7c4378df90db209642d985b10bca179c2ee8a010e1a1a6435886b90d763a6c75087c51d2a149c3da84f91b6929568888fee940318b43eb46ad87ce109c0e081c50e99135e39395b0888713bc27c944b1d2910be01982af04c22174404802d1cee1d0c2178e9f221e3892217c059025a02121ebc4f9199100f63db84af085d00b601e829d0b5e00b442e880907ae1abc35486ad0d463a5474e8ea11d36537c4f28e131bf200e402d8a01010a020427781c5088638e21ebc29d005a217440484d71d2a01041eb8e1319220fac746825d14aa432c6fc805b20de02ec01e8e5504422c7a52ac3d71c26295484381571ca9421e72a802d19220fac74685b307ce16d41e88e910862216c45490871d1612a418d8464a10f00b401e8c9107d63a342d983e70b6a0f44748843110b622a48434a55805a135c74a80411c4a017401e8c9107d63a342d983e70b6a0f44748843107ae384c42e880910b622a46fc911514aa04b472a8e8b210f12cc1d98305210d295614e8a5521f6020288ac29d0b5e16d40928a55010238e40e095e699233244748506f824a052404284f71d2d324672a83d71c2600b442d889d10aa4c6c01e829d0956109c0e0904b1c72552c0e28df902ae432c712805d283a09fc74d83591d1612cc16a83b487af395488a825f07ae16d41f280450b5e41ba1ebc25f053a4454748832722363a341eb8e3903fe12ac648511b84f618d42d785b50bce17a41dc840f08ae446c71c8045224306740eb8e54a23716d40c29530a22b00b426b8e95008221744048813007a0a7413d8df900b628040428e551bf213dc74b8a01019e010412f85af1d220c9c88a816900d6258471284c92ca544561a2925c8cd30d2c0cd44d790ba202426b8e13222a16bc334911b1bf21e662898798a23700e401e829d0b5e16d402d8a0114aa020471c81c1033928060938a00a22b00f414e804900a637e471c805b038a29547b48a018266389472a806b1d1519a626b8e1300720a7474b86690092014c6fc8e3900b604d452a46699d2e384c42e88090cd21d5c74d46698b5e2794b478df909de016c50044d790be23dc42e8809053a16bc02784d71d2e19a474d89e52d1e37e4277803300b6021c888c9ef21f707043a6d04b1c71135e02785af283e3a6c94384d70d8e3a8427787b50dd519a62d794df0e9a3a72016c02d053a16bc87d403d853a16bc334886310ae) (ReplayFast.packedGroup 6 0x205441888770fea06441288e5f1c660704219418d807602dc26788bd118e4c2440a825101c207fc76a40898eda00ec75381ff0112339c26740898bce177429d80891d5100c612b803d09ae48b419f830505a61aac25f8001016e094c018853b031a3ab47538e3b1d521c2c1e9851d1d464d8c21b87630d8a4c54178418da45a0c14169876d000202dc129818d0e16094443883a31c823b3c1e9851d1d624d8c3b186c512190e8e00080b7245a0c141288873115221c444d82d3008e16cc2da83a307a638fc72384a90a3a55dc9b187ad0da638dc15188c28747000405b91c704a221c443288770e160d5412983a30ce61d8c7578e791d6a12a4151851d1cba0a0c092805701550e8e48689130d8a3a0428e9362831b095c26b82d30bce177477180898f8655da018c257007a135c916833f060a0b4c02386ab0076000405b808900620632128c35522c5063601d80b71c9a38ec1aa870b05de21c443a88c11026132c06f84ef024a04a4055805f1c3d00c612b803d09ae48b419f830505a61aac01d8001016e18d41e98457006210dc7518ebb06aa1c2c177887110ea230440984cb01be13bc09280af03ae3962018c3050d561db401d80b70c66179401884ef0a3a132c2b288bd118e3664984881505e2037c38585831dc500c62f385dd0061022612b84d7067e0c1435584bf0d6e094c7208ea71daa0f4c1aa870b1d620bbc3b188711182243426586c5010313bc37f403d8eda3242018c7c30e0500b629f8088800300b473183d7000100361f58ce8800318b43eb8081005a398c3e4834300023a440068e8b0bce17a474784a900620f54746803d245a0b1474d8e77081e0fac3c487b71ae500f671c802d1cc600c41ea8e8d02ee18d422b800101020d0c748800d1d163a3c25480070b5e537c74a803f0f920a642f485dd1bf2078c0e28b6d08be1e240c68b81104e1edcb2f8e9b058e39da018ce91001a3a2c74784a9010216bca6f8e95005a398c3e48343000238e42f485dd1d4200c42dc86ab16fa00f40f14001805a398c31691bf000100f614c8081001a3a2c0168e6304ae432c91682c51c4a3a6c73b87b514aa245c3bc40319d1e02042d7862d00623a54a6f87d880633a8431687d9005a398c04081c51bf239540ab81c1068648b44f18e9b09de22fa000ce391d1a0e8c00082991d1e1274040800d1d1600b47318257038a37e486582c505a6389473b8e9b07d62954433889d0f6e10a2000c3a30532094471c8e8d02ee3a3c24e80311cee0fac213889711324c6c3f78829077e59cc3398001050900c61d1829904a23a3471c8e8f001a3a2c0168e63058a0b1c6fc8e9b006259cc3fe889f007909461d1802d1cc609ac71c8e910c6a115c7468e8f010217a42ee819b08be0fa41f58e77058a0b1c6fc81e31d3609440e2842f16dd0fa60168e6304d60a64747849d1d220034745890b0fde225c21492b10f6e071474d922d1bf10e8e0168e63010218b43e487d681030e8c040800d1d163a3c1f4840d0546471c73b440d810216bc1f489e51d2a3a3c1d18e131d2200b473185e70bd2133471c81ff177a16e475083d5081a3a32266c02d1cc6020402390ea881b275c73b840f23750fa60168e630102011c2d785b5224200347458e8f1d360af41d18e131d22179c2ee8e3903fe1f1c3db8bc0874702040068e8b1d22384c190802d1cc6179c2ee826b058a0b4c7478e9b074638e40ff83e907aa3a843e287b517a90fa673b8e8f0bce17a4746840f07d62f121d1ce9b1cee3a3c0168e630bce17a42ee83d907a63a843e28e8d081e1ed41f58cf6810300347458e911c260c840168e6301020a56135819a8103384c6fc802f001a3a2c09983e9093a3a44190802d1cc616bc2da85e70bba13341a482751d1e0aec20683d907a63a8474680811d361f143da8e55156608f40ce4081801a3a2c15d802d1cc609dc12b869f0f5a135c74f80811cee1b4c0168e6304ae135c74f800d1d160aec34f87ad0ec616cc2d885af0d321c1c37f92fb09de3a5425f86ab0746200c44b80850852015c1f38294874709543f7893d11ea021440488890e5a0e8a206cdf9001a3a2c74782bb1d22384c190802d1cc617a42ee8e3903c607fc0e295ce81030034745808126361292040c05b001a3a2c15d802d1cc6200c44b8081085207141f5840d1c711a7e0068e8b2a524c5c74f8e77094a0d6c99844cd801a3a2c55182bb1d1d10ce0a5956487d33a4470983e91c7207fc0068e8b064200b473182571d1e12a4003834904d62ee415e82a31d3639dc369874d0e8e3a7a1f4c02d1cc60f5e1ec862d0fa909462d785e50bba4bec293400d805a398c128833f0c5a1f64747800d1bf200b47318251067a384c0178e91060a17a42ee83d91c72078c0ff81c52b9e0f5415482c11d1a39dc74d967326da20b47128811024e1aa2128c00d1bf200b473185e90bba0f5c1ec8e3907d2558c7488e1303fe3a3c0f181c504a22c2a1f4c00d1bf200b473183d707b238e4018829905860b4473b8e8f1d36016c36383e91d2a13e44f7880326360a141f583d51d190fa602d802d1cc60f6471c80310b5e4c2c27783d513de253474643d7801a00b473185af1d420fa41eb829905860b4473b8e8f1d361a7c3da92fb1d361b1c6fc805b005a398c74a84f90dd6245498d828507d610361e98e8c87af))) (q (ReplayFast.packedGroup 6 0x38fc7638e7b1d920944438887510ca204c25280dd1bfa04dc0c8842e801300c4041803d001a09ac0048e4d1d0e07fc1a782a317650026018808307aa0b8c2d7874305023a24741800909990a061858031010600f42548355016e09443a1887110ca003413a826b05c616cc2da86c90546129414083d722960f9c092813700ae0f44218893b1c920e8c9108e46807b0f5418580b705c616bc73e8ed51dae3af4151803d08ce3b446ff800913ca3b32041c30b05c60df406786ac806302240188eb101060f0418580b71daa3af4735825126a2098a1e0c3d51dad020e01882e30b5e1d640418ed100120bae97d8ecc81071db41f2403d8e863b52018c089006212a471f8eaf09523b1c0ff84a9061602dc171837d019e16bc1aa825110ea204c06e8137026600f41ea92fb1bfa3b2476082c5008e064201ec345178500c6044803d0da600c40418e4c80630d441758431078200c43a18eb6878316cc2da843285d707fc01b830b016e0b8c31a846305d624ec45388a31156115c1e1835506a6310498488131c660bc406e91f70cd604cc1348e0b058a39d201ec63501120b8c01e83c10862115c1e1893b06aa0d4c14b80691c650f061a885b30b6a0f041aa84339d76558476e43c183fe0c2c05b82e306fa033c0188ebb04a221d440980dd026637ec5e18673068900c61a8830b016e0b8c2d985af0b6a0f441ff8ebf1dba094443888751882204c13180dd0e8639b40998edb07aa380497d8edf00623b6201ec089061602dc2d985b51c7a39341aa8251261222141e083d1007a0ffc21a8e428783022471e830b07860a5c148806905324d1c70f403d816e0c2c726825110e231040448e3d05c616bc71f82630e8638d472483d5058e393c01e800913ca3912044c30b016e0b8c31a83b9011210dc22b82eb1c7e0f6c1e08e4d06aa0944438886508661d0c71b8e490da60b1c339803c8783022421b8635019e0b8c1dc845705d638fcaa583df061602dc1be83c10d8a1b3436c8e491c6e0af41a783eb2cb90f061df83878692066a175c30b016e0b8c1be80cf03fe2f1c1a2826b176e0bac1c4838701ba481c23142eb861602dc175893b10ea0e6c8c340898112097c1dc83da877f16cc2d88d108113022473542538e361c341e040899d7a0ee418582e306fa033c2d985b10bd2177412b808904a60efc1ef8ed50d821b6434c86730e1a078c7f58349168119ce16291de877f0ee41a983be899f088412443bf84ae16cc2d883df1daa38ac36086d9221e1a64163870d05f33b443a78ed284a7094c1a78e7c84a73af41dc85e70bd2103c0448e7d04a60fac18582e306fa033c1a48cd684a70fac12b85b30b621af476a870d0d321b14129886325fe0be46e58675077e05dc72040899d7a0c2c05b835504a221c44328089086639f2266d2fb1cfd10ce15183eb0d920a02129c2a307d60a02044c0b70616094443a87270866133413b827504a61b4c044425384ae02dc17182530b5e5024a6d8e411d9a00dc0bb84bf0ff6015c14944cd88660c2c55182bd05763b449168dfe88670b1c044442fa5f63b02206c2a71ce10fa613a819a878316cc2d882590db20a4c34c827307c21ae473942ed8db21a62131c039055e0982044c7431da1020e3a18e48807b12a42f485dd03c600f47058df106aa24ea01ec30b02660aec59a82ed038a3932004c0310d6e00042d7837d0616002401e80831c1214fc04482791a3601442dc8df08113033c1a44083819e0004185837d069216bc13c8aa300a20aec71f82631d8900f6000826b001b0c2c0cd400980020c2c01886ab097e02dc12b85af0bd2177426b800905320b1c135803d001a06142dc81e3169a07147d58e0b1be60d3c364825106be21c420a886505010036163829900020c2c05b800d0e16094443b80831be237dc1e989130ec637ea041c30b016e04cc041400d84d60b1c00086350bce17a47268ed51d0e4c1c1e984571d7610dc006408388ce0f5c2548e7c807b37f476384671cf5002612b84d700020c2c01886ab007612fc05b86b704a616bc2da803d011237f471f8ebd1d8e04cc02883d30e1609447578871086e1d8c41b8807121a0f0436280090dfe13bc041819c811300c4000830b04ae135c01e80b701120e8c09983e907a6390472684a907ad0fa6018825709ae000401e830b01120e8c09986ab007612fc05b863508ae0fa42548ed51d620944233876310e239f441b88070da624f49b184ef01090fa635b82570b6616c42f385e907ae3b5475d84370ec60fa438386990da6103c74383eb19510fa61eb825305e239748898871069e38cc4868e870d8a4ca21ebc35522910e8e00086351c1637c46ff835507a6115c6fd8437193d022612b84d706161aac05b86b705760a8c7058df11bee09441e986d310e237ec37e89350ec61eb43b9403d8eda16e42ee85e9030a078c18580b70b5e0f7c01e81ff06a22ef458b80891bfa3b1c0998251031b4c4c06e40898b5e0aec82382a3083237dc1ff8bee807b17742f481e30b5e3af46ff8feb05762cea018c6ab000202dc12b8047245a0b4c182803d067e135c01885b90112063429d81911daa3b3c128957710e21eb449a8778832316e401d8001016e16bc0ff83a3118e202c27783d701ba203c406882b2612064412881c11dc6501c72f43d7977a0e245f043a3816e) (q (ReplayFast.packedGroup 6 0x1f5c0048451000100de0048001007a09440bb803705360a8c7344251806e0a6c1518e69006e0a8c00682511c7e3b1c76281ff06b600c412a8ec084a300dc1518ebc807b00dc15183251d8a0c1401b82a505360a8c14c8e69138637f201bc037007a0c8473e403d806e00f4742800d0e7e3a1a01ec03d001200040bbc339033500f601b8e61055e39ea016c25b0b6616c40164037806e00f4369817704a239c20bbc2af05663b0a01ec0370532477c01e8df5057639a201ec2af056237f201bc2530ce600dc6ff803705763af201bc0090002094c12f803d0532003412d81ff006e59540bb8e0b1c1237f415e8e072d2200c46f78e0306c2095629f8bdc82ef16c42da804722bd00de12f829905760afc64881ff064200dc1ea8eaf1d8609540bb9691006238a476080b500b21fd425f92d484bf096c2d985b10e221af434c42538da6094c15d82bf1d85094e36982531c0e0af46fe42538da619ec14c80090002011c13c833904a63b9415e8ec484a71b4c0068ee6807b00f43698e49057a38fa01ec009000200f43398df1057638fa01ec29904b616cc2d885af050238d418e82b3056239246f896910da6279470f8e45016a04a4357826910ba204c06f8351005b1c449e7400d801a00b471f400d805a3af400681ff095a00f4004800104b60df4a7180cf22820d3426b802d05020c14218825f04a609bc2318263114d09be14d840c84a7094c730826110b622a4256846284bf1b641df83e484a70a648878272801b097c0ff825304de00f4004800106fa033c142834d00190a1612d84d707ca0efc36c82739cc20acc741426f864200f4140802d1c521fd44078263988242e47344253805a1c9c01e828106420024000825b04c60a6c1308857110e217440988552636205c1298e2884c70c841be80cf1c421fd4407886504c639c41538a5484c7135c502425f805a3af2129c0b502520d6402e96350fea037c9a3827f020e042c365927f0a5e15d49ed854e807b00b475e802d007a3afc71f800900020df42d7832103fe128412994e3000e38a425a81290f0a0d7a129c25b0e2a09bc76185b30b6209ac13b86990db239ec1538357176500f6004800104b61c54137802d1d8638fc75e832103fe00f419c874f1d8900f638a825b0b6616c4a719145178638a4224835907be39ec36082ec805b0024000871504b6179c2f4803d04be00b41828321064a538c1378263228a0bfc2248019016639047698e2b1da23ac41298037057a09540bb8e7d081e0d6402e8a5507d627d4aca42638012000401e802d060a18d413183d508a64512137c5b30b621b3435b869884c7179c2f48009000200b4182832104c609ec208837d0bba12bc3e18ed71d9612dc3d983ed1ae5098e1ef8e7d228a0f0c295402d807a0024000871504b616cc2d8802d0db21a6413982770d82485c9ce9144805b00f400480010e2a096c2d985b1005a1a6413982770d6e0e8c551402d807a002400086cd04de10c40168e7d1c6e3a0c21781ff006e22ac40987f51c46538c19c8432805b09bc36686c5007a066c1d180090002096c2d885b5067209ac13a82f50056015c131805f050a12a42d781ff1da23b4c6ff8feb026600b417542858bba17a40f185e717662c2c1ab90470892103c5da83eb1c7a07146fd4263886212a417c83d703fe229c4558bb310ca204c1ab828504c60f9c22484a484df1b341d1803d001200042f385e92282451419c826b08ce12a417c81ff17660d64718826f07aa103c25244a99c921d3c72544a5976a2ecc1f583591c4d119e74184338e9e3a121d1c2a3057a3a0a131cecb1c863464716403d8012000438a825b06fa033c006830507ca0d3401e83bf0d8a1b6416c899307460f6c004800108620f0c224843304c639ac71a8e611cda07fc1f68bb48867215442d931b115210bc2198ecb07ae390a219c35722e510be73e8e3707af12a41e0c1ff08c50e8e1be80090002096c38a83e5007a0034067834d077e1b644c982d90d8a0c1414085b5228254c41f383a304c6215442e931b10260f04b1a87f51cfa07fc71b43c19c5638c4254866e874739ac71a8e211cc207fc1ac8bb2870f006494643519c9614fc722400d8012000438a825b06fa0f6c1f29145078614ac01e800d01070c741908e6a807b16cc2d89474801b0b644c98aa2801300f412e800906160b8c1be80cf001a0e1c26b87591c91003604180cf06a200f412e800905c60df42d985b10b5e0f54006826b04ee0d2438684d70d321b641d181ff04de3ba474182a3177a16e497d8ee084df17742f387c5057a2f043da826e874717742f387c50b5e3b5c0188ed11d9a1ed415e8f0686a300f412e800905c60df4067800d0692135c3ac8ec2850300e401b8e34832316bc2f285dd0321094615e8e688323536cae080490a5102261ff8074807b0024044830b05c60df40678e3d1d6207fc01e8eb50322066c1a2825709ae1d6c75b41919d6a033c75c8349179900f60448e3d00123ac41a88eb303fe00dc18580b705c60df4067803d01ba203c1c382e306fa064475b84d704ae0d14341419198820644ae88e6683231c342d985b104ae1af4b1486990db239e41a782a7176500f609281291c4e39641108c9a806316bc97d4009811200243a38eba8013020c018830b016e0b8c2d783d5001a09ac13a803d0012) (ReplayFast.packedGroup 6 0x2a249dd4a9068a2a8a49cc189102924d67b387d2924b2494828836522f524961a78353207d24663188456917f22fc48c831b063a404248ccfb9240522fe8ae913d06423eda45ecfc1117e0c3c45e48bf917e455248bc00f003203c248ac1570979244e81d913306a644921b0d1d906c24132486cf7f1de607147f0490b8d120a5a481c62f0c62033247ad1b31fd20c548fe48c7a3f23f9418a91ae91870c2c19091d4917f3f041849136917b474c18391fa9157117c65c48a3914622ac187831b216122ae8488309211d228e84a90b7060e432244dc4c3098a159408d489982be12f244bc19b046708cc44b889906120c8c8964899a2760c5c88f4897846652b4194953c861b0c340cd488982ca0b7a443d3870f8d22169c88278878b068c5c188e7096e4b441e2485b8c86323a244ccb7197232d42448cb28083010435791a2906f20dc8a391c5060e47ba41bc83723560c6c8914837861e0c2489848318c9a1dfc3ea482f802a009c0ce954a8f4b2e346f18c1d0f4a3202416cda917fe2e0c5ba47a597064adca5b455d8ca256622acd1b90ab2404418591da8ab30c841848fdc861b156418687a5061615723d2c30d23ae0c847ec430d86460c941868fce86b30d648b646958b5e568a1e6c6950f4a00ac1e6876a90574e1c3e148298b0e13242a24827800a4302113c2fb1a0e032411345cd8c9a173240ac4c90b0a4bb2408c6b70df9202e3ce94368fb31f644c590a4900f1e74a8f8789287e121c81693e10ffb1b34a1d47d98fb2439414e909a8fb30a841559092884b4d9c79641bd884a22520cfd0dd1e220b048794079837a12e4245848f092211b41d2819f00f24e9c3ec83a50b2e1ff458e8c350312531461947fd8fea2ccc59887fd16751fd60d1860114211f665858bb717364e0c0f88597187a2ef203cc079037a12e42458491074a1f620cfc079037a12e42458491074a067c3ec87f50fca4f6465d8ca718720be4664419f80f206f425c848b09220e943ec87f5033e1f949ec8c388feb4f643f28bc0833f12e430c87f503c2067c2369463109e20841d284b90922122c0de80790fea1f640ee807306fa4f642cb87e52a0e333a3fac0790972122c2478491074a06140cc87f5195e30dc65c8cd1177e2d149ec8645109655ec66a92a50bf25abc2df47f5833206140de84b9091e12441d285970fca1fd43b693d718722f046588cd3194e1ff62fa89e88feb165c3f2923d27b2334a3eccca5186e32e45df8281199901e65fb83a507521f640de84b9091e1244957864b1e5a4dc448386650fea17843c0879100f21f742d1897112de51a20dec3a9074a06f43fe8bf715611ff63f293d915651fd6b0589070cca4aec2b78c39167e33245e58cb08fb32a945fb92af166201e465345db8bb6443c116477983320772204c6dd23bd01e61be935d015e1c0c94d95552aa612e42368079081201ec6568c3119664cec0d2841d0f2e03ec426884f21ba43949c68c9328851256397855288133c3c3db8f1480f3328c03c8f78878703fca9241bd87520e9453581bd156227741d283a9037a2ac44b083c325362a5a1e1c3a5075206f45588aa514fe5554aa98aa9154e11fc91793751392107455941bd87520e9453f83a9074a1de4320860107520e94552895712aa196447e92d1269a2a5c3f889e90aa252dc5548aa7155e11b41e18cf9081206f424a867b28d11f160d595908f0b01cca3d47798b162ab20dec29105261ea40de4099847a02640ee475b836258623a6c74d056a0aec89c474da3ea0ac48a646a18d42063a39ec57f020a539a396c61928191bbe2cd87368d97062494f93a28d67003c1d582710de11ab640d882125a2240c99b820e8d530614b13469fabba12c2342d3f7141d19ce39e874921a519be4fe83dc83f30bfc38b82fd03f218e231aca7705f914f6195853c8b6b17bc2f0816902ce07922d8cc4b19ba16c423d848118bd16c6b0f8c5688432ed42108bf28a9f1bbc24343efaa2e0fbc9af4507a5424e4a26dc49729a51336353803b099512fe25f813102723bfa25fcf0d025e40aa25ac58f0b2e3792254c4a9166e4b5c59f44a9895232ac20e8cc68953105496b8cb0894b1a8c15c8f1e85df1c2c1b382ee894319ec91144678ef61daa231c02f105d114e35a85070be21bec30684da87af0f5c6a387e71abd110e325952c885f10bc50144338d9a1f6c35a8433044a019caa180c312b218e2219c6b50a0e17c437d860d2b8110be3f589f888231adc579406780ce4c62206c6b705a21bf21ebc7e50fd635221e0c6170a450e8e49c8f9486bf51cca4f85f50bf62e621abc7530e7643521a8c4430e050be681a826e85db07b4781946a807b00f479542eb8d6a1acc9bd42858722414a140c47f150109ce03e850084df190449242698d7a095201ec03d2335098ea10824484c30d941b6919e84bf45f41b9920084ab0d14128d4a9033502ce1a382330335020e79f82ad23f900f615c9116806f1b9c879400d80321a12004c03d01060df40678a05001a0024256825e8013003400487471c99002601b803d0502020c128826110b622a4006800908620f0412f4009801200040068037010600f4140825104c21c4442e8813258a0c0c05982550252037412fc7471da9095600687471c65094e35a968a84a300f400687471ce9020e041803d8c5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f74ac994691bd1266e325898a88e70fec239898f8fce2e5a239c8f907f625346c18473260a36a2239c47324ea3222239c1ed14ba296c23981a32b4235745a5897128d237a4ac8878a92e31e449b8494d8fce0fea47cc3fb03ce1fde4c787e71bd90fee0f38b7d1b8e25346b789550c960fec4c58c6f11f2258412287f7120e36c247cc64b284236c437188f9109a581c6a243fb8f16079c6e38955129a35bc5be83fb12c21fdc4b88db08fef1b8ca5a8777128e266a1fdcd8d0f16192c6e3841d0f2e069430394211b621f44371899d047217b479693eb084a36fc2ee85e308da3514393865109be07d4a24928d0a6e238431c938d0fee088c1fd8e2f06ca3a624cecdc718de2d1442688f991f2266e9d294e092e3079c4b0864b2b3e36fc6a2896f872212524aac1e71b8e1f946e2494d83ce2df44c78dc5260a49d4ad08d451b1a31bc4a6896105021e2a4a6c1a30c9628c451794211b623ffc6df88d98e6a1ccc90e937090fb278c6c04551ab264f6c2a84217853645520f3c21703ce45fc5d541e794ee085c0f38bf7184a266c4ce878b17f607c43f28c27192a000ca1f93d715d22fbc2368be10ef651a40d59591183d0e0e1c180fb0d5921e630c80a12b791cf611e873c842f29dc10b473d8c36547c9f09511276a12848168a03285917fe05286f08133065c04c4217a2fe079c5fb873d042e25843c585ff27b2281464345ff8b1e2fdc1408d5b192a000c698846d035628442ff93d91ab91cf65fb8c631a72369c64a873d1ac5085e0f3823d17ee1e2c10b8c87189e162c64a8c59088e5444621421783ce08f4552878b12aa085c574943f2a2225bc8a2819b08be1c7417291d6842f1e2c0f38955192a085c2c587e51b06111cb328d28842f1e2c0f38955000611b464a8bf714ae29646c081ab2b22379c10b84472cca349a223c0db08be1c741728385065e21e443e88a111b21884223421783ce08f43c5856f042e186405084e51299255664a823d1a622d144258f5f14465444671494daaa225c210bc58b0b0e37520f3c9d72536079c4aa894d12c2275c32581e7162e2eac0d1878b03e23254001846d17c2085cac8959f183d25364eb864b03ce2c5c5d581a3048652e48c58c11183e25344aaca7717f525367ff8be08f8b003cb0a469181aa191c297953f168d079e53b81e688fb03ec4a684e88787120454041e793ae4a6c4eb864b0786079c5b88c631b421f14acf89611b26255469c41e78786275c325878b03ce2ca45c7918b12c20a045ae41e78786275c3e289610f1603543258c9500064b3423686912b3e163c0f38c8918ea3164627807b296a0e4498741e7a45e079c540847d1a9652d469847c58c96090cb4a94b9231637446f486e3192a1f446be841d21c90f0e4eb878b0a5e0f0c5b88c63034615d4a2c896104863cb42f0940f020a34e21e1caa50f160f0c3e28b288787275c325878b149225842bb80d50a5e191c1e188d127e90f0e2bb88dd2a7e0f0c6274a49954a275c1218f2d0be652e432596950a961e2c64a8003084a11b455387272892238447288f910a648bc5248c89083a1e5c37193a50f711f1664a800316ce11b43e28b5c8d23320c5408d568d171a2c3488736954f31d46a581a32b212a960f581ed18c5275e53b89d69547162c4f44a6daa9a1692524cc591a6215446be49ef8b161fc24ebd17f13ae0f2e4178c952a3e40b43ce943f07964ad2403c62f0fa90f2ea8f902d0f12121ca1f8807160e560cab884670796091c0ce80450d65275e52489ef13ae369a524cc250fca309a4f7ca4913de1e2c8bf8003140a11b452ac58b0fe9292664a8ded1b022e54524878a94973d341a380bf01d6003c02186f094931e5c20e81a503da45fc0018c8708da356c5a293d30502212c4268cd112c23d7c9c4938d0756288c0e683fb033601cc13d953a944707b4aea4a1b88364f4a23ecdd712aa357210bcbab17de30445f081f108fa085a50cce0528d528163f28c8894070284a8c49f583da347a4f7c7e5172d279620a9698888f11ec22349e38fd635ba430c10510c11cf6b03873d13af1f946d4473da7ae2ba450d8a19287e1dec39394690e7a36824c7c7eb131d27262b6811a9387068c23c9462931f1f946e3497386820ec24b8c9730a451e2e4c78c7d12e236e43c58a771b3525bea1f951125691e2e4c78c7d03e225c46dc8c951aee000c236941b25a223f40d58d5112de37845258a4913922e2430089c31bc658c46ed8c19260616443c58dcc939325bc6f093d90fca378a4e1c96f0fca37824c7c98f22fe36e24c7c96f131d26ee511927a92df26ec63e896f1b7229dc6cd81f117ee2e245248a4b2716378c64a8d77083a181c3cb81a31aa2000c236864b245e529c9e9884d030a332c47c938d07ee1f5c9b883b90d721db41ed87b904d611443a08d1b256a0b948e649bba2fe36e43f392cd1bc5262e0fb93b28e5b02843964971931e25be4b8896f131625824b7c9bb12de35da4ddcc1903d606ac23b864b256650fca10856f0b3a1c9c6e68ddb12c635424c5c97113160494106849d0fd626ec6f0498f8fd637824c5d3d912e31f9c6f1496f8fce29b46f14957846a32649dc49558b2a03ecb09894da5b241f249ec93d129a455c1968fb0929b0ca4195900a927b408c8b4832724a902a61508f28803b005400e861b0c2e) (ReplayFast.packedGroup 6 0x34c4fa8685107e211443f88a110f6110419783eb0e760dda113c19b05ca59140d78231044e42da104c645013e09ac1d3944121be0b8416b81851bb20dd40b580cf0412141c6f2449f871e357a04ec1970139111e1c783a11599073e08185410be6073c3d4849f093a111c596864b1696098c5c387dd16c22dd40f68985130e16f45c9897128d116f608284df0af651722a0c5fb039e127c081849d0c8a111c2f9864b0d36098c23685412166319c63c85bd099232022a0c49f020616dc22e937118ce1db42a092b7105917ce98281ce8a83207c4e18d3c888f49d40e7c103039e2dac24f849d10c22dd42238b2d2942192c1318b8709362d843ef93eb1ffe17841228b930b3a2322223c103039e2dac4308b7508ba07b44c28987093e19145b0864b0a8229ec5c683f90b1e2114223882116a24a0c07f93710fae2e4c3c8878128d222022a0c64b047217b438289411e5a19945c98b87171a237c47085f30ade137c29784c911a6233427e874b0a81250632582390bda1c142128b93170e57845c648618206073c5b5849f093a19144cd8b2d24fe212c952864b26e2098c3b68b87191e2e32376c57b10c1073e376849f0206073c62e8d35138622d642592a526e21db45c146ed893e1bb44a18103116a359c0f693a5128122d60c485fb034a10549d68c45271234f445a838f137d250e081845d039e359a376c99b093f127c08186ed128611b4586897e92871a6c24f810313021bb44a1897f8fd6322a24fd2750206260c24e897f093d1bce32293a325ba3cba24fc4970fc2127424b86f3049a127a379d3af0de6509408b87a72571260e44989811a2a1bb24c0c7eb1b0925fe4dd824d02a21bca4bec7a9093253da4aad07b21de16e487c494d93121a8245bc24d1375225e38686a091271fac6d548818fba1c845d84841a0a64e048d647f7892e1f8212fc25f20a51f3604d86f08f9718bc38c476599fa0b5a379d425092e17bc9b946ed8fd62e6222cc49703ee1162348c5770d211a861a3889687c306741f046258ea247ea2aac68713390d76a34811e84a7466c3a5919c83870814449888e82074f6496681c302061fac59582531299040e0e181030fd629e41d0849d247e2dcc22e8a79049a43241d9951f068221045c541c382061fac2aa81c3260a0d7440f8b0d08f234ea1aec6f318fd070e0e1855526ae11b4586835d131d15563ce942524ea070e0c485fb0c8a1fac4fd9357287e11b42aa87350e66189444081ed08ba210c7af8941119a4e24459876d275a12c456a93d5090e185c36f8d7511e216540e14625943e28746b28adf1ece4eb441a8f5f11a61f4c38d8d9d01aa102c2c78d088aab50fc39381890bf6189444081ed08ba20fc421894111ba4e243b693ad1a6635fc56a80ff27aa155430b8d748c4b34ec6d18adf0aa63672081c7f726b21fdc3f58102888b185c3df41038dda2d7c1c7927516d250fc393935708da1e74a128b7308ba1d940c28789020620fc7af887f114222cc44784b1167a55c40cd82e506ee0fac22041038dda1d943c4818b030e06145af838f26ae11b43ce942516e611740f6943f12fe260c3228955136622c445988b711422374469889102061cd44d8819b2a3e556c5c587d50e36119c31783b926fa11145c286250992161c2a0410391a62d7c3938b7303da26044be86451722547c5c5871b0e1a1574a9285750a5e034439b87cb0f9a040c3af85410d8a1a824d9c78916be49d45b4879d284a2dcc22e888f167a55c40cd89b194462e2a3b2cb5f24ea2da43ce942516e61174322820510863d7c47588b3111e2cf43c493d50eca17cc5c285d109922e2a4cec68d0e6d1bb63f592750bf61e74a128645287e1bb46b281ed08ba16f44a0876d27aa185c6ba84c91af11bb60c485fb034a10549d692df188a20d43b692a50faa1f4c317870d1b3a4e4c6ca861726fa1efc37687368fef4b343fb494da6ae11b45868b8a8fef1fdc4a6898f8fd631fa4a6d35708da2c343f58b8a8fef1fdc4a687eb259a2caa4a6c7f7259a094a33cc52f020a51742eb940e84a7127412493570fd625345b9898f093625fc4c185b70f124f8c5a58617090e2e1436f92730992161caad8679033622ec12982e52175263e3f58b5e929b1fac4bf898303d64d5c236943f260a2da45af927f0356212cac88f5f17221e242b595e90e6a556c0cd47f7a59a1bce9ab846d161a06242fd86450fd60d7463281ed08ba16f494884c90eda576463b435d936226cca1f879d260a316c0d2841525be0d743b68c770c2e1efc37992730df21f4c3868ad287f70414560428987f6079c4a687f7277635746448dc708f2192c615828912c11fde0f3894d0fee371a4a6c7e712990a26540878a837308c4a9985df2882027c0d981f52bae064c0dc828900560ffc089c11300e125560f6845d040d25361fd81e712aa53bc11a823f18de25846a2878b05020f0c6c693051add15e624b857891f312c44598f5f13c511ce230819a84c7098c48343fb87f6263c23988f907f610544a6899d1aba0e3c23a899b1b5207b422e84b1116222cc46e8f5f13ae25844f1c3f90f15275e3258705047217b46eb84250cca37a426f87270ade4c943c5499d929a297452d847307f623e43258c8903d649dc23b884f25a2238c4588d5d13ca066c3eb87d50e421c8c3c08bb10f16)) (q (ReplayFast.packedGroup 6 0x33ca216c2a92cbd03ce05c80f287f7187c3e943f99a4a31540968cec87e71e4c9b843e3ac72314c07f8c8487431eac2754381874e066a1bdc4c3098a27220dcc64d17a100de0dc803706ef4e9c14440e5874e03920dcd2cd03710dd6ab8819a837300dc0dc87eb06ea2d2c3d092ad0f12127498293d927aa4e6c24382490c2e356c6438a57154a369c9398dd5071e16f422e955b1bce43242dd86f5075d0dd648f93d9287e1e749568789190e295c6c08b9503d610541ba845d08c21f4c6d38d270e462b243c594691ab60cbc6f34375893a4f6412490dc83734b340dc43478c8e1e2a0dcc1b9006e48fc48f93d912c21fac24e9357093221f42368da7068e2e540f6845d082a23e21a3c38d1ab506e69ac81b8840b161496441b9806e247c3c59357093248fc3f5878927b2191c24e887d26ae11b46d38d5b172a07b422e838f082a12c434f88b11166036c6468f5f03360814a8f818503724a2c668827d07e645f41dc833f07c50bb62b3811a851b18c43ea410382060f72116c1eb03da319a115c19704ea0f6a103c0db15f507961958f8e839f006414b41b98f1206a613583a70e5655c421e89fd008a1bc20d3c19704ea0f9203ec58f0bee01f437384c92a0e4edc2814103a7960f6a080c5f10dba4af201bc1cf0206191424e8037036617143d481010c2a255c3ef94ef08da08fc3c6822b0ade069c0d481ed03720794176944d030a213c0f188210f09079608181cf006e06cc080849d29de08fc3d4861512ae1e3422381a70b8a1f7c236856f035206e40f6822b0c9635541fc90a1107e21146ac92d11042567c97a95071a9e174c03994552bb506e608181cf006e04044ab87a929de08fc0d9951b0c2a291c22381a70fba1c9c6298c810aa6236464241a998ce34f45408d9e834f1ea40d9951b0c2a291c4ab94ef047e1f742e281a7159a2a840f68afd065e236458141a78c2a06cc5708aff047e367c65d81e103ca325c0c280731b2e1b9ca4d4101806e073c2e28103020249d4146889308ba1fac0f58de51abe28641fc410182061274080963d161104063f580370f521f7c081849d07ae3c140e781b9051a19142e2889308ba07b423687dd169606cca8d83e70382298c52f8de5071e0cbc6f59469068e20fc4218f5f25a2233447588b325ea585c25885d30bae069c0d48101040e06140c585fd0ff6376444f84c90b0e08b2103d3930ba2081c6ec43478f2207b410295e9030a066c13b83e4865f1f7c23683fa851b040c4bf422d887e10b2103c4c70c3202842cd92a2837306cc3d4951b093225f4118822d0bb6045c08d81b8806f073c081803729de08d411f828d040e359c62e8ad71af6040c1408d34840f040c01b81cf29de08d411f828d040e08ae32581fb08ba11cc9b887d71442319c57087910f021c6c4408d9f0d2251a46d24207806e073ca77823502060a3432581fb093a1914103834724fe08ac4258d9f149e3d7c4fa832e868f192c0fd8645136e319c64081ed01aa0fe442288d7065e1c74ad388290a5e31e4acf8c84840f00dc0e794ef046a040c146864b03f608fc24e864512d22a840f5927f10963d7c1038a43065f066c9b887d70f221c845d895be851b00dc0e794ef047e08d4081828d18ba2b5cb1b8d35150235ea146c0370c961f5c38d93710f221db404e81cf0c2a23242b794ef047e08d4081832f095a11cc146834724fe212c952837501aa0f0c34889d51a9e567c6ac437583d61c840818645149e29446aa8881176203eca93946903fe377c2df85cf28b90cbe01b93710f22192c3eb809d039e1854464856f29de08fc11a81030c8a0cbc1d0834703d649fc23b822b1096213c9688a4f14a23d7c41088b1141e12c46aa819b082651ec390927d1102333c039962924e61b6416e43478c961f5c38d93710eda320406a8c5313aa31e4acf849519090cbe9b887910c961f5c04e8aa1051a07ac93f819b10963d7c5218206851b25a44b58aa115fa22040f581ab08ee2b34a3495911605089e8538365216d08262fb95da838708d442440378fd6040c01b81cf093a19146c28c8b03d649fc42592d11ebe22c40e18dab08ba08140c28de507f2089c58441c38206361401b8c8b24fe4b44458884f192621349c6884b1ebe11dc0f58a6514c208240e78645013a37946af828d095a12ac1978cd503860f0c584432f94ca298413e93b107e61e541dc87dd0e4e0dec1bb810505c637ac22b94690e46345a146cd5f1b0a299453083f9111e2c240e18cd4844f357c24d888f0fbe33542f085ef289d08260cd87eb020600dc6c28c8b03d649fc4258f5f2bd237920e1c26b074e027ca9d86f1051a49f41a68347019e0bdc101921d2ae502763c0856a806f1fac1138305039e06bc081864514c229946c28d5f08ea0cbc6d5849f03da117401b8b091bca03541fc869f108a104c4108cd504d633545848de501aa070425a813d2a0e03d407f80f91bd6070c277861909ca3fbc04e8fa922a239ac07594010fb64a620e1cb09096a37942db8dd92afa16a4a3c40378206089c5308a65065e36ac22e81ed039e127c6af8d85035e19141188209006e33540c281c2865f125c9d784db0fbe0bdc1e487a7243a552201bc1af0462082446790c919aa37646708036844f073c08186450fd6066c2308d851abe591423a83811b5607b417282271612) (q (ReplayFast.packedGroup 6 0x2bfc0ac815d02c22cec182833d171e1f4c3eb864d16ba4a1c0ac815d024a55eca32943f267a13bc78890a7212a43bc02d912696772cec57fc3b1076a284c5e5804307620ed419e800301d62e1457f8b9097970ec419e83b516c2284a3f4c7e9006e33143f28cc6978f016c1f6827f10ce22742144bc5aac61f4a5e1cd47006e2f8a5dec06d0cd92bfe28e968095e32bc48a294e315fd2e2e5c8957716c1284e5c580028f8f1b6490b8bbd052502be50987c70c2e02ba5dec019260a4a325dbc6b726790c6679a8f5b06323bda195d21f1fe60cac89f49f5acda27d4b384aff89162bfc5864af1aab2341c5784bb5976a094a5cbcb9724aa1cec92b4bb5a3c61d2c8eb836520cd2e5e3a0874b24b52e560ac80432a9d2e46582875122b2467414e9234960b2c149184313a38a48d41899146971f429c788829f21292e2e259807897132b343f28aca96e312cc5b84b8589660dc403c4b7196c201e25b7c3f5284e0b725b3c5951b9d2d865b094bd231d2d865b0829f1792451a5b0cf1d053a3d225aed4f10ea21d5c92a4b5196a2494c39d925096a31d143a8925a891b12cc2464b1d9e6a0d8c7a9437186e22c74919829d22ad2d368a3829f231d2d1e7ab8ef702563c025a0d25523aa0c648054b2b9682492c27d8f5486d30da45954b4189ea13dc7ac4aff86de2bfa351c1e50335125692a9157092a402a34ec69d0d464562583cb0724a9089e113902e8543425485382a121e52cee0ae8a189667000471583651cf90da61b4904106c641321b4c36f06d245b2598cf1d1eb60c4c79a4b2ba0be46541b291ce963b2c741b84b2982ba1e52564cac924a12c9e59391571e3a0b048a34b27964e0ad415b8f58964f48cc15c8f48963f473c8a8831324892c7615582a1228d2c5e1308b0386d601ac2ed403d960600f2587d25706e64192586d0671eea0cac81d4affa2a24914195900495e32bc457f832b24b60dcc8334af395e64672583d15706264752581cb0305420ab478e4b03a2ae3d6414f919a8bb7176c853436b96060dac8cf836323b12c0e8e7924706ce46521b8d19b222e0adc8c7436b86e20dac8b64affa2b60dcc81d4af39f7e0cac88b4af1a01e0dcc7ba434b86963e82574d25122aa0cac804436d89661e52130c261233e45b41b6904084c32ba41308aef86ce41a2574d1d906e64132564d1d306264552560d117062645b2557c24921912ab69828302932326445f94aa9853e3cfa553c74b23f916162c28fe2954b04bc8294a65814a091a531c1db03aa17c252fc25704b602ca52ec715257255441814a5b98121f9460547e997822ee43f48bbe91ab23545f24a5984d603ba52bc25b0e2a24d2523ca4701d5293e00c8011015929263f28a92948f010c16b42b385660a6c15391568567445c159919a919f095ca088257119e147ca4a4a3185ae1bc4203933e945f4c148a04a23860a0bf2510c7530eba494250fc6b7267128763a9875924a928663ca819a9177006417f452b917614aa507d0f3054e429a1acc359209a0d3c820435986a60d62502cf0106a63cd209cc139026640224c1c9831eae04c478049fd85b21b64b28436186c240ba4fdcb9f105a2a0a4fbc02f010927d63e087be93cb0314ae549e380c2029c0ea84bc8013002470c49d7818a019a1a4c9d71dee04a4780430d86920c324ebc12d02663dd24e4c1331eb9270e05580af0c3633924dfc2bf054a466a4dbc2a31e9126ce15d918e86c304b4788435586c20d541a99068936326c478e82bf22ad26c615982b11eb1267662382b105363caa4c7c4ef0b4526263ee89878db60a5a4c2c4ef09b1260e09c812d20c526060a284bc92ff25fc8ff873b240125fe3a9874724b5110622088930daa50924bec36312e30fb413f496b8e2a0ccca3e49698a3a233a4abc6d90e2a20eca7c9305052d250e03182cd119525061f68ace91f34e9c97d48eb82c223861a080ee91b3147445948cb8086056c91045398a72232a458c5971161235e35e833f1e4d038e01d81370a76343407148cf8d9a0b4c9cc48b18b1622c2459c1670b5122c62c88aee91431aeca05489f9ae2351c13e8cc49127157c95c488fab2e33141c58d4688eb36ec6e284c91b650e1e1c3807488e30c141db446f88ea11c45ec846f17ad11d65fa8bdb08f62fa2238c47108ea2f9a43fc64b0fad21f64fb8dd30b0e377243dc58715f521865938a68909321248f080fb020a2b9a424ca9b18da03fc6264845905a2a3c0828a82905b03ec07e8bde903f2f94587841d17ad1fee38892c31eca0c0a3e6cf7b1f2616e47ce47ab806e36f46da85c71b851e5600290f48f0b3ff48a383112389079687a81e521291dd601b80d301b62b92382d15b201e0c448ec469f994a0e44558468583ae3c62318c1ed2b6517f6007826d0f9917ce06a8cbe8bb743dc1b390b6899b09ac26645bda3aa490c1b1919a8b0b3cfc09390528a83543c805420781a6081a1a6d467069914f617586fc8a0f563c68e94488a0748743e944ed8a121bea01bc7e7006d0d1e322834689d717aca9a44db909607fc9cb44cd8cde55c225ac23913750fbe3c983ee894b15dc578449f8c7e52c201fc03f0ee9126644d84ec892b02d429e447782aa530a239c5772a7d119e01984a488c314fc266445d8f36119a22bc1e7180d111e027941e8883055464d443f818a) (ReplayFast.packedGroup 6 0x1d2c832900b22ae02d454e803910ba204c40485a71eb219c424a80de8ce314fc45985132495169e4ff9656894f2e5c10883d714ae1b142539255201a419c8ac869d00ba53347e244a78e964194805915700ba533454e449585323b44832900b161e1254879812706de493c126824b1eb2490c05281af03b6169c2ad87db0be103ce06584a701e518a63a8924486570cac1b18fcf026a474a195d241026a4012079c19f06560d2c16780cb053218a41d2819b16821b1c5da874b23ae40348338f5b024e2e2407987952502535a314c19f06560d2c16780cb176a19c480690670c523d6a338c34b059e1d2c1999065201618a60938b908657032c253832a8b7b0cf497244a796ba11dc5cb424f849e16f2195c0cb033e0cac83384a3094e0cf407744a78532475c92a86c725b621ac47b83650d3a2d742d484ef0dd61eb41eb432b833e0cac251c3a501dd0cae195833d07650cce3a58f588657032c0cf874b05322c1c8ea906526d6455a127c06b21e5032e0cf82d10196093c1d3819b15e60574853424f81960cac127833308ee301a199c0cb233a1cec8cf432b833e032c16883a50655093e0cf82d501963cac8208059233a0b4412789c303360ccc338432b833603bc579424f85aa3cac820805905a2445c019919d05322b044e8885d1012301c56490a68197067c16a82d101963d6c91a824f06964034195819b074a0e9c31484a3228212149829251026a43d40359245094e2502251c0cb033e0b547ad824f201a0cac0cd83a5074e0b441a58629094643d2314c05b0532419c31486cd2572152c87a8127016a093412581c1041a2cc47b44629a0ce496c1b983eda87e0f5a195c19f05a2093c16a80cb05320fb41d5832b02a243d2195c305201a0d2c7ad9235115a522436692b9228a224c21883052cc22c3402d816d0c5209242f581c10fbe3da4224880306564c6c3f783eb25524d0a456cb51112705a487a43ed860a067c168824f0696032c80682d51eb60fb4a718d072ab2270a3a8c4b321e90fb6168834b161a049c4e183ed16ae2b1a1f6c30515e1093e0cf82d501963d6c02d82d122b200cc91a8299049e066c1d283a70666475c1f690670ea24944223847714a6496c42a86c906ce57e23a8d0f500d649142538363158a165c6a343eda2b20a649b5424f81965a9c086c15d21e9032e0cf82d505a20a64065819b074a0e9c3a8873b049e0d2c086805b0ce20fb424290f7094701ac3f044858d9a224a1f6c29905a2066c1d283a70ea20d2c5a89009246245548a08a9d179a10c442a806b049622b42519241041a0fb4242467186961cec0cf82990ce225f4126824b03820834553915b20763ea436692b9016a049c7b4854b1663042440b8802954f07040cf829900661ce442e8809154d25f658f909512e31ce442e8809006627fc04246718ea20a6457f9155178e2f340e0824c821b37fc78e8ef71eae3d7454e86cd25722154449854b102e3c0402e80b51e22093412581af041a04341b78f530fb655a2127c73b0ea2067c065819b074e0e9416a82d105320ccc127867100b625f423b915b246e1ce487b885500d64c6c1b58971248d25f602d875105a20a648e9923122aa1ce442a931b179a01ac4be92408ce33d5c23b8f5c849f1d440cf8299049e016c5c58447166230648a9903b224a00d433888031591306602d80330e7221744048ac8978f00cc913873896630a6485b902f166242525c8cac5006e2a0a5c5d1d320c64554598c67110aa1ce2127cf1d1e023cd47ab8671088e21541278f54963f3e3c093902e95ff2bfc804812720c52bfe09a812f1ee92b2612681c1154f021c4ffc4ef0b510c4e831836523a5032e0cf82d1060a0c4c1a5825b0e7627fca4486cd0e2a538c95c8025019613fc1d9952f0fa624d494244ff86960db6182863486270c1427f8305062625acb438b508627067c16882d50e762a9c3a8829906262b240b089c3093a0db41b48b1f07da2f1c64a94f4954f2cc44b58f5c93870c141d9406580c20192312ca210c4a47fa1acc35925f1067e0cf89c3143b287455391fe9387547c0cf897f0d9a540a3dec7bb0f7a270a14dc29b2265270e9ff89c28107020c15382a51eb126ce8be89b31e552aa697580de936f2aa415289b695533cfc15491ee85370a7414d91ee8d47267455491328cff016c4fb419f8cfe067c5c88aff1426000c5b8848b02ce1a8c9168b5c8d470d2c8a28b508cff067c5c88aff17160ea4351867f18320d2a351c19f17162e441d486a3183f3c9c36087d29717547c5c582570fa655ec3608b5d172e16943c08be18e6a1ccc5264b8b97160dc2351d57b06e1067e5c88aff0d46067c1d4819b000612cc5f0419f833e2dc45c84c118966000a5b8ca130761067e5c8819f182212cc9ab419f9722000cabd819e8d472bfc3518b908cff1e7496983a90cfd1a8e00184b316e21a8a60ccf27245a1b04243419f8966067a608d0a724b24372603d19d0ea246625fdcf111f1e04d48784befa12a429c14e90dc97c3122c9a496b097ab087c1244b918fa61e245c84bd1a1e61d2c87a4bcda1e21d4487a4b91972255ec5ae83b502aa0ebc1eb833117692e463e9878917212f2e5dc87eb177d2e461da8b8faaf61fa45c2c03d02c60a8259dcfbf1e5604d48cc4aff967625ac57f816116a128661d48a189677)))) (q (q (ReplayFast.packedGroup 6 0xd0c07740b3805e010435e833f016605b40aa8261075609e400780110fc2124409193bf0b4d0986208816d805e010405988d7067e09841f683ab0f924ba4abd87e10fba4d9c25985eb2106149c0b6842bacd61682059c041097602cc25987e08167010421582d1097600bc05984b90922047c9b385848b4f3f1c3ee458591ae0cfc35e87250fba1c3c47c85eb1f8e149c2d440b3808202cc01788d7067e09845c48145066512ee017833f076510ae0178041067e0ec2059c02f00820cfc07740918a7210aa020c091097602cc12a80410a7f450c25e44bb808202cc12a8091094e0dae0a182d6808302cc12a809105320dac16b82d9096e124467f84bb13b2010429cc7450eba4802215c74724a50dae04880b304aa129c05d8a46816702441b583ab01650dae04880b3074a0dac0cd87e107f712cc281436b91c200ba020d19922aa494c83180412491051653681450c5e10aa10bc77b07f50516392870f14d90246048853f04aa085c0a28538842f14fc12a8091042e00bc29c835906d61244049956f2b520d24076453f81222c5c29ccca50fca50fc6534371a2ae402c18891d481230dc404887470535140e86d8f8e86e3140c1b84515a9961f52281cb61012223643a28b0489ff39f4735829d1d79085e10b943f0fd1085e059825508c2085c02f84a786b20fb210bc2b308c2232c10b875d05370a6c8be414586b205142ed4467a2fa46b41b39200842f47ec10b919885670acc8be8f4b23f91186351899d22f902ce059841196060fb21a4c723110104267b387d4816709841f64091a33e456c14e92368073043491c402f805e00e450e8091058e0d22048c039005e25fc36c8625143a042412c8a0b0166255c4a1815f0f8e1c54a0b801f012224d4ab387d2821300bc01c8109061a282c4bf8a1d058e1f1a084c41114b20424017803901661f144ab435586aa2102208c039094e04221a4d51f2af5067e4d891331e7e0ae48fe4109805e25fa080ca051e7d03ce4c180f31e7d00be01c802f25e6040416582c9069225aca0b854b0a560c141d383a5088210448ac92551eb6067c806906708ce016410680b5024e215440b8108888328bc1054411820200e401783490a560e9c182896b05920b2c14c92f30e962d748058f5920ca455c02c812712e10d2e58f8f10869300e408082cb172d0cce57f8b46820300e401787c70201043636991c300de2ef2080c10d1da600e45cb86d3238648e4037806d0201067e12590f4821b00e401787c7172e00e491c91c300da01bc369873b1daa0406a32866c81d31b4ca8140338cf619f445d8292805f00e4019834b058600bc074810d10de3d6c01c86d9052601b400f921724aa3b4c12c87d32a3e0f6490e9089246a1ccc3d487b7058207140808b5d167e18642d040e9805e3b4c01c803306960b0c369840d0822185c0cf921723861e840368100805f0d242208033069600e4161810d0db2443c90b829300de01b41828333005e2d740b480e8888300e4019834b058604341da8031992a485a017c411088213bc0188e2b1c323b3423080b5024e00bc29f8aa8866700e4019834b0586043436c829300da01bc90b886f1bfe0ccc220c6b70cd90d2601c803306960b0c08686d90526007c0078259069209e2086c10d172d0d2633e8502833f0964369936d06f610343eb87cb1269043601c936d06f61b4c12c87d30fae1f2c90e4033833e04340cf803901de0c1419e915906920a6416582c9074a49547ad8467006621744048b9716ba3dbc83389ff00b2021c0e0824d21e90d2601c84a7172e03bc19e83490071094e3d4928a833f11040cf815d1431067e01c819f05862f120cfc039088203bc1d2819f278a2e548ef91dd0c3206cc12987d6833f11040cf80ef164e284a220c19f0072110428a84ff1ede2d7228ac16116b913fe01c844110de067c1da83b305320b0c1828b5d0e96455c7ac906500661ce402c885d10122b2487944a78db21f141494441833e2e5a129c62d0db9067e0cf8b4f00720b2c129819b07520d268e1800f003233ba129c03916520c144d4419f80720b2c1da816102ba2f3201cc039033e094a114c3490b09067e22082290072067c50e82d3016612f405f81572981110622082290072226401c8624845308a4253444d8c721134064928c894f00e4129ca0b0fa61b041868a5f12fe287438a86cd0f022932114c229033e00e450e86f90dea25fc366862514be16843998a4d0d2624d2114c039094e08a40ad8624845300e40cf82df094e00e43eb864d0fa64a1c0cf829924e64a1412982290c4a052424a4253816625fc41d92b9060a166c5108252894f00e40cf8441298202fc05982d3143912561ac83d68883067c01c953b01dd0dbe094902e86c318641264253a3fe44cc79f91fb23f213dc29c40f3954a47ea065c361219100e60658253019600e45ae816917a1010e8e98cfb201100e6065819f01e600e41d2819b00862e5ca71914508820b3c253874b201a419c7ad8127092a0dbc31444a7a0ca402c7ac8127092a0dbc92184b321e512569698b8888832e5c38a84fe808702fc28a85bd00860b7201cc0f30196067c5ae8b97007211048a04039972e0ecc198830512d62d7414c84a70072495480691590d8e1a747e2885f11ee48d43db89ff0dd500e65cb83b306620c144b58b5d0532) (q (ReplayFast.packedGroup 6 0xbc020870d0eba044439b81158d9a18ca088c11504aa096c3ae9357005e0104386873505a60444a71964b0e46117409a85ba85a70bb4136cf67100e122c2b34115805e010438681150e6e1b349da4115805e1d7417e80410e1a1cd41698111022e045439a86bd04ae4d5c3ce870d256a09b409a8f670b7619fca2383cd079e126a267cf6727ce133a169c25705da05bc7b382d3090d1d7601780410e1a18743ae87370d9a548416d475d8c3a095417e802f00821cd44f0855705ae059404f875d050e4514b2286ea8ebb026c04f825500820b64017943113ce4d5c016844d0f9e13323a8cbd50be11cc639b86cd0e711c2e01b87eb17c51c1e38387e52c791c1e57587e716111bd65bf841d1ae11b1e6e4803718510bf636382fd005e000c25986f507620cfc5f780788deb0bf436383a501de1bd417e83fb874a066c017800314ee4fec1fd46f585fa0e9401785db00810c4e18991988d8f00bc02082fd0d8e0ea41d5870d000618d425986f5028e05645b08707044e1d72383c02f075240b495a46f585fa000c259802f00821b1c1d4819b0e1a18d428146c78752176e35e92b48a7f1c34366936f0e6e158c1e0441185b20b5c366959c85fb0bf4017853f0082176c0208c950c3a27f401780410d9a14fcacd861d082245fc25e8a6505ad104629f82fd008200bc20885dbaa5218ca208c5db00820b64208802e8bb714fc01780410d9a566c051861d05ad14fe17e8041005e14fc36386330f3a1c34366936f0e6e45fc50b861709ca1ac425e87c30dba1e1c00a95a90bb654d2363c53f0f3a0bf401780410e1a50e481684b7097a4ad42488a170c3a0b6416b86cd0d8e152436e461d805e1044020453f85fa00bc020853f0c3a4ed4969870d0d9a0a1c9b787370c2e297412a80e7123e2454ade461da76a1e745db861727c114fe969870d205a12dc95a84110a7e0b6412a82d70a921b3426b843f25861cdc226851b8ace1f3c245c5df27a91046386962885fb010420885a50ab6155c39a94c30b52187401787070dea1c3425b84bd09221f6c245851b05661c2c3ae835905fa4a34008802501921f6c391927d0d2a16cc99782470c32298c0f7451b808210442d2855b0e6a530c2d4861d0e0e00bc12b86bd0f92114495a835917120844114927d008e278c28d90d88c3b104401780410e0e1bd42d484b7097a0b7c2488a64882300bc02087070dea1c3430e87370b421b5495f8af908220acc398802f00821c3430e87370daa4afc38386f50b4218f4b328af908220acc3ae8359251a004456180c90d2a3254010819d2a611046017845108220d640a984bc882300bc020861d0e0e1bd42d08af90821187601780410e0e1bd438687350abe155c2ad859b0ea21dac15980030e161d7424887db0916123c1ac928d05fa00640108025019212f411e81bf24fa1a542d9861c8ed700bc02087070dea1d442af845106b210463ae841101051d7665387e519491d4616c86bd256a2224ac146f58e1a1b34179959b0a3a1bd239cc80b0b411cc60a4914112751c1e9da879d005e0104366870726c614649f0470b84b60d644de47078e0e1e74a1c85a88e0f0104017870d0d9a1cdc2cd936f050e54440b286f5ac520b5a222c79d08891bae557875921e51b7634c93870ef64f9c12346c7a05a586c30d94c100463d9c41546c580d62fea195c32b16390d8e8cc91d306c64902351d24f1eae13e4924469d8e1a185c94e93f30dae1892319c6330eba1d5c8fe467f8ed649f2338c11b0b424e1c2224633a3f61d64927462993e621f2312c0b30f7e1dec52645db93b20bb42b3862f0c6604243ea801513c61ef2257c50303350c7679a83111e3904ae257831d025516f60a58a0f219113161859008898700dc59b8cbf197a331449c8cc2836b06d4b3a42ed8986131417644af895e3dd229cc37b0691010601780410e22096c29c80c5107a1f743d187a70b4f1c8c52645398a7200bc020837b0e22096c3ee8bb128ca05b2095d053025647ea29cc02f0082169c35e85388b4f3fec1bd85858e22096c5d887dc8a7300bc0208711066a56c43f093fb08924f240fc44bb8e2207e2257cfe302624022233c6bd08cd129e00c8ab686df0dbc86444678e2222121f6c747201d0c7609b812920c504e67358ea7063a386209ac6931499048e091813523f604e47ab4135826a04dc79f41239fc604e477b40b38f362932041c083024645f2020d43f0081024616893b4808302cc0b6809100820b4cabd400980123a9a048c0b3012205b60b692010e8247f20b6c7470eb2495a091c08307d902460598041005e048c233816d2af612f404884af033649cc96582570692169c2cd811a812302cc0af809082db0104059812302da119c12b802f094e1fa493992cb0b4e05242cd811b0692066c257c74723b20c2c807446782460494059802f22fa48042338f3f095e3f8cabd829922ee21a4404867f09de566c36787dc895f048c059853923f605240af84bd094d048e09180412af60a64059802f0d7a095c3ee92730f4616143a38a4d233e4764807923709761c1c1a780b7061612bc72e45a78fba17ac2f088f90a4516168be91ad2402119c79f86c922ee1c2c29c886b23f622bc2d2854b0e6112ee4e4900e8823059425e43ed937e3caa130cf81200e16e4808416d936e26ca091c02f0082) (ReplayFast.packedGroup 6 0xf408b869d018a18a487840c585fa007408b802f0e4601043868735018904560a68155005e007417e83af0e46010438686cd26de14fc39b8617022a0054ade821192b2591a08ac4c1008200bc00e936f0c2e1b343869494810700bc016801d05fa0ebc19f811501062e1408b4083822a020c017801d05fa00b41d78723067e0cd4020870d038e1b5c39a822502c6089c1508210844f185c22285210f0e2312112c041005e1c34016801d05fa0ebc39181c70e6a0cfc19a803d0d3a08465e58629006e0c4c65041c785da1cdc9fe8f6706d1045604182ed005e007417e802d075e0cfc020870d0d9a4dbc39b86172a5e1394317880702121e1c00a953502c62fbc08b4083805e00b400e82fd075e0cfc0208167010600f408a8117938e1fac4e64115805e00b400e82fd075e0cfc0b38041010600f42b787230e1a1c6c08a87350b4219c430b966f0eda1e1c2638bcb006e0d1c6618cbf198a3304a59852f038d0456017802d003a0bf41d7833f02ce0104041803d0e461c3408a873681071c3436686ef26dd00b600e82fd005e0104386802d022e55ec3f482b301061af40238279274e0ce497d84952986017cab280ab0c324bdc2904117805a0074020802f26ae045c31b94c3049e1524319879d0e1a1b349b784d70e6e185c2b1940108660f044eb822504aa285c4674117805e01043ce802d022e19ec35e86b909e2095440385df2cda525a08bc02d022e18cc3ce966d0f121efa08bc041005e007495a85490e1a1b349b7811705da3d9c40388590e6d045e020802f003a4ad42a486cd005a0bf438689d90452045c1ac833908c22f2c01b8aaa822f084416c402d803a0bf4016957b0fd2020c2de8226813b1c342d38737013a2d2c08b849a844f007417e802d2af61fa4159802f0d7a020c0238226849f538c13492b4805b00b4017804105fa0074127863326ae1e7438686b10d9a4dbc14387370c2e152408b832b14064f8c24d964115a50cae38686cd0a7e05d426084ce849f00b4017804105fa00743ce935702de05c431986b10d9a4dbc1438a030a3e14342a484d70ea100b600e82fd005e00b4abd87e90566020c35e8047029e089e13c8339092900b601780410e1a00b42af8730805b00bc02082fd003a00b43ce8227256a1af427882550c364514b2282490dd5089e0178041003a00b439c802f00820074016824f0e6a155c2cd8227065600bc2a4872326ae0074020870d089a1f3c3128a4d282a186c527964a865700bc020870d04aa0d6410888ce844f00bc391804105fa0074016870d0106089a127cea70eb23b42113c5490e6a04562cd80c58c4a186c30684c3179500b638686b10d9a4dbc2cd851902364ad42a49494803b0bf4017802d003a0d0406281470765031601782fd005a00741a083b3005a0074017804105fa03141a0896b256a18f414386b9100e3f442ef85eb09e20efa062c34102c20eca00ec02d05fa010401780c5022a3fec11383b3067e1c8c23b832b003a0f3417e83d7008200bc23b8ffb00d6093c3ab8362803b1e749de848710160fd400e877b16de3e8c00b85ba86570cac9ab806b0799089e016811502aa054406283cc822b031401682fd005e04541d98335044e4ed41dfc3bf07ad089e017802d05fa04541d98335018a16a41e780a510160f5c1268226879f00bc01682fd022a0ecc19f80c505b90dae2d487230f3a27d4b388445126e1304997877b002a49f208ac0c5005a04541b58163079b43c43ab90f286d70dac062802f08a20b721b5c2fd06d60f5c08a80c5077f478c3ab831286d7045401683a7008200bc3ce92b50c7a1ae42788369900e57ca08ac02d02ce0e9c0628041005e4ad435e82dc818b00b417e8041005e0b543668abd018a3fec2af811506d20cae1eb870716761b141954369805e00b408a80410d9a2af4062855f05aa4d5c37c806b17f643c4169c8b110f6373a08ac02d005e03147fd82d1074e054425740c5805a00bc02086cd157a0b5435882fd018a0ecc169833502290b4e17e802f00821c3419982ed0e0e09b408489650fd62572136c62f0a35045636685a90df20f5c3838b3306d20d2c3ed92ef09d903161d38286805b01040628115018a18cc01780410e1a00b4b148765005e00b4990826d00821c3417e9629018a0bb41ac83d70f3a1be416b961b27ce10bc7b3426d818a18cc01780410e1a1cdc016932105fa58a4062828701ce09b41b5835884db0f5c4f0942f13ce1c2c6a38d411a7e3514afe9478822300dc3f387eb18510316016802f00821c34b1480c50d9a1cd48b282da818b00bc01682fd00821c3406294c30b524c841ac83d704221e74b3686f909e210bc9fe40c5805e0104386802d2c52056c16b402d80820b4c08a861d04aa096c02082d3022209b48a094e3018a0efc91f802d2b0a0b6a1dfc2fd005e010438687070b4e048c3d194252b0900b6017802d0082538c39191410e1a1cdc2b0825b0f3a4d5c224844d026a1f3c33f426d805e010438687370c3a095412d82d302220bf4176812b04da1c1a16cca0702110b4e08882fd005e010416982550b4a530c2d487350aae0efc383822913b20b621dfc25b26ae1be422287cf077e1132169c02f00821af495a825702220bf401780410e1a0ce42d294c30b521cd41ac83d704221be47b384448223010430e802f0822))) (q (ReplayFast.packedGroup 6 0x56844c3402d803a0b1c01780191fea18ca012cb2b0d45007e0a182c504a9006600e8019003e0b244378194803f007400c8063003e477c8e186d902d9007e00c801d003e0b340b6401f8032007416282cd003e018c0128259005e1b644fe87a9192a101c3ef930524ea1c1c1eb8089005a4c8401e803103360e4441b9053235a1edc07d82e518cd00c638681350b4e19fc2d987cf24e25302016c2cd058a27f464a870704aa04ac4918083033d007e00e801900c60094017801f23be120c8e18689015d007e00c801d059a4ed200cc02d004a0074017801901d2007c0188973005e00940168019003a03a400f8031018a0514112403184520ed41d8822716e1007e018870680330094017801911c200bc00c802d004a007412c80c50e1a1b6439b801f0e0e101c06580f30b52156c0208d00818b00bc990802d004a007412c837b06aa045c5c4401f805e0064990802d004a007464a8003080e01d400f80ed06860b8200fc07500de003c38686d90fb60964358959b058e135c28484530e4a03cc1828b89020228fa00cc02d004a007412c802f0032007c1d98707080e0ccc1a58539010716942d484e50e42096436c80418b4e16cc3d183610be1007e00e801905860fea00cc02d004a007412c802f04522e243838a7700320dec1aa834912450066017801d005a00941148707192a29dc00c84070006096438686d90e6e1f6c03a8387003e01bc12a86bd28d212f42d985f10c6608a4383917f0b521864123403d822a47f200cc6d3058e0a5c12a80192afd00b600e802f005a09649ab819525161c3436c873707fe0a4c816845d003e16ea016c03d004a00bc016804106820eca020c083008218ca041c02d0082009401782112ce100b600e8259005e010404182ed287e1c3436c8737038e03140164083807a0104012801d04b200bc041824f0765020e012801d04b200bca1f870d0db20dac10b852b04aa1af45264041804a007412c802f0da61be4a1f870d0e6e16a413682ed021100f6012802f007a01044b9802f003a009401e8041010618ccb38966d29be16bc9cd8728808300f4012801d0082043425182e0821b00bc8168025003a096436982cb0df212dc25e85a905da1244086870d0db9093e39187212ce259b42608886807b007401e93b50107325491c403d805e007401293b5205a096436982cb058e1be425b82550e2224842d482ed010600f2113c33f164d067e1b78f8e815f09648169411270e02ba0a2c2290f92067a077d27d01dd045e0798349028904361bd801d005e1ac4369802504b21b7439080ee804b00bc00e8025021a045c1a083af006300c40ca4211923e537a08bc025003a06540178025021a1f2400e870d0db21cdc8ef8293003e045c0cf8211044b00c43f442118e1a1b6412c9410822f1c3408b402d805a159a08bc6d904b254a408b936e821b0434012801d032b094c3ee415b832a222a086c01d004a056c018802f003a0ebc19f86d90526007c38692170f5221bc12c872324fa1f7c2d99365021a020c59387e882b70074012802f0f8e095435e870d0db2485c5a59188822f166ca9782ed018900960128117003a0b2c0ae81610799045e0128117074e066c00e82cb058600bc0ad87050e820dc20e7d04d062240ea0adc4a10e22247417f9305039d052618e8ef6822f007401282c3074e066c16586d9005e1c3429583710f0a1edc39b83ab256a1aec35c902d0faa201c326952f022236f46e38db51816132406d9006822b41941a991d4804b00941bd801d04b200bca1f87dd0692568436d811507ae0a5c1aa801910790456017801d004a1f7436d825906f60d240cd85eb0bc25684aac8923052e003c00c80f100c652a40b786bd058e23e4392809708550096017870d003a1b6439b8259004a04d408b93210a561c8c19c85a7176216cc3ef81150f9e11343fd8557260a05bc0318074826b1a0409a4117805e1c3400e825902921c8c08b9412829300bc2ed8255050e0b840ad8632822f0094017870d003a1b6412c85a72c52487408a410192261b6414c807513fa015c031959b09de040208ac70d0db21cdc40394152a5e0ffcacd89fc804b007436c802f0e1a09649ab902d022a14ac4908083003e00945568296822b00bc816870d003a1b6412c8135005e40b4386801d0db21cdc3ce825928223d9ca34891f058e4f9c10b825501ce1332080d127020102ee250829681074e1c7b3867e80830b1c9da403d842e3d9c2a7402d8bbe17ac278401d803a0bf4017802d0f920104abd87e9056600f41a08159076d0106017801d005a1f2417e8041044a020c05d82b3022a530c31940bb810600bc17e801d005a08949ab879d0f92010438686cd26de185c39b81490176019ca0084d709fe045a0a4d3210f9204541ac839d0535020e01782fd003a00b411287c901060acc08a81490c6504569908359194a1fac6504083805e0bf400e802d044a01043588083022a050c29f94df009e0842112c341075d0456020802f050e00bc02082fd003a00b404182ed26de1b34386833b06b21cdc385952f13f20316317810881074dbc3e480cf0e36056c223859b08c2279c5e58037197e331466094dd198500b600e82fd005a0ed401782fd003a00b40628083171d031619f83ae810700b400e82fd005e01041d7833f010605440aa814d022a) (q (ReplayFast.packedGroup 6 0x4f64001846d192a001c3f28c6715c2359c69e823d035627a4b1884bd0b2236941d58d972af61cb2090c0b303ce0484001846d0fca001c1168c6716ea0624a5b94c71b3d02ce32a81e70bea001c136819b016659949ec8c9502121f9456b8acd15462bf2084c7e5154102ce32a826d033604840598109000611b40f385f5000e1f940dc94a11422162c3d28b8d0eda486c66784cd01362bf20dccd7b14aa2daa084c1e7000e1f945968aa118ba32040c481a50b16207491e84190eda042461c40b3891e02ca090c655000e0f2a059c0070caa02ca084c09b099902ce25c8247097212dc1368ada805b17ac3ee4007821245fc0168037040a093c0fb8497000e16bc30787e1284a04844d781b8800f08c414485f504a645fc32a802d049e2b742bc80f5021200dc10286410b2e1964484882305ce001c3f280b284a700b4127917f0caa2b741188706832f065c16c424f846204248bf803704a508c69ec802c821345fc01b8109049e04243c4826e821300b49cf810883df269c51c41098fca45fc32a80192c0608c4059c12522fe00b40d786410caa00dc0598dc71b7a035408485f5298a50cc30c818511fe2424a1a92a510461fa4abd839f059a01cc0f784c71472269ca5941099b7a371c32a82112c92196447f88d3254a36d408489a7105102ce9da951f27f25194390879f016508c68bf802d046219544b393d90e0d08c6abe8655003245fc016803727b22bb46e38dbd1b6a08c42c584c9173a205447f818503fe234ca2088290e061d2c87e426f84ba4f7a132c27d1f09089e1ec9134835319f4a7c402da2fe00b432a80370352099438393a7044e540414441a98caa45fc016824d05fa26ec93a80370f12547c9d381a9063a35bc4b0878b1a8a2aec06a8391198609bc1898db0863b1e240c4831d298a2054aec80ca863b190401b8ae51ad6165cb1781a5260632fc4808313271223c46d641a98e36195401b824d14e22de45aa8b7d01aa53141c88a39030a16e486b84c706821f32016c02d063a45fc01b93a7044e0a240c481a90eda162c91e41a9806e45fc18e802d05fa19549d382890312089c40a81a924ea093c3e988070e461c849be811b06922ec439b83d7284a1a1c93986d9065609ac1d393e4865719543e98037065606943f4827d015e3e44379881d068614ec7de432b8fca35ca0d4c7e51b6900b618e82fd22fe00dc93a87892a3e50fc9d388070e420ccc1958d6f0f1636c401681a919850cce222937d24e61cda195c1890c0200dcafe930312024e2419988151ad2069440e81c9083201cc1958cbc86674c0c48093890312180432080371ad636b40d292c9039232fc039832b84d60e9cab8843d0de10c768bf803704ca195400c82fd22fe193c01b923f16da07b43c4951f287e4e9c5bc88070e361c8c3908b7d0b162e7447f831d03fe20541958b770d0e4df439b431d91a620a4310831d16ed0caea1f897b12f216ec7998b7b088a28b45bb431d904a1574296937d16f50c4e13587890e563e443b4934085ff4c441a642fdac8a524c01b917f000e195400c845f04a509be13795090b250b6613883e4859b1634a8340838846020c9d74269872209a20cac571032903f62ba80fc8063017c01842c9abee1bd2159c5f727b90ab6ab58798825715c409540af883e02ba150c12516cd03b60f380ec80fb0e7c03e429b855a118a0b6c03702d9012e13a83e500960d1214bc0f51e425622136c45f00310436082810c84d303fc1bc42658fca2e02129c7e51b21093e3f28a3a844f1f946de42258c2e4f8a04dc09b0d65085e6388037175908462fa91a0841707ac61e420584ba096c22c8a14839b1df49b041c7857a0a8c85541bb9706079a09ec037164603b463685c701d103f61cc80d701fa14bc09e8a911036188c9b4419f83e20cba0cac4c90bee137c283412b8992190c095416d8842104c20b8bc0828b4adc42d413f834a1e5c132406981fe15dc20e81cd106620e464688dd104201a4a5f835b027d050e47686270a8504d606b871d027a236c2a2412b89be253a08bc7a10366103a08ac1f117e9043637693db28d904266de8db510b6371a080c5fb03120722079ca29006e2662076cc6f006e2eaa074cc69006e2e92065cae3006e2a2a062c58f0b2a36b205dd0d70f6a4342057c1c1122210646b9409d83d6317a044c67d1255020ea7194d080d31e5ca01403d846a00f2020c911095100f630a9428805f0a2422b401f95da36d42c48dbc803b13bc3804019803a006400f802f029a0b2404183b4806306ec0d99543014d00be00e80190062020c01e8019005e007c7fd801d008201a4ad087a90fbe3fd4035808903360ecc0a3850281130e9c1a08bfb0e0d01a600e801f00324db49da4041803a006403480408107006400e8031192a007c1d2801d003200bc03480ba807b007400c801f005e0b0c19f84a12651007e00e801f003200c68878194805b18fc102401f803a0064017802d058a01a400f803104aa020c67f4031a58a00f44f2401f84b2007c0a78d230882226c1a4402d803a00640348031005a55bc041d2750083082c4c4402d803a010400c802f005a096417095890da656843d487df013a0a1a020c019130200c201ec4410fed00c600c802f005a0954962801d1a4601a439193050882242c2c2402d803a0064034802d0fba) (ReplayFast.packedGroup 6 0x1e044a881e7105e1a6408188a506922ec439a835909661e9404983e301d608b4ad9818681d711ac1428be48127067c5504079a2fe32540598003274e01e4259824701d6060c3c0879102822f843ee87a7069a18bc3e7954d0316024c8fb957b01f22ec44d6843f0e3105063c08003096603ac9d380b314ee046c0a080f904d6062c1a4834124f9062e1358a4a8283000c25993a703ce0a64abd928b132626b497d83d503b605040c580871bca2c2403e8dd8831707bc5f9414185324a2cabd85a5000612cc83585210fba139c39392b90282021c6f28b091abe062c2a98dea82832ffc5f98be5028245e20c1c00300f212cc0758247274e02cc53b87d3034e07643ea87230e42536cabd928b0c5a060c10289ad01f108160eb81d503b60f7c1029401131908163d194ed07a1060e3908723048e046c2d28bb106921c9c39b86d714c614944d68cc909122f0466a8c3915660be46534079a74e000c23680b314ee12f403c95832af64a2c3ec8257067a0cc419f822704ee09d43e98d170fae1db43c083d50c5e060c5f087dd2a9a1c640498bb083071f6497d82570236047c2d28903040a060c31490e322020aac85442058b4a1e94102858f0745060e0c1933284032a5c53f83c514d507ee8f787b723f904ee0f5864501f651ac26d95a4821309ac18940f781f603da081d5a906660d22059d3a7000611b464a917f14ee079c08480b317ee192c9b8882f0fae07ec3b687810f2249f41a492730e4e0ccc36c873506b212cc081813b04022c844368c48840303dc43080ff18c218c463d413b973e2ea407f80f682071db408181eb108e56ec109884f11c603dc5ac813b16b503de07b87b71c62411482b87fb069e340a081c84504fa213c471810317ba2f7c09dc58f297d040e07b87b70722415a07bce29124a1fec68140b382124e9c0f385f9000632548bf8a7701ee040c043833918fe314462d81ed0722163c09d8247096606e40ec876d13b6061405985a92afa1c4c63b41d984d61f54ab8872b1f2218b40ec81d70ed228c20dcd57b0bb230da09dcc9506a9040e3f28bac81ef04249d381e7000611b464a917f14ee03dc04381eb067206e412384b3020653d46a981ab283634ac425884f030a4a94410813b2ae202cc3b6885b1a9904ee2c7957b2516062c652950700e626b2081d3a701ee021c084800308da325419a80f7274e079c0848a77192a45fc043833928d6212c4278821109a4e349528003037212cc1a3801908da08c40d5879701f617e45408391199a09ac08183b907fa0fdc13d87b32a7616fc039813a8373000c2368c95097a01e41008231066903de00c8109274e079c001846d192a45fc53b8305093a11ac13e88a7109a213c9688c41271a208447e82d917fa306c5f180f703e2163c07d839100f22efcad284b304d642e414b903882134e9c0f38003192a45fc53b810917ee192c9b8882f0fae07ec3b687810f221c8493e834917621cd41ac84b3033e29f45348a99083a06e20cfc19f03d60f145378a73065e29d20cfca8715062a340cf8a8e86b3192c47989070b4504269d381e70bf2000c2368c9522fe04245248087068e07ac5658afb15aa506c3cb81ab109621349529389271a33ac4ef8a7900f22ac4259826b02060ee41fe83f704f61ecca9d885b014a2bd21aac0792b06106cabd928b12b508161028b0886a712cc3ec410982122a7a19ccd65067231921a6c7d71e7a49f20c5c18b0d3d0a2e145881107c906ee3b6879303750d2e1a48341a4e627f2102c20515c10ce669d83c31b390cd65408d78866756a4049835c8657574cb15431d89264cea189c185271a2cbc1ed404b84d60e941f2817f141219bcaf3804b2afe3d3217ec3e507ba19bc201840107fe0114af841a9aca21becacd81a882ff0f940bf83dc84fb09f499d8b4517b10b9e5a68f488203068c4269389020109f613e8be6859b1e5c50d427da8d62f5a03cc0790979094e15590a2849f1c8493e93872c7d081653d8afd15420814566423193be03ec42842058c7e27ba0f7cbe5182a09f43738c3e81d7008c00a80eb0a9106e61e292df1531062e1c5839f1595061e5c68a7b17261a44596414187160e7c54141218b16307207cccd5010e2f0207bcbf1175a277c5f1408794ee021a059c26b074a03e2043c2310166079c2fa80070caa021c0908c95000611b481e81ab0b2e2842043c2310166079c2fa800703da021c5a480f704a5021e32a826d033607b411880b303ce17d40438c95000611b407b858d093e30f40d594f51a6903de0f380b30462000c2368c9503da03da07cc75b0bfd03de2cb87e5187a06ac6bd40878caa00640ff82310166079c0038253010e13240f781b8810f079c2fa80b3000e08c432a801903fe061c0c58185040a190412994331212208c2c68003192a07043f289b51372314c63c83910282348403980f901ee077495587f3096617bc0d68407100a1f74a98953b010e287c4d64205846202cc09281e70bea093c0f582cd040a0b662cb8b9c859b195464a800308da25dc61e81ab0fca2daa127c007016608c40f3824f03125314129c7e51901093e3f28b2c8463001c32a93d907950816480938911fe3d7c47e92d103d606240d1907d1a5a5812059ca77016507de13c879127d906e687692a710b504863f28c668167079c2fa80b30242))))) (q (q (q (ReplayFast.packedGroup 6 0x1b04915878907b2066c130801917ee192c00184b3120e3c4483d90dd0e06071409096b884c3004c0cd83150402004402886c1245609846088f0a84c3004c0cd83150402004402883d904c23044b5b907284c3004c0cd831504020144360922b0f120f6413081dd20e642d40ff8b1b1616106c64a8b1084c33044008420194ee004c9a44119a356071483f41099fd20c548d940f785b23bca008d17f0026066c02886c124be09e40088a7704c21f3c3c981e7001e48ac3c4876d192a4a2cabd89ad01ee006407c81090fca2efa07bc9ad0026066c25e82410486080408c822905ce117c5d98b9b01ee2f02173cc9f197603dc61642d9862a3cc2130ca7700260144360925f26920c32084c0871155014600992e903361f4c35e87c904f2336400880510b9a042425b81e701d6112418041098fa61af4009826103364ba43e4827900a2004418085cd03ce3044084426180264ba43e986bd04f201442e687c90336079c130810909661452130c01308ce1f4a084c9550f9a0c5485d90730b72430a075c55901d64214130830b210216e48e840eb81d604244d542d3855245da127c71502fd005e00b824e8597005ca0940ef802e03ba072c01701c90a8600b8348852f005c9c34291802e153a047c017011d0a1600b857c84fb005ca23427b802e487213bc01709e509d600b8ad282fb005c0be426b802e51a2128c0171ecd08f600b93aa846f005c5d841f7802e4a220f2c01724f905fe00b86988057005c015412196722e1c3738b3e811b08f4a8e8013033602345fb8121177e29dc1368cb882434e7c5fb808d0e7a1f9407c409987d645aa046c73d011a08f43bc809903ee2fdc00c82370fa605fc0ee87c1024105fe11e808d0972123c3bc80991fe207dc14c87032472540c30c81e50da209aa090c013033640a4090893d100205fa11bc23d011a12e45fb848f03ba1de40fb829900265294250953920520a4409089a483ef0264009829903ed07960f2823717923c7414e8f2a846f0a64009819b046e0ad41548f9f065a54e488e42378532004c0cd8237064e0cb4a9c8f24846f3bb414e8eee83cb0a64009819b05ce08dc12881e51de909ae0b0953484a30a64009819b046e07947d3829f1f790796009819b064e54e48a7417f82fe45a418791ea82ff0ca418b912a8243091c04386e70dca3762066c1e515d102367f88159047a004c0cd808d183e0482046c01700261a0c30f84a1011a1c3c67a8806811b3fc4009868311ae059c333823d09720534050815904a21ae404693fb08920f72046c017051a3fc40a68159019a05fc04642518026066c95a94ab0ad218a480b41e583ca0ca41968fae848f0a645dd86e7182901fe009807f033508de194832d1f4d08ce6358037174d08c6b0e964915d508b636c8abc844f44bc1938fda83cb459c1939020824304840f242058b523e520f7c4f90535076e165803883b339bc31c41bb960206ec2bf858315f506ee5808af70b2e3772002c005220506e612d82570a9209420d4c01704b652620d3c327225506760099492802f3c148278016823711b434d85b08053192cacf4017802e1a3c34986970d121a0452681b9075a29443f38a2a802f1a0434483ad0d2e1a4c3478a4d0236192cacf86fb037206ec01b8a3d144e1b8c2c3801705124dc44f687d70eda069c38d8bce802f0eb42608017005206740d482890312132484541bb875a268c3f389968373192c79e41a992f600dc4b641a792a600dc4af409b81361e520cfc4ad0031062e6dd80371835061e01b8c168297364401b8bfe8243048419483271f3104867c1832d213904261848f7d0b723f4a075c321062a41fc2dc91ae813723a4184882680ff0c7c93c823280f3431c15f8f0e8097436ca7f8502802701e41d48013096e59940258789274e09ac26682fd0135012e009879d287e547c9da80eb27c1004e0098121009601fc03c966517320ea425b846d2a2208dc64594b710964a940dd87d31bca191c3908a611abe15446f5810919aa09ac395957102fe06140c180cf068a1124b3383031242004416b841102ca1262084c04b024201fc00980792cca2e641d484b708da544411b8c8b021232546c24109a4360dda03fcc95021201e4b328a7700fd042664a8079075212dc2369511046e5994009812100964e9cabd81e70212052c62d81b918a1052e1e287b3112904265b48b3d0bb22d7a03fd3a7105e01e4a8883a904d601fc37881650296055c05182ed1e9a0d2c0d4407f803610f4a9840138242012c03c83a914ee04243c4951f276a004c9d39665096e09bc60d87230e421b7c5d681e71632267c5fe846d245e4e1c425884d27c24a9446693890c2e304c42d85872726336c0c2807f2ae22efa084ca770242012c03c83a917fa30a4b3284b722fe32549d38b1908da2eb45f88be306be10740d2922f03e21e5c9e9884d294e04245df412180f2090ca88404b830e012c03c9511046e59943f28a770241061e9d3808682432c6c5d78bff17ca30740909610830707ac97e94b68283161c373921882030404a5b410385420b4a03cc079009729dca1f879d0f12547c9da93d9274e4f8402580eb8e461ff2059c9fb105a03fc5d44093a0ba416c1f5904280f345fc03c864b17ee19540598a77060a127400187d71e7a4dc43f6846d274e1c6c39187210eda) (q (ReplayFast.packedGroup 6 0xd1401a801306be0dec1878255019e0b1c009833b053223e49d381e7013203ac028801904864b34521405184aa004c190831501fa04848db916b0d920142075c0eb04a902660098255058e0cec14c87ad259602644e9801906420c5407e91b722d61ecc364855900a20f5408c40998026081c64a8098840f03f491b874723dd03f619083152355026600987ad04aa1ecc2ac83d501fa00641038321062a048404c899081fb004c11d8241252a03f420e95fe86f70bcc1a282550d7a0dea1e2c1fb1485014600980f7093a0fac8b78867113a109c21480510f660f642ac43b1918e0c247e940919fae0f3c805403587ba004401a8091002600d41ee801107c60d341a2830f05e60ec420183ed06760b1c37c8fc91fda3bcc7dd874506ce0b4c02d8fe710d2206496685a90b4204940a9854b1ee602e4085403587ba0f8c009835f00220d341a2830f05e6000c25988f9080a00642018299058e566c277833b01ee0ec41f68fc91fda231c7dd836705a600d4431855911f61ecc35586c30ee63dfc3b183d3024100d61f6833b07620f641e283d50069101600984b30762004414c937107b20f54202833b058e566c27783c5006a0fb63a383ed1fb500d64638f7f1fbe3bcc7dd8035085a016c9a243ed8e8e0c2480743c586760f641e2805107d91016009840388061014184900b0e86403a202cfdb0e863f5a201cfe90e823fb21f1c6bd07bb0d1418782f318220952103c013010e081a18dce15063638421a2c71106d90c3e009830f0e225a2435c8451002612e41ee844906890d868e984c523f5089e1138704861f12f4009830f0d7a0d3400882f305a20eac2e58f9b0e8233c2187c01305e6012a113c227062a0c3c7da42f380260bccb53815702b212f2179c01305e61f2435e835f069a004c0ce96a7075601341b084bd274e0d5464a87dd17a6178427542f3992a4c8400982f3080a0d8425e83550de20cfc20142f3880a004c1af96a711d60eac0ae82f307c61d5c1fe4405802640b41a6943e880722f43ab8ab888030b042c043e387c643ca0ddc4fb09ee406a081c56f03764a4c08143fda17a43c4187909887f7426c7cb832721e50fde810831523d10f96b5396b0839f073c1f243e3ad7242fc7cb830f0f92426a1b8c3711fae0cb48f54371862e0c5481141a786e2069c18a83e287eb1ae41a643ef9da638741938e7287cb3dc47b6830f1ee903f65688bed17422a1407e8bea87c70c3c7d843db8d724dc21d8cfcd1fc20c247fe41fb83f60ec4190831502121edc8d541fb83f61504185950d23a90ec61d88fe106123f321d8c3b10f6e0f3e1848fe887631edc7eb41a7834e3f5a10ac7cf06f101fe009834500fd06869c981a1105106d6297857308f204141d882152c1a175cb19408f83ea06d40474399895600620cdc381033502ce09280b2826b0e6409a424f84b6093a1b6c36d00250ef612e876702fd04d62c78134840308041f7416d9b5e01ec5bd40af9b5e00dc6074041895205b402080af170106a66da8037182904de7ce9107026e435a098c05f035104a609481311ed604dc815413182623fda096c4bf219e40c40968f1287771e0cb50400ba6121fbc1dd83bd001619d417843cd9816001c6e443cb806e2f72127c6cd049d0f161ec833b1219020e24b8082878335c40038be8877f2bac0038a88876f0d3c0b743b3a1e23e54193909887634b4447e884f11c624c42e786e0815b13bc05643afa12e4b3a1d6c2370fb90ea61578f44874f161c6d942bf8e9a0afc15c9130802f185c00b43a58fd6300a15fc2bf0e9904a68678f95025240c21d1c58b0b1e2baa1cec58b0afe061c2c5857f1b6d0e4ea1f87330e6a09449ea438788d200dc23242779b1e00dc5fe411384ee044c01542ed85da5824604434b86964eba1bdc34d0025066e2fe819a860b0c14a494017802e066a009c01303350bfe17f819a81070c140414033860a00ca1bcc30509750dde182922a850f0c14143436f899a066a115c22b03350daeb10819a81cb03940cd42a18542066a1b4c30510790d8e182935286c30c1448b435f860a12820fcc30503f10d76182927886b70c141c94359aa76066a1aac3051a010d3e1828d22869b0c1495a434b860a59821a4c3051a0d0d1e1828716868b0c144914343860a187a1a0c3050d050cfe1829538867b1cac0cd433b860a48b219bc30524c10cd6182914486670c14a714331860a101218fc30510750c4e18292e883cb07940cd43078e42066a181c34303350c0619f819a85fb0cdc0cd42fb867a066a17cc33b03350bde198819a85eb0bdc0cd42ed860a116a13cc30504f10b9e18283ae85b30c1417d40f1860a03c2132c7230335039e073819a84c30bd40cd4201a0ee1e3ca8b40eb87aa0f4c07540178e46005a0eec00103ba0c241838e6a83bb3a9c1878e64819f004c0cd8011019e52a418f87110c6907167c483231f31048608c8fdf06123f2a08cc321062a46a2028c05101ef03dc19083091de101460288321062a0462028c90d06120b62008c01300a21b0492f922b07b2004409081dd000612cc7c68eeb038a3dea0eec00304c20484100801300a21b0492f801109663e1c1ea8f8b086e48ac1ec81dd091e29dc9458b63166a09945a942d99f9a07147be42618242004400980510d82497c6088f8e82430804008801300a2) (ReplayFast.packedGroup 6 0x2dfc0c4814103420f7406d80d505220dbc57581cd0335003ea1f951f0f120a3400794610ad63ccc243400f800650fca8f870d0e361e249ec808700fe57f448f82110e4e4d5c1378305090e40b436f8f3324e61bfc0e6962906de0dd4007804500ea0b5c1be838109361d7c1df892f120a50ca043c00300fe57f49ab846d1806001c11987f527b22de203fc7eb006e1f9c043807f123e30a2043c003074a161c609407f80060234043957d073200dc1d28c25099201fa046c003010e55f41cc819f006e0e944a28c24810f00dc609407fa476104c87040358b42054c2b64021a4ce1cec93440138006247c32683ef0fa900462f481f8801b1f2404d4003823229dc01a8003022a1f4ca8f8793010e079c3b68c9522fe090c19c808d15bd000e00c801308be00340088c95251606749d380032af608544c882e500421f944e08bbe8043004c07c835300fe0dfa006c0352a3e0064009845f22fe085464a87d71322081416c8349001a18bc1ae836d066a008434687dd04be0f442f583ab020615b45368093108a02cc53e42158032004c22f88d4840b004c10a93a703ce000c2488c9500321f4c3b68205002208c4186809b2d4e0d540468243022a26441258bdd103e2f8c2c5831684970b941258267083a271458a4267a3560c8c8e5424b938a3072121c01304da021c6d5903d18ca04745b94231802612cc1d583e4840b000c1028012842b004c01a87d70fa6532c48c83d5040b123435042038492012a0f4ca3b006e26820e5d3db2c45072642b8266838b0d1ca28413989ee14ec7d29656823f01741b9854c81db0cdc17e409590fe0062041c03718190026b53834b0012020c01b824b048603b42e2811f014a02544e186f1056e11440e2411f86b611c47c440ed806e08c412182048013020c30a81c32d4e4dc432587d71386077435c88c9006e06e407685b32b62002464d826b1092387c0ff8e0c81db270c32587d726e21ae4966803701da0de401487d104860d3420140ed806e270c424811f06f204e419280d3070a2e42041c08301da0834122812f8c964dc421283f50fad03b604192cd006e4c149b8834b0eda09145918c7318ae277420e81a527e203b2041c037049a0854041812f042e07242c68c6a839300dc59180d3039206249d380ec83931904a0c89012712180401b892d03d216b462b81cb060a31ca097c037042a04bc5bf81c90b1a2de20e4c037025e2dfc32081eb042a034c1c18b54825f0854069824d006e080c0e4812f030a06246e2864d264e1e4c18741c98bf6181c6e2891f1b9104be1018215025e080c10a80d3006e11f46a3412f83d600dc097840b1b7504be0d1883f10864b449c4907d025e0722101c1a303d6085406986410c020cc41018ea5125a210c0979480866306243008215006e4c149d3878b1ade27ac6a2430f9116557c1188204842b085401b830f060a2bb210aca77151200dc3f58a9283bb0f640ee8255013208520eec7cf07b20774938833083bb4c840ee43ef8f220fbc3c98dc687df0f346398407083e1f7420883ee883f31cc60581eb0d1a28ec6e4841f0e4e1c343ed826b0e2a345c22a839d057d107e3d48d73035637243f0846d083e30f2203ca3b046e1f746e4841107de371c418840704d6173c32b8c0b1a9258ec0f595b6882308343938a3b1b9206ac6b993051b7a1e042c5826b057d0fbe6e485f50fbe11b43ee8a3b0f0209ac1f74407947608dc20787df0fba1cd423683ef9a9258c4b1d432987de0ca41968e10857f052c6e48c731b8635240828410848308dc61d40a9848202a215cc2bf080d02a64d282b901523c6a15cc2b9139d10861c082e0883f162c6de42cb8e2a0b2a20cc30105a20b9a20bc5e128a50fde836806b220909861e8826107d200aa18bd1f306124722021c04307ee0cb418b8fd4874b0e940c5441382d216a2208d4e728d90c7e18f856884bf10443f1825f065a18aa208c88d0b55103e3bf878f02fd003616c800d14450c9609c9049062a414a048c091118623d215bc2b7064a0c8418a90b0864b5ab486442b7ad563e220e2c1c521ea434c1908f98838b0adc19681c4856f43241928f8e8483269415b8240880f3d3c84f8f1a874f162c1d34115833a2ffc08c87e517f9027608a81ed0139045608a8ba2880b1f9460443ed984e00dc6e343eb8be62aaa1f1cdbd006e30721eeccc5006e2efa0a1c0d50c8e08249c984c902850ace41492e305650f3e0ca873b0edd0f16b5388eb02ba19921d8cc030aea30121bdc5830b2a36ba1a2c7e10fbe1c3411b431b868a0efc54492cd15da4eec18d434587e60efa18dc9610f5a1c1c07e93710eda2e0c47392d110da2b3c9829275158a2b64aab8a9a861f1eb438342f396960792028c0510761090e3ba8a8901ae300a120c2ab05823c5a11dd6bb2d4e057447941399ee63dd41848f708133026409c8321064e399209ec13d0465081e29781050aea503a090c715112d04264248037108903f607e810914f2046632580350fad04269d3808714cd03f6538803714cd03ae50083010d7a0d34ad840cf8cee0e1a000c001019e38641848e14819f0c541858ea681330c6c09c4035861e304401a4051918e0c2c19091d0806b0dec1798345006a01449da809900260064190831502121d048db4099806a0d1418782f30026090c1e2405185e6))) (q (ReplayFast.packedGroup 6 0xc60080af001e289432593710fae1ae438d8dad0d22024c3c0826b2b420f0c6b440b38eda21b46b440af800634fa049c003015d020e041800e811706240a140838006024c0418037259a331cae2870301664e9c0018cbd197e161c66184c926e255f43b692650116167466040b38006020c01b8093197a32fc1f58aab274e330c9b8887f0eda1c6ca82409b8c22167c46440938106000c3088037197e4b34663864b26e221fc9d38029119250843b6871b051233042b783eb155617e4297869128de30bc0c493bb166d020e04192cd1781020e00187e7177101fe0d282e880ef22a41c3404ba3f63cfc27b91f8808b000c03d816d02562de201ac655001d008628c80210eb600aa013c169009500860d6819303c5004e00195fd0b161644041400f801e004c30b93e8802704440094017ab621f7498682368027000c0078021004e004c6e486170726000c007802100263724a1f8dbb004e00646e08035247e0bb42aa951f0f12005a01ac0030aea1e746048c7103d619e46a340138042004c013c00304ba0054013825703d24f643c493a707c1004e0018045001e004c6018a5b0c7e4d5c3ce8617006a1ccc39a951f27b21e2468593e309e22c4c403844517722fa413a962f09364df454440358006004c03b8a5a80270114003801300fe000c00786170f3a4d5c3998735006a547c3c48d0b093613c413a844480ff004c03bc045001e1554a8f87891e66111201ac225001d004e00180070c8201143938021001e36f401a83d718e6162c00987d5051218b42fa89e91ae64c146c882bf0fe213943748b80808b000c01087e1287e56842368a5b1b7a0f346b9858b002631cc0d5820b051100863f28003080a011463881eb1b7628d4010800f1a8e01dc575807f1ae206ac24095911b82166c3c0879104d6514429983ac80ff000c0f58a350f525684197808d1b8101de0018281078609dc9828d70808b000c6dd8a3500421db420287ad001e49d41e093a7051217e43c88d4700ee09dc0f6807f035e259c38389db07220614a1a87e92af64a2c44f804480ff000c5bf82c925bd01de3fb849705964eba022c3b507e1008600184050f5a1f5432682890c761f4c00c87e5146a36ec0228b7f031200843838077049a03541328307046e1f7c2368183042e49d41e089bb0592069413b81ed0d95008600184050f5a1f5432682890fca01145bf81890032003c3e988070c7600846dd85f900fe31c412481eb0346351c2a88dc10b3654bc88380f50f665244107407f800610143d687d50c9a0a243f2804516fe062400c800f0fa6201c31d80211b7628d438d927507824df41648ceb034a37049708835107214bc3d888d31122151c06d82a1060e1c9c39b875f24e61b641be888f014658a416d40458006006400784050fa6201c3ea862d0c7619343f280211b7628d430c8045042e06bc03f8dc112ce000c2978a350faa18ec3e9871b080a1eb400c870701aa151c46888dd00ee0a8439394bf01fe351a03bc00300ed01fe001937d28021e8c3d3807703c9011600187e51b761f543168807080a1eb4007804500fe1394a9786e90e0e35c41e18d4680ff000c00c800f080a1f4c40387d50c7619343f280211b7628d46e08093013601fa049c003001e1f943e98dbb080a370400c88070faa18ec3268021146a1c9c049809b820a2f0a049c52f03d61c6c0494045800610140f58019001e1f4c40387d50c7619343f280211b7628d438d80f5008a3704297807f0e4e024ea5f88df11ca234c42985470426036c2368265068901fe29787d50c761f4c38d87e1054211b406d94770ca5011600184050fca28d43d688070fa6003c00c804528a20a842cd807780120bb2022c0030faa18b400784e50dd235c46dd864d0fa6157c6a3804507861c1a010c0031b761eb414485f90ade0e8c2ba8dc12a5e51449be80f518e200840228b7e804307ac83e884b1ebe4a940109604808b139430c872d10f256ac0cb9338804314ec0ff85d0801f00843f28003274e003c03f8a5b05120084b348211003236f46da80352bfa196440a87d311fe07fc38d88d3105100d600183ee80434e9c001804500fe003c6e48db30dc6180c6dd83a72afa371423a8021006a1c6c3a987d30eda216c47692a5258224fc27e85d50f7201dc2d495f524c901de0018a351b9201dc046c733010f1cd413d407780061f74ad09269241a16d416440358006008403f84751b8a55f40228dbb001e296c3238dc91b661b8c1d38a35003201dc2eb84e309c200d40ff81fd01b2036c068894b0a62021c150926c810f000c6e48db30c06174447786e3146e28cc51a87330e6a09ec3e9959b03ca49ac3b094150ee2063c1dc8178806b000c6d986e31b760e9c4ea81a110521db40c288d312521d7c6a3888f070a0dd2010c00300fe11d46e2957d008a003c52d8dbb074e36cc51a8dc90e4e1cec3f087dd0bd61e9c01089d503421db40c281890fa6201c5bf82a12b363f1c4f881df06aa4072010c0030e4e1f742f5873b00fe11d46e2957d001e296c6dd83a71b6628d400c81ff01b603544a582a115d614b4010803521fd01de03b81ff05650116001807f1b76003c52d86471b9236cc3718603074e370429784df274e371423a83ce801f000c03f800f1b6636ec0018c09123e371451a943f2a3e4f643c4871b0e1a) (q (ReplayFast.packedGroup 6 0x3c03f80e513da000c00f8037152a003c03f80e517ca00c42b785990126001c5d7847901f600f4a369677020100f6001800f0c961f543eb86b90eda034400f8037152a01fc0728be503d2212c42792a51042216c27483ed148620c4059403180fe03940078031007a550400380d8807b019c018800f05aa00f406cc003045e003a033c00301b2007c01b8be5152a0e34007861501a2163c75490cf046a2ebc07d90552a8603a4049806709920fb432482eb0b860744ac540e9803e00dc5f28a95071a00c406c86df01a2163c00790cf046a2ebc23c80e900e603ec82a95430c2a01fc07284e526ee54d2074c5011e860296052809281b3000c018801f006e2f9454a838d001e01fc07295410126165490790cf046a2ebc07d90552a86034403384c909f20fb43428f4280cf024c2ca9055026a4824a7282fe8063000c1da8083003e00dc5f28a95071a003c30a807f01ca03442c780d9046a2ebc23c80e90b323aa40189301241e075420491f305564602018c003001e007c01b807f01ca2f9454a838d076a03442c780d9046a2ebc07d808308f203a42cc90552a86481475484e50c2a00c4039953506a2192429e9339293a514429a80668063000c03f80e5001e007c01b8be5152a020c1c683b501a2163c06c8235175e11e407485990c2a03ec82a8ea9063a3d0c5f981d700620e8414540e98126091c13940d98106433c2cc8703048e434203fc01f006e2f9403f80d901d206d4068407f81a2000c00f803700fe2a545f280e92b262394429810280ff000c07c801f006e2f94074859f012601fc08681ab020103e600180ff01f21c9c00f803717ca03a423c810501a252fc47288532c562c6c3338a95020751ac99d810182964c145f940f9803e00dc5f2838f0e5e03a423c810501f203fe2ba80d081f3498c1fb921081d3007c01b8be50e5e003c00f8037175e03a407ac23926ba001a074c0e9003e00dc54a858317ca03fca5f80d081d3000c00f803717ca2a541c788e5110622e446f865101a214bc32593b9131649d458d814b08de2fcc1348415096210e421d93a7104a0fb200fc003003e2bb407c80e918e60f342cf800681d3000c07a80e51a921cbc00180f501ca35240828c0b03d603e42b7801f15da040406c859f01260434a2f80e8820307ac32094e7041e174c2eb89490cb103e600180f501ca007c5768d491816003c32588c90cca50842f08239012631cc26f81eb0af656da07ac003003e2bb4007859d01ea302c07c8c730cce2e0445a800318163524b03955701d103d60078003003e2bb407a80930b364ddc1f640f580060fb400180f5273e2e0207ac0030c0a040407c8c731a92302c08180d90c821fc407a41038006007c576859d26ed040608080930b0e0342080c00f0006007c04d8aec81f3000c00f8aed0bda0f3200fc01f01b203e42c680d081f303440018c0b003e0f3463981eb01b219046a480fb0d5a035427440f593d203a200fc0031816352400f80e512de034200fc0031a92302c00f8c7301a20a041e180e982964c146b9401f800603a4092801f1816001c06880d5252e000c00384e50b3218446a496790442087470d901328021ea46b9847b1336052a074c58f01a1007e00181251a92302c4ee83ed01d2039422180d10126007c0a1818503122e0400386151f5a31cc1e18d7281d303440018c0b12de3522072c003184600dc6e140d980061b1a068c00307c502a62398d1280ff072c376407184f64dc2003c007001d0116a3295b8800f000c04992cd24ea4dc49dd876d00fe4e9c01780071ae62e0460581a517060624477877711e20c6c2f687aa800f000c43f92cd0c961f449dd92750126001c11c85ed025e4fac7968425060e17742ef85e30d161cdc0fa86d90a6e18e40f98223008a023c02086e321c901160fa811300e20fa407280a90105001e001807f259a4eec9d3802f000e024c18d80d901a2000c1bd887f0e364b3432587d127764dc4218809328ae168c46486650bba17843fd87df0fba086c3938639008a14dc2538f471ec63d5c21b8f3881b3000c4bc8995126603ca068d37110fe1ae432580d1068609ac21287e10436005a068d37110fe1ae4065c2a10f0209aa059c26b0541001e003807f8fce01fa003c003012602cc18d80f917ea001c13b92cd047217b493a9371029653bc4ee8d8b1ac21db45b6802f027e3622059c0930166032c0e1800e8197000c092899b116d02ce0018bf5000e09dc966864b24ea4dc40a58d610eda4ee45b694b50eee1b8c4a394e080ff00dc0498035015e30a493a887f27762fcc38d8b1b00fe2a5411c85ed084a277460e8c230e4e04ac613407fa6e21db401b807f106a4a943c98c1d10b6309a049c003012606a4057d2cd001d024e3f3800301262ddc06880cb1686003a049c00301a2032c057800f180202cc6d889dd26ee36b411c859d01d2154404940b38006003c06c80031802003c05993710eda0404074811d01e9040600180d1019603e625a800e8167000c6c38003001e02cc1008db08167000c00780d900063004007864b01a2032c05787ad016603a423f81bd2166040465e845f00e61f4414a84208167000c600800f24ea02cc9b840d180060344634800f18024b340d4927526e24eec6b4876d16ee10740d293f1274e36c207ad3051ad103669668db481a3) (ReplayFast.packedGroup 6 0x31e04a86bd018d02e60b480b881af0b44381840d0b3e18449aa40c180420b0c0f3406b817a01ac0a4831900ae00840608215004901ae04a8dff00d60de2061c021003255e49b840c182d23c4202bc09511f21aecb4480d70182015c061805309a624dc0498089003e1b8c0d340c3817a01ac0619466804f009c80b40d78d76031ea55802081831aec26a806b018602f60ef802080af22841af8343068201ac06180ee8043008404a8057009e537c07880bd01821a5203dc5270125015e02b801880cf082c0c5857502f200dc610405da842024a02bc09506be017402b802102be04ba02ec025012a232430886132b35015eb5380218032008443f404b86660712010c07b04aa00849888021012601ec033809100ba035c27c80568043012c058802080cf012c01080670163167c00c4067809601ec010806702a60ada033c04b00ee019c32e801880cf01ec12a86bd00ce0224b44406780f6095435e80cf00d606e414240579dee0c2c79a404b81620a1c03d836100ae031c049804b00ce13dc06bd00706164742069c6bd019f0d7c37f40c78042030c035c64b0031015e058828700f60d84010816f04aa1af4000812503720c4c02a931125f6256414c82c709de222c0ad80672d1209f4986817d00ae031c1c283970e9201ac10980db201d031e7f191ad22fa47bc90089f706ce1fe416940b1804205bc03d8255000206e4012805526224bec20b860b0162222c0be823d018e1a5203dc021076e01ec38880210032167c049968908a21aec26e875900b9030ea10801880f71ac4388968880430254004822900420d3c12a40218012033c0108ea702663862010c6bd0012034cb44835f024608a40dc80190c964dc498681dd0f12030c03d88110df609c4483802104320742069c009069e08a2067cf3f1dee0e5406980d7022902e678890f309f243ba02ecf3f00ba47f2046c1710252002203bc16b07f20022006c00d114501ae1e5810080bb13e48fc40258a4a00940494003812605640a6816702c60e0416a83fb00060ecc37183470c52007c2b385df0725006e00d9037062601740b0815902ba1494049806b00ee13dc87e4077803640dc02e816102ba4402035c01b206e01740ac815d1e29017600d903700ba3bf40b18f9680bb01747eb92f303523f0a02ed00b00360c4c171837111ae3bf4035901f0a4a0172035c01b206e05a47cb405d8376024a00dc2fb03ca006c7bb81511f2d006e17d82f71fae0c04811900b0172006c7fc8437019e5a1200dc2fb00ba3f0c180902320160bdc7eb81b520164d941ff86870db20a3c812801b1ea20f44439843100ed017617b82fb1fae0c048118709201601ac0f28431086a049480a900303423ddc05c836500ba246c43888750312219440c810b020e15d4106901f011a059c1f38efd055209fa0d0c2fb03ca05340d78efc80d70bdc17d8fd70602408c38481a1123632740358f76836b405421a80cf2c9e45c4812910f1eed06be17d81a9a0060aa404141a190e622a41c3900a80d740540358f96831321cc45488770ffe1c24805871f070e1a9421b902707aa3fe2089c4f90125026612a809906f103f6272809281ef010486e4009844600243d482110352044c0f581e9001e4c14101937110fe06d423686b92b4207cc07b856f169609ac0c481f10bae56da004c00f04464b3400f8113042206a40f481bd001203f420e820326e21e4c236889512c10026111800f259a007c0de82110352044c0f581af0012068416680f6835f088c007821103d202341014009844606f400792cd003e044c10881a9001203dcb03884b254a06bc19e836b0eda06140cc89610c8a53ca0d7c223022608440d481bd001203dcb03884f11c607a400783c926e221fc3c882a1035e09ac10e4223801e4b3410b40178c1219242d78007040621fc79684d10436087c98680290482005a110c61101250876ac9818883e307c4ac881ae842f1f9c00f418f831e00dc5d4420390fe4dc435c834482db2c5401b816c8007000c10140098006002210ac00308310276001809c8427000c1d8421180060c6a084c003021104f6001813c8083000c020420f800608ca105c0030739046e001811a8317000c0c540c580060312079c00301e5081600188488403000c13141fd80063eca0fac0030f1907ce001822e83db000c4ca41e9800625720f3c00305cd079600183b483bf000c4e141d1800609120e6c0031419072e0018db68387000c6b541bd80062b3a0dac00315b106be0018ae48353000c54d41a180062aaa0cfc003180906760018d428337000c5bd418f800631b20c4c00315cd060e0018d6c82f3000c6e0416d80062de20a5c00316c9050e0018bf48283000c6c4413f8006285209ac003181104660018be8822b000c601411380062a22088c0031625040e0018d368203000c6a040ff8006351207cc0031a5d03de0018ac481d3000c5aa40e580062f6a06cc003174503460018c568167000c62640a180062c8a046c0030935022e2c4808a80ff243c16d808280a303dc27c805080f707ec00f406781ee3cfc3a48f5c807b0284049403180062fe401b8d8a803f000c00f803700622c6c007807f01ca2f940f4864b0faa00a40498007175e00f454a859d119202349b3403d871e04942ca8003041a11e407d82450656110c03d80928063)))) (q (q (ReplayFast.packedGroup 6 0x2f3c01280fb164900b60498037027a07ac0d5811d12c6066a013d2cd0512006c04993710eda21fc3258037004a009c0048c2b014205b40a29606804f024c38d86b90eda000401b8125018a07d42d18bcf01e6032a00dd2cd003e21fc32586110052508446480090ade006c1e1896f031d006e0008307041e03cc0f582cd063a0a8404180730e6e1b64366829505b9001e0078019006e006c0048007277600a41f9802502da25bc0cd4025834a00dc9b892cd0eda007c522802e803703d40074019803200dc007864b03865084014800912de060a00cc00f00320024003806b006e073410181c308da2a0200cc00700d6000401b81cd001e192c9b8887f038630ac15083070296154404381828027277400740058f4e17c2001c0492bd6193400286bf0b820ab400140058fa650c428988c500074ddc0074001819e003c00287110002000c012968908a21ae426e88bf0f624b3400f4005804a000c00080c10faa07ec3c4801e8003000c012800101820062000c0250006000406080991415000600080c108a21f5a000c003004a003c0008055061a1af4060834d0faa1e2400282710c220cfc01685268003000c012800f061a1af400082570026030413c92cd2d120d3498687d503ba001448382030fba086c2f7943503a1001600d8004804b004cb53401986760262009c0130182003ca1092cd0089004e0678027004a057c009804f032203041b14013804e00940ab801902be033c00185250126004c184804326423ce427a84fb1e6d010e00c800300260c2429280932642479c8f284f71e75004e29280930026010c02b8f42808713d427d8f40802714940098092804b033c001802501820262012c00f01360094067800308a2006c0484025801e033c001802701820594959865f003e17741bc81fa80370064049931108a20142009d20f1e8a13dc90540118182199400740058d7a1144b4480890121000e0ef80110006004c025800500850046060805901d60d7c02688d70006004c012805504e240dc041801101264d8c37380c3003605a4b5c401180b20094138903700aa235c007859f00221492012c0590d7a5a2407580c1261a013446b800f004a23e430880590d7a09e416880c10682235c29294cf012e167c9ae87d500ce0f64b1281d080cf086410d81f6804b09e4966801f05a2000c01280130126136406185a302d21b8c67840598006004c060800f078a405c0ef8169025d004695980d68007000c06093210fad000e06784510182033c001801903be004c008804b82d2009e097800e80230da40648347018201641bc4003868e0da40648abf0e223fec0f381df04b6059c0b182cf0146027c33080030022023a012c0c103be009c033804b02ce006405e871503f203ac0128328817b077c0258155004e0d1c060856d0bca031a025c1df004e019c0f38013018203440a8814d1ff6012c00c80cd26220b4405e832d220503461a385670ad21ccc2f281f880cf0d1c0a38161063d009e01380c100ce03ac026c04d06c5019e01381df02c2057400983fc804f077c0f3801300ce0b44013406783be019c2ce800e80cf077c0f38013202e0b3c03384e52742003a033c06701261b8c00f92b3001d030e00c8067017a0c5479c4067a49e407c18a91e68027030c04980130b2a0022009c0cf0186024c060806707b6004a033d6890e1e0d342b780670b0e15ec06885690aca0544a9540d1830e072a067c0c10fad031e1bc87d68187003c2b7942280cf15bc1a6806728a2004e04980130b0e062a060c64b001d00160ae8004817b406477d901f0a4a044a05cc599012502d611f800881631864049409585c2020c042c2b908021d341d48f2280d72e8401b80d080b7440c882873f219d016670d832703b1015e90484f9241d0096abc87d480432f7c01b819c80330094010823b0031009602b806b0162025402c805b017240ec09380b5017a021401290170d62030488b834d044e047c14c80da818302c402b80b922a601ac05e8085202e13dc0498095004a0084083844a810b02e405880bd00b201ac02d903b024e00240428020817302e405ec0c3012902e602c831100d602e415a91c481730164035805b0162073c09380090622015c8e886af1c2e008409c9017010b05a486d405b812a00847fd80590162077c0a890da80b3015c01080591eea016c9b6808480b7008402c8f7500ae016c042c02502aa077a02dc06b01623ea47df829f00b6025401080591eea3fec7e78057200e1abc70b8287201e1b241b382830392218a02cc02100b204940ef40598042002405c806b0162015c80380951c2e0084012900909ee1ac402c8e1903ce076c14c8fbf010a0a1c40191bd201d02e60b48f8e8163025402b8021017a02c407780248163025405c806b00ae401c067900b09f202c404940b9812a030403580210172031c1689037019e008402b806b0182025405c80c701a60b4481b80f1020f185c464801881e3035c00c40d385a2034a063c0570042009435e81df024a05548309065208252ac1a681ef15de413205cc06b012a1af406080570042049c00480c701e200940b480b9069a429c083837306ca4762083c127053633c205cc0210012015c05c802481e301ac0938009012a03c4067c0210d7a0b4405880ce81e3025401080ef85a2036e00c92b3067d) (q (ReplayFast.packedGroup 6 0xac72b803d001a019c06380810112186c030949c801b00248588f89016e00cc8518e570016095402381b90d620a640068045009200c401490cd011a433c29d805f014e00ec17790d52a521b3438687ad04a205fc14b81370ec217c401f81d320e900ee01d8009216202dc8648299001a21c443a88c11026132c07086ab03fe435c1ec9074807b00ac7c4800904aa002c358801d00c600a401e90ce80c700248588f89016e00cc8518e572192007414c800d0016019c04080d10d9a02c486a9075031a0bba01ec009216202dc0058299001a00c4866853b0076037c407880d11824c24265866b0d560bc486b83d529a900ae005801d0012095402381b90d6200cc14c839f00f2018ca9489690d9a1c34068808d010209440bf829700be012401e85f100ee06041e3802b013606fa031c03300f20e7c0318065054642bc3a490a880cb57b48744063801600740048255008e06e414c9577014200a406880810d9e1b44036806500c600ac94c92cd234901e603c8e528163002c0048255008e01b40e9949c80ef06e435886cd0e1a50540bf401d806601da004c033003a002403bcf0d1e120a8c7874009803a0a64005803312ea03b403b80b12146429c7c28321026605dc00490ad090a1cfc85740b1854a02b615490c6803b00cc00e8041214a007404bc041279a424a049c0bf26550106019804121460abc846404185460a74848401d8066010400e8e531cae01e61518e5a80830a64005804501a2019a00ec00b008e0a6435b8033008201b403c8fad03660f4ca4e8117003901e614c800b01da011c35b804100da018c098808d2aee002c14c80470d6e010403680630676020434386cf293a01940e980970f120f7a036c00b053202b4030949d01010106005829901da011c8008029011a04c4020817b00da4f42037c00701d101060058047053203b4014808d0262018c018833b20021adc03781b7030201041ef877d049e5a0a037c00b05325274145806d801601242f887bb0fa5010602080f7218e439c87090791f1a438c35381ff01c5018e0c981ad03c100e63d7800e80670a6400591c700161b4c14c932900ee00cc14c87c9019d00ce00586d3053200cc84890c7056a477c786403380161b4c14c803900c6477c019406380160a64b484039801600e435086b105321b4c040839f00c500e600586d305325a4401c8077011a034c0144063805a003a01cc03900020be414c800b0da648e48ef8293129a01b4037867d0cda37cc1588e508073002c00082f528ca1b4c14c91890b6600e2019c12d0181002e14c89cb012601e486890c705823c34019806301b61f2435e8f8906ee05dc8ee90b1016e011c86483e701620f541ec90c529aa41d4005880d01b902c686380bb075e007a03cc093053201e415e82bb1e2a018c8ba8747221501e614c809321ca01e403190e522ea1d0c87440938126071c87282a72149024e8688253218d00ce4e5829900c6011c0538089016200cc07380d707360e24181809301ca040406a8e0e81cf272c023829900c6029c04480b11cae024e8ee81b3012500ce1bb80330019036e06b90d1218e0b0478682ab2146018c14c9175089d035e14c80d70e9e035c87282bb05463c54855806305261b6439f910a81af439c15e910881a7282c358808081a3184c00740cd801e0334966801f0fce050a066c00717b200dc08140cb80ba4b9c02c4089824a0222064c125131d029e09280a6818f049433440c5824a0792061c12503a100260ba8008818305cc004403d807a002205ec59d001102ae0af8008814705a400440a1829e002204fc2390011026e08780088133039c004409784b60982049c2c50811003600682b681230004183408f80020992044c4ef015501ae27784d480cf13bc381405d8a52024a02cc5230125015e288809280ab144c04940518a16024a026c5050125012e37b80928093143404940458a3e024a018c517012500a628e8092804f143c049401b80020a843eb4007801e001c3d492cd00620004325937110fe1c6c13283070fba012c0d98615273e2324144801b0052572404987d10b66012200dc64b009630ac003869b00620114013818f0212006a025c0070f521f74000887f060e099438d93710eda192c9668031008a009c01b820101261f445a58793051201240c781cb0336216c95b9556809309ac12d80f3259a007c371876d0b0e01245e7800880931cd42ce83bd2452493c21b91e6806301140138007006e0004982869b10fe00c409f81fd0e6a0bca022d275000d010e9dd800e804f009c007402f8df2024a016c0930b3e0022013d2cd003e009c2a58007006e192c016808310fe49d438d872f0aea0e2c372875f124e2374a92944900ba0812016c64b00024b34013854b000e1cbc982887f0d3649d438d830703fa1cdc93986d9005a0a24095829501265a8c100402da73e4ddc4ee81d102ca05a416f40278a96001c01b80f30c964c1410192750282083c082801b02da08040d18fff0125006e00387a90fba21fc55e86d726e21db493a930502364b3400f864b03661854a77939f185617c44648ab5051200242b78e2b0bf20e4409d40198e3621fa003c007001e00649b88793259a007c43f871b26e21db432582890036024c3e886e3004e53bc212866527d61c9c2b7846d005a16742af80092066) (ReplayFast.packedGroup 5 0xce47c800300aa015c04a40158006003c016805700aa23e400a8083018a021200ac00f0006015c02a802711f20052018c0271e59005616e80150bde06cc0d880750fb900560f180530f825a84af54003801e23e401b8003002a00cc50586a1017a0264a0f80ab0061005647c803700061aec048898500d60054029935f081e002411b87dd0db201fa01bc87f0d7602444c2806b002a014c9af840f13ba028c0648735075900ce50586a1009e024a018c07f282e113a004d2cd0011001e00381ec805f001c0cf4029800e04d2012c0070231008e00384568043001c088401d800e039200cc00701b1004e01782dc801349cc68240078002004c00780190442008400480b9015e55ec00380510039001e0108083006602bc00f86e5001e00a41cf801300320884003803723ea3aac20d8a4101f1002600792cd0052003c00c822100660084041839f0012004c01181d703aa007c37280310b1e0092018cea9241e527414540238026003c00c8221003a00840078019044203f402e80590d6a008c96686fc8047003c00c822101fa017436694848043004c01480330042003c00c8221014a0a541ac80950da6012c011803902fe0eec01d8031003900ee0cb8767045500e60098033001e00641108121003a03f4af140238032004c052800f044202e400ec0290046001c01b80b30202007425286a928b100ce0128023000e00dc059800f0032088401980b9119100ce1be80290152007200cc029001e00643248609004600cc0cc80c30cc500ce2e48019806e008c00c80070165006605780290032020c012807d051100660038037020200a42c480d503d6003c003803701fe08240c283750eda00644ea4013806600a4011800f0382030c01280390116004c9578288802700a401181c10186004a01cc00f044200a401181c101863cb2015d305019900a60078029016a00ac019c03700dd00c611080fd019500ae0078029016a008c0038037274e02cc00792cd05124dc43b68b8311ce4b44a5b846d105e080a014c00f002202f400e800f000e00dc01494ef01d100a60078011005a009495785c713ba0a22012c0370015008e011800f259a0fcc1444023a4ea001c01b802301f216dc012800e804700dc021806e8043008c00a932b037100760038020801b2af41168f6080170404003811480130024019800b054a0aec852400b801200cc05690a280130024005801d001a1a84015802912d20d5a014c00b0012003435086b7053200a401c93388057003401990ad21a60a8c873402980b619cc86a87552219003614c800d0f92010401980972149003600586b1003a002414c8255008e))) (q (ReplayFast.packedGroup 3 0x7c9dd80010c9621fc10193710036005c010809108da1c9c011801d0006027c13d92730e6a1b5c017819500d2088403980128007002c43f808f00024b3400f8f2d0022088400186e300125602013c00f0016001c43f808f012208dc1d69371004a00640d5801d040e021c0174015817200ba009c05d000601ea005c22300150036218809c800b007400c810d005d000e007887f001a0054001800f005a02e4026802700262af400286d51e5a1f7c10f80c2802700cc001800f005a031402a88f90062196c00d8259000e004c10b4031800600c4007400d8c5a1f5c2f38003001e00b401980c50172015447c800d0fb9) (q (ReplayFast.packedGroup 1 0x1c93a80050055001e3998735006a00a400380708007002c00087a9001e00ac93a8221001a0064464801d065e0052000c00b000e0094013800f259a) (ReplayFast.packedGroup 0 0x22300021ea43ee80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39858 : (runProg 6 (evenMask 217) (s39858,get4 s39858 0) p39858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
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
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 51] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h90 h92 h94 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R Z6995 u92 92),(R u1 Z3 1)⟩,⟨(R Z692 u16 16),(R Z4400 u87 87),(R Z7657 u94 94),(R Z692 u16 16)⟩,⟨Z1398,(R Z5148 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2249 43),Z5998,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z162,Z3540,(R Z7218 u94 94),Z162⟩,⟨Z958,(R Z4753 u78 78),Z958,Z958⟩,⟨Z1589,(R Z5289 u102 102),Z1589,Z1589⟩,⟨(R u113 Z2509 113),Z6378,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z314,Z3760,(R Z7383 u16 16),Z314⟩,⟨Z1093,Z4884,Z1093,Z1093⟩,⟨Z1862,Z5458,Z1862,Z1862⟩,⟨Z2678,(R Z6739 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z446 65),Z4103,Z7506,(R u65 Z446 65)⟩,⟨Z1203,Z5018,Z1203,Z1203⟩,⟨Z2058,Z5693,Z2058,Z2058⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z6908 u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,Z7023,(R u65 Z28 65)⟩,⟨Z758,Z4542,Z7705,Z758⟩,⟨Z1431,(R Z5173 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z6110,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z185,Z3589,(R Z7307 u16 16),Z185⟩,⟨Z993,Z4781,Z993,Z993⟩,⟨Z1627,(R Z5330 u87 87),Z1627,Z1627⟩,⟨(R u49 Z2525 49),Z6442,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3817,Z7412,(R Z351 u87 87)⟩,⟨Z1109,(R Z4923 u87 87),Z1109,Z1109⟩,⟨Z1884,Z5488,Z1884,Z1884⟩,⟨(R u126 Z2769 126),Z6787,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4178 u78 78),Z7540,(R u43 Z516 43)⟩,⟨(R u56 Z1221 56),(R Z5061 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R (R Z2096 u102 102) u120 120),Z5732,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u107 Z3035 107),Z6933,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R Z7086 u94 94),(R u1 Z45 1)⟩,⟨Z822,Z4596,(R Z7770 u94 94),Z822⟩,⟨Z1487,(R Z5214 u102 102),Z1487,Z1487⟩,⟨(R u45 Z2333 45),(R Z6198 u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R Z7328 u16 16),(R u65 Z227 65)⟩,⟨Z1009,Z4808,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5375,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6542 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3860,Z7436,(R Z379 u16 16)⟩,⟨Z1137,(R Z4952 u87 87),Z1137,Z1137⟩,⟨Z1964,(R (R Z5543 u87 87) u102 102),Z1964,Z1964⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6822,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z565,Z4266,Z7583,Z565⟩,⟨(R Z1279 u26 26),(R Z5085 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2195,Z5769,Z2195,Z2195⟩,⟨(R (R Z3100 u92 92) u128 128),Z6953,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7138 u94 94),(R u65 Z116 65)⟩,⟨(R Z904 u26 26),Z4698,Z7804,(R Z904 u26 26)⟩,⟨Z1533,Z5261,Z1533,Z1533⟩,⟨(R Z2483 u111 111),Z6294,(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z272,Z3683,(R (R Z7355 u16 16) u92 92),Z272⟩,⟨(R Z1041 u92 92),Z4856,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 Z1792 43),(R Z5424 u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2640 56),Z6634,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z395,Z4026,Z7463,Z395⟩,⟨Z1158,(R Z4976 u87 87),Z1158,Z1158⟩,⟨Z2038,Z5653,Z2038,Z2038⟩,⟨Z2893,Z6863,Z2893,Z2893⟩⟩,⟨⟨(R Z614 u92 92),Z4331,Z7608,(R Z614 u92 92)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z5109 u78 78) u87 87),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2229 107),(R Z5823 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z6972 u92 92),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R Z7003 u94 94),(R u1 Z9 1)⟩,⟨Z696,Z4470,Z7667,Z696⟩,⟨(R Z1407 u92 92),(R Z5152 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2269 107),Z6014,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z166,Z3550,(R Z7261 u94 94),Z166⟩,⟨Z970,(R Z4758 u78 78),Z970,Z970⟩,⟨Z1601,Z5300,Z1601,Z1601⟩,⟨(R u113 Z2513 113),Z6394,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z322,Z3764,(R Z7388 u16 16),Z322⟩,⟨Z1097,Z4895,Z1097,Z1097⟩,⟨Z1869,(R Z5465 u102 102),Z1869,Z1869⟩,⟨(R u49 Z2688 49),(R Z6765 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z472,(R Z4128 u78 78),Z7516,Z472⟩,⟨Z1207,(R Z5030 u102 102),Z1207,Z1207⟩,⟨Z2062,(R Z5709 u102 102),Z2062,Z2062⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z6920 u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R Z7053 u16 16),(R u65 Z32 65)⟩,⟨(R Z773 u111 111),(R Z4558 u102 102),Z7718,(R Z773 u111 111)⟩,⟨(R Z1435 u26 26),(R Z5184 u78 78),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2311 45),(R Z6130 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z189,Z3602,(R Z7314 u16 16),Z189⟩,⟨Z997,Z4788,Z997,Z997⟩,⟨Z1636,Z5352,Z1636,Z1636⟩,⟨(R u49 Z2529 49),Z6470,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z356,Z3827,Z7417,Z356⟩,⟨Z1113,Z4931,Z1113,Z1113⟩,⟨Z1888,Z5496,Z1888,Z1888⟩,⟨(R u56 Z2790 56),(R Z6796 u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u43 Z530 43),Z4196,Z7567,(R u43 Z530 43)⟩,⟨Z1241,(R Z5066 u78 78),Z1241,Z1241⟩,⟨(R (R Z2101 u102 102) u120 120),Z5740,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z6937 u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,Z7095,(R u65 Z65 65)⟩,⟨(R Z826 u78 78),(R Z4626 u102 102),(R Z7776 u94 94),(R Z826 u78 78)⟩,⟨Z1503,(R Z5223 u87 87),Z1503,Z1503⟩,⟨(R u109 Z2356 109),Z6214,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3652,(R (R Z7334 u16 16) u94 94),(R u65 Z237 65)⟩,⟨Z1021,(R Z4820 u87 87),Z1021,Z1021⟩,⟨Z1742,Z5387,Z1742,Z1742⟩,⟨(R u49 Z2588 49),(R Z6562 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z383,Z3866,(R Z7445 u92 92),Z383⟩,⟨(R Z1145 u94 94),(R Z4958 u102 102),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1969,(R Z5548 u87 87),Z1969,Z1969⟩,⟨(R u56 Z2850 56),(R (R Z6839 u92 92) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z587 u16 16),Z4276,(R Z7591 u92 92),(R Z587 u16 16)⟩,⟨(R u90 Z1287 90),(R Z5092 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2204,Z5780,Z2204,Z2204⟩,⟨(R (R Z3104 u92 92) u128 128),Z6959,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R Z7142 u94 94),(R u65 Z126 65)⟩,⟨(R Z908 u26 26),Z4734,Z7820,(R Z908 u26 26)⟩,⟨(R (R Z1544 u26 26) u62 62),Z5268,(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u49 Z2490 49),(R Z6310 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3708,(R (R Z7359 u16 16) u92 92),(R Z294 u78 78)⟩,⟨Z1057,Z4862,Z1057,Z1057⟩,⟨(R u107 Z1819 107),Z5443,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z6682,Z2648,Z2648⟩⟩,⟨⟨Z399,Z4038,Z7479,Z399⟩,⟨Z1162,Z4997,Z1162,Z1162⟩,⟨(R Z2046 u111 111),Z5663,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2934 113),Z6872,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,Z4346,Z7619,Z618⟩,⟨Z1361,(R Z5128 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2234 107),Z5840,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3283 64),Z6977,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R Z7007 u94 94),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),Z4496,Z7675,(R Z747 u16 16)⟩,⟨(R Z1411 u92 92),(R Z5159 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2273 107),Z6042,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z174,Z3572,(R Z7295 u16 16),Z174⟩,⟨(R Z984 u87 87),(R Z4762 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u127 Z1608 127),Z5316,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2517 113),(R Z6414 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z330,Z3773,Z7399,Z330⟩,⟨Z1101,(R Z4909 u78 78),Z1101,Z1101⟩,⟨Z1875,Z5470,Z1875,Z1875⟩,⟨(R u113 Z2714 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4144 u78 78),(R Z7523 u92 92),(R Z485 u26 26)⟩,⟨(R u56 Z1211 56),Z5037,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2066 56),Z5714,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z6924 u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,(R Z7062 u16 16),(R u1 Z37 1)⟩,⟨Z808,Z4568,(R (R Z7735 u92 92) u94 94),Z808⟩,⟨Z1466,Z5199,Z1466,Z1466⟩,⟨(R u109 Z2317 109),Z6150,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z193,Z3614,(R Z7320 u16 16),Z193⟩,⟨Z1001,Z4794,Z1001,Z1001⟩,⟨(R Z1646 u16 16),Z5360,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2549 113),(R Z6498 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z363,Z3842,(R Z7424 u92 92),Z363⟩,⟨Z1122,(R Z4938 u87 87),Z1122,Z1122⟩,⟨(R u45 Z1898 45),(R Z5526 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2813 u63 63),Z6806,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u107 Z547 107),Z4234,Z7572,(R u107 Z547 107)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5073 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5755,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z3063 64),Z6941,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R Z7108 u92 92),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4640 u102 102),(R Z7783 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z5230 u87 87),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z256,Z3671,(R Z7338 u16 16),Z256⟩,⟨Z1028,(R Z4841 u102 102),Z1028,Z1028⟩,⟨Z1771,Z5403,Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R Z6582 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z387,Z3888,(R Z7453 u94 94),Z387⟩,⟨Z1150,Z4963,Z1150,Z1150⟩,⟨Z2018,(R (R Z5560 u87 87) u102 102),Z2018,Z2018⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6846 u92 92),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z592,Z4302,(R Z7598 u94 94),Z592⟩,⟨Z1306,(R Z5096 u78 78),Z1306,Z1306⟩,⟨(R u43 Z2213 43),Z5796,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z6963,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3521,Z7167,Z139⟩,⟨(R u90 Z923 90),Z4741,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1574,Z5272,Z1574,Z1574⟩,⟨(R u49 Z2495 49),Z6330,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3716,(R (R Z7364 u16 16) u94 94),(R (R Z298 u78 78) u102 102)⟩,⟨Z1067,Z4869,Z1067,Z1067⟩,⟨Z1841,Z5447,Z1841,Z1841⟩,⟨Z2664,Z6718,Z2664,Z2664⟩⟩,⟨⟨Z403,Z4060,Z7494,Z403⟩,⟨Z1166,Z5006,Z1166,Z1166⟩,⟨Z2050,Z5667,Z2050,Z2050⟩,⟨Z2960,Z6888,Z2960,Z2960⟩⟩,⟨⟨(R u45 Z634 45),Z4358,(R Z7645 u92 92),(R u45 Z634 45)⟩,⟨Z1371,(R Z5133 u78 78),Z1371,Z1371⟩,⟨(R (R u107 Z2241 107) u111 111),Z5962,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3318,(R Z6982 u92 92),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,Z7016,(R u65 Z24 65)⟩,⟨Z752,Z4530,(R Z7697 u94 94),Z752⟩,⟨Z1421,(R (R Z5166 u78 78) u102 102),Z1421,Z1421⟩,⟨(R u107 Z2277 107),(R Z6066 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z178,Z3582,(R Z7301 u16 16),Z178⟩,⟨Z989,Z4772,Z989,Z989⟩,⟨(R u127 Z1617 127),Z5321,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2521 113),Z6429,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3799,Z7403,(R Z347 u87 87)⟩,⟨Z1105,(R Z4916 u78 78),Z1105,Z1105⟩,⟨Z1880,(R Z5481 u102 102),Z1880,Z1880⟩,⟨(R Z2731 u125 125),Z6781,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4158 u78 78) u102 102),(R Z7533 u94 94),(R u90 Z501 90)⟩,⟨(R u56 Z1217 56),Z5048,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2080,(R Z5725 u102 102),Z2080,Z2080⟩,⟨(R Z3021 u63 63),(R Z6928 u16 16),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3436,Z7070,(R u1 Z41 1)⟩,⟨Z812,Z4572,(R Z7742 u92 92),Z812⟩,⟨Z1474,Z5205,Z1474,Z1474⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6182,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z206 1),Z3619,(R Z7324 u16 16),(R u1 Z206 1)⟩,⟨Z1005,Z4802,Z1005,Z1005⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5368,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2553 113),Z6518,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z372,Z3848,Z7429,Z372⟩,⟨Z1128,Z4943,Z1128,Z1128⟩,⟨Z1955,(R Z5536 u87 87),Z1955,Z1955⟩,⟨(R u56 Z2841 56),Z6812,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4243,Z7576,(R u107 Z556 107)⟩,⟨Z1254,(R Z5078 u78 78),Z1254,Z1254⟩,⟨Z2175,(R Z5762 u102 102),Z2175,Z2175⟩,⟨Z3076,Z6946,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z7114,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4676,(R Z7789 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1518 u125 125),Z5252,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R Z2457 u16 16),(R Z6250 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z265,Z3677,(R (R Z7343 u16 16) u92 92),Z265⟩,⟨(R Z1037 u92 92),Z4849,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1780 u102 102),(R Z5420 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2614 113),Z6602,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z391,Z3990,(R Z7457 u94 94),Z391⟩,⟨Z1154,(R (R Z4971 u87 87) u102 102),Z1154,Z1154⟩,⟨Z2026,(R Z5569 u87 87),Z2026,Z2026⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6851 u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z604,Z4324,(R Z7602 u94 94),Z604⟩,⟨(R u90 Z1353 90),(R (R Z5104 u78 78) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2224 43),Z5808,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),Z6967,(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z158,Z3527,(R (R Z7178 u16 16) u92 92),Z158⟩,⟨Z932,Z4746,Z932,Z932⟩,⟨Z1580,Z5282,Z1580,Z1580⟩,⟨(R u49 Z2505 49),Z6358,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z306,Z3735,(R (R Z7368 u16 16) u94 94),Z306⟩,⟨Z1088,(R Z4877 u102 102),Z1088,Z1088⟩,⟨Z1853,Z5454,Z1853,Z1853⟩,⟨Z2674,Z6724,Z2674,Z2674⟩⟩,⟨⟨Z429,Z4082,Z7501,Z429⟩,⟨Z1172,(R Z5013 u102 102),Z1172,Z1172⟩,⟨Z2054,(R Z5682 u102 102),Z2054,Z2054⟩,⟨(R (R Z2972 u26 26) u62 62),Z6898,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4382 u87 87),(R Z7653 u94 94),(R u109 Z664 109)⟩,⟨Z1384,(R Z5141 u78 78),Z1384,Z1384⟩,⟨(R u43 Z2245 43),Z5978,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3322,Z6987,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z6996 u92 92),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),(R Z4402 u87 87),(R Z7658 u94 94),(R Z693 u16 16)⟩,⟨Z1399,(R (R Z5149 u78 78) u102 102),Z1399,Z1399⟩,⟨(R u43 Z2250 43),Z6002,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z163,Z3543,Z7219,Z163⟩,⟨Z959,(R (R Z4754 u78 78) u87 87),Z959,Z959⟩,⟨(R Z1594 u63 63),Z5292,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2510 113),Z6382,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z319,Z3761,(R Z7384 u16 16),Z319⟩,⟨(R Z1094 u87 87),Z4886,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1863,Z5459,Z1863,Z1863⟩,⟨(R Z2679 u120 120),Z6742,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z455,Z4104,Z7507,Z455⟩,⟨Z1204,Z5023,Z1204,Z1204⟩,⟨(R u56 Z2059 56),Z5695,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u90 Z2982 90),(R Z6917 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,Z7027,(R u65 Z29 65)⟩,⟨Z764,Z4544,Z7706,Z764⟩,⟨Z1432,(R Z5175 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2301 45),Z6114,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z186,Z3598,(R Z7308 u16 16),Z186⟩,⟨Z994,Z4784,Z994,Z994⟩,⟨(R u64 Z1629 64),(R Z5331 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2526 49),Z6450,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3823,(R Z7413 u92 92),(R Z352 u87 87)⟩,⟨Z1110,Z4927,Z1110,Z1110⟩,⟨Z1885,Z5489,Z1885,Z1885⟩,⟨(R u126 Z2778 126),Z6788,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4180 u78 78),Z7547,(R u43 Z519 43)⟩,⟨Z1222,(R Z5063 u78 78),Z1222,Z1222⟩,⟨(R (R Z2098 u102 102) u120 120),Z5733,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z6934,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,Z7089,(R u65 Z62 65)⟩,⟨Z823,Z4604,(R Z7771 u94 94),Z823⟩,⟨Z1488,Z5216,Z1488,Z1488⟩,⟨(R u45 Z2334 45),Z6202,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3637,(R Z7330 u16 16),(R u65 Z231 65)⟩,⟨Z1016,Z4810,Z1016,Z1016⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5376,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6550 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z380,Z3861,Z7438,Z380⟩,⟨Z1140,Z4954,Z1140,Z1140⟩,⟨Z1965,(R Z5544 u87 87),Z1965,Z1965⟩,⟨(R u56 Z2847 56),Z6823,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z573,Z4268,Z7584,Z573⟩,⟨(R u90 Z1281 90),(R (R Z5088 u78 78) u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2201,Z5771,Z2201,Z2201⟩,⟨(R (R Z3101 u92 92) u128 128),Z6954,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R Z7139 u94 94),(R u65 Z117 65)⟩,⟨(R Z905 u26 26),Z4699,Z7805,(R Z905 u26 26)⟩,⟨(R Z1540 u26 26),Z5262,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R (R Z2484 u111 111) u128 128),Z6298,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z273,Z3684,(R (R Z7356 u16 16) u92 92),Z273⟩,⟨Z1042,Z4859,Z1042,Z1042⟩,⟨(R u43 Z1793 43),(R Z5425 u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u56 Z2645 56),Z6662,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z396,Z4028,Z7464,Z396⟩,⟨Z1159,Z4991,Z1159,Z1159⟩,⟨Z2041,Z5657,Z2041,Z2041⟩,⟨(R u49 Z2902 49),Z6869,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z615 u92 92),Z4332,Z7612,(R Z615 u92 92)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5110 u78 78) u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2230 107),(R Z5825 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z6973 u94 94),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R Z7004 u94 94),(R u1 Z12 1)⟩,⟨(R Z697 u16 16),Z4472,Z7668,(R Z697 u16 16)⟩,⟨(R Z1408 u92 92),(R Z5154 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2270 107),Z6018,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z167,Z3553,Z7273,Z167⟩,⟨Z971,(R Z4759 u78 78),Z971,Z971⟩,⟨(R u127 Z1602 127),Z5304,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2514 113),Z6402,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z323,Z3765,(R Z7389 u16 16),Z323⟩,⟨Z1098,(R Z4905 u78 78),Z1098,Z1098⟩,⟨Z1870,Z5466,Z1870,Z1870⟩,⟨(R u49 Z2694 49),(R Z6766 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z477,(R Z4130 u78 78),Z7517,Z477⟩,⟨(R u56 Z1208 56),(R Z5031 u102 102),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2063 56),Z5710,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u90 Z2987 90),(R Z6921 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,(R Z7056 u16 16),(R u65 Z34 65)⟩,⟨(R Z774 u111 111),(R Z4560 u102 102),Z7719,(R Z774 u111 111)⟩,⟨(R Z1436 u26 26),Z5193,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u45 Z2312 45),(R Z6134 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z190,Z3603,(R Z7315 u16 16),Z190⟩,⟨Z998,Z4789,Z998,Z998⟩,⟨(R u64 Z1638 64),Z5353,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2530 49),Z6474,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z357,Z3829,Z7418,Z357⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨Z1889,Z5500,Z1889,Z1889⟩,⟨(R u56 Z2793 56),(R Z6797 u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4200 u87 87),(R Z7568 u92 92),(R u43 Z531 43)⟩,⟨Z1244,(R Z5067 u78 78),Z1244,Z1244⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5744,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3045 107),Z6938,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R Z7097 u92 92),(R u65 Z66 65)⟩,⟨(R Z827 u78 78),(R Z4628 u102 102),(R Z7777 u94 94),(R Z827 u78 78)⟩,⟨Z1504,(R Z5224 u87 87),Z1504,Z1504⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6218,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3653,(R Z7335 u16 16),(R u65 Z239 65)⟩,⟨Z1022,(R Z4821 u87 87),Z1022,Z1022⟩,⟨Z1754,(R Z5391 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z6570 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z384,Z3868,(R Z7447 u92 92),Z384⟩,⟨(R Z1146 u94 94),Z4959,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1996,(R Z5553 u87 87),Z1996,Z1996⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6840 u92 92),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4292,(R Z7593 u92 92),(R Z588 u16 16)⟩,⟨(R u90 Z1290 90),(R Z5093 u78 78),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2205,(R Z5789 u102 102),Z2205,Z2205⟩,⟨(R u45 Z3124 45),Z6960,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,Z7146,(R u65 Z127 65)⟩,⟨(R u90 Z920 90),Z4735,Z7825,(R u90 Z920 90)⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5269 u102 102),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u49 Z2491 49),(R Z6314 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3710,(R (R Z7360 u16 16) u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨Z1063,Z4863,Z1063,Z1063⟩,⟨(R u107 Z1827 107),Z5444,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,(R Z6715 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z400,Z4040,Z7489,Z400⟩,⟨Z1163,Z4999,Z1163,Z1163⟩,⟨(R Z2047 u111 111),(R Z5664 u102 102),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2942 u125 125),(R Z6885 u16 16),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u45 Z622 45),Z4348,Z7623,(R u45 Z622 45)⟩,⟨Z1362,(R (R Z5130 u78 78) u102 102),Z1362,Z1362⟩,⟨(R u107 Z2238 107),Z5844,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6978,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7010,(R u65 Z21 65)⟩,⟨(R Z748 u16 16),Z4504,Z7679,(R Z748 u16 16)⟩,⟨Z1418,(R Z5160 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2274 107),Z6050,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z175,Z3575,(R (R Z7297 u16 16) u92 92),Z175⟩,⟨(R Z985 u87 87),(R Z4763 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1610,Z5317,Z1610,Z1610⟩,⟨(R u113 Z2518 113),Z6418,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z331,Z3774,Z7400,Z331⟩,⟨Z1102,(R Z4911 u78 78),Z1102,Z1102⟩,⟨Z1876,Z5475,Z1876,Z1876⟩,⟨(R u113 Z2719 113),(R Z6773 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4148 u78 78),(R Z7526 u92 92),(R u90 Z488 90)⟩,⟨(R u56 Z1214 56),Z5039,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2067,Z5719,Z2067,Z2067⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z6925 u16 16),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,(R Z7063 u16 16),(R u1 Z38 1)⟩,⟨Z809,Z4569,(R (R Z7736 u92 92) u94 94),Z809⟩,⟨Z1467,(R Z5200 u102 102),Z1467,Z1467⟩,⟨(R u109 Z2322 109),Z6158,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z194,Z3615,(R Z7321 u16 16),Z194⟩,⟨Z1002,Z4796,Z1002,Z1002⟩,⟨Z1659,Z5364,Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z6502,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z365,Z3843,(R Z7425 u94 94),Z365⟩,⟨Z1124,Z4940,Z1124,Z1124⟩,⟨(R u109 Z1930 109),(R Z5527 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u127 Z2827 127),(R Z6808 u92 92),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z548 107),Z4236,Z7573,(R u107 Z548 107)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5074 u78 78) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5756,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3065 64),Z6942,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R Z7109 u94 94),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4656,(R Z7784 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1515 u94 94) u125 125),(R Z5232 u87 87),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6238 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z261,Z3672,(R Z7339 u16 16),Z261⟩,⟨Z1031,Z4843,Z1031,Z1031⟩,⟨Z1772,Z5405,Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R Z6586 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z388,(R Z3980 u78 78),(R Z7454 u94 94),Z388⟩,⟨Z1151,(R Z4968 u87 87),Z1151,Z1151⟩,⟨Z2020,(R (R Z5561 u87 87) u102 102),Z2020,Z2020⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z6848 u94 94),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z593,Z4304,(R Z7599 u94 94),Z593⟩,⟨(R u90 Z1341 90),(R Z5097 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2214 43),Z5797,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),Z6964,(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3522,(R Z7175 u16 16),Z141⟩,⟨(R u90 Z924 90),(R Z4743 u102 102),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1575,Z5274,Z1575,Z1575⟩,⟨(R u49 Z2496 49),Z6334,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3719,(R (R Z7365 u16 16) u94 94),(R (R Z299 u78 78) u102 102)⟩,⟨Z1068,Z4870,Z1068,Z1068⟩,⟨Z1847,Z5448,Z1847,Z1847⟩,⟨Z2668,Z6719,Z2668,Z2668⟩⟩,⟨⟨Z404,Z4062,Z7495,Z404⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨Z2051,Z5669,Z2051,Z2051⟩,⟨(R (R Z2968 u26 26) u62 62),Z6889,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u109 Z657 109),Z4360,(R Z7646 u92 92),(R u109 Z657 109)⟩,⟨Z1381,(R Z5135 u78 78),Z1381,Z1381⟩,⟨Z2242,(R Z5966 u16 16),Z2242,Z2242⟩,⟨Z3319,(R Z6983 u94 94),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,Z7017,(R u65 Z25 65)⟩,⟨Z753,Z4532,(R Z7699 u94 94),Z753⟩,⟨Z1422,(R (R Z5167 u78 78) u102 102),Z1422,Z1422⟩,⟨(R u107 Z2278 107),Z6078,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z179,Z3583,(R Z7302 u16 16),Z179⟩,⟨Z990,Z4774,Z990,Z990⟩,⟨(R Z1619 u87 87),Z5322,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2522,Z6430,Z2522,Z2522⟩⟩,⟨⟨Z348,Z3800,Z7406,Z348⟩,⟨Z1106,(R Z4918 u78 78),Z1106,Z1106⟩,⟨Z1881,(R Z5482 u102 102),Z1881,Z1881⟩,⟨Z2734,(R Z6783 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u90 Z505 90),(R Z4166 u78 78),(R Z7534 u94 94),(R u90 Z505 90)⟩,⟨Z1218,(R Z5057 u78 78),Z1218,Z1218⟩,⟨Z2082,(R Z5726 u102 102),Z2082,Z2082⟩,⟨(R u107 Z3028 107),(R Z6929 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R Z7073 u94 94),(R u1 Z42 1)⟩,⟨Z813,Z4578,(R Z7748 u92 92),Z813⟩,⟨Z1475,(R Z5208 u87 87),Z1475,Z1475⟩,⟨Z2329,Z6186,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R Z7325 u16 16),(R u65 Z221 65)⟩,⟨Z1006,Z4803,Z1006,Z1006⟩,⟨(R (R Z1675 u94 94) u128 128),Z5370,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2554 113),Z6522,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3854,Z7430,(R Z374 u16 16)⟩,⟨Z1131,Z4946,Z1131,Z1131⟩,⟨Z1956,(R Z5537 u87 87),Z1956,Z1956⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6813,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4244,(R Z7579 u94 94),(R u107 Z557 107)⟩,⟨(R Z1275 u26 26),(R Z5079 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2176,(R Z5763 u102 102),Z2176,Z2176⟩,⟨Z3080,Z6947,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z7122,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4682,(R Z7791 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1521,Z5253,Z1521,Z1521⟩,⟨Z2476,(R (R Z6254 u16 16) u92 92),Z2476,Z2476⟩⟩,⟨⟨Z267,Z3679,(R (R Z7344 u16 16) u94 94),Z267⟩,⟨Z1038,(R Z4851 u102 102),Z1038,Z1038⟩,⟨Z1781,(R Z5421 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z6610,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z392,Z3992,(R Z7458 u94 94),Z392⟩,⟨Z1155,(R Z4972 u87 87),Z1155,Z1155⟩,⟨Z2028,(R Z5572 u87 87),Z2028,Z2028⟩,⟨(R u56 Z2859 56),(R Z6852 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z609,Z4326,(R Z7603 u94 94),Z609⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R Z5105 u78 78) u87 87),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u43 Z2225 43),(R Z5817 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 Z3255 127),Z6968,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z159,Z3531,(R (R Z7179 u16 16) u94 94),Z159⟩,⟨Z936,Z4748,Z936,Z936⟩,⟨Z1583,(R Z5285 u102 102),Z1583,Z1583⟩,⟨(R u113 Z2506 113),(R Z6362 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z3756,(R Z7377 u16 16),Z308⟩,⟨(R Z1089 u87 87),(R Z4878 u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1856,Z5455,Z1856,Z1856⟩,⟨(R Z2675 u120 120),Z6725,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R Z7502 u92 92),(R u65 Z434 65)⟩,⟨Z1173,Z5014,Z1173,Z1173⟩,⟨(R u56 Z2055 56),(R Z5684 u102 102),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z2973 126),(R Z6901 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4384 u87 87),(R Z7654 u94 94),(R Z665 u78 78)⟩,⟨Z1385,(R Z5142 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2246 43),Z5986,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3325,Z6988,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7001 u94 94),(R u1 Z5 1)⟩,⟨(R Z694 u16 16),(R Z4404 u87 87),Z7661,(R Z694 u16 16)⟩,⟨Z1400,(R Z5150 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2251 43),Z6006,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z164,Z3545,(R Z7229 u94 94),Z164⟩,⟨Z960,(R Z4756 u78 78),Z960,Z960⟩,⟨(R Z1595 u63 63),Z5295,(R Z1595 u63 63),(R Z1595 u63 63)⟩,⟨(R u113 Z2511 113),Z6386,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z320,Z3762,(R Z7385 u16 16),Z320⟩,⟨Z1095,Z4889,Z1095,Z1095⟩,⟨Z1864,Z5461,Z1864,Z1864⟩,⟨(R Z2680 u120 120),Z6758,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z459,Z4110,Z7508,Z459⟩,⟨(R u56 Z1205 56),Z5024,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2060,Z5699,Z2060,Z2060⟩,⟨(R u126 Z2983 126),(R Z6918 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3410,Z7028,(R u65 Z30 65)⟩,⟨Z767,Z4554,Z7707,Z767⟩,⟨Z1433,(R Z5178 u78 78),Z1433,Z1433⟩,⟨(R u45 Z2309 45),Z6118,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z187,Z3599,(R (R Z7310 u16 16) u92 92),Z187⟩,⟨Z995,(R Z4785 u87 87),Z995,Z995⟩,⟨Z1630,(R Z5335 u87 87),Z1630,Z1630⟩,⟨(R u49 Z2527 49),(R Z6454 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z353,Z3825,(R Z7414 u94 94),Z353⟩,⟨Z1111,(R Z4929 u102 102),Z1111,Z1111⟩,⟨Z1886,Z5491,Z1886,Z1886⟩,⟨(R (R Z2783 u102 102) u120 120),Z6789,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4192,Z7553,(R u43 Z522 43)⟩,⟨Z1238,(R Z5064 u78 78),Z1238,Z1238⟩,⟨(R (R Z2099 u102 102) u120 120),Z5735,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u107 Z3041 107),Z6935,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,Z7090,(R u65 Z63 65)⟩,⟨(R Z824 u78 78),Z4612,(R Z7772 u94 94),(R Z824 u78 78)⟩,⟨Z1489,Z5217,Z1489,Z1489⟩,⟨(R u45 Z2336 45),Z6206,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R Z7332 u16 16),(R u65 Z232 65)⟩,⟨Z1018,(R Z4816 u87 87),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5377,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R Z6554 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z381,Z3863,Z7440,Z381⟩,⟨(R Z1142 u94 94),Z4956,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1966,(R Z5545 u87 87),Z1966,Z1966⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6824,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z579,Z4270,(R (R Z7588 u92 92) u94 94),Z579⟩,⟨(R u90 Z1283 90),(R Z5090 u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2202,Z5774,Z2202,Z2202⟩,⟨(R Z3102 u92 92),Z6955,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R Z7140 u94 94),(R u65 Z118 65)⟩,⟨Z906,Z4700,Z7818,Z906⟩,⟨(R (R Z1541 u26 26) u62 62),Z5263,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R (R Z2485 u111 111) u128 128),Z6302,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z276,Z3688,(R (R Z7357 u16 16) u92 92),Z276⟩,⟨Z1044,(R Z4860 u102 102),Z1044,Z1044⟩,⟨(R u107 Z1815 107),(R Z5426 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2646 56),Z6674,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z397,Z4030,Z7474,Z397⟩,⟨Z1160,Z4992,Z1160,Z1160⟩,⟨(R Z2043 u111 111),Z5658,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u49 Z2904 49),Z6870,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4338 u102 102),Z7613,(R Z616 u92 92)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R Z5112 u78 78) u87 87),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2232 107),(R Z5829 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6975,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R Z7005 u94 94),(R u1 Z18 1)⟩,⟨Z724,Z4474,Z7670,Z724⟩,⟨(R Z1409 u92 92),(R (R Z5157 u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2271 107),Z6030,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z172,Z3555,(R Z7293 u16 16),Z172⟩,⟨Z972,(R (R Z4760 u78 78) u102 102),Z972,Z972⟩,⟨Z1604,(R Z5313 u87 87),Z1604,Z1604⟩,⟨(R u113 Z2515 113),Z6406,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z326,Z3769,(R Z7392 u16 16),Z326⟩,⟨Z1099,(R Z4906 u78 78),Z1099,Z1099⟩,⟨Z1873,Z5467,Z1873,Z1873⟩,⟨(R u113 Z2708 113),(R Z6767 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4132 u78 78),Z7518,(R Z480 u26 26)⟩,⟨Z1209,(R Z5033 u102 102),Z1209,Z1209⟩,⟨Z2064,Z5711,Z2064,Z2064⟩,⟨(R u90 Z2988 90),(R (R Z6922 u16 16) u92 92),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨Z35,Z3417,(R (R Z7058 u16 16) u92 92),Z35⟩,⟨(R Z775 u111 111),Z4564,Z7723,(R Z775 u111 111)⟩,⟨(R Z1437 u26 26),Z5197,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2314 109),Z6138,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z191,Z3606,(R Z7316 u16 16),Z191⟩,⟨Z999,(R Z4791 u102 102),Z999,Z999⟩,⟨(R u64 Z1640 64),Z5354,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2531 49),Z6482,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z359,Z3830,Z7419,Z359⟩,⟨Z1115,Z4934,Z1115,Z1115⟩,⟨Z1890,(R Z5521 u87 87),Z1890,Z1890⟩,⟨(R u56 Z2794 56),Z6800,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4212,(R Z7569 u94 94),(R u107 Z542 107)⟩,⟨(R Z1248 u87 87),(R Z5068 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5753 u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3052,Z6939,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R Z7098 u94 94),(R u65 Z67 65)⟩,⟨(R Z829 u78 78),(R Z4632 u102 102),(R Z7778 u94 94),(R Z829 u78 78)⟩,⟨Z1506,(R Z5225 u87 87),Z1506,Z1506⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6222,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z244,Z3654,(R Z7336 u16 16),Z244⟩,⟨Z1025,(R Z4823 u87 87),Z1025,Z1025⟩,⟨Z1755,(R Z5392 u102 102),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z6574 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z385,Z3875,(R Z7448 u92 92),Z385⟩,⟨(R Z1147 u94 94),Z4960,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2006,(R Z5554 u87 87),Z2006,Z2006⟩,⟨(R u56 Z2852 56),(R Z6842 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z590 u16 16),Z4294,(R Z7594 u92 92),(R Z590 u16 16)⟩,⟨Z1296,(R (R Z5094 u78 78) u102 102),Z1296,Z1296⟩,⟨Z2206,(R Z5790 u102 102),Z2206,Z2206⟩,⟨(R u45 Z3125 45),(R Z6961 u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,Z7160,(R u65 Z128 65)⟩,⟨Z921,Z4736,Z7827,Z921⟩,⟨Z1572,Z5270,Z1572,Z1572⟩,⟨(R u49 Z2492 49),Z6318,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3712,(R (R Z7362 u16 16) u94 94),(R Z296 u102 102)⟩,⟨Z1064,Z4865,Z1064,Z1064⟩,⟨(R u107 Z1828 107),Z5445,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2662,Z6716,Z2662,Z2662⟩⟩,⟨⟨Z401,(R Z4052 u78 78),(R Z7492 u94 94),Z401⟩,⟨Z1164,Z5002,Z1164,Z1164⟩,⟨(R Z2048 u111 111),Z5665,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2946,Z6886,Z2946,Z2946⟩⟩,⟨⟨(R u45 Z628 45),Z4350,Z7624,(R u45 Z628 45)⟩,⟨Z1365,(R Z5131 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2239 107),Z5854,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R (R Z3287 u62 62) u63 63) 64),Z6979,(R u64 (R (R Z3287 u62 62) u63 63) 64),(R u64 (R (R Z3287 u62 62) u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z7011,(R u65 Z22 65)⟩,⟨(R Z749 u16 16),Z4514,Z7682,(R Z749 u16 16)⟩,⟨Z1419,(R Z5162 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2275 107),Z6054,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z176,Z3578,(R (R Z7298 u16 16) u94 94),Z176⟩,⟨Z986,(R Z4765 u78 78),Z986,Z986⟩,⟨(R u127 Z1611 127),Z5318,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2519 113),Z6422,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z333,Z3793,(R Z7401 u92 92),Z333⟩,⟨Z1103,(R (R Z4913 u78 78) u102 102),Z1103,Z1103⟩,⟨Z1877,Z5476,Z1877,Z1877⟩,⟨(R u113 Z2720 113),(R Z6774 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4150 u78 78),(R Z7531 u94 94),(R u90 Z495 90)⟩,⟨Z1215,Z5042,Z1215,Z1215⟩,⟨(R u56 Z2068 56),Z5720,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2999,(R Z6926 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,(R Z7065 u16 16),(R u1 Z39 1)⟩,⟨Z810,Z4570,(R (R Z7737 u92 92) u94 94),Z810⟩,⟨Z1468,Z5202,Z1468,Z1468⟩,⟨(R u109 Z2324 109),Z6174,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3616,(R (R Z7322 u16 16) u92 92),(R u1 Z195 1)⟩,⟨Z1003,(R Z4799 u87 87),Z1003,Z1003⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5365 u102 102),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2551 113),Z6510,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,Z3845,Z7426,Z366⟩,⟨Z1125,Z4941,Z1125,Z1125⟩,⟨(R u109 Z1931 109),(R Z5529 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u127 Z2830 127),(R Z6809 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4241,Z7574,(R u107 Z551 107)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5076 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5758,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3067,Z6943,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z7112,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4664,(R Z7787 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1516 u94 94) u125 125),Z5247,(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,⟨Z2435,(R Z6242 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z262,Z3674,(R Z7340 u16 16),Z262⟩,⟨Z1034,Z4844,Z1034,Z1034⟩,⟨(R Z1778 u102 102),Z5409,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2612 113),(R Z6590 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z389,Z3986,(R Z7455 u94 94),Z389⟩,⟨Z1152,(R Z4969 u87 87),Z1152,Z1152⟩,⟨Z2021,(R (R Z5563 u87 87) u102 102),Z2021,Z2021⟩,⟨(R u56 Z2856 56),(R Z6849 u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z596,(R Z4314 u87 87),(R Z7600 u94 94),Z596⟩,⟨(R u90 Z1342 90),(R Z5099 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2222 43),Z5802,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),Z6965,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z150,Z3524,(R Z7176 u16 16),Z150⟩,⟨(R u90 Z926 90),Z4744,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1577,Z5279,Z1577,Z1577⟩,⟨(R u49 Z2499 49),Z6338,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z300,Z3724,(R (R Z7366 u16 16) u94 94),Z300⟩,⟨Z1076,Z4871,Z1076,Z1076⟩,⟨Z1849,Z5449,Z1849,Z1849⟩,⟨Z2669,(R Z6721 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z405,Z4064,Z7496,Z405⟩,⟨Z1168,Z5009,Z1168,Z1168⟩,⟨(R u56 Z2052 56),Z5675,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2970 u26 26),(R Z6892 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4375 u87 87),(R Z7647 u92 92),(R u109 Z659 109)⟩,⟨Z1382,(R Z5138 u78 78),Z1382,Z1382⟩,⟨(R u43 Z2243 43),Z5970,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3320,Z6984,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,Z7020,(R u65 Z26 65)⟩,⟨Z755,Z4534,(R Z7700 u94 94),Z755⟩,⟨Z1423,(R (R Z5169 u78 78) u102 102),Z1423,Z1423⟩,⟨Z2294,Z6086,Z2294,Z2294⟩⟩,⟨⟨Z181,Z3585,(R Z7303 u16 16),Z181⟩,⟨Z991,Z4778,Z991,Z991⟩,⟨Z1625,Z5324,Z1625,Z1625⟩,⟨(R u49 Z2523 49),Z6434,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3810,Z7407,(R Z349 u87 87)⟩,⟨Z1107,Z4921,Z1107,Z1107⟩,⟨Z1882,(R Z5483 u102 102),Z1882,Z1882⟩,⟨(R u56 Z2750 56),(R Z6784 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4168 u78 78),(R Z7535 u94 94),(R Z507 u78 78)⟩,⟨(R u56 Z1219 56),(R Z5058 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2084,(R Z5727 u102 102),Z2084,Z2084⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z6930 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,Z7074,(R u1 Z43 1)⟩,⟨Z820,Z4580,(R Z7754 u92 92),Z820⟩,⟨Z1477,Z5210,Z1477,Z1477⟩,⟨(R u45 Z2330 45),Z6190,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,(R Z7326 u16 16),(R u65 Z225 65)⟩,⟨Z1007,(R Z4805 u102 102),Z1007,Z1007⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5373,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2555 113),(R (R Z6534 u92 92) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3855,Z7432,(R Z377 u16 16)⟩,⟨Z1133,Z4947,Z1133,Z1133⟩,⟨Z1959,(R Z5539 u87 87),Z1959,Z1959⟩,⟨(R u56 Z2843 56),(R Z6819 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4258 u87 87),Z7580,(R u107 Z558 107)⟩,⟨(R Z1276 u26 26),(R Z5082 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2177,(R Z5765 u102 102),Z2177,Z2177⟩,⟨Z3092,(R Z6949 u92 92),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z7131 u92 92),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4684,Z7798,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1522,Z5255,Z1522,Z1522⟩,⟨Z2479,(R Z6269 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z268,Z3680,(R (R (R Z7353 u16 16) u92 92) u94 94),Z268⟩,⟨(R Z1039 u92 92),Z4853,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1782 u102 102),(R Z5422 u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2617 113),Z6618,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z393,Z4010,(R Z7459 u94 94),Z393⟩,⟨Z1156,(R Z4973 u87 87),Z1156,Z1156⟩,⟨Z2029,(R Z5574 u87 87),Z2029,Z2029⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6853 u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z612 u92 92),Z4329,Z7606,(R Z612 u92 92)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R Z5107 u78 78) u87 87) u102 102),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2226 107),(R Z5818 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z6969,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3533,(R Z7182 u16 16),Z160⟩,⟨Z941,(R Z4751 u78 78),Z941,Z941⟩,⟨Z1584,(R Z5286 u102 102),Z1584,Z1584⟩,⟨(R u113 Z2507 113),(R Z6366 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z309,Z3758,(R Z7378 u16 16),Z309⟩,⟨(R Z1090 u87 87),(R Z4880 u102 102),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1858,(R Z5456 u102 102),Z1858,Z1858⟩,⟨(R Z2676 u120 120),Z6726,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4101,(R Z7503 u94 94),(R u65 Z437 65)⟩,⟨Z1201,Z5015,Z1201,Z1201⟩,⟨Z2056,Z5687,Z2056,Z2056⟩,⟨(R u90 Z2976 90),Z6904,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z679,(R Z4388 u87 87),(R Z7655 u94 94),Z679⟩,⟨Z1386,(R Z5143 u78 78),Z1386,Z1386⟩,⟨(R u43 Z2247 43),(R Z5990 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3326,(R (R Z6992 u92 92) u94 94),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R Z7002 u94 94),(R u1 Z8 1)⟩,⟨(R Z695 u16 16),(R Z4412 u87 87),Z7663,(R Z695 u16 16)⟩,⟨Z1403,(R Z5151 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2252 43),Z6010,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z165,Z3546,Z7242,Z165⟩,⟨Z962,(R Z4757 u78 78),Z962,Z962⟩,⟨Z1599,Z5298,Z1599,Z1599⟩,⟨(R u113 Z2512 113),Z6390,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z321,Z3763,(R Z7386 u16 16),Z321⟩,⟨Z1096,Z4891,Z1096,Z1096⟩,⟨Z1866,Z5464,Z1866,Z1866⟩,⟨Z2681,(R Z6764 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z466,Z4112,(R Z7512 u92 92),Z466⟩,⟨Z1206,Z5026,Z1206,Z1206⟩,⟨(R u56 Z2061 56),Z5708,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z2984 126),(R Z6919 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7029,(R u65 Z31 65)⟩,⟨(R Z772 u111 111),Z4556,Z7708,(R Z772 u111 111)⟩,⟨(R Z1434 u26 26),(R Z5180 u78 78),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2310 45),Z6126,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z188,Z3601,(R (R Z7311 u16 16) u94 94),Z188⟩,⟨Z996,Z4787,Z996,Z996⟩,⟨(R u64 Z1632 64),(R Z5337 u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2528 49),(R Z6458 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z354,Z3826,Z7415,Z354⟩,⟨Z1112,Z4930,Z1112,Z1112⟩,⟨Z1887,Z5494,Z1887,Z1887⟩,⟨Z2787,Z6794,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z525 43),Z4194,Z7561,(R u43 Z525 43)⟩,⟨Z1239,(R (R Z5065 u78 78) u102 102),Z1239,Z1239⟩,⟨(R Z2100 u120 120),Z5738,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z6936 u92 92),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z7091,(R u65 Z64 65)⟩,⟨(R Z825 u78 78),(R Z4624 u102 102),(R Z7773 u94 94),(R Z825 u78 78)⟩,⟨Z1490,Z5219,Z1490,Z1490⟩,⟨(R u45 Z2338 45),Z6210,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R (R Z7333 u16 16) u92 92),(R u65 Z233 65)⟩,⟨Z1019,(R (R Z4818 u87 87) u102 102),Z1019,Z1019⟩,⟨Z1731,Z5379,Z1731,Z1731⟩,⟨(R u49 Z2579 49),(R Z6558 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z382,Z3864,(R (R Z7444 u92 92) u94 94),Z382⟩,⟨(R Z1143 u94 94),Z4957,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1967,(R Z5546 u87 87),Z1967,Z1967⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6833,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4274,(R Z7589 u92 92),(R Z586 u16 16)⟩,⟨(R u90 Z1284 90),(R Z5091 u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2203,Z5776,Z2203,Z2203⟩,⟨(R (R Z3103 u92 92) u128 128),Z6956,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,(R Z7141 u94 94),(R u65 Z125 65)⟩,⟨(R Z907 u26 26),(R Z4733 u78 78),Z7819,(R Z907 u26 26)⟩,⟨(R (R Z1542 u26 26) u62 62),Z5265,(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R (R Z2486 u111 111) u128 128),Z6306,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z285,Z3707,(R (R Z7358 u16 16) u92 92),Z285⟩,⟨Z1056,Z4861,Z1056,Z1056⟩,⟨(R u107 Z1818 107),(R Z5428 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2647 56),Z6678,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z398,Z4032,Z7475,Z398⟩,⟨Z1161,Z4996,Z1161,Z1161⟩,⟨(R Z2044 u111 111),Z5660,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2928 113),Z6871,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4340 u102 102),Z7618,(R Z617 u92 92)⟩,⟨Z1360,(R Z5127 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2233 107),Z5838,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z6976,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R Z7006 u94 94),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),Z4476,Z7673,(R Z746 u16 16)⟩,⟨(R Z1410 u92 92),(R Z5158 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2272 107),(R Z6038 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z173,Z3557,(R Z7294 u16 16),Z173⟩,⟨(R Z983 u87 87),(R Z4761 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u127 Z1605 127),Z5315,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2516 113),(R Z6410 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z328,Z3771,Z7398,Z328⟩,⟨Z1100,(R (R Z4907 u78 78) u87 87),Z1100,Z1100⟩,⟨Z1874,Z5468,Z1874,Z1874⟩,⟨(R u113 Z2713 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4143 u78 78),(R (R Z7522 u92 92) u94 94),(R Z484 u26 26)⟩,⟨(R u56 Z1210 56),Z5036,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2065 56),Z5712,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 Z2989 126),(R (R Z6923 u16 16) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,(R (R Z7059 u16 16) u94 94),(R u1 Z36 1)⟩,⟨(R Z776 u111 111),Z4566,(R (R Z7733 u92 92) u94 94),(R Z776 u111 111)⟩,⟨(R Z1439 u26 26),Z5198,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2315 109),Z6149,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z192,Z3613,(R Z7317 u16 16),Z192⟩,⟨Z1000,Z4792,Z1000,Z1000⟩,⟨(R u64 Z1643 64),Z5358,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2532 49),(R Z6494 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z360,Z3831,Z7420,Z360⟩,⟨Z1119,Z4937,Z1119,Z1119⟩,⟨(R u45 Z1892 45),(R Z5522 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2797 56),Z6801,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4216,Z7571,(R u107 Z545 107)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5070 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5754,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3056,Z6940,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,Z7102,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4638 u102 102),(R Z7782 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1509,(R Z5229 u87 87),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6226,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z247,Z3656,(R Z7337 u16 16),Z247⟩,⟨Z1027,Z4839,Z1027,Z1027⟩,⟨Z1756,(R Z5394 u102 102),Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z6578 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z386,Z3881,(R Z7449 u92 92),Z386⟩,⟨Z1149,Z4961,Z1149,Z1149⟩,⟨Z2017,(R Z5556 u87 87),Z2017,Z2017⟩,⟨(R u56 Z2853 56),(R Z6843 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4296,(R Z7597 u94 94),(R Z591 u16 16)⟩,⟨Z1299,(R Z5095 u78 78),Z1299,Z1299⟩,⟨(R u43 Z2212 43),(R Z5791 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3201 126),(R Z6962 u94 94),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,Z7164,(R u65 Z130 65)⟩,⟨Z922,(R Z4737 u87 87),Z7834,Z922⟩,⟨Z1573,Z5271,Z1573,Z1573⟩,⟨(R u49 Z2494 49),Z6326,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3715,(R (R Z7363 u16 16) u94 94),(R (R Z297 u78 78) u102 102)⟩,⟨Z1065,(R Z4868 u102 102),Z1065,Z1065⟩,⟨Z1837,(R Z5446 u102 102),Z1837,Z1837⟩,⟨Z2663,Z6717,Z2663,Z2663⟩⟩,⟨⟨Z402,Z4058,Z7493,Z402⟩,⟨Z1165,Z5003,Z1165,Z1165⟩,⟨Z2049,Z5666,Z2049,Z2049⟩,⟨Z2949,Z6887,Z2949,Z2949⟩⟩,⟨⟨(R u45 Z631 45),Z4352,(R (R Z7643 u92 92) u94 94),(R u45 Z631 45)⟩,⟨Z1367,(R Z5132 u78 78),Z1367,Z1367⟩,⟨(R u107 Z2240 107),Z5958,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3317,Z6980,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z7012,(R u65 Z23 65)⟩,⟨Z750,Z4516,(R Z7689 u92 92),Z750⟩,⟨Z1420,(R (R Z5165 u78 78) u102 102),Z1420,Z1420⟩,⟨(R u107 Z2276 107),(R Z6061 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z177,Z3581,(R Z7299 u16 16),Z177⟩,⟨(R Z988 u87 87),Z4768,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u127 Z1614 127),(R Z5319 u102 102),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2520 113),Z6426,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z335,Z3794,(R Z7402 u94 94),Z335⟩,⟨Z1104,(R Z4915 u78 78),Z1104,Z1104⟩,⟨Z1879,Z5478,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z6779,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4152 u78 78),(R Z7532 u94 94),(R u90 Z499 90)⟩,⟨(R u56 Z1216 56),Z5044,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2069 56),Z5722,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u43 Z3009 43),(R Z6927 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,Z7068,(R u1 Z40 1)⟩,⟨Z811,Z4571,(R (R Z7738 u92 92) u94 94),Z811⟩,⟨Z1471,Z5203,Z1471,Z1471⟩,⟨(R u109 Z2326 109),Z6178,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3617,(R (R Z7323 u16 16) u94 94),(R u1 Z200 1)⟩,⟨Z1004,Z4801,Z1004,Z1004⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5366,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2552 113),Z6514,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z369,Z3847,Z7428,Z369⟩,⟨Z1127,Z4942,Z1127,Z1127⟩,⟨(R Z1939 u102 102),(R Z5532 u87 87),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2836 u87 87) u120 120),Z6811,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4242,Z7575,(R u107 Z554 107)⟩,⟨(R Z1253 u120 120),(R Z5077 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2155,(R Z5761 u102 102),Z2155,Z2155⟩,⟨(R u64 Z3070 64),Z6944,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7113,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z4674,(R Z7788 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1517 u94 94) u125 125),Z5248,(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,⟨(R u64 Z2452 64),(R Z6246 u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z263,Z3675,(R Z7341 u16 16),Z263⟩,⟨(R Z1036 u92 92),Z4846,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1779 u102 102),(R Z5419 u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2613 113),(R Z6594 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z390,Z3988,(R Z7456 u94 94),Z390⟩,⟨Z1153,(R Z4970 u87 87),Z1153,Z1153⟩,⟨Z2025,(R Z5566 u87 87),Z2025,Z2025⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6850 u94 94),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z602,Z4322,(R Z7601 u94 94),Z602⟩,⟨(R u90 Z1343 90),(R (R Z5103 u78 78) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2223 43),Z5804,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),Z6966,(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z156,Z3525,(R Z7177 u16 16),Z156⟩,⟨(R u90 Z927 90),Z4745,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1578,Z5280,Z1578,Z1578⟩,⟨(R u49 Z2502 49),Z6350,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z303,Z3733,(R (R Z7367 u16 16) u94 94),Z303⟩,⟨Z1077,(R Z4876 u102 102),Z1077,Z1077⟩,⟨Z1850,Z5451,Z1850,Z1850⟩,⟨Z2670,(R Z6722 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z414 1),Z4080,Z7497,(R u1 Z414 1)⟩,⟨Z1170,Z5012,Z1170,Z1170⟩,⟨Z2053,(R Z5681 u102 102),Z2053,Z2053⟩,⟨(R (R Z2971 u26 26) u62 62),Z6896,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4378 u87 87),(R Z7652 u94 94),(R u109 Z660 109)⟩,⟨Z1383,(R (R Z5140 u78 78) u102 102),Z1383,Z1383⟩,⟨(R u43 Z2244 43),Z5974,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3321,Z6986,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3394,Z7022,(R u65 Z27 65)⟩,⟨Z756,Z4536,(R Z7701 u94 94),Z756⟩,⟨Z1430,(R Z5172 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2299 45),Z6102,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z184,Z3586,(R Z7305 u16 16),Z184⟩,⟨Z992,Z4779,Z992,Z992⟩,⟨Z1626,(R Z5329 u87 87),Z1626,Z1626⟩,⟨(R u49 Z2524 49),Z6438,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3813,Z7411,(R Z350 u87 87)⟩,⟨Z1108,Z4922,Z1108,Z1108⟩,⟨Z1883,(R Z5485 u102 102),Z1883,Z1883⟩,⟨(R Z2759 u62 62),Z6786,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z512,(R Z4172 u78 78),(R Z7536 u94 94),Z512⟩,⟨(R u56 Z1220 56),(R (R Z5059 u78 78) u87 87),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2093,(R Z5729 u102 102),Z2093,Z2093⟩,⟨(R u107 Z3033 107),Z6932,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R Z7085 u92 92),(R u1 Z44 1)⟩,⟨Z821,(R Z4592 u102 102),(R Z7755 u92 92),Z821⟩,⟨Z1479,Z5212,Z1479,Z1479⟩,⟨(R u45 Z2331 45),(R Z6194 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R Z7327 u16 16),(R u65 Z226 65)⟩,⟨Z1008,Z4807,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5374 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6538 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3859,(R Z7435 u94 94),(R Z378 u16 16)⟩,⟨Z1134,Z4949,Z1134,Z1134⟩,⟨Z1962,(R Z5542 u87 87),Z1962,Z1962⟩,⟨(R u56 Z2844 56),(R Z6820 u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z559,(R Z4260 u87 87),Z7582,Z559⟩,⟨(R Z1278 u26 26),(R Z5083 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2178,Z5768,Z2178,Z2178⟩,⟨(R Z3099 u128 128),(R Z6950 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R Z7137 u94 94),(R u65 Z115 65)⟩,⟨Z883,Z4697,Z7803,Z883⟩,⟨Z1527,Z5258,Z1527,Z1527⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6282 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z270,Z3682,(R (R Z7354 u16 16) u92 92),Z270⟩,⟨(R Z1040 u92 92),Z4854,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u43 Z1789 43),(R (R Z5423 u87 87) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,Z6622,Z2628,Z2628⟩⟩,⟨⟨Z394,Z4012,Z7462,Z394⟩,⟨Z1157,(R Z4974 u87 87),Z1157,Z1157⟩,⟨Z2032,(R Z5578 u87 87),Z2032,Z2032⟩,⟨(R u56 Z2863 56),Z6857,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z613,Z4330,Z7607,Z613⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R Z5108 u78 78) u87 87),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2228 107),(R Z5820 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z6971,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3536,Z7215,Z161⟩,⟨Z957,(R Z4752 u78 78),Z957,Z957⟩,⟨Z1586,(R Z5287 u102 102),Z1586,Z1586⟩,⟨(R u113 Z2508 113),Z6374,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z310,Z3759,(R Z7379 u16 16),Z310⟩,⟨(R Z1091 u87 87),Z4883,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,Z5457,Z1859,Z1859⟩,⟨(R Z2677 u120 120),(R Z6732 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4102,Z7505,(R u65 Z440 65)⟩,⟨Z1202,Z5016,Z1202,Z1202⟩,⟨(R u56 Z2057 56),Z5688,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u126 Z2978 126),Z6905,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z688,(R (R Z4392 u87 87) u102 102),(R Z7656 u94 94),Z688⟩,⟨Z1397,(R Z5145 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2248 43),(R Z5994 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3328,(R Z6993 u92 92),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39858 ok39858)
