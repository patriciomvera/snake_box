import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153058410315186392) (lf 765702100633337892) (lf 57349)) (node (lf 1946361873) (lf 954863187500105782) (lf 1946361873) (lf 1946361873)) (node (lf 855784546461073558) (lf 7600923336363444011038) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974919) (lf 950367285326413872) (lf 974919) (lf 974919))) (node (node (lf 79791760605869319544422404) (lf 3227925) (lf 1071947978161750054) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 6715389541134645952528) (lf 57728185999369) (lf 57728185999369)) (node (lf 11658630518499183001628) (lf 116559775957036) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 843877) (lf 9445363544462503018504) (lf 843877) (lf 843877))) (node (node (lf 7600770206283894702214) (lf 3473729) (lf 1062947375842525234) (lf 7600770206283894702214)) (node (lf 61026184060967) (lf 95667712540696) (lf 61026184060967) (lf 61026184060967)) (node (lf 140750441922736) (lf 139650191573046) (lf 140750441922736) (lf 140750441922736)) (node (lf 1117020816129425608) (lf 9445471633052583362572) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2080579607) (lf 3408255) (lf 8707908152260916215888) (lf 2080579607)) (node (lf 63225878470707) (lf 1116988373152940060) (lf 63225878470707) (lf 63225878470707)) (node (lf 12249052440094292082700) (lf 950340894765252622) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8657903665) (lf 6494001589552452780046) (lf 8657903665) (lf 8657903665)))) (node (node (node (lf 1335435) (lf 115457138711704186097745982) (lf 9002812838871671652388) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 1144021520621748288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35737953542185) (lf 837765192095219752) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901717) (lf 116011630624824) (lf 8120901717) (lf 8120901717))) (node (node (lf 2885804043) (lf 3211559) (lf 93462515351594) (lf 2885804043)) (node (lf 6862972516324592599178) (lf 9371765723749927010320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 69823216705583) (lf 7084387489496965791790) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892515) (lf 8707601867903835865096) (lf 1892515) (lf 1892515))) (node (node (lf 3288473613) (lf 3440975) (lf 140746078781496) (lf 3288473613)) (node (lf 105015240155303) (lf 105563317338136) (lf 105015240155303) (lf 105015240155303)) (node (lf 954873085387358340) (lf 116561118134336) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16846250155) (lf 9445498654650347634700) (lf 16846250155) (lf 16846250155))) (node (node (lf 31337759301641) (lf 878301993096364056) (lf 31337759301641) (lf 31337759301641)) (node (lf 1482805) (lf 12482723868) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 950357387842568212) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306159701) (lf 8707908115977032499214) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 11074084997) (lf 2105473) (lf 1153011673150750756) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 17047249022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 33539064487963) (lf 1144014369366392872) (lf 33539064487963) (lf 33539064487963)) (node (lf 1007709) (lf 134154579509308) (lf 1007709) (lf 1007709))) (node (node (lf 80999653353768227677749252) (lf 3178801) (lf 9003056036550084984874) (lf 80999653353768227677749252)) (node (lf 33538393350181) (lf 864774695634042904) (lf 33538393350181) (lf 33538393350181)) (node (lf 105015911309487) (lf 6863008549512073887796) (lf 105015911309487) (lf 105015911309487)) (node (lf 16443580645) (lf 855758700152291336) (lf 16443580645) (lf 16443580645))) (node (node (lf 936828446616682632) (lf 3440987) (lf 1153051255569743928) (lf 936828446616682632)) (node (lf 7010555477762724118670) (lf 864777994168942620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 99135164195684672269221896) (lf 139652204838996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927759) (lf 855760899175579660) (lf 7449927759) (lf 7449927759))) (node (node (lf 3959660571) (lf 286748) (lf 3959660571) (lf 3959660571)) (node (lf 64325255864341) (lf 837756396002148382) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436416017) (lf 950363985986175012) (lf 5436416017) (lf 5436416017)) (node (lf 1103514964915290292) (lf 801722101559345172) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10134560903) (lf 3178761) (lf 792724797909237798) (lf 10134560903)) (node (lf 57727112241189) (lf 783705503086903312) (lf 57727112241189) (lf 57727112241189)) (node (lf 1126004372998078634) (lf 1117009263874179112) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126020867216195738) (lf 1071972723750453328) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 81604190059559036492267526) (lf 3522871) (lf 1062946276330930224) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 837753097467265048) (lf 97318390243469) (lf 97318390243469)) (node (lf 1581121) (lf 139650057355316) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 639588116927201292) (lf 15638257863) (lf 15638257863))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 1071986461069115452) (lf 83417800140907063963435012)) (node (lf 35737416572945) (lf 139646432772124) (lf 35737416572945) (lf 35737416572945)) (node (lf 8560262138234951729288) (lf 1062965519663857672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144045712696787118) (lf 8707908114877520871436) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 2080563215) (lf 13087637548) (lf 2080563215) (lf 2080563215)) (node (lf 1499191) (lf 95668115193886) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 1098994318696153126) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 9002947938064399990804) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 155659) (lf 8523833403) (lf 8707628904894762926116) (lf 155659)) (node (lf 1297071879068287000) (lf 1144021519950659638) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1107989974220062870) (lf 7822320294045380313118) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 1098994319367241776) (lf 1777863) (lf 1777863))) (node (node (lf 84122371432581) (lf 3440925) (lf 8560172046994641551398) (lf 84122371432581)) (node (lf 32438747488267) (lf 6715398548333900709904) (lf 32438747488267) (lf 32438747488267)) (node (lf 35738356244511) (lf 6715425586424339398702) (lf 35738356244511) (lf 35738356244511)) (node (lf 942183) (lf 639585917903945736) (lf 942183) (lf 942183))) (node (node (lf 7600842271574514024582) (lf 3227973) (lf 1062947375842558002) (lf 7600842271574514024582)) (node (lf 25841409253391) (lf 7084369463003828371480) (lf 25841409253391) (lf 25841409253391)) (node (lf 17181450416) (lf 105565599039546) (lf 17181450416) (lf 17181450416)) (node (lf 136355080093896) (lf 8560036924712169029644) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3691175943) (lf 3539327) (lf 9003074085033454960744) (lf 3691175943)) (node (lf 92487031319405306755432466) (lf 954862082686615580) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1695823) (lf 950356287928270862) (lf 1695823) (lf 1695823)) (node (lf 13577380159482652917808) (lf 8707610878401625505806) (lf 13577380159482652917808) (lf 13577380159482652917808)))) (node (node (node (lf 7158066364012550996100) (lf 141304358985919) (lf 936838887815708708) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 13423370312) (lf 99517413499013) (lf 99517413499013)) (node (lf 66524279119897) (lf 1144009971319816232) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901657) (lf 130856044576824) (lf 8120901657) (lf 8120901657))) (node (node (lf 13624254603) (lf 3326247) (lf 1098971775351849002) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 105562780467216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 69823216672799) (lf 9371783754641110941742) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990851) (lf 747672308961034248) (lf 1990851) (lf 1990851))) (node (node (lf 82209907429028706310520840) (lf 3375445) (lf 1071961172301299768) (lf 82209907429028706310520840)) (node (lf 131404458762415) (lf 7822347312344609701912) (lf 131404458762415) (lf 131404458762415)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 7674638245168773726220) (lf 893035) (lf 893035))) (node (node (lf 3825410057) (lf 10939990040) (lf 3825410057) (lf 3825410057)) (node (lf 64325255864371) (lf 1144019866924613660) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074416656526) (lf 950367283447365652) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 112434528969722038816768052) (lf 738671706776043540) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 13221601413) (lf 8658034753) (lf 8707800041680603316260) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 6346364587667236257808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 67623924949035) (lf 12482723880) (lf 67623924949035) (lf 67623924949035)) (node (lf 1007643) (lf 1044951124778221630) (lf 1007643) (lf 1007643))) (node (node (lf 79174300680324) (lf 3195187) (lf 801737494453698608) (lf 79174300680324)) (node (lf 59927477755949) (lf 711652306692849688) (lf 59927477755949) (lf 59927477755949)) (node (lf 140200551866543) (lf 7379562419573154644020) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906676933) (lf 1152996279987929096) (lf 15906676933) (lf 15906676933))) (node (node (lf 3422724115) (lf 3162467) (lf 1071961172301299772) (lf 3422724115)) (node (lf 8781505959233624260750) (lf 10603446300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035271) (lf 950337595827666952) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449731119) (lf 1062926485121630220) (lf 7449731119) (lf 7449731119))) (node (node (lf 12550660251) (lf 139648916504604) (lf 12550660251) (lf 12550660251)) (node (lf 64324987297813) (lf 954849988058611742) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 1071972720797663268) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 81367887446036) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11208351879) (lf 3195149) (lf 8707655927592038826022) (lf 11208351879)) (node (lf 31338833174537) (lf 1116971880478375952) (lf 31338833174537) (lf 31338833174537)) (node (lf 9224227823600260169882) (lf 1144050653250650152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761885) (lf 1099005866588143720) (lf 761885) (lf 761885))) (node (node (lf 87420906365063) (lf 3359035) (lf 8560172052492199690288) (lf 87420906365063)) (node (lf 1062946280693907620) (lf 954846689523728408) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 35738356228145) (lf 9150422830154240180278) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040911015) (lf 6493920523659648335884) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136283283) (lf 3252619) (lf 1153055653616320572) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 900814488306286620) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 647243) (lf 950350790235832332) (lf 647243) (lf 647243)) (node (lf 7449976913) (lf 8781713105571002810380) (lf 7449976913) (lf 7449976913))) (node (node (lf 105014031999119) (lf 864786790463569966) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638441930791) (lf 98966650126366) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 116009885728810) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077753) (lf 9445795896623801139220) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1204357) (lf 17114816747) (lf 792723698397610020) (lf 1204357)) (node (lf 417827) (lf 12483584058) (lf 417827) (lf 417827)) (node (lf 31339772813337) (lf 116558836432926) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023635) (lf 950367285460631602) (lf 2023635) (lf 2023635))) (node (node (lf 684626317392527492) (lf 3211553) (lf 9445777892120896274470) (lf 684626317392527492)) (node (lf 90068884532266470469812234) (lf 9371729694952907980816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 69823350956087) (lf 9150395804158429397038) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892581) (lf 8707529810309797806088) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854093) (lf 3408201) (lf 8707718984583891894322) (lf 26939175854093)) (node (lf 61026049777679) (lf 7084387477402337886232) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663171) (lf 113262180548666) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 6494019602851450667020) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282175639) (lf 878307490117713936) (lf 9445831971600308535400) (lf 12282175639)) (node (lf 102816485367955) (lf 864791188308672540) (lf 102816485367955) (lf 102816485367955)) (node (lf 100948774286038799349235726) (lf 950363984509779982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255332403) (lf 7010555459613533536270) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 4630585349) (lf 140204578889919) (lf 1098968476816965668) (lf 4630585349)) (node (lf 1026919682631049378) (lf 14228414548) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 66524279021593) (lf 954862082686615592) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368537) (lf 116011227922492) (lf 14564368537) (lf 14564368537))) (node (node (lf 11476885643) (lf 3244331) (lf 936842186350624810) (lf 11476885643)) (node (lf 26941055131661) (lf 136349106503696) (lf 26941055131661) (lf 26941055131661)) (node (lf 106115691405471) (lf 109962840309806) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258149) (lf 765686707202113544) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316511015049) (lf 3490133) (lf 1044949469739221048) (lf 97316511015049)) (node (lf 131403384971431) (lf 116558433779736) (lf 131403384971431) (lf 131403384971431)) (node (lf 15503794375) (lf 9372062992111659581512) (lf 15503794375) (lf 15503794375)) (node (lf 130307833233580) (lf 801717703512834060) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84122707067016) (lf 94568939094044) (lf 84122707067016) (lf 84122707067016)) (node (lf 29140480991253) (lf 13825064988) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 1071972719723921428) (lf 5436465225) (lf 5436465225)) (node (lf 134706483601589) (lf 6494001592850987663380) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 7231862348606289805445) (lf 17249018049) (lf 8781713118765142343716) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 6862873421732043227152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 94905178124558541550600218) (lf 1116998268757737512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056413) (lf 950373883738456132) (lf 2056413) (lf 2056413))) (node (node (lf 94567664820356) (lf 3326259) (lf 855780690384846896) (lf 94567664820356)) (node (lf 59926403915789) (lf 7084261376612771282968) (lf 59926403915789) (lf 59926403915789)) (node (lf 140200551833759) (lf 9371810779537410097204) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 8560145008904202862600) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3309923) (lf 1044949469739221052) (lf 12013707411)) (node (lf 3288719401) (lf 100059182333980) (lf 3288719401) (lf 3288719401)) (node (lf 114912455598217) (lf 950356287525617672) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 8560145011103226118156) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944730714125) (lf 10940039198) (lf 15944730714125) (lf 15944730714125)) (node (lf 134702322573477) (lf 9150359766565317345310) (lf 134702322573477) (lf 134702322573477)) (node (lf 942163) (lf 116009617260582) (lf 942163) (lf 942163)) (node (lf 16712130791) (lf 882786895388966932) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 7305658333200028598407) (lf 3326221) (lf 855775192826708006) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 6420178585559972954128) (lf 26940786647049) (lf 26940786647049)) (node (lf 33539064504349) (lf 100067101294636) (lf 33539064504349) (lf 33539064504349)) (node (lf 778271) (lf 5239505895649074839560) (lf 778271) (lf 778271))) (node (node (lf 113810124972175) (lf 3195197) (lf 8781587024572645507120) (lf 113810124972175)) (node (lf 1062946280693858444) (lf 6420241640352802766872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 4362575929) (lf 9150449851752004452406) (lf 4362575929) (lf 4362575929)) (node (lf 1908841) (lf 6125057699778824273932) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283269) (lf 3449251) (lf 8707908142365311565886) (lf 117110136283269)) (node (lf 106114751766673) (lf 1144008871808172060) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436432453) (lf 116007872430092) (lf 5436432453) (lf 5436432453)) (node (lf 7449944113) (lf 9445831921022773657612) (lf 7449944113) (lf 7449944113))) (node (node (lf 104464276177038) (lf 11678277678) (lf 104464276177038) (lf 104464276177038)) (node (lf 93696104730989123407855638) (lf 100066161770526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 1044951123436044330) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643749955258445950812216) (lf 747687701855387684) (lf 113643749955258445950812216) (lf 113643749955258445950812216))))) (node (node (node (node (lf 1204359) (lf 1144052310303654074) (lf 801730897383931940) (lf 1204359)) (node (lf 1466531) (lf 12885426211) (lf 1466531) (lf 1466531)) (node (lf 66524816023607) (lf 1116987273641295912) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 1071972721737187378) (lf 2023575) (lf 2023575))) (node (node (lf 900803498022609028) (lf 3260709) (lf 8560081977201117233194) (lf 900803498022609028)) (node (lf 129204361732267) (lf 9371756716550672252944) (lf 129204361732267) (lf 129204361732267)) (node (lf 34638576148527) (lf 7822239238048180518958) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876131) (lf 738665109437841416) (lf 1876131) (lf 1876131))) (node (node (lf 5435957263) (lf 3391821) (lf 127550328635448) (lf 5435957263)) (node (lf 97318524510375) (lf 9371783742546483036184) (lf 97318524510375) (lf 97318524510375)) (node (lf 4899512325) (lf 139650460008506) (lf 4899512325) (lf 4899512325)) (node (lf 15906726059) (lf 7010528436916257636364) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282224791) (lf 10939924496) (lf 9445831974898843418734) (lf 12282224791)) (node (lf 8929061901273753084066) (lf 12214255644) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405666967755) (lf 950349691261059092) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 1062927584633225230) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 1153061709118619838) (lf 1044925280483246116) (lf 4630683653)) (node (lf 1368103) (lf 16644595832) (lf 1368103) (lf 1368103)) (node (lf 1531963) (lf 864791188308672552) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 127550328823868) (lf 16711885001) (lf 16711885001))) (node (node (lf 24740957921293) (lf 3359023) (lf 1153014971685634090) (lf 24740957921293)) (node (lf 59926403964965) (lf 83565568294936) (lf 59926403964965) (lf 59926403964965)) (node (lf 140200686117047) (lf 9371900848231422787630) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852564549) (lf 792708305234821128) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697043081) (lf 3473751) (lf 1062977062656868408) (lf 114908697043081)) (node (lf 105015105872015) (lf 139648178307096) (lf 105015105872015) (lf 105015105872015)) (node (lf 8486430125394151096454) (lf 136353267253326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906668716) (lf 1062926485121597452) (lf 15906668716) (lf 15906668716))) (node (node (lf 118757524684936) (lf 107214866432028) (lf 118757524684936) (lf 118757524684936)) (node (lf 33538930286613) (lf 17046683676) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436465169) (lf 950352990869733412) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004498644) (lf 765693304540315668) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 765703200144965670) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 9371630615761105649680) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 138001528610987) (lf 13422362664) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 1098994320709419076) (lf 1728667) (lf 1728667))) (node (node (lf 43433863553039) (lf 3408183) (lf 1098975073886732336) (lf 43433863553039)) (node (lf 130304007577771) (lf 86871619387416) (lf 130304007577771) (lf 130304007577771)) (node (lf 9371810785588751548574) (lf 113261777895476) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047274535) (lf 9445804897225986129928) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004497941) (lf 3285391) (lf 1062977062656868412) (lf 29139004497941)) (node (lf 35737416605737) (lf 113254932480028) (lf 35737416605737) (lf 35737416605737)) (node (lf 128107132035209) (lf 950363984107126792) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773255855) (lf 8707745985290935238668) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4093878285) (lf 116561319460904) (lf 4093878285) (lf 4093878285)) (node (lf 134152566751396) (lf 6862972508620426952734) (lf 134152566751396) (lf 134152566751396)) (node (lf 1990867) (lf 950373881725190182) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 1098959680723976212) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 40134926082057) (lf 3408145) (lf 1098969576328593446) (lf 40134926082057)) (node (lf 57727112224777) (lf 9371657637358869921808) (lf 57727112224777) (lf 57727112224777)) (node (lf 33538661785629) (lf 109962706092076) (lf 33538661785629) (lf 33538661785629)) (node (lf 14765719760) (lf 630578718380752904) (lf 14765719760) (lf 14765719760))) (node (node (lf 96217938911367) (lf 3350935) (lf 8781713125362212110384) (lf 96217938911367)) (node (lf 26941189349391) (lf 9371720692151699734552) (lf 26941189349391) (lf 26941189349391)) (node (lf 70922862534705) (lf 113261912113206) (lf 70922862534705) (lf 70922862534705)) (node (lf 66527500509225) (lf 738667308729532428) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 8707908145663846449220) (lf 7822230218758660702340)) (node (lf 105564995960976) (lf 864786790262095900) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436383245) (lf 1044951121422778380) (lf 5436383245) (lf 5436383245)) (node (lf 7315726417) (lf 738668408241160206) (lf 7315726417) (lf 7315726417))) (node (node (lf 4362330141) (lf 1116991674574110772) (lf 4362330141) (lf 4362330141)) (node (lf 105015642841239) (lf 7822257243650597011486) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 1153037514493132842) (lf 729159) (lf 729159)) (node (lf 9445854497302812360920) (lf 8781397866791225835556) (lf 9445854497302812360920) (lf 9445854497302812360920)))))) (node (node (node (node (node (lf 90117) (lf 1153058410180968664) (lf 7010528450110397169700) (lf 90117)) (node (lf 4362313753) (lf 954870335600754742) (lf 4362313753) (lf 4362313753)) (node (lf 1107989974220161190) (lf 7822284265248361283614) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974871) (lf 950373882396278832) (lf 974871) (lf 974871))) (node (node (lf 84122371432583) (lf 3408153) (lf 1153012772662378534) (lf 84122371432583)) (node (lf 89464347826477860678582280) (lf 94567664025616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1564735) (lf 9371900847131911159852) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 6051171642093026263048) (lf 942181) (lf 942181))) (node (node (lf 7600842263877932630150) (lf 3506497) (lf 1071954575231483954) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 7084360455804573614104) (lf 34637904994319) (lf 34637904994319)) (node (lf 17181450430) (lf 7379562422871689527354) (lf 17181450430) (lf 17181450430)) (node (lf 136355080093924) (lf 6494001588452941152268) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3691192343) (lf 3441023) (lf 8781695128555888640080) (lf 3691192343)) (node (lf 92484965266054652776169490) (lf 11677319196) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12249124497688330010636) (lf 950349690858405902) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7047094321) (lf 747675607227482126) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1597579) (lf 115457138711701987074490430) (lf 9445534696641506197540) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 954873085252239432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953542169) (lf 864786790262095912) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385241) (lf 116012436029496) (lf 5973385241) (lf 5973385241))) (node (node (lf 9597722763) (lf 3227943) (lf 882798990016839722) (lf 9597722763)) (node (lf 8633913991695816810658) (lf 7084387473004291375120) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 69823216705567) (lf 7822257252446690033710) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990891) (lf 9445471630853560107016) (lf 1990891) (lf 1990891))) (node (node (lf 5435957261) (lf 3457359) (lf 936853181466918968) (lf 5435957261)) (node (lf 97318524477583) (lf 9371810764144247308312) (lf 97318524477583) (lf 97318524477583)) (node (lf 1026930679425286276) (lf 136352327729216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772246187) (lf 792710503989641228) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677893641) (lf 878304192119652376) (lf 1677893641) (lf 1677893641)) (node (lf 33538930286643) (lf 1144016568389681180) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405532684431) (lf 116008409301012) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306045013) (lf 9003074035555431710734) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 13221568645) (lf 8658083961) (lf 8560145024297365651492) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 684626310076760080) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 67624059232307) (lf 864793387331960872) (lf 67624059232307) (lf 67624059232307)) (node (lf 680011) (lf 140751649374268) (lf 680011) (lf 680011))) (node (node (lf 95117487743115) (lf 3211569) (lf 9445777894319919530026) (lf 95117487743115)) (node (lf 26941055082509) (lf 954846689523630104) (lf 26941055082509) (lf 26941055082509)) (node (lf 105015911309471) (lf 9150404814656219037748) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241477) (lf 1044909887320424456) (lf 15638241477) (lf 15638241477))) (node (node (lf 936845489248256140) (lf 3490139) (lf 1153055653616320568) (lf 936845489248256140)) (node (lf 8781505959783715651750) (lf 900806791724777500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 99135754527527676485877768) (lf 139654620758136) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927727) (lf 882782497342455820) (lf 7449927727) (lf 7449927727))) (node (node (lf 3959676955) (lf 1335324) (lf 3959676955) (lf 3959676955)) (node (lf 33538661720085) (lf 864777994169024542) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448521) (lf 950373881590972452) (lf 14027448521) (lf 14027448521)) (node (lf 1117027413064843444) (lf 8707664924895688933396) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 7010555472807673069606) (lf 11208302727)) (node (lf 31339370061863) (lf 819734300642738192) (lf 31339370061863) (lf 31339370061863)) (node (lf 1126004372998078618) (lf 14227767336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 1098994321514725456) (lf 1810525) (lf 1810525))) (node (node (lf 87420906365067) (lf 3178809) (lf 1098975073886765104) (lf 87420906365067)) (node (lf 130304007577765) (lf 864774695634141208) (lf 130304007577765) (lf 130304007577765)) (node (lf 35738356260921) (lf 7084387493895012302902) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638257831) (lf 7231763265011608305676) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840616371656237060) (lf 3506545) (lf 1099008059235991612) (lf 83418980840616371656237060)) (node (lf 4362477609) (lf 783720896249823260) (lf 4362477609) (lf 4362477609)) (node (lf 8560262142083443769480) (lf 1071972718918615048) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712428351662) (lf 8781695091172493295628) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 4228112399) (lf 819750800632234030) (lf 4228112399) (lf 4228112399)) (node (lf 34638441930803) (lf 6715425577628246376478) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327135043605) (lf 950356289807319082) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393785) (lf 8781695095570539806740) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8255332411) (lf 9445498667844487168036) (lf 77978150488493595035746308)) (node (lf 303139) (lf 878307492936286266) (lf 303139) (lf 303139)) (node (lf 9076653868811560468630) (lf 9150485867354883948574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 116010422566962) (lf 2023641) (lf 2023641))) (node (node (lf 110510650499205) (lf 3440927) (lf 8707800042780114944038) (lf 110510650499205)) (node (lf 90067113590792198824411146) (lf 6862972500923845558288) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823350956091) (lf 6862999539014284247086) (lf 69823350956091) (lf 69823350956091)) (node (lf 942187) (lf 8707502788712033533960) (lf 942187) (lf 942187))) (node (node (lf 1187857) (lf 3260741) (lf 1071954575231516722) (lf 1187857)) (node (lf 61026049810471) (lf 7822239225953552613400) (lf 61026049810471) (lf 61026049810471)) (node (lf 565315) (lf 9371810782835944980538) (lf 565315) (lf 565315)) (node (lf 136355080077512) (lf 8707610877302113878028) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10268893331) (lf 878285499884830736) (lf 9445795942803289505896) (lf 10268893331)) (node (lf 102816619602099) (lf 12080021532) (lf 102816619602099) (lf 102816619602099)) (node (lf 61028331806735) (lf 950357387439915022) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577380158383141290032) (lf 765690006005432334) (lf 13577380158383141290032) (lf 13577380158383141290032)))) (node (node (node (lf 872488965) (lf 141304358953199) (lf 1044925280483213348) (lf 872488965)) (node (lf 125906229502117) (lf 1144024269602144328) (lf 125906229502117) (lf 125906229502117)) (node (lf 35737953443865) (lf 819754091852234792) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777877) (lf 134154579509304) (lf 1777877) (lf 1777877))) (node (node (lf 10403045515) (lf 3457321) (lf 1153014971685601322) (lf 10403045515)) (node (lf 1417261) (lf 109960827043856) (lf 1417261) (lf 1417261)) (node (lf 69823216607263) (lf 7600923345159537033262) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990819) (lf 8560036922513145774088) (lf 1990819) (lf 1990819))) (node (node (lf 79724190736521) (lf 3391829) (lf 1098982770468175928) (lf 79724190736521)) (node (lf 131403519221903) (lf 9150512885654113337368) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302198343) (lf 116561655005256) (lf 5302198343) (lf 5302198343)) (node (lf 893029) (lf 8560081960708442816524) (lf 893029) (lf 893029))) (node (node (lf 84628054252196339615170568) (lf 13087473688) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538661834789) (lf 1117002666804314140) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071971074416623758) (lf 950373880517230612) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13724918087123332661300) (lf 8707601874500905631764) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 11074183301) (lf 17249067257) (lf 8781587017975575740452) (lf 11074183301)) (node (lf 100617059360903) (lf 6420151563962208682000) (lf 100617059360903) (lf 100617059360903)) (node (lf 94902964506261946789871642) (lf 1144016568389681192) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608356753915930) (lf 1062965523287736382) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 774698310208405636) (lf 3227955) (lf 8707664940288851722288) (lf 774698310208405636)) (node (lf 59926672416781) (lf 6346391613663047041048) (lf 59926672416781) (lf 59926672416781)) (node (lf 140200551866527) (lf 7822284277342989189172) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676901) (lf 1044909887320457224) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422740499) (lf 3195235) (lf 936856480001851452) (lf 3422740499)) (node (lf 1450033) (lf 1144001175226662940) (lf 1450033) (lf 1450033)) (node (lf 114912455614601) (lf 950340894362599432) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438094895) (lf 1071933684510588940) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12550627475) (lf 139651063988252) (lf 12550627475) (lf 12550627475)) (node (lf 93089501971846011145191444) (lf 1116979577059868702) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912791167120) (lf 950352991003951142) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800631) (lf 1062930883168108564) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 9445525690541763067942) (lf 13355835527)) (node (lf 57728185999399) (lf 9663905808) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738222026805) (lf 17046683688) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810645) (lf 1071986467847127148) (lf 1810645) (lf 1810645))) (node (node (lf 96216999387271) (lf 3391803) (lf 8707746005082144538672) (lf 96216999387271)) (node (lf 8707655931444491223180) (lf 1116976278524985368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4362592313) (lf 102266795671606) (lf 4362592313) (lf 4362592313)) (node (lf 16577781927) (lf 666609714691473420) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190661) (lf 3375481) (lf 7674728344649111994430) (lf 99516071190661)) (node (lf 106114751783085) (lf 927836086473162780) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772278987) (lf 950352989259120652) (lf 15772278987) (lf 15772278987)) (node (lf 7449976881) (lf 9003074034455920082956) (lf 7449976881) (lf 7449976881))) (node (node (lf 87421510402190) (lf 900815593925050414) (lf 87421510402190) (lf 87421510402190)) (node (lf 34638307680295) (lf 6863008537417445982238) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330671253) (lf 950363986388828202) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926621024313) (lf 9445831925420820168724) (lf 70926621024313) (lf 70926621024313))))) (node (node (node (node (lf 1335429) (lf 17114816699) (lf 8560081973902582349860) (lf 1335429)) (node (lf 1351843) (lf 13087752250) (lf 1351843) (lf 1351843)) (node (lf 66524279136309) (lf 136350046027806) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728663) (lf 950373882530496562) (lf 1728663) (lf 1728663))) (node (node (lf 900799099506311300) (lf 3178789) (lf 792726996664057898) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 6715425569931664982032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 35738356146207) (lf 98967723868206) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925349) (lf 6125057697579801018376) (lf 1925349) (lf 1925349))) (node (node (lf 1140973577) (lf 3424585) (lf 9445615769131380408370) (lf 1140973577)) (node (lf 91277957943850287122169894) (lf 7379535382582227583000) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1613893) (lf 116560715481146) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 6567806579146423091212) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546515) (lf 1116982327450206224) (lf 9003083094431732973676) (lf 10671546515)) (node (lf 133603213615283) (lf 900819985864507420) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644900102929465358) (lf 1044951121556996110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 801718803024461838) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409392645) (lf 140204578824383) (lf 1153011673150717988) (lf 1409392645)) (node (lf 1026915284114751620) (lf 14228676692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 94298575369917379513745432) (lf 1116991671687872552) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777865) (lf 104459980488764) (lf 1777865) (lf 1777865))) (node (node (lf 13624500363) (lf 3260715) (lf 1044928579018129450) (lf 13624500363)) (node (lf 59926672416811) (lf 9372062961325334003728) (lf 59926672416811) (lf 59926672416811)) (node (lf 140200686117051) (lf 7822347324439237607470) (lf 140200686117051) (lf 140200686117051)) (node (lf 7852630117) (lf 8560054936911655288840) (lf 7852630117) (lf 7852630117))) (node (node (lf 114908697059465) (lf 3359063) (lf 1062963868517138488) (lf 114908697059465)) (node (lf 105015105904783) (lf 9371900836136794882072) (lf 105015105904783) (lf 105015105904783)) (node (lf 13490512007) (lf 139651399532616) (lf 13490512007) (lf 13490512007)) (node (lf 130307833233580) (lf 9445534683447366664204) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 972861642219094152) (lf 107214061027356) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64324987412517) (lf 14227767324) (lf 64324987412517) (lf 64324987412517)) (node (lf 663631) (lf 1098994317488193556) (lf 663631) (lf 663631)) (node (lf 136905641205941) (lf 747678905762365460) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1105927) (lf 141304291852480) (lf 9003074047650059616292) (lf 1105927)) (node (lf 1035927981531652258) (lf 7084234350616960499728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 105015911276715) (lf 12885426216) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810587) (lf 1044951125180874820) (lf 1810587) (lf 1810587))) (node (node (lf 1171471) (lf 3391797) (lf 1044931877552980016) (lf 1171471)) (node (lf 59927477723149) (lf 7379409281792660979736) (lf 59927477723149) (lf 59927477723149)) (node (lf 140200551768223) (lf 9150485879449511854132) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041038983332) (lf 8707908112678497615880) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3342691) (lf 1062963868517138492) (lf 12013723795)) (node (lf 35737416622097) (lf 102258474024988) (lf 35737416622097) (lf 35737416622097)) (node (lf 128106595131529) (lf 950357387037261832) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411798191) (lf 8707718963693170966540) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 33537051025429) (lf 13087522846) (lf 33537051025429) (lf 33537051025429)) (node (lf 134702322573461) (lf 94568603549726) (lf 134702322573461) (lf 134702322573461)) (node (lf 679955) (lf 116009617293350) (lf 679955) (lf 679955)) (node (lf 16712130743) (lf 936830091722719252) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1122313) (lf 3162383) (lf 936839987327336486) (lf 1122313)) (node (lf 57727649128485) (lf 6715326490739862650896) (lf 57727649128485) (lf 57727649128485)) (node (lf 33539064438813) (lf 102266124582956) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248788689) (lf 6051162634893771505672) (lf 17248788689) (lf 17248788689))) (node (node (lf 113811198713999) (lf 3244349) (lf 8707908134668730171440) (lf 113811198713999)) (node (lf 1433647) (lf 6715389545532692463640) (lf 1433647) (lf 1433647)) (node (lf 4362575921) (lf 105565330604086) (lf 4362575921) (lf 4362575921)) (node (lf 8121032777) (lf 6272631652368769122316) (lf 8121032777) (lf 8121032777))) (node (node (lf 810731505810817156) (lf 3473785) (lf 8560226106682844512324) (lf 810731505810817156)) (node (lf 105564995961004) (lf 810743593928343580) (lf 105564995961004) (lf 105564995961004)) (node (lf 7315529803) (lf 116007872462860) (lf 7315529803) (lf 7315529803)) (node (lf 8657952817) (lf 6125057700878335901710) (lf 8657952817) (lf 8657952817))) (node (node (lf 855771350710796430) (lf 13087653934) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 93696104703966975552176150) (lf 9371765731446508404766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 1062965521945559082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445145505848) (lf 747687702123823140) (lf 113643749955258445145505848) (lf 113643749955258445145505848))))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 801730897652367396) (lf 1335431)) (node (lf 1351717) (lf 12886237248) (lf 1351717) (lf 1351717)) (node (lf 31339772715033) (lf 11543085096) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108004269683425430) (lf 1153037515030003762) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 1138699) (lf 3309861) (lf 8707655929791062081578) (lf 1138699)) (node (lf 102815948431499) (lf 6863008529720864587792) (lf 102815948431499) (lf 102815948431499)) (node (lf 34638576148511) (lf 9150404811357684154414) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 738665109706276872) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398543) (lf 3457357) (lf 129749620326456) (lf 44533509398543)) (node (lf 105015240155307) (lf 7600923333064909127704) (lf 105015240155307) (lf 105015240155307)) (node (lf 5704818693) (lf 109964048269376) (lf 5704818693) (lf 5704818693)) (node (lf 16846282987) (lf 7674611223571009454092) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159239) (lf 9664225296) (lf 12282159239) (lf 12282159239)) (node (lf 8929043885775664726162) (lf 1144014369366392860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405666967751) (lf 950350790772703252) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 1044913185855340558) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630814725) (lf 1153061709118554302) (lf 1062939679261163556) (lf 4630814725)) (node (lf 30239724216359) (lf 1144050655733727352) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638710399027) (lf 954863182198259752) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 127557509644348) (lf 14564270233) (lf 14564270233))) (node (node (lf 1946296333) (lf 3457327) (lf 8707718980185845383210) (lf 1946296333)) (node (lf 33538124898317) (lf 774702701744455704) (lf 33538124898317) (lf 33538124898317)) (node (lf 106115691307167) (lf 136351119769646) (lf 106115691307167) (lf 106115691307167)) (node (lf 7852564517) (lf 8560081958509419560968) (lf 7852564517) (lf 7852564517))) (node (node (lf 114910844559501) (lf 3490135) (lf 1099005860212703288) (lf 114910844559501)) (node (lf 131404458746023) (lf 86864103194652) (lf 131404458746023) (lf 131404458746023)) (node (lf 1646665) (lf 9372062995410194464846) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1071933684510556172) (lf 1957999) (lf 1957999))) (node (node (lf 118757524668552) (lf 107215269134364) (lf 118757524668552) (lf 118757524668552)) (node (lf 64325524332597) (lf 783713199668396062) (lf 64325524332597) (lf 64325524332597)) (node (lf 663625) (lf 950357388916310052) (lf 663625) (lf 663625)) (node (lf 1117027414004498612) (lf 792714902304587796) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 2617368583) (lf 3293443) (lf 8560054953404329705510) (lf 2617368583)) (node (lf 26940786663461) (lf 711647907975233552) (lf 26940786663461) (lf 26940786663461)) (node (lf 102816351084699) (lf 954876376337989672) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 1153037516237963332) (lf 2056395) (lf 2056395))) (node (node (lf 43432789794827) (lf 3424567) (lf 855780690384879664) (lf 43432789794827)) (node (lf 95119232770189) (lf 9371657641756916432920) (lf 95119232770189) (lf 95119232770189)) (node (lf 9371810785588751483038) (lf 116560312827956) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449927719) (lf 6051171644292049518604) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190542357) (lf 3375473) (lf 1071984262045827132) (lf 46731190542357)) (node (lf 3288703017) (lf 116553870016540) (lf 3288703017) (lf 3288703017)) (node (lf 8560262142083443769540) (lf 950367282642059272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1144045712696983758) (lf 9445615748240659480588) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 33537050976269) (lf 1335336) (lf 33537050976269) (lf 33537050976269)) (node (lf 134152566751380) (lf 7084333437505344225310) (lf 134152566751380) (lf 134152566751380)) (node (lf 1728659) (lf 1044951123167608870) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 1153002877057728532) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 79790579942186610048679940) (lf 3457297) (lf 1153012772662345766) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 810727101253877776) (lf 31339370061833) (lf 31339370061833)) (node (lf 95507501207548606221221916) (lf 9371846803936382615596) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 17181671640) (lf 630578718649188360) (lf 17181671640) (lf 17181671640))) (node (node (lf 113810124955783) (lf 3375425) (lf 9003074054247129382960) (lf 113810124955783)) (node (lf 61026184060971) (lf 6641611576436974796824) (lf 61026184060971) (lf 61026184060971)) (node (lf 96718788228421268288241712) (lf 116560447045686) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807751456828358694338600) (lf 7674584201973245181964) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 954862087049461892) (lf 3416479) (lf 8781695121958818873412) (lf 954862087049461892)) (node (lf 105564995944592) (lf 900815587817930780) (lf 105564995944592) (lf 105564995944592)) (node (lf 7315529741) (lf 1062965519932293132) (lf 7315529741) (lf 7315529741)) (node (lf 7315726385) (lf 7010501416418004992014) (lf 7315726385) (lf 7315726385))) (node (node (lf 2080579601) (lf 1116999922052169780) (lf 2080579601) (lf 2080579601)) (node (lf 135802505322675) (lf 102265185058846) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 950357389721616432) (lf 974937) (lf 974937)) (node (lf 1153058410315284712) (lf 9445480653445977653284) (lf 1153058410315284712) (lf 1153058410315284712)))))) (node (node (node (node (node (lf 90119) (lf 2056315) (lf 7674611236765148987428) (lf 90119)) (node (lf 4362313745) (lf 12215148598) (lf 4362313745) (lf 4362313745)) (node (lf 1107989974220161174) (lf 105563719991326) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038938879508502) (lf 1062965522348212272) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110510650499207) (lf 3490073) (lf 8560145025396877279270) (lf 110510650499207)) (node (lf 1400875) (lf 9371720687753653223440) (lf 1400875) (lf 1400875)) (node (lf 35738356244535) (lf 136350985551916) (lf 35738356244535) (lf 35738356244535)) (node (lf 827459) (lf 6124958618387998687240) (lf 827459) (lf 827459))) (node (node (lf 7600842271574581174410) (lf 3522881) (lf 1098976173398360114) (lf 7600842271574581174410)) (node (lf 61027123601455) (lf 9150395792063801491480) (lf 61027123601455) (lf 61027123601455)) (node (lf 140750441922736) (lf 7600923351756606799930) (lf 140750441922736) (lf 140750441922736)) (node (lf 128108541542600) (lf 747674507715854348) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3691175955) (lf 3473791) (lf 8781713142954398154832) (lf 3691175955)) (node (lf 92487031319406406334308386) (lf 1144009971319816220) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12249124504285802479628) (lf 950350790370050062) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13577380159482921549872) (lf 7010510423617259749390) (lf 13577380159482921549872) (lf 13577380159482921549872)))) (node (node (node (lf 1335443) (lf 115457101795695841518534718) (lf 90163980468260) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 1117002671837872200) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66524816023605) (lf 1116988373152940072) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901705) (lf 127557509644344) (lf 8120901705) (lf 8120901705))) (node (node (lf 10403029131) (lf 3260711) (lf 1044928579018096682) (lf 10403029131)) (node (lf 8633859947400709554314) (lf 9150422809263519252496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 34638307647519) (lf 9150422825756193669166) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925315) (lf 6494001586253917896712) (lf 1925315) (lf 1925315))) (node (node (lf 44533509398541) (lf 3490127) (lf 1044939574134423608) (lf 44533509398541)) (node (lf 131403519221927) (lf 9150485864056349065240) (lf 131403519221927) (lf 131403519221927)) (node (lf 8412670170696942895236) (lf 139650862661696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 792710504258076684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3825410069) (lf 878307490654584856) (lf 3825410069) (lf 3825410069)) (node (lf 31339638579237) (lf 954868679756480540) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071971074416656582) (lf 116008409333780) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 66528305913909) (lf 6567779561946705330196) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 10000375941) (lf 70927023808577) (lf 8707718976887310499876) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 5829855753602429288464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 67624059232299) (lf 900822184887795752) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007699) (lf 950367286265937982) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743109) (lf 3309873) (lf 9003074050948594499626) (lf 95117487743109)) (node (lf 59926672416805) (lf 1116976278524887064) (lf 59926672416805) (lf 59926672416805)) (node (lf 140200551866551) (lf 100067638165556) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638241445) (lf 1062924286098341896) (lf 15638241445) (lf 15638241445))) (node (node (lf 936845489248256136) (lf 3318163) (lf 1044939574134423612) (lf 936845489248256136)) (node (lf 8781442908838841073806) (lf 954849988058529820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 99135754527527676485861384) (lf 116010288668720) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523735119) (lf 936825693676208140) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671579283) (lf 548892) (lf 10671579283) (lf 10671579283)) (node (lf 64325524299813) (lf 900806791724859422) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858284177) (lf 1044951123033391140) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023543) (lf 9002812830075578630164) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 7674638259462424887334) (lf 13355786375)) (node (lf 26940786663433) (lf 837748699420655632) (lf 26940786663433) (lf 26940786663433)) (node (lf 1126004372998013082) (lf 1144030862041055272) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761941) (lf 1062977069569114216) (lf 761941) (lf 761941))) (node (node (lf 96216999387275) (lf 3227961) (lf 8707718983484380266544) (lf 96216999387275)) (node (lf 130303739076749) (lf 900803493189976088) (lf 130303739076749) (lf 130303739076749)) (node (lf 35738356260913) (lf 7379535399074901999670) (lf 35738356260913) (lf 35738356260913)) (node (lf 16577847527) (lf 8559928838321111941132) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190675) (lf 3228021) (lf 1153051255569743932) (lf 99516071190675)) (node (lf 3288670225) (lf 819749693805658140) (lf 3288670225) (lf 3288670225)) (node (lf 8560262142083443753096) (lf 1098994316682887176) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976937) (lf 9003056020057410568204) (lf 7449976937) (lf 7449976937))) (node (node (lf 86441664369572064459407374) (lf 819750794189783086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772796967) (lf 7084360459103108497438) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 950357389318963242) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926621122665) (lf 8781713109969049321492) (lf 70926621122665) (lf 70926621122665))))) (node (node (node (node (lf 1106053) (lf 8255266875) (lf 6567833613938326896676) (lf 1106053)) (node (lf 319523) (lf 900827140340645946) (lf 319523) (lf 319523)) (node (lf 35737953558581) (lf 109961766567966) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777815) (lf 116010422599730) (lf 1777815) (lf 1777815))) (node (node (lf 110511187370117) (lf 3473695) (lf 8707908129171172032550) (lf 110511187370117)) (node (lf 90068884532267570048622626) (lf 9150368766067990708240) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 35738356211759) (lf 7084360467899201519662) (lf 35738356211759) (lf 35738356211759)) (node (lf 942147) (lf 6272559592575707807752) (lf 942147) (lf 942147))) (node (node (lf 9346855575561) (lf 3342661) (lf 1098976173398392882) (lf 9346855575561)) (node (lf 61026049810447) (lf 9150404799263056248856) (lf 61026049810447) (lf 61026049810447)) (node (lf 1614019) (lf 109963645616186) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 8781397853597086302220) (lf 1925227) (lf 1925227))) (node (node (lf 10671562903) (lf 107212047613968) (lf 9003083092232709718120) (lf 10671562903)) (node (lf 100617462112403) (lf 1144013269854748700) (lf 100617462112403) (lf 100617462112403)) (node (lf 43435743043599) (lf 116008006647822) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 8707628892800135020558) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1409359877) (lf 141304358953151) (lf 1062939679261130788) (lf 1409359877)) (node (lf 125906229436549) (lf 13825761358) (lf 125906229436549) (lf 125906229436549)) (node (lf 66524816023593) (lf 864790088797028392) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564368585) (lf 140751649374264) (lf 14564368585) (lf 14564368585))) (node (node (lf 11476787339) (lf 3162411) (lf 855777391849996330) (lf 11476787339)) (node (lf 26941055131685) (lf 113259361976336) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691405495) (lf 105564793733166) (lf 106115691405495) (lf 106115691405495)) (node (lf 8929278100447367282850) (lf 8707610875103090622472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97316511015053) (lf 3424597) (lf 1044942872669356088) (lf 97316511015053)) (node (lf 105015105904807) (lf 113259898847256) (lf 105015105904807) (lf 105015105904807)) (node (lf 6912811079) (lf 9371900862525073948744) (lf 6912811079) (lf 6912811079)) (node (lf 892973) (lf 8707655913298387664908) (lf 892973) (lf 892973))) (node (node (lf 84122774184073) (lf 1144021517937393688) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661834773) (lf 13422362652) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071970524325265550) (lf 1044951121959649300) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905641320661) (lf 9002749779680795328532) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 13221666949) (lf 141304358969537) (lf 8707908128071660404772) (lf 13221666949)) (node (lf 127005875364007) (lf 6641512492847125954576) (lf 127005875364007) (lf 127005875364007)) (node (lf 94905178124558541550665770) (lf 927847081589604392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810643) (lf 1071972722542493758) (lf 1810643) (lf 1810643))) (node (node (lf 94567664820362) (lf 3277107) (lf 9002812845468741419056) (lf 94567664820362)) (node (lf 33538124849165) (lf 6641539518842936737816) (lf 33538124849165) (lf 33538124849165)) (node (lf 105015642808479) (lf 9150449850652492824628) (lf 105015642808479) (lf 105015642808479)) (node (lf 16443547845) (lf 1062924286098374664) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3228003) (lf 1062957271447273532) (lf 10134659219)) (node (lf 35737416622121) (lf 95660598951964) (lf 35737416622121) (lf 35737416622121)) (node (lf 128106595147913) (lf 950350789967396872) (lf 128106595147913) (lf 128106595147913)) (node (lf 110621361574202983892762670) (lf 1098955282677465100) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12550627467) (lf 954870333990141982) (lf 12550627467) (lf 12550627467)) (node (lf 93091568025198314593337364) (lf 10603528222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 950356289538883622) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 1098959680723943444) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11208417415) (lf 3260685) (lf 801731997163995174) (lf 11208417415)) (node (lf 57727112241161) (lf 1143993478645252112) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738222026797) (lf 95669054717996) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 1099008065611399276) (lf 778319) (lf 778319))) (node (node (lf 113809185431687) (lf 3440955) (lf 8560226095687728234544) (lf 113809185431687)) (node (lf 1062946280693907596) (lf 10200875032) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 4362592305) (lf 9371783759039157452854) (lf 4362592305) (lf 4362592305)) (node (lf 15503777959) (lf 8707529812508821061644) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 3408249) (lf 8781532989073698357310) (lf 117108257235077)) (node (lf 97318524526737) (lf 954857684640038940) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893197963) (lf 950356287794053132) (lf 13893197963) (lf 13893197963)) (node (lf 8657952873) (lf 9445795892225754628108) (lf 8657952873) (lf 8657952873))) (node (node (lf 104464276209814) (lf 954870335063883822) (lf 104464276209814) (lf 104464276209814)) (node (lf 93694038668630720082395158) (lf 7084369466302363254814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 950367284923760682) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950943320) (lf 6272640672762163413028) (lf 113643749955258445950943320) (lf 113643749955258445950943320))))) (node (node (node (node (lf 1597573) (lf 16846315707) (lf 8707655926492527198244) (lf 1597573)) (node (lf 1368227) (lf 1144021520219095098) (lf 1368227) (lf 1368227)) (node (lf 35737953558569) (lf 9372062969021915398174) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 1044951123972915250) (lf 2023623) (lf 2023623))) (node (node (lf 900803497552822404) (lf 3195173) (lf 792726996932493354) (lf 900803497552822404)) (node (lf 102816082665643) (lf 9150395787665754980368) (lf 102816082665643) (lf 102816082665643)) (node (lf 69823350956079) (lf 6863008546213539004462) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990885) (lf 6272631650169745866760) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854089) (lf 3457353) (lf 8781587025672157134898) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 9150422813661565763608) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704851525) (lf 9371900854828492554298) (lf 5704851525) (lf 5704851525)) (node (lf 16846266603) (lf 765688906225369100) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159251) (lf 1116999919636250640) (lf 9445804952201567518828) (lf 12282159251)) (node (lf 102816619585683) (lf 954863182198259740) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 1062965520066510862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 855761998687174670) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 2483134469) (lf 140204310388927) (lf 855774093315112996) (lf 2483134469)) (node (lf 1026919682161262724) (lf 1144030866671910996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 94300641436780481776877608) (lf 12080021544) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2040025) (lf 116011630624828) (lf 2040025) (lf 2040025))) (node (node (lf 7453250302387237781643) (lf 3309867) (lf 1062942977796046890) (lf 7453250302387237781643)) (node (lf 33538124898341) (lf 139647641436176) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691372719) (lf 113261375242286) (lf 106115691372719) (lf 106115691372719)) (node (lf 7315693637) (lf 8707628889501600137224) (lf 7315693637) (lf 7315693637))) (node (node (lf 114910844559503) (lf 3408215) (lf 1071971067906097208) (lf 114910844559503)) (node (lf 131404458746027) (lf 136349643374616) (lf 131404458746027) (lf 131404458746027)) (node (lf 15503843527) (lf 116562057658446) (lf 15503843527) (lf 15503843527)) (node (lf 15906717868) (lf 76969840934924) (lf 15906717868) (lf 15906717868))) (node (node (lf 118757524684948) (lf 107214597963804) (lf 118757524684948) (lf 118757524684948)) (node (lf 64324987412501) (lf 16643981340) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465169) (lf 1153037513016737812) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 9445480644649884631060) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1006706695) (lf 3227907) (lf 9445795905419894161444) (lf 1006706695)) (node (lf 1035923583015338118) (lf 9150269686876188377104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 105015911276699) (lf 954873077803057192) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728715) (lf 1062965523690389572) (lf 1728715) (lf 1728715))) (node (node (lf 25840603766799) (lf 3506485) (lf 1062946276330897456) (lf 25840603766799)) (node (lf 97318390292645) (lf 7600770210677578252312) (lf 97318390292645) (lf 97318390292645)) (node (lf 7084410014100092207262) (lf 109963242962996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 9445777875628221857800) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 1071971067906097212) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 105557411561500) (lf 4362477615) (lf 4362477615)) (node (lf 128107668971721) (lf 116007603994632) (lf 128107668971721) (lf 128107668971721)) (node (lf 140203773452495) (lf 7674728317161321299980) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1946329101) (lf 95668450738216) (lf 1946329101) (lf 1946329101)) (node (lf 134702322458773) (lf 9371720695450234617886) (lf 134702322458773) (lf 134702322458773)) (node (lf 1745107) (lf 950363986120392742) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 1062930883168141332) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 40133852274697) (lf 3293455) (lf 1044926379994841126) (lf 40133852274697)) (node (lf 31338833158153) (lf 7084261372214724771856) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738221977629) (lf 105564659515436) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248755921) (lf 6124949611188743929864) (lf 17248755921) (lf 17248755921))) (node (node (lf 96217938911371) (lf 3277117) (lf 8781695110963702595632) (lf 96217938911371)) (node (lf 26941189349415) (lf 7600833261072361553944) (lf 26941189349415) (lf 26941189349415)) (node (lf 8657575997) (lf 9371810780636921724982) (lf 8657575997) (lf 8657575997)) (node (lf 8121032745) (lf 6493992581253686394892) (lf 8121032745) (lf 8121032745))) (node (node (lf 954846693886673028) (lf 3506553) (lf 8707800059272789360708) (lf 954846693886673028)) (node (lf 97318457409680) (lf 819750793317302300) (lf 97318457409680) (lf 97318457409680)) (node (lf 7315480645) (lf 950367282910494732) (lf 7315480645) (lf 7315480645)) (node (lf 7449747505) (lf 6272631653468280750094) (lf 7449747505) (lf 7449747505))) (node (node (lf 2080612377) (lf 1144009973803499566) (lf 2080612377) (lf 2080612377)) (node (lf 93696104730989123407757334) (lf 7084387480700872769566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 1071972721200316458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955257345633878072) (lf 8560036937906308562980) (lf 113643749955257345633878072) (lf 113643749955257345633878072))))) (node (node (node (node (lf 1597575) (lf 115457138711704186634747998) (lf 8707664933691781955620) (lf 1597575)) (node (lf 29140078370853) (lf 12885450816) (lf 29140078370853) (lf 29140078370853)) (node (lf 66524279136297) (lf 810743593928343592) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 14160461880) (lf 1777753) (lf 1777753))) (node (node (lf 1006739467) (lf 3326245) (lf 801734196187250730) (lf 1006739467)) (node (lf 129205167038635) (lf 9150404794865009737744) (lf 129205167038635) (lf 129205167038635)) (node (lf 69823216705591) (lf 100067235512366) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990887) (lf 7010501413119470108680) (lf 1990887) (lf 1990887))) (node (node (lf 1140957193) (lf 3359055) (lf 130849266171960) (lf 1140957193)) (node (lf 97318524510351) (lf 7822284261949826400280) (lf 97318524510351) (lf 97318524510351)) (node (lf 97926681115941660810297348) (lf 113262583201856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 8560054939110678544396) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 13087408144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8929061900174174208146) (lf 864793387331960860) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858267791) (lf 950352989795991572) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 1062927584633257998) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 9463472261) (lf 1153061708850118846) (lf 1071946878650122276) (lf 9463472261)) (node (lf 56628540153895) (lf 1144050657881211000) (lf 56628540153895) (lf 56628540153895)) (node (lf 34638710399019) (lf 1116992771199516712) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711884953) (lf 129756532932668) (lf 16711884953) (lf 16711884953))) (node (node (lf 3020038157) (lf 3506479) (lf 8707800044979138199594) (lf 3020038157)) (node (lf 59927477723179) (lf 810731499300290584) (lf 59927477723179) (lf 59927477723179)) (node (lf 140200686117039) (lf 9372062977818008420398) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778560549) (lf 8707655911099364409352) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559497) (lf 3359067) (lf 1153049056546455608) (lf 114910844559497)) (node (lf 131403384938639) (lf 774706000279355420) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729259970569) (lf 139651802185806) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960527) (lf 1098955282677432332) (lf 7449960527) (lf 7449960527))) (node (node (lf 1269787) (lf 116559171977244) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 810734797835272222) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 116009483042852) (lf 5436416017) (lf 5436416017)) (node (lf 1117027414004367540) (lf 8560081965106489327636) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 8707628905994274553894) (lf 4764852231)) (node (lf 31338833174565) (lf 79167521783824) (lf 31338833174565) (lf 31338833174565)) (node (lf 138001260109995) (lf 13825065000) (lf 138001260109995) (lf 138001260109995)) (node (lf 1663131) (lf 1044951125986181200) (lf 1663131) (lf 1663131))) (node (node (lf 43432789794823) (lf 3473719) (lf 882802288551755824) (lf 43432789794823)) (node (lf 130303739125925) (lf 810731499300388888) (lf 130303739125925) (lf 130303739125925)) (node (lf 9371810785588483047582) (lf 136351522422836) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040927463) (lf 6124958620587021942796) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801155093) (lf 3441009) (lf 1099005860212703292) (lf 46732801155093)) (node (lf 4362477613) (lf 136347495235612) (lf 4362477613) (lf 4362477613)) (node (lf 7969930299079227113608) (lf 950373879711924232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144045712696983726) (lf 8707800028486463782924) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85837127663780156267462668) (lf 1597480) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1098977826827436180) (lf 7600842271570151194654) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1744981) (lf 1062965521677123622) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8781505944386189901844) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 79791760533807327459983364) (lf 3522833) (lf 1044926379994873894) (lf 79791760533807327459983364)) (node (lf 57728186064937) (lf 900799095143464976) (lf 57728186064937) (lf 57728186064937)) (node (lf 11658630518499585720364) (lf 113261241024556) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 17181671632) (lf 8559919828922833928200) (lf 17181671632) (lf 17181671632))) (node (node (lf 113811198828687) (lf 3408193) (lf 9445804919216218685488) (lf 113811198828687)) (node (lf 34637904994343) (lf 7822203197156533583896) (lf 34637904994343) (lf 34637904994343)) (node (lf 141300197744817) (lf 9371900852629469298742) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835915977) (lf 8560027917512914272268) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 954862087250813060) (lf 3359103) (lf 9445777908613570691140) (lf 954862087250813060)) (node (lf 1466419) (lf 927837185984806940) (lf 1466419) (lf 1466419)) (node (lf 7315431437) (lf 1071972719187050508) (lf 7315431437) (lf 7315431437)) (node (lf 8657936433) (lf 8560027918612425900046) (lf 8657936433) (lf 8657936433))) (node (node (lf 4362330137) (lf 12080930868) (lf 4362330137) (lf 4362330137)) (node (lf 105015642742935) (lf 9371783745845017919518) (lf 105015642742935) (lf 105015642742935)) (node (lf 729111) (lf 116010288349232) (lf 729111) (lf 729111)) (node (lf 1153058410315284696) (lf 6494019616045590200356) (lf 1153058410315284696) (lf 1153058410315284696)))))) (node (node (node (node (node (lf 155655) (lf 8523833451) (lf 8560054952304818077732) (lf 155655)) (node (lf 4362280977) (lf 13087719478) (lf 4362280977) (lf 4362280977)) (node (lf 1107986125593821334) (lf 9371810767442782191646) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777875) (lf 1071972721602969648) (lf 1777875) (lf 1777875))) (node (node (lf 110511187370119) (lf 3391773) (lf 8707718977986822127654) (lf 110511187370119)) (node (lf 32438747504683) (lf 6641611572038928285712) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356244527) (lf 139649520484396) (lf 35738356244527) (lf 35738356244527)) (node (lf 876647) (lf 6493893499862860808200) (lf 876647) (lf 876647))) (node (node (lf 7600842271574581174406) (lf 3547567) (lf 855781789896507442) (lf 7600842271574581174406)) (node (lf 61026184060943) (lf 98966247473176) (lf 61026184060943) (lf 61026184060943)) (node (lf 140750441922736) (lf 7822284280641524072506) (lf 140750441922736) (lf 140750441922736)) (node (lf 1117020816129425608) (lf 747674507984289804) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3691241495) (lf 3506559) (lf 8781713156148537688168) (lf 3691241495)) (node (lf 92487031301390908245950482) (lf 864790088797028380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12249124504285802430476) (lf 950352989393338382) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13577380159482921353264) (lf 7231871352502177021966) (lf 13577380159482921353264) (lf 13577380159482921353264)))) (node (node (node (lf 1597587) (lf 141304358985967) (lf 855774093315080228) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 13423108168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 66524279119913) (lf 11677319208) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973286937) (lf 129756532932664) (lf 5973286937) (lf 5973286937))) (node (node (lf 11476770955) (lf 3309863) (lf 1062942977796014122) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 102264245534736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 69823216672815) (lf 102266258800686) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925283) (lf 747672308692598792) (lf 1925283) (lf 1925283))) (node (node (lf 3288473609) (lf 3539279) (lf 1062953972912341048) (lf 3288473609)) (node (lf 105015240155279) (lf 109961363914776) (lf 105015240155279) (lf 105015240155279)) (node (lf 1026937276495052932) (lf 113263120072776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 7231916387398939181068) (lf 1941613) (lf 1941613))) (node (node (lf 31337759285257) (lf 954870333587488792) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638579221) (lf 12885426204) (lf 31339638579221) (lf 31339638579221)) (node (lf 936862535504150670) (lf 950363984912433172) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13724918087124272316468) (lf 738671706507608084) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 11074117765) (lf 8658083905) (lf 9002866882067200196644) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 684626310882066448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576115755) (lf 954865381221548072) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 1044939574134595646) (lf 1007691) (lf 1007691))) (node (node (lf 774698310208405636) (lf 3162419) (lf 9445795908718429044778) (lf 774698310208405636)) (node (lf 33538393350157) (lf 10200776728) (lf 33538393350157) (lf 33538393350157)) (node (lf 105015911243935) (lf 102266661453876) (lf 105015911243935) (lf 105015911243935)) (node (lf 16443613413) (lf 1098953083654176776) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845489248239752) (lf 3514795) (lf 1062953972912341052) (lf 936845489248239752)) (node (lf 8781505959783715651726) (lf 1116979577059786780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 950336496316022792) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735087) (lf 1044912086343712780) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671579275) (lf 1597468) (lf 10671579275) (lf 10671579275)) (node (lf 64325524299797) (lf 927828389891735582) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027448465) (lf 1062965521542905892) (lf 14027448465) (lf 14027448465)) (node (lf 8523817079) (lf 9445534687845413175316) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 10134610055) (lf 3178765) (lf 8560081975002093977638) (lf 10134610055)) (node (lf 57727649128487) (lf 864770297587531792) (lf 57727649128487) (lf 57727649128487)) (node (lf 1126002723126591642) (lf 16643981352) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 1071984268823871592) (lf 6241820701) (lf 6241820701))) (node (node (lf 113809185431691) (lf 3277113) (lf 8781505959779352690736) (lf 113809185431691)) (node (lf 792728653582860428) (lf 927825091356852248) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4362592317) (lf 7822257256844736544822) (lf 4362592317) (lf 4362592317)) (node (lf 16040911047) (lf 8707502790911056789516) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235091) (lf 3277173) (lf 1153052355081388092) (lf 117108257235091)) (node (lf 4362477585) (lf 837764092583575580) (lf 4362477585) (lf 4362477585)) (node (lf 1663051) (lf 950340894631034892) (lf 1663051) (lf 1663051)) (node (lf 8657952877) (lf 9445777877827245113356) (lf 8657952877) (lf 8657952877))) (node (node (lf 105014032031887) (lf 837765199141748782) (lf 105014032031887) (lf 105014032031887)) (node (lf 65424767508531) (lf 9150395795362336374814) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762089264516544363790356) (lf 116009885696042) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926621122617) (lf 9003074038853966594068) (lf 70926621122617) (lf 70926621122617))))) (node (node (node (node (lf 1138821) (lf 17114816755) (lf 792723698129174564) (lf 1138821)) (node (lf 352291) (lf 954870335869190202) (lf 352291) (lf 352291)) (node (lf 31339772813353) (lf 113260301500446) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728711) (lf 950363986925699122) (lf 1728711) (lf 1728711))) (node (node (lf 110511187435657) (lf 3490079) (lf 8781695105466144456742) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 95667175669776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356211743) (lf 7822230230848925761582) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 666607515668217864) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140973581) (lf 3375433) (lf 1153019369732145202) (lf 1140973581)) (node (lf 34637770711055) (lf 100065759117336) (lf 34637770711055) (lf 34637770711055)) (node (lf 1630403) (lf 7822347331036307374138) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 9445480640251838119948) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893319) (lf 878304191582781456) (lf 9445804950002544263272) (lf 10268893319)) (node (lf 133602945179827) (lf 837769590141796380) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465414) (lf 116008006680590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 792711603501269006) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483101701) (lf 141304358887615) (lf 1071946878650089508) (lf 2483101701)) (node (lf 810742502000967812) (lf 13826023502) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 66524816023577) (lf 900818886352863272) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885013) (lf 104459175182396) (lf 16711885013) (lf 16711885013))) (node (node (lf 13624270987) (lf 3195179) (lf 882798990016872490) (lf 13624270987)) (node (lf 33538393350187) (lf 116557896908816) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115691405487) (lf 9371810776238875213870) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 9445480638052814864392) (lf 1876069) (lf 1876069))) (node (node (lf 114908697059469) (lf 3473749) (lf 1153029265336860728) (lf 114908697059469)) (node (lf 96218744414351) (lf 9150539907251877609496) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893181639) (lf 136352864600136) (lf 13893181639) (lf 13893181639)) (node (lf 15906717924) (lf 9002803818478277361676) (lf 15906717924) (lf 15906717924))) (node (node (lf 119307280490633) (lf 13086556188) (lf 119307280490633) (lf 119307280490633)) (node (lf 64325524299827) (lf 1117005965339246620) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 1062965520469164052) (lf 1712209) (lf 1712209)) (node (lf 136905641320629) (lf 9445471637450629873684) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 13221798021) (lf 17249067201) (lf 9445777891021384646692) (lf 13221798021)) (node (lf 127005338427527) (lf 6715299469142098378768) (lf 127005338427527) (lf 127005338427527)) (node (lf 94905178124558541550665754) (lf 954868679756480552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810635) (lf 1098994320306765886) (lf 1810635) (lf 1810635))) (node (node (lf 94567463469188) (lf 3309875) (lf 96761050234928) (lf 94567463469188)) (node (lf 59927477723173) (lf 6715326495137909162008) (lf 59927477723173) (lf 59927477723173)) (node (lf 140200551833775) (lf 105565196386356) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443547813) (lf 1152996279987961864) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403094675) (lf 3260771) (lf 1153029265336860732) (lf 10403094675)) (node (lf 26941189333009) (lf 98959536488476) (lf 26941189333009) (lf 26941189333009)) (node (lf 128107132035269) (lf 950352988990685192) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773485263) (lf 1152998479011217420) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 837756402512576650) (lf 10603487262) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 99517816152213) (lf 1144001175226744862) (lf 99517816152213) (lf 99517816152213)) (node (lf 696403) (lf 950357389050527782) (lf 696403) (lf 696403)) (node (lf 17114800375) (lf 1153002877057695764) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 91263492096038) (lf 13356032135)) (node (lf 31339370061861) (lf 711647908646338576) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738222026781) (lf 98967589650476) (lf 35738222026781) (lf 35738222026781)) (node (lf 1040479) (lf 1153055659186454644) (lf 1040479) (lf 1040479))) (node (node (lf 96217938927759) (lf 3178813) (lf 8707800048277673082928) (lf 96217938927759)) (node (lf 1062944631225090188) (lf 1143997876691861528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 35738222010417) (lf 7600923349557583544374) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266164902) (lf 9445399575458545303564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136316053) (lf 3424633) (lf 8781587032269226901566) (lf 117110136316053)) (node (lf 106114751783057) (lf 11543085084) (lf 106114751783057) (lf 106114751783057)) (node (lf 1053955576127045770) (lf 950357387305697292) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449944145) (lf 9445804899425009385484) (lf 7449944145) (lf 7449944145))) (node (node (lf 104464276209806) (lf 1116988376039227438) (lf 104464276209806) (lf 104464276209806)) (node (lf 93696104730989123407855654) (lf 9150404802561591132190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 950373881993625642) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950943288) (lf 6494001601647080685604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))))) (node (node (node (node (lf 1138823) (lf 16846250171) (lf 9002803831672416895012) (lf 1138823)) (node (lf 1400995) (lf 927847081589628992) (lf 1400995) (lf 1400995)) (node (lf 35737953558553) (lf 139648580960286) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 1062965522482430002) (lf 1630359) (lf 1630359))) (node (node (lf 900803498022609030) (lf 3227941) (lf 7010555475006696325162) (lf 900803498022609030)) (node (lf 96218878664843) (lf 98965710602256) (lf 96218878664843) (lf 96218878664843)) (node (lf 69823350956063) (lf 7084369475098456277038) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876163) (lf 6493992579054663139336) (lf 1876163) (lf 1876163))) (node (node (lf 3288473615) (lf 3375437) (lf 104457765879864) (lf 3288473615)) (node (lf 91277957943850287122137102) (lf 102264782405656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6778593349) (lf 136351925076026) (lf 6778593349) (lf 6778593349)) (node (lf 15906726091) (lf 765688906493804556) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546503) (lf 9663963152) (lf 9445831973799331790956) (lf 10671546503)) (node (lf 6863008549520194945170) (lf 1116992771199516700) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644899552838074382) (lf 1071972719321268238) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 1044913185855307790) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 1153061709118619886) (lf 936838887815741476) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 16644333688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 94300641436780481642561560) (lf 837769590141796392) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1777817) (lf 116012436029500) (lf 1777817) (lf 1777817))) (node (node (lf 1155085) (lf 3326251) (lf 1098971775351881770) (lf 1155085)) (node (lf 24741897609229) (lf 711652306021744664) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115691372703) (lf 116559910174766) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315693605) (lf 792708304966385672) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316510998665) (lf 3424599) (lf 1098992666072973368) (lf 97316510998665)) (node (lf 131403384971407) (lf 9372062965723380514840) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893165191) (lf 9371900865823608832078) (lf 13893165191) (lf 13893165191)) (node (lf 130307833233580) (lf 1044912086343680012) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 972861642219094152) (lf 102265520603164) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33538930286629) (lf 1144050653250650140) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436465225) (lf 950350791846445092) (lf 5436465225) (lf 5436465225)) (node (lf 134705544077493) (lf 765693304271880212) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 6494019617145101828134) (lf 2617319431)) (node (lf 1035927981061849222) (lf 83572547584016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015911211163) (lf 1117002666804314152) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 1071972722945146948) (lf 2056403) (lf 2056403))) (node (node (lf 43432789811215) (lf 3359031) (lf 1071953475719856176) (lf 43432789811215)) (node (lf 97318390292621) (lf 9150296712871999160344) (lf 97318390292621) (lf 97318390292621)) (node (lf 9371810785588751548590) (lf 9150512901047276126260) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7449944167) (lf 8781713103371979554824) (lf 7449944167) (lf 7449944167))) (node (node (lf 1220629) (lf 3211631) (lf 1098992666072973372) (lf 1220629)) (node (lf 3288719377) (lf 109955994943516) (lf 3288719377) (lf 3288719377)) (node (lf 119311039013001) (lf 116007604027400) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773452463) (lf 8560172032700990390284) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4093878293) (lf 116559171977256) (lf 4093878293) (lf 4093878293)) (node (lf 99517749035156) (lf 6715398556030482104350) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728707) (lf 950367284655325222) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 1071938082557100052) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40134926016521) (lf 3375377) (lf 1062940778772758566) (lf 40134926016521)) (node (lf 57728185999397) (lf 86871082516496) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738221912093) (lf 9150485875051465343020) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752254075088) (lf 6493884492663606050824) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 113810124955787) (lf 3309885) (lf 9445777897618454413360) (lf 113810124955787)) (node (lf 34637904994347) (lf 94568200896536) (lf 34637904994347) (lf 34637904994347)) (node (lf 4362543153) (lf 109963377180726) (lf 4362543153) (lf 4362543153)) (node (lf 7047028777) (lf 738667308461096972) (lf 7047028777) (lf 7047028777))) (node (node (lf 954862087250813074) (lf 3187075) (lf 8781587035567761784900) (lf 954862087250813074)) (node (lf 864788446912544912) (lf 837765192095219740) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7315529797) (lf 950373879980359692) (lf 7315529797) (lf 7315529797)) (node (lf 8657936489) (lf 738668407972724750) (lf 8657936489) (lf 8657936489))) (node (node (lf 2080612369) (lf 1144021519413788718) (lf 2080612369) (lf 2080612369)) (node (lf 105015642841255) (lf 7600896314765679738910) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1098994318964588586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956283625) (lf 8707610890496253411364) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 1204363) (lf 115457138711704186634616894) (lf 8781451909986754379812) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 13087801408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 66524279136281) (lf 819750793317302312) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 116011227922488) (lf 5973385289) (lf 5973385289))) (node (node (lf 2885787659) (lf 3162407) (lf 8707664936990316838954) (lf 2885787659)) (node (lf 102816082649227) (lf 100065222246416) (lf 102816082649227) (lf 102816082649227)) (node (lf 34638576082975) (lf 9371765740242601426990) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547))) (node (node (lf 26939175837705) (lf 3408207) (lf 134148203708472) (lf 26939175837705)) (node (lf 131403519221931) (lf 9150449835259330035736) (lf 131403519221931) (lf 131403519221931)) (node (lf 1026937276696404162) (lf 9371873836529263165504) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040943787) (lf 8707628891700623392780) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 107212584484888) (lf 1253401) (lf 1253401)) (node (lf 8929061901273685835922) (lf 1116994970222805020) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967695) (lf 950356288330924052) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 9002947934765865107470) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 1148555360443678910) (lf 1098968476816998436) (lf 10000343173)) (node (lf 56628540203047) (lf 17046986878) (lf 56628540203047) (lf 56628540203047)) (node (lf 33539064487979) (lf 12214255656) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 130856044576828) (lf 761931) (lf 761931))) (node (node (lf 3020136461) (lf 3522863) (lf 8707908131370195288106) (lf 3020136461)) (node (lf 59926403964941) (lf 837753097467166744) (lf 59926403964941) (lf 59926403964941)) (node (lf 140200686117023) (lf 139649654702126) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906709733) (lf 74770817679368) (lf 15906709733) (lf 15906709733))) (node (node (lf 792713258540826760) (lf 3391835) (lf 1099008059235991608) (lf 792713258540826760)) (node (lf 131404458745999) (lf 819741997224149020) (lf 131404458745999) (lf 131404458745999)) (node (lf 99135754527527676485877828) (lf 136353669906516) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960495) (lf 1152998479011184652) (lf 7449960495) (lf 7449960495))) (node (node (lf 2080612379) (lf 116561319460892) (lf 2080612379) (lf 2080612379)) (node (lf 64325255864357) (lf 819741997224230942) (lf 64325255864357) (lf 64325255864357)) (node (lf 663569) (lf 116009483075620) (lf 663569) (lf 663569)) (node (lf 9150688575524852891828) (lf 8707655917696434176020) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 792724797640802342) (lf 9597689991)) (node (lf 22542605918217) (lf 774698303697944592) (lf 22542605918217) (lf 22542605918217)) (node (lf 855786745484361882) (lf 1144027563506122792) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056347) (lf 1062965524495695952) (lf 2056347) (lf 2056347))) (node (node (lf 43433863667727) (lf 3506487) (lf 1044931877553012784) (lf 43433863667727)) (node (lf 130303739125901) (lf 819738698689347608) (lf 130303739125901) (lf 130303739125901)) (node (lf 9371806279240076607646) (lf 9372062981116543303732) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16577798375) (lf 6493893502061884063756) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801187861) (lf 3457393) (lf 1153049056546455612) (lf 46732801187861)) (node (lf 3288702993) (lf 327708) (lf 3288702993) (lf 3288702993)) (node (lf 8560226109437932765320) (lf 1044951121154342920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1076488969238724782) (lf 8781587004781436207116) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302559) (lf 11544059948) (lf 1302559) (lf 1302559)) (node (lf 134152566636692) (lf 7822203200455068467230) (lf 134152566636692) (lf 134152566636692)) (node (lf 48933972254741) (lf 1071972720931880998) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372063017957968363702) (lf 8781587009179482718228) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 79791760605864921497911300) (lf 3178773) (lf 1062940778772791334) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 9664004112) (lf 57727649128457) (lf 57727649128457)) (node (lf 11658617006051033448476) (lf 9371873825534146887724) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 17181638864) (lf 8707493781512778776584) (lf 17181638864) (lf 17181638864))) (node (node (lf 6420178585566483398790) (lf 3440961) (lf 97860561862706) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 9150368770466037219352) (lf 26941189316623) (lf 26941189316623)) (node (lf 12953567408) (lf 136351656640566) (lf 12953567408) (lf 12953567408)) (node (lf 136904835899593) (lf 8707601870102859120652) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1237015) (lf 3383707) (lf 9445804930211334963268) (lf 1237015)) (node (lf 32439284441139) (lf 954858784151683100) (lf 32439284441139) (lf 32439284441139)) (node (lf 12249124504285802479684) (lf 1098994316951322636) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7315529777) (lf 8707601871202370748430) (lf 7315529777) (lf 7315529777))) (node (node (lf 4362330129) (lf 13087703092) (lf 4362330129) (lf 4362330129)) (node (lf 135802505322663) (lf 7379562407478526738462) (lf 135802505322663) (lf 135802505322663)) (node (lf 680007) (lf 116010288382000) (lf 680007) (lf 680007)) (node (lf 1121531563521933528) (lf 765702100364902436) (lf 1121531563521933528) (lf 1121531563521933528)))))))
set_option maxRecDepth 524288 in
private def p33766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c1637a87f2a4d70e2c93553038f9e20e2980c4cb24d14bfe0c681eb037206d407192fea363419c14091b0a5ff059497448bf920e22fa97ec23b07e94bee4c288bb92c222ea2f9c5d50be54be697587f0a40305c40b48028880707240f944018802186420148af915e48041b452f783224bd631881b4a5e719443298462a4c3131493052f18b3e0412977c653252d4bb604791bca5d746ec4b652e98112020c01452e78c7606d2972c44f11b24b8e4bd88eaa5c3173c28a85e4a5bf00f406548d792fe235a3a8c75125b54b76947896a926725fc4998604a5b71f543ec86ac920b241c48252d9930a248e4b08922a3471f2420991a282970fbc1fa814b07114b5e30c81eca5ab0dfc0dd52d38996469a2f9c16f0be54b4631286f30fe54a6e33784ab25354b3e1c583daa59b1b8c38252cb815200a2964c7d30ff94b1e3628230a58b12dc962805f03e14b1625b929924ce4b0e0e28028a58312c48d351d98baa476295fc1c703d54af60f592bb826606e246dc97111b54ae63e887cd0d5949b6936897c92cb25a44b252b7897e20e432f81eca56b204440786aca56701140b992b1803e033a957c813099620fa956c5d50be517be2ea85eea55705441cb4099832e14cc30d4097812e003404c52a98dba4a9e35f8704a54b1d443ab86aca5471ebc3d986aca5430e2c22f529f86fe441a94ec63d03694a6e3a38820a53312dc94bc19903d94a5631e926ea527071c07181ea91c3241c47052918e320a92947c97f12f94a363e9819925170e2c20252898cde1f2c248881ea50f19bc3e584a9103d4a0e317866b25054a162978562a507214433d52818a8a24ae495927f92f6244293ec63d24e549ee2618199234d49e64bd8980910724ac4bd8882a4ef204c3e7884d096620e293ac6351072194433d5273831a06d2938c6dd106d49be0c881b4911f251c447488792f6221a936c97f11f549ae0c887db080949a60c691a6a4cf071c0f642238076088a932c56d23691bb637686eb0c35498e38f875ca4c3204c92fc7db1071200e10a86ed1005497602280ce910b251c442525b814e031a92cc6bf0e05495e35f8732a4ab0b648f15253825a031a91bc6c70e6d486e0588660a3a7029c8e940d1843248da066c0cd001e03428eec2010865225e90d8896913f18e430d46818dd21c7c8ee8258848318640db40018416238c473897712b2227c44c824304821a040008224a497086492552518d9a1eea927c3230dc6480a60ecc1f183a0e2c61048f592b223d2926c1f71581492e0a883d323a90c260508309051d492627e8378a48f00340b95243815a490a922c8ad1125490e18e82a4a483076406045318a62158a91fc2d7054d48f628585e30a3917ae2f5817aa477086434d86a304b200641cf523983b648d291bc017003e096434e839ea46b027408880c0a46718b430d52318d821c12401c06f04ad1c76026871c8ff71fec3058802a45f07340e58028a45b083c21e84e523dd48ae029802890d325e443452298d461cba913c12106d14896351875ca44704441b452218dba482a90fc20d07ca0e1290ec89f12ee23041b4521b92d223ca90cc1e901fd485e02380cea42b029c06748c792ee231a909c1d908f5484609080c0a41f1c34397520d80de186a905c82f0eb9482636e8704a40f1b74381490b9216259e4ac8966a40b47b423e45278a1a149a901c06904a948064bc88c2a3ff094412980170d360aa28fec977113d47ee109804f0da208d2451c6dd0fee1c0a42bc8571145254e45b885d8d1e21744a951f98a1e01ac2d186e70a7147de387828ca3eb22848f9c979115d477e109831923e608cc348869323bd47ce006800f04aa1a6c15251f18dc61c0a466c1490705216642c88cca3df076c04f82bb08f60a2c8f6c8ad11dd47ae4568866a3d3143402786d10a45479e286804f0da214928f2c50d009e1b4429348ad92ee22b28f1c7190e6523264bc88c8a3c308440038053070e0f8412b51df84aa477600b82a4a3b71834204486f928a21ba8ecc66b0be5475e2788ba6921325a448451d58f2e0e728e9c31b05414746109804f0da208ca8ccc969112d253642b894d0d1d1ce6335862b0cf11cd639a86930e71041e107805b06120912082c105002e041a8c9c42d083210bc56f5191883a10c4584518da31a464c8c48767232146368c9918c98ef16ec37991809833306437b8c76a327464c3bb87652331464e8c9876d232d302e056871905512f164b7897111fd1c2e3858bc50dea302a8e7c973122b258448a4bcb8c66172433c470b8dee1bcc5e547098e161a4438451cd8baa18ac30d51cb8e3e1d7a8e4c453073e1a8c15451c78e420a928e2c4672387205c40a86aca38346b40f98565838e00a22afc5650c12157a38ec50d0bda1b34293471b8e3a1c6c33051bf8c7606da8dec63b037146ee4bd892a925b071c05a4925925a25c4444485f90be24928dcc29508c946de29785aaa36b14bc2e185a6a367204c41d51b19d4a3adc1358ebaa35f1c7c15447638d3a1a8c3cd875f107d1d863b1869b0ec1118631e81b883770704238844e836306ec30681b088bf118432f845ea35b064c0e281f2a3570cf412c51a98d821c028d3c1c903d94696206848523470dfc1f851a186fe11ac1e6519f8ede1da48ac40a9814a02a4330519d82a20e6a8cdc0450191) (ReplayFast.packedGroup 6 0x4f9697587eca7a3244c49b854302fe4f429f1c93512e94f8636091a927bf1a743dd53dd8d9a147a9edc84b26454f663ca87baa7af063c04953d5902620fa9e9c19127a301cc0dc53cf8a5e16929e6c19103714f2e37a84270fe94f2619b91caa78f15a449d479d8f9a1e72120c60b04814f160248520a78714ac92640ed81da00a29e0c0f501f200a24a3c069128d4efe37c9334a77b1f3c41b53bb82ae01cc0d853198c124c629dcc61903714ede0c681b8a76b1cec41f53b38a261e7c2f753b189a207b29d7c923130a208a940c5150cca4a042f352f9a5f217a29d6c66f03061f2c49a898710394eae2c792d91039032e05180caa75306643ed84d108094e9e3ed84d1107d4e763e3939ca74b132c9d1c81310714e86491888ca73f1d1c410539d8e8a20729cdc61510014e66323881c853f0a7c23246778c5619da40bc81724854e5e00f8172a72b1514495c92b0bc94d569aa85e48b431c6c2d0856ea667107c99953938a5616429c8c0430a41066e30b85a6832b066c0ca538f81ce49929c6d2d90b1d4e2e28a85e70afe4e2648d892ea70f068c76253858b2a4b6441053498cca14549a485e692c7217c4b1527f8a7e49fc2bf5383829e07aa9c0c19300514dfe0f581c909ad4df6429867ea6f71b3429147c3a5d617923dec7c30d2a1ef29bcc19302a9110e221893a9283216c4a0535b9012207a9acc6c30a454c463b2858ea58b4b143f6530f8de61512368c04f0da208da962c6010a7d49362b4858ea4930e2c200523f923a163a916c04d0a4547fe3a384a7104547de3a2858ea3df1f4c3ff51e1807e010c2f851d383364726032861a8cef19ac33b4195832a00a248bc57f0b1e247448b51ab8c624d628d0c843261d46460cc92c492ff08548f0497b841e47ba4bcc7cb262125de0fd924c92e30bdc916496f843247224b4c40d234125861e3935a84471af41114959842e47fa4aac2d723a5254610b923e861308341844681842e1a024a7c3292491252e2169190919b08444664949841e47da4a3c21523550e1e1088386870b08441c2438984220e221c1c211070509161068244849308341244243841a090a147c20f051d0a2e107828a8523083c148428d841e0a32149c20f05251476285851c8443082c11042278416089a2c8c66d0b2117a62e785e88bcb173c2f2481f8cde207a0f2c67103c920863378820903b19bc40e48258cde20922cbc66d0b2d165633685948b1f19b42c745938cda164a112c20b0449087e105821e927b251c49e4935928e24d2005c969001522064b4888090c725a443148e592d2239249fc979127d23c64bc88f0912b25e444a491b92c2246a43dc96110f522ae4b088aa926f25c449b494592e225ba49cc97b127124664bd891891a725ec469493b92fe24ea474c97f11d122e64bf88b891f323e44aa490d91f2243243ac94510e921964a2886491cf2564473494392ee250a439c97710e51a3e4a7868e92872524347494192a21a3a49fc94b0d1d192e4a0864a927b250c325493b927a192a49cc93f0c95181649c8604926f24dc30249359276181242ac9350c09002e42a800a848f0834123537788a60a8c35182a1003e0e729bac18d03d9208e3378822a67718f499d52ab84324aaa921c2172485480e10a92029817085c60551d5843247528e3c217238d46be10b91ae846f084c11b4235842608d228fc50d0a3d149628685248f3b17643ce41558bb60552118c213046108ce1098232845f084c1174257842a095a12cc21504b10a8610b82a084ab085412a4253842a094a128c21504a117de2ea85f68be317542f845f58baa17d22b7c5110add14862868520814b02948cd45238a1a148a29cc50f0a710aa610b82a88547085c15142a7842e0a9a152c21705490e7610c839c873f08641cf439b84320e6a1cbc219072d0e6610c8398a33b08648ce537383221182927c215249d477e16a91dea6e318cc33d536f8c6a19ea9b6d29300514dae07793698392131c0f75367807a02429b2c4d125dd4d8e36087b926c31a7438152718fb249c29afc61903694d76297861aa6b70f041e49024a6b306d40dc816725d14d5e03993558a2615729a9c5e31c114d463278678a69f0d943c4534d811e06348de52e18c3e4b8293fd27f12314d2e0c881b6a69324ac29f40e381c603a401453478c2e158a9a2c16f25ed4b1e10992c6a68749b427d53418dea446299fc36309f5244e4b8891292fb1fcc4b5897f0cde25f440f48cb92d2232a93cc8090cde12743e5881e91d749e4475533d80e6118299dc7d310014ce6404849d25a94cde0a281eb010602240e28564a66b1074999c7c90fe54cc6268925ea0e708ec839532f923a243a996c0fd236d179e2e785e6a657256c3c453298a56150a3c5c78b12de25c44ae532784260f62992c8010dc2186a991c7cf0ff94c8628a853ea6370f6498d83da90b7002c4a2885aa4d71314935531f8d7e1ab298ec2811d454c6e0258232a633185c0d9531781763c0a98ac0f323694c4e3f9874526134c244b94931928e24c2483c6370cf521f6483887c80d701ac081491d92fe247295dc18d25754c3e33787c7261d4c369868788a523085c9485311894e4bf2987c7470f12208c986d28f12b517f62fe85fb07e94c2e2e7862102be1e9433385e8a6131e244afc96112bd4c1e30686190ff9)) (q (ReplayFast.packedGroup 6 0x1ee2220c441088554e635d878f0f4d54de24b849109162faaa27d44f018154d600e86acaa6721bc060553180ae5482a97c6e904a954b622383e3070954ae1f48242aa531c44147552780be040aa92c0630051548e0d4807aaa431b6c1224a758e225022529ca5314ea07d4533551f815a46baa8ec3e5187d546e0d28ab8aa330284a8bc2f9281350241b455158dd2480a768c035043d3a7631e88008c070ee41de903e87df0fbc13b82751da10fbe82182811d390fb61f7860307d9544e056832f05495026a04828eaa230cdc152550f813e0bd4147546589765192a86c8510cfe04f4284550b8e962082a84c7c710862072a83c36f09fd46a63cb839a8f5b1a743d691a8a7e71a94a5193f30eb507a60f48506a94f00f409594a6a03b541c1de83a72039541e81683b122015416389872ea9c701840d694e28aa7154c36180430a49540e35f86c70ff154060a780ab00514e7e404939ea9ff01a43ec54fd833212dc0f854fb8e8a47dc3e593aea9f318c4044816d036553de792901105a24382a7ac2a30552029c17854f38f1e487aa78c0430d86154c29154ef8e321b2c16e8732a42f0b6c90b54ed8476129c83854878f8e521aa75c6f5083a08ec83a54e9863e0a92a73d4e520563fd41348e9ea9cb539412e82751d555396761825f20e952e637a8b569d4b1bcc6174e979d2e09cc133827f1d253a5e74b827904c23a9274bd4b91d2d306660d86f51831538e01f8094a9c30f7ca6fc151073d53762f18c60a9b7078c38554c3a9b6530c78b82b91df1530e15f94c2a9b73d2481d82b721695366a6c82bb059a4022a6ccf1f056a3bfaa6bc2bf22a55356096813b0b4d534e006801902e9534686182b5209d3d060118015019d3c667a08f1921760aec7a94f19857a0b4c78c4f41a28e42b415f8f40a99f073c33054cd8082532e3658232a9933cd43f58f4e99870cc41294c2b99861bd461554c78d9e08c2a62c0bf017a2992a61c2d120015306023822ea147178c85154bf866252eaa5ec31f29771c7c15154b984da3fbaa5bc01f02f552d62f7817aa9671b2c11854b1808a05eaa57c669017e07724a3c6e9128d52b6335862b0cf51b7e36f87de902f0724231845f102e07baa55c04d00514d6e3e3935a81ef03ec07b8028a9530124a53c0a301915296025804f0be1528e34f86a50ebd528634c80130d5605cc3dd92aca93f1b74380949d8d261d7a3ecc2590fb21ba441f549b8e5a31baa4cc6470b1d525e4c2892323ed5246315866b291e1e5c8ce9490a92b1b1c3dd54938c5619aca46c5ef291a4ab2a48c7bb0d9a17c2a47d2ad0bde0544a46c04d02e5522e328865308c9522614a82e8a90f1fc496e881ca90b003406454838dda09622b6c617032e169c2b68028a903129c9c6547f808a01242f8538d8e9614ac2b4938d1049038ea3880e2a8fb248c30240e381c651eea3881f103de065c2b25479a5b620f2072c0e501d600a2a15c047285551de05181028ea320e43a8883aa8eb07240f754738c1a185c2b05471838a064c0f65379838a4de2a37c49b030e23540e188df111e0792a36c4b103dd4ce60c992c0879b4c2c0af847106fe0f32475d33911d649e2a35c03d019151a62b48592a8cf0a5422f538b8f360e6a9c0c197270147de2dd85690a5647da988c5bb0ad24c449c5546581de07baa31c1f518254b961bf849b25ca2352a30c5c70cf94ade42792b6a8bf060c0c08b3ea8bb1f243e38b9a9a6f34dc3a48cb8a56f4b5c33d860b0c1a4ada9f1d3e30fe5516e31985c90ac551664218ab4a5af194c32884bf25ae12fc41c5457897607c2a2ac201152d514e31985c90cfd514607e81ee91ab061c46a540f8ade19828d1c0df281e079246ac49b2345042608485c701fd0f3646a83cca89f4664435544d8f921f1c680544b8c1a19eaa22d445289a512c84a82cd1e21513615682c305823c5aa25c2b5056e3c92a22d44520223bd415d8ffca88b511477982c72001512615682c5058242d2a23c2b505724382a22c2b1055e3be20cec14d0339510e02594418d9e08daa1fd43f095612845f5543f97ae128c64a543da87212742548bd8a8771bcc8d05439894a12642538bfca86f19942b493490eee4e2aa1ac82328674b743f9455591c220922a4c5550a92186aa18c6e10dbe186aa16d42d0b4d50be2dd9280a85b0cfc2d24897912e1202a15c6cb05ca08daa14ccfb182212a46a0541f960a507c5f354278f4a199497c54258a2a179aa11c7a5152d33f63e387c919f9508623191c708bd507e0fd8a94a523028417c828a85bf0b7c948541d982607ec55851b9895e46e2498c29d0d592386470898891ab24c446a541b8f4a2cc2a0cd2dd24f150268f988c282fb50242ad417782fa00440bb54178c6a4b22a0ac61f2715504e3a38822a82302b4014540fa7421652a06c8090942207aa05c0a705494d9e0319366a813010c29354078a221982a02c6cf0f7114062578500a8071bc43c454018dba4ad29ffc8011022203c9fec6dd0d821ab29cfc4a1273d4fee306860b095a4a2a9fcc047046d4fde36393f58e261ab29f9c4bd10714c8e42693228eab204c231474f8eaa1d3c35653f182be4d229f7c1c701ee07aa9e8c6f30c4a1f1c33785690a561d142c7892112464f444c2864510394fb68f081b0a7d714e430d53e982be3f6a9f3c6370369) (ReplayFast.packedGroup 6 0x24fab04c629085e1fcab03c5690a56579ab02c0a70051580e80a943f213544463e487c719e9442666787a51a413e767028e650ee239aa7c6cf9d1efe0ad47c6509fa13e42ec888843f228d427e88490b50876427a884c447087a4422862d0a70fd24312b00c50f0bae186a3c3c72d0f0d57fe06180c500511f0e31087c2a4b3496435f9534abfb0c94190883eabf70c6c18c8408abf30e440aa4f2f8c0e184c0d94ee99e5e178c774415583160552afbc6070c2606d29afc60b26bd438e0c78070a1bb086410a84069f77437487185e31f75434686884f109d613dc86d50d1abee43442799116abef13b427390cea287450c7e785e3225d52e6299807097e712245f954278ac615743618526a6ab017c989c03d012548fe6c6861a937b2604971844e9257173c33289388fe326f44df80288fdf1bcca5c45f98e8a1fbc3c485f9247e256a3f7c7c726251e8e495853e8d1f1e8c3d0838910b21a3a2bfc6210f4a509c3f8815712da06cc8dd861726a9145e2dd872b0a2e15fa2fdc7ef0bf61fd2afac5bb0de64a02af9c7c72be31d149e5c82325b251a2984c7a50c420d8c37a930927951f0e3e187f4abdf0f7c1eb8797073d57b64e889d3005157ae0c78087036557a626391a6a89707bc0f886532895579e3e388090e8a4eaaaf2c6710ad214ac29f890f123a24cc0f0859086bb11b41ae84faa76b18cc2e18678927714ac2b485cf0cca145429f890f123a24ec2c788052769578e0f881ef0c1a194c33c55e1891612145cd55df833213340f855dd8b8e576c3048678abb703cc3ac85aaabb34ab42f6879f0a261fd48e7853eabaf171c33c86090c1a169c32e81eaabab1994a1255d38d42085410b86a70eb60d0a572c6f50de62b925f9c48509162fcaae8c5132b714b960e192e4a85f187ca1752818c3e4a029a4c61f2691573e09e837aaa1f0ac4a8748a38d82228aa79c3a929e547fe3e591fea88f064c0f546038782180aa1fc2ad288d50f6a1f881b28794cce314933292ef07fc4bb55c7908a571a226c6cd0899573636e925899871ba466154e98e3e53a290bc0a7242d572e020822ea82f2144a0b53db8c6a4f6a9d8c1992761088e105822292ab085c4aa468186621a023b1c7990ec557260c692c08bdb18ac2f6544387aa510aae3c80909165702ae2c19127cd570e3a29499104157063e3881ea467175491945a18cc202bc2d0454780ca151c29c49178ad2245aadfc3df07ae1e5c3dc55bb839207aaadbc18d03724a4c974517b8bae143c31e87cf0c353e7e7cf917b07760f14816517ba236458c1df903aa0a71cb44f04f9fa27e414c1db91629ec7035c7cf477dab763d8cadb877d109e45eaadcc62b0cd617baad6c5110d4a143c34f85c72b5a169a8bdd3f32b7245ec51955b98cd656c4adc53f38a1a143c34f86970c661724381855aa2f7290451c850d0d4a1a7c34b8701145216ec28a86f322e6171c517875b0e8a45ea3bec50d0d3e1a5ca5694530e0228e45198a290de614548bc917d0efa1cb4874837113c13d8e42886350cfe19ec3288f630e764ef4add85c714821d145174f6390a218d433d86510cfe3d8c9f985c72b754fce352869f27e61d6a7b1c8510d3e1a5c7b195bb2b7b514c38255bb933a07dc4e34f6390a218d4adc95b70a1a00540118e9d0c3206e4a8680c91ec656ec8ca917f0afa3dbaaddc77722c256ec7b44f63a2b63d8caddc1d9138d56e64e381f5135556de35286970e5d56d63e7884d1d3956ce25e8506ab63143435486970c6217c42f7816f0f754fce34f87cf109a4fcaad7c63d264506b60d6861aa3074604876876b230556b6079875d0b4956ae3ae85aca7e74fcc41b49f78e921d144fb55a99d3e09a481555a7a9ca40aaad2c63b0ac1568ea3991bcab430dc4284559f8436530c16794d888af115c330559da9ea0ba2acdc5d70a1e40f63ed903cab3318bc2f851038c7a175c28787d3207b064430d501fa03e40f481783ab223940f61d283a32079407e80f9103076e442aacbca2b0a2a28d24a8c0a712a11c56a82872f0e2a20daacac52b0cd2189c28a815b0bce4d24494891d26213a5e74b94e52b2a40ac13d8e9eab2b539480945ed8cd617c2226c5ed0a49112e226864908954ffe31a884b0f9e4f6c41e93ff10715446056871f2a21564e4208508a83318a4a0c933287e718a43e481832666107c4b588d707e5564602486c90a4d563e37186c50466003412a558d834a2aeaac5c2a10546003cabc42df814e0b7aac4c219042e119aac3c7250d594d9e09b9366ab0b018c04855838d360a92063c139018d56069368822aaff085c15386a5005155f600980ceaaf71b1411954cb808e532aabcc693046555de05382a0aaeb1b14ab9c047046555c69228ed0aadf1b8c129556d84e60b0c60d556b90c622c2ab4c6c52acf010411955659136219403d556390ca226aa9ac69b0e65093e14c8297049e54d412b556183ea274a91cc0332471557e2ac8092aabb12d427f555b834a2b02a27d44f044d093e34f824f005155663718256aaaf018c02f8344aaab1b8caa9c06304ad5546387828eaa9f1d1465a554d8dd2094aaa5c86f11ed55260348250aa8f00fc04955338066076ca99554580c60952aa1c06304a155063718254aa7f54fc5e784a5188154fe25584a7177d54f61b884feaa770f945a844438fee))) (q (q (ReplayFast.packedGroup 6 0x27144e081e1074213843f0867124de2d7cb6e8b99091e061c027968b17722ecc11e8bad07bb214ca29423d8cca18842e781870f9219c437c87c3277e598c9f1896b12da14b446b928f23760fc4ae09425100e1a3a027c63724de2e643e496dd16be27144e087e110360d8c37a96951766173c31093e3266a14a44b5897311ae257c1f883f506fa08ec11e8729175a1724047945b0aba509c9b1804f07b91ca637a87c32ca614acb4287a10e515a5639c866b0b5e17242e38bad2d2a2ec2b71c05f0051594e3129652adc302240d856958c4a5a52b6fc5c9011e509c30b92ecadbb10b420c8b50a77f18949df41818302061c58756db852a0b9a149c30d05255b665d9851517595a66b4c8d0cadaf2abc28a8aaaabf3072cafc56d5885a106461f56d386aa0d9c54756d182d606c2abcc047014e0b6cabc82a481af32d406b8a8e992b020caff81428927124c64a56cf8d62089ab66c36316b55b2e30b81b8ad930a6c23352c58a2a4b149e156c7a8fe03229e1c5b127855b161b3835514955b0e4298906ad8316dc3c456bd8c4a1bcc29585cf27c557662e48738920718dc33c47ad88ea2e822c7c78912c616522bfc7db03224f542cd861a83c3240c2bf84e10fc25a2c0ff81f914d6163c0fe81f9084a15fc3f086710e7218ac33585c70b5e17245638ba117622eb4244846b0ad21894379852b0fea5764b06892102da2e0c2c887ad03c2451471c93e3099e1f245cc52518be2494495656bb969a0d845305309a3f2186a2c7c58f120707e45c5458f8afe13843f08671084a07fc0fc81fd14d62b1cb4587390c5619ac2d785c90b8e2eb45d886250de61fd42b4852b2bb224842c7816d0b225a0c39d87ad03c607845c184c927aa391c3e293e28feb1bcc31289450fea1804968485f90be240a2bfd6bb26121f843de81ff03f207f43328ba117162b1c53584250f4a11ac31b96bd0b92023c72091570afe1f143e48b9903224d74b5fc5b317614c26b5d930903f25af65d68b8b084a1e943e18b5e988b16ec6225309a61207e40fe8ac6a6134c24b5dc1f917655ae60ab92e6a613199431d81ff03f229ac5c585c91796023c212864d0afe1f143e487c717322ee40c884c526ba2d7c98493d4ad6f0a54a4553098e762ec42d99308ad6b1e9466c56a3885a109461a5681884e5ab261dc42d083230ea62ac6f318a94b16b4096b48d1f05243474c458cca145437992c492af333c2098cf28e9b15a4b51472b8dea3112394c7290e56255c3a656b58c4219942f24647925224bc947891b0c8e207a92dc2db24b55ace3ed84c527a94b1631292c4ad6349b41ae56af8f8e070c25188092cc657044c0898325c625143f683bb0752113a990c5bb26414b162f2892f237624544b692c4ad5b1bd42fd56ab8e4615bab54d6810bc95a9e489853ead4b14ac93f56a38b6a1642b50c6f326655a7e31591d8ad3b18cc29785c30ab95a6ea1380490ab94ece33286f3284a4d248dd860112da4b4249fc62b28fe4e1a0bec5c30a5e18cc0be893e8feb251448987f5276614fab4cc5151a255a5e3ed84cf107d5a5629595d8ad271cb42c256918bfe24e2b47c7db106d5a362e38738ad17214ca5656898ad224aa453c85b114d5a1e2e291b6ad0b1bcc2dd8788ad0716cc06f960aa74316cc06f81e52742582ab40c923125d59fe2ff924cacfb1a6435587baacf7011cb1453df8d224f7ab3cd11f078640c2b3bc6970d521eeab20c6912c8159d634f86a90fbe5802b39c6970d3e1c02ad5c69f0a1e1a9428895aaace31a643508702a5f3188497c46478c8e1602b37c2d90e6959b620484010fae0e72b35d28f104559a637a9662accf24dc32556658852107c66256638f8e2024251897cacc31a4c34d8702acbf012c11a565d87a6119ab2dc5590e1159661998c0aa9c353841ec56578d261a5440c565582a20e72b29c5bb0f1550ce3e394332b811cce34c86a70e6550ce37a9432ac931bccb245651a3d256e2b27d5b92c9b1e4c3dd86910fbd592e128825300da1bb23d6d3590f5a56e29c3c62b23b24dec2f6463fa24a078c7cb45238aa2478429145878e5a0d7c05e8f2c8a6714cc91945838b0618fc2c34e919d224e1ab11c84f2c4559261ab91a098ab1bd462a4ea58dea3a929acc54f26b1591e0a88462ac8b1b2c11a56438e321cbab20c69b0e5d1eb636087ad0f7555761b5955cac7f171c2b7563d8d261a8c3dd563ba4525252b1cc05f0121497e42784b924bd58de3e487c7188158d634986a30f7158ce36782e12ae558c689c902d04f23b12748c1a503523a4280ec3f7073d3f2e17187349f87092c2044fab86b643ca366c6cd0092149a1fdd01d1f963eac1d28fc287f30fec1fc861aac5f1f6c41e52298d2a48a29c3d3871f953f3e7e781a31d9158b63a580d928d103b6365823681cf039c076562b85361192b14c6cf0469589e36387b8ac4b03cc2d447c38df2199428a87c2a36712cc8d951db8c16476ab11c4b30a05431686290beac43128c9ad561f89664e8ab0ec6cf0f75586e10983d6ac331bc42b15617896a541ab0ac28708a1584e03981572be958468f081b2ac1f0d8c1b38a7eac1b0d54243874909f61e244af890094fb1bcc37a8a7caa6f123c2448cec97e754dc5f98bfcac171d24a345285801a003c07f493f8c66170c942478b8f161fca395c72b0e52) (ReplayFast.packedGroup 6 0x406a1d6c3ad078e40827d2cfa51f520ebc7d64fc187923f041d98fd887930f241e183b12219530e00b800f0121088ea6194d905a60af477940318062088c03f573b802e003c12a829704655ce63588224ae6f097411254a9a952529c2ae54518976514296cd2d92a15570e25494fa8b274a3c48e87450b26078cae15735927226044125733831a06e4adb8133038a07aab98c63725fd5cbe34e839cae5b03f4aef55d78b8e575aaf8c18f01d207aa9ebc1b527ae06c2811c1b10a461ce27e3c5b32be105860a481609f5f5cb47e38faf075a408a7e3c3c307563f1ab96d0411fb60ec4887570987a64672af9c019003e040a9d7c5b3275d073e2d995f2829f053c0e75563895e5c22293c08f06e2149c2e481468a4f023c8de818f0316149c9f995fe8a4f576434c86a10026149c04787032b45088eab18222ae5747ec11a86c50ac10aa605682a8ae53070c9d05727ac8a0bb41175725aa0207b2b91c63d2a0306e40da805f007e5402b90c0412e3f1b1411a571d815a0a82b8dc5db0baa05eab6ec6a9002a0e740bd935f08095846318816d2c21597e3cb8398a66f063499b56598386061c24d81e4aa570f54b2f54ffa9fe0bc4b2c82e6a9ff012cb22823505da1a4c0568333055153de00781028fb353dcb6e45438fb253fc0cb81f2834306842a145f38c6217ca882c2632a551c8639082a6a06340c4810910d076e4412818d031207e0e9488f503187460eac8184593923a4a3c2c95719909e52b2b8bc23b062d14de2d285a90a6e03fab8ac63d0ff956663e095990f755c4e01981db01815c4602d82ff04895c3e807902b04ce3fc2a7bd70f29ee0b041618f48a9ef5c3c79682cd29ed5c3e16782d1058a3c92b6ed70f2dba3bd416994f6adbb0b24b6e570fa02a3bfc163903aa7d71bb49f5570d8f960fd2b85c72105455c261b584feae0f053c0b957058baa17643e05703892a504a9bfc18d26fe5bfa9ccc4e1108a013a2cac7c9083a201a2c9c5950b2618049cc55d781e2575c32786530b4e185c0f5459790464b642cb5701a5b22092b7fc18d03e15bf64098836adf7028414556f988a646bab7bc3f7128d3e9e7e48fcd078a3e9ab7ac15f08f23baa97fd2ff2de70714adb56f18c6a212c33d47238e460a92b77c4012ddb10143ee96eaa80b50141ed56ebaa8a06e2b05c191237a02348c855eb909e140a5f9c1910fa64372120c5b32c15072e1208bf282ab072c0aa55d58c3e57529aac12b26a9511e31d95eaa4770714a2340d187ee0cb422980d124760aa2127c215049d4c462959310a7a316cc9e854a1804a5282a1bc5b7286d4e362d8938ca9031f2ca40456d832615b29f8c61f27e14e5630f9394ab2b16ccaca56e987a25b9e3cb87c0a73718249cd44238846104467956e589924f52b6ec2cb1df15b6e0258236ad6b0a541b682ecad5b176c2ec839aab87208c30095c292f3106c4bc4c4d9846037c62656a5885a37f2b4ac6e50fbd4c3e28a930ea4b7011c92d56538f4a324aa03c5d7280d586e21696aca80b50141eb5619ad6a34d20aac39502a9584e10c961aa28344848a082bd215557e606f8aacaa6f01dc2a154898fb612e441e53e58dea30fa975c7a526164bac2fd4a19943226022f4d3e50bd150963d28c44a597184c0c792caa7db0d448d053e386da52229dcc479295d4ebe3a293af24994df60d881b90c2e509c9bdc04d0ab94cd64048728853f48bc14f8028a3b31bd499a4a1d8a525862322c15b0bd118b62dd91f70e8a15a429589212756191449b45f7a55a17dc31691e894334b8c228497d92fa2b8c2138b0292fb10a42188c2c8927012c0bd444d809a1132247c48f0925255e30593b88e8317c49bd92ac8e531f1c4be45d3809608ba2c7c52b0b6e163a2e8c425085a10bc56e451982ca57e2057c0af027d145e1b696da899f086410a840a8483125ca9b40dd84ca54c206dc219042e117a027c04f18a61ca40278b210c6e090468d86f301ba33cc3e4818701b6348431085cf0fc219c49df841d12d64f8c46b85290a56201c68e8cad0b8e576c9be4241809e314c3f0945310a62f2c32885c90e52013c590863b011e037467987c9030e036c69086210b9e19c420e86f5266a4f8c4b5852911ae1574a138807009a012465682410282051c1958327107d037602780db1a421ca45908637138a346c9e6961324dd036e394804f1642286450e86710e7216bc2e485c71a3634745d386250de614ac2b48669099e33cc0c387c912ae1e7c3f6896b12da25cc48e8933123224549e185910ba2174c28b853f0e821cf406d80dd0a31255e67987c90de6189431891d92b7205bc28989571c7314fc8e792d0899f013c3948b21174e19a40df87390b8e34742b485c91a361bcc2d7866b0fc25a2c3188671268a1f6c6678c530e12109c3fa89212d064f0c656873b099e4f5441f8d09100a11c471c864a8a8314ac2d88540a76719ac315816f27da4e1a97ec6f30ad25a924e2c19125d927060348256900f061c25292fc8d931b2436385ee8f871d242c74729809e07d45d3468f808a05d228cc51912811796314841f0f924f8a296c9290bc90fc60c381e4862b1d2418a404f83fe07e453581f9009e10b45af41e1a5d61fca027c1f903fa2b1c0f0804f02de2ecc310816b02ae18dc11e96df175908f62dd93b2809f07f40fc8ac70c6e)) (q (ReplayFast.packedGroup 6 0x1d46438841256e191433bcb6f17a607dc5414645ab6a241c32892710f9e470cade40758cee1e7c31a88412f0219ec32886450f9e49dc95b927524be200424184bd18da01d455d8acb15e606fc9d08af50b8e292203ac6f1108252b4bed8b3d16ce517c5b681c327422dac2e185c716d2297c03a85bc8c8b210431a867b0cc652b433b879f16e22be464186230c8a24a448e97e5108252b4641815b0c4618d433d86632f02514c2e38c7b18fe4c444209781295a320c0ad942f2b2a01d463f85c7150919de9ed88410c6a1ff43e887fb0de22dc49838c1b0cee320cbf093e72f0206e40ab85af00e615649408c7aafc3320c4208af92f0216bcbf08c7b0b925f9233bc6772b721b0c2a78704afeb0c74b8e57098f2e5c22bf9c4b52a8925e60c18978a9bf537c1cf83df002208cabf8c0a323350f363d28413079952ae04792ed2e8e06c40c594aaad4f24843f296a6afdf41d4139905eae7b3e9c75454018f9e5cf4a008838af131f3cbc457ed8ca25bc2bf5d7db16dd5fa60268520afcf080454157e584022a12b2ccc71093a31ca46fc8df111e5962579caf3030e2b2abf1c201155d5f8603c815b25015f7e0fb8aae8b7b19942de4a4983ee2922441c88303555f3ebe78af6afbb212464257db83ea2f4abecc74b2f3d5f5e57b97d598ea080c5b757d39082241abe8c1f917a55f3e0fa8b6e8a6f14dc08257cd82760332be5c3252a5d5f260cf807caf8f10e41cf57c58c6217babe1c03d026e032a91ec03924795f061f0839ea4a7028c92957b9817e5ee2bdfc6a30f815ef605e80bf14d15eee3518736af7302f452156f3ade607aa8e0d3c123815ede8e885f48c93192441257b59092013abcfd79f2ba95ece9d8865f274d5ec607795deaf5f1f6c20453858e964e12bd6c80910415eae45f8926af53236c2fe57a79bfa37ec1f28dccaf4b1dac3bd8e66af4718dc93944c7898e49a2bd0c15b0bcd5e7e494891d27855e7642587cf27455e6e42094acaf3303bc071947f23c204fab92d2d30996204c30c972503dd5e5e0e48660af2b1f3c9d25793802e0322bc8c63510a219fabc7c7cf10964e929b7c85126dd480690092acaf1b18f497f4e9d83624d7c2ac8e9caee31fecb8a86f12ee1515e0c69456ac2b12844c092e32c295e2e3ac883aaf1312f431e8756af0f0b2c76647f98d861fe2accc6910dba1f043fc535d8c724d725e0c59f0ec1127e5e0849f09422f3a5e0cbc10956312aa95c6cf2a56117ca4583d10f2e47ecacc459d831a1672bc2c6cf2a55153630d854d037149d63e79274aa47086410a8400800b072440984cb08c9000e002800324830474a914309823a4902083d1fd115a041c34383089db33b648c7853d22fd5e0e42287c7104550d624a874b108a1f1ca1a57818c6a19fabbfc4d301fa20fc32d865f0b5a185c0f9577d8f4a4be2bbdc7d30c7a4cec3fe86c12dcd5de6b56919d0f361982bbbc34f2e2d5dd61a88749062d5dce0c5816525395dc69af895702ae01cc940576f8f4a10a497c5761871612b4924976108bd4d3e37a934eaedb006c0108102aed72f5c5f444698432085c23457698de633dab29c5d9073954d60319546a89f06340f547c381b21f0a5f5c3c709f52f5e60987a51821123e247944f17d6121c5eb544f890a12345ec543f8226043c73b51c9831e4722247c489091d508e16886b7289d4b2e15f8ffca51b1a44a9a51099562508c5574edfa212348a29cc54b00ca14e21a2c215042e0d12743ce87023a3b7a8cfd653196d45460c592ca8987130c946503b81a64dfa44fc7050e061f4c44f5011a022467c8a8876522a540468aa915b0ef24582800d001289250fc84a5001a02240ec1599000acf303c4a7e562ba242410412e9082a70706340dc95b702624e0aad7c011073d4576ad787eb0fce4572ad7d1690fd2457a7d3c27504d23fca4b0cfa712c259e280cc3c520310ebe1d79030a03756bc1d483bf203556be81283b321fd4e56014922f2c5516f62de85152729470e74e86c12b5d1e7631e87cf031a212c483864d0ca2194c30d93bd23f207aa1c9c6ad0e06470c3d783930f395d9e0c695ba903b4934300881caecb1f4c202576383221012bb0c3d92ebf477c27f575d895a0e2c22f9249063213fabadd29526e65d6601f817aaeaf103c40351a38a56468aa80c199096a4dd4a8084feaeab1b743ae86930e0554060f895010646182c2045723ae4607c2ba9c63d03221f4ca0b8851120e408474e864d0a92213636094310e091d5e426883d264620e440087570d824ad2ba8d25f2e9f194448349bd86fe26f493c5615838211ccb0a574da662197c9d857258b4220faa1dc3552875167631b97252dfd01ae31b81990fb613449d893652dfe499c32c86790c361674035528b8fa64a2aba5c06f04a95d2634e87c0acd71e24b35895aad635ac493c5747831e021c8de5745a4da49e2ba1d16520820ae485c533589424cd2ba0c2a5095e0a9ab9fc0630ab21c2404b9547253a0644aaa573d8f9e20f2ac3c32f29b31b8c901510d8bae176432a86572b0d242e35c890a8a4b1b0c292503f8a9e147a4a4c8ad1291408631b867e9217178c91e890b0f551ea62f1923d12161ea27e2c69b0e093f0638782909f4b200c12b806d0c350f2600b800f01250eb61d683c91f820f141d58fc4875b3e941d6903f076a) (q (ReplayFast.packedGroup 6 0x2c024f5c16f25e927560b7927c90ab12ec25f8cbf13d6210433789d5096e12ecaeb94ad28a6327465a8cb71962060c3e585cf0c461994295851510aa46ecbd08b8293d712c425d8ca713aa12ec4f595d72506214465b8b8328a632d4aca8cb093d720244ea84b7097627ac25d8cba93d7120c31495c11306251464e89e7a3b2309a4eac9d509762c024f1d327263527564ea8c6f031a12dc25f86372cea31b24eacc6f031a4bb425884b7097612fc4fa89e313ce27ac4f7884324f2260c4a293bf13a931be0c6863d2a1a06e2636c18d27ce18dc9c1818d0c6e06e404493e7096212ec63792ff025653fc39a8c6d045e1f62106c20d0db6217263ccc791f9206a47474c79834a068c75f4c738c6e06e2638d7332f2131beb999383266d2f4e4c2892327852f46379960c96e314ac2db8745293254225b7c1590cce5dba59ec52b27e12bde3fa8920950b09748694a83899a16723f1c495287514b62968c71150a2f4c93d8c730fc62bdc03a867716de080c1008c75150653f495b96792f62034c6438c7d18da202457cc52b094216dc9c24a858fc65f3a296c7e315ee5fac3f18af7030614b464287c9150a2a0c1008b6e950b575c63e866d0a5a321433b86250fc62bdc03a862d190e4adcbea49e182de17d24efd75b072a5d923f1c7e31506277c5b88c7493bf2dbc33b8b3d18de14ec9d98c810a2a2d9c541852d190a1bcc05d80cd0e123d5a3f1c52d190a19dc312853b0c6e27844ef807516de2a1463a8b3d18de4ecc5b392ff19021bcc2dd8bd30b9e14546228af90cfe44bc2e387e32bca31f257ccaf90cee2dbc5428c750a762cf463793b3190214542dd852d190a1bcc5b386730e1245ca57ccb6f150a31d42968c850c6e19dc03a89070cf2213c57c4b3d96de2cf454181f717a60634ae48c7308e218dc5e8852d190a19dc3798a83074214ec03a80cd017650947a78f47190219cc9f0961126b217ba5e8c52d190a19dc03a8739284a320259ec52d190a18dc33b8075284a320439c971915f3171c64393d118f92a1603a81f917a614b431b86772bae321463e8a8527a2321a542c1f917a6575c63e852d190a19dc03a864518da2a06269896381de5bfa322c52b0b620d543a4968512c64932296c52d15062dbc542945e8a5b2dbc33b86350b7614ec3f089e113be01d43348a8118ea214457c92830cfe187c28a85c718fa31fc32297332ee2321c5e9879f0b2614b2540c6770a7601d40fc820317a62bdcaeb879d18fa321c3a291f71502248ca7d898518e22084404927b18e52a1654187e113c2277c03a8201040a19dc57b8c750a7606343ce88512f224dbc57c92830b3a321c3298b67097607ac6368bc10a2a1d1c8bf4a819502122c6394a8189065e746438a8110a231d424b849117a649ec6384a8189065e746438635150a2a04a2994ad0cfe31b45b785c7095631fc9348bd2950b2a0c03a8677295a14ec64080cd16de145405d8f5b27ba147c36187fa9503120cbce8c8726d62f4c24b8c7506de2144283467798f231ec33b8b3d18ea2dc459e8c75150207e45b74a81967a2f4c98092692ece49ec263848301a631b49a68c7506aa01d45428a810f961d1cb81898511760c5c11d8c1a967b57245e9937d167a2a0a33bcc7918f619dc5e84f298176077233bcb6f0cee56f49be80cd1e5231ca9f5c79f0be53ca679487390b5e19ac9da85dd038201d43348c8718fa2be433788090ad21d149f595089e5307040fb80751e5219a464389df13c231f46408bd30cde20242b485cf2c1624f4638898724f13ca62e193b52042194c05d85bf17a651449ba8c6d09fa0d5c794537dabb24df2aded5bd2bb22a0aadeca8326fb18dc2e4808f26f919de42792b728a619daa2fc1f717a52f4663c8c7b16de2f4463a820515052f465e58653011e514c63a945f16de07e4ade884b269a2f42adec85326e62f4c0c681ed03d603bc26b545f80ea013c9a68bd2a7d7579c9c6d691130119164288644a56303f49b44c7b95ee31ecbea5135808a4ac40ba4c7b98f22dbc63d92b7190e2bdcbf3945317961724aeb88510ca631f4642929928ca16cc3a28c710ec2107c89a4c7b96de5f6c57b4af9990a4a0c640407595f2321c4218c7b00ea3212641c7cb094e4e3203ac0751906211c63a4c83908218d433d865325325e442d78b6f00ea277c4f08c710f96320cb99818d2b92167454181eb037231ccb2c84bb0176034c039880918da0d5c3a391c382522094947887699075e445b78af7190631f42e397e699072bdc42094ad16de162463f85c92fcd31ee6428bd310822cf463d8c7516de19a4541936f190619acbc094530b8e2104bc085af00ea320463c8c7d0a2a187cbb891f70f3e5aa2641cb6f10824dbc335978128a6171c63fcaf7190231e4aca8c7c98f7211c03a4af9903601d457c97dd18e92dc61028b6e96d71344b174af995f22a0c95b8bd3167b07dc5b74af9903601d44209453295a31e46408515167a2bdc384884128a652b45b38af9103601d460c912c96cf5fa49c881b0967b4adcbf54af9903601d464292b717a6210457c8c7124be194448397ce95f3107460d4af5830e4e82579c5c7204101d603a8b6e959748349f54a498476105482f47a38c3e14542d8852b0f4501d603a8a49190e2a0c63a88412fa2514c3ce97d6949301d41028c7480eb) (ReplayFast.packedGroup 6 0x13b44d084e10fc2214c28680150d52009c34b94ad02ea269c3dc9142934f26fc4d344ed93a6187430c81c90d4a1a7c34b84cb27aa07bc3af872f25ea0cac82984ed09d613dc87244eda1aa13b489349a1908a290230ec9d325a61872217c42f0832268230ec9d30c3a4b0450f461d93161f844e996750c5618cc30e899f145e57a48d384830cda26ac5198a0713e651345148a410b9e060c3a5852b126e260cbc1499f93a6262c3f0818d0fe226ec31b899e9377274c98087f18fe2284a4dcc92113062dc24d6c5ef07aa17c24d2c7d91835268e0e4946525821834258850d0d4a008c4d189ad137226942f849b987a654f4a1049ad8a1a1a9401185ef134b522ca9e82a49347143400a802702e659dc2fa499fa4f659d24c8c74b092a208a2c0c581255d263e9d285818c324b4a0e8d3c3123e246433485690cda1454bcf892b03a216024c5c98b24661df47ad8a1e931b1d144238822931726444d1898b0fe2263410289b8931b262c4ee8205133d262e3f8898f13ba262c101898c9323268c4ce8991256e1fc44d289cb142a0804ae489ac934b1fc4517874514261a5c352872f002a008c064869f256e1d6c00e8a252b92040cab1809120a63da408e8ed6932326ec4c887f11416277410089a4934728e44d187f1141a283c510978f1415283e95b8a40941b1fc451786a50d3e206c3ad8a0d26d6284a506c5b30e8a27cc509863518fe28342e49791143d2836503850d094e28a4a4088051d1e287c33584b1146614548b649a394721fc451789a30c6a31fc509936b140e28d431a8c7f09221f2c40d84e126fe034c9978fc6934728e43f88a2f148245ec80c89a310963d5ca2989b9141e5654506501994724dac80c538592be500a9a3c6f726514bd626488130a22175cb5b86608a030dbc28050198f9e528c9574a25839251b24eec023003a5d9c26381028fe31fc44ee8a3893db20249ce49dd944a1fc44ee89ed138e210c4d59385148127b64208637120e40644f649dd938e4bd44ee8a3298fb075c8b349dda7d628bc97a87f1268e26ac314850d2b721e7c5208c7d0e8a521c21889dca7d7289497a87f1268e26ac9c2d2b72ac14d1e6438a32a5eb4bd433389c6a5eb28942e78a2f0cda271c0e092f5148231f49ce89810ad224e297ad2b713d94b5e25f9374a033194c96b9299203128963f88a2527e6287c4ce8205138d45fe1028aae9457211c8bf4a258fe2287c5178a25145628d64e38203135517960c185e4945728d451c8a290de616dc28785d70c6e40f400a8027004600744e38a0708de10640fc960d2bda27cc26982052dfe03bc4ce4a25943e1fc45178a2b144a28f4423917da92e45fa515ca1f10921a9434f875b0fe259cc517850d10a64bd451586f322fa52b4acb52f590921d148c7912f8de628a280cc18d2ce928d64248a38933f44bc4cf4a2381de513a504c5ed288656e2501c33d0205088eacf8222939b40c44e690192035273681883bb20351fc65048a1f0fe218d44289021120e194c4e689ed802a009c011801d0efa57b24e6c023003a4dd40c693b7097607ac09981028fe318d45048a2f002a009c011801d25ea287c4288f5713564d1c4e687f12f224adc63f85af18fa28d49b78a030ca60804557945328ca288ca4089eca68f4bd400a802700460074af68a2f1412287c4e38635256e31f463f85690cda070449589811482281c3a2849d0f96209297aca090efa26940fa89ba941328249198f5b83f2271a504cf5b14124bd263ec80914812826245848514121f3c8bd8c7d13414bd67ad89ab25ea28ba99fc415267d4bd68bd932f22064bd4503532f908e290297ac18d25ea271c102899d25da53ec51452f5a2f62902919c027002a007401195eca2ff122c7ee517b831a45ea897c20713193f76404874510413d6e10189c6941328240cc8c84937f080c4df4f578a1a005401385ed2b721ed40b94c858fa6321263ec63518f93cf63da89e09d1f0724a034d1f88620d6c8674c878cd656c24f0c63113c1321631a9600990312847ee4c7f8fa631f60cc960098df347c3a48cae819751fc0654c6d9e7a1fac7b249efa37a18ec9a349e78d9e5ba248dc70f2a1d215602582328fdb12dc25d84bf090631b448d8cbf193a210c9ad8983128a1fb465b862113cd1fb6241891b09761fb425f8cbf108612dc64e8855151e1f8439c94ad0b8613f43b08cb513de1d140e78b01083e045c86b49ef8e7218cc0c693b713d6152c2a8964f24651fb63f684bb1961246e25d891b19764a0c65b491b897e12ec63687ed197e12dc24185cf193a1f2c65d88090cde21449b797811706198c65885c3038232d43a285692e691fb625d84bf197e27bc63688090fda215425b84bb0906210c64e87cb151e32ec2e086351706145410080bb18fa2c04494892f031a4a74947891b0372055c412858300e61d9494049ef896e12ec64e8c6f10aa12ec0cf89ef151d31be6369279130246ec3f684bb18de2c0263ecb01031a32ec94e8c7b82ae5752637c18d2baa055c9f347ed8fda12ec65b47ed897612fc65f94ad10824a0c3358c6d096e12ec2418809193a32ec3e592790c4a1bcc4c18729128a104c20f87ed19264fac5804c6d896212ec65348838c3e220caea49f581465214a3b459182f60034a7b45418a5614542b48541265e16424f7cb830402))))) (q (q (q (ReplayFast.packedGroup 6 0x2f764208bd58c9a181c33d458b8b1637ac303864d09fa19ea2c5c73b09c6196432b8613090611940f6858b09422f543a28bdc97ab138c0218dcb0caa183c2d6924f1be209dc5dd458b8e8e2f62271c0431b96196432b86550c1e184430983252bfa0c8c19085ad1b0e37ac0f9846509c6078c5fb93dd17f9138e0218dcb06420c8c6f58d8703c6010c6e585d90cb2195c19084650bb637a46f5843b1bca0e7c1258613064607cc3078655064a16b460784e306de0dac30980431b960c8c32c832103e6361c1928df50c22195cafe8de90b1637bc9ee8bcf17aa09dc13a82cd1be2353c6b5855926254f760218dcb064a1d146fa44e39bd2010c6e583211bd6138c32c86570c260c8c0f98d870c1e195419285ad1bea1844afe81e318021d1460353d19bd6138c30886131bca101421d83e319c54d666fb86110c0e37c43ff92418fd2319a905cd6b1b3a57dc0ea951a98af00bc162826f043e226c43280431b961dc45c98df5067a361a5c9c055022a01fa4c5c53d18ad23e63bd8df2913b37b41de8d6a8df715f46f6444d808a5c6a1dec57d1be5010e02182c5876e37a2021c25d0baa0b1444d886500861af435b86bb0d6237b46f98df71be256442a98d6b1a9e00d402b811d00fe01ec29d81a7089a3672021c2c5113223d42ec85db00860f841f28de5073e10e46f484f108fa0aac39a9360808737a40218d6b058a2264473825d0baa176c2788525086636740cf868e80870b1444c88e704ba010c6f483bd1bca1bec1f085d509e214942198d9d033e00fc79346fb84ba0b1444c8de9059a0ef46f288f50bb2176c1cf843909e2484a2a8c71324151496278898a877b07641f282390c22184c1be840716a1058e28a8b92810306940ea85e302c5010e16280431bda00ec44d886504ba14946a74043913a23e444d886504ba17542ed80811ad600d402185511a9e015c08e83bd00f64f446ce45518bb217542a98df10db215446f792410a761bec3bc87e10fd237ccb138df6a483175429045518baa1544290452580ae4902021c043009a353c6ce8057023a0ef2040c89d11f2226c432825d0baa01249ac8def27ba37c42a985251a9e14ec0178057035202029acc0490baa4d646f886cd0a421b646fb853b0fd21bea9eec5d52b221de46f942c584ba1754326860727ba5cdc110803b006a0aac6f68d6b2b2237cc1628de32f9a19e29eec25d0baa1af435b8ded1be656446b58ed1059a37a29e8c19f02e94e966f885531bd94e7601e85d70bb6028cb715361859e0ad46f9532f9b4e069c6ac53119b4a069c6ab530f9b3e069c6a843bd84be00bc1de81a72aca5cda870c2af1e91425687090951e220af4792509585a60afc84a50e19e5a426c15d90e0855b0ab416182cb05624022156d30f1dfe0ab478f530f85660b1477952f585860b2c6e352afa3d25e142f7527583ee3042818c57d1ca12efe2168419177d3eb634886930eb93ea62bd8e5481ff007401180fe92c3211c6a1460392c23eb43018fa9077e3f6280dcd1b0a2a34821d7c3af203640c291ec191080d48469088cdca467006400f80fea423212466749cd8c2a101a1d7c3af1399483666d851519a947d636087be9f5b258430183b707763eb222cc711061654c48fa828e88af116422b4f2782a205d2774cee91e4d1d560e4875481af035c06a95f88ff3147c9ee87f8a36314547ac4897912e089a501c43508fa0f84be3459f814604bc2cf80691405242e01c890aa2f700d4a1145e98b7617a251ac843146928be2958a2e93970cfc4e549ed908627b23d1c6650f4545b60c897aea2b71384bda51438c465e82897c3b32a714406423970293bb0acc4ee50e5909649d2865c6b92479406619a96f89fdf56ac2174fe3ab5a10ba7adc2e12ae93ade17294ca9d5702ccb55472381661c8a747c32f24061a6ca89493b8b6224ea316c66f0c5917e642185f898ff19949884a8590864f422f4c621261d15fe31085e8898b13142bf423d8c4208f251cc8432bcd28d62d99606945f187ca1b41cf9086073a514c6352a192886332941492fb2124b0d45d18ba225f249fc66b127d285612c806d2419283e37197f32aa909361268408941b0634a7c80e2818f00f405380c69417018cbe549f789ae1fb426f433d867a5452457c71105f622bc14649dd85f20284aa849cb905e2f024dfd02b04da3fc24ddcb3504022ed21f5d10107d6449a3d4c6b90f5126d64da89bb236209f413d8eaa937726d4753905f04fe41d24dac9b5137609941338ec2937726d475b826d21a526d6131826b04d23aea4d5c9b513565c3c131826b202526d64da97ef04de09dc83349b59fe23fbc13e8ff49357096c1308a8481f3085ca3889ab2afe0a8400e80f928f526ce330861303d926be34997be9357085c0078023015a51ea1d8d0cb202a0ec47df49a794fe2bb41008b5e934718ec4d0c08d0365267e19b951e9317069421947f183aa48423bec69526c11aa63ac977e8d3f18f49db461d82f600a40c791aa89db5f4c027442f885e271c27681f9143d13b63be842f8fe2274c93d899f085e26ac4ce8201138d10be2178a2f1316274c4cf861d0c321f849f9936b29464abc4fb8a1f26d61f8400a8027134605d400e869f04b21f84b3984ed225e26bc4da89b30476423a276c7e12ce644bc7f181d722b510be4c5899f085e) (ReplayFast.packedGroup 6 0x1b8c6f6811b0bc637d43818df70fee1dcc6fc4179805e378c6f48d6b0246000c6dc82130cb2195c32a85d70bb60f3c2338de709de4f44110812103b2299c5aa92e904fa098c05a8df11b960ce4a6c4123800636e42ea85db0c26181c09182c50baa176c020817a824737a42ed85d90cae196409184670736119425681791ad600bc6f18de709de36741dc81db170d05e60178de3000636e4a158df30702000c6dc8047005e378c6f384ef0baa176c6a7822102f236740d383b91605088630986070371048e2ec85db073a37946f48123061235ac6f383bd1a9e000c6dc8047005e378c13d971f04410ef60178de3000636e4a158df307035c843bd8df0861300bc0018db9016e0c246a780412e4d0c262ec85db073a37946f4812300e637a40018db90c26181c6f383091b3a06dc0ed81a715790c262ea85db0c26181c162c04b037205e2110cdf100e6000c6dc860f0c0e47ec6f685610a7a30ba091c3a31bcd00be0018db9044200bc6a780031b72196432b86130c0e048ca2186cf1b3a08ccb1994c7001a37a46b583d103b637942338de7036e069c55d8ab9157e09a4140846d0876372c6f88ac11bd6563c25a9558824700bc6fb822502450b061e78de4844b000c6dc804b1bee353c30786110c0e47441198ded1bce1b146f887ff0ac21fa4140898a8247379c0178d9d0c26181c0db802f1a9e069c0018db90cae19542ea860f0c2247446f685e315d209a41408dcb1be2563c92783252bfa37d42d68b330e8a2ca2017c02f00be000c6dc804102620244afb80031b720104017805f0262024c109939d1ad6379cbc28df7044a0aac1718de91be60eec27881d92e361acc2408a6b079e23cc0918de512ca37bc3c7855907021e9a112c0031b7200bc109939d1ad6559c8e886cb077a37b2017cde7000636e432c86570c22181c01797851bee0894ab395cb2ad21a441e78df10ffe37a46f284670fd2319c68b852d04d611b421d8dcb1a4637ac0319545096a095a112c0031b7208862ea82e105c6479444e402f9bce000c6dc80410426196432a85d70baa176c30886131b3a00bc17082e31ad602d46f48df303b600a40318dcb044258a41e884071bca0f945a8826b1be2154c37d42218baa37dc5af8bb304d6178c9d2402f9b3a379c0018db90082175430886072ace55a48e886cf1be237b46fb87ff0bc61fa4630826b1b9657dc017420b8db25c4206ec1d71bd1015609e813905d5010e18080dc80631b7408d40038006379a017c5d70bb6085403180290cb219549b38091026202d2001c21b0086372c10a8de90006378c27782c104de00bc3718031112a230c02a836905e653646c383071bea046c1748c1a823717642eb86bf27e901566f182150076361c09381211a9e4e746b5403b8216044408a811b1ad6353c6f7803d00c6557a018c0031bc609bc6f482c1058a087c11080310d6e37ca017c0031bc637c447c80031bc609bc1628de9058237c43588221112a230c27780431b9608540178d4f00764e746c3811706d21dc43c082f3060637d46fc8deb0dd2154201dc0031bc6086c6b582e72ad900c62ea803b006a37b4ac88d6a805f37c40018de304de37a4160821b0baa306c62b82e70a7a56446f64003858a010c6e582150bb2175c1058df50dd2282c6a7802f04ea127c27080030e261ab435786bf0d8e08946f88df711321fa447381a9086d000e24f84e10086372c1058df51416353c13a802f09c637a41629361043e22644738003086655ba001c0431b96082c6fa8a0b1a9e00bc13a849f1bd24d84162821f113621bc43280031132259c47a88e709c217642ed8df1006237b402a8df70fd244bc5018de4800737a46b58003061101562ea86cc8063010c6e5820b1bea282c6a782751bd24d846f9853d0afa15dc6b58def0b3e361c02a81130061127e6f484f10086372c1058df51416353c13a8c5288670f8421943818fd237c2105c4e30086372c1c0820b249e37c4989876f1bdd082e1c0820b0e76138c6f480431b9619543078d870b5a162c6f886e32a8a353c13a849e8b17183c32a873b0b5a361c1c0820b09c637a413b849f89e231321c0c38104161cec27182c50086372c32c86570c2213f46f5883f08ca078c6c3924f1be209dc0ef86110c26552424f83e1080a30a42518c1c87032f746fc420b8e76010c6e586550c1e082c2d6924f1be21b5c0218dcb0c1e195439d820b0b5a493c6f882770b4a162c27181350cb2195c308954906f213f494c883f179d082e2c584e30eda353c13a873d0eda353c13a858b0e7e1cec27180431b96195c308883f09fa082c6f8956f274e2eec3a48bc684171db46a78275005e162c2718de9058a082c3589739112613c41c0476d8b161cfc39d84e31bd2010c6e586570c225514aa186e31be209dc39e883f274e13f42788bc28e7f1cec27180431b96195c30886071bf220dc39f95450dc637c440082770fd631a239fc73b0cae184441b84e31a9e09d439ecc5f0e9230a236bc76d1bf10e0636b873b0cae17642ed861118de20fc39f8cab13d22f6c39e894309a2001464b839f0702328239fc73b0c22195c41f85d90bb61cfc3a48a171802250c268800519de0e7c682838187023792219c1a90865162e2c5873b09c619543078bf70b5a1694989c13506f12fde2c587470e8a138c6f484f11955)) (q (ReplayFast.packedGroup 6 0x375a357c26307ca090a2cfc09f056200ec45a886f0b3d1a363bd8e268d13099c6e244e38d1200ea112c2251b460ac404f803309c6052401982b1013e0e841c4868b05221a2624f88b4844b0ac404f83a1044a1544433859f9b4a00cc3f8458b8dd21ab22a8c8ad118e0a4414592910d160bd41c2838907c205246c089471b3508961128e3e89c7233c24fc86f0fe110de01a826f043d10d63b88e3a85831dc46d642259b4a027c158803b1162232c10783a100660524466838907c20f94346800b00a61dc471d95591ba5015e27786130c0e06dc02b8d631a960bec4bd40578562047c13d8ae1115e069c6d84007805e001c02b80b700060ac41a582ed183609ec0bcc57d1c4d0376158852c80af15f46b04007842600c400182b1005e1ae401b850b013e0e84362820f0baa176c02b80dd1aaa368c70e8e29023e012c1e787110076382c458843f0f1e232c431894d07121b5400387050a765f240ba40dd805e000c15882130062015c04f80dd0236047c0bc83cf1b4a36c4277812282f300bc10980310006015c15880dd0236047c35c80370a16027c1d086590cae119c0bc84ef1c7e383401d84590f1e22c46e988cb10c61b8c4bf92a70a7601fa0bcc6c5042617642eb86110c26048c71f8e19087e1e3c0bc870d0d5a1b8c2038ddf07ca30da0bcc123041e0a44a04951711620bcc17a8d97129a377c36a920282470bec53a411b80060ac404f83a10cb2195c6b18d4b1aae0bec388803b079e13bca0488b108ce354c08888cb087e1e3c6a4952d243e30846ac83391a990376109803105621ae404f83a10d8a09ec1318d631a96353401d83cf0dc622c46a9870312ca1e3c3f087a680af1e7c2f186070c26055c0db82b1013e0e842ea83db00ae076c4b88b5b158603746aa8e29023e00ec8f5971281bb175413d932f04c6106c6a683f71729015e3038613036e175470e8d57262209ec574402f8d72000c04f83a104260104ab482ab005e0b8c01880dd0bc6015c2bc80811c7e38dc01d965b11621f844b287aa8103178c01b8003013e17540ed811b121a432c29d81232e2621ac4338881115a00ec0408e2882472d6c085834f0126555c5bf411b813e21c43f840578af2015c70140dd842600bc018956905c60aac35c850b0006027c107857901ba381c6ff8d9f1c061c441e785591bf64a9c21f878f0daa254c14840ddaad20aac001809f041e0374388803b1162046c6d28e37079e156470692a70f1e1b544a6411b8006027cab482ab007622cc47a88b111ca01041d082130bb2176c08d83cf1b4636ac27785592cb64a9c3f086e31b36098c501411b8006027c05b86590caa175c2ed86110c26046c37180632a8a55540148405067202d208dc03b1162215c45b871105f6083c08d86890f1e382c6e78e1309de098c2ac9409048a042c02980928237253410686d51bb2156495340dd842600c473080578ab25904953403b85f654a2017d569008202dc176803b0afa000c32c86570baa18443098e3d1b5e389c1e78467005e385c2038ddd087e0f9467385150af233942ac8e5e8077181c0ab857d0af2397c09e855927ae025a017c6c50426184430986e32a8a5554886833b0809000e0018db90baa176c309860700ae011c06e822500ae05e40018db9024603746f38de9005e378c277865707aa00ec1e782c10cb2119c08d8a0f1be209f49ac4225837205d20bcc0031b72048c06e8de707aa015c6f4802f1bc63adc1128df3059205e2219c3e519d500ee0178de3000636e410985d70bb6314c13e826304f637c46e58d4f00c64e74aff8d8700762aa21dec5d523c9037606e8d9d1bce57dc0d28ac681bb03746ce42c19bca379c0178de30c22184c6e5840704c6547208dcde51bce18443098deb080a0f8c21d8cea80af015c08d802f1bc6379c16083bd04c6372c50784fe877b015c2ea82c10aa637b46f3811b1ad6048c6f480031b72196432b86110c2610cc6ce81db16b6178c6fb83d11bca119c5a9843b077a37aa219c0031b7200bc6f48d6b00ae379c160811b0246184430983cf1bca13fc0ec83bd941e372c203953a8583379c0018db9024600bc6f18df104fa0b041ea9358858300bc6f18de71be209f49054179805e378c0018db92ad2306c13e8df080af35ac6a7802b005e378c08f811b09c237a41638123000636e40bc82ed1bce09ec16083d5079e37dc6f29359005e378c13d80031b7208ac1d08213077a1f840188df500ae372c37180031b72084c0188df5005e378c13d83bd0fc21e3c2ec85d70baa1ab4386870523ca14ec6f6850b0d7210cc43088e300fe10d402983e12ab110ce10888c712fe250c03f8865118a1d0c1b442c19a9e00bc6f18de704f637a46b586130c0e36740db81db00f7069c55c4057805e378c02b91fd0085015e02b802f1bc609ec1d080031b722184471807b086a069c1f282c11b390ef60178de32b9a47c46fa8dcb00860c0490e438180860c04132921c8613068c55c4179805e378c60d827b1bcd046e0178de31bd235ac1638123000636e408d822918ea13bc6f3411b8baa176c08d817502f10b1613183e5187105e608d802f1bc637a46b58d9d03b6379c277955a823737a46b581791b3a076c0178de3058e048c0018db90426175430986071bce06dc2778c75174a0bb41158b5504fa098c6f88dcb0aa6) (q (ReplayFast.packedGroup 6 0xd2c05b83a10bb2175c04082e704560bb438980311c3a1ab4712897103b61ba43c08e1f1ba238b44e582671b1a48d4083886681030ac402180811b46175470e8dbd03b60f445b691e5051d02060038043005e046c6d182b100ea00d404f83a11c3a38b44b881db1c3e272c6c68111246a45ec435886d1c4e466447a96cf0101046e01a821b0086086401782b1013e0a141a580b707420bac0188da302363892092ce311ba65bdc6c74123806a00cc6cc40c184fa36f2003c043043200bc0038dab018200c43c18dac818336ac2bd8dae800f030400381db1c6e1dfc71e40078182001c71b857b1c79001e14280c100860e842ea8123024a0f448f282251cba398c0038e50844b15e47d4412580660ac404f85d5044a04942bc857b2e26371c72a8e6510d6154c8cc8d6104e2087a112c5d51cba397c6e1917b0afa047c72885531ab9048e05b82850696030417681231c4e15ec7114123856209f460d40c18086086401782b1013e0e8430886070062030471b8e5d03b6048c1e88e230ffe398c13e87e916b9048e0198dc30237127cb6740c18086086401780310182076c08d40c1843200c4060811b8f0638ea060c09f0066049415880c110da23d43c18081843200c41d08e2500af13bc2404043805e08941588285069602dc6d08e0d03b6010c709805702360b9c1098080823726c4040c0310f06385202bce130af6385a021c225074236840178e0d12e2383c0ed80330562027c142834b016e0484b89886b10ce22b40218e1705da277403a8d8b1396386a021c2850696010c70a803104260b9c399404390ae46641d080432d9e36ea021c7130bb2175c10986cb0d5a1ba46e782f504ce082c5a6833f1b1500be11282b1013e00bc70c828b1b4100be113802f0562027c142834b074217541e882f90452015c08d8da31c523744715803b1162215c0218d5501024794710411b805e089c02b83a10bb2176c277811b1b62377c4b881db05ea098c726897b169a0b045aa411b805e089c1e882850baa1dc408d8de11bb6001c358411b856200bc113805709de0bec04f803b0ee222c442b82f904520f4414283a10bb2176c36d82630086090c091952107c2042c0928053073e10e44bd8db31b5a046caaf8daa80af0f44158809f050a17546e98e3f1c823874131805708b238ec6ab80070aa638d217cc02f05620be46e98e1d04c6306a17cc2b1044e0f44017809f07420be46d88da31b360bec38884ef04c60484a0442f9856217642ed897103b60be47148ddf1c9a13bc17a897b18ea0b045b142f98baa0ac40ed8b6d050a0d2c2ec85db05f62d8c1a191e5051e13bc4bd8c75058310e425a839e851f38ac2f18e20844f0ac404f82271b323724145c03309c5089e01783a1044a089c158809f1c32373c6dd803b04b655c2113c2b1006a089c44984370676087a113c2b1013e17642ed91fd115a00ec7148ddf04de0bd4a87828b0d0e10e4be08242805f00bc6d28225005e38341d08227051e0ac404f8e3f1c3a36fc01d9245086d0a3e1e88e40844f00bc14285d500ae089c71d800723ca38d2113c225005e015c01982b1013e0e8427182150562027c2ec85d71c52372473384370dc6224c45682270e1a1c3c35686bf1cd5089e148828f08720bdc17c40578ee238fa017c4f3044a015c371802f058236c2017c3a112e2089c21c82f9005e1dc470a42f98bb2176c1fb4227850a0e8432c8657088e25ec233838b05e60bec17c95491b2d015e32c8225050a0e8432b8057044e10e4233838b12f60bcc17d82f904b201a46cb43f79c324074726422783b60e844b880330562027c0178e191c1e00ec45a886f2e2648d408f8d8b1aa60ce4aa2402f874225c4158809f050a17642ea85db073e0fdc70f8e4d007622c445a919910de10dcb8987711b82047c72483d11ab24794727802f1c89015e11282b1013e17642ed8da11b620bec01d88ad1182089c1cf805707ee10f46d34227844a36841c582850cb2195c23282b104a6095c6d1833900c636046a5827b2445015e04f82b11b6200ec4589199044a368414283a10baa368c21b87711b3236b41e88db300ae001c2a98da8844b0ac404f82850742196432b837d044a10fc23384471b4613bc1138db1240a00ea113c225087e0ac404f83a10aa223bc11344478562027c1d081db16a6111c1a7834d2e26552c23d44478562027c145897b116a0d84a99438791ea089e2799212844b36942cf80350562027c10783a102921b5c112803b116222d48cc88cb043e089c139825b0d061a141c3885b07c2014c6e895591c49089636b859f044a00d4158809f07421bec19dc25b1ba1089636b8225088e387c36b859f006a0ac404f83a11c520cec37dc49f1da10cee19d86e904e255146aa46d78b3e00d4158809f074210dc24fc49f11351abe2ec85d727ed167e6df8e1d044a111c1be82b1050a0d2c05b85d90bae184c30382130b3e1abc36b83db1c6238fc367833b0dd21ab4aa28713036e4c441768af08daf0be471f833d1b1d1ade71d877b1c791abe70e82b1013e0e8435782f51b3600cc3f881a503aa21ac359c88102c11abe70e837d0c22184c203859f1ba61abc1f282b1050a0d2c05b8da505da07545b246af87ca084c1d085d90bae1b2c71f87130d5a1b5435788a1119247cca87868b070e05246d246b1a3ca) (ReplayFast.packedGroup 6 0x2040608ddd00861dac6ef40c18182046e00394ef000503060408db704de3742040c043000e000c2ea808101821b8c02b811b04de09c46aa85531c4e06de3b5857d1cad046e371805701bb37243b58dc680af085c2ec85d700ad030604080dd0182371206ec26f04e63892040c0070006085c06e81b70102046caa2820b052e474471e81798afa38d208dc0811aae020413d8e1c8103001c00180dd036e0204021821702f2046c367973b041635841de857d1ab5046e0ed82c7042e17642eb81d50d5a5cec1058d631aca046c14c920317060c1c6a4420b8bae176c020952483ab08ac2964179836e09ec1de81791c4106de10b85d90bae1c6436586ac81bb1b8c06e827b04fe389206ec6e301ba357c13e8d54823717548e88b6d0bc6356a06ec6e30d22001c001804104660b7406e8e6504fa389a06ec6e30137010cbd2408181021b8c6d6827d1b45020600380030102026c6a5827b1b45026e10b85d70bb60104aa2806300520a5cb9d91d10d96041a040c2170bb2175c2ea8d9904e609c46d68d4b0dc6154c08380578e324c7a021c0570086368a02bc0431c3a02040ed8057000e000c10b834b2a2202dc4cf82f10062010c09182ab0872037404d81b7074211fc08d88f2836f096c344409b8742026c6db821f070e226206ec6e90d5e0f7a04dc33d03a9020604081db013606dc02b800700060d2c05b820b05e20372105c21700620f7c35786e903ab36dc1398dda836f0b1c02b812300860e846c6923510d6046e8cc8ed11b79026e021805702460b1c0038003042e046c12d83a1043e2254461889b10de224c439809b1b19046e163834b016e360c91a886b10ae046c6e2812584ce082a08dc031013b0bc4296409b813a044417f805b246a03840fc92228103010c70e40578086387402180571c3e001c001834b058e139408d82170e3e090c71282dd0d19015e0038003042e1c7c12180431c4a368c2ec85d70bb6184c30383351c3a0b1c0ed8057045608a435686e91ba2099c5a682ff1b1a02b4014805f1aaa06dc1844057866a1c7c10b85d90bae5444a5d8b631b1a114c17f83db1ba21b3c2c54043800e000c38f82170c22184c021808105560b1ca88824300ae0cd4a5d82a508a6005c04d8da51b1e38ec706952f006609f410881491ba6101c17f805b04160f944f288a680af020416582c705560a2c0038003042e1c7c021824301020aac16582c70c22181c02b87ff03aa089c09242438bb2175c36e86c50d59089e71e82270fd23902113c217006238ea0eac3e91c6104963088613047210241318c3c80af0f6c6e9805707161a02040c043000e000c38f82170bb2175c04086e906621ab411586cf19864b3ca5d40818086001c001871f042e17642eb80810d5a08ac362828f18350206021800700060e8436e8227087202046e98d9b1bb60bd40ed803311ee21bc91a8d852a220b740924081844e1b7414786d50086306c14780070006085c1d085d70bb60b74114829b052a00a4029808100be090c0ea82f88487181c30981b70c222d3455c82fd265e114c2038b5107ca36840d38d52810310e417c86b70582076c47988f7169a215c43782fd048e02041f0845305ed089e36e828f0086001c001899f048a0cd4a5d82dd044e0be435b81db169a0bfc1218d9285f336b43bd8dae85ef2d445a683e505fe362a122c0070006267c36e86d5008618443098409051e001c00183a118360b7411482f7048a39243bd8e4a848b306c10b85d70bb60fa417e8c1f048a0a5c91542f78bb2176c308861308120e7c6e78dd31baa0f8c21d8c36851f098c13e8dda848b091445088a523fa21a447388c1010213a41f4836923ba2d42040ce311b4e48e46c84043800e000c38f8217069602dc2ed80dd05560f7c17880810d5e1b5437489ab05ee57bc021828e85ef0f5c0038003074210e41c5845305ee10dc6df8d991b6e37040ed83e916a10bde449889923fa23d417a82f71c620b046d342f785fa441217acdd31b360b0627781db08f50a3e1a580070006085c38f83df0102037405b82f10d5e1ba44d586d50556048c1d085db133e57bc1f0828f086e224c44d91fd10de0b04b8892351ba6076c6cd42c1886e22644738d8f0a4a3602147cdbf1b32360c6db81db05fe2d32021c6110c26010a113cddb024b1dec6ee41079b5e15f46d440dd800e000c38f821706960f5c1ef805707161a04040802f05860b1c6df40818bb2175c9fe40578bb2176c308861329760e7c021c331066a1022017c9ab1835001e0408043043200bc1588285069602dc308860700ae001c1e88db300ea00c43ff8dad04fa490203ac2ed0a59001e6d28081000e00bc158809f050a0d2c05b83a11b320f7c173843700ea224c6da88ad044e36bc7e089dd087a36044e58da680af02dc0408043005e0ac4142834b074203741ef82e7020e10dc4498899115a23d402b8125051738f4113c713246d0496158809f123655444ee82f70249015e15881db00ad037605b8081008608640178285069617642eb85d507a2037411582ed0e2600c435686e9044e076c1218e691bb6098c5ad85e323ca394a121c27d2bee546a113c6070c221ffc2ea8e41077a38ec71a87e904fa537208dc4ff18e9041e05b82b1050a0d2c6df82e703b657dcac640819b4600cc0218da3000e086401782b1050a)))) (q (q (ReplayFast.packedGroup 6 0x1c8c15181cd0cc113a67bb826b1ee513967fa908d05a23c22271cb51085a2e5a1dfc43523260efa24fd0a921561f9485243bf8856105458643b387660efc86683a5202d0efe1df83a920190ece86c900f0766432223dc421069a13ea223c6110e364ae2221d5b9245a5a7a21ec4cb0ea910de0568102886b10d4571919315d510d621a8c39083e314221ac417232630f2211c61b0c9a04d433c43f78d8a1c121f1c61b00ce48621c3c6c50e050da631c855c86871edc956433f901e2044952947886170bac01742fbaa9a44a217cc6032caa0eba17bc62b29190b0620e9124853352b40bb4225801e4e5a10fca53040207dc56841d1ac3a59420ddc18d2be24db2040c41101010576214815d0f4a3f32091c60d05324c1a06fc0d91705037609180df01ba57ac5d340df824606ec5638813174203745d382f90ca220a425c84bd097e2e645c18b492fda2ed4a3781fb01be19f453585c7176106ee3288907024603744278ba68247197c17d82f725ae0bec17b818d0cbe089417c80dd1026342423882fb05ee06340e8880f1022201432b8b6b073233cc1bf910b043e120c41884d3037632b409188ed20da236c16083ed0c7a104c691421f85ee087c17d42f785f6194448382fb01ba0c2c17b86511096348c276833b83ee2aa2185c651180a0c26427890686071b0c36085ee85f70c240e8884f29120c0c17d82f90ca25bc4b8c81770f7a0c2c214841119fd0c2e0ac81f517ae3f32184c30305f60374182c1f518090c0e17d82f901ba204c95b8d0908e2204c684880f0cbe4ec41cc8cf30846020217dc1d105f2037459082fb256e2b6217dc813162e11c44028651109e522458792e52de22cd20e8c2fb104e037432881d1120e2c820e8c651100a1cec41382fb120e4adc56c81f70cfa52b49b88a570b5e171c5988b2703a22cb217dc0dd10260bec68492b7060307d45fd42fb904e52b44138651033e05dc17c847102b220cc06e96f10a060bea17ec20103ea29da17dc7bd1dbe3f6217cc0dd199e0be495b8be885f32e2c14580dd199e0bde427974e85eb004404942c383ee2a5a145c1f5160d037606e8813198e2e2c237865105865bc432f93b1198a337420c8813198e1214270921105150b0e06e8b8b03f22fa2160c6ed14290aa63e7863527b60a6636088008517445c414912084ff4ba40d942738c56494212dd1fb0bdd090e42594ac843f197c9ba40ddafda087c06e88130cae194412d81f917f6304c2428bf1048625b4488820514ee080c56c8637207a2f2c5e685290cf23034385897d0b5e189429f879f2ba22f5a121c21f10260374121825b03f22fec2428bf11826120c8dd930b1822089c3ed8813101e19440c8863124a2595420586570ca2081453b8bcb2bba2b2a12dc0dd1026034410f81f9102620143288bfb18260704212820315b218dc10289070cf229dc42088290b5e17242e38e2f1c663034607852b0de64fc42b4866918221fd4325424583f22fea121c21f01ba090c0fc8be08487204c06880dd043e090c212865103f25bc4609424383f2204c3288bfb090e445c4148203120e2b62113c20315b1087e06e88130cbe087c11381ed031a080c58b4227902619444148203120e2c5a10fc0dd1026203c32f93b107320344328821f06fe090c41481ed031a089a121c907044f080c587421f8cbe4ec43288203043e2c3c0c68907044b20a40f6421f9022204c4028651081a121496a910711da20a441984d311b6442c1f68123120e2c02091c31106163e4c154909c81bb204c068880f174203741cc8b99081a020206ec65101ba5bc45da40dd9026034421288492242138432f8829252e2d240ff804f14d5034623587ac8137176cb29408186fe43fa03dc17727d1015e11290311cbd0146199971c808718443098404800f01ec02180070006085c2ec85d70c1e184402887190136015c1eb80d10dde037202bc09b0086015c72687711c91015e02883a1010201ec091822700ae087c44c88f50086001c001824305e60c0c1828db11c7e365c0ed84e5181610e423d42438742020403d8123044e015c10f889511860d2c8689226841730a42548bba81bb1ab436383de813701445ea807b0d7e0f7c2ec85d5088501461d0808100f6048c1138057043e226c4378043000e000c10b809b00a21dac3bf820b1cc101461a580b705e2048c2ea8e3d1b5e39ac0ed92351b2a1dd472f80dd0baa2db42eb85db1caa1af428a8b69112e15641b3835500a2297c0728b62841717542be8e5701bb1b0c81f405780f6010c6e4820b00f6015c02180dc80af01ec0218dc91b32020400380030cae176c38c80570dc636dc1808dbf03b6495c5a6829516a6090c5b096972bdd090e6e486550c1e1d145ac85ad01fa0ccc59d84a31b81089e03d800700060aac97a871924ae01ec02182c31b92082e3b88dc48137010c1a597a51f3901ee03d80810086001c001809b058e10d471f409b8696306c16e809b1f3906de1658e3c820f041c732411b9b5e39b42f18e54820f39b43f48e268137026c03dc11b077a0204021820b020e08940ed81b71caa089c6b08f2f00f6389a113c5d516b615f428a8e5f0ab22d5a105ce3d01831dac71f4081800e000c040826304ca082c11382dd0181089e040825b04c636f2105c08104c6010c714876b1c4d0306a668d548103) (ReplayFast.packedGroup 6 0x15439c85c72e3217540b997070f02006494c881911124f8c12a8e970d7d2226444852c8a8f1ce42e397190cd6576422186910d2618ac34c86950bde5a7c02685fb1fc64a0ca7180950a8e473400b80190fbe15bc8c8948d0baa5d84b2b94ce87ff1f6429643fd87fa0ffc56548f9a3d226b247bcacb0dda1f7a3cad3d90f01190e66a8cd92b8633122fdd5d9250601549d98cdd2bb25c6439c85c700aa4ecc6708cd90c562a1466a41d18cd618ac9f08303088506869d58643275901560d0805525061ce42d795d91a5e171c69c97191a8647dc4908913166a074463343b389463f720e8c62700f24d1a02ad2830cd60684b8c8d430e72171c69c95d91a5e47dc48f88870742249447c8fe3295a210431585d52e66304cae18cff2b8a06449e68bb502ae4abc8d58083027a596c63381bf0fee26ac9dc82550a5a0a5c02a41a18cd657643159719295a210439c85af0b8e0ecc0d09283074223e42ea85fb03a223dc1b887949237305c0fa8b389223243c69e8749197d243e3a3954e91ef17ec296872d25060e840e8866b2bb223e439c88f706de04ec7cf82232c7a0a940078225270d23de444893f0fb1235631281830c59222695987d88f2b0ba4755845709fd074639c85c70cd618acaec85d523d252940e885ed2b721a8c3ca87808bf71ce42e397190c5657642fd8c6b18ba2a1462c45fbabb218ac33583a10bee4a0c3849719295a210439c85af0b8e0ecc0d088f90dea17ec444852d0e5a08748264889abb24a0c38487390c5617541b882f102724f34b258e968bef529495796290bed17eeaec92830cd61c24315836f0bf614b4b5a93e3255e24fa2fdc72d1f550ece33597191fc61ce42e385af295a2104941862b2bb210e41d9888911ed0ece33584390e72171cb8c95d911ee2f2c3159719295a210439c85af0b8e06840e08911179618ac39c9719295a21047f185af0b8e06849b783a1124a1894379891b1a7a2ce43349733182e0ecc3cf890f0bf625ac4b988d7122a235499493d31a01243e2138c6a876715a429583a10e7216bc3158bcb2d3e17bc221851323d21a5493f853f2caa1cb4487852d123a0dc4926876b0765246e379862510825abc48d9733146a2cb2492c6992cfa110a48dca35181d22261d0819f2942070444489119a66349c33788090cd224364f68569271a28e2444c159085211c40e087f5111224844868d3d0a564934a5787490a5a32fc0fa8371182e1fb4bcc490d8de610a431488eb13724cd4b318cf9196a5ec460741a19a32343468887c70c4a1bcc4dc8a850a5618b448987f503422c5a47cc62b2c761b2422148f797722eb45d08a35176123ce1b888ed896213fa2c5c6370b151e6e4728cce872f0e6c1cb96ad0f365e5a473d44505ce306a472cb8b08de331a471c26120dd231674b88991835230e7758fd5057e3ee2460cf4f22ca0afc85c48af9d8e09b483c48a7900a52c244ec65308cd1e4e3c987de91371b8c4e04899a002226444d82af0592402244dd015057a3ff244cd00128920b3cb014897912e226479182c91e71226616982c721a9225e8678f350596446a44ac0ad0285224e0539740910319949704873802600940ba961290e30084abe486f8cda5a22436d09510da21bc15890e090df21b485a82c71e3d21b616482cb05663c5a402c01f100921ae009802502f521a60af930b124a4ee20d7ca0f080d06b60d7971b0359219e00c800d02f5218637992ea90b74f04a3d483380965b822c1c15703b906962dd85150b05068e41981a3034a3ac2419ce8d03523eda2a8cc8f16e6056c57d42ad855a1542414c1c1050d209e150971d016207aa143c809050e128450c940c8aa3154441382d12595209e77a82b91e2120464088c8b093a3222408c4a1094e3302402c011019d1fde376943113551fc600794b68f5b0b2c6fe47ab8d9e4fe23d3c63d25911e662b48a208f030894b83940e8eab1b8caa287548ee712e48b6476d96022f840fa8b8287174fec0c8924907165bb23aac19126e646f438447438fb6066420497b3067a07c239ec16f03611cce37695448dab3eb4903817d8ec23eb40be46af8de631622bdc6d5256e0dac1b8834b0e66269c0c695c90c6e4f9c35793b700e61cf4326865326ea15ec0f584fd01a6017c81095470b5e152c30d8c6b0f8a1d1c3a18985104a2024624474390f629fc09480bb16bd1cf631b93b7031a4f9c483867909fa5bfc00e873d2ed91cce25b92ef2a46269c00ec59d0c6e007400a842f276e1ccc33c473fa95a05ea39ec03f00be1cce2e180928e371a7491246fb88be4e2c23246ef8096595436bc69504691b561b886c78d0e2f32361ca7b169e07dc5de46bf977a2b740fa8b4e8d7b1934b2546b1979e07d457746af8d5e307c610849d18511abe35784a109323102357cc37094e312a346d3750d13194c483468794fe07dc5af46858d0a1a1c56446858d0a1a1c523468583f61a12105d53f0416307a343c68703f607d452e468794de080459d468583ee2ae2341c2f105ce1b1cb21427184e209d413d901284e3434c138902a8c9719e433e863510a517a60c6972326e916461cc965f0f325c520a7d5f30b2102ae32c814f015202ac09f45d78c6e4eda2cfc84f0a11162e0c681b28af71fb49ba4553a77617a22a8c2ad202a426c15b8f2c8a4b2b2c20341cd854a)) (q (ReplayFast.packedGroup 6 0x1cc24187ed03d61f2c3a3835701a6470a3e2c81b155e02ec024818d0f8a2144bc8936f0d3e1a3432987ed097607ac3a394a717823dba3e2c5bf0f8a18dc40d818d2cea28c469f8cfb24f226144af859d0fda1d1c9a78c628f8b28cc22144e98f8a206c024846909d2239c4a38a33146218d463848e7946628c467d88eb2e62336a3e2c4690f2b4adc6a0478181125b42274c4b72cf2548c217859c88d33044bef8d1308d213a4404804926fa1e04bc897530b8e34d465b8d2b190633ea3c0cd2b0b7632dc69f86f311ce318a274cc1108d2202402484a326fa13a4bc897530b8e34d46958cfb0e8a47dc3e5970089d3206c4a396171a7e58844c189450f2a33ea234c469093749d4557446988d235040248971109e4084ba885c7182232dc2748cfb15ea34d2234c049146628c46088d411a265e243388309109e12f469f865124be20ec41c846919f61cec3e28d35030e126c0fb8aaf26fa34ac3848c55278618942958e4728f911a625e978a83d3196c32e91b8809301245d941478b8e5e02045c00d2f25012659897e30f0224fc51280d324f6072495b95d728ca07a44288049165e2ccc5858b2912ce2bf2024c781127e07a44288841256e0724aeb8fe30962469c30b817f0c1a267c328867308d2038c6a0891f01161574024804d2916051c1b8966f1315247e48f8d34933f1e0449f84b1234e18345128679026a13fa48fcd2b0c4e247a4c5ce9112ff1cb429641e98962469c3068a250cfe04d40f4497d9a6e1d143a38cb28a0f213c283497b8b8619fa48fc62d0f8e34fa283c4b30a0d207649c891f130220724a9c981130a24e4491967e8f0325ec49f8b311a264adc3c081df1082254c9b786532fc64a6467d92b71a82575ca2994651a6a34ac6418cb692f72cc449f92b712f621449b786532532344c67d8d4124f2261449197e3256e3504aeb945328ca243c69a93c31a5525ee49f92b712f6344c69f8cfb1a82506437a8c6292f724fc95b84b725de08045578d131a7e3504aeb8bcb1a6a28d469547158f9e540c38a4971837e07045fc4967894e073a4b2c0bf2d25254e60892b7128d25363fd87cd0f81251e69f88431a810e2ebae84ad0715250e25b84fe927f30440fa8b3091f31fb4b7f4443896e548c22148f7ac2a4e7a3e1c3570f85239e25093ec91ab1704b2448c58dea10c499a488990a2142240ccbf322065e323d8d471278207c23cacd3f1a564efc6314793811e1c123c0c8091a811afe93691fe8d63124424a8c988d5f13042b746838d8a1b3c3ff45fb88ea336a2fbc5ad085d164e256856f83224a2c4ef44e999f6129465b44e581fa10ba22ec5b717a1110e31b93cd232200fcae243fd8e8a164c99541cd8dea09ba0b4c339240500beaec862b0cd600bc02ac8f90bed00beaec92830e125c647f18739295a00bc1b784fd026a04f409d83710e6a05a402a821528f614b40ce81cd04df1abc633419d833a09bc81c82d31df909be16782d11e8d0736384870b039a09bc13b8279059e3afa137c26f1eee078c813426f85020fbc0f18e82839b58c414082771d4106767b0904d059a456202ac02f06e214b4aec92832e320154017836f295a1ce409e813b06e205a439a813509fa3f8c111821728f6067461a8739005e04ec33583710e6a088caec928306de05a49c385d504de0f4c2218693054611740e6426fabb24a0ca56802f09fa1ce409a813d02760dc439a97191fc60dbc0b48223042e51ec0ce85fb080215ba0cec709033a1c2c137827704f209c61308ea684df13a40f183ef204d067627294e52b5105a639a87390b8e19acaec85d5001e14b41118eab05420a948e386610d261a8c22d84430f7605c41eb402fabb24a0c335862b005e4784a3f813f02d20674055c2f101560b9a0cec7090e6a3a3c1568c1b183209c475d8ec304de3a7a0b4c66b0c5600bc8f0947f2bb24a0c3848e97012b239c04a82f101571b24b2140958e6a2692017d5d925061c242fd802f00361a6410a82170d4e025439782e90d0500beaec938701564a0c38485fb2e321ce40b4819d0272538c04a806300ca47343c9964105e21f64017419d82d257649c380ab25061c242fd80550e72171cb8c862b0baa0ff43d884ff11aa592c47b84bb00da0672341c02f118a48543ec456f91121ac45b045479d56115a1fec7090c5617549ef964d1f4a3a5c61a4169abb24e1c05585fb0cd61ce42e392830baa151c0b4963d0f2905a6b8c8fe30a8e15bcaec938701564a0c38487390b8e18ac2ea816907a613fc25a84ad07fa1afc341812f018657fc0ca89cd00e11afe39a802f118a55dc3ec456fabb24e1c05592830e1217ec39c862b0baa04e404a801700c6474c3eb87bb07a610044d5868311ce12d425682a08a8f1ce42e397190cd61a4c05587b70d2a57649c385fb0baa1e0440c80af895a13fa055c66b2e323f8c39c85c70c5657642ea969f0bde110c02686930d32151c35f893f2ec2595c4a180ab0cc215bc05480ae928712dc071493f8c56151cb8c95d908861a4434a92830e1217543ef8fa511ab3a5cb8c8c6b11135c649418c672c6e57642fd87390b8e52b44208c3f18ba316446a8aec8d7f151c31595d908861a5434892830e120154b8c85d50d7e1f7c7d289b518691afe2a3862b0cd6576422186c90d2a1a4c34885ef2d3e013494187090bf6) (q (ReplayFast.packedGroup 6 0x11de4238fc7104632d462e8cd924da11ea185c4e11a02305c65f95d726fe0d542468d3d1222034c63582410476249c45f831681c3064c7f181f926d62fc460b84910f96211c1858bcd01c22fa4320815f267e23ec47e928f2376263441195d5181e1cecb438c0c81c34dac0fc89d1108e12443e5830b179a10541b182f30872042c28c878708ee26e40ec829506da424c7c78f2301425becaff88b500a621d40704787882a4dac1b184910f96211c185933f0f0e23ec47e852d251e246405f872d131a208c4d481a5181e1cec2d791b718190c2e06980f31f8e303a156c63d2f1a4d349db86990d42084c10b86a702624d543978705055a0c2a4d4c7870a5a1cd405f8f3921aa04ec899478786da433a0c9c1f90406064c93d8ad8832707e41018fe313522b645878b392bae4dac24887cb108e1d844888b2d160244047e394fb0b660d544c2898901a62c9c4af89052b7617243c38197032614b4aff8f5f15da076499f49d798d6273469949ad979a2734606453f8fa60644bbd8404889314fc4d68449138218dcacd81910fb64374268859c939b1bdca174449889214fc4e5c205156111262248841135a14fc48390210ca627044d2c637031a4af2224c9ad0a7e07e422489cb2602304a224c53f19fe081429f8ab1139a14fc6338415135a275c4ee93012bae269499f88fb11fa22e446b8cbb04760fb468b8d3903821d244378449062527760fc853f1825276637b854493af0d541b18c24939b14fc0fc8205135a304c54084d3132626542ce49cb88de345a4e0c1f9182526e623b852c936314ac2d89348934b2694674848d194926b629f89a784062cd22a8c15f0aa1269624384851935267e26986a928e210bc42d46a989a61aa407e861903e1262e01e83c9019125c606c977692a70ba4b3d82ec8a7f254c29f47a38d3a1e8a154c84b055125a63ac842f2549254e3ce820512a6259e0fc8a7692a71f3c425863d10020aa448394530ca249c4382479d909618f43e7818d0f3a4084483864d0c3615249cd4947a56a4ef24a0c46f17f524fe26987b0923f138423a879a921b19640f548e78ca607aa29fc53f1015203656c81f714ad17f610285fc9017080c1028a568ff311bc55345fd83f2291229fc6670bfa5e3c31a884b2bae514c33f96f10b5e19449de873b04061fe45968b27278614ac30f85151242245c48987770a7d1fe61018b1708de1f3c2ee884b0c6a1fe44058515164d202e425914e8f471a8c3af46bb8dee1e22358c46f162d190623a8be88bfb07e43e782030c6a212cbc0945327b620042e38ad30f3e1bc43d18ad48bf3134c346449ba7de03ec014445d890e125468a444b8c6e134497793b12f665bfc5e5865923f240f20e7c1cf1a7d0f2e3e58fc6847f15a42d986690e8e19bc0e0939f1012254a0e7c49b0092164c11f844b22fe07e40e795d71821073e0fc83cb10921d844be81cf06aa30449bf8853204204d487e41cf997232cc5ef86b12076073a1e5ccb718224c041e58c3b1a260d54424848709f623ec47f88d7128a21242438cfb030a318a225c23f0936164c024917f03f2112c42488531822514caeb8c550e121d844be918e889718dc2fc845d089517e6acd87db0322109421690dd18624bfc5e4444b88960f2c22ed27b1821112e4248c1108ba344a1e5c46f1a2508fe24d823f0b2607e42638c10847f164c24d823f22fe07e41e58bf9188e339c54095d7082a0d8c37a8d151a1e15a42d985f8879719a431b81c108de0f2c608818d150203bc4b18fe319fa07ac2418653038a2f2c2258419140256da225c84909f623ec47f928f128a571c9688d2c87970d2c1b18bc913b2275c54095d701de4cdc6328c5b051316bc3e1423f8b26126c024917f0c6e212402797b1179210b41b186f503224f349768c090e1216ec869813d2261061611d85fd23b100d623781c1091a0dfc8d292d5079625a41f6844b030a0624320880b101a1aec11f828903ba00d44a047c3901219bc48647958b6651a233bc4c90b8e1d64aed861527a9164e0248d208937012424d8d2088bb4d9422e458f86aa13a6379858e8937080c598445daf62575c5e58cb71a6a117469544698a561f0a024c04917650b0637a93ec8093012423495c9058249dc2748c11285233ec0df818709365e442d7885124ee350402495c918224df42e385011a56243c69a91a3196d13a616080490b2611a2160c04908d2572427486770582126c3de8947009211a4ae4937d1822350469f8cdb285233ec69587cb082616ecae192d11a6a25ac2e3928f224644dca0984af233d0b061608aaf08d20124ae49274858313a433b804908d257243ca937d11ce13f43848d3f285233ec6318c550581239e69f84ff095e120c6a08cb71a5616ec37993ed18c51f1620e87288f2b11a402495c90a061424257849b009240844a3878126fa171c09e85210e1225f43b08ed9231e07346944677ac4611a22f4c13d204113a60248469032212b41c586372b8a4f3401f817b2e360e5420086ed2dd60124234838b0f7a571431b93cd007e05ec1ca971b032212b420086ed09d22abc05d87f101920064ae495632a8e1cd429d86770e5a07dcbb58f6a89d312b42008637279a585caa244699a2613a455785bf01760124234818d0f2a206c40487c5128e28cc518936f2ea61a7c2f4865319f6) (ReplayFast.packedGroup 6 0x133c3fc84d726fe130c5e091490e8e2a2454588eb150d11261028203048a0ab4185899324f62a7c54b8a8f08ea1032185c66b2de22ad2156c4c7040a080c122866b2de21afa122c66b031a5bc439c863509c24a4c224824525764dfa122c66b2de23f8caec866b031a4a4c224936b123e5a34a5688412de20914350886a848b06349498a3f2355022605b81f9182202dc1028aaf040607e40b884e10a4a1e74aeb82ad0bf602243b0897d048a135c8a4845d0aa1091604480b7040a2abc10181f902e214943ce84770615022605b8205155e080c0fc81710f3a3f8c2708525055a4dac044417196622b644ef86b113ca05c452b866b2de252b442095d92bae2ce45808b17048a2cb459388090bf905c633596f11eae5ec4266817114a229645238a4d0916108488b49e593ca295a4efc9df24f6175431a84e12c96279452396c5149e292c1bc8a4893cb52b4420866b2de2575caec8b3912c22c3a4efd36b14ad2776607885f1819264e31e87b502de3cf40d8935f132527562d893928a971d24b60445d88ba2772267c18d0cd6584439c89d50baa18d43e98c8517e64a549b991cd02ce126c2a58acb0a725cbc20341dd831a32145f98a8282e31f4c0cc84cd099e1ed40ee81712d3d27762458ca2935357cc8d649958c5e1ed490049718e9625c24c9d4f10ffd2636373861a923f1ac44ea891e8d4312441f0896113aa1a8447588b518692586596885f164d21ae6758cf922fa33da42fc49129f5091624a82448bfb1d2c5e9950a88932fcc88191aa87d7169c21743dd87d641da1a0c215042e0d020eec1990fa6077205bc3dd089202dc4b0447b840617f21eec0b707ba277c42f89dd131a11d4102886b151a2a949cf8989120a11ec633486b83f227944c680b710be11d422484e12bae1d84429891122cd217e42f89df131a0e8410283dd016e11242ee89a910d6264c4ca8aa511d62a0c54e486b9fc621aa42fc9df131a07e4102820307ba02dc52a8ad7162a575c0e08809091623ac5958b0d2f62217c57f49df931a0f7405b89e908ea07e465d840d13bd27a64f484c7135302dc4e0498d83f2081410183dd016e26a454a89fb13f22f9c582898d2bae18dc4f68cd694030704404885e93db32443a5818d036a055cbcf934d19a526a64d481f9016e304c05b89ed13d208142248a009407239c33c45418c3e16c42a04a01831a18dc2708853120e4084329937503d6135c9e68133156127b605b81f9182627a410280b70892138442989070ca6288c55849a983f2081405b89e913522ac24f4c203016e2cd24f2c0b71825277e609927b19fd277624a848b194921ae0c68637131a21ac0da46418e8a5e7a074c5192ece072407495890c8126a628c8c13146e5d9c496c0e90c83063494995d7085e19021eec0b708921384101820503f22cdc5598c15125a28ec51e8cdf02be263465e95d71a761d24bcf83dd1a61263631b818d01de5bca496c637147628f497f468f8cda4f1a320d2e9005205ac2c54517840a29da075c16b04520f5a072c0eb01ca57fc11485168aa315446768487193d154624684851951130e24a84911511126e0c693ef0936190401444518bba1542227cdfd2c96417a206c495108e0d548ff840d26850c5e03993b6849722fc203401f8d1e011400f80c883bb13342028409071a092c8e040e18922122c54d4083831e020c0dc40b78986038422486670b9e2634b69880b1352277410288090916211c337846f038218d42708999133a2a3c3a3939f130226140fc888725c624e445d8a7708a2113c2b3818d050a0df494e859d276e055c26b803f03ba1f4c05b84070472018c18b80d303d624b496149dd840a2ad24d4c205154d263626180e10892202c10286bf956a2a9c4cc899d0ff21afc54f8a8312cd1afe245884724f22624482933f14fd190648691c8898719040708449040a2ad426186bf24f6259a35fca9708ea211c54f81f90922103453b84c72da62a3c35f84fa89872ad442389670a3226744cc8ab50986131cbb3818d24fa2a7c54780d302d647fc24d8985155a248c12048bf8c361bb6376974a90eb1d14573464181c2202a1a2c201156909162458ca681c311242ee80e10c8209140c8929526e61494976815700e607e44d64245868a072c43a824508de07e45e68bf1108e22d6ba2933e90eb07e460b434589c2575c1568345123e211c35081c11012206443a8cf8903320240e0927911d626044378cd88113063431e93b7253a0224435938301c65ccc26b80ef266d1a864238d11189233ac3a28363082a12443e5958109f50d1627082ad031a575c0ef8d3d18d60c2c67085b301de07ac3298bcb1a661bdc59e42ad831a575c7f1863d2f1a4edc35082150d4e0ab43ad937f03d60d14329813d0c951496aeb818d0c7a1f4c40c92952eb64d342ed81510a4919060708641040607e458b8ad903822024aeb8b2d10eb1e1c515485faa161e1e43789808c831124189c2031671064e3fe92311001038622481f90326038493d8191252a4dcc976815700e626b2070c19303f21384070830b08ee2fc45f084dd0922211c1aa874723fe260c4c288db11762f3420a823b07da0c4c1be828508bd11de7f184e12bae4dfc93480d32a92120c1568847122211dc23a8cc50796336223bc84708ee1f2c67c8c9d198a30fc120885f08f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc5138a2d0a8228c211eccdb198e280466c40e981a6575c0a5881b08ea00d405b84e109ae03a424a87c7108a331466d8cd9083218843a594350ad21174378859719aa14a4047945a830b06140c4814b092a022440d84e110a602dc81085af040a07be1608a7e8313202c0c4814b016e21140f7820315b2575c93d8b2d047e2c5a0f7c0890296206c2708853016e21141018ad9161e575ca2989608313080c5804185840a2a3a0a5c1f9031218dc0a586bf016e0224270818503de08f45fd894108de0c4c5f8446f8c421214225cbcd068f2124246423d95021a220f7c6bf016e18841028189030a052c23a8a97156a26744cc8aa714ee1fe40c68a83109224fc54f816b13461f2420c848514fe29f423b87f2830b062431b86bf08ea06140f7823d08960c4e93793cd02ae01cc04789ac847b052c05b8185047a25045f0848f17e20d5442484190e8613ea11ec18906264d34aeb814b016e1afc310823d08de13241a38d272daa31642d9861c899332746138485091b476423bcbc5267d0d1e3798355090e5b5427d88ff120225144af92d10a961f2467c43139082241c8108653134908f623b8ca683df18dc0f74185816e08140a58189156a2a9c53b8a8f0ff25b4c243806b10922a7c20c84fb11f623fc46b8945030a29fa0f7cc17147e290497f8ce0831307e4113880b0626062435f80b72bae134c07781ef03e2578c0de86190b92080c5968b270cda1bcc29c4189816e21244058313016e06241018ad91602575c0cc84d12f664d9459681f10e762f2c069858f164d06260a580b704062c5c3588b01161e121420c835509f623ec47f88d7128a0614576414b83f2168410280b70d7e188423a81890296131c53b8c1717d227444e98bf1099219dc60785b3179a10643e4884923b21bd41b189730f16257c39687890a5a1cec1b68346829711d42d08189016e21240a54189a4f6305c9358be8829716840cf8439040a1afc33380b70c4211d427086ef2602273c5f08bf1091a1f2420c83550e8613ec0eb92f9047a1e845e691d904761bd44b5896d12e6235c8dd88ab07ea052c2f382830312233c28d886500f91d0e47d88ff11ae25140c28bcc8ddf2ad460b8a3f19c21bbc9bf45a183f2081405b82031672295c56c88130b024b4c9b5927b2bae132c0e4898f0c262c045878b2d28ea168424684190b6619cc89146899446214c3444741a8e224b2377c519125911a62dc86f308d111d605b8089006a073c23a83a10f7a1e94212911e8dcf239c48346bf806a02240e746a18cce057cbbe461d8dea5832185c7450f12256c48e928f16e106ce491924c806b19ac05b808909c200d439c94ad10820c2c9a2885301ba18742e38bcb009e112c60796a3181a06cc3a4873b2d2e2f8230ec089295a1384429830b0cd600d40c89611190e08144cc896708f7064403584d10f610c2ea568841006a02dc04484e110a611ec02782270fb618ac33585d503320c2c30d447b88f600d4a56808909c21874429464580721ea2261c8090985133e93d84ce80d7112c03540d181a2239230ec4d10e850efe27083be8bf70f3c37741238c32048a2fbc667228515360248ba481131f840444399a9be0e62013c0272db914e630f893a8a4b18ec2a6429f81b60a7a291c7cf0ead131628694aa898712744de43918c3e31fa0b3c7e12ed500d626294ad10821ce42d7866b0c5602dc270803502ce57640278941177e2fc46068bfb0fea121447f933f1799059e2fd80358cd618ac05b87e10722321c0c69611006a5764949874102de059c492861c88ef34443228d0c806b0e440c68205016e00d44f584c2806b131410287f90cd60e440c69611016e1f84a5688410e7216bc31584e110a611dc54f8999132e266c5538a970f92267c24296d3151e13ec47d88fd11fe235c474888711a61fd401a96b915550e4605b87e109c20efc1018739101652b405b95d9098a21042d7866b0c562c3c3588b170722121447f933f15d9131629185f7032252b439c862b0baa02dc3f084e110a61314b59903d0dce14e40dc4523840a52b442080b709c2149420c8523153e013c5df45238fc21384a56866b0baa148a292d4ad10821ce42d7866b016e1f8427085250bee17ecaec968d09da214c6068c0f17e2189437981b30c8a1f24968873b17c225ccb728915265201cc4ab45fb840a259a2fbc525295a210405b84e108f6013c113455194ee07d452b4525a95a19ac2ea80b70fc21384291c44910a50e463fa8b26815302a4b634347a8ce0a541c880e5068d089611289a9248e040a261c419084a2a4a19fc6d1141106ce2d9866b0c562bdc9e140b7816e02240e7833f0e7207e4335862b0112304c261818d0be605bc0d987b70a4617b2261c089134d11de0c689ea867f022419f8203166a063464384772bb24a4c49291aa88ef02244e5445d8e962f4c4c8444983925c921a0c0ef06825e620aac16702a90cfe04489c0861713440cc8bcb2f6647e40f842eba8fe529417542ad8ad2275213fc18d252609fa122c50f0a2217da0b8c33f0ea102260fc8205040602dc0b88089048a29dc04a95d92d1a52b4420866b2de20ab460b4095abb25a3433587390baa18d43e9819126e6473409c813d00aa14e43fb8094855b27745f84245855a080c12294ad108219acb7889930e720814270830b0892) (ReplayFast.packedGroup 6 0x12c40e48a2525824ce437d8067052a10da208c20107190bde0ac819f0402104425b927b08520bdc024817708ee2ac468b95d72f6234e43b08cbb0e8a320223bc7c716dd10a66a18d33156a10a40178861009110460cf838d082211d602481770f7a05741cb88f315611046335862b005e1ce454f8ab1155616bc4758411154e1fd425881c92672260c37d91ff052a2a3a1c6cd431a022ad4a26831307190bde25b947125de49ec0cf802f03d20bdc5588aa7151e1e7c314842910121d1ca43445d953e23ac553439799fe23ac68b438d805e0122197c32f016d06862db81a0865f00d46028035065e333a0d0c6270f960682197c035033e056419781771a42080455495d71a3a16ccaca8d1b0b923f4a197c3ed006a0cbc1008aa92bae49ecbd88d1d1a1208fc656432f806a33cc0c187cb04022aa4aeb95d91a3a346c313862c83431d1429581a085d70d44b8b424b89761ec20e2c74b0b6a03649e5416781b208f205bc52d02ce02dcaae81c483d3577c07e842f096a51c4977802703320dac31594a105ee1ec48ea84052cda1f5c197949505d5071601a8c05006a287c50d8a83164102de0e281e906d60e3412580b708ed092e60b80b785e623e425d80fd2ba602da0f4c1c507da00d46848ccf11d633ca0e2c1c52ac6131c18541c5852a089c0f484af2916117c0e28acf15b61f2c9b78acd159e2b5ca4883130091071699c839682cf059c22e81c5049611d40138be888eb00d4667424b8496009cba98c1718262f845fd87c71012128440f898123764c2c02487390b5e0b045e64027832212dc2218c85190e009a125c035180a00d41f6824b1a12348c6568809094257044c091bb26165a2c690424b832218dc3e984cf252a5d6c2ed815104950716583845d044e2b6494c8199096e194c0e281f126de2ce458b8b01166a202425095c11302260c8dd894526160124017873905ee295c3cf8bc12d021d1c1ab857b21cd117693d8be924f6117425684ff0a0615ec4288c1718262f8421387470dea4474baa911888bb49ec185c0351809059e0b3830b08ba11d460b847797e22fa44758bfa88eb11d423b848d0c6e33fc6758c9d140a281cbc8927d03824e7cb9981570cd226042478a9e891b11dc23a8637091a331c66e89fd13fe070493c979124fa5ccc4c081570cd22a5c247c8871e5112360c6863711d6284c6538d1714225e4434f936f23fe5ccc2d780730ca6261455380bb03d621ec1ab80d3025111de23a8477198a1f1c6758c9d281a12844c091bb091a4c2c024448d805e1ce42d78a9f06ae4f948d0447788ee20446638c9324f226144af848d009218841018c34891b1d1c0178739152e16bc9a78c3488ef1f1c475831308260124a56802f0e7216bc5538ca706ae129c160857b085a436a23acd0108df338431b846f1a8634645208a3f2f2249f434f885125060dfc2c897330fe200fc55a80c901763cca237c7c90626104c02494ad005e2ad468c8cbf06ae1264216911688bb059c1c6cb0f071a2ce2228cb0f071b2c1c4758b16861700d4185838d17da2fd460388eb17c90e3631b84d7006a5bfc9ba8653037a19740e28679072e2f041c684510e8e452425084a719c5114664b8ca1098632321c6c4d7195e334467a8d0b09324a7a185c03516222c0c58488eb1645059e185838d2b92112c6098167005e012460b87c717e20c4c5f4444b8c6e214489085091c8615ecb25962b210609ac134915f2e423b3a0b3cc1702ce2fc45f08a77094e0d5c2df90db058215ea0b3c16717e22fa45f08a7708260d5c216c4fd219d059e3f094ad02ce1ef48b4438d86160e3456c407b80f601221c6c4b1144a0e3459c8b352f2221449418bc122ce01240bb8fdb0e8e11421c6cb39161e2c0458384a70826445a185c035180a00d41c6822724d25d9c24180d3085a575c185442daece034c0c6803507da2aa46918cad19e647fc1ab85bf0176261443d933d02510fb601a8d24871b1f84b458035222234846678cf30627104c350430b9a4a33cc1e58d1c847b4b641204227806a2c82102c6f12c11080e3e3941325ba47620fcc16b1345078621780f11fdd06260b2838d26f1061696296a72785052e11d83ec81d3166c81e40e58b6e1bcc18540e1a7225fa42c540b7adfe13942ce403583f200d2044c20d115100d605b814b0f8e211401a81890c6e0384608862101122fc40c8818524de4bb45e68157181a10b40f0408981c200d460880b701122fec4a0846e811306240c280e113a6274423a8be9006a304407480b70296211440d808909c2146410289b909e603941b682030b92214c384870b21ed081624886210895080e64a8144830b145c070c18901d2052c40d808909c2038426692ef2d85038627080890296206c0c480e90d1202dc07084190309038610280b7006a052c0748189098e1384044881b0d1245fc31088450cde038455381c11012571c3948981125621bc2b38aad01fa46d453e4189844e03a4405936b0406575c01a8089039e02dc0a58b2d162e070440487872b8d06161028a9e81d311d40c48637030a03a45f089f1192627cc97f40e9831206140a5881b016e02242708853120e4084a2980e90b5e1f8c60641e18df20784aea40e98ca619440a584950c6e02dc4228475006a0634aeb937503d610bc06980e924f608f49e6934d25fe)) (q (ReplayFast.packedGroup 6 0x1cd407c92b3017e3d2207cc2ab0e5a0fb2067d5cb045e012c0d840cb85560e3205cc6952f7501ee3ee824c804f01ec03380cf004e02e431b80cb10a24a0c0fb81af01f22a5c9be8af30c8503e6941804910a207dc15580f915e61cd421485010ec22444396919481f30aac0668735017e1cb47b640cb8c6e0aac06580f904fe4df439a949b19ba335405f920d0b762a1466c85c71eba4f148ba427f8556526c39a81f7055603343de910906bd03e601782c2819706fc06580490cd2057c07c810b26fa21a424a8d2f017e33fc2dd85152baa12a43e5864681f301240df81f710d22ac2065c2ab005e104205ccb070196214415580b9005e01240bb87350e5a057c7f440b990a24a0c024817702be02e2065cb07019601240bb87bd04fd032e155802f019a1cd4396834514ad02e615597b9019a3bba013c0cb01722fa41558735293657240138cc50f96331c24e88290fda451a05cc0f900920aac0af87350172214405f872d1eda229c7f440b985561cd4024815f0f7a02e4bb580bf0e5a3f9c4538f6a81730aacae4802705fe0e5c08580b90f4a03347a6435f817e3daa07cc66b295a0aac19f802f019a1cd407c8a770e5a0d1605c8f4881f30aac0c695c92c221f6411184fd01f1032e15580cb068a214439a872d22c90d1602481770f7a2c1c13fc2ab0e6a057c13f872d1fcd09fea0d8b3481974a0c01780cb06be295a065c02f05561cd4bdc80cd15b20aac19f80cb04463c9425b927b03325fd40f840cba9221144017862b0cd612c440b8a2501963c92067c07b00ce033c155803504fe1cd43968345199e0aac01a8d2102be02fc7ea88a71e910d1601a8443044e02541a28cf2874b0544a58427f806a09fc0278d2284ff00d4b458edf0f7a0e92067c0670752089c0678035180a0aac31a84431fc61cd439680bf04fe3d22221c2ab0823033405f873506ef1cb47a440cf806a3014155833f0cd60634b0883771fc64a4c39a80cf04461f6410b8373063628321bbc18d05561cd406680bf04461f647a4821706ee0c6c82987b087db1cd47ea43a9ad1600d476f87bd10a645a213fc871100a229c13f43a58556033405f8f4c871b1f64a2286c923c501ee033807b07da2ce41c681f719c25e442d79283009221440af8ab526fa2bcc6998d3d0e5a1e621c6cce1071a01240df88691a850e36017824b83ee2ad203dcce100ce0aac1f6807b04962144941804902be2ce4ba9859122423f6c88783a9074a45a4a219040849701ec1f6824b00920e3460b8d431a32009c1e68d00871b2cdc58c81c110d1092e03d83ed0cd62ce46438c17147e063422196111a02092c237407b87da305cae48b3880cf019c0fa807a8677154caea41ef8f9647fc470975681531754054407b80ce0cec1c6807b03de14b494180490c6e21440d7841103ee10a454b8cc5198e2bcc40c442988ba057c9be8af3085233e43208cf6885323ac68695c31a2107be03381ef0a5a012431b84292b8a4f340ab8073007e05ec0a881f708ee12542468a9726fa57d466a44958c6e4f3403995c502ae2ac49be848f9a5e2734633448d8f8e1a84985842712524a3cb108c4888ef064431b9563095a5bba214c1f708510bfe17f8396885301242148cdd152e33149be920d19aa570c2dd8c452c32171c5b3914a885301240af82ff156233fc9be8d2f2b8614542dd8d390b8e3f4cbf4914a85ff057c33387c706261e9454f857f26fa5da20f7c067005e1ce42d7852d05fe07dc5588a97085255745538a8f094607ba214c63708524f3217fc7390b5e00bc0df81f715622a5c54f845d030e12a42099563151e47fc1608983130e15ec46d888f2e1a079417f90ce889712ac160407b8676112c428928300f62c1a225cb07067607dc22580490f7a05dc0af8b3528363f62225c02f14ad0e36670806706760e3431a8851167252b40fb81af089614b20d7c1910fa64f3429f977b035e4cea225c851295a012420885911a022ad468c837f26fa2d9c699851522251046ab1844a871b019c19d8b39082211dc024815f0c6e0e349e68073156a4df44eb4477805e2ad2214c4ad09fe15ecb2d8427268110460fb8066867700d46678035082210a41138191067634840af81f715524bb49b98c531a3601cc4e6433b806a025419d4429806a348c027833a882300d41f68411006a0fb44298635044e286c67981f715520d14214808f0b924bb40d886170fe211d6262855c88530d146908d1b16ce570c2dd85151a3a171c8a54345ad1a57641a24411844e07dc6798aa928a62bcc1a2cd1b2b863472197c4a919e50bde3a28794851300d419d41e9833e07a205bc5b30f85019e05b8067065d0896397959c80cf019c428819f250607a60248177037b056c7ed406780ce2fa40338c13182e11dc024802f040229da033c19f00ce14b466e8ce105ee12dc93d929925de331c0de81e90092199c1128cd50c664ed433c828919b1089693d8cc7101212dc0cc81f101a6080454b95d72f62336457c8c9283d349ec6638cdd005e08940f48a9719aa324c25088d485ef33740cf966505ee01240bb815b1f910bde017945480cf067c29682f700ce12dc9778bcb068a0894024847704022ac2112c4b725de4ed45e5819924ce07c493d81e90206089429987d704e5019e17b819f0822080423a866b005e4ed454f88eb154e) (ReplayFast.packedGroup 6 0x592a4c8d78523f6012ca5a497d9d023cfc1408f668acb07ac871856487b3086434c82130d561ee41ec445d88ba2ad24bdc4711a1125de01a8d2092e300d46294967806a33ca1abc4cb06ad258601a84731a112556218841f187d252e79f87e91ee125068ae912090d7340420d8c6a8f6f11cc68f43578b021edc002431586ae0c522d8c86b1a4506162d88184916b187c990456d908e22d21c8c39113610fae1f5856c902310ac408445185ae114202ac66b00a914fe01a853e81cb210c07248218092208245ac48b116906b601f81ac8eab1d54ab7493f8fa24c92291c4bd0a4524ee253897084e719ac13944e3806a138a217c0fd085e4f020a5c41d02950a1e0e08473050d080e2538202925b4bec1754403aa9209440cb840291cf11cc68b48398c76239a18ac0d906290d661ac8838925707e44cf488391063492492c4312609247e37a941885071bdc03c828292033efc87585e321f523f620e93bf0df201dc4b988ab050523e661393bf19610ab667b82ad19f11146053845086271f2418947d7806a1f5a454c19f0bba22a247bc1f7156123ce0fe8ba691d3078c77346659a42406c68d8d1d0cca4bf20c2c5150c3e14ac0c244e389c6105420c8b5c91cf06440b589a091cb092c60b48e1817e3d4a469c7fb0ffa15644ab40bd817a29aa42fc5c920410c2e0fb830a85130a241854305806a0c1210fc035043d2136483864d28a618d499d87a703222132237c84710bd00b6016846e90b7216c554479f974e211c5dc45bd8f3e16f2467c809174122a60bb87bd02b921ae424886a914f080441d4883806a2ee243dc62b1a4121c63e9923c90d7210c6924869976a00d46914865976200d468e4861980a00d45a4483b90762cd242dc8471569154e2a98b229077210c59c41c39a4a34246908d1d0386301203fd0dd2a4a01fa41cc41509f520a63768aa89043300c01a8b44903f2ffc01a8b42903b0c0458b481983ea30323cec79d17c10d0ea318b3483d3080459c41af8c6e19ac0b78343035d070e0e181e89023067c4a5841b19e1202e420827e868b29a41a28b4688272e2c5da8413173109365db8b9f09462d1a093cbb5156207dc6094121849a2c7a08bc117287e3a1a08bc127022e048473847f980f2220a3fbc8e12e190cbe1978c048fc72ed43eecb8b02ba2b1a3ebc30516411f0e404849d28651edea8894748f6319b4b5e47a984022c823d0d47110b51e7640488f68f3302fc2d9918502763da23cac63727991e2e98688208f1303945be46018f122b1a102c5290c0208142b14789840e29aa3c3c94b086916ae2d58aa88ddb2e9c0fb8c048b572c841008ba68b5316ac2d4860926a11ba65d580791589144601a8bac899b185c376433185b20c642669254802f1ba419880168a1f42bc7dc85e3216d0fae287851107d50a8e25684b505451d6605392de8eaf07d457644c3898637fa3a8ceeb1e86178c7a642d185a23d3a037c6c500de55ba364c6e90662498a340c681095a52fa037c6e32a8201bc3644017802e498a266c6910d26133412a474b8502446a3a1d0b129ae3d12390c1152a311c1e02096288c3b099c13191188227187477081131cf51b9eab395690dcd1bee83f8ecd04d2446a377cf071e6a09a473d43298f9e4ef419488388dcf1b3c3fd46c980da227a35fc31b0a05005e3748cc3002e0952358c6e3070d005e00b9261235d1a8636287fa8d3f1b14904458f8f9e166a228c451236625542c74689a62238722c7d1b30b1d0ae6850911b0572409233bc6772e7a41ba33bc67704be3e9c81246779d36097475f4643a04a097c83745218a42147c006869104a919068ac90b3057e3d1a2cbc59722b115fe2bf91528c5b40e474d82812049189e85690350572451a30ec10f023a3a222f6c25304a21a4400682328b43094412980172b05166e41b96fd2e15165e81c82b9216516467bc82b91f15163e390883a8b17454c81b82d11e8915fe85882b9206d14ce38f86dd0d8a14cc3af4553908e2c8202ac62b00a915066978d3f0a8234e229ccb5f0a722e0a29fcbb5108a2ee229cc23b173114ce3ac842f042e0cd4a00451b8dba498a28bc6dd0dca2002280c69d2b31139615582a2899b005c15244c98dba1b1438344c58082561203fc195080d00ae015807e8987001c6b94111898639ec0888e888987045408f8ee0892b024c04b863d239112460d38ecc891b390471a85e31b4911be0d3816088a30c7c38f844385ae502a208c05f082110a636582e32acd1046099809287db03bc269944a87670eccaf08ba309222e3a1bdc2ab06f50ece5ce8ba9093a2e421d4c3a92d762de21d4c35706aa299a1cbc63312f50e360c686e686bf1d145d742b7856e3d3a1a2c1fb15890bfe17f8b4114b6081c55b42ff92ee299c0fe8a42858729ac5a481fb158d0a660fb8ad884ff348c0278c04849b013c56841bd8ad21d142d981bc83d320244378981076506f6337881c835f17b4315866b204505660b997072c8d03e679a8067a04a0b4488d4027804e019c07c815903d200bc15580bf019a3d3a0acc15901f2009c0cf8035295a05dc0de8cca82b303e4013819f02b20a647ed40f980ce009c0cf81af10a203e4017817700921ef40ad8fd903ea5dacaeb824d0976541a126c76112223f5a07cc0f928a906be01a8ccf01f30aac0ac819f0e5a))) (q (q (ReplayFast.packedGroup 6 0x6349ba859d09fe5bfc933865300360dac08193b5012507be0aa8bf1015e05540b681ef090610745fd8239138223ac60b81af10121bd402486210e5108e6057815502da07bc5fd841d0c6e0c244279719097a193428480492c960f345f08a7717d208ec37a80bb20ea3c143be936305c253820f7c4ff06d62fc4af5841d04722f8460b849903dd08e65ec8bfd13ca07be3a382fb29d905b65da80af04724adc4ac8b99031a18dc95b9675083a05b425d87ed13a6243411d81ee82db10742ce89b7139259c424e816c847305545a441ef9336113a0aac1ef02aa27aa0f7cb5f02ab055447b8bb502ab07bc44281ef02aa0dac284884109fe12f40578239009206bc0fb845c84731074310830f03ee2ad437a87f883df2e640aa836b09fe12f4a2e85091082120c0c3841d03de0e54181825b04720fd446d898326b62ee21cac0490c4259a45dc41ef815e2e820aac637015e05540f78841120e140c326964b110a120c0fb841d030e21040df8a8f04761bd49d09075155a0e5c38441ef910a077c0f784df0c6e0e5402485d52c9614321cac1f711be2ad2187c1f7154d07be31b8309109e1934b258885083a41ec0fb823b151d0556057815482db1bd48924155974229ac5c187f3173102beab195c9072a175431881ef095a06449a2815525ee02bc9e6877302da15ec39c866b060616bc4c884770e66112c6098c1717c22fa437a82c1084e3e5c18790748897112c47b8bb714d22e0425580d511b1112e2a781f7156a112c547454f8be2112c2a78b728be32e342a7c6f5084e18fa23bc1050b8610420f7d5c903de2f34ae481ef182657240f783950c621754ab183032c962fc4a758be087bf1bd483a425b8cd618c40d789ab0e0e096a0f7c6872c460e54ab183df176a07dc0f78a9c860719ac39c8631060507bea56884115662a340f781af15290f7eab183952c4611dc31885d507be1ce4a56964b0b5e13f428681f70be10c0e3be87092cb6153c181873d0f7617ba2f8ca8908962a82286c9f1096707dc54743dfaac60e54b1184770c62175439c94ad2c9616bc27e83df09662dd42258b9a896710744f88b850dae1bd48389027224a097cb2d8ec088ef18c42ea84ff0a12210439c964b08ee2ed44fd81f715662a340f7835104762a54830816f13b111de2d7848308ee07dc2598999151112ce20e8a8f04760d442274477890611dc5ba82c1173511de4e9841d13e50f7e28683df0be10e56259838b0f2a11dcae283952eb112ceae48933182624cc02495c92ac612cc2bd9623138225d24fccbe104062fc2259c9332ac6142442084ff096657245e6804912eb25d460b493393f224ca4fdc1f7153927e6024956313f215ecb1189ff100627ec2bd49ff8c4225645dc8b9904062e0a4fcc04909fe142425988410c6e1a1c4fc89fb849607dc54f88df8c42237a4fcc9d313e610745cc49f38a72113a4f8c41d04761294838497597c22fc43108202926723dc5da48df84062a3a46ec4a9139d23667ca8f8504ba3dea455c98b24ca51aa442c1f7153d201e30496ca8ff3210cb3147f38b2a035446f40b78382199c4278c6b03ea02dc5e695d718b91f0e0c187f91a66303440495d70fda349c4bc886f11b106ae0e08667005e514c31985c917962104327944d0daa06ac68080b719f11b562e493150daa4f3a0d5c6f50306056c31085cf28321fcc69e896b12da25d433689332376221429485f726ae06aa290c6210a4220ec58787c316711486017884f28a6141438484bd161e2c9c58085150dea08ec1a890670a4243a2141cac706e20a0c5cc876d923e2ee2141d2b7109e514c28284bd17321db45a48bad0a721f244038351050622ac46e47b193e22c5c67587c90306346468688430f620c04aeb8d1093e31884a298bcb1082194c58b8ceb06023464a328203194d27b62388c3493d707dc53f491f9086247a4eaca6513aa290c534891f14c527a655a8a9f1562295c5539459123d2796a1c943d195127860fb8be893bf2a9c0fb8bfa92b32ed44218bb8861b418c4ac954d2a92425c873830d1f2127764ee8499094e2e8a4eecb77093a2e124ecc1d71f6123f611d88fc93af1df48fa49d594da210c53449d386a20d9453049d182a21cfa401c1f728b11bae96d93a280db094c12888030dd6534c03691cc939f2a242558a728daf12ac2548b748be318c42f886d6939b0d441b28a889383304c4218c168be347ecbc296290be200448d492f28daf18c48fd97c50bea4bcc0b686d7233903fe07f8fee8ee706443ed88bf0ee517ce7528c330dee334a286c2d52a550f7e28c816f0c6217cc4f083df07b6194428682291382511c4e6472b87be1cac1ed49cd81b64e524e5d7871d7127061e791e90be91cae1e797b68df332d42ca8c5c85eb1be4395401980320bd24decbf1182647645e649b982d606c4020803f07bd1c1ebc28707036123ae4758c168a8b1514874827b225911d6297938f08e923ae5f488eb17e1033615580cc936301dc4ec492d925a47fa4d4c23b2111269e933952703e106d60da81b083e7580421791c103e6196404c49a584324c9a3a0c18d0e8207c24d1c473154d26861cf9404933b12ec3d046df8e121df436f8524933713f483d41b5836a18ec0498011008257ba2b2c18d0ac926661608aa0932f1d94878445d88ba2a5a486d549121a) (ReplayFast.packedGroup 6 0x1e942938c451759036607f80d883f718a449241ef8dee34ba0f4c4a70389064e83d8eaf04ea3fea0b6c8af227505560aa8427081e2fba0aacbe3083a2f9a0a7c841109e009a093c3af2556180a091c94d1001040e7378e5b0bc636d207fc8dd14e2129c4e740d9954229e42528a9081ab190c75f40af815e09a413a9091070e3fea057ceaf1daa09741c38ea2814b02945874077894a103c648406d84ba3a8a00ed04f227a09d476a4019803a01b42bd801909fe12dc342406d80da007400c80d52aba036493d84b703324bbc94c850303e2499c9b786590cba01dc30586790b5e03fc0f482010cf216bc9b78b17160202bc59a40ff956a2a9c54780af1561036606a801901b2080414c40d981aa00642a840d580da007400c955d058649ec25b819925de4a64281926703e24dbc32c865d00ee182c5da86790b5e2ee45d08b83015f1284160407788120cf40349203117e040c29a86750b49007e25c95ea803b006400e801f15da080453f401f96be007600f836b09fe12ec44480af003a01b400c880d040227a200fc01d00ee036403b80af003a01b400c841b01aa2104a56850313ee08ec00f820101d5007e9b786350d7a007a075d4591561035603b80af003a01b400c820101aa27a203bc019161e02bc00e806d003203ac420883b14ae52b4281936f2f22012424189f70c9e20ec31a8841162e2ce40e088090f961d1c4128981130a21bc45d8b2d05d6170c0698b2702aa01dc37b85bc803f41bc0ec81d71e0a007c7d940eb814a0356941885126de18d4281864d2c9627dc11d908303b2075c787801f1f6902be00e806d0032558c06a80af01b3080454f40d5803201b400e9563015e035442080d881ab0064036801d2ac602bc06a885101b3140c25882fc81ab0064036801d2ac602bc100801900da0074ab180af08360bf4258840309fe0354a768a8e81ab106c5488ab304761bd41f9906f06fa076422f82d71e0902be05780d5161d02be42080ae81ab029442880af8a0612c440640a5966a2c0459c841d047647fc25382032f52260a00ecb99003201b40528ac7003a0dac44484ff09762e8405781fb068a247c5a540af93aa29b200ec9dd003a210428189f717721f2c46789790e8e155200ec01d10a22e843b68bb4803b106c281801d047627da052c06d0032558c5cc8ac7058612c4281884110a22ed45dc8b830c52080a036c019256e01b417e92b7101901b695b82c2803b41ec03695431f9d006e25387471259006600d80190af6222200cc01b2ea6006c428850906d60d2c28184832f2216bc9b7866301aa049c00c84df13ee5e8c0c685d7071a0294039803f00be034c0498397015e10dcbc282ef0e4e007405d812910ee21e445c89190b0a15a467c8d3d0e8e5dda00eca9f155a08ec12097ab2ee9006600d928301aa049c9b7864d10a214241b5863d2c96140c32986510c9e5e44ae480ff003a00641cb8e9d015e1c74b84846705ae0b640a780eb17e2303c53b80bb0476036476e40eb910a035c11d8f891f0e15f476e40af8c7a234a00cc5cb003203aa00ed285003a11dc0574019ab1218f40aa970908ce0a7400c86170c32048c2d692091001006631e81b9127e00fc00c92a30e7d05563fe87fb0c2a1f443828fad0b5903ae31e935f03624a74b8a819301d6048cba44127a6de1934428850906d618f4b25850309065e4432882a9256e4c8cada93bd24e21c1439d92f1072e3a742ac9785024e053e2598be0824f049c5f88c0f14ee03640aa9776824f221406b823b1f063dcc13a8e8481ab006c9b7864d10a214241b5863d2c96140cbc89283033e0aac27080d5024e137c0ef97a30bae0e3401f841117820e5c0a783a1041222444788539122212048404155af560902093c0d500364dbc32688510a120dac28184830ca20aa495b87cf2b6a49c438283970a4a05fc5a48b8317425ca45d840d580362144284836b0a06120cae4927714d62e645a48bb91706061c3e580d50e8e5ddc45e88bb111e261432481e481d75dcc31e935f1d3a12541e4898b032603ac114896f2c820bba057d7732b1218f40d88957037205acb8a818f00525c24b64401da4664a1423b873f0361006e00e857b003613fc25b86c6803b006c057801d096e049a00ec01d024d02be00d95c502ae5574057816d090612dc25c81ef0496239411c8be102aa29da11cc637100608e2125c1ef02da12dc4ef41ef82da12e42418a6b177205545c1416dab8a055c31b95eb0a06210400e816d03de08e45f08a77182e12840aa4239838219c41258809094658844c081f723762a3c16085af0e7219e402486630b9e188449c85710bcd07be0b6801d13bd05b600e816d17410076a9192ef003905b6af58b4914d62ee45c184a302ab16fc160401b8036319c00d857b0a12213c42084ff090618dc0aa8bcd031a1fb4b3a8b5f02da31ac53f88d518b25d1c0f789ed004d07be4ed97a30bae00fc0c68165005208fc9f78c5c82db02bc624801b83de33fc057815502da07bc609818d0c6e4adcb3a801b097624343f684830bae08ec68b8d4315621f2c404874706ca20944c288bb12765ddc69c80d3071a22ac27e931683df18dc0f7818d256e59d400d848309761fb448682390dea27346808a9f0b7e468211cc18d083a08ec6e886df07bd029605294a703d5006ebd185d7007e)) (q (ReplayFast.packedGroup 6 0x25fa1a1c3a108f2053a0b9c22304b20a5418c83fe82b30e8430183af02a205640b9430f861e14b219ec2cf05a63bda187c22329d21f62105c20b02db05b4ad3415982b256e400a83a1004a180c1d78151031e1fc40144159802a0e840128603075e05440c78029024e467440a8159061e17ac00a86130cc245440598222861f180c1d083af245246720b6c0d502da0f147f8826d1d31056600a802508aa48bc0c7815884b7096c1dd83b7208d0c2631e87fe860738049a98d9e832704ec09b855f03260b848e84193827604dc8158dbd205218cc0c983250ede40ba0c9c4cd0ac501b60c9830304d201b2181cec904be40ca17ec015251a1cc43538713128d0bee00c831b0e6a088a15bc2fb056a0ada17dd04105763c02168c2d120823c04169905485a30bec168916485f70b3c1668f6c85eb41241668f5c85df00fc9bd42198fb6085410c84d10332102a176c84508d610949a195c685d70324111402585d6009450d42eb806a270a174c2e9113214b2012c6ab042600940098699043227f417594ad0e7e1f041d642eb93fa1aac1098699043221443dd83ae83d31f2c0f442d98d225272161c04f103e509441042c1802a085ca0842ad88da5d141ac42a9999e0a6601a8b8a836b53844f195af046502de09d8222804700340c695c902d61e040da4015816e006435286970e6e3d0434b80150466008a05bca1f006a271a011c52d0d4a008c11187d9016e0a92145c86d00e90a0e68385151a05088e17782230a59096e81383c52255092e09d902083cf12f4af541bb8376079c07142038696080c1044245ae86091482a82bd2015091615a82cf218d08e633584ec8457085c4984225844a43b4879876921e9089611287790ede43e2112c99721dd08268c187750efe461a101c7710f0646120fdce811e0209e47b341e596f22ea42558b4083c30af47ba41cd839a3b6c1698f7e839b0b3c1668ee683573bcc78a82771e39068e18e83748257068c74882bd18f1039e3ec9577113102de18f831d0489006600c837101ce1424420953d097612fc0f087ed096e12c4aeb8889039a04ac0fd8203016e345c11f8d38816f0064017804903f607940ad862306e2039ca9e84bf097612dc3f695d7096207840e6812b11121424101884103be255410481c1016e4cd40d587c327c908260f2801901ce54f425b8371097e12ec25881e1039a04ac017895503f601243d88c4883cb00641b880e72a7a12fc25d84b103c207340958889005e12dc0248b3503ca2bb2101c761167221ac635891106a2435a0fdc01906e2039ca9e84bf0962222428484b71082120c1048bb482575e8c2eb818d0c6e4bfcb998a03025653fa0e6c69904261a9c112417f86a21aea073c0e700320dc4444415d837e0fc2073c01906e2564c073817f0686080a07fcbcb0c9e1b52073c17f02ba03fc00c83710a4e00bc02480e7039a57143ca815700e6123a0e6c70916ce304c6a18d1719fe319c6978809250e14542dd861f0dee260c489854481cf006431b8083005e0f647f183710f02149c28c922f005257fc14d82e705da08acb2091c50e5e0f3c38b81b1016a01cc06980e70a8105fe101815d00320dc401784ff0092120c0bf84b5095a073448d824b0f8e19bc33385cf103a0704404935b1302260c4c28939128a257c0fd8b010e8e0b041a886f50ae61e120e6c01906e213fc0bf84ad096a080c01780490cce18842e7848302ba149cae2879516ce055c03989ad0ce206fc0e68241047258844048981237624e42f395f5196215c41604239abea34320e6d5f51a6505fe101815d02fe073400c802f0092246c11c824b8eae2f3211cc1e503ea2fec48f8bf083cb00641b88b0f162e107429041cd82fe006401780490c420dc427f820302ba12bc48d80a513f22f32052c75703ea02920bfc019005e0124310837109fe120c07f815d0406149c3848b6702fe073412081e504724d6c96e89bc84831c2431b826f18b22a142dd851518ba171c8b9423996ce18840f296211302260c8dd89451226476419d8cf683cb0bd46759699083a44b20e6c7091a0231ac69981cd083a1454896417f803218dc041802f07b23f8c3c085270c42173c1b884ff090612bc28c922f005257fc14d82e705da08acb20872f238a1c5c1e780b527ce034c073817f289a07945e689f9182d079633881bf03ca222c446894511b624dc49182ad11f21be42ca852b18b1080e5da815d00320dc427f8203047212d41208019005e01243108bb9158e2e845af88c51705090600c802f0092149cae2879502ae01ccafa8bac8473080c00c837109fe120c0ae820980322d7c1048ac7174210c41414209803200bc0248b5f0c42149c3f78bb91732233c3e2420380320dc427f802f0092057425784ad13fe2d7a0aec019109e568207fc01906e2142407f8cdd01fe00641b884ff090600bc024884f10822e2c0138be919c20a2c3e38667003200bc2938cd50b7648340eb815c81ff00641b884ff090600bc024884f108203fc5da80270cce057c6098d4308e207d468b8b35095a149c67f8d2f0f9616ec28a815dabaa076432340ff803200bc02487bd06e213fc07f8027062611c4101817702ba2c5c2568b0e8407009c23883130032149c10184ad284a3432101d42519ed03fe00c802f00921ef407f81770fb903fe00c802f0092) (q (ReplayFast.packedGroup 6 0x34420817301b20dbc29682330d261b2cad187950bda092c03b80d502aa44e479b82d3223105563bb826d1d89035683a877720ed01de03b828104d2056203bc16d022609ac75481d91ce9007600c92c70d8a1e04119400d82e603641b78019001a1e0439e801d0e121d5431d92ed0c2e064cabd807701aa3e9c74d825d1d51035600c852d01aa09d41348ef105a649647fb40d5803214b406a82cd05a6496475040d59ce6097473a4077803214b406a833d02aa01dc73c41938276509a0aac0190a5a0cf403b8ef704be3c1203bc0190a5a0b3492c902c803b036400e84fd001a05cc1b780190a5a055403b81ab03f609b413c862d204e3fc410a874103263bdc19e82bb2c620cc47ff4193825a064ca6d8f7683f73a6475f82b5059a0b3c7588e7905be58c20d5c07702aa036400e84fd001a05cc00c852d07de0a0413b826b1d363a4c10a874103563a841988e95057639cc096813b1d0627bca6d41ab82e63a6c06c836f003214b416982bd1ce63a54abb838b0b4101de0aa80d9003a13f40b9800d0362255c3c0836f003214b411980770d9606ac140826b0e5a3ab20d5c1ab04da1cb476241ab8e5a41da0aac00d0f0205cc06c836f003214b40aa94e704661a4c365815902da09a489c911905a60af479b8443214905b67698ecb05a60af473e84431d65056683e908d05a60af4784844320b5055606c836f02aa0564128415582e61e52057c0af209a0ad485f40af859e0af48034077879e5d8c2f6401d801a1e040b980d906de0064296801d04661a4436586c500ee457c8c5913d057a02bc8ef90c280ef006406c836f001a05cc00e91d10f0208cc36295a30a5a044c810813b017e25f2006c07702e603641b780190a5a033c00e84fd035618b410e800d223209d4765400d8032033c00685f280ef036403b813b035605cc4f781ab02aa00640b6852c80ef06ac0aa817301b20064296821b03f613f40b6800d82e606c406c836f00322714ad192ed269a1c740068c2b0e6a526c37a963117ce01dc1f7421b803214b48e885d3263256940b641fb83f60adc16882cd1d46402c13683311ff506ae9be870882ab05cc06c836f003214b40d5815504365304827421b84360b3ca68918b0e32110a0aac17301b20dbc00c852d019e055415a82cf052a09d4b1882df21490a5676982df1d65055600a802501b213f40b981b1008a038c00c80cf12ae04b481590431efa078c0aa8191279a101431883a48357006429680cf033a06ac15d82cd200e3a7c815833104d23fd20b9c10902e5098613b82611e09082e105827711c5082e7f9826b204906ae7a38efd1e6e0ad412e81ab06623c220b9c0d9011e04f409b80190a5a28a40178709272205cc396820a84b73e6c0f19144841746047b0857922f105ce0478a2901b205cc27e813d0262578c09b80190a5a044c385804d11c2078c05f8ee680db01b42c541e5a302422c135913282e717a406c406d85ea0b3c1698efa803b01b43aa801d02e609dc13c8ec882e74c74819416d8be611e4089c7ef0dee2eaa06cc0190a5a142427f8113019e1e0411986930d961b140b681730416036412a825b03ca0a5484c82bd21bd0a5600c852d052a0af4830826b08590a56849826b20ad079686a81e521e5096e12d82630c3a099c164913884b7096c846827d20ed096e16482b320b1095600c889281b3006406c828a841726d400c852d02720a2c44b8335041609f4131908d0ed6423a105c20b04d6418483482d31e05082e87990df05a63caa0f2c26b20d105ce00a81e502260064067878104661b140b689b50d96084c27f85090a5a18dc42792ff1f5a137c0b986730272171c14585470e5a3e720b9c0190226033c3c082330a12213c3628fad0d9605cc29641e582260064067878104661b140b689b50d961a4c27f852d09720a8c7d6828b027205ce1ad822482db044c00c80cf0f0208cc348816d2a8a1e542f6416d822600640678781046613fc34884b504ae056631b8082822713fc00c852d02120ba43ec80a72e821a4c34d81130e0626ac1968253095a039a089c0a70c7a020c08989ab0f2649740d84113865a0952084c0190e69039e00c80e70a59036644a9740817314fc2d8400d8c060e841d7919d001a006405c400d9f3e0034026c01912fd003630183a1024e0ebc0ac80450446116c02697790cd605dc0c68f9f007e003c006861902da5c544bf80150742180c0bb9021004a0ebc8ce86a3024e1a5411184530dd61a740b9829502120b0c12d80d910be1c1410540d983ca044c06c42c38742049c1118295075e114c00a83a1004a180c1d7919d0d46049c34a86eb09c63b7c34e86950e361c0c8c6416d802a180c1d08127075e0564022822308b60134bbc866b02ee06348ce869d001a05cc229803f001e205434a86190c2e183401288410ce60bbc1a8883f27fe0c3c38082f1052a0de4161816d09c6103c679435190a60e84093860302b2011411186170c1a0ebc22d804d2ef219cc177919d0d3a1a5430c87050ffd096e12d911685870b0c633404d8742049c3018159008a088c1a8852d052a0064327804d0c1a17bc1d78453007e003c006919d102a1a8c30c8177031a241c33c8841021258fc1ac81e5004e044c5308a6314ce103453641e584b60364273830b03c90d6641f85990ec50d467cf83458556) (ReplayFast.packedGroup 6 0xbfe038802882a3180c1d7817702a2524a15ccfb7214642a2149c2b905263ffc16790a685270ad415e902c84db539c105829302aa09b41408ff085270554a738e9904d63a4a10fc21f05fd002645688c707060e14004868b0521028e38880a1052501a60518069005112ce6a38660894335c43d68e2683771b740dd4395872a1282184c7d3061111fe034948288fb0104341823688eb023c31e85c508e911b63928112802f1b244178016844b11fc01a847c841325842364203844a080c3bd820888db2e9c2368ba0866318bc3da84b285570aac19842f585560bd20dac2ab03690d5e155835685fb0aac17e44b58556530206ac2ab01a9068e15581a2845708ac29644b385561caa067c2ab019d006600c852c895b0aac37344a58556166a250c2ab0b1d126e1558758892b0aacab9448f85561a02240c2ab0ba511ee15596da88ef0aac89a433f85560cfa235c9530a5911761558a0888b70aac3d544558556209a227c2ab1009112e1559576888f0aacbfa405185560142063c2ab018d10de1559256885b0aac92944258556559a208c2ab2f85103e15597cc88170aac368440985564c6a1ccc2ab0731101615592c688070aaca6343ff85564fe21fac2ab2e810fce155970a87e30aac39143ef85565102076c2ab01d906560ca852c87bf0aacab443d98556573a1e2c2ab2ae9093e127852c875b0aacac543a5855652f21cac2ab29750e4e155951087170aacae543878556526a1bec2ab29650dd6155881686e70aaca21437185564dda1b6c2ab24850dae15591d085cb0b9429642e385c614b2114c2290a5908de155823685b70b6c29642e185c214b216ec2dd0a590b5616a852c85af0b5c296429d853a14b214bc2970a5908c6155823084670aac119422f855608ba1afc2ab06e50d6e155837485430aac150435986da14b21a8c2ab0e690a9e15582a6854b0aac15242e785ce14b2061c0c30a590316062852c85370a6c29640cb90820e5a055c0cb015614b2180c935130e208a0dfc4c1037e13047e141ef803214b42fa8300804707bc01182a286834afc0144331826e4b7a187cadd0dea2c12180c04905870b0c18082c705923d647b585e31dd90c0648082d31dd10bd6a2186cf2ace06c2178c40123b60f3c93742ef895a4a84baf924885873eec3a882cb1faa45342f1916283771c7c0894015802a06ea115c01504550ade00a852281ef005407b42a3802a267214fc0150ac901fe00a807e852b00543d04287802a11ea13ac015068109be00a849a84c300544ca425f802a2a0a128c0152571092e00a844682e300540b84241802a283210dc0150b3907ee00a938083df0054a8041bf802a0a7a0d5c0150725065600a95fe832700540ca40e3802a038a0c0c0150e9d05ce00a92e882db005496d415d802a4712089c0150d5900a600a802881b3036413740ff95ca2c9437b8aea814b003401780a506de044c07f815d0092056c00c87350ec214b4488872d1fca458489a81d91ed1057600c873506de1d84006852d0e5a2cb4488879881ff00bc2e3979101fe00642e387352f221c24aeb8113001a14b40b68c6701b20574697416d82da3164379815c82db1bd40ae8819164d05762dd872d2301044e052836f00322ee40ae8b5f02da171caeb97910e12044c4ac897f0e6a46048c584fd22e205cc2558b7b18ee2e020b9c5bb168505b6052836f0ec22d7c0ae8bb90696003400c897f0e6a05b4bc8813d17061d1c76b8ac700f22eb20b6c7610e12044c4ac91870e8e2dec3c48b8082bb2ee4052836f005e003400c94530b9221444bf873501fe1d845af8ac72d7e44cc8c2843106bd036637a81ee814b00bc024818101b2222400680190a5a02946358d011a862ce420e891b1a3e23b423987b0814b03642848841111213fc00680190a5a05b43e380a515da07d45e688ed0fda0a1c62440d989fe14244208889001a00640b9852c814b188433384ff0a1221042e7800d003214b405282f3097612bc0ae87b71039029631080190a5a0d6c28488411112003405289f911da575c06c8761121e10c486b418189fe120c2848841111200bc024800d158e2d7c5da8bb90c461bd42188729119e12bc25689fe82e7585c4a184ad1236036418081f50f39036659a8b0101b22c5a0aec7ed0f8e19bc241800d161e2c0456c84af037e060458b935b1012260c4c3893d126e223c2b3852902ba163459685c7285905b600c852d166a33fc3e5816d050e07d468b84b1182505b63f6946281b31f1c143400d80321cd406c8509001a22249be802f109e2d9c0b6804881b30034017804901b204ec9be90212f222d9c427816d98ce090463540d9805e0124006937d16ce2d7c9be800d003214b462c872d017e46c2041ce951fda09a47ff400d803214b40b9800d0c7a020c0d880d906de4dcc12881b90316255c06a86770e6a00760aa801d008a01dc0acc2d3205a3fdc1348ea082ab0b3c0aa8ec504ba3ab20aac27504be41da00ec01502b20074134902d067a0af40aa8ffe803b00547fb82d3057a00740aa8fec82b3005475082d3057a007474a8155842e581206ac68310a901de00e82cf1cfe09d479c401d9ce63bc41348ef6801b05cc06c836f00320034420801d04421e5431b885f2042592c39a87090276539c089820b03b209843bb8efe803b20cc00e801923a2))))) (q (q (q (ReplayFast.packedGroup 6 0x17e0008011004a00641b5818b06de13f4020842507be025c048806100be019434886930d2a1b3c0f28557109e214422e85c30092534c3ad811b0692186c15382ef0fbd009600c8481096a100c067836b10a2117401282870fc60122008c001002230d41438b5e802300641b5821303160dbc27e80af109e214422e80830d0a0a8c0078041008e004420083db06ea58d4153812b1e322bbc0aa8ade8023084c1b780af0d0a0a8c0238041001e13f4a38801906d611740248077109e020c1e8807b0022031c1cf86a3054e04ac78c8aef02ab127457040c7a6d24ac419581a3057204ac0dc887515dd020e109804b010501de00c8077019e02be109836f00461b1a03bc07710a2319c20f8aec80ef062c27e807700230dbc00c8c3f00f6033c117823100221a541ce927b0d0901ee0c584fd04260dbc178838f00f6020e14a868480f7084c1b78019045a1a14a7e929903320cac0d1865d0cbe01ec2364077880230fa036c6130c1e176c17f400190a200040338c6680030dbc00c8001019a01b2000c01903160dbc000885100ee09b418f8083018e067203bd65b0cee033403b40838de2082c1368083018e0a82041c26b04ee3fdc3b28ff88003062c27e80190446095c0ac885103c2000404184112cb60554a2b80af03c61bd4609400190a20064000829283c3214400c829303160dbc0f080018002319a0f0c2930106025c2ac80af041609ac273415982b2189a0aacf8d0b220b3c0f04083852619dc0aa824d010609a415e8ff684af15fc12b82bd059e401212bd0bd056a4122126ce95057a3a820f0c1e11f19062e27e8109109e214419e8323064a0c641b780190896088c78c836b0d62062ca3995a303e21a14396824d01f21bd4bde88e9182509368ac874b1d99062e00c834504460064126823300963a440d8818a849b0064111836b08ba1a44367825706fa062c095824d00963c9a126cf1908be427c12694c501f23d1a0c5c0ff01f2062a228cf5d057642f2225c36f07b3033400c433d86460c9418c836f00320cf400c84c5019e10941ef82f528ae1a4406695531e320bbc1ec824d849a1bd45e681e30e5a3e643f48fa2849b033412697bd11ce3d243b28f4a886f1b2c1f9c04b04650df631b837d0442255c3ca8fa484af53f40f8819704ad0f6632080f981f23c7416990be81f30af415d8f6080cf00640008067109e0d4405280cd01f1019e1ec80e700020064033801908a2042414943d98002006408480f9854203e20dcd11d05763cea073c019037200641db80cd003202942668505097a0d4407343b78032213c033c0a50199000600c800100ce033412ec59f0149019e00081b90031000600c8067109e13f41a880a507b20bcc066822306321cb400c80cd09c202f47a48f531dfe3c2c12e83b707d200045af91dd14fd02f605f80bc84bb3bfc12e8f0a87b300640338245909e02941ad40678fc200641ec9453014a0dbcb11870906a2019c225824487b300641a883d8848b02bc3f5824487b30e1c00c80cd0d7e088a1c3c35b00310dde075895903ee27020a7c3f108ae053a19ec0cd044502be0578596861f39fc1348f0a859b043c08e8e8a839b07347b28f370fce3d9a0e6c94b0fca31b2033c2cd00cd04160c781cd05a60aec86240d7820a03345358a772dae02fc06b8ee285f703346b986892f710b36168819d0fd60a8619e8f39059a40b2033c2d1033a53243f58066839b073478a82bd1e7107360e682bd1ec21fac7b641cd9e3a1fac790418f9282457488c87e5223d062e1a880cd2f720dda0a7c3f107e6486c150411985322e1a012c01d0716063c012811907b204f4428835b05f6140a08cd791055100960c78025003a0e2cb2d87092cc21ce4319843713ae19fc1c3822300da0db414c818b109e02945c5814f039a046454b418b86f6333476f808f0ba244fa012c18f003a0e2c1a88223033a00941bd835f027a0c7c808806d0ede1de482882cd1ed1009600e838b0446063c01288511452140c046c31b06b5009600e818f004a17cc0c5808f011a0d6c15186c30dea33720c5c18b061d0df604b80632a6a571412b418f803a0e2c0dc401d86fa00740c781b986a202720c7c33f29de102c201848105860a640248cca80f30d7c1ad96230149007600e8079160e062e5c581f504022fa454b92b7014901e600e837d06f60d7c18e81410b920d441c38079053230b203cc299170e2c0c66484b700f23b3200ec37d019e0a6400e835f170e30b418c84b70ced00761be800d06b60c6431b81b9031e062c06785d7036259bc361801d0ced0df61be80cf09d90df61be84ed86a2088a1bec37d090204ac58344e784ee3fdc15e8fec82b3056415e82b52089056680182cf217501de03b815502b10696aea93890349137e42593bc8113022412442ad890a0ab217cc3a105f1049e1d08126874f17044d843438c665b7a176d4f505d10a1e1a180188473122c1764219805e08e2016c3a70059085610c8286809f00340274069842a01a20ddc2170375133628380a4891f123c00c44c190e600921fac3f500310b9ea2282e689731b942804409934a102204ec7d9013910d6328889c81bf037c43243bf8f0e0efc25c8434897f000c159c2b3055e0af470242b39bfe0acc71e44bb89de314a25cc811163d12de01a8479199d0e0e5d680351a35) (ReplayFast.packedGroup 6 0x3b42ad81bb0ed635f2076c2c9003213bc2ac8d7904fa075c5aa40c1818e001c1a586590cae1954309864d237e030490b8d710986359c259827b09de069ca778d7b0592006457140c1818e01a4303860f0ac2001c36780ed1ae612546ab8e1d04f61a240038d730c2646fc1a5801905ca2b8c06084f91146390a076c6570cb2031c03483d108ce000c30991bf000e195432680ed1ade35c46b384b3087e09ec0d38ae081db000c15780190c2646fc303860f0aba072c00c86590c2604bc0f14069822a01a407692170006382472082af003236cc30981b91aca46fc715827b034e13bc57141b9822a01a472c80ed242e000c7048e41055e0b9473685771cc615643bd8e68822b03b430786071eb60b842b08137019901a6076921700d20c0c08a801902071754081406981da485c001821300d238d415780190372072eb07810f83960d94629406981da19642ea861300d212340878155027204bc79781eb0092062a0aac2130bb6183c303855d0ab60f7c0ce410f8baa2abc90b810f022b3adc25f410f8baa0064087406981da485c001804704260abc00c82e502aa046c2f181b900d215dc3bd8dab0ab236b2034c5db1a96072c08a8d8100d2366c132960f18a5072e53f8363155106e62ed860f0c0e06742e4855c82ab03b410985d50bb600640aa819d021e2aba0d1d5f709890676042819482ab006432c85d50c1e184c303855d021e2abc0978f2f03c5043e1b28367189d03b607685d50092040e4bb8bb281db181c30781030ac21b14063810f01da031c303860f020615843628155060612340ce80cf0335043e0aa8303091a35fc0ce810f0235067692a82e30576000a0aac34b02a9040e063853b020610a40ce81a3060605560aa80071afd068e21483a10baa15345ad81e11c12367c70096a5121506760638103085204242ea820b02aa25da0acc0071ae209f41318d792aaa35a20aac303000e03b2081c0c70baa033c00c8103006a082c69080ed0baa00d46908007060602ec02b813d155104ce6bd8e3d03b636ba081c5d51766046c08780ed018e046c06781d500320104109800700ae15f41818559027a0b547298ba716be196432b85d90bb61844309860706f21ddc3b286f50206395c5da894f12d247bc23281f303963912087ce590afa35fa067c0cf0266123408d810f05a635fa099c5d51765033e2ea820b021e0124067410f891a046c16980ed9ace178c6ba40cf8baa25da063c5d50c22181c0aa8159018e033c020810f07de03b423e8133058607bc0e78118826712840d1819d1ace0f046bf410f821e1b3cb82410f819e0104b22815502b2031c0dc80190c0e033c02082130baa176c308828b0266023c043823500520a6c14b810f0752082c3418ede841736cc6bf81db1c8104ce06797210cb2006430786070ab60104309818b03d604ccb1c41e383d6062a067c20b0032181c30785610d8a5c1406381551e5e17540f181e502320a640678ccb02b607646b3420b8c0e183c202856083cb07946d983b91c5507961dd83c71b45078e2ea848d0d1203fa0f0d6cd0a9906e62ea8d9f1bfe35b41818e09078e076c5c4410f8bb617641ce810e834712846d783c11cd9067639382cb0942367c1e08e0882b317542ed84930c1e181c0ac8561080a066a087c29901a2043a0cdc64d0cb20064303860f0aba195c32a86131e5e062c4d981eb064e4c4a0c5c5c9043d056632c860f0c26181c02097210716156c00c813d2bee58e40f5821e82ab1134023860f0c0e5cac30786072e42156c09c8047019257dca6140c19c7a03046ff411d823a35cc1578d6c823b0aec1588dfe821f369472083b51c1903fe0248b1d006a2b0a067c2991605031e025971a815f0c7c9314083906a5a5203dd11b057e3cd203bced31d960af4759400180320004122405f909e0292012c0ff015d000600085af06de13f4012805f0b7e16cc556405f81fa51440f8865d0335009600085bf00321cb402f885103160dbc27e8ab114ee009403b841d084e295c54f807b152d0096428836f09fa00042d7884f15622ad439c8aaf0c421bd400c87f9154e019c1a8802505de449c2548a9e80f70bc4033405f86de29fc2df8000802338749208e40800300641a8801900020044012805f05ea26e411986c50896020c02f800100220094225801905ea26e411986c50426008c0c584fd05e20dbc18f831d00f6031c06782d3021e09ac3b28f0c821f1d9479d40cf803213f41b7818b0002017c17a8011004a0bc41098023137208cc362844b063a01ec063831f019e1d9488e40cf803213f41b7818b0002017c17a8011004a0bc41098023137208cc362844b063a01ec063831f04d61d9484040c7818e41f47a3911904b645147cd83e9021e29ca063c2d31e6e3c247a88ee507d2078c5f8407b812e01ec8ac9171227242347d081d907d2078c59f407b80f60764067826b224e031c7cc40cfa10e3e24063c10f03c6296a041c18b0032013404b80af00f60aec04140af81f2456204bcf611e7209ac78540919c4e09ac6ee4083a0ba09ac853407ba23609ac83f40778862507202fc0190e5a00641b7818b0002004401284fd00be033403b405f86de530c02f407780ee1bec0ec807b0576047416681a31d6901ee5218e91079e1004531841b07b901de1878f3880cb0a9c34986a30369)) (q (ReplayFast.packedGroup 6 0x18e0348e3a80770064025821309de018c70b82e500763854034c27d18a500ee14286110c26101c02186590caa176c01886e31c3205a438880b500fe00ea031c4ef003201a2015c041018e002c00c8007079e196432b80630006119c01582e51c7a38147138e1709de01a621f8d0880c70104063800b03aa006400383cf00960b7471e8e051c4e385c2778063058a3772031c5d90bb6183c303824f2ade550c2b0402b8082031c0058019000e0f3c32c8657050a119c0158e1d1bfa014e705843f09e63422015c213018e001c1ea83cf00160104031828500ea07541d0853b0c1e181c034802b0ac25904aa9402b8426176401886e3113655bcaac955502260bcc029870d006e13bc01d843f005500ee6a98d8b04f61c8201bce351ae6355c71f8d8f006e027c13d803b2ad62e4a015c28d116222cc43188f5044a35cc6ab811104f600aa034c213018e001c1ea83cf00160104031828500ea0e8429d8e091c0237fc6fd8d6d0f1e00dc21f80690062226caac95551c0e36240298d51021a028c45888cb10c60e14015841b00f901a606380411bfe001c1e78dfb087e0f5400586570cb20a1423380190c22181c3ff84e31a11018e00c86110c0e018c3ff806909c603b408e8dfe81db0a3c62940698cae196414284671c3a37f47128e0b1ba210fc1338c4880c70a1403a80190062018c2ac80691ae237f47108e2b1c163744714809f0a161ae43c78711041a22dc01d406980d2047407681151ad1047632b8659050a119c6fd97a7087e259c5c7411581da375c2bc8dd881db098c25d40699bfe38fc3ba8e3680c703b40318dff1ae6374c6ab80691c7d03b66b88dfd1ba235547148069813e099422c4063803201a40318d6e80d3195c32c828508ce10fc034803509de5e9c5c740699886338cbd383e504f63532031cdfb1aa6373c70c811f09de0e02020c0c70016075400383cf0096084c32c86570c22184c17082d505c6000c233804100c6101c02e8e3d1c4e385c6bd8ddd087e0f9461b805704d215646b040638baa176c30386e3221a0c94505956f279a05d202ec0390c22184c203805d00d215f46b780631ad101a67088dd700c710fc219405d9ae215f47104041818e001c1ea865700160b8c32c83cf05aa119c00182e100ba0104034405d8c1e181c2ad8561027a001c005865905aa0b8400c804b042619542ed8063005202d419183788083184430387ff007201042be8d7f1ade35c46bc843f0fd2345a020c6110c26101c30387ff1cb238847088dd71ca60f943f48cfe8073010471a400b818e001c1e783d50c1e181c01c80a10ac210a402e800b01830b4c0bc400b818e001c1ea83cf007202840058e3d00d201648ef800281431b142044069818e001c71383cf1c2e37741f286110c26101c1ea86070ffe041c732809118790176005872d1af500e60058007086e00b46b980339af60b246b6402d805a06dc6ff402d858e0b4c702400b8c1e181c005802d097e496c0aa8139078a1582016c60f0c0e3d6c2b0855b02720332005c437000f01a4367802d092a00cc0168007001635b408e82d3000653bc702400b8cb200b4309800b237e181c307855d0c2200e41bd842303c5016615e82bb1af500e60008bd4806700b4309800b237e181c307855d0b920bea016c00b000e00b40cd8dfe805b031c00c80690c26002c8df800707a20e8432c86570066485cb19800308ce37f46cf8dfb1aa24c3c21f8b1115c200d420a80ed005900ce003803905aa0b7401940398cb2031c0348613001646fc00383d10cae000c233819b1bfa367c6fd8d6d261e10fc0ed8abe8017001c063806907a20e8432c8657001610a46fe8d9f1c0237fc6fd803900b20b74172800308ce35b421f81db0229016603486cf0849002e03486cf084a001c005800305aa485c019ce011c0a15f46b6400b8a76031c034800701820f441d082130cb2195c2e6820f050a119c0199633273a37f46cf8d451c0237ec7028d89029200e4285843f0d6a02847e088b11196242400588cd0712147402e805907ce1e442f085df0aea599c0e981148067195c32c828508ce0e840198d6f1ae2359c6ba843f0072075c08ac019022900ce32c8657050a119c00c83a1013e04946d48e551c4238440ed80330e1e10fc1488b9d16a622c421586b2824b196432b828508ce00641d080370afa04cc6d78e271c2e10fc08acb9d16a610ac20a816101db002443f40c19c6a37fc71e82e1008315f46b94007818e01a41e883a10426196432b85db06960304076800308ce001c75b82b3033a01042ac81151c6a38f42bb8e36822b031c00183d1022a10fc7088e170aee384a08ac0c700060d2c15980190cae19641e88467022a13bc7108e230aee389a08acc4306ca2a8a020c34b1d6e0acc00c86b7022a36b46d18da1087e010208ac213273a068c08a8e150ef6385a08ac0190c1e18443098607087e04546c98041247d045621f8019252222c44658857119a045402081251ba1045671283e51bb50106277827d1885001e32b8659018e01a41e880ed08ce000c0608041000e0d2c32a85d50bb618443098d6f1ae2130c6b3828b087e13bc0848d07173a310c0ad815904fa2c4403f8043080e35e404380b506725502076c0c1018e001c1a580690d9e485c6b884c31ace03b46bd842505b903b62ec860f0c0e) (q (ReplayFast.packedGroup 6 0xadc1ad4041804200ec1bc803b10965fb4194403b80424f6c009884b0f9e18d402080432de2193432886530cd64c0c26f803b0f5e1ecc4b4818100b2279c1ea8057100214cc0378467008e49f4998805b0402089a02dc28b13ea0ea406f85391f01016604e82e9014e40648cd83d680af2aa4029c03514d500eeb78865109be212c981866b0c9a010c020802127b61f3c31a84b90076015c201967b2c5211ac0078335235e472cbca8053022e0a245354057ae422002029c3350b4602b41f1404789aa21c410f403b80865bc432884df0cd618d442584b92606010401093db013a0ba401d80a70d9a51ac8cd808b20320cd417691cb24c25a7412c80470d824822023ce97001230d47d783b10eee3ef480983c321bd010e42586350e29010642587cf0c6a0064020950305f90106425801924ee004c31a82b7072a0084066828a8043010c121825d0c6a212c02187cf00825e3ca2996f10ca2008440040418c6a212c38a8043008e010417496f10ca24c0c19a84de8083212c02393db00261b3c0b88053066a0102029d3db0d9e212c02386350e2a010c009828b00a61ebc4b4804080a759ec9ed4047808e212c0a34047a1ca18d4425871500864f6c00987cf008e213448384d50ca65bf43d182d91002145c0dd82e913ce0572023c7d7158e23cc5a44043909618d438a884b2f02212c3e78635027617242e396f10ca2137c19487a305b2200428b81bb07ee088a020d7ed09bd00ee38f871305d10086425930309be4824954869f0d260ba419a82ec8027085c109884b0c6a004c38a82e88027085c109884b0c6a004c33f8715016d004e31a884b042e084c00980210e2a0baa01cc9c3006a286a01bcfd11fa615e477540338c5619aca478797249609ca018c503000213fa015c02b1036216a015c81b01d629ac00c88411112140c08480cd017a1cb47a489a3095e01e2008c5d50022012408180119f96004200bc5d50bb608840ba40118baa176c00880170022175400391e700620f44246802b019e00640198d751b5238840ed91d6806714541c1402b8baa001c8f3801100620f44246802b0426011c17082bd0006477c0538033084a01b4096925a8067029c8ef82e1008e084c349836d055601b2018c02b0022175400391e70cae17642ed86110c26026c1cd8033008e0b8401881bf07fe123434982bd0886000a019c5d5000e479c01989e7002100ce067848d00320794154402b8022175400391e70056279c08d403188b60b82015c5d50bb6005e02583cf02f500460188e171c4e175400391e71caa00ac30886131c7a005c00191df080e37741f280110266058a008d1df1bba00e471383e505aa08442ea800723ce3954285837300221ae43c78033087253cc4688859114a217401b870d06da365201cc5d90db61b647358e650d8a06ea01bcddd00b6001c30886070492091c18880911cd603542648e6480671e3c1f283a5088e39ac6ca86db0622016c124808911421c3446484e529e60c6c21d8e4a802f38f470b8e270baa001c8f38e550cb2195c1428017087e119c00c84f1050500c62ea800723ce00ac32c86570062477c0018467002e00cc04f857d0e1e38d47088e21087e0e8c14891ed044900ce2ea800723ce00ca018c02b006200e2019cd751ae635bc21f96988063184430984070baa001c8f3802b006200cc01b83e50182175400391e71aea145467b40398baa001c8f386590cae0b54001846700b900de6b882d31c3900ce70682d31add00c66e982d31ad100ae01882e1008e084c32c86570bb6183c30984670056477c053869300521094216807080630b8401883730e5a18443038f5b0ffe00cc0018e17020e38f421f8d16806300cc0018f5b0baa001c8f380371e5e00e472a8e271b5e385c7328d610a7a069c018843f162500e617082bd006100de170963307b60e2a019c2e1008e084c8ef80a712a2111c349842500d900c62ea800723ce58cc246402b8cb2195c23384630636110a00bc0591c7a0afc6b940119afe0b4c736400b805a00cc2614007877a001a004d6d3021d001e32c8657018e0e8400383cf0016006402080110056005c7008dff1bf615f46b682db0006119c21f8d091892089420a800911dd005e06383a1000e0f3c0058041002200ac00c803105b6000c00b84f718a5005e00c827d04f613dc01b80171c2238546a985770ab2384a01bce3500c6355c2bb85591c6d00c601884ef007100c63938c5304fa09ec0188d751ca6356c2ac8056806315dc2be8d771af215646a3402b9c3a37f47108e0b002e000c16d857d1ae1005e00c86590cae0a1421f84671a123124112834d129223ba008c0410016004400182dd1c0a031c0038e271c7a13bc3088613079e00ac20380430032005c735803118a609f43588e6480630104005801100060b7470280c7000e389c71e84ef079e00ac02186110c26101c196801907aa181c3ff86fd2b0e55146ca8d61060e09ec6114011818e001c1e7802b07c2010400581d500320f541d086590cae0a1423380310022014c70e40319c1237fc6fd8e050f1e10fc17283851ada216404f88b3241e0a42008c6570cb2031c00383cf050a119c308802b00160f54025853b0426181c01d8e3d05ca00c43ff8e3b04fa0042018c2850c22184c20380430cb219542ed80310dc605a405a807f006d) (ReplayFast.packedGroup 6 0x13408b8019095e01f44d18a6a80f706a4040807b058e39fa040c2c905a639da03ec02d000213fc00c804d00f20ccc08b8109112e1b1403e8a57035201fe4e58e7a80fb0fcc0d8404da4b601e2016c017000213fc03c8019136a00b41998a7f022e09543498494805b01e40008019075a55e42588a7f022e02b494283f50d2608ca00bc8510d6200b2005c017001500b6000807d00f213fc196848f021200641018673029e00b40268d7a80fb01e402f925a80f73af40d490d480f3000408483b7051501de4048d08803f539c13b801e80eb20ac9844071905e5534842400d909e0032037c6f30c4a38e2036c03506aa2e0a034c9030cf219f410f863510820482019cccf174e004c43480330e7234843de8edf02be01a4432806d08e234240378aa90b723f840bb87f110ce4c0443081011ec501be5d38ccf00da11c4684801310d200cc39c8d21261624a448e806910ca057c76f87bd0b660e447f0838302ee217c980880a80db004c43480330e72348403488651dbe1ef42d991568067004c43480dd174e00cc03485c70b8634845548d1b03a219ac315807901761bcc0548f468067004c43480dd199e21940198d210f7a3b7c038801310d22e9c0af806d10c220a40098869009e17245178d1a80db18dc9858929123a16bc9808d0908e20f347208cf3207a4e9c294873b249900ce432801310d2333c01c866b0c5601e4019806f1a1201b4483818d1082584410a899f19e632b41bf874900ea2aa41209273105e4aac8854075999e004c434806f1a1233cc1bf803300f218ac33580dd174e042c234838325ce02a495580bb1e6101b6009886900da00ca037c06f006701e43f08ba7164201dc03a803327520c1203bcccf174e2c846799491010201dc68440798fc2333c5d384711a1201bc5908075292201de21e830480eb2e9c93d830480df4c04036c861043220a2034cccf174e4c2c3d291bb12da01a4037806c80d3333c3d28ba702be17743f087bd174e214c05c8feb00d205dc5798aa880e322a4590406d8fc217743de8ccf0f4a2e9c0af80dd00da342423883cd1fb23904679817720425a3c31b80e880db333c5d3801310d201b4690807119e622a41898b2110824c04579828880e3004c4348ccf174e01b4690930b237625b476f926100df2104b408c5280db19ac2ea8ba70e72171c224828880d300d4667802708e234246908d23062633cc93d86ec80c71d6c101405d8e3e08ac128898c808f00d442080471552514c01a80b90c6a21040238aa91a3601742e3867e80bb00d4bcd8d210cce220c28a85bb10ca47dc29587451242245c48987771169011e01a80470402154a023c0b9021618d44208047061649f4810838d276e00fc2e580fb0125011e01c80352f36348402e810b01722104be986510ca60c2c31a868d24fa40841c693b72ee6011cba3803f0ab210bc16087fb2cba135a02ec0351082333c0318d1b017616fc08580b90c6a3494185838d0196034c4328c5305ee0174493887d062e04a2031c15f0172170401a80bb034a1ddc3769281031a4cf202ec36306ca2aa202dc213042e0ba202cc5b31635015e43285b70705011e31b926f279a1e9c99d902107a65cfc43840438d8a08cc025934a8083178c28782bf229900ee0c681eb064e4dd2017c1c701ea07aa012c32f1a49008614984950039007e13582811d25007600e801f057e0b4c850401f9e2a0af403d401da14e3ce415d911a801b079c00683870a11003600f860b0fb61f5430880190026514c12e800d005e0dbcb11867f0e12592c084840f027a0084012801d075a011c63386e9017e025c377897d0eee03e200ed4e105f20072012d6350f72139436782228043006412e801f0c1619fc207867b0c9e1f6c3ea80130062020c418810928a61c24b11803b06de019c1d68725020a1b3c0b6401f8032004c01086930082010ca2987090212007c03386cf01b2009200fc0210d22010c12e836f003e094c084945300261c2434980410032015c3678223026e09b4633405780860424a2980130e12007c017800d00421a54b0f801900ae4f14369844f08ee268425a405780421a44021825d06de007c129810928a6004c384800d0d26010400c8c6700b220dc3af94610b8e193c33f86090b4e04c402b405984ba042400c8c6728a61c2400686510cfa04f402bc0470dd202fc39680968087010caf5404781b201da021c509097a0e1a012c18f004a0af424f90c10fce430a020d61f00320104ad984e48077003401784c0804300842844025804a450489f87e52271009601291970fd2462a012c7eb0fce4622010c03b0c1218dc31580212bd6042403380250082088c00c8013097a010c33e80cd08ee193ca6a81372b7e04ac3d18b050f7e0542021c13b06b5009602082232c3e4adc009883729121944407867d0f7204ec09394e1283d0086020802500410106b0f8019074a20f425e84a4804b125400c4021807618acb0f80190026008441b9489101e1ee40da80dc8043004c01d86330992042400c8025020a18dc00c8425002608cc0258020804b0064212803b0c6e18cc084801306e604ac396802480770424b0f8019002652b433d867f0062007c32884bd106e0e9420782230076171c11887a30f7206d201dc019006212f41ad402182562cd2009c6350026008401d80410032)))) (q (q (ReplayFast.packedGroup 6 0xde2038c00119e501be00084da80d3000426b4067800232b2032c0011809018e00084dc80bf000426c40598002333a02bd5d511020f045f540558002077c0fa806880a34d945e58004809b514c015404b8002023caa1800f077e41ca011c00509a603bc2e495e2803b0004434401986b24342002c00100622e9c0008031005600144208019155200742fc87a8803b00040188cad0056001400c8aa91082004c69186f32e9a52b4679820120362c8431b818d120e0e34070864d08fe003c38489a88033000442080131a46575c1f694ad10ca32b40e787490309001600080130062348c01586f3000a00745908637031a013467980192bae2a044328cad001e1c2448684990e9208ec8478071212100660008031003a2c840268cf30026348c0158aa9003221943548009195a23f400740198c4a14ac00793bf239e006200ec0010062067c0118cf30b560004018802b2bae5d34432801d2b2a21ea011c001005600c42dd86690026348cb50896b12da247448c82011552575c4329595278615a4690874912ca008c656401d8332134400e403180622124000804b006200d40158b99033213440268ac7040e29acaeb97b12f6607c4432806d0e76034c274404d89a2066431b868d003b0074bd9404b806a012c5d980310f92106401592d112da25cc8dd8915009a29ac103833b158d0136000802b0f92575c43280570a565b64037404b800200c400284850056189421c804b00220d1c007404b800200142428031083200d4015862b0cd61ce42d787f511fe0d744ae86f3004601b45c1854b10ca575c5358207035e2b1a011d4ad0cd618ac00984d300460d6413a401d83e200740f64005809a012c01a9301000a1802026c04b006a2e82025c00100962aa40028d088097007c26592690087010c024c0011641010e100802180022e9a00fc0011a11001626580db087a00140e488132bae263c9b5927b06ae4b4ca3a858101c651c42a180c5032e00849e487a3009a590404e8131003e003a020c28b05ce1b2c3974031806a004c5da402b8a22000468d402380021ce442986a90b95007632c807480331bdc2e09536801f00044b88b5e801b1ce43158055027a04e405540078dfe1bf40d54001800200340524001800204240284001821200ac02083d9000e00641458043001e12b4018801d00020dcc17a812b2f720d6c3968321061e2bb2007c04107b2001c00c800f001a0ddc02083d9000e0064007828b001a00ac109804928b20d6c4ac8023114d012602083d9000e0064007828b001a00ac109835b01d6008c4dd404380820f6400c828b006212bc1ad4041803200c4046805e80031fec05085fb000100de28c8172805b001c429402181e203bca4f884b0ec1005e9b99295061201cc0ab86f1250100463cd80d10095003e39688c10042431a000c40507b61b1400080170732505c3628233001e00dc00083f70d360a9c20283db002e0e64370869f259a18d4008402185760af47b6401186be0dec362802100220f7c1fc804306923c6409a80f3025600b42758058800300dc20283310d8a08cc1b583df0c7200041af806300921f4c41c80412bf6185c0cc818b06d10106104872d11861d440209162809318e400081b50f1a14ec1d087e104121cb4024400180024b243fe87cd0369018e39689b91d2203fa024cfd522c619148a64037880a0cc43628233001e0dac1ef889705160b0c0328063107201241a28587155e172410480ff092200da031c6c50466003c1458fc5054d007e00f94e700c609c474c406384f226fa02dc0470f3d012e4bd8ba680774554167904a8057006400680a50096001ca5680630c6a4dbc08480cd0ca6016c04e82d1044600ac01d803102460c6c28d83710ece407a01dc00d014a018c9b7865300b600ac00c80cd0212088c04e8007295a012c00c80311f3e00ec18d89af0fe20a9201dc6032dce0fea015c019019a04240038019013a0b44111802b171608040fb8b0717d257240c6803b08a9018e031800d014a006466e8b8b19c22a5c421802708e6331c01884b113c1018e00c806308f2016c0338bb480c7012c00c82310032018c00680a500ce319c10e97bd1df1018e031801900960ffc00383af0c0601144e84063800e52b43de405f800e142202dc04b04620062025c0070032016c19f805f00961cfc0a6838b18e605da02fc00d00be016c36786cb0d8a0064205833f0d22029402480cd00c6337405e81cc80c70b0c03187a5020a02bc8c64063af7a5bd45da405f80b61b3c350405b8212016a015c02b1531016e00680a500a30064066809d04460d6c18d8030809b0e7c1cd829b045200a2016c74308a20b4c15e8f1a802f1a5434e8704801734942548c04800f006403c800b00be126c00084ff0212000404e800b00321094349869107be017c03c83f5016602b41e48007002e1a4c1fa80b1016600640a784570cc212f4b2b40178002003433991b500c5002e00080e700be000427f8079005a013400b925b0015005e38f9220801700040058117003204240288a57002e201c02d81b1009600b4362847b02ca0a7c39e822100f201341f884ff0b5a479431b814f0ce6157406b4051912e06a403d807e8017006403c804d07e200b4362800109fe0424056839300a212c49428537046e002c339814e809b000427f80790666) (ReplayFast.packedGroup 6 0xd40198039031a07e44cf800f0012243403a80a100cd003600a803500ce003400a80470126002c029803500e216e400c801f00ee070493c898512460082018c015006a010a010c7450cd249342ff81bc8033005401a800b00a607dc04184c70085003600a803500ce002c029800d00ca0052006c015006a019c00580530072097c021400b802a011c2c48035001601c4bd88083004a005401a97b100fa4dcc04a808f001a0222005c093002a011c01a8019009218dc005818d01de258c50184830b9253ec015400b802a00d431b80930f96011c041800b2b863f1c9d7802b01a614a42e4808f007a050200cc093002a00649b581f5010500660238035003e01dc0e092790342260401595d910de164a00ac0390042006456381fd040e020c02995d7011600c45c197b100464dac0778b9901262e8403d88cf082e211cb5881a106b200ac2e48145002a050a018c02100322b1c103805303fa020caeb808b05e600c4049884700da013400e863500ae2e6493d81990155015e8ff898311b625e4007404d8fc20394016804c80630bcc0108019158e081c02981fd0106575c045803100a2004c31995d90b922e6400e884900da1d24b5f8bb303061f24314804b0b9e00fc29482050ac64e144b9403f8cda06cc302402f8abe157437885290bc90066010801900a607fc041818d005e00fc0348ba10022015c0498031002601ac20980731731015e0178b83004201a45d084870032014c4678847010e008401f809700d22e8400c8053005e2e0c1a98239003a211c243801103fe020c206939f173226044c487d3099e4dcc94a91bb120a06b45d9852f00ae00aa034c02f1706008400c805303fe020c980927b2ece024c5cc80d3108e006c007403f805e2e0c010801900a607fc041803900d24c0493497670126120c042808b007e0292042c0210032014c0ff808324f62e649808093108e00bc0f48b8280d300bc5c180210032014c0ff80830c6e00e45d0848700d201ac0c4926f279a024c0b588cf108e02143e9826f010f059c04540858042024c423802f1706006402981ff010600e4016838d02ce03dc0454069805e2e0c0108ba1090e0064029835303fe020c0c686370072021400e8069006201d4424800f0a7224342df86f5061a41ac8328dcd0132419a034c02f0042006402981ff010601a4016868c810b004c034821a805f008400c805303fe020c01c84c71742003c017802b000a024c423808504be2e6493c8981130646ec4a293bf003a264c93e8c7b17650216010801900a607fc041802f000a024c42384c71742122c467800f06c2025c0088421047213ec00e88fb03ba4a3c9448b98805f008400c805303fe020c01c802f04be2e62017c0210032014c0ff8083098e2e840c6802f0072121404884f501a207e44cf80c901261f2c042923b01a603f47e3808a810b0a540c6802f005210bc04394b906420212048c021001e105400c805303fe020c2638ba1031a00e403980911256024a048c56d004101ce1f0809706fe4b9c95590fe8033003c0398b830042024404180a701264e6400e8847092e006431b803906c602545cc87cb015200ac2e4808f08ea022cb5f83fd143a4eba054c7cb00420d8c24b85bb2b861bdc04585c701e616a439d966a812b0254357400d8cd60032039c0210122020c0538093273200744238355001e02a49b9929500e6023c0ab802b0b761bdc1fe928101165a345d940a9801e0bcc0108497173214e40c391ff082a1fda053c09101060084009915b003900660488083004200e404988cf108e4e6400e801917061d1c94d89851246257cb41808b08ea00ac2dd805f82fe003a00cc0210122020c0499399003a211c4678ba10912003c00c9373011e00ac2dd80a6803300840488093001e211c5d08b9900be0ab400c40a780420d8c37b83fd0116171c07985a90e761e2a048c63700420634aeb808b0152029c04980ab17065ec40778b99140611bc04840a7814e0082055c0211742121caeb808b0126233c42385fd005608f42e480d3140502a6aeb808b00424c0493d92692ece024c5cc848301a6211c1e540a7a69a00c201fc18d2ee6118494e803f01ed029600e802d11aa0e5c0154065806a07dc0324099905a1522048c5c90055021609f811700a500f639c969a802b030c09c803d247607ec0ca81eb010a194c0028078800700440b586330072063400181eb014a196404c808712ad000e008800f004205bc04886670b9e05ac0b2801f038200e40698015085e03dc02997f100ce022c05d834f0b6a175c03980030252007443b80130d1e01dc049400380a616d42b4866d00ce0d3c069818d0c6601cc04389a702520b04241887711ae247434784410e9a11140a58f130a52000c1fc8070814b48ec1a040a380a600d404d803500fe014cbd1802b0872004401a815702de0244040861f2baa24bc48a83a7001d027604d805380a60272050c23b20c1027e041802583ea0122000c0010049002e000800a80ef000403b405b8002016a019c0010065011e000804680130004004409d80022aa201cc0010071026e00086ec812f000408c40938002220a048c00112ed023600086648117000443240898002070a041c00110c10206000901a80ff00042d5407d800209fa03dc00107650046000801080f3000432540758002)) (q (ReplayFast.packedGroup 5 0x22c006823f003e129c255800f80e249ec041400b8002001431a85c300160044009800f2369004e3a9852f01e60cdc19594a90081004600580010b86005401a932d279e020c3278054801700042e1800b279e003e32793b4801700042e180050c6a0024001801500723eb40059265236a193c32a865b0cba15ac125875d26ba1bf4298806102fa478413083eb032600a4013801100c6054c231400b80063eb400a803500ce00042e1800b0e7205f2005c0d3000214bc00480050006024c00a80350dfa003c00d8071276a193444f81990322027a000c0150026022c00595d7010600d40128015006a006400f80130116002caeb800500065a3400b84830ade000200bc0130116002c2e389030c9e00ac00a80352d1a164c30f85cf0032007caeb80830012001400180930cde00e400b80f32c4a1abc2d3873b00e214a43e581870601005e01a80810b2600ac2dd80670e8e005c8aa917703ae5fa47ef40179206193401586351f5a1c6c28f9505229645ac8ba81d900c61cb47aa819126e6005c02e80c3026e00dc23540198026022c00595d70106171c01580090006024c00a80350872128c2dd81f500925a342c980811206193c00c806700de1d1c8b5916f1f5a147a00cc0f32c4a169c39d85292f5a260c00789130dee22d2005c015006a002c03380530026022c00280090006024c04d807f2e5a131c0388669003e02ec0e080a324f2260493e88870b05002e02980090006024c00a803500164a3c8ff939f00e2007c93d809a8017014c00180930e8e00ac2e080090015004e0158003001a16dc0498745001247dc48e800b92b6017a004c00300b5001600a8035000600b4002805300120bcc006808b001603f41c680428017005401a8005013900260028053002a00d404d8015006a019c0028053000600b400a8035008e024c00e87c700fe1a3424181c5014a022a002c003005a005401a8047003a024c00280670e8e002404195d728a652b404587610056164c63e97d8801300d40278024800b000c00a8035008e002c04595d700f9000e00a80350026000c0298009000a0064a568015006a002401585bb000a020c009801d0c4a000c029859303ea01240278af3011602343b381848013000c02985c90c66004c00e8015006a0024aeb9453004601449a695d90116210403380710092164c33685b30e921f240c186290b9e012c017803f0a2614a42fb945b23761bc44b693328013005401a800300a6004c0048019908201f2004c00328a6014a001c015006a026c00a80350072000c038804304be01aa001c0050216005401a80312602002400197a280130f840028633002a) (q (ReplayFast.packedGroup 2 0x8fc00f81d703b201e439c8fdf1ebe10d402283431e4d001600880030016022c00682f30ec2005401a8093001208fc00f85b30e8a00040028039050a004c02985c922aa45bc229911503b23d7c16f9217230a00ec825829d05ae0eac101800700b1004e2d9962d2f560c52008c015006a000c04980090016) (ReplayFast.packedGroup 1 0x240018093002a00d4005808b001a08fc00f800100a607dc0f4800e8003000c049800b01161d1400a80350b6600341798761000217248aa80050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33766 : (runProg 6 (evenMask 217) (s33766,get4 s33766 0) p33766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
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
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h78 h84 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3103 u92 92),(R Z7414 u94 94),(R u1 Z3 1)⟩,⟨(R u16 Z788 16),Z4490,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1407 u92 92),Z5270,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2222 43),Z6466,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z165,Z3415,(R Z7536 u94 94),Z165⟩,⟨Z1009,Z4801,Z1009,Z1009⟩,⟨(R Z1545 u62 62),(R (R Z5497 u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u49 Z2490 49),Z6730,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z348,Z3617,(R Z7693 u92 92),Z348⟩,⟨Z1155,(R (R Z4977 u62 62) u126 126),Z1155,Z1155⟩,⟨(R (R Z1673 u92 92) u94 94),(R (R Z5707 u62 62) u126 126),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R Z2675 u120 120),Z6945,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3882,Z7833,(R u43 Z519 43)⟩,⟨Z1267,(R Z5112 u78 78),Z1267,Z1267⟩,⟨(R u38 Z1965 38),Z6102,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u56 Z2858 56),Z7083,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3235,Z7442,(R u65 Z29 65)⟩,⟨Z905,Z4588,Z905,Z905⟩,⟨Z1424,(R Z5329 u84 84),Z1424,Z1424⟩,⟨(R u43 Z2245 43),(R Z6542 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3500,(R (R Z7588 u92 92) u94 94),(R u1 Z206 1)⟩,⟨Z1089,Z4848,Z1089,Z1089⟩,⟨Z1587,Z5532,Z1587,Z1587⟩,⟨(R u113 Z2514 113),Z6789,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3683,(R (R Z7740 u92 92) u94 94),(R u16 Z367 16)⟩,⟨Z1179,(R (R Z5019 u62 62) u126 126),Z1179,Z1179⟩,⟨(R Z1779 u102 102),(R (R Z5777 u62 62) u126 126),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2725 113),Z6970,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z573,Z4076,Z573,Z573⟩,⟨Z1307,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1307,Z1307⟩,⟨Z2038,Z6190,Z2038,Z2038⟩,⟨Z2949,Z7163,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3264,(R Z7460 u94 94),(R u65 Z64 65)⟩,⟨Z957,(R (R Z4732 u62 62) u126 126),Z957,Z957⟩,⟨Z1472,(R Z5362 u84 84),Z1472,Z1472⟩,⟨(R u45 Z2300 45),(R Z6594 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z268,Z3545,Z7625,Z268⟩,⟨Z1106,(R Z4911 u78 78),Z1106,Z1106⟩,⟨Z1609,Z5587,Z1609,Z1609⟩,⟨(R u113 Z2550 113),(R Z6840 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3737,(R Z7765 u92 92),(R Z401 u80 80)⟩,⟨Z1195,(R Z5063 u78 78),Z1195,Z1195⟩,⟨Z1859,(R (R Z5862 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u56 Z2793 56),(R Z7001 u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4181 u62 62) u78 78) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1323,(R Z5197 u84 84),Z1323,Z1323⟩,⟨(R u56 Z2068 56),Z6318,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2997 u126 126),(R Z7239 u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R Z7503 u94 94),(R u65 Z116 65)⟩,⟨Z993,(R Z4754 u78 78),Z993,Z993⟩,⟨(R Z1514 u94 94),(R Z5405 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6662,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z321,Z3579,(R Z7656 u94 94),Z321⟩,⟨Z1133,(R Z4941 u84 84),Z1133,Z1133⟩,⟨Z1625,(R (R Z5652 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u113 Z2604 113),(R Z6892 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z480,Z3830,(R Z7791 u94 94),Z480⟩,⟨Z1218,(R (R Z5087 u78 78) u84 84),Z1218,Z1218⟩,⟨Z1887,Z6014,Z1887,Z1887⟩,⟨(R Z2837 u120 120),Z7027,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4364 u62 62) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1360,(R (R Z5233 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2173,Z6394,Z2173,Z2173⟩,⟨Z3052,Z7281,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3121 45),Z7419,(R u1 Z12 1)⟩,⟨(R (R u16 Z800 16) u48 48),Z4512,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨(R Z1411 u92 92),Z5279,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),Z6486,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z178,Z3454,Z7547,Z178⟩,⟨Z1056,Z4814,Z1056,Z1056⟩,⟨Z1575,Z5509,Z1575,Z1575⟩,⟨(R u49 Z2496 49),(R Z6739 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z352,Z3635,(R Z7701 u94 94),Z352⟩,⟨Z1160,Z4992,Z1160,Z1160⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R Z5715 u62 62) u126 126),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6954,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u43 Z532 43),Z3886,Z7844,(R u43 Z532 43)⟩,⟨Z1279,(R Z5121 u78 78),Z1279,Z1279⟩,⟨Z1996,Z6122,Z1996,Z1996⟩,⟨(R u56 Z2865 56),Z7091,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3241,(R Z7447 u92 92),(R u65 Z34 65)⟩,⟨Z926,(R (R Z4616 u62 62) u126 126),Z926,Z926⟩,⟨Z1429,(R Z5339 u84 84),Z1429,Z1429⟩,⟨(R u43 Z2252 43),(R Z6558 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3506,(R Z7595 u92 92),(R u65 Z227 65)⟩,⟨Z1094,(R (R Z4866 u62 62) u126 126),Z1094,Z1094⟩,⟨Z1591,Z5541,Z1591,Z1591⟩,⟨(R u113 Z2518 113),(R Z6797 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z376,Z3707,(R Z7745 u92 92),Z376⟩,⟨Z1183,Z5036,Z1183,Z1183⟩,⟨Z1784,Z5804,Z1784,Z1784⟩,⟨(R u56 (R u38 Z2737 38) 56),Z6976,(R u56 (R u38 Z2737 38) 56),(R u56 (R u38 Z2737 38) 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4114 u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1311,(R Z5156 u78 78),Z1311,Z1311⟩,⟨(R Z2046 u111 111),Z6206,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2970,(R Z7193 u94 94),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u56 Z3282 56),Z7475,(R u65 Z68 65)⟩,⟨Z962,Z4736,Z962,Z962⟩,⟨Z1484,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1484,Z1484⟩,⟨(R u45 Z2311 45),Z6610,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3555,(R Z7633 u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨Z1110,(R Z4921 u84 84),Z1110,Z1110⟩,⟨Z1613,Z5608,Z1613,Z1613⟩,⟨(R u113 Z2554 113),(R Z6847 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3765,(R Z7773 u94 94),(R u1 Z414 1)⟩,⟨Z1200,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1200,Z1200⟩,⟨Z1869,Z5958,Z1869,Z1869⟩,⟨(R u56 Z2797 56),(R Z7005 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4186 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1327,(R Z5202 u84 84),Z1327,Z1327⟩,⟨(R u112 Z2093 112),Z6338,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u43 Z3009 43),(R (R Z7248 u92 92) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3373,Z7508,(R u65 Z126 65)⟩,⟨Z997,(R Z4765 u78 78),Z997,Z997⟩,⟨Z1518,(R Z5416 u84 84),Z1518,Z1518⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6682,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩⟩,⟨⟨Z331,Z3589,Z7668,Z331⟩,⟨(R Z1143 u94 94),(R Z4946 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1630,Z5660,Z1630,Z1630⟩,⟨(R u113 Z2614 113),Z6905,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z495,Z3854,(R Z7796 u94 94),Z495⟩,⟨Z1222,(R Z5093 u78 78),Z1222,Z1222⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6046,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u56 Z2843 56),Z7031,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z767,Z4383,Z767,Z767⟩,⟨Z1365,(R (R Z5245 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2178,(R Z6414 u94 94),Z2178,Z2178⟩,⟨Z3067,Z7289,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3145 109),(R Z7425 u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4546 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1416,(R (R Z5301 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u107 Z2233 107),Z6506,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R Z188 u84 84),Z3470,Z7560,(R Z188 u84 84)⟩,⟨Z1067,Z4825,Z1067,Z1067⟩,⟨Z1579,Z5518,Z1579,Z1579⟩,⟨(R u113 Z2506 113),Z6760,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z356,Z3653,Z7708,Z356⟩,⟨Z1167,Z5002,Z1167,Z1167⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5736 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2694 49),Z6959,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z548 107),Z4012,Z7848,(R u107 Z548 107)⟩,⟨Z1286,(R Z5128 u78 78),Z1286,Z1286⟩,⟨Z2018,Z6138,Z2018,Z2018⟩,⟨(R u49 Z2911 49),Z7110,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3250,(R Z7451 u92 92),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),(R (R Z4686 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1433,(R Z5346 u84 84),Z1433,Z1433⟩,⟨(R u107 Z2272 107),(R Z6570 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3521,(R Z7599 u94 94),(R u65 Z237 65)⟩,⟨Z1098,(R (R Z4901 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1601,(R (R Z5557 u62 62) u126 126),Z1601,Z1601⟩,⟨(R u49 Z2526 49),(R Z6808 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z385,Z3713,(R Z7754 u92 92),Z385⟩,⟨Z1187,(R (R Z5045 u62 62) u126 126),Z1187,Z1187⟩,⟨(R u107 Z1818 107),Z5815,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6983 u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4130 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1315,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1315,Z1315⟩,⟨(R u38 Z2050 38),Z6222,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2982,Z7203,Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z87,(R u112 Z3309 112),Z7483,Z87⟩,⟨(R Z983 u84 84),Z4740,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1490,(R Z5379 u84 84),Z1490,Z1490⟩,⟨(R u109 Z2316 109),Z6630,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3561,(R Z7644 u92 92),(R (R Z299 u78 78) u102 102)⟩,⟨Z1114,Z4927,Z1114,Z1114⟩,⟨Z1617,Z5616,Z1617,Z1617⟩,⟨(R u113 Z2558 113),Z6858,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R Z7782 u94 94),(R u65 Z440 65)⟩,⟨(R u56 Z1208 56),(R (R Z5076 u78 78) u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1876,Z5982,Z1876,Z1876⟩,⟨Z2828,Z7011,Z2828,Z2828⟩⟩,⟨⟨Z676,(R (R Z4246 u62 62) u126 126),Z676,Z676⟩,⟨Z1342,Z5219,Z1342,Z1342⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6362 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3033 107),(R Z7258 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z139,Z3380,(R Z7523 u92 92),Z139⟩,⟨Z1001,Z4770,Z1001,Z1001⟩,⟨Z1525,(R (R Z5452 u62 62) u126 126),Z1525,Z1525⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6713,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z335,Z3599,Z7675,Z335⟩,⟨(R Z1147 u94 94),Z4952,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u16 Z1637 16),Z5669,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2628,Z6932,Z2628,Z2628⟩⟩,⟨⟨Z505,Z3861,Z7808,Z505⟩,⟨Z1241,(R Z5101 u78 78),Z1241,Z1241⟩,⟨(R u38 Z1944 38),(R Z6062 u92 92),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u56 Z2847 56),Z7036,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4414 u62 62) u126 126),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1383,(R (R Z5256 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2203,Z6430,Z2203,Z2203⟩,⟨Z3075,(R Z7401 u92 92),Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3153 u126 126),(R Z7434 u92 92),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4581 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1420,(R Z5324 u84 84),Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z6522,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z193 u84 84),Z3493,Z7573,(R Z193 u84 84)⟩,⟨Z1072,Z4837,Z1072,Z1072⟩,⟨Z1583,Z5526,Z1583,Z1583⟩,⟨(R u113 Z2510 113),(R Z6783 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3672,(R (R Z7736 u92 92) u94 94),(R u16 Z362 16)⟩,⟨Z1175,Z5011,Z1175,Z1175⟩,⟨(R u38 Z1744 38),(R (R Z5752 u62 62) u126 126),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u113 Z2714 113),Z6963,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4042 u62 62) u126 126),Z7852,(R u107 Z557 107)⟩,⟨Z1302,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1302,Z1302⟩,⟨Z2025,Z6174,Z2025,Z2025⟩,⟨(R u113 Z2934 113),(R Z7133 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3260 u111 111),(R Z7456 u94 94),(R u1 Z44 1)⟩,⟨Z936,(R (R Z4724 u62 62) u126 126),Z936,Z936⟩,⟨Z1466,(R Z5353 u84 84),Z1466,Z1466⟩,⟨(R u107 Z2276 107),(R Z6581 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z261,Z3536,(R Z7604 u94 94),Z261⟩,⟨Z1102,(R (R Z4905 u78 78) u84 84),Z1102,Z1102⟩,⟨Z1605,Z5576,Z1605,Z1605⟩,⟨(R u49 Z2530 49),(R Z6820 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z392,Z3721,(R Z7759 u92 92),Z392⟩,⟨Z1191,(R (R Z5056 u62 62) u126 126),Z1191,Z1191⟩,⟨Z1833,(R (R Z5850 u62 62) u126 126),Z1833,Z1833⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z6997 u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4148 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1319,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1319,Z1319⟩,⟨(R u56 Z2059 56),Z6298,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2993 u126 126),(R Z7218 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3324,(R Z7492 u94 94),(R u1 Z99 1)⟩,⟨Z988,Z4750,Z988,Z988⟩,⟨Z1507,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1507,Z1507⟩,⟨(R u109 Z2324 109),Z6646,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z310,Z3574,(R Z7650 u92 92),Z310⟩,⟨Z1125,(R (R Z4935 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1621,(R (R Z5636 u62 62) u126 126),Z1621,Z1621⟩,⟨(R u49 Z2579 49),Z6882,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z471,Z3823,(R Z7787 u94 94),Z471⟩,⟨Z1212,(R (R Z5081 u78 78) u84 84),Z1212,Z1212⟩,⟨Z1882,Z5998,Z1882,Z1882⟩,⟨Z2833,Z7018,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z685 16),(R Z4292 u84 84),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5224,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6378,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7263 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z161,Z3393,(R Z7529 u92 92),Z161⟩,⟨Z1005,Z4783,Z1005,Z1005⟩,⟨Z1536,(R (R Z5479 u62 62) u126 126),Z1536,Z1536⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R Z6721 u92 92),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z343,Z3613,Z7682,Z343⟩,⟨Z1151,Z4965,Z1151,Z1151⟩,⟨Z1643,(R (R Z5691 u62 62) u126 126),Z1643,Z1643⟩,⟨Z2648,(R Z6937 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z509,Z3868,Z7823,Z509⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5105 u78 78),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u38 Z1956 38),Z6082,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2852 56),(R Z7073 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z780 16),Z4458,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1398,Z5262,Z1398,Z1398⟩,⟨(R u43 Z2212 43),Z6446,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3099,Z7408,Z3099,Z3099⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3104 u92 92),Z7415,(R u1 Z4 1)⟩,⟨(R u16 Z789 16),Z4492,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1408 u92 92),Z5271,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2224 43),Z6470,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z172,Z3433,(R Z7538 u94 94),Z172⟩,⟨Z1014,(R (R Z4811 u62 62) u126 126),Z1014,Z1014⟩,⟨Z1572,Z5498,Z1572,Z1572⟩,⟨(R u49 Z2492 49),Z6733,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z349,Z3618,(R Z7694 u92 92),Z349⟩,⟨Z1156,Z4981,Z1156,Z1156⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5708,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6947,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3883,Z7834,(R u43 Z522 43)⟩,⟨Z1275,(R (R (R Z5113 u62 62) u78 78) u126 126),Z1275,Z1275⟩,⟨(R u38 Z1966 38),Z6110,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u56 Z2859 56),(R Z7085 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3236,Z7443,(R u65 Z30 65)⟩,⟨Z906,Z4600,Z906,Z906⟩,⟨Z1425,(R Z5330 u84 84),Z1425,Z1425⟩,⟨(R u43 Z2246 43),(R Z6546 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3501,(R Z7590 u92 92),(R u65 Z221 65)⟩,⟨Z1090,Z4849,Z1090,Z1090⟩,⟨Z1588,Z5536,Z1588,Z1588⟩,⟨(R u113 Z2515 113),Z6792,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3684,(R Z7742 u92 92),(R u16 Z368 16)⟩,⟨Z1180,Z5020,Z1180,Z1180⟩,⟨(R Z1780 u102 102),(R (R Z5786 u62 62) u126 126),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2726 113),(R Z6972 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4080,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1308,(R Z5147 u78 78),Z1308,Z1308⟩,⟨Z2041,(R Z6194 u92 92),Z2041,Z2041⟩,⟨Z2960,Z7168,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u56 Z3269 56),Z7463,(R u65 Z65 65)⟩,⟨Z958,(R Z4733 u78 78),Z958,Z958⟩,⟨Z1473,(R Z5363 u84 84),Z1473,Z1473⟩,⟨(R u45 Z2306 45),(R Z6598 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z276,Z3546,Z7626,Z276⟩,⟨Z1107,(R Z4915 u78 78),Z1107,Z1107⟩,⟨Z1610,Z5595,Z1610,Z1610⟩,⟨(R u113 Z2551 113),(R Z6843 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3739,(R Z7768 u92 92),(R Z403 u80 80)⟩,⟨Z1196,(R Z5064 u78 78),Z1196,Z1196⟩,⟨Z1862,(R (R Z5872 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u56 Z2794 56),(R Z7002 u94 94),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1324,(R Z5198 u84 84),Z1324,Z1324⟩,⟨(R u112 Z2080 112),Z6326,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R Z2998 u126 126),Z7244,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,Z7504,(R u65 Z117 65)⟩,⟨Z994,(R Z4756 u78 78),Z994,Z994⟩,⟨(R Z1515 u94 94),(R (R (R Z5406 u62 62) u84 84) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2329,Z6666,Z2329,Z2329⟩⟩,⟨⟨Z328,Z3581,(R Z7658 u94 94),Z328⟩,⟨Z1134,(R Z4942 u84 84),Z1134,Z1134⟩,⟨Z1626,Z5653,Z1626,Z1626⟩,⟨(R u113 Z2605 113),Z6894,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z485,Z3831,(R Z7792 u94 94),Z485⟩,⟨(R u56 Z1219 56),(R Z5088 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1888,Z6018,Z1888,Z1888⟩,⟨(R Z2838 u120 120),Z7028,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4374,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1361,Z5235,Z1361,Z1361⟩,⟨Z2175,Z6402,Z2175,Z2175⟩,⟨Z3056,Z7284,Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3124 45),Z7422,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4516,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1412,Z5282,Z1412,Z1412⟩,⟨(R u107 Z2229 107),(R Z6494 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z180,Z3463,Z7553,Z180⟩,⟨Z1063,Z4815,Z1063,Z1063⟩,⟨Z1576,Z5510,Z1576,Z1576⟩,⟨(R u49 Z2499 49),Z6744,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z353,Z3637,(R Z7702 u94 94),Z353⟩,⟨Z1161,Z4996,Z1161,Z1161⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5716,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6955,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3976,Z7845,(R u107 Z542 107)⟩,⟨Z1281,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1281,Z1281⟩,⟨Z2006,Z6126,Z2006,Z2006⟩,⟨(R u56 Z2866 56),(R Z7098 u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3242,(R Z7448 u92 92),(R u1 Z36 1)⟩,⟨Z927,Z4620,Z927,Z927⟩,⟨Z1430,(R Z5340 u84 84),Z1430,Z1430⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6562 u92 92),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨(R u65 Z231 65),Z3512,(R Z7596 u92 92),(R u65 Z231 65)⟩,⟨Z1095,(R (R Z4874 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1592,Z5544,Z1592,Z1592⟩,⟨(R u113 Z2519 113),Z6801,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z380,Z3708,(R Z7746 u92 92),Z380⟩,⟨Z1184,Z5039,Z1184,Z1184⟩,⟨(R u43 Z1789 43),(R (R Z5805 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 (R u38 Z2746 38) 56),Z6977,(R u56 (R u38 Z2746 38) 56),(R u56 (R u38 Z2746 38) 56)⟩⟩,⟨⟨Z589,(R (R Z4116 u62 62) u126 126),Z589,Z589⟩,⟨Z1312,(R Z5162 u78 78),Z1312,Z1312⟩,⟨(R Z2047 u111 111),Z6210,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2972 u62 62),Z7198,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u112 Z3296 112),Z7476,(R u65 Z69 65)⟩,⟨Z979,Z4737,Z979,Z979⟩,⟨Z1487,(R Z5372 u84 84),Z1487,Z1487⟩,⟨(R u45 Z2312 45),Z6614,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z296 u102 102),Z3557,Z7639,(R Z296 u102 102)⟩,⟨Z1111,Z4922,Z1111,Z1111⟩,⟨Z1614,Z5611,Z1614,Z1614⟩,⟨(R u113 Z2555 113),(R Z6851 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3767,(R Z7776 u94 94),(R u1 Z420 1)⟩,⟨Z1201,(R Z5072 u78 78),Z1201,Z1201⟩,⟨Z1870,Z5962,Z1870,Z1870⟩,⟨Z2807,(R Z7006 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u109 Z663 109),(R Z4188 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1328,(R Z5205 u84 84),Z1328,Z1328⟩,⟨(R (R Z2098 u102 102) u120 120),Z6350,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u43 Z3018 43),(R Z7253 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,Z7511,(R u65 Z127 65)⟩,⟨Z998,(R (R (R Z4766 u62 62) u78 78) u126 126),Z998,Z998⟩,⟨Z1520,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1520,Z1520⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6690,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z332,Z3591,Z7669,Z332⟩,⟨Z1144,(R Z4949 u84 84),Z1144,Z1144⟩,⟨(R u16 Z1631 16),(R (R Z5661 u62 62) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2616 113),(R Z6908 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z499,Z3858,Z7797,Z499⟩,⟨Z1229,(R Z5095 u78 78),Z1229,Z1229⟩,⟨(R u109 Z1930 109),Z6050,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2844 56),Z7032,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4386,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1371,Z5247,Z1371,Z1371⟩,⟨Z2199,Z6418,Z2199,Z2199⟩,⟨Z3070,Z7292,Z3070,Z3070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3147 109),Z7429,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4548 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1417,(R (R Z5310 u62 62) u126 126),Z1417,Z1417⟩,⟨(R u107 Z2234 107),Z6510,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R Z190 u84 84),Z3488,(R Z7568 u92 92),(R Z190 u84 84)⟩,⟨Z1068,Z4826,Z1068,Z1068⟩,⟨Z1580,(R (R Z5519 u62 62) u126 126),Z1580,Z1580⟩,⟨(R u113 Z2507 113),Z6779,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3654,Z7717,(R u16 Z358 16)⟩,⟨Z1170,Z5003,Z1170,Z1170⟩,⟨Z1731,(R (R Z5741 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2708 113),Z6960,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4038,Z7849,(R u107 Z551 107)⟩,⟨Z1287,(R Z5129 u78 78),Z1287,Z1287⟩,⟨Z2020,Z6150,Z2020,Z2020⟩,⟨(R u113 Z2921 113),(R Z7119 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3252,(R Z7452 u92 92),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),(R (R Z4688 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1434,(R Z5349 u84 84),Z1434,Z1434⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6571 u94 94),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3522,(R Z7600 u94 94),(R u65 Z239 65)⟩,⟨Z1099,Z4902,Z1099,Z1099⟩,⟨Z1602,Z5566,Z1602,Z1602⟩,⟨(R u49 Z2527 49),Z6813,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z386,Z3716,(R Z7755 u92 92),Z386⟩,⟨Z1188,Z5046,Z1188,Z1188⟩,⟨(R u107 Z1819 107),(R (R Z5816 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6991,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4136 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1316,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1316,Z1316⟩,⟨(R u56 (R u38 Z2052 38) 56),Z6226,(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨Z2987,(R Z7205 u92 92),Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3312 u120 120) u126 126),Z7484,Z88⟩,⟨(R Z984 u84 84),Z4741,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1503,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1503,Z1503⟩,⟨(R u109 Z2317 109),Z6634,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z300,Z3564,(R Z7647 u92 92),Z300⟩,⟨Z1115,Z4928,Z1115,Z1115⟩,⟨Z1618,Z5622,Z1618,Z1618⟩,⟨Z2574,Z6874,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R Z7783 u94 94),(R u65 Z446 65)⟩,⟨Z1209,(R (R Z5077 u78 78) u84 84),Z1209,Z1209⟩,⟨Z1879,Z5986,Z1879,Z1879⟩,⟨Z2829,Z7012,Z2829,Z2829⟩⟩,⟨⟨Z677,(R (R Z4248 u62 62) u126 126),Z677,Z677⟩,⟨Z1343,(R (R Z5220 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6366 u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3035 107),(R Z7259 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z141,Z3382,(R Z7525 u92 92),Z141⟩,⟨Z1002,Z4772,Z1002,Z1002⟩,⟨Z1527,(R (R Z5462 u62 62) u126 126),Z1527,Z1527⟩,⟨(R u112 Z2475 112),Z6716,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z336,Z3601,Z7678,Z336⟩,⟨Z1148,Z4954,Z1148,Z1148⟩,⟨(R u16 Z1639 16),(R (R Z5670 u62 62) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u56 Z2645 56),Z6933,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z506 u78 78),Z3862,Z7818,(R Z506 u78 78)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5102 u78 78),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u38 Z1946 38),(R Z6066 u94 94),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u56 Z2849 56),Z7068,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4416 u62 62) u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1384,Z5257,Z1384,Z1384⟩,⟨Z2204,Z6434,Z2204,Z2204⟩,⟨Z3077,(R Z7402 u94 94),Z3077,Z3077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R Z7435 u94 94),(R u65 Z26 65)⟩,⟨Z883,(R (R Z4582 u62 62) u126 126),Z883,Z883⟩,⟨Z1421,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1421,Z1421⟩,⟨(R (R u107 Z2241 107) u111 111),Z6530,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z194,Z3495,Z7574,Z194⟩,⟨Z1076,Z4838,Z1076,Z1076⟩,⟨Z1584,Z5529,Z1584,Z1584⟩,⟨(R u113 Z2511 113),(R Z6784 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z363,Z3675,(R (R Z7737 u92 92) u94 94),Z363⟩,⟨Z1176,Z5014,Z1176,Z1176⟩,⟨(R u38 Z1749 38),(R (R Z5759 u62 62) u126 126),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u113 Z2718 113),Z6965,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4043 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1304,(R Z5137 u78 78),Z1304,Z1304⟩,⟨Z2028,Z6178,Z2028,Z2028⟩,⟨(R u113 Z2937 113),(R Z7140 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3261 u111 111),(R Z7457 u94 94),(R u1 Z45 1)⟩,⟨Z941,Z4726,Z941,Z941⟩,⟨Z1467,(R Z5357 u84 84),Z1467,Z1467⟩,⟨(R u107 Z2277 107),(R Z6582 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u38 Z262 38),Z3540,Z7608,(R u38 Z262 38)⟩,⟨Z1103,(R Z4906 u78 78),Z1103,Z1103⟩,⟨Z1606,(R (R Z5584 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6824,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z395,Z3722,(R Z7761 u92 92),Z395⟩,⟨Z1192,(R (R Z5057 u78 78) u84 84),Z1192,Z1192⟩,⟨Z1837,Z5851,Z1837,Z1837⟩,⟨Z2787,(R Z6998 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4152 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1320,(R Z5194 u84 84),Z1320,Z1320⟩,⟨(R u56 (R u38 Z2061 38) 56),Z6306,(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨(R Z2994 u126 126),(R Z7229 u94 94),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3325,Z7496,(R u1 Z100 1)⟩,⟨Z990,(R Z4751 u78 78),Z990,Z990⟩,⟨Z1509,(R Z5397 u84 84),Z1509,Z1509⟩,⟨(R u109 Z2325 109),Z6650,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z315,Z3575,(R Z7652 u94 94),Z315⟩,⟨Z1127,Z4936,Z1127,Z1127⟩,⟨Z1622,(R (R Z5641 u62 62) u126 126),Z1622,Z1622⟩,⟨(R u49 Z2588 49),Z6886,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z472,Z3826,(R Z7788 u94 94),Z472⟩,⟨(R u56 Z1214 56),(R (R Z5082 u78 78) u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1884,Z6002,Z1884,Z1884⟩,⟨(R Z2834 u120 120),Z7021,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z688,(R (R (R Z4306 u62 62) u84 84) u126 126),Z688,Z688⟩,⟨(R (R Z1356 u92 92) u94 94),Z5225,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6382,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7264 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z162,Z3395,(R Z7530 u92 92),Z162⟩,⟨Z1006,(R Z4786 u84 84),Z1006,Z1006⟩,⟨Z1540,Z5480,Z1540,Z1540⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R Z6722 u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z344,Z3614,Z7683,Z344⟩,⟨Z1152,Z4966,Z1152,Z1152⟩,⟨Z1647,(R (R Z5696 u62 62) u126 126),Z1647,Z1647⟩,⟨Z2652,Z6940,Z2652,Z2652⟩⟩,⟨⟨(R Z510 u78 78),Z3875,Z7824,(R Z510 u78 78)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5106 u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u38 Z1959 38),Z6086,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u56 Z2853 56),Z7074,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z782 16),Z4460,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1399,(R (R Z5266 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u43 Z2213 43),Z6450,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3100 u92 92),Z7410,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3105,Z7417,(R u1 Z8 1)⟩,⟨(R u16 Z791 16),(R (R Z4506 u62 62) u126 126),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1409 u92 92),(R (R Z5275 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2225 43),Z6478,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z174,Z3437,Z7541,Z174⟩,⟨Z1042,Z4812,Z1042,Z1042⟩,⟨Z1573,(R (R Z5506 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u49 Z2493 49),Z6734,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z350,Z3619,(R Z7695 u92 92),Z350⟩,⟨Z1157,Z4988,Z1157,Z1157⟩,⟨(R (R Z1675 u80 80) u94 94),Z5710,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6949 u92 92),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u43 Z528 43),Z3884,Z7837,(R u43 Z528 43)⟩,⟨Z1276,(R Z5114 u78 78),Z1276,Z1276⟩,⟨(R u38 Z1967 38),Z6114,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u56 Z2862 56),Z7087,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3237,(R (R Z7444 u92 92) u94 94),(R u65 Z31 65)⟩,⟨Z907,Z4612,Z907,Z907⟩,⟨Z1426,(R Z5337 u84 84),Z1426,Z1426⟩,⟨(R u43 Z2250 43),(R Z6550 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3503,(R Z7592 u92 92),(R u65 Z225 65)⟩,⟨Z1091,Z4856,Z1091,Z1091⟩,⟨Z1589,Z5539,Z1589,Z1589⟩,⟨(R u113 Z2516 113),Z6794,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z369,Z3686,(R Z7743 u92 92),Z369⟩,⟨Z1181,Z5026,Z1181,Z1181⟩,⟨Z1781,(R (R Z5788 u62 62) u126 126),Z1781,Z1781⟩,⟨Z2731,(R Z6973 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z577 16),Z4084,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1309,(R Z5151 u78 78),Z1309,Z1309⟩,⟨(R Z2043 u111 111),(R Z6198 u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2962,Z7191,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3271,Z7464,(R u65 Z66 65)⟩,⟨Z959,Z4734,Z959,Z959⟩,⟨Z1475,(R Z5364 u84 84),Z1475,Z1475⟩,⟨(R u45 Z2307 45),Z6602,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z285,Z3550,Z7628,Z285⟩,⟨Z1108,(R Z4918 u78 78),Z1108,Z1108⟩,⟨Z1611,(R (R Z5596 u62 62) u126 126),Z1611,Z1611⟩,⟨(R u113 Z2552 113),(R Z6844 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3756,(R Z7771 u94 94),(R Z404 u80 80)⟩,⟨Z1197,(R Z5067 u78 78),Z1197,Z1197⟩,⟨Z1863,Z5907,Z1863,Z1863⟩,⟨(R u56 Z2795 56),(R Z7003 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4183 u62 62) u78 78) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1325,(R Z5199 u84 84),Z1325,Z1325⟩,⟨Z2082,Z6330,Z2082,Z2082⟩,⟨Z2999,Z7246,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,Z7506,(R u65 Z118 65)⟩,⟨Z995,(R Z4757 u78 78),Z995,Z995⟩,⟨(R Z1516 u94 94),(R Z5407 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6674,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩⟩,⟨⟨Z329,Z3583,Z7663,Z329⟩,⟨Z1140,(R Z4943 u84 84),Z1140,Z1140⟩,⟨Z1627,Z5654,Z1627,Z1627⟩,⟨(R u113 Z2612 113),Z6896,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z488,Z3845,(R Z7793 u94 94),Z488⟩,⟨(R u56 Z1220 56),(R Z5090 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1889,Z6022,Z1889,Z1889⟩,⟨(R u56 Z2841 56),Z7029,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z750,Z4375,Z750,Z750⟩,⟨Z1362,Z5237,Z1362,Z1362⟩,⟨Z2176,Z6406,Z2176,Z2176⟩,⟨Z3063,Z7287,Z3063,Z3063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3125 45),Z7423,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4520,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1414,(R (R Z5283 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u107 Z2230 107),(R Z6498 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z182,Z3464,Z7557,Z182⟩,⟨Z1064,Z4823,Z1064,Z1064⟩,⟨Z1577,Z5511,Z1577,Z1577⟩,⟨(R u49 Z2502 49),Z6751,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z354,Z3641,(R Z7703 u94 94),Z354⟩,⟨Z1164,Z4999,Z1164,Z1164⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5723 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2681,Z6956,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z545 107),(R Z3980 u78 78),Z7846,(R u107 Z545 107)⟩,⟨Z1283,(R Z5126 u78 78),Z1283,Z1283⟩,⟨Z2009,(R Z6130 u92 92),Z2009,Z2009⟩,⟨Z2893,Z7103,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3244,(R Z7449 u92 92),(R u1 Z37 1)⟩,⟨Z929,(R (R Z4666 u62 62) u126 126),Z929,Z929⟩,⟨Z1431,(R Z5342 u84 84),Z1431,Z1431⟩,⟨(R u107 Z2270 107),(R Z6566 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3517,(R Z7597 u94 94),(R u65 Z232 65)⟩,⟨Z1096,(R (R Z4887 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1599,(R (R Z5549 u62 62) u126 126),Z1599,Z1599⟩,⟨(R u113 Z2521 113),Z6802,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z382,Z3710,(R Z7749 u92 92),Z382⟩,⟨Z1185,(R (R Z5040 u62 62) u126 126),Z1185,Z1185⟩,⟨(R u43 Z1792 43),Z5806,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 (R u38 Z2750 38) 56),Z6978,(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z593,Z4120,Z593,Z593⟩,⟨Z1313,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1313,Z1313⟩,⟨(R Z2048 u111 111),Z6214,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2975,Z7200,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3297,Z7479,(R u65 Z70 65)⟩,⟨Z980,Z4738,Z980,Z980⟩,⟨Z1488,(R Z5375 u84 84),Z1488,Z1488⟩,⟨(R u109 Z2314 109),Z6618,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3559,Z7641,(R (R Z297 u78 78) u102 102)⟩,⟨Z1112,Z4924,Z1112,Z1112⟩,⟨Z1615,Z5614,Z1615,Z1615⟩,⟨(R u113 Z2556 113),(R Z6852 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,(R Z7778 u94 94),(R u65 Z434 65)⟩,⟨Z1206,(R (R Z5074 u78 78) u84 84),Z1206,Z1206⟩,⟨Z1873,Z5974,Z1873,Z1873⟩,⟨Z2813,(R Z7007 u94 94),Z2813,Z2813⟩⟩,⟨⟨(R u109 Z664 109),Z4232,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1330,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1330,Z1330⟩,⟨Z2102,Z6354,Z2102,Z2102⟩,⟨(R u107 Z3028 107),(R Z7255 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3376,(R Z7513 u94 94),(R u65 Z128 65)⟩,⟨Z999,(R Z4767 u78 78),Z999,Z999⟩,⟨Z1521,(R (R Z5429 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6694,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z333,Z3593,Z7673,Z333⟩,⟨(R Z1145 u94 94),(R (R (R Z4950 u62 62) u84 84) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u16 Z1633 16),Z5662,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2617 113),Z6913,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,Z3859,Z7800,Z500⟩,⟨Z1230,(R Z5096 u78 78),Z1230,Z1230⟩,⟨(R u109 Z1931 109),Z6054,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2845 56),Z7033,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4400,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1381,Z5248,Z1381,Z1381⟩,⟨Z2201,Z6422,Z2201,Z2201⟩,⟨Z3073,Z7398,Z3073,Z3073⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3150 109),Z7430,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4552,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1418,Z5311,Z1418,Z1418⟩,⟨(R u107 Z2238 107),Z6514,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z191 u84 84),Z3489,(R Z7569 u94 94),(R Z191 u84 84)⟩,⟨Z1070,Z4835,Z1070,Z1070⟩,⟨Z1581,Z5521,Z1581,Z1581⟩,⟨(R u113 Z2508 113),Z6780,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z359,Z3656,Z7720,Z359⟩,⟨Z1172,Z5009,Z1172,Z1172⟩,⟨(R u38 Z1742 38),Z5742,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2712 113),(R Z6961 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4040,Z7850,(R u107 Z554 107)⟩,⟨Z1292,(R Z5132 u78 78),Z1292,Z1292⟩,⟨Z2021,Z6154,Z2021,Z2021⟩,⟨(R u113 Z2924 113),(R Z7129 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3255,(R Z7453 u94 94),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z4692,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1435,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1435,Z1435⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z6574 u94 94),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨Z244,Z3524,(R Z7601 u94 94),Z244⟩,⟨Z1100,(R (R Z4903 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1603,(R (R Z5570 u62 62) u126 126),Z1603,Z1603⟩,⟨(R u49 Z2528 49),Z6814,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z389,Z3718,(R Z7756 u92 92),Z389⟩,⟨Z1189,(R (R Z5054 u62 62) u126 126),Z1189,Z1189⟩,⟨(R u107 Z1827 107),(R (R Z5841 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z6992 u92 92) u94 94),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4144 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1317,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1317,Z1317⟩,⟨(R u38 Z2053 38),Z6230,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨Z2988,Z7214,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,Z7485,(R u1 Z89 1)⟩,⟨(R Z985 u84 84),Z4748,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1504,(R Z5384 u84 84),Z1504,Z1504⟩,⟨(R u109 Z2322 109),Z6638,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z308,Z3569,(R Z7648 u92 92),Z308⟩,⟨Z1122,Z4930,Z1122,Z1122⟩,⟨Z1619,(R (R Z5623 u62 62) u126 126),Z1619,Z1619⟩,⟨Z2575,Z6877,Z2575,Z2575⟩⟩,⟨⟨Z455,Z3800,(R Z7784 u94 94),Z455⟩,⟨(R u56 Z1210 56),(R (R Z5078 u78 78) u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1880,(R Z5990 u92 92),Z1880,Z1880⟩,⟨Z2830,Z7016,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z682 16),(R Z4258 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1353,Z5221,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6370,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7261 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z159,Z3388,(R Z7526 u92 92),Z159⟩,⟨Z1003,Z4774,Z1003,Z1003⟩,⟨Z1531,(R (R Z5471 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u112 Z2478 112),Z6717,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z340,Z3602,Z7679,Z340⟩,⟨Z1149,Z4959,Z1149,Z1149⟩,⟨(R u16 Z1641 16),Z5671,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u56 Z2646 56),Z6934,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z507 u78 78),Z3863,Z7819,(R Z507 u78 78)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5103 u78 78),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u38 Z1949 38),Z6074,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u56 Z2850 56),Z7069,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z778 16),Z4418,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1385,Z5258,Z1385,Z1385⟩,⟨Z2205,Z6438,Z2205,Z2205⟩,⟨Z3078,Z7406,Z3078,Z3078⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3232,Z7440,(R u65 Z27 65)⟩,⟨Z894,(R (R Z4583 u62 62) u126 126),Z894,Z894⟩,⟨Z1422,(R Z5327 u84 84),Z1422,Z1422⟩,⟨Z2242,(R (R Z6534 u92 92) u94 94),Z2242,Z2242⟩⟩,⟨⟨(R u1 Z195 1),Z3496,(R Z7579 u94 94),(R u1 Z195 1)⟩,⟨Z1077,Z4846,Z1077,Z1077⟩,⟨Z1585,(R (R Z5530 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u113 Z2512 113),Z6785,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3680,(R (R Z7738 u92 92) u94 94),(R u16 Z364 16)⟩,⟨Z1177,Z5015,Z1177,Z1177⟩,⟨Z1755,(R (R Z5772 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2719 113),Z6966,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,(R (R Z4044 u62 62) u126 126),Z559,Z559⟩,⟨Z1305,(R Z5138 u78 78),Z1305,Z1305⟩,⟨Z2029,Z6182,Z2029,Z2029⟩,⟨Z2942,(R Z7141 u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3262 u111 111),(R Z7458 u94 94),(R u65 Z62 65)⟩,⟨Z945,Z4728,Z945,Z945⟩,⟨Z1468,(R Z5360 u84 84),Z1468,Z1468⟩,⟨(R u107 Z2278 107),(R Z6586 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u38 Z263 38),Z3542,Z7619,(R u38 Z263 38)⟩,⟨Z1104,(R Z4908 u78 78),Z1104,Z1104⟩,⟨Z1607,Z5585,Z1607,Z1607⟩,⟨(R u49 Z2532 49),Z6825,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z398,Z3733,(R Z7762 u92 92),Z398⟩,⟨Z1193,(R Z5058 u78 78),Z1193,Z1193⟩,⟨Z1853,(R (R Z5852 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u56 Z2790 56),(R Z6999 u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z618,(R Z4166 u78 78),Z618,Z618⟩,⟨Z1321,(R Z5195 u84 84),Z1321,Z1321⟩,⟨(R u38 Z2062 38),(R Z6310 u92 92),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R Z2995 u126 126),Z7233,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3328,Z7497,(R u1 Z101 1)⟩,⟨Z991,(R (R Z4752 u78 78) u84 84),Z991,Z991⟩,⟨Z1510,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1510,Z1510⟩,⟨(R u109 Z2326 109),Z6654,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z318,Z3577,(R Z7653 u94 94),Z318⟩,⟨Z1128,(R Z4939 u84 84),Z1128,Z1128⟩,⟨Z1623,(R (R Z5650 u62 62) u126 126),Z1623,Z1623⟩,⟨(R u113 Z2602 113),Z6887,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z475,Z3828,(R Z7789 u94 94),Z475⟩,⟨(R u56 Z1216 56),(R (R Z5085 u78 78) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨(R Z2835 u120 120),Z7023,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z696,(R (R (R Z4308 u62 62) u84 84) u126 126),Z696,Z696⟩,⟨(R Z1358 u94 94),Z5228,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2155,Z6386,Z2155,Z2155⟩,⟨(R u107 Z3045 107),Z7269,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z163,Z3399,(R Z7534 u94 94),Z163⟩,⟨Z1007,(R Z4790 u84 84),Z1007,Z1007⟩,⟨(R Z1541 u62 62),(R (R Z5492 u62 62) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z6726,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z346,Z3615,Z7686,Z346⟩,⟨Z1153,Z4973,Z1153,Z1153⟩,⟨Z1660,Z5697,Z1660,Z1660⟩,⟨Z2662,Z6941,Z2662,Z2662⟩⟩,⟨⟨(R Z511 u78 78),Z3880,Z7826,(R Z511 u78 78)⟩,⟨Z1254,(R Z5108 u78 78),Z1254,Z1254⟩,⟨(R u38 Z1962 38),Z6090,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u56 Z2855 56),Z7077,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4462 u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1403,Z5267,Z1403,Z1403⟩,⟨(R u43 Z2214 43),(R Z6454 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3101 u92 92),Z7411,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3119 45),Z7418,(R u1 Z9 1)⟩,⟨(R u16 Z794 16),(R (R Z4508 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1410 u92 92),Z5276,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2226 107),Z6482,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z176,Z3452,Z7542,Z176⟩,⟨Z1044,Z4813,Z1044,Z1044⟩,⟨Z1574,(R (R Z5508 u62 62) u126 126),Z1574,Z1574⟩,⟨(R u49 Z2495 49),Z6736,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z351,Z3620,(R Z7697 u94 94),Z351⟩,⟨Z1158,(R (R Z4989 u62 62) u126 126),Z1158,Z1158⟩,⟨(R (R Z1676 u80 80) u92 92),Z5711,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R Z2678 u84 84),(R Z6950 u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u43 Z531 43),Z3885,Z7843,(R u43 Z531 43)⟩,⟨Z1278,(R Z5117 u78 78),Z1278,Z1278⟩,⟨(R u38 Z1969 38),Z6118,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u56 Z2864 56),Z7088,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3239,(R Z7445 u92 92),(R u65 Z32 65)⟩,⟨Z908,(R (R Z4614 u62 62) u126 126),Z908,Z908⟩,⟨Z1428,(R (R (R Z5338 u62 62) u84 84) u126 126),Z1428,Z1428⟩,⟨(R u43 Z2251 43),(R Z6554 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3505,(R Z7593 u92 92),(R u65 Z226 65)⟩,⟨Z1093,(R (R Z4857 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1590,(R (R Z5540 u62 62) u126 126),Z1590,Z1590⟩,⟨(R u113 Z2517 113),(R Z6796 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3688,(R Z7744 u92 92),(R u16 Z370 16)⟩,⟨Z1182,(R (R Z5027 u62 62) u126 126),Z1182,Z1182⟩,⟨(R Z1782 u102 102),(R (R Z5800 u62 62) u126 126),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2734,Z6975,Z2734,Z2734⟩⟩,⟨⟨Z579,Z4100,Z579,Z579⟩,⟨Z1310,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1310,Z1310⟩,⟨(R Z2044 u111 111),Z6202,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2968 u62 62),(R Z7192 u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u56 Z3273 56),Z7466,(R u65 Z67 65)⟩,⟨Z960,(R Z4735 u84 84),Z960,Z960⟩,⟨Z1477,(R Z5367 u84 84),Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z6609,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3553,Z7629,(R Z294 u78 78)⟩,⟨Z1109,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1109,Z1109⟩,⟨Z1612,(R (R Z5606 u62 62) u126 126),Z1612,Z1612⟩,⟨(R u113 Z2553 113),(R Z6846 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3763,(R Z7772 u94 94),(R Z405 u80 80)⟩,⟨Z1198,(R Z5070 u78 78),Z1198,Z1198⟩,⟨Z1867,Z5954,Z1867,Z1867⟩,⟨(R u56 Z2796 56),(R Z7004 u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1326,(R Z5201 u84 84),Z1326,Z1326⟩,⟨(R u112 Z2084 112),Z6334,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u43 Z3005 43),Z7247,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3372,Z7507,(R u65 Z125 65)⟩,⟨Z996,(R Z4758 u78 78),Z996,Z996⟩,⟨(R Z1517 u94 94),(R (R (R Z5415 u62 62) u84 84) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2336 45),Z6678,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z330,Z3585,Z7664,Z330⟩,⟨(R Z1142 u94 94),(R Z4945 u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u16 Z1628 16),Z5657,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2613 113),Z6897,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z489,Z3847,(R Z7795 u94 94),Z489⟩,⟨(R u56 Z1221 56),(R Z5091 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1890,Z6034,Z1890,Z1890⟩,⟨(R u56 Z2842 56),Z7030,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z764,Z4378,Z764,Z764⟩,⟨Z1364,Z5244,Z1364,Z1364⟩,⟨Z2177,(R Z6410 u92 92),Z2177,Z2177⟩,⟨Z3065,Z7288,Z3065,Z3065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3143 109),(R Z7424 u92 92),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4532,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1415,(R (R Z5296 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u107 Z2232 107),Z6502,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z185,Z3465,Z7558,Z185⟩,⟨Z1065,(R (R Z4824 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1578,Z5515,Z1578,Z1578⟩,⟨(R u49 Z2505 49),(R Z6755 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3652,(R Z7704 u94 94),(R u16 Z355 16)⟩,⟨Z1165,(R (R Z5000 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5732,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2688 49),Z6958,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4008,Z7847,(R u107 Z547 107)⟩,⟨Z1284,(R Z5127 u78 78),Z1284,Z1284⟩,⟨Z2017,(R Z6134 u94 94),Z2017,Z2017⟩,⟨(R u49 Z2902 49),(R Z7108 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3246,(R Z7450 u92 92),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),(R (R Z4668 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1432,(R Z5343 u84 84),Z1432,Z1432⟩,⟨(R u107 Z2271 107),(R Z6569 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3519,(R Z7598 u94 94),(R u65 Z233 65)⟩,⟨Z1097,(R (R Z4892 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1600,Z5550,Z1600,Z1600⟩,⟨Z2522,Z6805,Z2522,Z2522⟩⟩,⟨⟨Z383,Z3712,(R Z7753 u92 92),Z383⟩,⟨Z1186,Z5044,Z1186,Z1186⟩,⟨(R u107 Z1815 107),(R (R Z5814 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6980,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z606,(R (R Z4128 u78 78) u84 84),Z606,Z606⟩,⟨Z1314,(R Z5175 u78 78),Z1314,Z1314⟩,⟨Z2049,Z6218,Z2049,Z2049⟩,⟨Z2976,Z7201,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u112 Z3300 112),Z7482,(R u65 Z71 65)⟩,⟨Z981,Z4739,Z981,Z981⟩,⟨Z1489,(R Z5376 u84 84),Z1489,Z1489⟩,⟨(R u109 Z2315 109),Z6622,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3560,(R (R Z7643 u92 92) u94 94),(R (R Z298 u78 78) u102 102)⟩,⟨Z1113,Z4925,Z1113,Z1113⟩,⟨Z1616,(R (R Z5615 u62 62) u126 126),Z1616,Z1616⟩,⟨(R u113 Z2557 113),(R Z6855 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3771,(R Z7781 u94 94),(R u65 Z437 65)⟩,⟨Z1207,(R (R Z5075 u78 78) u84 84),Z1207,Z1207⟩,⟨Z1875,Z5978,Z1875,Z1875⟩,⟨Z2827,(R Z7008 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4245 u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1341,(R Z5207 u84 84),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6358,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3031 107),(R Z7256 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R (R Z7522 u92 92) u94 94),(R u65 Z130 65)⟩,⟨Z1000,(R Z4768 u84 84),Z1000,Z1000⟩,⟨Z1522,(R (R Z5441 u62 62) u126 126),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6710,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z334,Z3598,Z7674,Z334⟩,⟨(R Z1146 u94 94),(R Z4951 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1636,Z5665,Z1636,Z1636⟩,⟨Z2626,Z6916,Z2626,Z2626⟩⟩,⟨⟨Z501,Z3860,Z7805,Z501⟩,⟨Z1235,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1235,Z1235⟩,⟨(R Z1939 u102 102),Z6058,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2846 56),Z7035,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4410,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1382,Z5255,Z1382,Z1382⟩,⟨Z2202,Z6426,Z2202,Z2202⟩,⟨Z3074,Z7399,Z3074,Z3074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3151 109),Z7432,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4563,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1419,(R (R Z5312 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u107 Z2239 107),Z6518,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z192 u84 84),Z3491,Z7570,(R Z192 u84 84)⟩,⟨Z1071,(R (R Z4836 u62 62) u126 126),Z1071,Z1071⟩,⟨Z1582,Z5522,Z1582,Z1582⟩,⟨(R u113 Z2509 113),Z6781,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3671,(R (R Z7733 u92 92) u94 94),(R u16 Z361 16)⟩,⟨Z1173,(R (R Z5010 u62 62) u126 126),Z1173,Z1173⟩,⟨(R u38 Z1743 38),(R (R Z5750 u62 62) u126 126),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u113 Z2713 113),(R Z6962 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4041 u62 62) u126 126),Z7851,(R u107 Z556 107)⟩,⟨Z1301,(R Z5135 u78 78),Z1301,Z1301⟩,⟨Z2022,Z6158,Z2022,Z2022⟩,⟨(R u113 Z2928 113),(R Z7132 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3258 u111 111),(R Z7455 u94 94),(R u1 Z42 1)⟩,⟨Z934,(R (R Z4722 u62 62) u126 126),Z934,Z934⟩,⟨Z1439,(R Z5352 u84 84),Z1439,Z1439⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6578 u94 94),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z247,Z3525,(R Z7603 u94 94),Z247⟩,⟨Z1101,(R Z4904 u78 78),Z1101,Z1101⟩,⟨Z1604,(R (R Z5575 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u49 Z2529 49),(R Z6819 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z391,Z3719,(R Z7757 u92 92),Z391⟩,⟨Z1190,Z5055,Z1190,Z1190⟩,⟨(R u107 Z1828 107),Z5842,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6996 u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4146 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1318,(R Z5191 u78 78),Z1318,Z1318⟩,⟨(R u56 Z2055 56),Z6294,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2992,(R Z7217 u92 92),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3322,Z7489,(R u1 Z91 1)⟩,⟨(R Z986 u84 84),(R (R Z4749 u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1506,(R Z5387 u84 84),Z1506,Z1506⟩,⟨(R u109 Z2323 109),Z6642,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z309,Z3572,(R Z7649 u92 92),Z309⟩,⟨Z1124,Z4934,Z1124,Z1124⟩,⟨Z1620,Z5635,Z1620,Z1620⟩,⟨(R u49 Z2576 49),Z6878,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z459,Z3820,(R Z7785 u94 94),Z459⟩,⟨(R u56 Z1211 56),(R (R Z5079 u78 78) u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1881,(R Z5994 u94 94),Z1881,Z1881⟩,⟨Z2831,Z7017,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z683 16),(R Z4290 u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5223,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6374,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7262 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z160,Z3392,(R Z7527 u92 92),Z160⟩,⟨Z1004,(R (R Z4782 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1533,Z5478,Z1533,Z1533⟩,⟨(R u112 (R Z2482 u111 111) 112),Z6719,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z341,Z3603,Z7681,Z341⟩,⟨Z1150,(R (R Z4964 u62 62) u126 126),Z1150,Z1150⟩,⟨(R u16 Z1642 16),(R (R Z5678 u62 62) u126 126),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2647 56),(R Z6936 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z508 u78 78),Z3866,Z7820,(R Z508 u78 78)⟩,⟨(R Z1251 u120 120),(R Z5104 u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u38 Z1955 38),Z6078,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u56 Z2851 56),(R Z7072 u92 92),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z779 16),Z4420,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1397,Z5261,Z1397,Z1397⟩,⟨Z2206,Z6442,Z2206,Z2206⟩,⟨Z3089,Z7407,Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3234,Z7441,(R u65 Z28 65)⟩,⟨Z904,(R (R Z4584 u62 62) u126 126),Z904,Z904⟩,⟨Z1423,(R Z5328 u84 84),Z1423,Z1423⟩,⟨(R u43 Z2244 43),(R Z6538 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3498,Z7584,(R u1 Z200 1)⟩,⟨Z1082,(R (R Z4847 u62 62) u126 126),Z1082,Z1082⟩,⟨Z1586,Z5531,Z1586,Z1586⟩,⟨(R u113 Z2513 113),Z6788,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z365,Z3682,(R (R Z7739 u92 92) u94 94),Z365⟩,⟨Z1178,Z5018,Z1178,Z1178⟩,⟨(R Z1778 u102 102),Z5773,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2720 113),Z6967,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,(R Z4052 u78 78),Z565,Z565⟩,⟨Z1306,(R Z5145 u78 78),Z1306,Z1306⟩,⟨Z2032,Z6186,Z2032,Z2032⟩,⟨Z2946,Z7161,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3263 u111 111),(R Z7459 u94 94),(R u65 Z63 65)⟩,⟨Z954,(R (R Z4730 u62 62) u126 126),Z954,Z954⟩,⟨Z1471,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1471,Z1471⟩,⟨(R u45 Z2299 45),(R Z6590 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u38 Z267 38),Z3543,Z7623,(R u38 Z267 38)⟩,⟨Z1105,(R Z4910 u78 78),Z1105,Z1105⟩,⟨Z1608,(R (R Z5586 u62 62) u126 126),Z1608,Z1608⟩,⟨(R u113 Z2549 113),(R (R Z6839 u92 92) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3735,(R Z7764 u92 92),(R Z400 u80 80)⟩,⟨Z1194,(R Z5061 u78 78),Z1194,Z1194⟩,⟨Z1858,(R (R Z5860 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u56 Z2791 56),(R Z7000 u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4168 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1322,(R Z5196 u84 84),Z1322,Z1322⟩,⟨(R u56 (R u38 Z2065 38) 56),(R Z6314 u94 94),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨Z2996,Z7234,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,(R Z7502 u92 92),(R u65 Z115 65)⟩,⟨Z992,(R Z4753 u78 78),Z992,Z992⟩,⟨(R Z1513 u94 94),(R Z5402 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2327 109),Z6658,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z320,Z3578,(R Z7655 u94 94),Z320⟩,⟨Z1131,(R Z4940 u84 84),Z1131,Z1131⟩,⟨Z1624,Z5651,Z1624,Z1624⟩,⟨(R u113 Z2603 113),Z6889,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z478,Z3829,(R Z7790 u94 94),Z478⟩,⟨(R u56 Z1217 56),(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1886,Z6010,Z1886,Z1886⟩,⟨(R Z2836 u120 120),Z7024,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z724,(R (R Z4362 u62 62) u126 126),Z724,Z724⟩,⟨(R (R Z1359 u92 92) u94 94),Z5229,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2170,Z6390,Z2170,Z2170⟩,⟨Z3047,Z7280,Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z164,Z3412,(R Z7535 u94 94),Z164⟩,⟨Z1008,(R (R (R Z4797 u62 62) u84 84) u126 126),Z1008,Z1008⟩,⟨(R Z1544 u62 62),Z5493,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z6727,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z347,Z3616,(R (R Z7688 u92 92) u94 94),Z347⟩,⟨Z1154,Z4976,Z1154,Z1154⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R Z5705 u62 62) u126 126),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨Z2668,Z6942,Z2668,Z2668⟩⟩,⟨⟨Z512,Z3881,Z7831,Z512⟩,⟨Z1255,(R Z5109 u78 78),Z1255,Z1255⟩,⟨(R u38 Z1964 38),Z6094,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u56 Z2856 56),Z7078,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4464 u62 62) u126 126),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1404,Z5268,Z1404,Z1404⟩,⟨(R u43 Z2216 43),(R Z6458 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3102 u92 92),(R Z7413 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33766 ok33766)
