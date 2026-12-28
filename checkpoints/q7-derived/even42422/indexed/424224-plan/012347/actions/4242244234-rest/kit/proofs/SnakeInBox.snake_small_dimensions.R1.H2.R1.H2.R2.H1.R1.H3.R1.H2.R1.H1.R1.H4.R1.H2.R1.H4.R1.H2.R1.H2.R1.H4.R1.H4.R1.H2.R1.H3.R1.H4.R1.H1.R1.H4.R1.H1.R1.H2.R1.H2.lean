import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s31502 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210235) (lf 3589) (lf 3589)) (node (lf 8245948290253962) (lf 27426068526) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 61709003) (lf 8950600208781376) (lf 61709003) (lf 61709003)) (node (lf 29152811) (lf 11429459545124) (lf 29152811) (lf 29152811))) (node (node (lf 27017941637) (lf 205711) (lf 27017941637) (lf 27017941637)) (node (lf 16518490709160) (lf 55638100) (lf 16518490709160) (lf 16518490709160)) (node (lf 30253882057) (lf 15348108648484) (lf 30253882057) (lf 30253882057)) (node (lf 17343766097) (lf 15965226037286) (lf 17343766097) (lf 17343766097))) (node (node (lf 48049811) (lf 62971971) (lf 48049811) (lf 48049811)) (node (lf 11052023936472090) (lf 13765120649246) (lf 11052023936472090) (lf 11052023936472090)) (node (lf 47691) (lf 17622165946428) (lf 47691) (lf 47691)) (node (lf 126647) (lf 9020142172272688) (lf 126647) (lf 126647))) (node (node (lf 30644978820) (lf 15418975371328) (lf 30644978820) (lf 30644978820)) (node (lf 33849905) (lf 7894516866514990) (lf 33849905) (lf 33849905)) (node (lf 124651) (lf 8314800894396430) (lf 124651) (lf 124651)) (lf 67494593))) (node (node (node (lf 99979) (lf 211273) (lf 99979) (lf 99979)) (node (lf 6589009423) (lf 63540) (lf 6589009423) (lf 6589009423)) (node (lf 54893253) (lf 17480549988416) (lf 54893253) (lf 54893253)) (node (lf 29678157) (lf 6274934884556836) (lf 29678157) (lf 29678157))) (node (node (lf 44899979) (lf 212349) (lf 44899979) (lf 44899979)) (node (lf 8202250803) (lf 6415121007530008) (lf 8202250803) (lf 8202250803)) (node (lf 15725791765) (lf 29974097958) (lf 15725791765) (lf 15725791765)) (node (lf 34557255405) (lf 8174891796815914) (lf 34557255405) (lf 34557255405))) (node (node (lf 14863981684872) (lf 14044985595928) (lf 14863981684872) (lf 14863981684872)) (node (lf 8809037429298330) (lf 15414401744926) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 108187) (lf 6625950216243208) (lf 108187) (lf 108187)) (node (lf 33356411) (lf 17616110383154) (lf 33356411) (lf 33356411))) (node (node (lf 8104385361822854) (lf 32263436400) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 5840189336398889988) (lf 17478134069294) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 26511909) (lf 7331287736023054) (lf 26511909) (lf 26511909)) (lf 208137))) (node (node (node (lf 84613) (lf 212309) (lf 84613) (lf 84613)) (node (lf 32124526247) (lf 30113579066) (lf 32124526247) (lf 32124526247)) (node (lf 32132931275) (lf 17483234342996) (lf 32132931275) (lf 32132931275)) (node (lf 17075330607) (lf 14315683868708) (lf 17075330607) (lf 17075330607))) (node (node (lf 27829018247) (lf 51195928) (lf 27829018247) (lf 27829018247)) (node (lf 8201194005) (lf 8948808133663768) (lf 8201194005) (lf 8201194005)) (node (lf 6165082517612825622) (lf 16795916888106) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32407659185) (lf 6909079025907754) (lf 32407659185) (lf 32407659185))) (node (node (lf 113301) (lf 12530341407790) (lf 113301) (lf 113301)) (node (lf 50689695) (lf 7260510164118568) (lf 50689695) (lf 50689695)) (node (lf 113365) (lf 6907837511914504) (lf 113365) (lf 113365)) (node (lf 6849983639570135100) (lf 17624968783928) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 14105727525) (lf 34131213336) (lf 14105727525) (lf 14105727525)) (node (lf 52792967) (lf 27412961332) (lf 52792967) (lf 52792967)) (node (lf 64869095) (lf 6204151675507732) (lf 64869095) (lf 64869095)) (lf 204069))) (node (node (node (lf 43851399) (lf 220075) (lf 43851399) (lf 43851399)) (node (lf 12869161) (lf 32264740936) (lf 12869161) (lf 12869161)) (node (lf 13040393801) (lf 15349713500174) (lf 13040393801) (lf 13040393801)) (node (lf 34288293551) (lf 8390120394250276) (lf 34288293551) (lf 34288293551))) (node (node (lf 4974933052512019460) (lf 50364451) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 16929599868054) (lf 14039206893592) (lf 16929599868054) (lf 16929599868054)) (node (lf 25473621) (lf 28369254456) (lf 25473621) (lf 25473621)) (node (lf 125557) (lf 12255703884848) (lf 125557) (lf 125557))) (node (node (lf 18979) (lf 26222821428) (lf 18979) (lf 18979)) (node (lf 66940575) (lf 8952246255009832) (lf 66940575) (lf 66940575)) (node (lf 17622443342040) (lf 6909074462504968) (lf 17622443342040) (lf 17622443342040)) (node (lf 17347443313) (lf 9023992073611324) (lf 17347443313) (lf 17347443313))) (node (node (lf 31319216805) (lf 44066856) (lf 31319216805) (lf 31319216805)) (node (lf 31327621829) (lf 14043233425462) (lf 31327621829) (lf 31327621829)) (node (lf 63296231) (lf 12939141607444) (lf 63296231) (lf 63296231)) (lf 198961)))) (node (node (node (node (lf 4650039322884967428) (lf 209815) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 16012837) (lf 32257925166) (lf 16012837) (lf 16012837)) (node (lf 61707915) (lf 8950875086690368) (lf 61707915) (lf 61707915)) (node (lf 62248619) (lf 8385310030842916) (lf 62248619) (lf 62248619))) (node (node (lf 13764332424324) (lf 215409) (lf 13764332424324) (lf 13764332424324)) (node (lf 32262677160) (lf 34150087776) (lf 32262677160) (lf 32262677160)) (node (lf 15421268400328) (lf 29973573668) (lf 15421268400328) (lf 15421268400328)) (node (lf 15195230801) (lf 7331290957248550) (lf 15195230801) (lf 15195230801))) (node (node (lf 6414433838244998) (lf 99964) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 49641139) (lf 7190827272011806) (lf 49641139) (lf 49641139)) (node (lf 63051) (lf 17623916806252) (lf 63051) (lf 63051)) (node (lf 64875241) (lf 9021516561817648) (lf 64875241) (lf 64875241))) (node (node (lf 5299825684777029154) (lf 15420057501768) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 67470001) (lf 7895341500241966) (lf 67470001) (lf 67470001)) (node (lf 124579) (lf 8314938333350926) (lf 124579) (lf 124579)) (lf 199555))) (node (node (node (lf 68101) (lf 216397) (lf 68101) (lf 68101)) (node (lf 14910510631) (lf 26891292726) (lf 14910510631) (lf 14910510631)) (node (lf 62233285) (lf 8950876160432200) (lf 62233285) (lf 62233285)) (node (lf 32408721101) (lf 8174890991509540) (lf 32408721101) (lf 32408721101))) (node (node (lf 105093) (lf 219517) (lf 105093) (lf 105093)) (node (lf 8201201189) (lf 7259545943953432) (lf 8201201189) (lf 8201201189)) (node (lf 32940337861) (lf 15348110221354) (lf 32940337861) (lf 32940337861)) (node (lf 32409244337) (lf 9019316733239338) (lf 32409244337) (lf 32409244337))) (node (node (lf 15482395) (lf 21917399064) (lf 15482395) (lf 15482395)) (node (lf 16794286651) (lf 6767379195386920) (lf 16794286651) (lf 16794286651)) (node (lf 8811378329097370) (lf 8385168833792008) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 66975475) (lf 9023440975616050) (lf 66975475) (lf 66975475))) (node (node (lf 6587436581) (lf 23393754136) (lf 6587436581) (lf 6587436581)) (node (lf 28641168005) (lf 13219120837684) (lf 28641168005) (lf 28641168005)) (node (lf 61196965) (lf 9020137608869902) (lf 61196965) (lf 61196965)) (lf 206095))) (node (node (node (lf 51726981) (lf 221525) (lf 51726981) (lf 51726981)) (node (lf 45962919) (lf 26893914176) (lf 45962919) (lf 45962919)) (node (lf 27836386959) (lf 17486992439408) (lf 27836386959) (lf 27836386959)) (node (lf 6597710796861000782) (lf 17614231334948) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 14179603649670) (lf 44123688) (lf 14179603649670) (lf 14179603649670)) (node (lf 5552520258781471764) (lf 15413589075992) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 126681) (lf 15349722413104) (lf 126681) (lf 126681)) (node (lf 8495820645179568) (lf 8386822664648746) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 81439) (lf 14591925725230) (lf 81439) (lf 81439)) (node (lf 66945719) (lf 7261197358891048) (lf 66945719) (lf 66945719)) (node (lf 65119) (lf 6626774849970184) (lf 65119) (lf 65119)) (node (lf 6886012574028586078) (lf 9020693538703420) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 7663276553) (lf 24469072926) (lf 7663276553) (lf 7663276553)) (node (lf 102985) (lf 17484844941364) (lf 102985) (lf 102985)) (node (lf 62770855) (lf 9018901463585812) (lf 62770855) (lf 62770855)) (lf 200999))) (node (node (node (lf 6977933276680327) (lf 202083) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15179472425) (lf 28507678796) (lf 15179472425) (lf 15179472425)) (node (lf 15187876425) (lf 15346493835284) (lf 15187876425) (lf 15187876425)) (node (lf 8953355324476590) (lf 9023988852385828) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 55913107) (lf 52465731) (lf 55913107) (lf 55913107)) (node (lf 8739122729) (lf 8952244107526168) (lf 8739122729) (lf 8739122729)) (node (lf 25473561) (lf 14526165583932) (lf 25473561) (lf 25473561)) (node (lf 16807930421) (lf 12942899703856) (lf 16807930421) (lf 16807930421))) (node (node (lf 84643) (lf 42793012) (lf 84643) (lf 84643)) (node (lf 17480565746846) (lf 12530312833070) (lf 17480565746846) (lf 17480565746846)) (node (lf 54885) (lf 8386818101245960) (lf 54885) (lf 54885)) (lf 17347437121)) (node (node (lf 15966585310372) (lf 26887622696) (lf 15966585310372) (lf 15966585310372)) (node (lf 31327621769) (lf 7190831030108218) (lf 31327621769) (lf 31327621769)) (node (lf 63296229) (lf 16787446984724) (lf 63296229) (lf 63296229)) (lf 214325)))) (node (node (node (node (lf 83589) (lf 220481) (lf 83589) (lf 83589)) (node (lf 28598821) (lf 48788532) (lf 28598821) (lf 28598821)) (node (lf 5984586550283113540) (lf 8458843629594688) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65918635) (lf 11704337454116) (lf 65918635) (lf 65918635))) (node (node (lf 13766483841668) (lf 199029) (lf 13766483841668) (lf 13766483841668)) (node (lf 5514450355327091730) (lf 6766277536267288) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 16522794080456) (lf 16246159497252) (lf 16522794080456) (lf 16522794080456)) (node (lf 15195218481) (lf 9020140830095398) (lf 15195218481) (lf 15195218481))) (node (node (lf 7656974857) (lf 13421544225816) (lf 7656974857) (lf 7656974857)) (node (lf 25416263339) (lf 13215378472990) (lf 25416263339) (lf 25416263339)) (node (lf 113363) (lf 7328125834763272) (lf 113363) (lf 113363)) (node (lf 67490521) (lf 8601228238968880) (lf 67490521) (lf 67490521))) (node (node (lf 24607806119) (lf 15421668114516) (lf 24607806119) (lf 24607806119)) (node (lf 36419) (lf 7895891256059950) (lf 36419) (lf 36419)) (node (lf 28627557) (lf 6626363338413070) (lf 28627557) (lf 28627557)) (lf 203659))) (node (node (node (lf 9710085) (lf 215375) (lf 9710085) (lf 9710085)) (node (lf 10633245968061454) (lf 30112530486) (lf 10633245968061454) (lf 10633245968061454)) (node (lf 10892381711) (lf 8459669873934412) (lf 10892381711) (lf 10892381711)) (node (lf 16524545476812) (lf 9019315927932964) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 9505146761122822) (lf 213375) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 15717393957) (lf 8948395816800280) (lf 15717393957) (lf 15717393957)) (node (lf 8600134121530516) (lf 15349720840234) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34557254377) (lf 12942094397482) (lf 34557254377) (lf 34557254377))) (node (node (lf 95899) (lf 15419376713758) (lf 95899) (lf 95899)) (node (lf 17070645) (lf 11979770059816) (lf 17070645) (lf 17070645)) (node (lf 32817757) (lf 6626087655197704) (lf 32817757) (lf 32817757)) (node (lf 65918651) (lf 16243057784888) (lf 65918651) (lf 65918651))) (node (node (lf 7663276583) (lf 25809682456) (lf 7663276583) (lf 7663276583)) (node (lf 8036082504795268) (lf 17479744648244) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342725) (lf 6203739358644244) (lf 64342725) (lf 64342725)) (lf 214297))) (node (node (node (lf 10228231) (lf 218455) (lf 10228231) (lf 10228231)) (node (lf 62742187) (lf 30115151936) (lf 62742187) (lf 62742187)) (node (lf 7825252091006094) (lf 14525078206472) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288819947) (lf 8316453114640420) (lf 34288819947) (lf 34288819947))) (node (node (lf 75283) (lf 34356) (lf 75283) (lf 75283)) (node (lf 7664848407) (lf 7190826466705432) (lf 7664848407) (lf 7664848407)) (node (lf 108183) (lf 16247773255728) (lf 108183) (lf 108183)) (node (lf 124531) (lf 8317828309491754) (lf 124531) (lf 124531))) (node (node (lf 41758351) (lf 26218133550) (lf 41758351) (lf 41758351)) (node (lf 49114799) (lf 8950047231737896) (lf 49114799) (lf 49114799)) (node (lf 130783) (lf 9019312169836552) (lf 130783) (lf 130783)) (node (lf 13449173917031518) (lf 9021518172430396) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 5334235587691431944) (lf 27421874206) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 14116229701) (lf 7894105623393334) (lf 14116229701) (lf 14116229701)) (node (lf 119401) (lf 8315626333429780) (lf 119401) (lf 119401)) (lf 216361))) (node (node (node (lf 9293627404848132) (lf 202089) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 29655601) (lf 34144844876) (lf 29655601) (lf 29655601)) (node (lf 11829656495364168) (lf 16246155302932) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 8953285932850350) (lf 6274935152992294) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 14588969297028) (lf 54041667) (lf 14588969297028) (lf 14588969297028)) (node (lf 8739121689) (lf 6133646834028574) (lf 8739121689) (lf 8739121689)) (node (lf 111317) (lf 15972898492476) (lf 111317) (lf 111317)) (node (lf 64342741) (lf 16791205081136) (lf 64342741) (lf 64342741))) (node (node (lf 84517) (lf 12806293058614) (lf 84517) (lf 84517)) (node (lf 98881) (lf 23386417198) (lf 98881) (lf 98881)) (node (lf 120549) (lf 8177086256685064) (lf 120549) (lf 120549)) (lf 17346904641)) (node (node (lf 15966585309320) (lf 32256352296) (lf 15966585309320) (lf 15966585309320)) (node (lf 8177095005538440) (lf 8950049647657018) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 63296201) (lf 8316450967156756) (lf 63296201) (lf 63296201)) (lf 213303)))) (node (node (node (node (lf 83591) (lf 202053) (lf 83591) (lf 83591)) (node (lf 89647) (lf 54041652) (lf 89647) (lf 89647)) (node (lf 11688645606021700) (lf 15418965147712) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 16806894187) (lf 8315216164049956) (lf 16806894187) (lf 16806894187))) (node (node (lf 79499) (lf 215971) (lf 79499) (lf 79499)) (node (lf 16655125669538) (lf 8455127409114136) (lf 16655125669538) (lf 16655125669538)) (node (lf 108227) (lf 17620549042212) (lf 108227) (lf 108227)) (node (lf 17343750705) (lf 6274935689863210) (lf 17343750705) (lf 17343750705))) (node (node (lf 29165431433) (lf 26212329496) (lf 29165431433) (lf 29165431433)) (node (lf 65894067) (lf 7895476791712798) (lf 65894067) (lf 65894067)) (node (lf 114379) (lf 5851894024521736) (lf 114379) (lf 114379)) (node (lf 33081643224) (lf 12943168139314) (lf 33081643224) (lf 33081643224))) (node (node (lf 24607805063) (lf 30107564128) (lf 24607805063) (lf 24607805063)) (node (lf 104131) (lf 15416549228590) (lf 104131) (lf 104131)) (node (lf 28625477) (lf 8315625528123406) (lf 28625477) (lf 28625477)) (lf 198921))) (node (node (node (lf 39129733) (lf 203089) (lf 39129733) (lf 39129733)) (node (lf 23802500751) (lf 25818595386) (lf 23802500751) (lf 23802500751)) (node (lf 6020685853485732878) (lf 17482160601164) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 122479) (lf 8315765919867940) (lf 122479) (lf 122479))) (node (node (lf 27824823947) (lf 221567) (lf 27824823947) (lf 27824823947)) (node (lf 15719494197) (lf 7189589516114968) (lf 15719494197) (lf 15719494197)) (node (lf 45591) (lf 15971283161130) (lf 45591) (lf 45591)) (node (lf 34557254321) (lf 16240641863722) (lf 34557254321) (lf 34557254321))) (node (node (lf 79509) (lf 15415754145832) (lf 79509) (lf 79509)) (node (lf 50690747) (lf 15415736559656) (lf 50690747) (lf 50690747)) (node (lf 59095765) (lf 8385306272746504) (lf 59095765) (lf 59095765)) (node (lf 17346910781) (lf 16245742149688) (lf 17346910781) (lf 17346910781))) (node (node (lf 14107824679) (lf 28494047256) (lf 14107824679) (lf 14107824679)) (node (lf 20746823) (lf 16518473613364) (lf 20746823) (lf 20746823)) (node (lf 29151847) (lf 7329639273875476) (lf 29151847) (lf 29151847)) (lf 206113))) (node (node (node (lf 39654023) (lf 211297) (lf 39654023) (lf 39654023)) (node (lf 32123997839) (lf 27432884296) (lf 32123997839) (lf 32123997839)) (node (lf 107089) (lf 14311929716744) (lf 107089) (lf 107089)) (node (lf 32409243311) (lf 8317827504185380) (lf 32409243311) (lf 32409243311))) (node (node (lf 47003283) (lf 51211318) (lf 47003283) (lf 47003283)) (node (lf 10915271776429078) (lf 13214573166616) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 126663) (lf 17622162800688) (lf 126663) (lf 126663)) (node (lf 65923827) (lf 8601227433662506) (lf 65923827) (lf 65923827))) (node (node (lf 25461279) (lf 26220194868) (lf 25461279) (lf 25461279)) (node (lf 66942639) (lf 14178793331752) (lf 66942639) (lf 66942639)) (node (lf 6345578553394901072) (lf 15961199505416) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 66975471) (lf 8390123615475772) (lf 66975471) (lf 66975471))) (node (node (lf 23800925833) (lf 32253730846) (lf 23800925833) (lf 23800925833)) (node (lf 5912387943877872648) (lf 13218599698486) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6489131342348980264) (lf 7330601346556948) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 212269))) (node (node (node (lf 22722974343) (lf 200045) (lf 22722974343) (lf 22722974343)) (node (lf 32392961705) (lf 54065230) (lf 32392961705) (lf 32392961705)) (node (lf 32401366733) (lf 15346766466084) (lf 32401366733) (lf 32401366733)) (node (lf 15195757137) (lf 8315628749348902) (lf 15195757137) (lf 15195757137))) (node (node (lf 41759383) (lf 58803808) (lf 41759383) (lf 41759383)) (node (lf 10981929802819624) (lf 6767377853209630) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 59093657) (lf 16385215355964) (lf 59093657) (lf 59093657)) (node (lf 33353271) (lf 8175717235849264) (lf 33353271) (lf 33353271))) (node (node (lf 22591915140) (lf 26220230710) (lf 22591915140) (lf 22591915140)) (node (lf 33849917) (lf 6768204634420270) (lf 33849917) (lf 33849917)) (node (lf 120551) (lf 9021511193108488) (lf 120551) (lf 120551)) (lf 67501761)) (node (node (lf 12805221467274) (lf 24473267246) (lf 12805221467274) (lf 12805221467274)) (node (lf 104011) (lf 7191381591232576) (lf 104011) (lf 104011)) (node (lf 8460291869348008) (lf 9023436949084180) (lf 8460291869348008) (lf 8460291869348008)) (lf 198969))))) (node (node (node (node (node (lf 5637) (lf 212283) (lf 5637) (lf 5637)) (node (lf 12867109) (lf 27694505006) (lf 12867109) (lf 12867109)) (node (lf 53843595) (lf 7895343916161088) (lf 53843595) (lf 53843595)) (node (lf 62773995) (lf 6626091413294116) (lf 62773995) (lf 62773995))) (node (node (lf 27022135941) (lf 209263) (lf 27022135941) (lf 27022135941)) (node (lf 32258743464) (lf 34146942036) (lf 32258743464) (lf 32258743464)) (node (lf 32401365705) (lf 14523743364132) (lf 32401365705) (lf 32401365705)) (node (lf 17343766065) (lf 16240104992806) (lf 17343766065) (lf 17343766065))) (node (node (lf 41758343) (lf 63014512) (lf 41758343) (lf 41758343)) (node (lf 11056284680610858) (lf 7893827524258846) (lf 11056284680610858) (lf 11056284680610858)) (node (lf 63069) (lf 16246167885892) (lf 63069) (lf 63069)) (node (lf 64874167) (lf 8317004481071152) (lf 64874167) (lf 64874167))) (node (node (lf 85543) (lf 16518487007296) (lf 85543) (lf 85543)) (node (lf 11267803901358128) (lf 8457466824130606) (lf 11267803901358128) (lf 11267803901358128)) (node (lf 120515) (lf 6203875992292366) (lf 120515) (lf 120515)) (lf 67486401))) (node (node (node (lf 83603) (lf 214345) (lf 83603) (lf 83603)) (node (lf 14911036967) (lf 66649140) (lf 14911036967) (lf 14911036967)) (node (lf 58041037) (lf 7895344989902920) (lf 58041037) (lf 58041037)) (node (lf 28625485) (lf 12116654317604) (lf 28625485) (lf 28625485))) (node (node (lf 44906123) (lf 213919) (lf 44906123) (lf 44906123)) (node (lf 7664330277) (lf 6766964731039768) (lf 7664330277) (lf 7664330277)) (node (lf 6128983214411523140) (lf 14525086070822) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32409246417) (lf 8315629286219818) (lf 32409246417) (lf 32409246417))) (node (node (lf 29031214216) (lf 14594741413912) (lf 29031214216) (lf 29031214216)) (node (lf 96829) (lf 8952244912832542) (lf 96829) (lf 96829)) (node (lf 128715) (lf 7329637663262728) (lf 128715) (lf 128715)) (node (lf 32831035) (lf 8316454993688626) (lf 32831035) (lf 32831035))) (node (node (lf 8104935117636742) (lf 34142485628) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5840189336935760900) (lf 13218583964724) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62247653) (lf 8175712672446478) (lf 62247653) (lf 62247653)) (lf 197903))) (node (node (node (lf 100997) (lf 214357) (lf 100997) (lf 100997)) (node (lf 46489231) (lf 32261070906) (lf 46489231) (lf 46489231)) (node (lf 32132931271) (lf 16522771751008) (lf 32132931271) (lf 32132931271)) (node (lf 15195741743) (lf 15964957601828) (lf 15195741743) (lf 15195741743))) (node (node (lf 27829026447) (lf 42810398) (lf 27829026447) (lf 27829026447)) (node (lf 15719492133) (lf 13214557431832) (lf 15719492133) (lf 15719492133)) (node (lf 111315) (lf 17620550615082) (lf 111315) (lf 111315)) (node (lf 34557239985) (lf 7331291494119466) (lf 34557239985) (lf 34557239985))) (node (node (lf 58030741) (lf 12805219316782) (lf 58030741) (lf 58030741)) (node (lf 66945723) (lf 7893828866436136) (lf 66945723) (lf 66945723)) (node (lf 113357) (lf 7330049980126216) (lf 113357) (lf 113357)) (node (lf 6849983639568037948) (lf 7331843665856572) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 7661177353) (lf 22590017566) (lf 7661177353) (lf 7661177353)) (node (lf 60661447) (lf 28486707252) (lf 60661447) (lf 60661447)) (node (lf 61198023) (lf 11702189970452) (lf 61198023) (lf 61198023)) (lf 207141))) (node (node (node (lf 52240007) (lf 221537) (lf 52240007) (lf 52240007)) (node (lf 17064495) (lf 52492360) (lf 17064495) (lf 17064495)) (node (lf 15187877449) (lf 15352397864974) (lf 15187877449) (lf 15187877449)) (node (lf 34288291503) (lf 8601226628356132) (lf 34288291503) (lf 34288291503))) (node (node (lf 9716666117399556) (lf 50415168) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8739122741) (lf 8951007156935704) (lf 8739122741) (lf 8739122741)) (node (lf 23374409) (lf 29979867192) (lf 23374409) (lf 23374409)) (node (lf 16807945813) (lf 6626917657633840) (lf 16807945813) (lf 16807945813))) (node (node (lf 20003) (lf 26886311988) (lf 20003) (lf 20003)) (node (lf 66936479) (lf 16515255558184) (lf 66936479) (lf 66936479)) (node (lf 17622443342032) (lf 7331286930716680) (lf 17622443342032) (lf 17622443342032)) (node (lf 17347443297) (lf 9023170124238928) (lf 17347443297) (lf 17347443297))) (node (node (lf 31317117577) (lf 24471694376) (lf 31317117577) (lf 31317117577)) (node (lf 28104297097) (lf 7895892329801782) (lf 28104297097) (lf 28104297097)) (node (lf 32407670473) (lf 13488899518484) (lf 32407670473) (lf 32407670473)) (lf 203057)))) (node (node (node (node (lf 69253) (lf 211265) (lf 69253) (lf 69253)) (node (lf 28595749) (lf 45676590) (lf 28595749) (lf 28595749)) (node (lf 8247326714725514) (lf 8458431312731200) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65920747) (lf 9018628733160484) (lf 65920747) (lf 65920747))) (node (node (lf 13766479907972) (lf 216433) (lf 13766479907972) (lf 13766479907972)) (node (lf 91699) (lf 62978160) (lf 91699) (lf 91699)) (node (lf 16520780028104) (lf 14525085546532) (lf 16520780028104) (lf 16520780028104)) (node (lf 15195230769) (lf 8175715893671974) (lf 15195230769) (lf 15195230769))) (node (node (lf 78361) (lf 66668158) (lf 78361) (lf 78361)) (node (lf 49641131) (lf 7261196016713758) (lf 49641131) (lf 49641131)) (node (lf 38427) (lf 17623919951980) (lf 38427) (lf 38427)) (node (lf 67497705) (lf 8319478382252080) (lf 67497705) (lf 67497705))) (node (node (lf 5299825134215644166) (lf 26894727240) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34544646833) (lf 7473266470984750) (lf 34544646833) (lf 34544646833)) (node (lf 100003) (lf 9018625780370446) (lf 100003) (lf 100003)) (lf 199939))) (node (node (node (lf 5509637) (lf 218445) (lf 5509637) (lf 5509637)) (node (lf 14910510607) (lf 27428165686) (lf 14910510607) (lf 14910510607)) (node (lf 62241485) (lf 15420038889544) (lf 62241485) (lf 62241485)) (node (lf 32408718029) (lf 8315628480913444) (lf 32408718029) (lf 32408718029))) (node (node (lf 53548164) (lf 221565) (lf 53548164) (lf 53548164)) (node (lf 8201201173) (lf 7470652178059288) (lf 8201201173) (lf 8201201173)) (node (lf 32939281045) (lf 14523744937002) (lf 32939281045) (lf 32939281045)) (node (lf 34557255377) (lf 12254898578474) (lf 34557255377) (lf 34557255377))) (node (node (lf 81563) (lf 26212366360) (lf 81563) (lf 81563)) (node (lf 16021045) (lf 7259960408300584) (lf 16021045) (lf 16021045)) (node (lf 113245) (lf 9018487536109576) (lf 113245) (lf 113245)) (node (lf 66975467) (lf 9023990731434034) (lf 66975467) (lf 66975467))) (node (node (lf 7661178405) (lf 39872536) (lf 7661178405) (lf 7661178405)) (node (lf 30791801541) (lf 14593515615284) (lf 30791801541) (lf 30791801541)) (node (lf 64346853) (lf 8319473818849294) (lf 64346853) (lf 64346853)) (lf 199957))) (node (node (node (lf 69127) (lf 210263) (lf 69127) (lf 69127)) (node (lf 23533014671) (lf 27430787136) (lf 23533014671) (lf 23533014671)) (node (lf 32132404879) (lf 15346490689544) (lf 32132404879) (lf 32132404879)) (node (lf 6597710796861000750) (lf 6909078220601380) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 14179607584394) (lf 45647406) (lf 14179607584394) (lf 14179607584394)) (node (lf 5552520258781464596) (lf 6767926803721240) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 111255) (lf 14526162438192) (lf 111255) (lf 111255)) (node (lf 9023792654426288) (lf 8597928898754602) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 8140303) (lf 14594747181102) (lf 8140303) (lf 8140303)) (node (lf 50683551) (lf 7894516061208616) (lf 50683551) (lf 50683551)) (node (lf 48671) (lf 7330462296989704) (lf 48671) (lf 48671)) (node (lf 13449243308649566) (lf 8177093236006972) (lf 13449243308649566) (lf 13449243308649566))) (node (node (lf 14107828777) (lf 25005945886) (lf 14107828777) (lf 14107828777)) (node (lf 14112034373) (lf 32244817972) (lf 14112034373) (lf 14112034373)) (node (lf 64868007) (lf 6274932737073172) (lf 64868007) (lf 64868007)) (lf 202023))) (node (node (node (lf 70153) (lf 207203) (lf 70153) (lf 70153)) (node (lf 15183667759) (lf 30118297676) (lf 15183667759) (lf 15183667759)) (node (lf 15192072781) (lf 14522665423892) (lf 15192072781) (lf 15192072781)) (node (lf 8460704723606702) (lf 6204154091426854) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 40184453) (lf 52528712) (lf 40184453) (lf 40184453)) (node (lf 8739122713) (lf 16513108074520) (lf 8739122713) (lf 8739122713)) (node (lf 23368217) (lf 15350799304764) (lf 23368217) (lf 23368217)) (node (lf 13096641922902068) (lf 14317294481456) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 85667) (lf 51181620) (lf 85667) (lf 85667)) (node (lf 17480565742750) (lf 12805191788590) (lf 17480565742750) (lf 17480565742750)) (node (lf 58983) (lf 9020136803563528) (lf 58983) (lf 58983)) (lf 17347428929)) (node (node (lf 8174891678910600) (lf 27692932136) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31329718921) (lf 7261199774810170) (lf 31329718921) (lf 31329718921)) (node (lf 32407669449) (lf 17612083851284) (lf 32407669449) (lf 32407669449)) (lf 219445)))) (node (node (node (node (lf 99973) (lf 222127) (lf 99973) (lf 99973)) (node (lf 28604977) (lf 50364468) (lf 28604977) (lf 28604977)) (node (lf 11687544482993220) (lf 14594331420736) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 61707947) (lf 6626366291203108) (lf 61707947) (lf 61707947))) (node (node (lf 71179) (lf 200053) (lf 71179) (lf 71179)) (node (lf 5516420680164066322) (lf 7047752515075096) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 43603) (lf 16247770109988) (lf 43603) (lf 43603)) (node (lf 17343763025) (lf 8389845784776742) (lf 17343763025) (lf 17343763025))) (node (node (lf 14955017) (lf 11979106311192) (lf 14955017) (lf 14955017)) (node (lf 33738290867) (lf 8950045889560606) (lf 33738290867) (lf 33738290867)) (node (lf 113355) (lf 10188750858248) (lf 113355) (lf 113355)) (node (lf 17625267687640) (lf 9023440707180592) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 23532490375) (lf 28505339988) (lf 23532490375) (lf 23532490375)) (node (lf 38467) (lf 8458841213675566) (lf 38467) (lf 38467)) (node (lf 30724709) (lf 8174475721856014) (lf 30724709) (lf 30724709)) (lf 205711))) (node (node (node (lf 18098693) (lf 216399) (lf 18098693) (lf 18098693)) (node (lf 10633245968059406) (lf 32260022326) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 14919441935) (lf 15420575760460) (lf 14919441935) (lf 14919441935)) (node (lf 32274502860) (lf 12254093272100) (lf 32274502860) (lf 32274502860))) (node (node (lf 9505146765057546) (lf 215423) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 15717393941) (lf 11977603701784) (lf 15717393941) (lf 15717393941)) (node (lf 8600133718083732) (lf 14526160865322) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32408720081) (lf 13491852308522) (lf 32408720081) (lf 32408720081))) (node (node (lf 41760403) (lf 21918971934) (lf 41760403) (lf 41760403)) (node (lf 16794286645) (lf 8948810281147432) (lf 16794286645) (lf 16794286645)) (node (lf 24422989) (lf 7329775102217224) (lf 24422989) (lf 24422989)) (node (lf 17488499299514) (lf 16380497262648) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 6587436553) (lf 26883428376) (lf 6587436553) (lf 6587436553)) (node (lf 8036632260609156) (lf 13769684058164) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342693) (lf 6274108103346196) (lf 64342693) (lf 64342693)) (lf 218393))) (node (node (node (lf 18616839) (lf 210267) (lf 18616839) (lf 18616839)) (node (lf 32123999887) (lf 32262643776) (lf 32123999887) (lf 32123999887)) (node (lf 8389164252632206) (lf 15349711927304) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409245391) (lf 8386821859342372) (lf 32409245391) (lf 32409245391))) (node (node (lf 13380115) (lf 99892) (lf 13380115) (lf 13380115)) (node (lf 15986880039) (lf 7472301445513240) (lf 15986880039) (lf 15986880039)) (node (lf 114375) (lf 16383601597488) (lf 114375) (lf 114375)) (node (lf 32303731) (lf 8319477576945706) (lf 32303731) (lf 32303731))) (node (node (lf 15277104901262) (lf 17478143769646) (lf 15277104901262) (lf 15277104901262)) (node (lf 49114783) (lf 7191378370007080) (lf 49114783) (lf 49114783)) (node (lf 114335) (lf 7330599735944200) (lf 114335) (lf 114335)) (node (lf 67501819) (lf 8319479992864828) (lf 67501819) (lf 67501819))) (node (node (lf 23800925861) (lf 27690310686) (lf 23800925861) (lf 23800925861)) (node (lf 14112033289) (lf 7050093003833398) (lf 14112033289) (lf 14112033289)) (node (lf 15194165801) (lf 9019313780449300) (lf 15194165801) (lf 15194165801)) (lf 197931))) (node (node (node (lf 4758337233296296964) (lf 204137) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 15183667753) (lf 28508203086) (lf 15183667753) (lf 15183667753)) (node (lf 11829658509416520) (lf 16797521733652) (lf 11829658509416520) (lf 11829658509416520)) (node (lf 123505) (lf 12116922753062) (lf 123505) (lf 123505))) (node (node (lf 14430743) (lf 54101582) (lf 14430743) (lf 14430743)) (node (lf 7664325145) (lf 6766965536346142) (lf 7664325145) (lf 7664325145)) (node (lf 56994457) (lf 16246165788732) (lf 56994457) (lf 56994457)) (node (lf 32946899156) (lf 17615841947696) (lf 32946899156) (lf 32946899156))) (node (node (lf 13914661) (lf 15417633194038) (lf 13914661) (lf 13914661)) (node (lf 17070649) (lf 17478134032430) (lf 17070649) (lf 17070649)) (node (lf 124645) (lf 8317823746088968) (lf 124645) (lf 124645)) (lf 17343758913)) (node (node (lf 87595) (lf 44103720) (lf 87595) (lf 87595)) (node (lf 8177644761352328) (lf 7895068232945722) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 63296169) (lf 8597925945964564) (lf 63296169) (lf 63296169)) (lf 214327)))) (node (node (node (node (lf 99975) (lf 204101) (lf 99975) (lf 99975)) (node (lf 6589011495) (lf 55617588) (lf 6589011495) (lf 6589011495)) (node (lf 54893259) (lf 8952249476235328) (lf 54893259) (lf 54893259)) (node (lf 28628557) (lf 8385584908751908) (lf 28628557) (lf 28628557))) (node (node (lf 87691) (lf 199555) (lf 87691) (lf 87691)) (node (lf 16654588003474) (lf 10878110940184) (lf 16654588003474) (lf 16654588003474)) (node (lf 124627) (lf 17622159654948) (lf 124627) (lf 124627)) (node (lf 6633810031209914416) (lf 12117459623978) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 20574709896) (lf 13424765463576) (lf 20574709896) (lf 20574709896)) (node (lf 49108635) (lf 8458426749328414) (lf 49108635) (lf 49108635)) (node (lf 114331) (lf 5992631513925640) (lf 114331) (lf 114331)) (node (lf 34424344792) (lf 14317562916914) (lf 34424344792) (lf 34424344792))) (node (node (lf 31050256007) (lf 30115952736) (lf 31050256007) (lf 31050256007)) (node (lf 100933) (lf 8952247060316206) (lf 100933) (lf 100933)) (node (lf 28625445) (lf 12938336301070) (lf 28625445) (lf 28625445)) (lf 200969))) (node (node (node (lf 43324037) (lf 206161) (lf 43324037) (lf 43324037)) (node (lf 32124526251) (lf 26892341306) (lf 32124526251) (lf 32124526251)) (node (lf 6020685853485730830) (lf 17482429036622) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195756111) (lf 8597240898675748) (lf 15195756111) (lf 15195756111))) (node (node (lf 27829018251) (lf 83523) (lf 27829018251) (lf 27829018251)) (node (lf 7664323093) (lf 7471064494922776) (lf 7664323093) (lf 7664323093)) (node (lf 61011) (lf 16246161070122) (lf 61011) (lf 61011)) (node (lf 32408707761) (lf 16378081341482) (lf 32408707761) (lf 32408707761))) (node (node (lf 49624725) (lf 22591371304) (lf 49624725) (lf 49624725)) (node (lf 50428602) (lf 22581110824) (lf 50428602) (lf 50428602)) (node (lf 59095757) (lf 6204150064894984) (lf 59095757) (lf 59095757)) (node (lf 16807942717) (lf 16248963387448) (lf 16807942717) (lf 16807942717))) (node (node (lf 14103629321) (lf 30104666136) (lf 14103629321) (lf 14103629321)) (node (lf 27041351) (lf 25802342452) (lf 27041351) (lf 27041351)) (node (lf 27577895) (lf 8314801699702804) (lf 27577895) (lf 27577895)) (lf 198949))) (node (node (node (lf 43848327) (lf 213345) (lf 43848327) (lf 43848327)) (node (lf 62742159) (lf 27701320776) (lf 62742159) (lf 62742159)) (node (lf 10892384841) (lf 15972884860936) (lf 10892384841) (lf 10892384841)) (node (lf 34288819919) (lf 9021514951204900) (lf 34288819919) (lf 34288819919))) (node (node (lf 7400970914441363) (lf 48842298) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10915271776422934) (lf 8950045084254232) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 102039) (lf 28366630962) (lf 102039) (lf 102039)) (node (lf 64349875) (lf 9023439901874218) (lf 64349875) (lf 64349875))) (node (node (lf 25461273) (lf 25007256628) (lf 25461273) (lf 25461273)) (node (lf 66942623) (lf 8951009304419368) (lf 66942623) (lf 66942623)) (node (lf 34553049809) (lf 16236078460936) (lf 34553049809) (lf 34553049809)) (node (lf 66973423) (lf 8601229849581628) (lf 66973423) (lf 66973423))) (node (node (lf 31319216807) (lf 41482270) (lf 31319216807) (lf 31319216807)) (node (lf 31327621831) (lf 8950049110786102) (lf 31327621831) (lf 31327621831)) (node (lf 12673603213496360) (lf 8315763772384276) (lf 12673603213496360) (lf 12673603213496360)) (lf 216365))) (node (node (node (lf 27017941639) (lf 197999) (lf 27017941639) (lf 27017941639)) (node (lf 32397157039) (lf 34145369166) (lf 32397157039) (lf 32397157039)) (node (lf 30253883081) (lf 14522669618212) (lf 30253883081) (lf 30253883081)) (node (lf 17343766121) (lf 9019316196368422) (lf 17343766121) (lf 17343766121))) (node (node (lf 40185479) (lf 58769475) (lf 40185479) (lf 40185479)) (node (lf 10981448363298840) (lf 8456227726056478) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 111305) (lf 17617452574268) (lf 111305) (lf 111305)) (node (lf 126707) (lf 8316454725253168) (lf 126707) (lf 126707))) (node (node (lf 30645766818) (lf 17479217511478) (lf 30645766818) (lf 30645766818)) (node (lf 17068593) (lf 7894104549651502) (lf 17068593) (lf 17068593)) (node (lf 124647) (lf 8389841758244872) (lf 124647) (lf 124647)) (lf 34560926433)) (node (node (lf 16105367754402) (lf 25010140206) (lf 16105367754402) (lf 16105367754402)) (node (lf 20748875) (lf 7895069038252096) (lf 20748875) (lf 20748875)) (node (lf 120427) (lf 9023986704902164) (lf 120427) (lf 120427)) (lf 201017))))) (node (node (node (node (node (lf 5639) (lf 217403) (lf 5639) (lf 5639)) (node (lf 16015915) (lf 28499814446) (lf 16015915) (lf 16015915)) (node (lf 61710027) (lf 8458293873776704) (lf 61710027) (lf 61710027)) (node (lf 65919723) (lf 8174203796737060) (lf 65919723) (lf 65919723))) (node (node (lf 27022144137) (lf 211313) (lf 27022144137) (lf 27022144137)) (node (lf 32262677166) (lf 32271032416) (lf 32262677166) (lf 32262677166)) (node (lf 32405562061) (lf 15348377084964) (lf 32405562061) (lf 32405562061)) (node (lf 15195742769) (lf 17614499770406) (lf 15195742769) (lf 15195742769))) (node (node (lf 48053911) (lf 83580) (lf 48053911) (lf 48053911)) (node (lf 11056284680610842) (lf 7049677465744414) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 47643) (lf 16385220598864) (lf 47643) (lf 47643)) (node (lf 66973367) (lf 8317829114798128) (lf 66973367) (lf 66973367))) (node (node (lf 7394316839) (lf 16518897262656) (lf 7394316839) (lf 7394316839)) (node (lf 50690737) (lf 13217525956654) (lf 50690737) (lf 50690737)) (node (lf 120483) (lf 6626088460504078) (lf 120483) (lf 120483)) (lf 34557248193))) (node (node (node (lf 99987) (lf 211277) (lf 99987) (lf 99987)) (node (lf 14911036943) (lf 25012237366) (lf 14911036943) (lf 14911036943)) (node (lf 62235341) (lf 8458294947518536) (lf 62235341) (lf 62235341)) (node (lf 32823885) (lf 6626778608066596) (lf 32823885) (lf 32823885))) (node (node (lf 53302923) (lf 215421) (lf 53302923) (lf 53302923)) (node (lf 7664330261) (lf 7048439709847576) (lf 7664330261) (lf 7664330261)) (node (lf 6128138514200037396) (lf 15349719791654) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32409246385) (lf 8385998030921770) (lf 32409246385) (lf 32409246385))) (node (node (lf 29031213192) (lf 15419375140888) (lf 29031213192) (lf 29031213192)) (node (lf 8740173365) (lf 8953344424468510) (lf 8740173365) (lf 8740173365)) (node (lf 104091) (lf 8174062599686152) (lf 104091) (lf 104091)) (node (lf 33355379) (lf 8597929972496434) (lf 33355379) (lf 33355379))) (node (node (lf 8104935922943110) (lf 21246262296) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 28642218693) (lf 15417615608884) (lf 28642218693) (lf 28642218693)) (node (lf 64344805) (lf 8316450161850382) (lf 64344805) (lf 64344805)) (lf 200975))) (node (node (node (lf 43330181) (lf 217429) (lf 43330181) (lf 43330181)) (node (lf 62743215) (lf 48822330) (lf 62743215) (lf 62743215)) (node (lf 28105870991) (lf 8953353282838624) (lf 28105870991) (lf 28105870991)) (node (lf 14925209135) (lf 16239836557348) (lf 14925209135) (lf 14925209135))) (node (node (lf 11978432910470) (lf 41453086) (lf 11978432910470) (lf 11978432910470)) (node (lf 15719492117) (lf 13764315342872) (lf 15719492117) (lf 15719492117)) (node (lf 114393) (lf 29976719408) (lf 114393) (lf 114393)) (node (lf 9023792654438608) (lf 8175716430542890) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 113341) (lf 13217536180270) (lf 113341) (lf 113341)) (node (lf 50687663) (lf 7894103744345128) (lf 50687663) (lf 50687663)) (node (lf 49759) (lf 8315212405953544) (lf 49759) (lf 49759)) (node (lf 6849983638762731580) (lf 8317006091683900) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 14107824677) (lf 23395327006) (lf 14107824677) (lf 14107824677)) (node (lf 54365831) (lf 16522768597044) (lf 54365831) (lf 54365831)) (node (lf 61197991) (lf 6626364143719444) (lf 61197991) (lf 61197991)) (lf 208165))) (node (node (node (lf 43855495) (lf 197987) (lf 43855495) (lf 43855495)) (node (lf 29647407) (lf 34143796296) (lf 29647407) (lf 29647407)) (node (lf 15192072783) (lf 16247764342798) (lf 15192072783) (lf 15192072783)) (node (lf 34288279215) (lf 9023439096567844) (lf 34288279215) (lf 34288279215))) (node (node (lf 9716666118187524) (lf 50366016) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 7664855593) (lf 8459662894612504) (lf 7664855593) (lf 7664855593)) (node (lf 23374361) (lf 32804497464) (lf 23374361) (lf 23374361)) (node (lf 15733664309) (lf 7330605104653360) (lf 15733664309) (lf 15733664309))) (node (node (lf 22051) (lf 30107549748) (lf 22051) (lf 22051)) (node (lf 13219151830174) (lf 8953345766645800) (lf 13219151830174) (lf 13219151830174)) (node (lf 17622443339984) (lf 8175711867140104) (lf 17622443339984) (lf 17622443339984)) (node (lf 17347443265) (lf 9023445002147920) (lf 17347443265) (lf 17347443265))) (node (node (lf 31319216777) (lf 25008567336) (lf 31319216777) (lf 31319216777)) (node (lf 31325522569) (lf 15417622970422) (lf 31325522569) (lf 31325522569)) (node (lf 61198025) (lf 14313536385044) (lf 61198025) (lf 61198025)) (lf 197939)))) (node (node (node (node (lf 71301) (lf 213313) (lf 71301) (lf 71301)) (node (lf 28604971) (lf 34136980526) (lf 28604971) (lf 28604971)) (node (lf 105037) (lf 8951012525644864) (lf 105037) (lf 105037)) (node (lf 62772939) (lf 6204153822991396) (lf 62772939) (lf 62772939))) (node (node (lf 7048439726935172) (lf 218023) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 7933291059) (lf 34154282096) (lf 7933291059) (lf 7933291059)) (node (lf 16522794081484) (lf 15349719267364) (lf 16522794081484) (lf 16522794081484)) (node (lf 17343765073) (lf 8316453383075878) (lf 17343765073) (lf 17343765073))) (node (node (lf 6564361) (lf 66649155) (lf 6564361) (lf 6564361)) (node (lf 49641115) (lf 7472302250819614) (lf 49641115) (lf 49641115)) (node (lf 63003) (lf 9776433994760) (lf 63003) (lf 63003)) (node (lf 67496681) (lf 9023165829271600) (lf 67496681) (lf 67496681))) (node (node (lf 5299825683971458054) (lf 15420594372684) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34410428592) (lf 7895478939196462) (lf 34410428592) (lf 34410428592)) (node (lf 8530729332999330) (lf 6204150870201358) (lf 8530729332999330) (lf 8530729332999330)) (lf 201607))) (node (node (node (lf 9703941) (lf 210255) (lf 9703941) (lf 9703941)) (node (lf 14910508559) (lf 27696602166) (lf 14910508559) (lf 14910508559)) (node (lf 8318658068976836) (lf 8952250549977160) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16524545476812) (lf 8385997225615396) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 73231) (lf 210303) (lf 73231) (lf 73231)) (node (lf 15719492147) (lf 7892864646271000) (lf 15719492147) (lf 15719492147)) (node (lf 8600134121530564) (lf 28364533802) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557255345) (lf 6626916852327466) (lf 34557255345) (lf 34557255345))) (node (node (lf 79507) (lf 17480959458328) (lf 79507) (lf 79507)) (node (lf 16793237045) (lf 7893279110618152) (lf 16793237045) (lf 16793237045)) (node (lf 25475669) (lf 6203875186985992) (lf 25475669) (lf 25475669)) (node (lf 66975419) (lf 14318905096248) (lf 66975419) (lf 66975419))) (node (node (lf 5513169417) (lf 24467500056) (lf 5513169417) (lf 5513169417)) (node (lf 28642216581) (lf 15418152481844) (lf 28642216581) (lf 28642216581)) (node (lf 62245573) (lf 8390117441460238) (lf 62245573) (lf 62245573)) (lf 205077))) (node (node (node (lf 3936775) (lf 213335) (lf 3936775) (lf 3936775)) (node (lf 32123999911) (lf 27699223616) (lf 32123999911) (lf 32123999911)) (node (lf 32132402831) (lf 14522662278152) (lf 32132402831) (lf 32132402831)) (node (lf 6597218146260130862) (lf 7331290688813092) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 14179607584390) (lf 51207214) (lf 14179607584390) (lf 14179607584390)) (node (lf 93751) (lf 7893826718952472) (lf 93751) (lf 93751)) (node (lf 108231) (lf 15972895346736) (lf 108231) (lf 108231)) (node (lf 9023792653377712) (lf 9020141366966314) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 10069194215795726) (lf 15416559452206) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 66945711) (lf 8457466018824232) (lf 66945711) (lf 66945711)) (node (lf 115423) (lf 8174887233413128) (lf 115423) (lf 115423)) (node (lf 13449243308645470) (lf 8317830725410876) (lf 13449243308645470) (lf 13449243308645470))) (node (node (lf 14105727497) (lf 25811255326) (lf 14105727497) (lf 14105727497)) (node (lf 14114132549) (lf 17486992433204) (lf 14114132549) (lf 14114132549)) (node (lf 60657319) (lf 12114506833940) (lf 60657319) (lf 60657319)) (lf 207143))) (node (node (node (lf 9808654857) (lf 199017) (lf 9808654857) (lf 9808654857)) (node (lf 17064489) (lf 32265789516) (lf 17064489) (lf 17064489)) (node (lf 15192072777) (lf 14523470733332) (lf 15192072777) (lf 15192072777)) (node (lf 8953355324464302) (lf 6626366559638566) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 55915157) (lf 53516355) (lf 55915157) (lf 55915157)) (node (lf 7664849433) (lf 8953343619162136) (lf 7664849433) (lf 7664849433)) (node (lf 59093717) (lf 15352409923644) (lf 59093717) (lf 59093717)) (node (lf 13097123361892404) (lf 15966568214576) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 87715) (lf 34134096948) (lf 87715) (lf 87715)) (node (lf 17480564694174) (lf 14042147088430) (lf 17480564694174) (lf 17480564694174)) (node (lf 6381115388755739682) (lf 7331836686534664) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 17346912865)) (node (node (lf 15965644998792) (lf 28498241576) (lf 15965644998792) (lf 15965644998792)) (node (lf 8177645701663940) (lf 8457468434743354) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61197001) (lf 6909076073117716) (lf 61197001) (lf 61197001)) (lf 220469)))) (node (node (node (node (lf 71303) (lf 198981) (lf 71303) (lf 71303)) (node (lf 28604965) (lf 52465716) (lf 28604965) (lf 28604965)) (node (lf 11688643994620996) (lf 8951424842508352) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 8812479994762410) (lf 7330053738222628) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 11279883) (lf 205173) (lf 11279883) (lf 11279883)) (node (lf 32664022707) (lf 7469964983286808) (lf 32664022707) (lf 32664022707)) (node (lf 42563) (lf 16795915315236) (lf 42563) (lf 42563)) (node (lf 17343762993) (lf 8390120662685734) (lf 17343762993) (lf 17343762993))) (node (node (lf 5047131659050690568) (lf 13423691717656) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 33738290859) (lf 7472852006637598) (lf 33738290859) (lf 33738290859)) (node (lf 128733) (lf 6624850704607240) (lf 128733) (lf 128733)) (node (lf 34424350952) (lf 9023578146135088) (lf 34424350952) (lf 34424350952))) (node (node (lf 31050257063) (lf 16522781974624) (lf 31050257063) (lf 31050257063)) (node (lf 101059) (lf 8951422426589230) (lf 101059) (lf 101059)) (node (lf 27576901) (lf 8315213211259918) (lf 27576901) (lf 27576901)) (lf 207763))) (node (node (node (lf 18106885) (lf 221519) (lf 18106885) (lf 18106885)) (node (lf 23802500775) (lf 47773750) (lf 23802500775) (lf 23802500775)) (node (lf 6020685853485732934) (lf 8952251086848076) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31871060172) (lf 6626916047021092) (lf 31871060172) (lf 31871060172))) (node (node (lf 9505146765057542) (lf 217471) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 8202250789) (lf 6415533324393496) (lf 8202250789) (lf 8202250789)) (node (lf 45639) (lf 14527771484202) (lf 45639) (lf 45639)) (node (lf 32408720049) (lf 14316489175082) (lf 32408720049) (lf 32408720049))) (node (node (lf 41760395) (lf 22591334440) (lf 41760395) (lf 41760395)) (node (lf 32801341) (lf 12529507526696) (lf 32801341) (lf 32801341)) (node (lf 32815701) (lf 8174200038640648) (lf 32815701) (lf 32815701)) (node (lf 17346914925) (lf 16792815695928) (lf 17346914925) (lf 17346914925))) (node (node (lf 14105727527) (lf 27420301336) (lf 14105727527) (lf 14105727527)) (node (lf 8036632797480068) (lf 14044563013684) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60132005) (lf 11289873106964) (lf 60132005) (lf 60132005)) (lf 210207))) (node (node (node (lf 10231303) (lf 212315) (lf 10231303) (lf 10231303)) (node (lf 45960847) (lf 50395200) (lf 45960847) (lf 45960847)) (node (lf 8389164252630158) (lf 14311926571016) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32409245359) (lf 8597928093448228) (lf 32409245359) (lf 32409245359))) (node (node (lf 39660179) (lf 47793718) (lf 39660179) (lf 39660179)) (node (lf 10911011033336854) (lf 7894513913724952) (lf 10911011033336854) (lf 10911011033336854)) (node (lf 126687) (lf 16795918460976) (lf 126687) (lf 126687)) (node (lf 30729779) (lf 9023165023965226) (lf 30729779) (lf 30729779))) (node (node (lf 17055257) (lf 17480965225518) (lf 17055257) (lf 17055257)) (node (lf 66942647) (lf 7895340694935592) (lf 66942647) (lf 66942647)) (node (lf 115297) (lf 12937530994696) (lf 115297) (lf 115297)) (node (lf 67501815) (lf 8389848737566780) (lf 67501815) (lf 67501815))) (node (node (lf 22726658697) (lf 28495620126) (lf 22726658697) (lf 22726658697)) (node (lf 14114132489) (lf 7190830493237302) (lf 14114132489) (lf 14114132489)) (node (lf 12674084653025352) (lf 12251945788436) (lf 12674084653025352) (lf 12674084653025352)) (lf 199979))) (node (node (node (lf 9293627408781830) (lf 207209) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 10703754299202600) (lf 30118821966) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 28105874121) (lf 17620544847892) (lf 28105874121) (lf 28105874121)) (node (lf 15195757161) (lf 6626778876502054) (lf 15195757161) (lf 15195757161))) (node (node (lf 14433815) (lf 55658068) (lf 14433815) (lf 14433815)) (node (lf 8739115545) (lf 7259546749259806) (lf 8739115545) (lf 8739115545)) (node (lf 59093705) (lf 16247776401468) (lf 59093705) (lf 59093705)) (node (lf 126583) (lf 6909079831214128) (lf 126583) (lf 126583))) (node (node (lf 26503717) (lf 15419383005238) (lf 26503717) (lf 26503717)) (node (lf 17331157561) (lf 6767929756511278) (lf 17331157561) (lf 17331157561)) (node (lf 117443) (lf 8388192490790920) (lf 117443) (lf 117443)) (lf 67501809)) (node (node (lf 15490603) (lf 34135407656) (lf 15490603) (lf 15490603)) (node (lf 8177645701663880) (lf 8459667458015290) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32407655081) (lf 9020138414176276) (lf 32407655081) (lf 32407655081)) (lf 217399)))) (node (node (node (node (lf 75403) (lf 206149) (lf 75403) (lf 75403)) (node (lf 6589011471) (lf 58769460) (lf 6589011471) (lf 6589011471)) (node (lf 53843653) (lf 16518476783680) (lf 53843653) (lf 53843653)) (node (lf 16806894157) (lf 8596691142857764) (lf 16806894157) (lf 16806894157))) (node (node (lf 104075) (lf 201607) (lf 104075) (lf 104075)) (node (lf 16655124874386) (lf 6133646028722200) (lf 16655124874386) (lf 16655124874386)) (node (lf 108179) (lf 14522670142502) (lf 108179) (lf 108179)) (node (lf 6633810030940430384) (lf 6626779413372970) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 14863981684872) (lf 12803740038168) (lf 14863981684872) (lf 14863981684872)) (node (lf 65894059) (lf 8951007962242078) (lf 65894059) (lf 65894059)) (node (lf 108235) (lf 6203737748031496) (lf 108235) (lf 108235)) (node (lf 34423820504) (lf 16241715605554) (lf 34423820504) (lf 34423820504))) (node (node (lf 6415535501558918) (lf 17484863044704) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 11428729413) (lf 16516060864558) (lf 11428729413) (lf 11428729413)) (node (lf 30722629) (lf 16236883767310) (lf 30722629) (lf 30722629)) (lf 201993))) (node (node (node (lf 51712645) (lf 209233) (lf 51712645) (lf 51712645)) (node (lf 46489255) (lf 27697650746) (lf 46489255) (lf 46489255)) (node (lf 6020685853350202382) (lf 15421649502292) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 15195756079) (lf 9019453366887460) (lf 15195756079) (lf 15195756079))) (node (node (lf 23529856647) (lf 42807320) (lf 23529856647) (lf 23529856647)) (node (lf 15718443557) (lf 7893276963134488) (lf 15718443557) (lf 15718443557)) (node (lf 60999) (lf 16247771682858) (lf 60999) (lf 60999)) (node (lf 34557252305) (lf 16790399774762) (lf 34557252305) (lf 34557252305))) (node (node (lf 96923) (lf 17477338463272) (lf 96923) (lf 96923)) (node (lf 50689719) (lf 17477328726056) (lf 50689719) (lf 50689719)) (node (lf 115421) (lf 11700579357704) (lf 115421) (lf 115421)) (node (lf 6849983639570143324) (lf 16386939738168) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 7663276581) (lf 32252157976) (lf 7663276581) (lf 7663276581)) (node (lf 54366919) (lf 17480549957684) (lf 54366919) (lf 54366919)) (node (lf 29150759) (lf 8596276678510612) (lf 29150759) (lf 29150759)) (lf 199973))) (node (node (node (lf 52236935) (lf 217441) (lf 52236935) (lf 52236935)) (node (lf 8385998717799566) (lf 28506630216) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 13040393805) (lf 15346492262414) (lf 13040393805) (lf 13040393805)) (node (lf 34288819887) (lf 8319476771639332) (lf 34288819887) (lf 34288819887))) (node (node (lf 76309) (lf 48793146) (lf 76309) (lf 76309)) (node (lf 48064167) (lf 7895063669542936) (lf 48064167) (lf 48064167)) (node (lf 126615) (lf 16795918985266) (lf 126615) (lf 126615)) (node (lf 65922739) (lf 9023577340828714) (lf 65922739) (lf 65922739))) (node (node (lf 38679886872) (lf 26221245492) (lf 38679886872) (lf 38679886872)) (node (lf 48062111) (lf 8459665042096168) (lf 48062111) (lf 48062111)) (node (lf 9022690991124688) (lf 16373517938696) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 9024756340350174) (lf 9023442317793340) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 31317118601) (lf 34132786206) (lf 31317118601) (lf 31317118601)) (node (lf 28104298121) (lf 7895067696074806) (lf 28104298121) (lf 28104298121)) (node (lf 12674084653010984) (lf 8597238751192084) (lf 12674084653010984) (lf 12674084653010984)) (lf 210223))) (node (node (node (lf 27022135943) (lf 201071) (lf 27022135943) (lf 27022135943)) (node (lf 32397157033) (lf 30120394836) (lf 32397157033) (lf 32397157033)) (node (lf 32401366729) (lf 15347303339044) (lf 32401366729) (lf 32401366729)) (node (lf 15195755089) (lf 12254361707558) (lf 15195755089) (lf 15195755089))) (node (node (lf 48050839) (lf 58820192) (lf 48050839) (lf 48050839)) (node (lf 95803) (lf 11978427882526) (lf 95803) (lf 95803)) (node (lf 56988313) (lf 17620555333692) (lf 56988313) (lf 56988313)) (node (lf 130807) (lf 8386823469955120) (lf 130807) (lf 130807))) (node (node (lf 15690632610948) (lf 25007290426) (lf 15690632610948) (lf 15690632610948)) (node (lf 17331155505) (lf 8457054507267118) (lf 17331155505) (lf 17331155505)) (node (lf 118467) (lf 5992632319232014) (lf 118467) (lf 118467)) (lf 34560926401)) (node (node (lf 16103756350602) (lf 25815449646) (lf 16103756350602) (lf 16103756350602)) (node (lf 28089931) (lf 8458018995867712) (lf 28089931) (lf 28089931)) (node (lf 29153899) (lf 5992772710976548) (lf 29153899) (lf 29153899)) (lf 205113))))) (node (node (node (node (node (lf 9735) (lf 220475) (lf 9735) (lf 9735)) (node (lf 28598827) (lf 30110433326) (lf 28598827) (lf 28598827)) (node (lf 54367883) (lf 14044575602752) (lf 54367883) (lf 54367883)) (node (lf 62248651) (lf 8314941286140964) (lf 62248651) (lf 62248651))) (node (node (lf 11565309168772) (lf 213361) (lf 11565309168772) (lf 11565309168772)) (node (lf 16518490709160) (lf 58783840) (lf 16518490709160) (lf 16518490709160)) (node (lf 32405562057) (lf 28362960932) (lf 32405562057) (lf 32405562057)) (node (lf 17343765097) (lf 6909078489036838) (lf 17343765097) (lf 17343765097))) (node (node (lf 48049799) (lf 63555) (lf 48049799) (lf 48049799)) (node (lf 11056284680606746) (lf 7050089782607902) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 42571) (lf 16799283079276) (lf 42571) (lf 42571)) (node (lf 67497717) (lf 8599304093605936) (lf 67497717) (lf 67497717))) (node (node (lf 5298136284355380230) (lf 25812596800) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 67470013) (lf 8950048037044270) (lf 67470013) (lf 67470013)) (node (lf 124611) (lf 7329775907523598) (lf 124611) (lf 124611)) (lf 17695059853504))) (node (node (node (lf 6836920372497540) (lf 212301) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6319525391) (lf 25817546806) (lf 6319525391) (lf 6319525391)) (node (lf 58038981) (lf 14045649344584) (lf 58038981) (lf 58038981)) (node (lf 6561611630829422668) (lf 7330466055086116) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 105099) (lf 217469) (lf 105099) (lf 105099)) (node (lf 15718443571) (lf 7189177199251480) (lf 15718443571) (lf 15718443571)) (node (lf 6128983214411523092) (lf 14523476500522) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409244369) (lf 8597104265027626) (lf 32409244369) (lf 32409244369))) (node (node (lf 79387) (lf 16518886776856) (lf 79387) (lf 79387)) (node (lf 17070651) (lf 6415535471877160) (lf 17070651) (lf 17070651)) (node (lf 128667) (lf 8314800089090056) (lf 128667) (lf 128667)) (node (lf 33355323) (lf 9020142440708146) (lf 33355323) (lf 33355323))) (node (node (lf 86569) (lf 22588444696) (lf 86569) (lf 86569)) (node (lf 30791799493) (lf 24460160052) (lf 30791799493) (lf 30791799493)) (node (lf 61196997) (lf 8386818906552334) (lf 61196997) (lf 61196997)) (lf 203023))) (node (node (node (lf 51718789) (lf 218453) (lf 51718789) (lf 51718789)) (node (lf 32124526223) (lf 34140126266) (lf 32124526223) (lf 32124526223)) (node (lf 32132931215) (lf 17484844955744) (lf 32132931215) (lf 32132931215)) (node (lf 17074789935) (lf 16789594468388) (lf 17074789935) (lf 17074789935))) (node (node (lf 14177456166022) (lf 51199006) (lf 14177456166022) (lf 14177456166022)) (node (lf 15717386773) (lf 14588952209432) (lf 15717386773) (lf 15717386773)) (node (lf 111303) (lf 14525088692272) (lf 111303) (lf 111303)) (node (lf 9023792654438576) (lf 8316453919946794) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 29577262228) (lf 13217511014446) (lf 29577262228) (lf 29577262228)) (node (lf 50687647) (lf 8949634914874408) (lf 50687647) (lf 50687647)) (node (lf 48719) (lf 12112896221192) (lf 48719) (lf 48719)) (node (lf 130687) (lf 8387374836385852) (lf 130687) (lf 130687))) (node (node (lf 14103628297) (lf 41445406) (lf 14103628297) (lf 14103628297)) (node (lf 8106588688450694) (lf 30097326132) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62770887) (lf 8315214016566292) (lf 62770887) (lf 62770887)) (lf 197927))) (node (node (node (lf 52252295) (lf 200035) (lf 52252295) (lf 52252295)) (node (lf 8737021481) (lf 27702369356) (lf 8737021481) (lf 8737021481)) (node (lf 13040392777) (lf 14521860114452) (lf 13040392777) (lf 13040392777)) (node (lf 8953355324476622) (lf 9023576535522340) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 40184467) (lf 51216448) (lf 40184467) (lf 40184467)) (node (lf 7664855577) (lf 15413596438552) (lf 7664855577) (lf 7664855577)) (node (lf 25473609) (lf 32807643192) (lf 25473609) (lf 25473609)) (node (lf 16807938645) (lf 8315767530480688) (lf 16807938645) (lf 16807938645))) (node (node (lf 26147) (lf 30115938356) (lf 26147) (lf 26147)) (node (lf 17480565746862) (lf 17477328762920) (lf 17480565746862) (lf 17480565746862)) (node (lf 52837) (lf 8316449356544008) (lf 52837) (lf 52837)) (node (lf 17347437153) (lf 9023998516062316) (lf 17347437153) (lf 17347437153))) (node (node (lf 12117354301576) (lf 25813876776) (lf 12117354301576) (lf 12117354301576)) (node (lf 31329723081) (lf 8952248134058038) (lf 31329723081) (lf 31329723081)) (node (lf 61197993) (lf 16237689073684) (lf 61197993) (lf 61197993)) (lf 211253)))) (node (node (node (node (lf 75397) (lf 219457) (lf 75397) (lf 75397)) (node (lf 16015909) (lf 47737908) (lf 16015909) (lf 16015909)) (node (lf 14651005509) (lf 7895893671979072) (lf 14651005509) (lf 14651005509)) (node (lf 62772907) (lf 6274522567693348) (lf 62772907) (lf 62772907))) (node (node (lf 13766483841670) (lf 212339) (lf 13766483841670) (lf 13766483841670)) (node (lf 15450533427) (lf 66649212) (lf 15450533427) (lf 15450533427)) (node (lf 16522794081480) (lf 15972892200996) (lf 16522794081480) (lf 16522794081480)) (node (lf 17343765041) (lf 8386822127777830) (lf 17343765041) (lf 17343765041))) (node (node (lf 14955029) (lf 66684542) (lf 14955029) (lf 14955029)) (node (lf 65895099) (lf 8457464676646942) (lf 65895099) (lf 65895099)) (node (lf 6237280849675981850) (lf 6624438387743752) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 64344793) (lf 8390122004863024) (lf 64344793) (lf 64344793))) (node (node (lf 5299825684776764422) (lf 15420862808142) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 35395) (lf 14179598638126) (lf 35395) (lf 35395)) (node (lf 117349) (lf 11701384664078) (lf 117349) (lf 117349)) (lf 201987))) (node (node (node (lf 18092549) (lf 213327) (lf 18092549) (lf 18092549)) (node (lf 10628985224973326) (lf 28501911606) (lf 10628985224973326) (lf 10628985224973326)) (node (lf 106063) (lf 17481623730248) (lf 106063) (lf 106063)) (node (lf 32274502884) (lf 8597103459721252) (lf 32274502884) (lf 32274502884))) (node (node (lf 10615537167) (lf 211867) (lf 10615537167) (lf 10615537167)) (node (lf 7126927893) (lf 11565305712664) (lf 7126927893) (lf 7126927893)) (node (lf 7755433910044820) (lf 14525087119402) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32409232049) (lf 8315766725174314) (lf 32409232049) (lf 32409232049))) (node (node (lf 79499) (lf 26213902366) (lf 79499) (lf 79499)) (node (lf 32799291) (lf 8456229068233768) (lf 32799291) (lf 32799291)) (node (lf 25475661) (lf 11425701448712) (lf 25475661) (lf 25475661)) (node (lf 65922747) (lf 15968178829368) (lf 65922747) (lf 65922747))) (node (node (lf 14103629349) (lf 25004373016) (lf 14103629349) (lf 14103629349)) (node (lf 7473132551373956) (lf 24997033012) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245541) (lf 5992633124538388) (lf 62245541) (lf 62245541)) (lf 206101))) (node (node (node (lf 6033927) (lf 214359) (lf 6033927) (lf 6033927)) (node (lf 45962895) (lf 28504533056) (lf 45962895) (lf 45962895)) (node (lf 8389164252632262) (lf 15348101308424) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6597710727469374510) (lf 8175715625236516) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 7259959083209862) (lf 83508) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 7664854567) (lf 7894101596861464) (lf 7664854567) (lf 7664854567)) (node (lf 126675) (lf 16246162642992) (lf 126675) (lf 126675)) (node (lf 9023792384942256) (lf 9020691122784298) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 41760399) (lf 23396677678) (lf 41760399) (lf 41760399)) (node (lf 66945695) (lf 13216720650280) (lf 66945695) (lf 66945695)) (node (lf 114383) (lf 8315624722817032) (lf 114383) (lf 114383)) (node (lf 13449243307596894) (lf 8388199470112828) (lf 13449243307596894) (lf 13449243307596894))) (node (node (lf 14107824649) (lf 26885001246) (lf 14107824649) (lf 14107824649)) (node (lf 10890807817) (lf 34124396596) (lf 10890807817) (lf 10890807817)) (node (lf 8671741968485542) (lf 6626776460582932) (lf 8671741968485542) (lf 8671741968485542)) (lf 208167))) (node (node (node (lf 9291426234108932) (lf 201065) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 29647401) (lf 53540940) (lf 29647401) (lf 29647401)) (node (lf 6056785156821784648) (lf 29969379348) (lf 6056785156821784648) (lf 6056785156821784648)) (node (lf 8953355323415726) (lf 8315216432485414) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 55913093) (lf 53577292) (lf 55913093) (lf 55913093)) (node (lf 8739121705) (lf 17475181279256) (lf 8739121705) (lf 8739121705)) (node (lf 56994505) (lf 15971287879740) (lf 56994505) (lf 56994505)) (node (lf 64349909) (lf 16241447170096) (lf 64349909) (lf 64349909))) (node (node (lf 91811) (lf 34142485556) (lf 91811) (lf 91811)) (node (lf 17479759387806) (lf 15416541866030) (lf 17479759387806) (lf 17479759387806)) (node (lf 118501) (lf 8387367857063944) (lf 118501) (lf 118501)) (lf 17346912833)) (node (node (lf 15966585310344) (lf 30108860456) (lf 15966585310344) (lf 15966585310344)) (node (lf 7614145052117128) (lf 13219136569402) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61196969) (lf 7331288541329428) (lf 61196969) (lf 61196969)) (lf 210231)))) (node (node (node (node (lf 75399) (lf 200005) (lf 75399) (lf 75399)) (node (lf 20630354288682) (lf 53516340) (lf 20630354288682) (lf 20630354288682)) (node (lf 11688645606021706) (lf 8459668263321664) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 121453) (lf 8174478674646052) (lf 121453) (lf 121453))) (node (node (lf 73355) (lf 203659) (lf 73355) (lf 73355)) (node (lf 12806297306258) (lf 7892177451498520) (lf 12806297306258) (lf 12806297306258)) (node (lf 109267) (lf 16797525927972) (lf 109267) (lf 109267)) (node (lf 15194169905) (lf 9023439365003302) (lf 15194169905) (lf 15194169905))) (node (node (lf 20574972553) (lf 21917362200) (lf 20574972553) (lf 20574972553)) (node (lf 49112747) (lf 13765134290974) (lf 49112747) (lf 49112747)) (node (lf 113307) (lf 7328538151626760) (lf 113307) (lf 113307)) (node (lf 34424350936) (lf 9023990462998576) (lf 34424350936) (lf 34424350936))) (node (node (lf 31052354215) (lf 16522790363232) (lf 31052354215) (lf 31052354215)) (node (lf 102083) (lf 8459665847402542) (lf 102083) (lf 102083)) (node (lf 27576869) (lf 6626775655276558) (lf 27576869) (lf 27576869)) (lf 215971))) (node (node (node (lf 70277) (lf 201041) (lf 70277) (lf 70277)) (node (lf 46489259) (lf 34139077686) (lf 46489259) (lf 46489259)) (node (lf 6020121941324106766) (lf 16520087396428) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32274499788) (lf 7330603494040612) (lf 32274499788) (lf 32274499788))) (node (node (lf 23529856651) (lf 219519) (lf 23529856651) (lf 23529856651)) (node (lf 8202250773) (lf 6767377047903256) (lf 8202250773) (lf 8202250773)) (node (lf 61017) (lf 15352405205034) (lf 61017) (lf 61017)) (node (lf 34557254353) (lf 15965762908202) (lf 34557254353) (lf 34557254353))) (node (node (lf 49102491) (lf 12529536101416) (lf 49102491) (lf 49102491)) (node (lf 32799285) (lf 12804386482216) (lf 32799285) (lf 32799285)) (node (lf 32815693) (lf 8314937528044552) (lf 32815693) (lf 32815693)) (node (lf 17346914877) (lf 17617452562488) (lf 17346914877) (lf 17346914877))) (node (node (lf 7661178377) (lf 27688737816) (lf 7661178377) (lf 7661178377)) (node (lf 101959) (lf 14594320924724) (lf 101959) (lf 101959)) (node (lf 8601235784829092) (lf 6625951826855956) (lf 8601235784829092) (lf 8601235784829092)) (lf 218399))) (node (node (node (lf 37556871) (lf 207763) (lf 37556871) (lf 37556871)) (node (lf 62742183) (lf 34141699136) (lf 62742183) (lf 62742183)) (node (lf 8389164117101710) (lf 14527762571272) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32409243343) (lf 9020140561659940) (lf 32409243343) (lf 32409243343))) (node (node (lf 47000211) (lf 47744566) (lf 47000211) (lf 47000211)) (node (lf 10915271776429094) (lf 8457463871340568) (lf 10915271776429094) (lf 10915271776429094)) (node (lf 114327) (lf 17620552187952) (lf 114327) (lf 114327)) (node (lf 6669628066400871474) (lf 8390121199556650) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 25443865) (lf 24470383668) (lf 25443865) (lf 25443865)) (node (lf 49110687) (lf 8458428091505704) (lf 49110687) (lf 49110687)) (node (lf 33866321) (lf 14311925772296) (lf 33866321) (lf 33866321)) (node (lf 67501807) (lf 9023167439884348) (lf 67501807) (lf 67501807))) (node (node (lf 31317118629) (lf 30106239006) (lf 31317118629) (lf 31317118629)) (node (lf 5912387943877872708) (lf 7261199237939254) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12674084653025320) (lf 6626913899537428) (lf 12674084653025320) (lf 12674084653025320)) (lf 208171))) (node (node (node (lf 9293627408781828) (lf 209257) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 25950510761) (lf 32266313806) (lf 25950510761) (lf 25950510761)) (node (lf 30253883085) (lf 17622155460628) (lf 30253883085) (lf 30253883085)) (node (lf 17343766125) (lf 8174891259944998) (lf 17343766125) (lf 17343766125))) (node (node (lf 40185491) (lf 55674452) (lf 40185491) (lf 40185491)) (node (lf 5622748059043647512) (lf 8455815409192990) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 115417) (lf 16383604743228) (lf 115417) (lf 115417)) (node (lf 33353331) (lf 7331292299425840) (lf 33353331) (lf 33353331))) (node (node (lf 5263726380768838660) (lf 24470419510) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17070641) (lf 7893829671742510) (lf 17070641) (lf 17070641)) (node (lf 117411) (lf 8599298724896776) (lf 117411) (lf 117411)) (lf 67501793)) (node (node (lf 5372024291182003210) (lf 45639726) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8177645701662856) (lf 8952248670928954) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61182633) (lf 9020688169994260) (lf 61182633) (lf 61182633)) (lf 220471)))) (node (node (node (node (lf 83595) (lf 209221) (lf 83595) (lf 83595)) (node (lf 14911036971) (lf 62971956) (lf 14911036971) (lf 14911036971)) (node (lf 62233291) (lf 8953348987871296) (lf 62233291) (lf 62233291)) (node (lf 32825965) (lf 9018903611069476) (lf 32825965) (lf 32825965))) (node (node (lf 40705675) (lf 211325) (lf 40705675) (lf 40705675)) (node (lf 8527424342803602) (lf 11565286838296) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 109141) (lf 15348109172774) (lf 109141) (lf 109141)) (node (lf 32409246441) (lf 7330466860392490) (lf 32409246441) (lf 32409246441))) (node (node (lf 29031214228) (lf 13770107686936) (lf 29031214228) (lf 29031214228)) (node (lf 25145726619) (lf 7895889108576286) (lf 25145726619) (lf 25145726619)) (node (lf 128723) (lf 11288262494216) (lf 128723) (lf 128723)) (node (lf 128635) (lf 16791473516594) (lf 128635) (lf 128635))) (node (node (lf 8104935923207842) (lf 32255047792) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 5840188786643076100) (lf 8953346571952174) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30722597) (lf 6909075267811342) (lf 30722597) (lf 30722597)) (lf 206089))) (node (node (node (lf 76421) (lf 211285) (lf 76421) (lf 76421)) (node (lf 23802498703) (lf 28502960186) (lf 23802498703) (lf 23802498703)) (node (lf 28105873095) (lf 8952252160589908) (lf 28105873095) (lf 28105873095)) (node (lf 17075330639) (lf 12941289091108) (lf 17075330639) (lf 17075330639))) (node (node (lf 27824823943) (lf 39880216) (lf 27824823943) (lf 27824823943)) (node (lf 15718443541) (lf 8456226920750104) (lf 15718443541) (lf 15718443541)) (node (lf 60951) (lf 16383600024618) (lf 60951) (lf 60951)) (node (lf 34557252273) (lf 17615036641322) (lf 34557252273) (lf 34557252273))) (node (node (lf 96917) (lf 23396640814) (lf 96917) (lf 96917)) (node (lf 50689711) (lf 6767928951204904) (lf 50689711) (lf 50689711)) (node (lf 58043085) (lf 6626362533106696) (lf 58043085) (lf 58043085)) (node (lf 6849983639570143292) (lf 16799258171448) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 6587435529) (lf 39909400) (lf 6587435529) (lf 6587435529)) (node (lf 60658375) (lf 17481623703604) (lf 60658375) (lf 60658375)) (node (lf 62771943) (lf 9018489146722324) (lf 62771943) (lf 62771943)) (lf 202021))) (node (node (node (lf 39657095) (lf 218465) (lf 39657095) (lf 39657095)) (node (lf 90673) (lf 30117249096) (lf 90673) (lf 90673)) (node (lf 15187877453) (lf 14522663851022) (lf 15187877453) (lf 15187877453)) (node (lf 32409231023) (lf 8389845516341284) (lf 32409231023) (lf 32409231023))) (node (node (lf 11422413333) (lf 51213370) (lf 11422413333) (lf 11422413333)) (node (lf 48058007) (lf 8458288505067544) (lf 48058007) (lf 48058007)) (node (lf 8670640303869078) (lf 17622163324978) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 8813030826419378) (lf 9023989657692202) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 38679904286) (lf 25812566068) (lf 38679904286) (lf 38679904286)) (node (lf 66940591) (lf 15415743922216) (lf 66940591) (lf 66940591)) (node (lf 15491736383696) (lf 17610473238536) (lf 15491736383696) (lf 15491736383696)) (node (lf 131713) (lf 9023579756747836) (lf 131713) (lf 131713))) (node (node (lf 23800924809) (lf 23397948456) (lf 23800924809) (lf 23800924809)) (node (lf 31325523593) (lf 7895342573983798) (lf 31325523593) (lf 31325523593)) (node (lf 12674084652486696) (lf 9019451219403796) (lf 12674084652486696) (lf 12674084652486696)) (lf 216367))) (node (node (node (lf 22722974341) (lf 203119) (lf 22722974341) (lf 22722974341)) (node (lf 25816292520) (lf 32267886676) (lf 25816292520) (lf 25816292520)) (node (lf 32405562063) (lf 14523474927652) (lf 32405562063) (lf 32405562063)) (node (lf 15195755057) (lf 12941557526566) (lf 15195755057) (lf 15195755057))) (node (node (lf 41758355) (lf 62998128) (lf 41758355) (lf 41758355)) (node (lf 8202774059) (lf 13215362738206) (lf 8202774059) (lf 8202774059)) (node (lf 111257) (lf 17617452580412) (lf 111257) (lf 111257)) (node (lf 126695) (lf 8597929704060976) (lf 126695) (lf 126695))) (node (node (lf 15690632610948) (lf 14182002492992) (lf 15690632610948) (lf 15690632610948)) (node (lf 33849913) (lf 7261198164197422) (lf 33849913) (lf 33849913)) (node (lf 118435) (lf 6625951021549582) (lf 118435) (lf 118435)) (lf 67494625)) (node (node (lf 16105366963338) (lf 26889195566) (lf 16105366963338) (lf 16105366963338)) (node (lf 54368971) (lf 13769697693760) (lf 54368971) (lf 54368971)) (node (lf 28628523) (lf 6203878945082404) (lf 28628523) (lf 28628523)) (lf 207161))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7be5aef1c5867568bdaae0699a4615d857a68b9aee3c8c2de3c85f9b11f8b8a0ed8f297e5c1ae14bc2de14b5f934f893de3b693e57e3cb7e3345f8729c89617e0c9f62fb8e317c7c1427c75f5704d81557c9c2de36d853540ed0ae40e5f1f11c83f97b6cf1a3dd5ed72b98b0231a5aeb20f88562945ae720e8a516b8c41210a9a866b981c704d81c56b6cb822c65aa71e0804d6a0c2de2bc8b020d2802e14f5a6700a803a0d28af614f47ef0b781a669184061089a866b981361fb5a2327789bd62ccd3e2fc58af033834562acb9a26f512b0239f2538ec12e0624e2b38a899238e51273f190e344b90e1448cc0631750e72c08cd1418c49603083fa2bc83493ffcc123174f173c580113fdc2a206241a70699a961408b5e6b984266b1840e6a18ae20b4813618583fd3fcccfe2eb4c9f32784e91dac72a21487692cec71e2ce89421d14fcb0b49ed53ead1363f24f972d782ff0b482fd3d7c72a1da4f5703389bd3cbcb7e2fc4f2b03083413c9c33a0cf802a2bc84010bdc2d20bd4f2306b9f753c6d1363e34f130b48b6602082fd070c1c23e34e6f3c88f952e3c72e031889a2e3878d376cc5a375cc0a3038a510a1c2862944c9f3e391363f047ef18881c5070cf124368bad069c2d26ab9eda68b81a615f81c11e8d13a3ea41a706987970e982f10bec3a60b4846a17d82fa2b78ae27e045f7005801a0d08af20fe42f30b480820bc41c36bb8b6607043030b48301069c1a66bb85a72d985030b481c30208301069da660b481c20699ae20f08dd5069c1a66a9859a6ab85a66b182c62dd83721408e7639b9ae66bc8b5e1c48d723178bf63018c126ba9a8611485a2688812a3da8f923c68faa19783ed168c48614245036ab83722dd8b267b69a2e1408bb61e485f637691223c48f8e16845a70b49f55168daae2c99eda68b83722dd85022ed879217d8dda44a8f2640d8bae16985a237098b262a87ee3699ada1c780661e887961d189824278f2e41891663278c426b94da71ca80922da8761327d0f64328ce62dd8b260b198b22d78c622fd8c063048ada6ba9a866a08da633d8f6a3a58c9e1fd886d1fbdeda68b881a1fb9ada1c780661d147ef7b698ae1ca80922da876629f89e225845f724f89426b685f31ca80922da8765140cb267b69a2e0b490de3c69126376894214041c730483fd070da667b69a2e070834e0f09ae22c98b76071893e2509ada1ca80922da87661e48bb64398f263fe85f5071da660b481c6140dada0249f1d071c1c20f09ae22dd8b260d382c67b69a2e01985023398bae43690de3c48f1a3e38f561fb800e07145037b69a2e01987361c781c20f09ae22dd8b260d382c61408f123e3831217d8ff63fe8f1a3c9902e44990e61d08dda17c8bad17dc5f66ab45f317c8c3e6b945f32d78c5e3018c126a045031c78b2640a90da44887462eb8dda2068501070deda68b9aae7da9ada1c78b3a01989423e99ae22dd83723fc8dda0708f8e3c4902a43687462eb881a339850330e8c666b941c36ab83722dd82c668b83121fb843200385023398bae4378f1a3d59ede070450368b9aae14086e217c9ede3ff81c23ca8f5d3fcc3722dd82c644891263c48f1a3e38ff6437831217c8bae10c86e233985013e9c2d2375cb520bd4dab44d8fa5069c2c67b69a2e6ab81a636a859e1498fca3c491223fc9f6a6b68b3a2508dd53fcdaae16782c636a9eda68b81a61498fca3c48ff20d385f77b785f57b6c2d20229eda6b98b5e0c05edb7b69f866a15f8b27982457e1c27e1069ac57b6c2d27b6813611b83f97e0c34200a83f97dfc9de7deca82258503344b90317ddcdb614e5f7311b83f17dbc2d20bc5f6b0b480922da82f93dfd12e3df5f67309814a0ff5f633048c69434cf224348ad97d7cc1e0fe5f57184852e14c801e2b9830131bca722768abd319cc662b88c6d3dac2ca02a844e0c5419b4578f69065c19600a819922ddf5e7d588d222d94ed7d7df5653088be52d5f5b0b7825a09885397d5d4ce53688c652c5f530288b760c55f4f0528a516b7c14230484016a0da821149aea1e69add6a0da861e69a817d2cd861435f472a6892e27689bd692c36a0d49a497d0ca9a27b8efe2b05f3f09582a57ceca9e7c25f370b182c20b29bf93adceb63365f3330883f97cbc6427cace623978b191fbcb760c647e31fb898e1f85f271ca89562d887697c8c2d27c7cb6a0c04c173068c162945f1b096825e013508327e82452efd0b62eed1464204acf2ef8ace2ee5f1745190b57c4c80e22b5f0f2a7877a1ff88ea2285f0b1de88a97c1c77a2a688f62285f031ff88597bfda5a6a383726a64cdf3078401336ccde2bc8cd97bec9fe091506f3db90c245b424b0fc83fa0988c223098a5108dc24a2658235239c79e1cf88e640b913a41b5ef72dc8c023265ef312c83497bbc5c614685b17bac9b2264810a1f95ee7146864a1645ee333e8cf27a95edf68b821e6ab413304c813a2945edb2c28ae27b5c08a0c05ed306b8535) (ReplayFast.packedGroup 6 0x1d58959446c9b21f64203080804d441c82221a905a41248e71c788e5092c2da092510337c85b543dceea62c50f30209f2143bc5c67b950d7162a0b1433c8fa80c4f270b68f25418c2da41850c33028c5d409c36669245f70dd9f51149c2da17d430f0b1830d148c2d67bc42cf0b385250fbc2ce14843170b183150c7c2c60c743130b183110b2c2ca0fb473f1c7873d1d0c71e1d047471c7874521bca8e21b494f249894d251c9262514ab32a28ab13a5ca923a5429b2a582993a6ca923a64e932a48e913a8ca923a8487b2a3887921dca8e21d486b2a3886921cca8e21c42ef0b082ed403d0264034fdb4098fd9426d0c2426401344b80113ced12e3ce50a344e90a13c5d13a3c5502f44e902d3ded13a3de50cb44e90f1414d11a4144fb74468fb53e8d11a3e8498344c89813f4d1323f44daf4518dad427d146427504f451904d3ecd1463ec4a1f4578a1d400d15e4004fbb4578fb9404d01244150af40490ed41ed01241e503f404903d41dd0ae41d4f7342b8f713d4d0ae3d44f3f42b8f3d3fed1023fe4f5b4408f592b6d1362b650ab44d90f53d1d1363d14daf4478dad2b6d0ca2b650a74358ad9428d0ce2b64a1f4298a1d427d0aa28749834278981426d0a22604f1f4268981004cf1e00460eb2dd831b0b18319813ca8a81360e718b83f62c083f2838c03a14e4e9f2a48e9d826c9fe8265f0b23e9f097c1c92e7c14b3b0198b396b8c2d66b85f1f0b69f1d3cac2d63ca449b0b684997cfcaa67cf5adf0b69add7ddc2de7dd5f330b69f317c4ca9e7c44cdf0b68cdd1d9c72a1d94dbf24d8dbd06dc93a06d43470b583450d2c2d60d243f30b683f12b1ca9a2b14abf2a68abd2aeca9a2ae43430b583410cfc2d60cf433b0b58339259c92e259495f24b895d205c732205475f1ca875d1d8c72a1d848a32a788a12b2ca9a2b2478f1cb878d100c2da10043f70b683f50ffc2da0ff43fb0b683f9229ca9e229489f2a7889d22aca9e22a48af2a788ad3aecaa23ae453b0b7853914fc2de14f45370b7853514cc2de14c5ed30b79ed10a9caa60a9511327a9111071c2da0715f9b0b59f997d9c2da7d960df0139fe207b82392b0ca7a2a689ea2b060db3af9fdd835ca9a27b8ac1834ca2a0a360cf2358c3a7b260cb00b81e1831cbe238960c301b810d82fc9ba08f60bb2a7877a26f60b73af8e8e3908f0e3a08be23708e3182cc57e1639c7d82ac7be26f59ab25099a9444ca9a82a490f2a689f63bf890d411d1124115057430905582bd08e454490f2438ac982aca762408abd829d0221c160a37ec87057c2ccbe7c2515b4578a924568e95827ce4e7fc609b3808e357c2caa60619f09252c92625260971fd882d824ca9a2b047b31dc87b1444d132444608f37e8e2d822cb462c660331dea031423d0c24235a732a689f22b05a536bd9a520d79a71416d15e41660030b6a001821dffe4425edf24b9edd445d11a445608326589ba38b5eff73b839e7bf607f03587e916dc30a16d607b23e9f3981dd16a3efd11a3ef6073450901981bc7fe294606b1968e81819c1da07e89e608f606322381957dfc92e7df605f27e823d3f8c60a3f890074519005816ce427fc605701b81553f7d15e3f75ff72a09ff5425d15e42589817dec92e7de50234099021814d16a419d11a419601b2a4a019813c9ce2368ab1812c93629460472e28bf1810c1320135fdf2a689ee7f7603f3808e2d7e1c92e7e1603b16c8fe744c8fe53d8d1323d8603737f8df62c65fb37ec915980cccb6227602f3958e522c6602b1159df9258c92e29f89617eec92e25850bf2d18c5d256c92e256412343090bd047c11e005812162ccbd27ee4cc72df8b4662c4cc33308cc62c660272d28de5808ce461948e81807c9fe08f601b3208e99805c5ce16c6013091812e02b9fe1803c9fe7ed600b29e828d3fbd0263fb5faf1999fad801c9f62f88e357f4ca9a27b9fd1800cc120fe5fff45791597fecbe23675ff7076828d7fcca9237c8e957fbca0a3a05feb2f88d997f9cdf27f15fe307581ce0135fdf29e8ac17f6c77a1fa51434519141421d0863a091324525fd714685917f4ca7a3c18ac17f3c9fe7ef5fcb44c90857f1ca923908eca7eb8e967f0d14245191617efc1f208f5f177c591417eecdfa2a88bc22c68e563288eb97edc1fa08f4f6f4308f6d7ecd15e4055faf3b29fa33908e81204c8122944c6f2a68c6d7d7c9e238b5f072778a822575edf29f874a2575af32039f05126c1361269f5d6bbc0e23e3cf8e44d8f3162bcc1e3344b9b0b58b9a62b58ab37f98a906ccb022c281b214e4f674308f656a5c2da6bb5a472d58d4a3175a2f13d86751fbc27a6ba41a768b9a960699a4610787ee6b15aef04d83fd6b8cb8a7e85aaf2d58c696a1ccf62eb41470518a5168bc2de6a19a2e6b89ac61c29aae6bb827e6bc9ede08d86fe5615f7304d9f71699c2de6995a870699a4618b86126a184126b15fab27d89bd7e9cb023175fa303083496b8c1a66b89a457e7c1fa)) (q (ReplayFast.packedGroup 6 0xd0588f3b98ed23b7988d0c6c0a20c663f72a78aa604ba3cd8fcccfe8fbcb722ec63eb02a845a8f74f1f02d804d36bcdae3c763e72df8a9e2a88c0634f8ccd8f8c22603763df2de8315337c14233763db0c5a3d72eca3d342b8f9d8f3c0ae06363cb4e1a3c74f782ae4d363c32e48f2916bc9fe38d45ab15b857672a422f16b897e16a411b27d89fe046421308b82118efc14212583f98eec0ce03088a18edc0e240f8f416eae3b66ea858271963b715585526da63b33238e9921bc772230886d78dcc862328871569c2ae0ac95a571bc9f208f5c4326e8eba2e484ae16f83496dcdb726f29c821579e356ecc5761529c416dcdb726ec857671b5b73151854a6dc63af8eb85761529c718ebdc8a1579e398eacc0631660cf3b6a0cd32bccae1e1889d8e9ca7e1ff88f2315875621663a31f28b4e01e8765422c9c6422639f2d18b56389639b27388c22ac63972988ab18e4ce4e806638f2328c7e25a8e9225b897a2aca19a21a496b45a916e419812221a896a2ac636711d83f9696c1da2575a3369683820da839a68c5a5b8d9838e0d79a598d9e36668e638b8e29d8a727840677c638b8e2840a1079c2d8e2dc521049d418e1cc1e895638332d8912367637f1e4873d8dec1ae14f531f0d7836a71253134cb9312231931d2aec8ee2ae6363520935e0ab9395717c3ea8d85c3b70e9cc61039c5d8ddc5626fd637311da36d5d6d6de0fa97598dbcc1e0fd636b03f80f201363670dd9bfd8d8c4c27065dcf0ef9f6d757dd5e8d89dce1019c718d8c40e1059c41757dd5e74c8422707635f8d7a36271d857e6d9636315e85766ee635f78f9baa1639c658d6cb5e0bd45232e485218d5ca72276a0918d4d37a23593698d3cbea89d634b2978ab18d1ca5e2358ab18d0ca5e2338ab18cfc17e05c804d8cec08a024895d8cdca82256633330f8c425e062ab8aa90b58cbca8289f632b28488698c9cbea1fa632362a83498c7c9b608188a28c6c80e0135edf2779edd8c5c9de1fa631301f8086257630f69d821a6e0630b2d183d58c1c0828a663033918e818bfc12e06462fb42b8f898bdc2562a1828d8bcce4e89b62ef26589b61f962eb15685b17d4c2667d462e7095828d8b8cbb2038a2df3cf90e98b6c88e24662d71fd8871842c20684262d301ba15189eca7689e62cf3918c3a3a162cb096828d89fc26219c828d422ca661ce9089164c94e89f85918b1cc4a3a162c389f9fd58afc406108841e76362bb104841677d421306a8211832c01683262b7022a2b32d983012e1c01a00e81e11f3c7ce1ed89bd2e0cb862e089bd8abca5a25355bb27089ca27195b98aad04e20b62a714694618a8c2ae4d5629f104841e754626f89b8ab18a6cb5e0c062972a98aa21b7629301f81ae078628f1ce894982be0ae7e8628b0488ab18a1cdb67b44ac723f8ac58a0c07e0784fef3fb917189fd08e3f5627b2428ac57f5c65a7f5603b37ca03a45962771de88fa1fa5f0704281fa42047531d481de7c16273380a23989bd15a42c626b27d8be21f662670068111898c9ee80f611b271a119418c142418625f2e884be34e625b2fb8921895c1360fe625332fa24f23c88a5892c0b6830624714da24300e801e055623f1cc8a5188ecf02801623732d889d88ccdd281a622f80b8eb988acb56889cc062c662233bca08d81ace4681a621f2fb8e35886c37e779621727ca201884cb5a1d8620f09a81720a9620b05682a5881c78e26f620329ea09187fc06e859508b251908a20c61fb3918a1d87dc1ea8168df287cc98245961ef182900f403915587ac1f604561e71de889d878c1fa09161df03c81f608e61db03c81f686961d7021875d874c9fe82fa1c5873c086872cb621d961c727fa1c32f98e35843ca5a27088ce1cea10d86fcbe638a61bb05b817a0134523030852186dca867c6828d7c0c8f27c061b33baa1af37e8e3536fcdfa3ae452b14a8dbd86acbde2c661a727f82412dacb6a3d761a307c9f3d867c9ba091619b41990b9865c1f20916193284882d863c1f6837618b1de8919861c0b60f4618324b8a52257808620ea14185fc0861d8617b82b8e7985dd04e20c61732a481e637c909a45b8e9185bc86a8148e9185ac17e7cf616704b8155858c8fa84d615f02b9f3d856ca6a06f8dd225361572fb8bde1d8615302b8111853c7e6852c9b238d61472848e91850c132055613f2028ca6227613b01b815600a811184dc77a2286133053804d84bcb5638c612b2d58c5d849c802294612327b8efe2b242030838201847c9ee3bf8ab92efcbbe251611b1ce894a208908b4149089845c876844e0523a6610f2528bba42d8ab1842c1fe01361073908e95840c2a609b86cd83fcb621d860fb3af8e2983dc7fe22760f31dc887583bc9ee82cca7a2af60331fd886d7d4c1fe06d5f232d387617bccbea1f85ee71fd88691ebce321cd8ba21eb5a4b380834962ccc823a7515f390a019451ce0238c513b1de87d944dc07201e895d44cc20e44bc0ba26f511f) (ReplayFast.packedGroup 6 0x1cc880e7f865f30f39ae20f865ef0978a4207ea53a95491327f85d272be872e2c1873274965eb0058155979c12e66fc0ae0624b6b64d98ee15799bd024c0922da65e33518eb9977c3ea310a485976cae22b98e65975c1ae14e65d31e28915369e2b63699a51973c33a0cf80ca62a65cb2769f8683fa1a97c8c7c644d8761688c27229448331e09a2120ac82a28088311f0c7c27c865c736c8e65970c78203e87e596fc0ae043568f3918e425a363af0879be16f3cb620218f5d6ede3ae6f39b761519bb55fbce4639097ed96ec98a29465b72d58b5a25961fb2b98b02316559f197959d2a5ca9687e65b31fd88ba323896a3a765af30483f596ac8ba8d265772d982fd7dfca827dfa575969dd9a754841e70f65a31e288ad967ca82294659b7739cad965d0b6284904e20965932898a4a0a3618786183e1963c3ea7666587391a585861e18604463838e08d8d962c8ce5146587197a2c5941c8fa941618b1f9a18a1f86583390a26d95fc0b60454bbf233873a2ef8ab195ec8a622b877a2486577369896595cc8ce53064f7279a4f595bc65695ac3ea1836567076a54a44d8239958c70681c8e7d864c01600681893a5c4e64d34a07442910e7ff904e3a58a06864655f07481de013625f0f3a25e0f6655b8a0828d955dc568ae9d456c0db4a6c084126ca65531cb893226f654f527a15a509654b69689e683fa4f5863c9968635c3b70ea54a108840676c654b7888416753654707b81b5950c98694fc9a208f60bf264a0bd034c1f6034653b0b782d61706537267893694cc53a170652f94b86e61bd9e0194bdde61bb9e6d93eca82279a4f994ac0ae949c06e04565230ac93b5947d3aa946c2b253e651750ea5130ac938d943c8d622f94e9942d162401860903bc926299909d03ac0ea00080ed941ccbe87962d731f8e9e814a2d587ec25287e650305d9f1193fc1f603d823993eda5a93d8b628c4876193dc1da7de64f3193a4ef138870527ac9ea23d8abd93ac98e2af628f299a28d939d34a938c2b24dd64030b5a4018e3cece8e362cf29ba2cd937cdf262c64db07f82a516ac57e16a62bb101a2b9934cec2457647f2a8a4d18d9ca5a91f4a1b2d88a19181ce42181624b0eca2492aeca762ae5c430329c41084c0b20844c1f307a365773c07677362633c1a261856c9ca85650cf2a890cd7dcc2da7dc61ab276a1a971bc1fa71b632b31fa32a3a6631b22a88a61e2a31942ee04e23690ba4458d39688c92e68851071fd9105935c26e0a964d324c872e27f8dfa26f64cf393a38d932c6528b35e0b7689e0a1029e9979fde7e93285721619c89932de627ad857a7285e7f79f9cc615a9eb5931c51a8d7508737490858a2e28a4545087421894d8cdc9e28cd5c136968b0e2ba8de5696ca826965a532768a722565a3368c9a520dd838e70464c33c189ee29da09192fcdfa3bc85ad92ece6629464b7379a22327fa221928e35e6f485466de5d2733488ad72fc3be0bf5af747e82ae46052ab3218c7e4aa5a336bd9d260d69cbd409da329289026702837e69a64b31ca872e27e87e58bbe2ee42064af13e8be60f7463718d8a5192ae4a675c842274d64a71018416777648b13e8719382ce0a9225a5b2799a59928da326a69c520d69ced89ac72a1cba269927c3c23e9649b278a4972a0895d924c9e2257648f27f89321cb8e02922c1fa26f64871329d45411c4166a59d611ecc8c61ec904634e64833ba8dbd8eae3aa3168c0a3ae647f2708ab185eca6a85e894d917c8fa44e61ab29c895d286c9561d946073b29ff1180c60628686013a2cbce86a4e7f39f8a063a2596330f8d35640c76621658fb640a45e658841e63e645f102a45d640d9926408412654600304da00219f81c562dd8b6664645b005802a05559a3916a47e107842a668647f6408426649476b0218b5a1da4cab32c8caa2c652a31b58322170419f2a78aa6005801a067529f4a792a22c6647b60c96220ab95b191dda16680842a64d647304da00165ed97a658841667a597b104842a65e646f0d5991917dc2c617d646b629991a0d69949627c0b60435897625989d919caf20fe62fb8be8bad918c2da0ff8b06013645f1019919916d9ea6648422646645704d83f166cc40666c64532e2833d913cbe63c3644b2d483c6911c0760bf643f0eea43d910d0aa436599b0f28d8214458936248ed6621591f21994ed62dd8a60df9919625d89662d837e64758970e09895662cb920d1589f640989e0e39999650cb8a0d1593f02d80ae12e58f363c998a640835664f58f391098f20de9941910c3620d4991190fcb8a90ec0b60d158970e698955c7cc7e5c764372e4833d90cc0c20ce642f5cf8ec63b0972d90ac8667bd64273b88eca5cd64235c08ec65c3641f64699920d49949906c07204564032e2a401905c0b60d0641302d8339903c0b6902cb8a0d056573208c7e59556af5978c8e5ab5edb7b6a3e9901c9aa2a889ae2a985c21b664030d080362c663ff028a3dd8fecb92))) (q (q (ReplayFast.packedGroup 6 0x6fbc06a0189bed6f6caae5284067019806201a9bd9019db6e0199c959ffcb3e16380620bb67fb2cb82ed9fdc3560bb67f33b2a6fd9fbc9fa6a9804e03d87dd2b1cf0a2b1632b7ff905a31fa3299fac0ae8bf4827413882587ac23e87a82357c8e4f66968b620768a8227982367c88c6d8cbc1da8cb62d722fa2d59f9d4964e882b253567e39f885761579e419f8dbd61519bbd945e516509618b9f1a18a24862a7520a2a650e67df93993619f6e7da9f79b7e1559c799f7c5821549bbd9f6dcae6fa855e79367d76b587a67a467d3010802605567cf00f802205567cb2d8a17d9f1c9f627b89219f0c06a40b8c421cf67bf20288ad9eec02e00e81919edcd2e9ecc7aa53067af196a715625e5ce0cf8b8a62567ab05084019e9c3e20f480b60d25ec745481228d952af4ac92ae86e96d1786c1420fc5e137b19e1a33e9e117b1cd0a33f9ec59e8cdb614c48271ce88259e7cb222dd87aa3448bb19e6cb2a17da7971cfa79340b8f919d3cb423de902e9d382ed9e3c0ae044801a064678b277a3119e1cc220ff5e3f9e19c76792856a78f67879e19caa1519e699e1c5421549c8d9e0caa6095a23d9dfc5ca0c2851a73e677b90386dd21cd05a7ff88719ddc25685982a5119c30a119661b7ff905a323a61a3a4677327b8ac99dbc89e229878a062676b27f8e2d9d9e492379676302a84420c55c877119c860da9c019d7db6a1599c8d881d8aa88143f730883f59d6cdb29768de544ec8ea44e5e8337c8ed689b5bf76fd9e8215d9cd1851c92e24d8de521cc87621c897a851675737e9f428488a2a3578eb9814ce9e81488799d4ce5a3ae674f06f87419d2c01e00686229d1c3fe2c085399d0c7a61cf5bd36f09bd21619b69903c9fe07e9f9e8038e02826a03e3c883ca90385c19cfc9ee3bba0919cecdfa3baa1c59cdd08625b9fc59cccc260fe667b27b8eee88058835c28eda5c14183060a5a12f6c1fa380a5392f2cbda2f2a02d609d8263b58ee262058276098ec660a57ff5ff8ec63b8980193fc03200f8189936ca623b6a3a5447cde2278911d932cede93262af270a2ad8a3c9c299e452b38185296a0c9c68a35a6727ea4fd099c26693645bb16e849218b9a666a0840185dca6685d61832a0a1818c7c1fe8c761f72a4a1f5239c05e23964cf3b3a4cd932ca6e932672f36d8de5852c98e852672b32da6419bac3b6143585f9ba95dd5ffd7fe3b5985d315cc56367672732ea4819c8cb6637950a719b90a59c7cdfe38d671b374a6559c5ca6227090859c4ce8a0f8670f2d48fc99c2cbca38d67072d58de51d5e2b21d583019c0ce7a15c8e859bfce423a166fb24e893614d632b3a7897a8ca608f3baa08d9bdcbc22c666f39bc98423b6983d9bccece3b198399bbcec656c579b9bb979e3b697999bbcece3b19795576e6ea5768eda57766eb3b38ec6575510317691019b9df0e123a6a9968c7fe96860b7594815e5a450a730f8e85373e00627da0b5258c9e22584dc73718dce42966e300d80421cb818a22866432a787fe23ca64283d661b22ea6199b7c0827d5623f24ca23d9b6ca623a166d729091319b2e6ca5245d977ad9d961039dfd978cd6e97866d307e92a19b3c6565f766cb23694a59b1ca627e866c31ff88a540ddf163a14f5b3d6903599eca5a25163a73918c3e99e40d30c980d1893c7fe8934caf24b8a9e1ff88f232ba3a581bca9e81b475b1d6895d894c7fe89466bf05794f19aec84a20f889d9ade3b61cf66b32ec873e9abd02e43766ab1ff88ea879661f05381898e9e3a6987604b2c69f2a81262371ff88f288d604326881f6810506f41b829996cca5e96c66a70768235867c99286766a30c883cd877c9e6877895e1d6804d286c05a2cd82ed280ca0221a408f0238a199a7d0123e7669b43290f9554c3668ff553b54e815e5546697022a5759a4c0c20d145b707a85b59a3cb5a2d589599a2caf23176687094900f391900d9a0ca6a421500f0fa865e30f860e4038e8599fcb0a317665719ba65599ec65e3a1660f29aa60d99dc0ae013667311582c999bc05a0bb666b54094c61ce94dd999d4161359515998c4c6505665f210a1d51d5c756259490b29d890a2af665b13684e24f8665730f8e7d994c0c20626613208a61239e66179858cb623f8a2628a889e26c8eb9993d3521359379992c2627fd66471d29a59990c99a29466031d287e17b7dede053a60198fc4d61c164eb29d88ee93aa0f598ec8ee2af66031d4a60295766374d988c64db66331389961221c88626f603322ea03198bc652508662b1ce97c5829e0a6424662713693dd8b1ca6e19aa2c5959ca82279a56581de07611866231fc909d987df2a2945f872769f85986c97a7b95aa71cb9aa5972c9da8c4a5c9985cef62b166131cd8dc2694660f06f9085982c4ca4fe66071019cad7d3df4e09240ef1fd80ed961ca6e9616603080883197fde6a1609c8d6eadbaa71f9e321579bc187be1ee81a65fb0d287862e488ad92ecb0e2c1873292e65f7) (ReplayFast.packedGroup 6 0x78c549f06b9ed219e8539329cca6879547f1888539517c446326540b07ca4d54ead05a7ff9ee63a4c97a3a4487f29da63916fd43693294fa21f949e16f8686541a01221f949e16f867a4ea53db2b78b8a3798e314eac87e52785be19c86824eaa4ca53e8686541945e37c95028168e42298916245991423f9947e19f940a16d93da922a83d16dc5ca16d547f517887e52785be1a19506540a05a458914293294fa2988e423c0a83d456ce4237c915a44f53730eda40947acf0a89e4dcf458900683c4acb27388ce96187cf7c5a34916fd47e21f949e50d91ea94294fe4dca77e54187ce53e8ece540865a2b2940a8e4916216f90063734acb21f868a52747cf27f81fa3808a9a8988f0671b9a722b285ae7e78f2228887ce2d28b8217083ba2fc537347a887e52793721a39fd293b93a9942c87e52791ea1a291ea21f949e942868e4ea650b21f949e3c091ea380a50a4dc81fa9da85ae8718bc22f48de636d85c252ec34202d9f9d47ad4ba94691ea4ea651b52e945e50d887e527a83251f825251f887e527a77e5418e4e946a01247b651b51f865a54054bb52e93aa4dca50b932a4ef0ab94f9932c87e7f4949d52ed45e4dc81e650d85ce51f851a21f949e52e950637c85b23f99166827a832804cec654054bb21f869e52745bf50d947e47a93aa540865a391825210c887e527a77e27f9fd254194fa29891ee51781fa16f916245794fe52ea4c916fce021968e4640191421829fa214585621538dc21709c7e79b99c26718e320eb8b523c085bd47bc51a942a09d47ad1ee47a81f27cf89fe804a01d932e77a1c660f3391865e95a54e71c3870a77954bb21f8f025274dcf21f949e19c947e50d8e4695b83ea09486024ea851aa01496b32387f625aa3b121fd50221fa4ee51fa82653ea0f25418a623b882b24ea820a7cf82b64dc8652932940aa0494fe39086e247b91ea380a00e7e781d607380ae0138172539a3b2458916e4508122373a39a52e64ef932a0f2541887e53ea51e1a9a821932c87e947887e53e95023b886ba1aba80e51f60f383c93aa540887e1b0a8261ad947d847c97a21e60f3946887f21f8ebe98fa5b64ea54d30c884b921fd50221fa67a541487f83c865298f93aa17e8a9a1b88e8ea0389ee3808a7a0aa8abe7d0937222c94fe7e7a00e50da5ee073887e4f684e61778706405901a8ca9142539a4ca23b94d121fc1fa9b49f0603c853a2bd893636e89be294887e1e360f329e950299e95063908eca98f93aa27ba4ee502a11e45a9066445a83a53f84d63208abe22c8d3630e94d224088ee52e94e6057a0f1a0eca7a7d0611f806a3b253f94e623fa11d93bca7a540a67a5418ecaa0e945e81691724089f4253f943619985c693b683f42994fda0ec6a251f682f8498b1998fe82e51fa63e1a9945d98fc9eea0e950298f866650d663f99e95065408eca8169172408a82e51f86ae50d940a171a63da0be82e540683b53f8efe88068370338341a0be67a5418ecaa03820a27b9fde3bf94fea0b916245a9142419a4ca5348a7a7cf8abe1ae911205688b223b940a52e94e6320a0f1a0be3921ae940943dd0f6394a481a03d45ea0b950637ca05a4598fe6a0d9372079a80da0dd45ea0b9506816916a41991624509006a098652391a21682c8efe22c94fe93294d244488ee52e94e631f877221a8a16182851a50d682f99ea82753e82b64dc943651794fa171851a2988ee21948e46a099506816916245c900645090221808e8610387059dfe77e1a4945d9dfc69e4ea868651fa222540a77e53fa82ea0cdfd253e677f166a4be8888b4a1a1947e27f91ee47a8dfa2a8a73a43d869a2f0943685193da71d8db69df9409a0bca620948dc23b6943687bce46146865a87b6827a0a94fa94786b61b086c651f945e502943654085c6146864a37e8ee2a0b94fe9ce93da133830aa098705a0bca623b885c6146864a1358706405901a4078fde450812208ba06a813830a37094ba7e093d9a0aceee88568274058fde08b60b327ca0b1a08d45e5028ed6540a05a45c902250d8666171a8171318705a04d502a04a815a07c87242c681753e8a625178ed681691724089162450a51ea0586ae50284d650da81b19985c61c168178e9947da04c6e23a38ce63c3950253e8ed6380a51e0ad86ba1a99372502947e9daa3921948dc245891429b1680f7bb9435a02c1f603d9081a01c68e51768037ae9cae9bcc41676665b788582aa4dc61032d18e297eece5a19d5edb0fe867e0ff49df02d87d2047a41a80781fa90f496796d89667ee8852277a17d792ceae12d8cd916fcb8a2fc89f63859c761a285be3d5834160be6f260b98363b098311d9cb4e1d95cab207879e1cf4acb27c8ac9238ccf221988e171dcb9a0d180ca26f5bbb7b682ed501c866501458b84086d9160c02a0068115155c5561609e4a16185526ee4557a00855672a856671a4557155858a71d68036d99b6e1569b79792c5826eb85626f9458316385821579e49)) (q (ReplayFast.packedGroup 6 0xa29cdfe37da22b367a22a36651030799101a28daaa1c29eef6a39a5e0d49a3d315cfde7bb49a701789a52f5cbd631562c337481be85685ce8b05abb2788e3569ecdfa27d8bca38d5a1b6ae9a7a1159a19a27dd020e09ce5a26c9c6253689769c9a61a24cdfa43d85ada23dcea6cb844e74e688b2a8a436973a88728f8dbda20c93a24b8a42956687f12ba43532bca7e32b4fe33f8822da1ec2569dde776a1dc07e0a351eb47a8c69a1bcb4634f8c5da19c09a1e980e28b78acd186c61a1879ae9691cc06691413f0a7813ea18e76e06557075c1972e3b89739a07d6625948ee259647c321087c19fbcb4e85f66532dd837202a844e070656b120a3f9015c22201580e5952cb722ec90da3c6845217d5ae70219ae6850647f82f85ad8f5c3768f5644f43a8bb58f5cb761e9805e2cca79a17d8c428f563db2d48501072c942072614f0d78b7602aa3d9847c27a29461178e883ca1f2a4f604760471f194360445cbf0eda0455e7c222563579743790ea9d38f3e03957872dd81c15dfc07672f576f2c08b5619d8de62a082623754f5b9ab8acd072cf5a072576336e85395d5cc3e958574f193a56950de54a1d752db11fa6514b5c9f685350c727d8e02887509301b81113eee50a9064e8384289bd21de86200f943921cdfc23a6445f323a11500fc87650a88721b193ee3a088721b1a86607c9f3e00f845d3a0c87217fc1f291f445f7f381da50d9fce21c86c21ad974e4b592da06e81f27cf815a2708a5a509942250785fe22c88ca22e943e50b8e821cd894a41f90923ee8fde40890c611793c1431e73a21c45ff21c86c27f3941e1ad94225d394264b581ba07c9f3e056a36642d8bba8ab8dc237e85fe7e093c117fd0c640890b23f78fba117c4ce0c285d21c1845e17f822d21cc872511574f21c96e31a794454b5c87221da86607c9f3e4b5869e1a5977ea02a2fd4b7e81e8d94873467887650a88724afcec6510487321c92de4ae8a5a27092da509868e1a0941e5088df2393a5b289b88b24af52df7f381ce07581f27cf91a686e93ed21cd2da21d8ed621c88b222e942a4ae89c2296919e4afd1a64ae9fce07381d606e81f27cf815a86e93ee50b8c8e3a08736252907e4169ffe3a68e9e4abca1284748733b592da7f381ce07581f27cf815a4aea36642c887232392ae4fb52bb7f381da16f52af3b5a36642c9ffe1b886ba1ab92ae4afa09e4ae52bf29689c23a392be86e8e4e4ad52dba1994313a0c1ce075814e9fb4877a1994321e488763a0869e4b5d4423b894253a0ce824b597763b5979d4b5cec63b897793a0c9fe5e68ebe7f381d607c9f3e1a3869609180ae3a0a4194accec64b64e838718be613e8dfe38aa2b29e948777f381daa1b81f27cf815a8e690b2400905a7ff886e2858a1221d86821a786963a0979e8ec96e13a0c68e5e5976283c96e521dc1f27cf815a7f381daa1ba39a42c905a21b8a121dc88c221d90b64508bba7ff89ce2a997563a092de4b5a05a92392b13a0c9ce7f381daa1ba39a42d8bba45081f27cf815a42c905a1dc88c221d886e28497561e481ce07581ba4af974e5db8dc22538e825e1574f07c9f3e7f381d607389ce23081daa1b815a8e690b2416886e28490b62ee91421dc88765d592be7ff86a691397765e79e825d3644f1a994465e5e05a8ec96d14afc4321aea1ba4ab92da7a092bd5dbdfce075a86207c9f3e1b389fe3809f9e38b8e3202ba44e04557577f381daa1b81baa1981f27cf86b61b1a47e5e58e82370803e07ca47e1b1a8753a0c94e3a0976e1949755a1dd3ee31c8c8650f89fe37ea8755e5cc725b892d25e18c8627f8dfa8ab9796370a8773ba90f6389686f296a86d0e8c30a0e868739fa8239a1bca625e1686b07689e67ef6867469919e07c9f3e85a81727f8a01da18d19e07c9f3e27c824602b9fbe04b91a67f8685f38085c1a16cbeea0c68573238ea1a14cf06835684f3b5a5b1421ca6a2719085a12c9f638d684727da0b925aca5e22e8969a10c1ee807618f8638245a0fcc8e3938ea1a0cc9f61fa68272238cd99d0cece3b096bd269cb2a9d047bf269898e26d899a2e083ca1ef8bf1a08dd8a745844e6d141c307083151d2ca7e1d28859a04debe7668452748680f5288ec652b680738089fe8268e2e2d2a72d9dfe6fa7b48dba2945083042908185ac1f685a677b7d98c1205183fd00fc03200f819199bc93614e663f02da41998ec1f20a965ff06ea68196dc25295bcdd287b651b99684df4f384de5294e0b2a88e09942c1f644b64ef04f825606360432b7a689592cb3e99b563b2128c65220c1ee81048173058882205563758d963a321964958dcc8e32096358aecd861426263098863a7d35fab2fc8e027ea60138049ee27a58cea7a660137a79eaa3449eb17c5df168afa2ba74e5f177129ca21039c2571bde6e72b83567485bd335490f569cc3860db9c05541dd120d59c99435dbd2435a5fd161c58671955031569e3d53ed4fa153857a71a54fb71f8562) (ReplayFast.packedGroup 6 0x4882ae8e69182475932269692628d985bd4cdd3264c5c04200d93164aa8682473532706391bd4c8c90689a531b29fa4914c5d40a1ab81914c4dfc23a152f37649d4a1079c354badd8674f841e70a52ab0ad9181498c8ca481525b3b4973d495dd9a780840e7ae524f86aa2b6694522327da21d382c4b20644bbf1a39465257c9c22ef418f382895e48792220639182493869e46352471469e39490d6ee8d7854e158a75d257c95e4739242491918e1a59199493c2ae47e524349192424635247488818e6bd52431a3818e46091e646c8df2a0f91663f9a016469418f38285fa0128b0e063859a14f89fe1ca80262c18aea69692460c08de68888e66493924293191a5493c9aa1c38e2d491c18e49185fa0128b0e166853e469851a493858778f924a16194f9493c0262ba8301492de3e15c94f9491c72a70452431cc89320a1c2760a152373798e29382c95e473418f25791ce27f922217e91e62c189321cb80422be803648d91b2382a48e38096e61a292420638402338924a24792464c488c223294c1492c10a2fba4b1491da0a631996e4aa845650452433c0a1c548dc5fa46c8b0e0128afa00d81fa380868a0d0a53148cdc667708406755522b3c089fe380a00ea2da8be80f52232578fd37f491cd257d2123f4918225792222a6a48e46c5223257923248882528858ebe1ca9a5a932922a469495f25791f948cc95e3f492362a9923217e85fe24c8256490931a2a1a4b9490d2322a9a48e17f92ea4b3864a1ca9a5a4c8933a299933648fcdd27f9523317e923148dc5fa492923327b8aa624c8a7a095a2023bba4b9488c95e4988fd24888a9a92385fa1b8a82a1b4522b29aa56d257c95e3f6c2b2463495f3f491e67b1922a17f925617f8aa6257923608296e65c589f6491923e230929248c495f29885fe25792463f690b6450a23248c4fdb8e6a36648f88b2232a26a493495f1ca89e28cd8a82370895e48c81ba80890ee3f6915548adec63f485fa4798b062c392f23918a623999316496a7822a08a86491924227088ba25a9e8248a86ba48d53174c589fe2a981f29548dea29886524879fc6374803d4c5c72a69685bd4bcdec62a98fd24d1925692392f2827916e04891e64c988ca4c595154c9c72a8d99a5a4c95ec73b88fd27b185fe4955ec73b5921d3f4c2b63f4a0da47e531747988c222ca26a4c54fd33f49bc30aa918d242c9ee2424fd33f48b0e17e8b06399a78229e82b647e573f3938c7e3a64fd30aa8fd20ada67a498572b1ca87325b5ca862164fd399e8fd25b58e460ad97224b356d799e973d3f4d72a7f78fd25b5572b3f48eee5b5c2b64c84fd33f48aa21cc89320958a823a98a513f4caa237e89e25b5972a06e89e21ca873224ca202095a3362a08a523708e3e3f4973f0ad93353f4cfd20ad92e93f4c6520ad85d64b39fd61468fce3f490024529fee182572b1caa4955c9ce5a2a68a7a098a23d5c8c9ca199a60d5c5c9e2380a5515bee17645856f709886d15bbe35e928854a1579c8d5b9ce025b5caa6082a5515b4c1ba803564b304a3bd55fc50a0c8851155ad0123eb556737590bd50dc57a59252971ea80e93c2cb669cb4a172109435258c6821a386961a78f0a5bb89625b596e621d96d255a9565258cf0a5bb8a6225886821a386961a78a1651996fa5cf8ec6a36a05a55f9162a1a914288c9725285c68e1a58a164fc52932989ec688c4a171a086964fd869e1a58f0a5bb8eda5bd935207c9f3ea1a8a62391865a27fa01e06e81d6073a1969c580ae5ca92964a4804e47b8172285a4ce5c556f71a086964fd86961a7a8da50656ef3c29fd225886821a386961a796ee5bd97365cb8ec26f08a6a5c8a86a5b7a8da55e5bc33c2869e1a59fd25cd89625cb8ec21a396ee37ca10645891421a0a3a65bd4f0b1a594152b1e57638949632588f0a89e869629ea2022b189967cf964f04ba5ea8bf49636f0869650586821a386961a793f250693f6258956a4d45573374a2ad258cec63c08962922868e1a581f227f82467f38072904865e55c964e7db9c6d258c9621a086964fd49631a594161a3869e1a5896255dc27e7f3557327f81f20918ec68279162450a6c63708e2a86f8be2857a419258c27e25893f2506956b3b1a8da4fb4963298864655a95823b1a09e559916255c91429b1a232370896255d5bc31a5940d5b6da420d99c0555ccdf28419162450a58655ca8da5b65a2ba3c9bc20899a29a3cc21e0869aa973dc37a73d68ef2328c7e4b768db37ca8da82768eb44c913604368e70d59dd9a38ca5220da141a37ce0287068db3fba015985cef69856017079851a805410704189f68d368d72789f79a34c48e14268cf22f8c3a390a7f231f93aa44f68cb30e87f631f93aa412882d8cee33a8ac62073d5a205a31c47278668c337da769a26ca6aa2668bf07e85c219e8f2173eca2a30a45530c285ca7009cfa1c2855273f68bb0768de5a2dc1faa2a8245a2cc1f609168af37f8bc238d68ab1a2a415)))) (q (q (q (ReplayFast.packedGroup 6 0x3993a1ba8ad630a8b8a0eda41662683865948c8e5a44c2b3af8b3f267898638d4ad73af8c72003993a28e899a26789862b547df31c800e64e8a3a266899e26187121f78ad72b588ad1f7c712003993a290899e26889861f782a62b5df9a38d47df2618a221c4a0926618e8e1d782ce65787de323963658c8aae65a8d768ab47df2618a221c4a092661899e5038aae3b3996a57d8d8238d475f003847a64e45ef1f4a5250fbc7921e987aa659a65e65a42e302680e10b3c27e635821e09fa542003993a0b8989a09f98d60c3892e56383ee0ec953e0e299728e8996625082ce66043ef0c3800e64e82e2626994e0de953e0ee831a884842265d42e309f98d60c3892e26889860358386088824256382e2660a7fe2508f866598f3e0c6892e02187661e480e90c6c99e2618e310b8c30e261827e26880d609098d6088838654f8062003993a0b8a21265d8a1a3e1903a3cf831a62f809a037431b65d80d60b58a3e28e893224e899a26180c204b804e021996672a996a3828c2a0c69f9a65c87e61e995890c6c93624ca7110c3c56a15da3c265742cf2d2a145003c306003856a151a3be776995e1849955003c92e922800e167995624d859a8e3400f2cf875e3dd8faa3c683560c182e217b995e0fb8ffa003989a028831a0c38b7a65f82ce62f84421f742cf0b387df653870a35485090b3c4be0f382ce818888e3538cda1b093c50b3d89a659899a261996a1f7879e4f4400f3e0994e4cd83120c38ad600380aa0b398be65582de8d7533726789a211098be8d7a53a46a4ffb10c83120c38b7a02a997e12d98bd3e0c70a0f284fe10c848a0c48b7a65f43ef0c18a4228f899e2688a2265c8b7683a831a0c4809600380aa626843262f812e8d781920b7a53a655926e0fb83d217e870a1b3a7ce9ca850917bcb3e3e08ffa0d5892e24e86e64cd85ee63582168a053371b993351d7cf8a42b8f863cf835624b80861d7996a92499728e88766626879201680a208980e51d7c08624b87c221099721d78b761e48bb5924c92e1da99762dd8d122eb63c309f98d52cfc92e8f08b1e2cfa146660648b2d08b36659876a65d63c39fd806a0189966635876a8ab827e65763bf151a6fa655638f24e85358d7c06e24c893a04ba6758c5e2ae648841a63d62af10a841265d627b261a5b989ac35a88f5033207903188fcb7a8faa69e32662332198f538fa8f9a3d48161887c9ca85e4893227813e22462132d5a14578fcade2b88cd16f9c92e9675b7b00d8042062550316a861249054fb390a681435d4b223594bd224ca9e266889229445ab4359b7a16a9b6e15e9be5161c58653e9e3d161d5021615b7b43585aa15a85726de5b5b15d9b896b6ce0237e86d918dc63a18d50730ec9b5940cdcaa1e7903241c88e1381ce066b661df50384d6542619b9af9415857c8fe848611b35a8c65382c12e22380c238254071129405805c05e9e65ffb2d0a7c17fbc0629d340d303c80d172acb3272a5fd73c0a48962cced262c5eff3bba755257ca5e2575ddb24e9dd9734cb4273454370e19435329cc06a1b480b2028ca574ac73274a5d27749818d052c14a9cc511f29f911d3cac4963ca8af28ef5eef29fa1dd7b9ca3697b504710a90451d5ca7e1d55ec73b7a63178ee6364de5ddb268a535755ca668465d2b9b8818d740cec69b15cef29aa231739ca729725cd301a8745721c69a4fb4f578a5834a0328f55714cb8a0eea8aa90f5c1337f8b8a16b5c0b2b78af637f8bce6aedaba3795bff2418f027fe452b39785293d7ca862a08f5d6d6c0b695a5ab3021876a214a31688444b312ca3c16a6c3660d89eed6a3c55e1599cd11d6ca7e1d65a6b6a39a9a7bf83960e49a696a6da8e6979ce60e69d016a3da9a6a383660da9ab16a3da9a6a383767765a9b0d883720db9a99682db5a6829c860d883727145b5b6d6a89e0de838a73b5b5b7009bfe0e59c09682c3520d7a8e565bcae28518a51631c8ba53b57272c08ae237957178d4937508ec9fa04082394d1d34674a844a6c4534711184426d64cdf4fa93de3b193e5129c4a6337533708785ed457cede457523f26ca831479c9fe86551bf24ca4b93f4cc8e3a7418f0638fd2463418f4cd8a7a06391cea149335063d3360638a9a923923d063d1b206391be47986b24d156ef31f8ed23a75347484921e48f872a69691a64ced1d616f523f0aa9181475ca6a47551e73f486e21b286e24cd97263f486d9475c66648f4fd347591fa3f489ee5b9818e47991be46c92121ad921e4cea83a481533b181916a4458ede31f8a7a2af88b298c4fd33f4933747591f925ec8ba297896e25e8ab28669ee54c5d0b28d951d747593154c9cdfa3baa7514c8c9f61f953174cd818e46f91de4c5868648791e622e8aaa1ca918e6bd92126968ec6390867e16fa366466a61a42c5317473818e46f93163f6526329787f6390a38d475d2124cd91d63f691cd475d3364639326479868648791d619e91b1475cec6298872a816916e) (ReplayFast.packedGroup 6 0x10aa5552f1ccb22f18d99792c1367b64cab32a9c7e75884067744cab32a9d361079c2132ac4121029c452a3ccbe0638ca903bca8e03b596765599666e1db866d85e0f1109cd9778c4067785dd7754842276d5b8f70f9b9a718595b6e39959714dc521705dcb01da2996fdc136918595b6569c4520ac8d21ce88296f5c076912a2b238a5bb301d83aa7db597765da74a0c0495b8ce89596e6c4061039cc96e5cc0634f9f8d6e3e4aa708840e7225b87655840e6dd55ef9f895ee6df5b830428bee0f85a879e18a51683c3927225a076819a0e6e6855e7705a0f15d85466e55a077119bb26d859871539905659c3e61019965660c58e6e684066e1597f6fd997e15e857e6df597f6f5858e72459772b88ae683883fd65cc0767db596b14c852e2c0803a0ff596765685766e0995f1059ba1656e4a674d59576e39b821089b5d653c40e8c19bf152ecb8a52e593b37ea84963dd8aa905585f3b6985d638c71290358d78d5a21607858bf05c9f11626c586620caee2c48de5439caf643955573b696cd553d54e1ce9555606ca463ac88ad5f5ca7e278895941bc9ee2af4ea322788a231c815a41b8ea148fe23a2f8923d5cbca623b690a55c3e36a08d57033709d015bfddca775854e78356f327d8dfa3baa0c55bac99e305a0355adcf0286f84faa298e355abce8a38a4e7f30e8ede39f56679f796660ad82aa4eb566752882ae4e6565705081913e3c0de3e3a3fd594d86a3b2986558dcaa22a78cd90a7cb0a979a35e0a78c1558ce14638956170218f5d57dd5f25c0972e3b797313fdc9e226f40bf02f8ff557cd8823b88ee65ce47cf3b687cd3f8c5ca146830a3f855ef724854a71e47cf23587ce8b341c32dd8b2e0704ff33fc9a612d3c9e22d350371cb818e6de8cb622b4b4f2d38de23894ab340d8ab157ad56e80f55e7265956e8204b4f2d38b4a25655e32f692ed56bc01e045558f2eba4423254f5762a8f55562c0aa2dd8442070556f2d28e35554cb6680b4ff33fc9d1554ec5227485337113845674752ff2d7a3094a3d0024054ffb6a4837677c4ff30e39c053eac93a99b4f83828a0593ddc5c61948ebb1469e31382c49e7864cd73648f0d322c4967864c776389a0e2509a05088c44608849370b6893624c8c128224a3f0da8a3d30acc0684a4b272238d56792431b2dc8b260e58ff10c4cb9212b8349088c3621678b7a0c4400f00398f6088a44a00398f608880768ac8319088c22265643ef9ab8bb1088d89a00398f6268898630a98d6090822232299720208c760fba2b2562857e6604c8b003a3da63d4c7b26889860914c7724b899a26187e61fa88420244c2b24b893a268898602282460784b3f2d98e31003c00e6564ad735b8c5928fcb769d847df2cb835e2dd8bb11d7c446554430f2df830d0fbc92e0fb42cf1e9a015003c2ce657800e107994d0c3c93624c8b46889400f003993a0c3997e2e482d624d893226789861d78c062c68b4684b475f0b3a2ae65746eb3528c06335430f1d78a3a2668c720c382921ba87de28f8ad67d2889e0654ad728f87de0c38c721d782ce657800e64e8a3a26698be22b8b3e65c8b8a905989a0e18ad52cfc99a28e8c7222b98be28f87de0c3875e0b3995e0e28ad71b9a0b528fc7de1ba875e003993a0d383b20ed99722dc8e0a33ea2ba65a47df1c486eb0c38c721d7800e64e8a3a26689a226199861f786ea2cf83b67e69c5262f88ae62682460e1822654e47df267898638d800e64e83b628f430f31c800e64e8a3a266899e261830e22b9f9a38d8c720c3875e2668a3a22787128ae430f1f7875e30a8a3e31d989a0e1830e5ad96663228c865b28e0a35f99710c3cc7662683861f78c2a28f875e003993a1c4830e65c8d7e91486c257895ea32195ed0c3cc76626838601687de30a8a3e1d782ce657830e0b08b2e2dc8e0a9fe8f763e290ae1b98ad531dc7de30a8a3e1d782ce657800e64e80b6905a4122e299720e28c761b087121b995e531dd6b65998c865b28d8665a88668bf98bd28fc75e003993a267898628fa4162e28e3528fcc7228f899e3ae989a0e193e930ac30e003993a0d383b20ed989a65c805a2cb8b729fe8f8a42b8c2a6a1998530ac00e64e83b665c834e0c383b2626805a9fe8f8a42b8f762dc8b2e1f7875e0b3995e0b08e0a1b987122b5cb7224d893a2b58c7a5bf928e57c8c762b686c21ad96ea14f8c2a5bc4c7b24d893a31e8c864bf96162b686c21ad97ae14f97d630ac51e6554ad72dc970e6068c8660f8bb236187aa65a47df1f78c721d782ce657800e64e8a3a26689a226186ea6618ad62278d867d286e60ec989a091822655b8c8256b4ad71f786ea661875e0b3995e003993a2b599720e28b7230a8f8231f8faa0ec86e65944fab0e28e0b2cb830e3824f831d782ce65786e65bf4c2b2b599722dc838a2cb830e003993a3238c8230a83b2382d89a016a2fa9fe4c2b0e293d52b5c75e003993a2e283b635fa416626838659596ad1bac75e0b3995e)) (q (ReplayFast.packedGroup 6 0x85a86c288389fe37e8f5682e89be2e3940e868a8120b6a7aa2c19fe27ef488f223952f542891a7a8a50e535488f54b868e1a7888e7a89b865c5488f1a7952e2238bbe5fa988a96995c9223c69e095868e54489623209ebe2239b520a982060c49d221138442766a3727805b875209512518a8da50e552f1a39fce4799f9621d9e6e1c69e4e151854e72b9ec20efa69540ddb8640d952d8f1d352057936d831d39a4fe815e526552fa0e952e1b48fbb67e9a0259989fe380a09a8039f9ea378be23ee552f54b86be9c98a2a2938e520a3a37a8a99e4d54bd9fa68086ca5998dfa9ce89fe80581fa8038f228c2503740d9b868f1952e7f486de89c9fd6822a0c554bd52e8f1c4f61c6552f7f486de89ca08a1c6a5b254b50377f49b8640d93ad7ded4be03693dd40dc69a40d9f7a37e9fd6801a0c78f1811e6b5937603694bd7dec69a7dea73a27fa0c6a2282d271b927196cc4fa0479e6e0899ad5969e8da5e2553b10d843a10f953906cc1b2294659f3749ec1961c9fe85c5fa729ba6fd6e1dfde621cc666189eb9619de6e72b9c6e0e190726b5586361898863109865657cb225e159572b99fa53a4db86655840665748bf1fd8c7e22f8e9103bce4e03b91625cf4e932a4909e41791623a4886995ec8027b6618701ba185618cc3e312986195bd5c216f55d79a3a40d570ce42881408b65c9f6e022823556fd5c25758c4a56f55c330f8c425706557728854679165539548c3e310980d954d83a31298095c7d71e5755c5307e8e02878a806714a0991d2c7fe1d24a0f3c0a8dd231c8c62758df2283504b22f9049283cc7e1dc8a0d814cc8e814654b1c49dd194dc7aa77b553b7af953a6d465336a49dee1e79de9949c3ae36464df30080a22de8452933c3169a78c95932c3ea5e8830a5a2422f0c2822d931d40e13393dd92ec4e254664b3135a0a262c64a713598b2320a075281cc822814a170218a15928ca6e928545f2de945d47bce4e47b481728e88158c6dc1a8c65033017903157ace0257a4a4b33e8a49623ca22a20582f623982d350c3769e74c2b3508c29579c9ba5795cab0179ca91f0c0861f0480b23e88095e5c48e818482729988254f6caf64f640630189795928cecaa33642b0dda5497b9ceeaa2449df0ee89dd220c9ae2204817289881508cc2327b9614f2cba14d292c45690a413f292813d881c9ca9835aa72a6911221fa2051fadaa61fa6493219845a88f587b43c924d61bc72e1cc98755d2c3220f645eb1789749174c5ea174582761b98263b29879922c92ea3a5f8326e9f81920cee63b89515918ccb6920645f24b911e29fa4437caa82d849c906910587f37fa0367caa12525ecc8e25ea84d376c92e9a38dd961bd82661f57135c48ee63b8986d5c4d8623b798655aad7125ef830a5aa5687228818d17ac5d617a9685910cbe2980640f3758c5d59bc9960a9566b59aa09e59b50ef43b968617797498bec1f22a9a20e8a7a2fa01363c313194195f3cace8b780e95cdd7ce5b0830a5cd63bf7a59c9a0d79d118e8cbe24abc9f69174fd33238fd24aba3b18e3cee254455df5778ee25745fb31c19fb23f4636b3b484d6937a33b171a0a18c2d8aa17062fb315a5098bac60645793f162ac9be62aa835624c2d60b483cd623d88e6248ee23b29889006c3fa00682fd80adb2e80a9d398b8c8362118a51564d5921719599174c5d256650371cc90358b3d2aa47e45d31749559330ccca0638cc159ce02e36f50ef17485c659c44e713993dd315ca420a9497314690ee1648fce25c896e315528f171928d8afc30a6c162af2918dbd8a7e20e05f804d8a0c35272662277f0a391886c77e3384a072818d3585ccdfa8e7a3a985bcdf296c612f95e8919838ce2a37d8de53a8c2523938ea1831e4be6f4871982dc3f636f4ab32988e461968ab14a3c64a146928e1c1608b3c09f794a3d28e1826017380a7697dee09a2f989fea2b9229695da566825f131059e252cfcb522cf587722b818d2f5c9062f5574380d89bd5adc252393865a47b554f2f996b548fc90648f554b55395494eace4237c81ea7fc916245991423f98e7a3a1a7028ba445f057845d283e16e283a171412cc7e3908a6e30e87f64ea904a44fa6115c7d71e61d8c865d0571f320971d713c02200c89fe27d811159fc35e73f55476b59cae0e39ead550d54617885c6550554759f85ce55155b756da6ee56a5907609981d5a8d6a23b19695633c27e7de52eb4ba98ce1049f11633dc4e726456763399061599929659dd5e656854a6595de70169d0b0288b768b85a776a4841269d5cf76e784066e25c63764844a6c85aa3017a865449d12613a5a576959aa290f9c6277983527425c630d59cf5695dc9271883920d89a5690f9c157e3daa27249c620e49a556a8df8e6af837a6a85f8f0e1a219713d2ea1029c4d7c4dd861019ded70ce5a670ca6067805c338a7840a7185c1b1cb8732227818d32cdf1632c9c1a102842670c5c1b715841a7064cb37c5a2be) (ReplayFast.packedGroup 6 0x7ab85f68f48d411eddebe43c87b5299dad6015881a2109e921ed9ebe8e1849a10c9d220b3a3da7ab47b77a48b326b58056206a3da7ab839a1dae7d6160c9a69ab9539081dad601587967809cae0df805a206884a2149ea27a48b421e7873e70c903e3d082e20389b52028964a748405708180561da8a6616090ee72b4583299876a01b81568469eae04e812e7d59d9a1ed85823528c65160cb2e7a89b527af88a633e886630084567bd90fe43885820b99431160cb7288f8bb274887920ec85811edc7b6299e3061da806e7d59c311dae3061da48e3219a23d1dadcae2999eae2cb95462389ea26b5876a67e9a0239287e20218b5a3d7a1423028c69392c7aa2aa8fae4358d4a7af8b722ec90ea3cf80ea4f484fa0ad9491299e11a1da48e31da87b735d8c651dae3061da47830178b2a0b8a2de8fc476b6b59e0272b837e01699fa68087b67a888e27ab8d2e1ea8b2e7429d220b58a661f8872a021876a2d69ab22a0878237bdf1a36bcdd631a4a677ab9e026b59ea272b837e1ea83e24f448e32d19f6270c47b76b59e0272b837e0168aaa1ed9eae2cb88e21e48a660bb9c327d5807e6fa857679b4a672cb837e0168f863e28f3e42b82e28fc9b5240d9ebd238dcae2cb9ad6780837e01689223519ebe3d5a7d68fc90da43a8f1a3cf82e270c9b52592875e74847b72d18d66299405701587b67739cae7ae806e7d5a6f11edc05601b87b51e5deba780842272b405701587962384c930d39f6d1e5dad67aea49e7ab80827d58156766812e6d48796748844e8f58adb43c9e91238c05602087b77d592551d0d8c653640a70289aee1d7409f1d7a69e51740577ae820672b80561089e01018c22603a405772b9ad652c9eba72b841676681363079ebe2cd9ad62aa80561e4809e7a89f5601f80866fa9e920299eae54e90de0188f7a0268a1a6d4a7da11ca0e5029df560219e921e481363079ebe36087b6246885e029814a915850a22b868286440a72fe843211c846a6d49d2289aa3ea7fe8f91027c7921059d9a04d8c1e7af8b3601688b20279b527ce809a21980e23cc8f423c6907a42ba3ea238953a7488c4a7ab83b65ac409f04d8c1e7c78472309a1e659340577ae81363079ebe2fe8b3601682c22aa99f667f80567a89f56248891201f80863398d822179bea7a49eae1c7952e1e98b7243690de0188ada42a8f7a40b809e0298c92286a7fe1d08dee392855e2708dad015c13630780567a48c630219f55015cc627af9eba33c88b22079caa5a9984a40f8d8a3d09f56015807e6fa553b33aa3ed015c3b67489e6e028805554bcce63608d5e7ab9ebe1e9a3ed52cc38679b50ef2d7977d40dcd468b64fbb1e6873d3ebcfae235a5713ebd4da23694b13d5cb5a85f4c631ea879e7aba7ee7a44a673188c1270c488f67e9a0249585d304d8249081dfde08144e70ef83c23d5420713982061a984e608186ae13982061a094a262184e608182621ad8a6693185d28689ff690c90ee21d8706748901640697365aa9ffe450888e5f297c629b8dd27e8488f1818fad174e4c667e9a0222385d227da5ce74897361c190167ff8fb93ebcfae5cc4fbb50394623ebc30a18196bd299c2625c581f27fda1be874908279b912a21d9e921718fad139c206139988517ad59217585e9139ca661a884e53ebd7be98a97b9139ca6613996661ac826251895125289ff6543943a475a51d299d9fa68084e65998a661b681fa6b689fe871a0068c2a4faa014a674eb8fba6d48a6606544e71c684e610c8ce617e8486122846e11e9b527af9d9a748812a3008b7a0b28fae4048c9a21994d67a88d767ae8c4a5434fbb503815e53a8a6732d9325139c4e63ee84e659986da9ce84fe139c4fa19e940e67e9a024f794620c29e6e74885da97389fe4dd431354284e652842bb6e19509081d03609582068808a7a265a775081d03608186ba0c497ea40d831208182560a482168689ff612a84b61279d227af9d9a0b18b7a300952e47d94d6518951216f82ba2998f725438dc67f9552f40d820610c8962528488f4dd811e7de9ad5081c312223903654ba52e081552f50394820fa95c9081c2061a394a1129c06e96f42071b3988a780896254e9d9a0819ade1298d8e7af9ae254b42076d482067cf588b1b384fa6229e1a90c9d9a748a4ca503588b67e9a026d49f3e26589629739d2211395c90c4d0361b090361b1988a40d4207081844a1109ebe0c49d21622c69e528988a5039482786a58d622e1a25c5d462622937554bc4467484f579f59ead223dfde54b90365428f561ae97167a89b863d5888e528a1de78090c61435b876e194d53d5cf5622386ce061a1a25fa5b8723490d55c5cf565c5818686886ba5fadb864dd57173d5888e09586ce08282a6503a2da7af8c825444f572238f565fa9ea25c586c25289462622c5d679b57eb37e892267ea7c682e86c650382a2248877a0959b520a9981a7109d22110844e78095cb7dc9d993d5c6c667e9a0207ca1a2))) (q (q (ReplayFast.packedGroup 6 0x4d809e36580ce66884e677b9df66639dfa33c8bfa9249b2e127824a29e8aae61844e7015809e03380a21ba85ba1d78f9a3cf8a1a1088bfa1da9c9a924885e1399afd286de9a728805a03887bf1e4879e9fb9e89139df16127964d033c09e7c580ce77b9df677e9cea1be9b2e318903277a40cf0159f1608186fa7c58c6203342c76bf844a1249411027c0567c587c213982c6286809e7129dea77d9dfa0168b361c78bfa2de87be6cba3ea6ee8f924288da277485761519b9e771862e97547bf66399921f09dea7c58136035849e7d5a456092807e86486b62a08a7a6e78682086982e2f880be8699549027ca1a13980561ba809e1ef45bb7ac8422729409f1ba93e27c59f5601f801604d8ce6027885e2f885b9286c4e60c180d60f348e30b69f2a9e147bf0c187be6d293467ac87b68fa47bf1089ca61d784461edcf1a3f0870213a409f7c5876a7ac809e2fd849e0fe476b1089ca62fe809d16ec91293ba009139c05608187c27c586fa0339c4a16e9b2d033c6ea1399c967299afe71f805e03346fb04d80c21be42070819c051becc8a12590621a981891bacd1e3419eb1033c09a03344e713982cd16eddf6774809a01682260378f363de8a1a15185ba77144e7026805a1089e627ac80cf1be844a03384e90b3db2e1089b49081dcea1089d19033cfc63cea3e1015c20603382ce1ba90ee2d79ad69279eae015834e0dd82fe748801695a405708182ce1ba805643b9ad62068852927a35a7a49eae0e984e62ca89a6748903a2dda44d1bac0ce08198660b380ce08180561ba9ad61ed9d9a41c9d2272b876a6d48ca67ab8b761efa7923da476b3018d4a123a5e6a34869e78f8c5d1badcae0b380561ba9d221da9ea2028805a20688527a48b421e7a6b51edc2ce033820611da4711badcae01680ce0b38c060818d4a01584822e486ea33487fe1daa3ba0d0834a0ed86aa7ab9e6e1ef903a3e1a7fa50d85761519ec26fa8f22793476b1ed82cf03382060159eba2389eae1da9cae0208c921da9cae0b39dce6b542cf1da9cae2068f4274882ce2b69ea10b3c2fa766881a2109e920b3844e3d59b512b6cd42437902e2698ad93d5c48e3579796a09869e1424f4303584822e483a60d09f6a0259e929f589a6017a3b5238c0ce0819eba9279cae1dae6f20bec4768e140cf08180567af80ce0be90ee6b5876a7ab88e274883762dc9ad6206884a2149ea27a4a7d633e8b2a0fbc3ee26948e308180ce0be83a68d6476b081a49e0bec0ce7af805672b82fa7ab876a748884a21487be7a89e9240e8cfa1e690ea1f747bf2cb881a21288527a89e9201a8fb91dadebe0be9eae2dc9cae2cb80ce0818056206876a766884a2149ea27a48cfa01a879a1cf902a40e90aa43a8a4a2ec9b5239295451dac8e203342fb72b80ce7af8206015881a35a8b460be9d221daa81221288527a89e923d09ad61ef83ca83d850671b84866d488664f54f432d0806a0d680a21e7a7968f742fb2d18d6a7af881a67e9a027e683b62e29cbe6d487920be9d9a115812a21288527a89e92219806a2d0873e40a8f463d09ad61efa43e89281fa7ea4f430268161238c20611aa4711dac20603382fb35a8c1242f40cf7af82060159eba03382fa766841696642fb7739eba67e9a0272b8b3604d8a86092843211c846a6d49d2202a82fa7ab8cea0d797850bedcae2a1813667e9a02092846a74884726d4843271b80aa2cd8bfa206a3de3e482fa7a48f422108cf27a842fb40b8b7a0b0871e01a9cd24288f5a6ee40cf7af9eba08180562069ad603382fa76680829279eae2c88cea2388c921da48e39279eae7da88420e99ea274887aa90a42fb6b59eba2fe8206015881a0be9d222389eae2c88cea0dd876a3d0d9fa6808f41238e49e08140cf6b59ebe7ae8bfa081805620699fa6809cae2cd841676680ce748835a2389eae33a876a3d0c8423d09ea29249b51238debe2de835a7ae8416766805a2cd8bfa0158f566d4845a6eea3ea3e48f8a7a488427a88cf22384f8b40b9eba2cd82c22fe881a1c79cd24288f5b24f8dca368a0267b04f57081805668099fa3d084720528f565b54f4311c81363d04f5711c814a786884618d40cf7ae9cae1059d9a04d8b366b59ebe081805620699fa680846a0339eae5518f421dadad61da9e91033deba1059d9a04d820611a83fa2c18af22b882da7af805667e9a027e683b69149b52149834208080ce7ea8d827a890327a48f432138249392c47e0ec80ae8bfa6aa94a479743690de3c6902e0c580021cf42071e582060159dca67e9a0270c888f215883e18d81c51e5c79649584a28e147973928f427a89e027ae9eae345879608180567af8bfa4959bb2748836a11188e26d48a86127888d3d0ce4a1e5820601588467ae9eae2c89e023459bb2495888e7809d227ab836a127958a6d44e4b1e5a44a0814a6702b8115126cf5a2694207126a30608147b72128055126deba0819ad678092562999ea21eda3861268432748a3da) (ReplayFast.packedGroup 6 0x169a1bd40edf1612890394d1ddf24d0cd0e34c532f2fba1562489dea77b8d1a529881e5c4530b0d69a91432c0aa5e1503f3779f5d3cecdd216f4d4f35383520da9c9d353dc060e09d150c4c09e0158d4e0c48a86835871a40f982e9468cca34c8f3a4328bee247503f1c68d32138a6090c4d03e99e8311347dd122079d0d0c4c0560278d4e40f8312332891a1a690ca34c4313347871a0c495f234c8ee613493cd347e67a1c68d1d495d50a4ec90ef0ab9379347cd1e34c443776184367444d33542a4825294d1f3478d323cea25a7a650e352b8ec252a503f0158d4e40f50cb3478d327a6503f7f78fbb1c6982d3cecd1e34a9ea5353c09e0158d4e3ee8cba8e18cb23ce8cba8e1878232c4fbb40f82f22a1903e0548fba8e18cb20bf9f6a2b78ae27c08ce142adc0a38a503f7f5903d41ed41a5058ec6503503f242870140ad3824df8ec64dd4c8b322873a6414d4f027902a3538d9e2f98fa632e903b8e19f15353cdfa8018d4d40de73a5994d4f353a83a8e0502b1c690293a0caa63a050332b8850140ae83a1c08055404e10a7cf4fc736e85311c0c7023f0e80e52a4fbb1289f1510ec43a6c884366c2443b10e9e0d3e2e1860f84f8701d989d3d6d69a5ae8ee25b14f434c293423b8932d2cdc2021704b332cd8b313cecbe63e94f2b2dea4cd1b2d51a5458ec6542409f027a3da1e0432f396a02e0cb832a1b24dcb529951a3b29515350c73a7a24cf390b97390ffd6c60ff96b9324cdbe37e8e5238d8e2a278a721264c98e2648b9e88b4c8b5ff97f52cdd6523b88ed661c4b3360398123b198052b0e2162b0811d2b6ce2a36f8dfa3949ab9286c11604789fe94247831698e291d1c39a0d99d1516ec12e16e46eb5568ec655845bb0208155160dfd2542455790897090e4c5566b2839279745570e683966aa43ff3b196c90dec40e75842cf718843e10e9b4d027c2ce712809e0de9cea0d59dd10dec2ce0de9c4a02783fe77c838a774437b0b39a920b39c4a027838677443637f8a1b50b3c09e0b3837a1559c060d89c7d155c2ce0de809e0ff9c9e0e59c7d0dec09e0de835273f809e0de838279783ff027834e7c58b8a124a4150b8c2e2690839a72742e30e0837e6b242cf02782ce690839271f42cf027837e0de9aa9081d6da0df8352698409f0159f1604d809e0b8999277d998e77e9a922fe8cee0ff82ce77b85566cba49208184921d845570ff998e66485567c542cf0ff806e77d9dfa7128b3666399927c581362108836211876277a806a1d187820b343ff01b9f567c542e30159f161ba83fe36582e216e85826459c9a286a6c26479afd160c5ba0159f160ff8d960b886ea10899e61609e99286d9a2155c13628644eb7f8810d0ffc5ba01582e2210881a1ba809e7c5813666883fe6459ca27258b321d885561249afe10c8bfa7018b7a13aa3e9155df1604d99a26458a190ffd9a221188362109f1604d84226799ace7a2806e01a8b421d88ada12482cf0b399a204d82066ee86369e183fea388ae22c082727d6a7661554adb7c5813666884226798a1b12787611f7cb4201a873e9ab87dd1edc4468f742e30279f167d5806e69084226b342c72dc8b7a74540e32e58349027c09e0388d960b19c4a66399927c581360b887461d8ca8609247471279f150b8ddf677e9dee33c82e10b1c5ba03887467269ca22fe99160159f1602786ea66881362a1824a0b19c06924849e6bf42c71ba8d967c586fa0b1474703880560278d961ba84227a699e67c5858366881362a1824a12782e30b3a6c264740e3027881a21080e27129df677e9dea2cd82e277c87a616042e3038809e2119dfa2069c4a77d8bfa1d89b2e2109dea1c78b3601682c20b89cea2dea3ea6ee8f9240b90a21d18da2372893e8099dfd0b8c09e21180e20b84783124863691542e366399920b8476b1cb98751d8d98e6649f1604d80cd038c0561ba809e211884220685ba038876a7289c966bf8bfa2cc844a1d89c062de875e13acf923e78f1a43290123f08c4e3258eca13a476321199161d8476b01584220b3844a1da9d1a1ed875d1dac84610899e61d8d9a20b8df1604d849209240e36689f1604d80e264580cd038d9a27c5813610899e6033c49e092409f03580567c5809e033a0120b89dee7129df677e9df21ea805a2cd953a43a8f3e74280e2081809a1da9b2d0b8e01203585ba0b89ca27279c9a2fe8b222dc87aa8fc90da3c690aa1d782061da9afe112886632642e3035805a1089e9a7a987aa2cba3f274290ea0818f3e0b8876a0b340cf3639f160339c4a77e9df62cd9df20359f5601f80866e79dea1e9953a4379fee56fa21686240cf3639f1604d86ea16e80ce7289c9e2c887826bf844a1399c96021870295484ea3f19eda4388ae254e87921d847837289c9e2c880d67d5808672587a68fc90da3c6875e081876b0f88f29033df1610880ce7a944e71e98781033cb2e1089f5601f80866f89e8a1e9a3f243790ea7fb8f3e03a409f0159f16)) (q (ReplayFast.packedGroup 6 0x958ad1350d5b25a88ee23b296c12a3c556a0886ea337448f3548e2a12382fa3caa7ce10c8b323548d5e33990fe2a38dde6f38d4143fc4322cc8ce62d88de2350d52e1478d4252c50fb6909ace434c41669f504740e9c6a1529b6d40ec54615d9bad3fce52a4aba7e939bdc26701844e6bf46eb1ba932136ad53a7a64d1f3479c9e690839e71f4d1f34783860e29ac9347de5e0e39aa9325deaa76284566d14c4771f90467984ad37fd9bcd1bac3720d79c7d0cec33e0ce8ade00582fd147d826641410f0438312020851e13e9f6d147c10e0208312055812e9f49f56015851e0bc83a613c9336155451f0c4a49e0b4851e13f83a6149cdfa36f8e2a8528b9e554451f0c484eb02084f27db407302b807213a431f3478ff1067c33a0cf802a91941274c9a0b5043c0560c485263628ce606786ea10c84f2916810e3a386be1ac84863ca847a7cd8c362b480aa01ba046055811600e81261e494b255194da2c8871e2dda14e7299c262fe8c9643f90fa39b90d21e8831e36882ca147853e71a4ad33ca8c3602a8d1e2b49ea60709ca130dd342746410f1498d8a916a7ce9f484f613c84323398b321218f2a11e903a01b8156045810e0498792826a1a21b485fa52c93423128c3631195b25368b762ea835e4369c2636a82c9536dc9e1059d8952cdea6728a14e746503b2cc903a52c8911322e1d632254b338aa7ca32289e23788e3680d89b29ef51e79268c8940ec79223e934231295b2347d55a0d7837669048fb7ac9ea67289d8e6b39d1a2cba4291bac19e0158312149a7d29f3a45a34784fa1ba91e623e869236fa4be0ce9a7a424903a8f248fb1498d8a91684fa1ba91e63ca94b201b810e045a09a23e833a4cd940e5368ec650654db86695f952cc52613e94b240e8cdd52ce45a0d08ade2bd94b2a2b54035318ec652f51e71a3833a4cd89611bac4fa1498d8a916812e5008e3a055868e479807e90c869e2589a2a1ba9a325569322114835e70946eb1ba955d40ed32255683720dda8a13cad5f26d24d1f0158312149a45a9f3a7d206784fe40e8d1e9ce8dbe59986c23ca9a7a84e4f2b37e8dbe0d38d8a339964a80189112b4d33657c934253680aa2b48b223ca9ea9592ca463a3981a97e878680b8b1e5369eb27639ace9379d19536d33657c934202a97867aa9aca9379d89347c5564cd8d1e27d90c6a2b8349347c5564cda1be0ec8d8a9f28d1e32289e2378a03638d503b1498d8a916812e5938e3a05588fa095807e01b80869268c8a8348dbd322cb3240e9ea66b39e8a1e98c8a5ff94da3b2985940ed546312903957cdafe1059b21572d7fe52f55b35af96ce3b5969d564da7e6b48456687558b1149a61558d3de4f98ee24f3555b7279aca0d69d1540ed03a5364ff724b8ff5155c556909941552cc9e248d540394a88fa9fa53237459c060e29cfd067c0560c485263629f5601b808606784f6052a456916868238ea14a4b5c8ae4c88911067c46e067503b322873a609419f1498d8a895a45a7d5806e13f808606783da347caf20d292d6a378912263a7bd067e456098a2562c08ae213f81367cc814a7d5819e6f98de686f489f052a8c60509562031889e1a08195149cd823398d1e7ac9e9a72885267638c0250084fa13da45a9029d1a114903a91684f62588e39500dd8e3008d827a68ce652c847a746848640edb4a924835679845273479ca23609e9a7ac8ce604d9f56916806e0219ace7a2879e40e84fa13d8526895a4567468bf6558835a9249b4940edace72894b211a84f2746835a2f893d1347cd82347903a13e84f65009539552caae50354039168be29fb95462078bc20d093425528e3a4cd9401552c68e2ab96a940ecd1e40e94b236f8d8254b8be29fb4d1f40e8d8233981367d5a45a01f806e021955a13e84f6149a256915814a2fd86865588be20988d1e552958a20794025649ca66b4835a33755931169afe68786820d682368f2558b7259e8e6b09b3e0d6a491558c682062554b6769c9a7a19ac66f79be60d6821a08d9549347dd126989d0e347879e611984e3b19851556c46e52ccbe613f503b2f890394cdd3367479cda1159b0940ee7ce3609c1a6f4a7ee3609c1a40e952e52c533755693361149b4d54bc4f62cc953a207954552ccd82706903a9fb952e52c953a551881e500955a1148416729555b764845a6c855477258416760553b7618416726552f3609c1a40e8bc22f9a45a0d0934152ce45a2918a2a8bf812e062889e26da8794d1de9e1169b414d0dc064cbc416736503b3089a963978bd29bd4b8f8ad828d0c4dfde027c71a52c80560c4809e77c934277d409f52c8b8e015809e0c4903a77d982e3328fa62fb891e77b8d1a34c4e6b6a49aa26cb4b8f1c6809e40e82f2015809e0c4903a52c982e77d8dfa4d1a38602083ae0f19dd26a48bee66399924cb814e54ba88e2e380be26f89fe3879dfe39a82261bf95b154bd70657c8c3e5cc54b3027903a52c82f1536d7fe61554b340e945f) (ReplayFast.packedGroup 6 0x1c8c1e1494073043819e241972a027808e13d84fa015814e36a83ee2b485f601c954a1d98c3501cd9be8bd80722ab86ea49c476739b835e1bf45f70438c360fb8ad22dd8b22067890636a8792027808e13d814e33987e243f831e20e8bb24368f1a17d8a8e1d990ce1a781951d9c056027808e13e8cdd0fbcbe2067c09e02384fa04381527db810e027808e13e83ee13d87661f7a45619e819d1f7c14e05484fa95f84f643f8ad21f78d5e2e4a43612c8daa0d0868e3ca87aa23793fe52d815e4e748df1ffa3b91f7cad213e8d8a21083121e98d1e4f44767043814e0158152027808e13e83ee95f84f643fa4521a48cde1d980da7e790291d9d40253243ef027808e13e810e0549f6e02783ee0be8d5e354808e13e805636a86ea1bf43ef027808e13e810e0549f6e027810e02384f613e80560538152339876636288420fb8116047a52a0259a5a1f783fa2b88b0248d47df30d93362b48b221ba97850fbc81a43f83ee2378762652991a67587de67848df651991667499de1f7c7a61f7476713d84fa0548a863398d82237811e94a8ac6052a456216a32e1d94ac736a933655248df05381522a190fe23783fa052a4567cc889e2fd885a09887666f9994a91a99f2676a49263048df30d8daa2ab93de123da720d69c7d0fbc81a0c783ee43f408f027848e3548d5e02388de12090722ea84fd237c08e043809e1238d5e35481522378ac60ef8bab852a8592b1c9f67da911a2b148df023809e1238d5223789f686c48df015810e027848e0be8c363548ad22dd8b223578daa02387922a1881a33989f62ea90ea41d932213c8ca2042a006a2b966626789aa0958c16338885e2ab88dd328c9f60d38daa339a85a3fca34e311c0c68bf408f043809e1238d5e0be8d52015814e0548ce640d834e13c808e0e9907236a8ad243f87aa5728cb623e8f2a38aa1b22789aa28728311023c09e1238d521e0809e40d84f20d3810e12382fa35481523398ad230d8b222dd808e32d8ca29ce8bae59986b64368f1a0f6a7ea0448e2a3118f2a00b80967dda65283a89531679d59023c09e12382fa015810e3548ad23578daa40d84f25ca814e0548a8657287aa1e690fe0c4883a38aa1ca0238b62254a8aea37952e8528a8622886da1b38ce20958b0a536552f8b999bd4d1cc363ca8e6e1139b5940dc10e0549f6e123809e13f8cba1208d524c88055123c10e1238906149cbe2362448f043814e2a1881a339809e40d8d8a23c8836210818e123834e13c85260b583a60ec90fe54b8b8f2b48312126c7a61264527027848e13c810e40d8d8a20d88f24d1818e1498b8d54eda7e5629ad1149c2d21494b8f0b4818e2a1953a0658e2a0958b8d4d1c09e12384f20d3810e40d8d8a23c818e20d814e0548a863399346551a7ea03c95520b683fa9159f1a013953a2b88af22c0893a2a8a441554cf2a2b48c364cd80aa52c554712390360f65347027848e13c834e043903636288f2063883605381523399346044a78e00c809654e8aa2a2187622b48c364cd94b154ec14e2a18056155933654bc3fa9159f322b8826289e94db38d92ae26a987d52ccb225e15347027848e13c834e0439036362884220d814e2a1881a33990fe0fba4567cc826289e814e0fe8ae24ab87624d0caa659952af26796310fbcad230d83122c88b761e983ed123c09e13f847a4ab810e40d815212381167db805627f93222a8a88637ea5094c8cd421bad3221ba9e5e0d59c9d123c10e02784fe40d8d8a21081523399f6e027846e121848d4abc09e13f847a043811e40d81524ab9f6e0c752af02784fe0158d42479c6c659950372f9903543fd8a6628876243e503702784fe11e810e0278d8213f90fe40d972a927805647986b247990f60b68b0a30d8c460db9191479cd4269c9c7e0d69cfd43fc10e0278d825caa49e0548056045811e00c80b607d80ba43f8766845892e25490f63848d4226f99c691b994943fc10e0278d825ca8a862168a3a28c88022f489fe5d050d372984167645037027a49e11b90f9322d346744448f0c4933612348fb030a2fd123cad230d848e23e87a66b3448f8f590d269043135519e89043c10e51782f2043c0560c4810e12384f613ea45a8fe8d5e0be8daa13e8d5232286fd3fccc362b48b223ca8a8e4324c8b0be86ea2b4448f0158312123810d226db460d79afd1bfcaae4f7448f35482fa12384f291686fe41c8b920d2889a1b09035226e8de43189e232246ff35482fa1238ad22c88d5e36a84f20d38ce630d889a32d964e3ca80aa5e1844e7588aae1bf94a12c8cb222cb9ca12b4d4da7a9489b12382fa30d8d5e36aa7ce916a7d213c8d523398b32155889a01b81567c68e2a04b8f2a39b844e65e9d8e20795469f28b628018f5e5ba489b1558daa0d38a8e04b964e055889a01f8086a1691e52a3cc363caa82239b844e2cb9a7e1ea9de5123c48e32e84fd123cd52350848e41c8d1d123c2fa354848e38a8d420c7806e2a3a5e696f8ff2))))) (q (q (ReplayFast.packedGroup 6 0x230c952758475f1118c9e1d748b75038ece50647df02c912d10ec43aa23478301da575168d3de4f48cde2308cb64f545273848e1e82a8a190dacffa0da83666b243ff081930a712419f06783fd0fbca8e0fb41830608f59148c46e13f431327da8327f6a2190becb122c2929e4a28ee24a6429f247a5a2248419f9d095565b041830608ede3b996bd060d6963b6969d043c47a143409f1a186923c9407338d89f6047406702785f601c80560278182067806611a82fa14183b61e04067027805601c8066060819e148814e206852641c84820a790fa141810e3ca834e0ed88420268ad20c4805e1e9a3b62694527015809e01c818206787820ed847a1414523144850a0ed84821e0419f06082d6019814e2a18072027819e11aa256052a4567cc85062b88b06098a27a0ed94d9067c182019814e0548072027819e41c88b50a7d2da1a38521067c1820b5806605381522a1809e067a24a39280b661b9f1a7f8828d067c182019881a01c809e43e847a141834e0ed8b8e2b4a14a2108daaa0ca7b1060c0660538a86015809e060829e14982fa9159f3206782627d399e633b99ed149c29e027806601c8182141834e01581522069f3630d87de35785a20f28ad21498e2a2c88b7634388423d59ca27639b4a0c48f6a04a80aa1c7806a3e48f7a40b8f169fd9cd20688576151893e3fc9e46078a8068a145a3027805601c806616881820a787de14183da2f790fa357814e05482262378bae27fa2227be82360768de607d8b122c3a0dd2ebd37e3b69375237d0e640aa19e08da8ba9da47df0158066027807206085060a7878235783ca43e85a205382261f780be7be88de36f869e3958e5293f9b7a3a248df61795ce3b095d11f7d3365038eda505429f027806601c818214185a21f782fa30d88de0f6850638a82fa3578ad22c896360d3814e2a18bae3caa7ea66f829e1ff82561a0869e9719e3e89e92ae81b4baf2dd8bae4368f1a02aa65283a859a1679d5a8a18bb736d8bab7d6828d237c06602787de01c8182141814e05483ca22dc2fa35790fa08991fe481937a27fa18d1f7c07206085a201587de91586861b247df015806601c8d5e30d85a22a186ca1a1869236f94662938e52167828e8de9d5a71a84167914183027846e06047830388781060c182168809e01580721228ad203884ee1ba869a0ff419f67a8cee67c4183060848a027418322d85a202784ee0198072015819e060869a01588b6168809e13b87dd22dcc1e16841831f481811e0dea633b9ea9060c152045818224745a3015806620680720278512142846e0d3843230d982e1688f2a02a88b62a3876a2b485262c88b7633d8d0e21083167289eb27a28f9201a8cca40ba37e247476b2f787822c38732330876922dc072015982e10c834e02783ee3d088de1e0cbce2f7848a59c4067019809e17de49e1e040e333d8d0e7ac406722d85f601c89220198baa91690c603892212eac8b6027807214145f7015809e01c806617d8bb62ea810f06785267e683b6043869290d4bab027805601c80662ed8bf60ed83b22ea8e2a9f28d1a8959f562b88b0201f8c1b9268de52fdc09e015807201985062edc48211a847e0678daa54287427ce8fad17dc06601c805602785f69f1847a9ba8bf517dc06622d809e01c850e0ed85f601548b7019847a02748a301ba57d227d50679647675968eda598410f2df8cda3349e3e306a1363cb40673288072015809e043806e9f3a7d291685067d581567c6834e0f28c3604b813a3578ad21d98b222dd889e9f1892224687c684b8e361e48a9e2678dfe37e8bb633490da4378c163c68f7a0a0831601993460bb8e6d227cad22c8a14a30d834e36a852622888b65e192223ad9335043c056328807202785060f68bee248a7ee043819e0be8daa43e83121e790d5043e7d29f3809e3288072141810e0f68bce2fb89222f7805634682fa052889e59c88a633c88b63224d1b2488daa3eb9509328c0720278d1a248891a1de8ca201b8156122a501328c09e01c8d1a32882fa11c9f5684b807e9644ca3043809e01c869a328805613b8cde43e8c360d69ca26188c423b394e11f7c7de3374ff36e29b6e1059be1357dd62798841671f4d1b328809e015848a0674ca30438c1f01580721a686c92fde1ae60b4ac77449d861149e9d2a3ca8e3b78ee64cc4a8f4c08eda4c3410f0278072142810e01c809e248891a1de805660b8cca36f8486606448f123a89673f448f1239a420d59aa91f7c7de33b9ca2746835a6b347df7479ca60d69ad1043c09e015846e10c810e0d3a7ce9f48c3636a87661f78526237d4b22b447df01c805660b8bce2fb8bde22d8cca59c476702880aa43ea1fe3ca45f734c85271499e9a3439e95149cd1a3499ea50fbd33e4ca8ee24c1419f0679e9e33b9e99067cd023469eb1043c072144809d023c0c2595407301c810e0678906027808e13d84fa0fb8d8a89ca43501cc10e027808e13e81527db810e0678906027814e) (ReplayFast.packedGroup 6 0x263c0668d6898d291c1820c380be0198b920c98cba2918d422b1e35a0b84a4702f80661a283460058f96263c2e2337432701981820c3a35a0b89f91060c30e02f82d601981820ea83fe852898e1c6832661b8d9a21289b226ea0369ef89127cf908259949b3871a0063e2432738a83260b58d46223a8a6871a006424498f02f80660ca82d61c684ae61b819e60b418302f832a0c9830e0b580661c684da2638d9a21281820198d9a21280be0b5986e339834e1c099926639df239a9dea2d680863d78ded060d86e9c996722918b5a06092d5136c71a0d7430f0c380be13680b6226c06e04544db0c38be202f82d60198d3e61b90f626c8d6635a889a35095ca3f084da94c88529fb49b3019830e35a87191d0c742542430f01980be2e28b460b5830e12b986e26c430f019889a02f8b8a2d182d61a2994200d830e59c813d0c3d94200d8b8a2d18bf227d82d6301830e8f9a03671d489b2f9889a263986e02f80662d18b8a0b589b359c982d263c4ae02f489b02f83b61c647d721289211dac47a02f46eb0b58b8a2d18bca2fc46cb7299afe1159c25006cc122d78019126c81a214849a10d45a31da8cf67a744377a39b3e1159d810fbe4720b3419f0ff9671060c98e26ca39d02fc18202f83ee32d8cba1b2a7ea0198d4634fa2fe0319ab21f8819e0658d4a0da889a91c869ea0785a210d46cb02f80660fb8d3e352836a226818232ea47210e93be01983ee02f8d4a0da8ac5067cd3e352819d0fbc3ee0d7cd320d7a4822f7443710d9ded0fbc71a0fb8506019871a02f8c0631799562ba9a462bb96ad0fbc69a060c1821c68bf504fc13e1b241830fb806602f818212dde3e44841830fb87d6060419f8c183d5060c0662e08b5e911806602f83ee1ba8b7e12d81820674b832df86ea0fb80be0198c1e12dc4b66e54b7f0fb819e0198c362d78b7e1ba8b8130dcb7e1ba83ee307c89a0674b7f0fb806602f8c062d18b7e3318cce7c38c592e3c11e96f89f601e87d91bac0662e383ee8d686ea0674bf70fb982d2e3c3ee01980be3018b466e58b7e3318cce9b98c592e0c89a91181812c8d27649e8ec649c4ac734f83d10fbc06602f8d4a1c680668c183ed264c9e23778e250fbc06602f8d4a34f83d20fb48b70a99665224c2565bd488f1cb87325a143ef02f806634f8d4a2268d4102fc3ee01980be37ea75207143ef02f80660fb874730485230ff8c5d0fbc3ee0198746148884a366476700aa265148c06602f8c1214884f2895474701980be30483fe31a452302f8066304852213da2550fbc3ee1d18fba0198be68d6474792783ed133cec25e443ef01983ee80080bd0fbd82e02f83ee0198d6a9078c122d18c6a2f0893622344bb04da0550fbcbe6350431f16b9222044420708183ed04fc13e3b3831d045cbe62f881150dae30601941830da818273a43ef77e8cf677c42073418d2a7aa41830da874669840bf019a30602f871a1338dbe3948066302820602f818212e83ee1d9884a7068e8a0f4476737ea172961a3aa27da2d24bf44cf13380be1c644cf60b820702f81822f983d102fc0be1d9806636f83fe430413f5478eda0c740bf0608766081806622d8c66133884a019982e319885620f812e0ff8c5e3028bee0f280be04f88927be81962a989625598ac654e99c20899e3922dc7660819336227c8b633c420712182051dacd263409ea9081d86e06084ee1d9806622783ee1da8205227c76606087d713b982d1d9c06635d9c1a35a8182081806635d818213c84fa1558ac62ab9bda54486ff3b2950d133c3da852a6ba9fa420737e83da0ff8e367138991060c18208187190ffcb5684043631d9965d081c362141818208183621a6819d0d8c182081806635d836213d93bd0d8c6fe2b14207060871a08180661ba8b4684690be2128af22c28b0659c889e2ab831f544950a3b0950d0bec14e0d84207081871a06042070198d6a1ba41830be81820c782fa12e812e019a41e081889a2d1806e0ff85ee706a52a96f87d60fb982e8d7804e07b8b8259c44bb10e84ba57d43ff02b993e10e95f50bec31e0ff82faa078b8e4f38b2293142fb019831e2268d667068b460ff82fa2e384ce3f091c643d4b8f73a9d3a1149df90bec5562f082fa43d43ff558831e019889a35983fe77ba282744489b3539cea4c79df10ffc31e08184ba94a88b27fa42070ff820673a431f13f84864cd831e57da81e0198d7635a8b8e8ef8bf6219889a6c24bf70198d6a35da3be1558aae5c6a2ae229431f0c785112f7cede5434baf55a8c990d7d4a23b694a90c7d3360198d6a0c79b0a6c89b4e6bf9b462de8c022cb835e2eb8e8e3504baf339958d0c7c31e5584b233b893e50c7c06635a8d760c7806e8ef8b8e2198aae47c8b2253a4b8f7479eaa0d79ca52c8e31a894803a05542cf0b3a0290e7cb8a2e59c124888f890e4c39277c9dd20e79a910b8c2e27129a920e39df1149c5268054a8fa0c95c9269e09a7048349254d56a29248df2589389)) (q (ReplayFast.packedGroup 4 0x698b60b88b8a2d1a40a914a40224d8e0600a80ca62a84023878529027c10e61b819e06080be019835e081809e36f82ce1ba8ac60d842070fb889d043c18206780be2e4a4360198c060818d4a0438692334420702f8182067a436019820634fa09a0c383120c9c6c2599430f1a483923374207060819e02f8b9290d80663018cd21a4835d067c30e61b80be08183b60b580660ff819e13e832636fa1b2293966e0cb4327081819e13e806635d80be0eda14a0c381821558a8e91c9ab25648c961e98435067c0be01983fe0c3986e0b583269a2819d0c9c30e02f82060ed834e06080662278c661d19592325884a16884990c3c06630182063528521081c182019a4720c982ce61b80be0b5870236f8c0a3948e8a0819412366884a0c383e11c0c182019a4720c982ce41e4327019871a0d78d3e8c183e10c4c0663518d3e30181820c495ca1c09a9294d9df1060c76a060430f2d78c69060c30e02f81820c980b6244a0c202da09a27fa8ae0d1491302f830e06083262448a4660b491302d8dfa2444a4702f832602d81820c3868a0d18b96244c5ae8304327060830e02f806629183263668b5a8d6884a0b88d421afa7262e6981a64e89112d6c1821a6830e) (ReplayFast.packedGroup 2 0x1b02f806602780ca0438182067801a13f806635aa4be1a4869e0ce8d1e8f2401b337907a35a801a5648c960e3a35a1b2401b0068d1d032c09e0678182141409f043986e067818202f82d6019809e03290f62b1a4720b393bd081c2ae4d440cb61b82d6337907a0b38c12))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,55399466),(4,7154040715702963204),(6,4619580256131547708),(15,21380776500),(21,34409087036),(24,18151620497417),(25,17623920244796),(28,9024135428649097),(34,44124825),(35,14179611004559),(36,28507736741),(41,2002134881976193540),(47,9022617694044732),(51,7826077119225482),(52,6978554304994439),(56,4295743293675065916),(58,18151616032777),(59,1182883431013940491802),(65,16589229740677),(69,16592702606468),(70,14934711012484),(71,26887663753),(72,220001),(73,9024755130260651),(76,17209723298955),(79,34154332289),(81,4511425704497862283),(82,53304491),(96,4619580260562305596),(99,105667),(101,27694546063),(102,211743),(105,14317711826952),(108,2310084218940549592243),(109,12252775786643),(112,2021310158606191110),(113,62223531),(114,5858800835745556996),(128,6838365632402564),(129,11977615498271),(132,12528190827145),(136,10351840919839271),(139,10911011033341481),(140,8667952042027657),(141,40183944),(142,13833189533829),(146,7826077120026250),(153,41756302),(161,8811376984816277),(166,19657937923086),(167,4331844944099613831),(169,21381065870),(174,8459669897003089),(177,8175715895529020),(178,10492234943714826),(184,4185967232827815977),(187,10280715587439108),(188,86181),(189,59855013),(190,3699790403674115204),(191,30645766788),(192,59853444),(197,10351220965264902),(198,12674429056479793),(199,4620357339598621828),(201,17553581764248),(207,15829952975015),(208,15828877659782),(209,15829951401606),(210,15829952974470),(215,32271073409),(218,17622300183100),(222,6626358909235249),(231,9023097120575140),(232,2731128867670863398920),(252,25010198154),(253,33737497771),(254,31452649098),(255,67230437),(270,3392911073898690607),(279,1182883747329690066463),(281,5444222416819343886),(291,6626091433228329),(297,22588497545),(300,32122162831),(301,17487022119598),(302,53565065),(307,4583547402375708724),(310,9023722043302017),(311,16518488293425),(313,2003297341852884489),(314,32392961701),(320,116901),(327,8952252177908308),(328,34422774506),(329,620072382411264939074851460),(331,25012299410),(332,32529542323),(333,32528492178),(334,32529540754),(335,16655125669522),(340,913061685816821011471913),(345,4402949392941738532),(352,32262905952),(353,16792832002101),(354,8950049123413134),(356,548644650502140644844564),(361,125605),(362,16792828323893),(363,34424344729),(365,5588619080542999071),(366,53561999),(367,108628),(372,15285306875051),(378,7893826718958137),(379,16039733695110),(380,28506688165),(381,67199653),(383,34276720281),(384,21585984250922),(385,26267918565943),(390,8353980148447931),(397,7826077127374507),(446,44912271),(447,15410510217281),(463,11406618723912196),(464,8459670166495313),(466,8318177033165513),(468,55939717),(469,14664806508676),(470,14872049166469),(471,2021522502997528073),(472,7825389254170250),(473,26883462793),(480,32927468169),(483,15833181032070),(485,1705716888382521411653671),(488,201515),(491,1551209559028920158818886),(492,605507100067750834626568),(493,10351839843208710),(495,1116631217201213914511369),(496,61186757),(499,2255782325351905339),(501,16524542845640),(503,8670640303837831),(504,15970888681608),(506,1097585026463819270525060),(507,8812409389685437),(514,32408182473),(516,4511883240118236299),(517,4313266564174263434),(521,14677735074206793),(522,11688991352199753),(524,8670639898832007),(538,11759150178276422),(539,11758256689549838),(540,26199333860462),(541,41759284),(542,11759150042745870),(543,30255718093),(544,4511353542591983236),(545,2273262788112292355734),(547,54625934),(548,34141727899),(550,32407622278),(552,26887671433),(553,16383207117966),(554,16383207115918),(555,16383071587470),(557,7894514196884622),(559,605636479794780565183002),(560,3392981428392973351),(561,1182883749597433589273),(567,25949658142),(568,8847113526531722),(569,2021137678232226313),(574,27694550671),(578,63292109),(579,63292105),(593,11970670340647492),(594,11969020535539732),(595,11970670340647444),(596,10527769230595599),(598,15147331848357),(599,4511584128113225),(600,50675246),(601,16799419706004),(602,2310319821285005871),(604,280906033026692135968860692),(606,2310318100881637935),(608,7588219999861902358),(611,620171644593503622930694716),(612,17625267425493),(617,9023165571084934),(620,4620357966539870884),(631,31327604361),(634,30256766665),(640,11759151923371590),(641,605636407738285769908271),(643,16590435610281),(645,28104034969),(646,4439367421914059396),(647,7444245549811274778),(655,20217631886863),(658,12885122160547343),(665,13766481482372),(677,7444350964144305695),(684,1182847227120903550517),(686,17622441762509),(687,30256771280),(688,34418806921),(690,4512202601304635),(691,24754071572520),(692,4259573764684042300),(693,9058701609640652),(694,17626474074340),(712,8952246264726056),(713,34556715663),(716,8952251104166476),(717,2272450765371596149892),(718,22280833894933),(719,33077702821),(723,17625263749333),(730,4619544387520626741),(737,28494080651),(739,4186672432639188617),(746,16659690645140),(747,5390253446124837934),(749,16865849075348),(750,213845),(751,16518620176438),(753,4620181354269991087),(757,9023791438336688),(758,48055961),(773,8425243860378778),(774,16868812359828),(778,34558303981),(785,27701107855),(789,28361698446),(792,53578411),(793,63036108),(795,59091664),(797,4403831274281687125),(798,55390856),(804,17626474074277),(809,62773993),(810,12942928595000),(811,2226677025043123094682),(812,16243075667108),(821,1215995218341190040649904),(823,17484855968296),(848,8952249487262248),(855,8316453934626872),(873,7931148401461909),(874,4258729339753898044),(875,4277449768890374298),(879,34426713326),(881,3728498226572526126114),(882,17487009743472),(883,26336352296474),(885,8354875116201114),(886,2217886527369828997274),(898,48846479),(906,67234024),(910,23395376774),(927,6849877466760380988),(928,1163698193149439382459524),(930,8530729726726818),(932,8315629300951060),(933,5921435055055384),(934,26268053337198),(935,26268053335150),(936,984165112332262958710294),(942,3392973869116583477),(962,32939009701),(964,64311461),(966,199463),(967,3500680253165605508),(968,32932193941),(969,6556823552086183),(971,8460704588861608),(974,28486986293),(975,207625),(977,199439),(980,1025201040409753293830),(984,215833),(985,219929),(987,219935),(988,207649),(989,3392978336688664117),(990,201509),(991,203557),(992,1182883851849460379184),(993,11567329783945),(994,8176541886662808),(995,1024624368480483019780),(1000,217897),(1001,61165733),(1002,55407795),(1003,16520107311697),(1004,213805),(1005,217901),(1007,217903),(1008,17484862259776),(1009,33737501875),(1010,59853461),(1012,6893260624059194894),(1014,26213925441),(1015,211767),(1016,1126334332071501910554),(1017,215863),(1019,196407),(1021,16934843550870),(1023,32274499755),(1024,211771),(1025,213819),(1027,2310248833389190682),(1028,6836922118378628),(1032,222017),(1033,8174891275718697),(1034,17484851773976),(1035,201541),(1036,120485),(1038,3392979916565015077),(1039,34424350421),(1041,3392981027888591413),(1042,2079100287518652014157),(1043,213837),(1044,217933),(1045,219981),(1046,211791),(1048,24472538767),(1049,217935),(1051,59095248),(1054,17484857541166),(1056,27022144150),(1057,1182847718875460561428),(1058,4088820295309897),(1059,219989),(1060,26883461766),(1061,7444104811786046486),(1062,7732335187937758230),(1063,7516303143849202714),(1064,7083676930625537058),(1065,6849983639569348661),(1066,34420674217),(1067,208745),(1070,1182631054821037216304),(1071,32274502889),(1072,33751685860),(1073,34412523177),(1074,2021313870263504399),(1075,17555867407561),(1076,4294053211561056828),(1080,17480550769216),(1081,17487425035950),(1083,16513104921119),(1084,101029),(1085,8988608281543842),(1086,4258024414548883464),(1088,10915890115400217),(1089,1016519721563463126084),(1092,59087561),(1093,217969),(1095,60140237),(1096,32275028708),(1097,12709263508266024),(1098,32936921749),(1100,4439367835577029255),(1101,15147331818117),(1102,8177645568496324),(1104,213885),(1105,32810053815),(1110,26199333861943),(1111,13449174318350895),(1135,8952115813512346),(1141,4477016615448117),(1145,17553581760152),(1146,8495751656227521),(1147,2310315555570870810),(1162,8495265105137817),(1164,6274935719751730),(1167,16588961317512),(1168,16791486146613),(1169,4257668296106602037),(1170,8597929985077813),(1171,30254925989),(1173,16522780684400),(1174,13449172698825275),(1176,4477020381945421),(1187,1182791668381598900250),(1188,2310247732943550005),(1189,9295900658642953),(1191,4367733418490394670),(1192,1201753501491362787572886),(1194,26212352577),(1196,8948049132175924),(1198,41759316),(1199,17347428916),(1207,1182883326286264049166),(1210,7331292323072080),(1212,4294053624697379882),(1220,6904026835096483900),(1221,28329629755984),(1222,28642216084),(1225,34288819387),(1227,3392699685116333093),(1230,7467831050661429),(1232,30123327640),(1244,16035440316038),(1258,1182883854808692582943),(1270,16936052304039),(1280,15420040216136),(1281,7259952758678031),(1282,25140474510),(1293,20081805642249),(1303,34423001765),(1311,16655527532178),(1319,32531375765),(1326,8210557758951065),(1332,4293877703509627534),(1337,13288259743792),(1342,1182883853433364834836),(1344,16792694106165),(1360,3465179634828864040),(1363,4349084184896426658),(1369,4331810379952923802),(1370,188203),(1371,17625267948248),(1372,11971289486223892),(1373,49626777),(1375,16518492283559),(1383,4041780021495364120),(1385,7472301448931359),(1387,13766482530950),(1389,4583551735330799640),(1390,15420046226005),(1391,16520094734872),(1392,2310320025827830297),(1397,2217886527369829000346),(1398,8953343619940888),(1399,4583548983463936536),(1400,21917661238),(1401,67226263),(1402,34419880119),(1403,9019453372170293),(1404,3392699552119420942),(1413,59882181),(1420,9024135444410579),(1422,63036113),(1427,27702418575),(1433,30115183768),(1434,3526685211319093454888),(1436,4620674419475448994),(1439,3392554749162181157),(1443,8949634914645544),(1451,4620287666788324002),(1453,2310320022336858655),(1460,48050709),(1464,25945766964),(1465,29042241183),(1467,13449173378833985),(1468,34289607369),(1470,13483047643028036),(1471,4402843841418258992),(1472,13386914744025660),(1475,3500750622851933322),(1479,2347067212961661640216),(1480,2310249450926533145),(1481,64345812),(1482,31730014915),(1483,13378667732582965),(1487,13449243306270267),(1490,8175373521340552),(1491,11056285351697946),(1493,1182847509692299636784),(1494,7894104549648427),(1496,33737500306),(1499,4421882509936656573),(1505,2021313870263504390),(1510,17486993211956),(1511,3824406288667781641),(1523,3947874893180937),(1525,32805067460),(1531,8952248670680672),(1547,17487018164353),(1560,16522792720992),(1563,62490254),(1566,59091621),(1567,598288106006883776978568346),(1568,64333987),(1571,55408792),(1572,23666706056),(1573,523249332865300922278940713),(1574,7472030078289461),(1579,8953355323399339),(1580,13449173378826799),(1583,16383070518923),(1587,32805857981),(1589,17622424167556),(1592,6803390244150425),(1596,15348109232169),(1597,2051487102957728377993),(1598,15349722469540),(1600,1116585389422719347036292),(1614,34426704073),(1619,4617501627497338388),(1621,63824109),(1622,16241463478328),(1623,2021454951349243398),(1624,6633810856246812720),(1625,4257672983957547061),(1626,25012299435),(1627,4512235977463403674),(1628,44124809),(1629,13012992612005),(1630,16247776433189),(1631,9023988857634869),(1632,3176525667124668965),(1633,3807312189445138980),(1634,16448426692230),(1638,16039740007049),(1640,16247776436388),(1642,4402949244878872597),(1644,9022547353949733),(1665,6274934910249520),(1666,15966584522793),(1667,4257175713551239177),(1670,4293417964945825288),(1672,8811378329097365),(1675,16586809893551),(1682,17004626529926),(1684,32808217284),(1685,4618101691098660905),(1686,55937177),(1689,27017947271),(1690,15966584508457),(1693,3392911069847505416),(1696,23376050819604),(1697,2051559162478328624266),(1699,4620282292405036565),(1701,61437099),(1702,3176386031696237095),(1705,4439473388699078294),(1707,32945591500),(1710,9024137192919268),(1718,33202199710),(1721,8811378329094810),(1722,8812409389685402),(1724,15489718099083),(1725,30115967007),(1728,4258024414550480910),(1756,7330603511881781),(1758,26218151055),(1760,13836281530521),(1763,4620001647728328740),(1766,9023439096537643),(1770,6626916070092853),(1772,43862665),(1773,8315765930383413),(1774,1025597568283200200196),(1776,26213909017),(1780,8988607600222882),(1781,67193481),(1785,17209721459866),(1787,9020688169978373),(1789,12804812246148),(1791,8495679037342384),(1794,34424082089),(1796,34420379289),(1798,62496963),(1804,9020142183336064),(1806,8601228253153396),(1812,9022071166561945),(1815,3176526758849303076),(1819,4618312109858519081),(1821,2273100658525699920039),(1825,34276141102),(1849,15490524221588),(1851,13378874286306869),(1853,3392911071461263892),(1854,8390129952855210),(1856,13378805574976060),(1858,1034912703361620644356),(1865,17487010552974),(1866,27968494750),(1877,1948551218563944980),(1879,8315767546791986),(1893,4403829691055138876),(1907,46484105),(1909,4620001647718847525),(1910,28368793254),(1912,8597097001539109),(1922,4258729340560791632),(1924,4619863110059090543),(1926,25010198159),(1933,6020791612624887310),(1934,8458432396960280),(1935,17487022115502),(1938,61440683),(1951,8601229862164533),(1952,1173569424516829970999),(1969,12956454058762305),(1972,32528492181),(1973,63822540),(1975,2272956225921156214434),(1976,4259573757019726396),(1977,8988608271303833),(1978,8706509853774489),(1979,1007758352869412511491210),(1980,8493754353799816),(1982,40184968),(1983,34288812721),(1984,8495681052187332),(1985,27025822361),(1986,16589229743775),(1987,27836912270),(1988,4620001642060731941),(1990,13353362459780),(1991,31453435535),(1992,30254930073),(1993,32931145362),(1994,8847113526539938),(1995,1088250721305268557792410),(1996,33734350474),(1998,16383207117454),(1999,41757838),(2000,63292124),(2001,16935246204054),(2002,9056771813760168),(2003,4511425704490522266),(2004,23932512403),(2005,53565060),(2006,63530651),(2007,34424350933),(2009,53310635),(2010,51728549),(2011,44124804),(2012,48849579),(2013,32932193938),(2015,16796194261652),(2016,32801903255),(2017,32808217236),(2018,28628561032),(2019,9019315930071081),(2021,25012299413),(2022,31319215759),(2023,48050824),(2024,6849983777411741756),(2025,6849983777409636924),(2027,6849948454386434613),(2028,605636406539059491528751),(2029,29039080084),(2030,34291417277),(2031,29032788628),(2032,196477),(2033,2292234781706977852),(2034,215893),(2035,41759380),(2036,115393),(2037,32397162665),(2039,131297),(2040,6836921314907270),(2041,2292234641039718455),(2044,26268053337143),(2045,28637738137),(2047,211839),(2048,62227115),(2049,34424349385),(2050,30248350868),(2051,48050836),(2052,4295746327954907708),(2053,34423795353),(2054,13449243308646959),(2055,40184980),(2056,6849983638758523451),(2060,11758256690334734),(2061,17005177570466),(2062,13484349414204438),(2063,34423812279),(2064,63036135),(2065,7367579016694916),(2066,566865534806481813436712090),(2067,12393710260369481),(2068,1182883606522811145742),(2070,26268053338679),(2071,27017948308),(2072,16452052139151),(2073,55930521),(2074,6849983638758520373),(2075,8811239547181722),(2076,195393),(2077,13483180107256846),(2078,16593392079502),(2079,8177645701663753),(2080,67233943),(2081,196465),(2082,32397160089),(2083,34289607384),(2084,34418833624),(2085,11688645606022733),(2086,34420649625),(2087,26268053304887),(2088,13484419342954544),(2089,12006675715223600),(2091,6147422235541944380),(2092,59089049),(2094,8670227180917398),(2095,64828052),(2096,22588494470),(2097,7261198185168911),(2098,28494080647),(2099,4620003840698401357),(2102,115329),(2104,17625398757588),(2105,47013035),(2107,115408),(2108,21594708401690),(2110,64082049),(2111,16863704746628),(2113,26268053338742),(2114,6836922120737924),(2115,4510276845343252),(2116,23038237930606),(2118,31870785713),(2119,8811378329097405),(2120,63292112),(2121,16590036112008),(2122,32946379498),(2123,4331844944100693134),(2124,7226149638311044),(2127,16592989691590),(2128,8811378329098372),(2129,64342227),(2130,67227847),(2132,13764333998724),(2134,23381421615641),(2135,63292111),(2136,16589230019214),(2137,53550724),(2138,27824829063),(2139,2310318100881632815),(2141,14679316294048324),(2142,1182847721010469317140),(2143,30655221957),(2144,8811377792988308),(2147,3897946999360131204),(2149,29032788616),(2151,64828040),(2152,41759374),(2154,30254925972),(2156,34288816344),(2157,3699790403672804484),(2158,3500961729889246852),(2159,34423825065),(2160,17625266892969),(2161,17625266868889),(2163,32939020485),(2164,17624576897684),(2166,22722979975),(2167,8459665843192369),(2168,29039080072),(2169,16383207118025),(2170,7613590855297156),(2171,1182847508248384006682),(2172,6903672856501586966),(2173,1182883853432964804127),(2174,32677944012),(2176,67224280),(2177,2310249450925222425),(2178,21381065743),(2179,27824827531),(2180,64346835),(2181,67224217),(2183,1182847721010468499988),(2184,34289582745),(2185,13414058934171183),(2186,620129235836674767940313250),(2188,1025255083605281739782),(2189,17555867409094),(2190,33080840897),(2192,104595),(2193,32534260915),(2195,16593392081550),(2197,61430955),(2199,1739392611740010550712400),(2200,7826077123435691),(2203,1182883749943451889744),(2204,32399262391),(2205,8495405637407368),(2206,17209454072986),(2207,29578589844),(2209,32931145365),(2210,13414054902149200),(2211,23380216818244),(2212,28501160085),(2213,29979405486),(2214,62212740),(2215,1912738515754624294532),(2216,20426549279),(2217,15418175045683),(2218,12427517419887178),(2220,64309892),(2222,17689007448750),(2223,1626308868605877178894),(2224,4403895599917593),(2225,13378874296015425),(2226,29577259155),(2227,30115967041),(2229,2310319548554582542),(2232,8811376986659482),(2233,29577264788),(2234,6887915760609714753),(2235,15969947824776),(2236,1182883607762182381627),(2237,27563998868),(2238,595813447149213152348541572),(2239,27694538374),(2240,6849983638758520891),(2241,121509),(2243,3176525669672703001),(2244,29584632453),(2245,16246161098813),(2246,4294759441364491396),(2247,1922197201079376878724),(2248,2051487103508289498246),(2249,4349084185837261448),(2250,14539958841024591),(2251,28639065753),(2252,27410094644),(2253,64072388),(2254,6904022703592466992),(2255,3735817413582200452),(2256,12393708110518857),(2257,12393710260367437),(2258,12393708110520397),(2260,8458288501137944),(2261,67224277),(2262,62214309),(2263,28362481289),(2264,15418168782906),(2265,24206461151824),(2266,2291808919583746607),(2267,32126885035),(2269,2365583970761425308180),(2273,62741675),(2274,8175717253204072),(2275,8952241020533313),(2276,13449243306260015),(2277,12393711870980176),(2278,12393708111568457),(2280,32400839364),(2281,13378874293663803),(2283,4258022895184278041),(2284,13449243308629551),(2288,17478134039089),(2289,7259958248484879),(2290,15415752863784),(2291,14177456166025),(2294,119461),(2298,20218434833935),(2301,58531465),(2303,10351839440555529),(2305,15350259866790),(2306,16035036089990),(2307,4331810036355540122),(2308,12530342776457),(2309,15828877659785),(2310,13766483055238),(2316,12530342776463),(2318,15829951401609),(2322,61164169),(2324,16036111405223),(2325,48848043),(2326,104583),(2327,1144938071127784680146074),(2328,34291180239),(2332,62217387),(2333,9023447031171200),(2334,7894514733742144),(2335,34420634260),(2337,4257602195231366698),(2338,1163753714160272794529929),(2339,29847547545),(2340,2021525393510518287),(2341,29046966420),(2342,55937172),(2343,61170341),(2344,2292234433139606076),(2345,2291988140648059918),(2346,16241463423013),(2347,16587342302344),(2348,1182883608858062778415),(2349,8988675653337753),(2350,17486992409137),(2352,59087553),(2356,26267918590511),(2357,25140472974),(2358,26130208047675),(2359,2273762495512464905),(2360,15413580938776),(2361,15414409069080),(2362,32002907853),(2364,11267810345121336),(2365,64072345),(2366,28641955993),(2369,16589230019247),(2370,4439367835569164935),(2371,15420841304653),(2372,21231862324),(2373,30115183668),(2374,32262672433),(2375,15421658409025),(2376,21238956609),(2377,2227128405556388515493),(2378,26887659145),(2379,17617465180225),(2382,33065617046),(2383,29046420116),(2384,55390868),(2385,12252776573075),(2386,9055671734530096),(2387,11977280841875481),(2388,16520105220672),(2389,2180108781720246972981),(2390,7755155661992082),(2391,7507624615810182),(2392,1182847509348702253104),(2393,14664681468566),(2395,3823564827804068377),(2398,14114789611146),(2399,13766487773828),(2400,1182883855496568156240),(2402,7049394402925110),(2405,12428548212038212),(2407,2365585378145981462581),(2410,12393708110519885),(2411,31858449579),(2413,1182846663342417537567),(2416,8177644760814215),(2417,17488500085946),(2419,4006810749039628455),(2420,8458639104904839),(2421,32529540757),(2422,34157218490),(2423,4257602195223246383),(2424,8989227832695505),(2425,23395376777),(2428,3284824958128168584),(2429,7297136859622022),(2431,1376592682942696028213),(2437,34288812751),(2439,14110888107654),(2440,7519155002404807706),(2441,15415736566321),(2443,12798616959540),(2446,21381067406),(2447,13766487779977),(2448,4512095445861636762),(2449,28642218649),(2450,28637755033),(2451,8456226908430872),(2452,2021313871740685839),(2453,13378874294460981),(2454,32256328241),(2456,23386423857),(2457,16516060840497),(2458,14595961976901),(2460,5372203513187933706),(2462,130785),(2463,32274499747),(2465,2310248833389190687),(2468,15829951401615),(2469,32927468181),(2470,188269),(2472,6450858252650632),(2473,55915144),(2474,31998188233),(2476,529875341137587553456132),(2477,923708835994003573764),(2478,16387099433670),(2480,16383207119502),(2482,8458018991940160),(2483,6768197923535413),(2484,1201753501491362787572889),(2485,4439367831945810567),(2486,6849983639568040508),(2487,53565093),(2495,6849983777409644604),(2497,32946903764),(2498,17625264271561),(2499,61164181),(2501,1182847719701704894996),(2502,13378874293660213),(2503,34420674264),(2505,34291180207),(2507,32943220915),(2509,158763983609865451238625143316),(2510,34288784025),(2511,66962140),(2513,12805892547722),(2518,17488500074682),(2520,10351221367918095),(2521,8636831934548116),(2522,34424350873),(2523,4294759446740548746),(2524,67224272),(2526,4511953608862430379),(2527,4006950936773473429),(2529,33737496202),(2530,29583839877),(2536,32932195507),(2537,4187445390393037476),(2539,1182847719701704632852),(2541,8458007310787081),(2542,27694540431),(2545,32269247180),(2546,32936923333),(2548,104643),(2553,15420593617996),(2554,27694538377),(2555,31326310597),(2556,6849948453312692796),(2558,10281059184822788),(2560,4620002472362049596),(2561,17620688266905),(2562,52769415),(2565,11267803901358127),(2566,5769119721334794800),(2570,66962073),(2574,123617),(2575,13449173369910831),(2576,40183955),(2577,16933231366806),(2580,59095233),(2581,13449173917015599),(2583,24608590998),(2584,4294759099380866698),(2586,55918233),(2588,3898370036462069903),(2589,29577262213),(2591,32125833383),(2598,11971292036370964),(2603,34423033560),(2604,29031207047),(2608,34423826073),(2609,25010984591),(2610,605636534156079893880397),(2613,64072340),(2614,4512334934207001),(2616,4511425704499688580),(2619,2310319202811289102)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31502,get4 s31502 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31502 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fa14226d8e3e22b8c720b3839e7b1a0863a6440309f8a8e01ca0b202f8efe10089161f19a5a1f481020638e8e27c823e82f8e329d6988229e88812a3c27e3bf807202fa0b21008916042a65a3c1851231987c6696810229e8ebe2a6864680382ce0e78c3e291d99e187a141100c4023c18675243c0b6776a509126ca5236ea5d5100c07209f826282c89f229e8a9a20d861e94f8a510e7d43e4ce94650d8c842696433b09fa00d0b3c2ce545419f0739fbd01ccf0619d833a01c8efe0678a7a02f8ebe191836206083120aa906e10084e222c8e0212689a64db89ea42443630ce80723bf819e29e80be3af864606083121008e02269909244489ea4e8a4a24e9433b3bf8a7a41b88b201c819e3af833a06083120aa84e2126936e0cb88f60d8433b01c819e3af86460c4a56e4d2407301c819f02f86461d9890e06786a63af833a0e7419f02f876624386465458e8e06749a702c80ba7d147671d9803642447674248766005803202b901103bc25203b498f29b9a827559fca284914a3a1476b5d9876a600493709491ed244c5ca5ec489f5ad97a91dad3aa5e946cb1b2876921cd5c241285bd02fceee02f45a319185a1209d8425de982a60484b2600476b52b94aa51385be8168a6a1c046eb4e694ae52a947251396b650945a352b85a252a44dba36942502fdfd21ba80be3af84d91d1cb3e14044db27b861e0988a9a191827e08d94aa86084da39094ad1c0dfc29bf46eb7f486751b2cc3e52a45a339084d914ac92e57544db50985be88193610b8c27e08d40bf02f82e23bb944502fc52a27ba19602f40cb29e89ea0958a9a08286ba38082a620ca2fd02fc6e229e852a02f8eee41b88b227b84da0b88ebe19d80ca21f85a216f8dd29959152453908e445a15a7b195c632186ae56045a314a8ebe02f82e21368eee03286e219d864616884e230f86a651b85c695845a329e906e37088428cd40cb032855716fa71a454908e8569381032ca7a41b88b219180ca27a8c3e5388a6e1558e7e454905682594f5155cdc209f9f8514ac52a02fa6a6a0a84da0b88ebe1919f9e16f8dd215584e25d54557171946d14aceee0b885274e082aa4ee44db0b88efe129ceee54644371ad95190fbc6a6060432f29e88ee41b42e30cb80be3bf8ebe19182e21a9833a21d839f50f84e2507935618185d6828433b29e906e22c89ee3af833a1a98e421388c3e10d83ee516839e31f9112658945244284a644343ef1a9887e5159fa644f9ffe1aba2e90cec6a6519843613186ae50442e302f89ee3908a7a3af86460ce9f9e0c482e241b84e230f88b20fb934a5c885be61e84da4e9a4a231f93a26589112442910e129939d136c9ee21f89ea4e8939e7e9913e4539ffe445915e34e938a2e88ba65d29385129d05a450877228090a50fbcc3e13882aa0fb936e126cc7e8ca910a65843ef3908a7a21f89ea4da93660d89fa661e913e4539ffe445a01a34e93522e88ba65d2934d0e4cc3a7e9433b02f8efe3af86460ce83ee126a6a60e484e210d439382c88b212988f623b839112ccdd242244a7390945a16f8c7e21ca719126c6463bf80be0fb8ebe100c4e210084378ce8605100d35a0aa93910fbd46647581829a994fd0cec0be3bf89ee29e86460ce943e41b89ea21f88b28cc83129a9942a507942e16f86061ce96f90cecebe50f83129a9833a4e3436339085be5c88dd24d983624da439f516a4a2515439316f9452515836b374836330e90890ced432928833a444942d0ced42a50785be1dc8926271a1f50cbc6e219d43134e382aa4d5430f2228c450b8cefe060c2e206095310b8c2aa4de40bf02f8efe3af95160b8a82a54742e37e786460b3c2ce138a0b222c8706405901a7ff946a37c9ff23a796ee2848c7253ca4ea23d94de531a4fa20985bd0b3d46a171944102fcefe01c80be5458eee191819f1a9951e510946a8da86ae50540bf01c937e0678eee3bf8ebe547948a02f917240882ce178944102fe39282780bd0b3c6461c1a6661ae946aa369441067cefe54541830aa93b1043c5be511948e391a205032c27e73940bf51a86ba505409f0aa93b501cd3b60aa937d019c8d65254057015801b01c809e02f80660069f9a0ffa14a35d8d4a11f88fa9aea13e31a409f02f801a01c8066655847e7e680c238a83fe84a8af20d28e026ae407301c80be006809e12982d68d7806e8fd80ca07e852682640cb1299c129a4407302f801a02780c21c6807290ca40a04382e20328d41043c0be006809e12c80c201ca40a32480be006809e0308072902898d027c07202f801a030810e2f981820ea809d060c10e2f9836a0f8410f01c80be00680c204383ba0ea89a61c6982e64e8f89043c07202f801a030871a043a5f2032982d043c0be00680721c680c20eb982e42a834a032c6c238e407300684aa02f401b00680be06080ca0ec8071032c0be006818203280739058b9602da40a2698071032c0be060801a13683aa0ee80b6027c39e69289b1) (ReplayFast.packedGroup 6 0x1998f8139bca629604e6b31b884286a4e53a008e52732841a70f4e53104842a76d4e4b0ac9185387c1da8b94e131069af9381e45632c4def050814a7cc8a51256d0f22564c8b274a39528ccc8a68242bb3eb82b915bdbaa28c856e1509b650cfdc120cf474b23a8749156c55a7704dcb27c8d027f84d673c08055353ce469eb4d4737481be8874d3350e96b652047531d49ff534ace461968d2716f810b06ea715024cbee6e0810a024a2ed176c34e17680da0c2811e6978f26a1fa4326864d1f73b935d346cd1277c4d0f1619f9616a4bcf2f3a71d341e0e238d4d0303ca8b133dce2a69a87826824cf337f89f69c244cf133978933bc9fe3078e2a38ba44a8674a0730e8df22814cc745e91aa485a8da46d475307687523314cdba36943d333c51a1969e4d332d37e327950d32dce4632d4cc76999f19330df968b2852d32dc65a8814787196a59d1dfc77e1e18915328c33e914a5ce2b78dfe58c4c9f0ab93b5325c1ea80ea059324d1023fba059322e4126254c876de9d25316c53616142433c89f763118241315c3ca32c4c4700b95ad30dd3b23b393b9307e6961e0823523dc8fa79b434323d83412fdcafa2c18cd27064bf33b194892f7d2be5114bcb4ac92d12e6caa690c8c569734b9786f8be613ea7a62d983026f580160d2a4ad2e4cdf2a1544671308465201c80695e4b8301ea0452dfcbce42a4b5b3b4a4b1223c88e8c74ac73b3a8ed28cc56a40e44e70e684e523ec70e952430712f8305205ca3220548a30ec88a1023c496023447f11f88f9264cdf62644a8f0ea8f85291cdf640f49a701ca00925cc99e61f494319289710ddc376742493752ea451243c57a6604903884976d23dcdfe4f6489f3b090490c1c3066a64873061818e86e401b0069e01209cebe00644632339491093c3ea39384c6320a392458916a4018fbe5d38462093a209203ca8699047b393da51d1ebca8646fa1311dada5690e9f8d1bacc8e81da3b11b2d37e0ad94a9168d41606194f1155dba2781894278843933b68391049ceea8db8125149c25283c44df30fa48512cc9e21eb97d508ec1f27d4823a8a744030ad95350e4ca6293688ca8a2436b01c96650d8c3ea1309c5e74d835673542cf789819f6e69db505dcec20e4410f29b810d032cdca03290e101cc0727f7410f1ce89c6374a0ae251410338081fa17040cb3728ed23b7951d02fced2a3640733bb810e05d9f2205da0b222c89f2043807229e8f0602f8ebe2a686460d88efe040891603282ce137840206787d20da84b230e839216f876a44f9ffe422a05a37497450dad5fe583961a0da961d067d7de5dd97b224d9621032c916095a16a46f80c9040c36205d89f201c8a7a3c180be3af810227a819e0ce86e9137d84260a977a5ed96265f887d296d44b35f697725ad9465100d80e604976a584889e5f4419f063a1a20678402471a1b90d8c17682c810e01c8f063af8efe0d888f652a864695488b255d84b213787d20ce876a16f873a422a1763749162209a05a5d144df1f498125fc85be5da8e424ea90865b497a912cd61257f960e58684b2588436301c8f060438efe9548c6605da0b229e80be2a6891604281021378512291410f3bb810e05d836282c410f1918ebe3c180723bf810e05da0b224088ee149833a1b2452760e983e5fe9772608981639089c642189261dc81ba87da00e51941773c1817601c9361043cf0619d8f0601c80be05d85260439399149c52654841773bb880e1ec8556085807229e8f0602f8ebe19189ee168892e44d887247191ce525942652b8a6e30e93aa4128392513949a44f8e027ff89a6934811205d93f921ccefe01c8f06529480f1ec8efe155821601c8a7a3c180be3af86465299496509939a1d989ea52688723bb94ad05de0ba05d82011f4ca6a16f47b3085807229e8f0602f8ebe2a685263bb89ee1ec892e44d911e444811200c80362698e0e3809f8609d987e1ba47b33bb85a308580723c18ebe168417705d9af1155c0723c194a9149d1121d944a794e8f1e2cd40733bb8071126ca9a7b7443727691362698111032e1a224580ca0618bda1b344039faa1a1032c1f22459fce8839fe101cc0ca82c88b23bf80723c180be1008436319951a54794e292e8c3e126810a7c894ca12c85bd126c51265c93ea0b99c5510dc4023bf80ca82c807202f80d63af832e4448362063951a547921653d94ca16fa4ba30fa71a37489c645487b24238ba6a2693ea06e80fe03ca01e07ba131100c072511410f1aba1a202f832e9fa40cb01c85263bf840201c8a7a02f86461d9906e1f184361269382444825627b8a7a3af8a9a043944652394e2376a49603285e230e9f96491946d126cefe01c84a510dca7a01c8efe10080be1d9843641b87c627b8ebe511855609fa495100c072547439f01a9bb90b3ce0207e8bda803890e97d827690692a23ea849901cc6463af80be01c8efe100827e27c887e82c8a7a27aa4fa22c8a9a803806e055880e04ba542)) (q (ReplayFast.packedGroup 6 0x1d0a50e24088ca535490394394cd237c4ee1fbe3620fa940e081c206237472f2409aad0d8db6a0869a3d067cdfa38086cd008c03200891c5011d15a7404023008827e01140230088e4a00882b67f39179011c72e01192fa0d8802206795e21fb419f19282de1718eb9011c72e46d802206783620118aea0768d29011c0460d8472f1cb8aeb2ba80211cbc3620988b120b48aee0b79ff61cb4afb1019b7d2bac2b645e4ad73708a0793d85bd0d8c36246182b200848f30fa864e76647ef0ad92510d8c02221d82b648b419f0088ee2482402300891f1011c2d20b78045008e67a00c802247140470d89ba9008c19e47c802246182aa467819e47c9216008807212f803245ea2162f68ebe01187ee0989ff646a933a48247ef4b892fa1718e7d011c5fa1b4402346780220b582de46a820aa174023011802214d98d616687ee31b8d8601c8a7a3878ebe00c850a1ab8cc51fbc0720b482de626419f06791f115bda8e8dd9b7d067c2da0b4807232c8a7a27b8b0a2bb8abe067a0910d8c2d20b782cf15b9045067c84a2b5403323c870e23c870a00c819e49a88f201c92ca0b682d20b583626958bca1a1869a0b343630b682d20b5868a19e82cf49f83624ad419f23c807200c92ca4b48a622c282da0b482d62bb83d22e88be62fb943e31792c63b68c3e06790b900cc2ce00c8a0623c86720b482d60f48b120b680222bb82de0a2827e490a7662fba0fe2149d5e14691b50b3c03228188f201c8b122c282da0b482d62bb82ce1a6867e3998aea2c882e617298f2656990e1fb8c690b3c03228188f24648b0a0b682d20b58aee0b782e617298f26569232711990e31a851a130861a4a140332818b122c282da0b48afe2bb80320b392ee49d868a19e82e64a79c5e4be42cf00c88f228180720b682d20b582ce4b9926e0b99a563b192f61a686864a09c5e4b842cf00c88f228180720b682d21a2869219e8bda2ba8b220b382e671185e64899c5e48e4aeb0b482de09f95ed0b3cb22130929a3b192a500cca060b382d60b483d2624802200c8bee2f681110b3c2d223c8a060b583d201c8b0a2bb8be631782cd273c27e3a442cf0b682d24bb89ce5198c3e0b34a071c288f1273d2e65198eda4bb48f34678b0a0b682d22bb89ce2818cb23178f020b682d232c8aee2c28c6a21292ea23c9c3219b8aae4cc4a07273919e2c482d22bb82de1c488f2161866e1958de64cc92fa8cb868249482ae49949cf4678b120b48aee0b789ce1618de61c4a355273cb0a0b682d22bb8cb247a8c5d24cc41a71c48f30b682d20b7882672b9e4e766854610188f51ccc712394472b009834a00a80c240444cf5e684ce5e346ef197944117fc1f6383a50a091453729e80728b9418f0f7a70e0f3418b72488f61049d7d012e09e4589006195851a18083ea258404301086ee1bd9e61010ddf61b99ddd00dc9ce8d040270098036063a15e47e4027010802647340370128036460404b0128a7a9cf92060128a7a27b818e2a7818a095a2025b991be21f8abe3af88b21ab919a3d6921e48491b228191dd062c0266f091cd012c02600da2ce473404300d92a9009c026010815601286861a0867e321404b2a1804a7f480366bd918d012c18e2a782561a791bd00dc18e2a7a48e2c3804a14d818a9f488f22a180262c18aea00d8302317893217f848a1cc45ff063a7d22ba818a23c80362c3872a6968de6009830227f887e2be867209f924217f49339f48aea06288f206380362c3872a6968de600983022a189fe21f8afa61b893219c827e490a51524cc4862c18aea31780260c087330638a9e1cc893218d8cb123cc18e23c8cbe7064037063a7d22c18aea317972a23a872a696818a27f887e00980360129bf62a18a9e2c38bf646f827209e823682fa1ea37989fe0098aea38c83023154bf71a68afa4738fda47e46f31bc88252c5c27e4904afb009804a2c588728684abb2ae9dc21bb9e312aec6f61b99dc51cbcde616145ff4b392c20ac925d062c03606387321cb80422ae8afa17f818a3ab88ad2bee7d22ae872e27f818e2a7893232181f226f8e0e21d8b0e0638a9e923804a14d80262ba9fce0c0827e1614abb9f4818e2a780262c189321cb80422be8aea2ae8c862fd8ca6334a6ba1d89fce0c0827e32c4ca79f4818e23c972a063a7d223c9c1a27f872a2ba8ca66968d052fdc18e2a7a7d22ae8c863d58bf62118256142868246f4f5706388f27068d4a5ca4c870638c8623c9d292aecf569f4872e063a2363d68aba4694f5b46684ca4814f579f4818e1cba2361ca8b0e2ba9a5a92d85092aee7d217f9d2a0638036010818a7c3872e88d89fe2ae87d60638b0e2a7a48e012853600989320108aea1d8830232c8f4309f9a053cac80237588593a1da663a1475702085a61d59f7d3a8ce4e37c8ea1218cf6e07a82520a688624264ea307a82529888ea13c9c68e3c0a1be1a59c0a2e54f1f1999e6d3c5e2e697f8875333ccc23334eb7094a1ed3a1c1520be4e7f) (ReplayFast.packedGroup 6 0x1c4867e1a288c23f29f6e2cfa5da340899e26a8cc60a08131230cd0e9d688c2655a705230c73266882720a09e4a7d9996d1b7d43e0088ef23c189fe40482923af870e1c488c21b7a4563809f9e1d18e0663e8ffa31991320be48c30a0827200881da07589fe19e88c205382fa3b680f20229036800995632a9ed29c1924940dc7326689e4a898a0e62b8a14615848c327f8c6691681567d5873204e82f21d1a2b202489ba26789aa24882ba8c8a77e78296fe10988c1406c06e32f42fb05482f9404d3b227f9fbe868812e0088cc602ba1951d4c07293d9a5a076875239aa7c9162c1f22a980ae50282a6162819e9b54ffb0038ffa10284066454ffb663841263f4ff301f82726baa1413fbcff23fb9e153fcc40a1099da53fbc41a7504fdb04d87629164fbb2099eb93a1c2826884dcf3a1a3922828dcd3a1e2268e940270098e85372c026372475300987513ebc0268cf423b0098239129c026129449b00984990bec0260be48e300988e12cdc0262cd4e830098e813e5c0264044f87009a2f925cc02625c4f6f009a45d3dac0265534f5f009a0353d6c0265c34f57009a2293b6c0268634ebb009a1093acc0266f44e8b00990f539fc0268124e4b0099eed32bc02632b4d53009a55d080c0260804d2b0098e89334c02686d4cc70099fe132fc0267c64ca70099f29327c0267cb4b1b0098b19013c026013482b413882930dc6161849965230c40e30d88c22734aef2bba67d321da366fe836e708435710a8c866ad835669b4c870e1835a7414c5f3179cba1049da5317c42a1069c2d0e2cc5e0e2967d317dc060dc9c7d315c40a68d4c37109840e7364c1b3ab9e3d301d54217285de17995951ccc73232c488300988812e8c66e198969d2e3c6a67c94b3b2d5a72d28cc34e28c4b139b294a1158cb1264399ca15899b52c4cb1266199292c4c54615e99b92c2c9fe38c4a7f19c81c5237c99e26a9ae9072c70e07247ef66599aa63641cb655823e0728b569c18a7e214827e9d9427709f997d072c23e1fba30609d881a214a00209f9d7e70f9dbe767997e6e49bee08781c91fbe3060a1827608f867209e827e65f943e23787ee66c9935237d9ae10199311fbc84a2159aea90395669768eb27849cce1019e290a1c23e20f88560a199569c187160ff90c209e87d60ff88de90344cf82fa769072c1ca2ce428708f885209f931909dc27e3af83fe09d823e31788522c842773af83fe3178c0e30285da133823e1f586721fb82768c1924109dcebe1f583fe3178c0e302823e2a1828609d88df89e899e38b47ef2a181b33ea81b11f5c98a26a8e2d1bbc6127d4418b062a08a3c089fea2b8b968a5827e08da0be950806e88e8a19081d43a8a8938d062c6ee3c0871a06282061b79fd28d88dfa3c087ee35485ad081cf021c69fd21a786ee52288de352a36e3948206209866e21d46ef3c0871a7f487d619586ed237dfd2359866e19788de1a7a45621d82073c0871a7f4818a0818a625238ec63908e5230b8d6a38a8dc239e913e7ffa05a51248df3c0871a06286de7bfa3621fbc02600c9ee5176c0268108c5e2c28c0659c4207503818a13e87d608185da2f889f686c86dd1f5c7121c28055176c4fa503818a1c48206176871280189ba27d8be213ea45a7cfa0c289da2fd176c5da081c20656795cd176cbe248fa00685289ba2418b8e7cf4207081865e5e8968a17697e5081d7ca5af85da615418b1c2867a1a4868a1a398e20629fd2209a362197950e3279029062c2061a2867a638868e1c4870a12fa456394818a1f59c3e1418d7635aa12276a838a8f247d71c4870a1a2867a9158e5208198e21a3850635da1221fb42071a2867a91588de930871243184fa638868e1a4870a8d8813e0538e520ff8c5e1f5883e301a8622298b1208180560fa865e76e8c9e5c74b131c4940e544950a0fa8c8276e48df1c490c61a2867a638868e1a4870a7dc84fa3198e522c49fd20ae892261888de768423f08f870e2e88bf7009802214082f22b88ae65ab4ba3169823d2c8cb023064aeb26aa14108fcc6601c823e50f870a2ba84ce2c8869a9158ba23b69c865d7a5de5e04ba35e3975a13796dd2bacc6608f943e8cc870a1c39cca6849a1678984062ba9db52c8c686133c0721334aff3b6944108fc67208f49cf5198c4230f97c108fc70a09f823e2e88c663a4857692a423f2e88c6608f995a08f828a09f89ce31980721c599127229b6a72498622ab9c822488bca01ba78a08d8b2108fc28a09f89ce319823e2fd8afe6dd857e731a2427dd4bf708d806e2f24bef15f9c392f2cfaa055a14200e97612bfcba209f8c6656f821e1c28e9108fc98a26b9926634823e2bf4ba32739a962c0947e0079f552bfc21e56f49cf2bf8c661c289cd2c8d5be06f85bd273dd5e656854a2734b1330d82ae5764b0f644990a15298d12c1ca5289e899e55ba1452bfcb167d9827a0a29a962b88b023088de689ea3127d54aeb19c89037d9813609e828a6a14743))) (q (q (ReplayFast.packedGroup 6 0x43fc4121069c8943dd0ee63f9922109991543bd0ee107842a66750ef679842266350e38c5800e67984166454c477ce8c468c650df43890ee4379a3943bc4221099a41438da9e693841e6b350df10a9a91412cb5e41250d70c0a29a41250c70f2850d367cc0204aa671030c12e030804d205cd9e2058d8d430d35a4e091d64df50bb3808b09239cd82239462b18aa78542ad24209f9249421c46e75a50737c9a286a104c172a88c1636f500f2d98d05338cdba3994c1f046807217785e656d473b16f94921ce94952ccd38605793cd158cfaa15848db0758cc69428ed9221ca9e22148d736da76515bc56e71e9e561639bbd232c8723e5446311894a11f8c7ea1f88b111fad4a223594a51f8c7e20c7a6aa01998090c7c31e52947e354298069aa831d1d5d39e23693b11c5c0720c7815e18888ca4e9431f52888ca52641331d584fa08f908604c87160088152053900e3d6823682f802e0c7475704c802201c828a599823603fa01e220861e19d462301c93ae05794a111fc62265a413341c84fa19d84fa13c827a0a28aa600880721a9847e8689f3e26589a226d89ba1ad861e86081323a081521d58b3231286c91d5c11a1d58c4a16f87e242a90ba56847e304680721918c1e57098691d5c0721b2c6ca543447f04b847e055808201b808613ca45a1a9828a42187560f6834a2b78af69d9475711f812e0558082159d502046447f04b86ee1a984f209e828a2a99086008811a05486b6187861218582a23eba7ea11f9efa1d590f22109ae6261892e00387ea8738416159475720684fa13c811a30b83da16985021d58ade2b88b1e33887e21b290aa16f936242ed382475935942ac11a01c86460ad85be3f095c252b47e330785be1f888e73618e291f8c11a06f8ce601c864636287e23af95ba239983253e9835239c5e26899bca2399bc5307c07257395aa3079599421c3ca08d900e2f990731c286761ab8509403c072599900e13e8cca30f93b1403c07259984fa4038c3e332500f43b95093c9d52a0ad963d26bd44a0fa93f1057c15e0ce89ad3b3c6121704e4b35c8d6a8264c9701d8b3e0c0415f05780720ac946126bc2aa0a4807293947b3281935d057c2b2057476b918a7268f1415f0a486e201c8c96599815e138a6269ce9509057c2921da86e21ec80725998c9619d811a171864626b950a1ac815d1ecc6e201c96660468dc237487b1057c07250389fe7ee8aa216682923baa4629ce94ea06584fe4f78ca2057a2bd325c6e21da8676098811a1718292008807259995121818eca39091d64589172325a51e450902214581da8b1a81a95194d6989814e3924c1f046807255e95d213186063b29172408a8192bfc9e263349af3b797551ebdfba9c9476b01c950d0fbca6a7e8411b046807250e411b046867241c83ee421938d0fbc11a01c829219ca51507acdf207a91620fb91650cdcece232a32a4c5411b19d811a1eb89ae3c994220ab869a0498f0272183ea1c28692754908a130876a062953d046cf261eb811a0cd818a8a843371eb8f025178769046c7ae13d8f020cd811a1da8be66f58d8e12ba4ad1dacf123e98e29046cf261eb868a26b8afe04693c10cdcf261eb868a26b8c2e2bfa35a307811b13d8f026959f8e1da833601b811aa2b4c1f191967a59d968e59a8a624c44aff3c0827e874a2a126bc7ae3c98bde1a6a2a2888a73a30781891ebd43e2bf943e3c994221eb82521a694424fb8a6240347af08f90aa008827e09e815280789ae07d81ee1eb50ab8a88f274e39072421938e3c9869e2f7508b2df8b9541cd07294440c7077892e3548f960318e81421c87656190770ad94251d6c1de1d64f274e3907621d935641c94265b890723c9941e1a394253c9d42241ca09e45894264509442936943e3c993c232486964fb50774e3907219c942541cc8760ad9355415cbe6364504b2d48d91411cd6a35c8e29216d0f221647a720999f91e6cb2a1e68b729ac43772ca87a60dd503f37ca051222c93a9ee888a3a0503b7dd8b353a8c5360829f3e07481de04b9f46031804d336c12e33149837e58f2280543ef260876e3a8430f542a0da060c58254287320c3951a529937a50f85e20fb946637c818254586ae199a1065049172408a8150fbc3ee529430f54694860c394661cc8cda4de430f0c3937a1ccc732885430f38094a65458a7a27b8a9a50f8cb60aa85be4ec892e1ae820a26f906e0c39f3d40dc82679b4fcb01b807e6b3821a6f84f0b8a1a27d3bcc82676648c31ad982d1ccc6de50f80223af94a61d4a82a1cc946680381ba230951616f951a343ca6a3748e429cd4733a0a8731230c6665454733545933a54646df3bc8ebe1b7a01e82f823607d803223086728cb826289f82fa28a806e3199f5619087329128f0a2c248c300ca01e07d81ee26b823601b8cbe23087ae28a823e0a348c308da01e07d806e07b9bf626ba0be27f8cbe22087ae0a28c661d187311b7cef227f8ebe07581da008943e1b7870e) (ReplayFast.packedGroup 6 0x19583ea180900244f920e169a4da062920121bc86a20882ae45f486b2088c56472886a21b91ba31d921a31591ca208920e3b88986478918a1c8872686886a61ab815a46b903e465486f31591ca208920e3b88a6246288ee45f886e417803e450a02221edcee2b5486f31d921a4838c564728986478882246287221c9a1a2056a03221b887a00f91da4748c8e991919616f86ba47591ad31dcc5647288224838ee226191e246287221c988ee45fa1a207c86b61b1815a46e8c7680c886e47691d227ea646a1c85be06e8d4e4684c7731d920246288221ad91ba31591ca4838ee22988986478905e416914242ca0228e68dc25bc91d131dc82246288ee45f86c246b86c6465a1a20568c56472920e3b88986478872678d84d641a9022a06803d23bcc5623b91c9315d20e4628c561a79219315c8223b1868e46b8682468804a46e4987462917631591ca1a7921a31d898645f4c77208868e46b892a1c889d2079920e2a28df23b1a1f28164c57208918a21a9176261c1f285aa20e3319fcd23bc2b6208486b0ad917d208d20e315920247d89864728a7a3b78c764868e4220891e221a88b241b482347d8a7a41b8c764868c56480898647291f61c7872622c88ee4768a6e30e8822414914e9fc8666468486b1c8872631fa11221a4c7799e91f5315e83a47d49877f491f51fbcabe599400f43c800d1f9c3ae3e9400f26689861fb800e9279dce1f947ef020892e24e89a207890820bc400f8c18c5624b85a69b7800e1fb85bd315c2d224e898602082f21408b5297091591fbcc7610387ed2d7d45e8d64aeb11d98ad29dd1a606b85860cf441f1c48055101c4061078a760868c5668e44072ba84060869cf5101da761019a7d2badb6e0869a41107c41e104a30d29ddb621029b5d25ccc668c19ed629d897246691a529dcb5625c8c6631a8c123038c0a29d807e09c8282a14a27a3c08aea850871a26aa11a38d4aeb261899e1e9800e38d840a1048d6a2f9a35a63f4a772d58c6a3028c667b58de68518b222a089e28c4a17e2baa23925cc23e09e827e0a289728849aae2d58b22375a17e26aa23925cc6728c1828a09f827a08f811a4908faa3c087d60ff8dad137cc3e10c850a2d184de7878c8225c44df10c850a30f8b46137897325c835e78986b63c3497301c9df619a86b652b44df30f84321428b463a38ec27898f0e01c9df619aa3865298c3e09b807210c850a2d186b652b8c821378a7632c89727874a7701c8a9a3198a7632a8b5e78f91a932ae40e44899a5137c43213784b67524c2b0038b4610c850a65494a60d794aa75484de3c38c6681099562a18c2a0958dd6903a12a4479d4e16f8dd20469d3a1ad865e51c4c2b52a84de5288a6265491c64e6a68651c82623dba70650985be3749d4d2d1c4c613294a5216e29a2164a333c091824638a321c48caa319884a4ba8c2a3c18e1a8e28b464954cab1c48c6621292ea30a86de386a38a2d1cd2e33e91b528cce1200891821c4918e3c091923fe98fa43b8a3246c8a4e09c8ea528cc7124638e1232a91823c08ffa63e8b4643b80224648a323fc8ea7220a01d28ccade1c48ea697689fe42e863219f8a329e9924a4f04e133c187124638caa4608f024648ffa63e8e123fc8a4e3a991b29768632492820546dd2f246ad1aa77e51b3464a40d46ac41271651a716a833d467c33e16a85860a08ff236e949d466c33e5278585464c856319518f4608f02072518775e9de272351831c4870e32c515b053804d34acd2a0f6491b2469159384c5aa081403300c82f9321e80a331497378f85011d0e27a25c8e31123c8b21d09f3a0ae439f2ca839d0dbdb0257c842a3844357357848e0d5914a321836e1069c0d456c74236acdaa456841a10a9c29456dda21049cb1452da361069a4d384ce126c05133a0282f944bddae7ac84127304c5f915826239b4ad33108c3e53743f73178ad1051c14a0fd81460fc511b27fa8ad43bc06e01f8235381e5ae381508b43b98fd33bc8529d94bdf2d5885223548632a28df2827a2f2218916d0cfe83a50e911a509833e4e386964fb811a1a3941e21d869e51193565108bde3249fd64f0433f510911a5098f0244694260cf84f604687190cfd11a509833e7f494390cfd11a5098aaa0cf94463be86864fb811a508865e0faa4563bc433f29893ee44694260468ec6390912e50782ae816935645891423c0908a33b93c20cf871a0c29c6e705842a39e9d2e370904544bcaaa0a4911a509a08a081497b3b58979446c6e244690772aa9076945511ba0e943941dc87641d93553b4cffa8c1910939bc28e01f9f55395e45a830443729c8435305ce56305479b33e87992c8cae22c84dcf3b18e6d0ddc05e0dd42d73b08dcd030c2d60304e1f2a08e1d0b7c2de36d8b19093ced2093497326a8971250c5c6250481332988122c6510f7ed8891369c07204d8da632c510b003910a102841a667510b663840e67950ff6a59f662b89901357cd5e43f9c2210a9d71)) (q (ReplayFast.packedGroup 6 0x8ec39200f4183199803d036c04a39083461b88aaa94586660e4404b0ac8a621b88aaa01293921819162450a5160519fad012c04638785be27081f22a98a62390834621d866605191d63c59d027f18a222a189fe4548dea515812226fa34a96aa58a1de9459011c04a03686a6012804619c8369036c04a19c804606080da51382b64d640db01280da09b8aa6011811a191834608e936252a95c216f89e20e8834601193620468646012818252a95c216f8e4217381e609b802206ea05a08aca622749162459916e4508f62048a6da5cb822a31294a6035949632ba126526a39a524423b060804604686463a382b64df90c22989fe60fb85bd036c0da01181824e682b64d240db011818205782ae4d840470128182008811a191834609880da01185964ed86a607ca1a251a86ae184861e0568df2171a66250587068da901640795164169ffe0488fd23a794f231ca16a8838cc608e94c600d880e5374597060811a1918346390839206086460468146740913e7ff905a0118a627f980da01280220d1939227f81f286886ae05693f23f4945a85aa20e3319fbd011c0da0128672060811a19183464e694aa1a98146011944d036c04a19c818204686460d1815e52a8146740913e0369ffe816944d051cdc23748a05036c04a19c815e52a8e42060811a19183460e4404b060811a19183462a480da1658e4e012825247b946a29882ae4d685e644f91520669ffe048a1063a6897e25b897631c829a8e58a1e056886622c87f22299459012c0da01286224d693922a98596060811a191834651a95c20ad85be513892e2a0869626b93f205182d62788bbe2568f021549c3e0b993c5188c0da01293924ae81820d1804a036946a1659392393811a191a716180c1ba7f3404b165811a1918346a36a09e47b91622829142012934a4ed85e7046864621ea301012c5960d1811a0128675165d48a16580da512818204686460d1a05a45891427408dc237487b1165c0da5128df2060802204686460d189d20ad82ae17394724e5948a57085be27886964fd8c924f294e637384ca22c8f6a52143ef3708afd036c0da19d4393803a06634940db036868e01c833a33240db1a380720fb85be819a36206089e2819868e046834616589d20ab83923c0a272283939e047938603685e66af4393046823e4ec81ca30f83922ac93a61d28755165c1821a386464d282521a293520b5a0f24de90023c0913e5c0a03d0fbc1820d1811a37486460fb913e4008e429c581ba570868e803935e4d285261a29351060c11a01c86460d1950e06085be37483ee44f90027ff8596520867682794621a393ae149868a503459706085be01c950e0468672528862247586a6518418301c950e0d1811a060867252886221a994621819172408a81a0d8c4c61ab940d060c27e01c83462a0811a1659376520a8da51889e22568e0206093de17982e6644a48a0d8418319d8072520950e0d18e8e283868a06082d6503459701c8346543811a27981da16586727ef94824eb96b68199461165c1da279862219d8aa609583a3187a1810d1c3460e88ed61bf43a33a383063f083470c18e8ea0e80c90c1dfd23a3813e0cf9fd20c1834620888250d1dfd23a3813e0d1940289c872637c8be227d830640a8ebe04686721548cde0b985e6165907a13091023fa8fe63e891660e880d689d87222e4a83e3909489165dfd23a3830640a811a3af813e1548cde17982e600886460d194022f88a9213d868a1c98df2079859625c8d8e0bc86023959025180e45a662459713d9bfe2f585963148f5d165c9f62f889063898bc63d58dc226485be24989ca06f85963f38fd64258f661dba07e08a45532f9a1be13e85a60f4855212b8d8e36689722418601154e1be13e85a62df8be62e58e0226c43477f48e8e04f83063af87921548e8e0c183467f48e8e0c1813e209886b0cf8823195866e5228682332472353c8ec653a46032f984fa2d78f89154cbe686f84fa1698f890d1c11a1e49fd240a8cde04780da0b985e60bc9a3d0c1cebe8858e8e27f813e1809c523afa2163a3813e0c19fd609fa1d10c1cebe88587263a3813e4468cde0c18be288ea80a38a8df682f83463c49ed233d833e13d855241e43073afa2163a38cde1c9813e0c18df6867a0be7b4a63e6f5833e0b985ca7199c02146830a41e867e2fca2a50c1cebe8858cde04f911a27f85ae38b8bd23c48722075833e85182e617299122869c7670083060c29c4613d90791c9d4623b194691c8c9fe43ba1e9180c9fe0769a5a9a9a0be874807a88ea1e9062c822062921a1808ec6483460318091ca062921a21b886a1c885be81991a246b920e5ada32e46e4723062921a21b886a2088a8a1c7892a1c98a5a270872246e82523938a1e427907e458894a82781ba80391ad1c8c6024728822270818a486886a24a8722483a1f619e91ad180c86a0ac8821062c86a208818a0ac91c9062c86e20886861a4a2221a691ba46891ae465851a) (ReplayFast.packedGroup 6 0x35f8d861b485fa11e8b1e10c8ce60bd838a0009cda7629b2202a837265740030e28bfe0009e960669eaa0b18d9e2198bad000cbfe0b29b0a6d09b4e6cf8372207978600087990b2e65204a9d1274789520b2438b7469d8e6d2a6527a9429b13d84f20cb846e16b8d5e0a682f7149833d0a6c46e16b832e13c84f60b9848612285b63618daa35f83f60db8ebe11e8b1e10c8ce60bd838a0a645b716d8d8238a8b663948d5e0cf852620945b72f48d8916bc2e635c83fd0a6d0ca0a64553060833d132cc9a9a68c4d12dc84231844771ac833e11ac662060442f0ad80490d5c14652a42f70cb84f672b8d5a35c8d7e11b84861b49ca67279c260db85fa0baca4a55a8d9d0b9c4f20bd833e0d584f610b82e6198866e52a42e722c832e71f82e60ba846a3578d729dc903511ac32e10c8ce611d847211a9e666cd9cfe02aa4925e18bfa7978d6a798442f13c82f60cb846e3578d767969c821049d690d5c32e13d84f212d80220cf82f6149846e11e8486122835636a8d82361842e39484ca7d088250d5c2f60cf8526165836e301802222c88660d5855289388a681ea45a97da4fa16aa72e05d43571778356172806e31197ad165d0d244b45535a485c65a04527198866e2448ba1132ca2673e44b70088d6a35c84f613c833e30183fe27f85ae10b8d0626e89aa3028c523039be67e2a45a406442f3018f5e16b432f13d832e10b849b01194ad0fbc0464ee432f13d87ae0cb83ee0ad80460b393810fbc04605793b90cbc3ee01c815e0cb964610bc4f61eb432f05780720fb811a0cb85de19184be68b96423b286a23e096050fbc3ee107c07201195110fbc4f60f9c6b619d43a30ad80190cbc3a21b1832d0e8c4f613c8b310cbc4f201193e90b3c486868429b4cb9d19066db566d1841a6c9418319ba6cd05dc2ce6ea41271df8b9d036c2aa006c10e04980da4e091e60064127036a67a4e0410f03693821a68019036d37e0e880da4d8801a19f80da4d8801a10c810e2589349043d37e03693620438c3e4de8c4a4da890a4dd935e04991624509d024018e420118346094860e182840e23d854e4d5412703693620d18176006410f03693620d1801a043913e7ff81264d78177827868a4d6412700680da19f9361043c0da4d8937e39083469b68125036c01a043935a03686a24d740db4df804a4dd89ee036887e45e80da4df804a4dd810e4d68346a0e937a4d58e02060817616f849a4d986664db9e3a31f925a1dc916245a91424198a029bf41834df804a4dda83a30f937905dd37e19483460129376a0e937a0368a6a9fc913e27b9ffe5cf887e4db410f4df860645a9116036804a4dda83a4de8a7a0cb936e31f906e22c9ec5036d3564df804a4dda83a4de936a006866605d913e7ff86064d686a24df83460129376a0e937a4da817644f9ffe39086064d680da4d28e9a31ca10625d897e3808a7a928936e27a93664539116400819a1b88e8e41b88b230e8a6e006935e094860e1828a960a683e614587f205688ae26d810e34e8ba64a8934d043c4be5348e95006c10e4d8937e0069382011804a4dda83a4dea64e4d48c8219a850a30f9dfa12d9df5043c10e049dfd24dd410f4df8aaa00693820119352043935e19782d63599379043c01a4e083464df810e44f867a7ffa05a4d6410f19e935a4d5801a4e083464df810e4d2a05a4598fe637c8e4201193525cb85b64de9fd64d3410f00693820d193524df868e4d6a05a4588fb20438f024de84ca1a08181043c10e16f801a4e0937e0d1868e4d6a05a45891424d58682347410f1a3935a006938201183464df8a824d58682333935d006c01a1ad801a1b0810e19d935e4d5935a04393624df801a3dd937e4d79356199a7a27e58536a35937620985be1e192923baa2f68d4410f1a7801b4d4801a13184ca13093624de934e3be8551006c01a04393627f4810e4d8870a4df81260e8c66e4d54127043841e4d8410f1b896661b8850a4df866a4d2815e3bda616242a3c6065936a312a77235d9b49006d34a2a893524df810e4d782520fa865e149900a3ed801a4d886760ac9d3a663937629e85d1006d37e4d7865e3919352060937a3be8126006811a1a4935a1548fe24d341274df935e19793520fa80720499d39060d37e4d7865e4d483ea30f842d043c10e1a19361043ce5a4d2937e057866a0438ebe2098ede36fa7724dea0621da9b2d043d37e19a815e7808eee93840db08286ba1a99352093935d012c6e2012866641d404b1b89076390834601280da4d6860645891429b68c2e45c90222989fe637082b24d2917a0118e8e430a81a62385be12fa8d68cd810e8b19369043c2562a089e22a9814e447895a6b980c63d78c2232c40db0ac804a4d2917a39080460d18e024d580da4daa2f605381ba9c585be27880c5036c046012988e4d582b24d286ba4d4820a7cf8e02095917a0d1897a4dba20e05fa8464d9810e16f8a82354828d012ce420d1804a036818208e42af02b804d)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee81de06e820f55c9425077d4a20a38a262a1949622e84625269a669418e3a85841a709a94ae03b825e52a8e42a0e94a2599942619b839103bc1a616f825e03b41a738091c606981da0778ea203041df4e696660808229069c9e22a08e0212691c6803828e0b994aa28d825608388324e696660808239005ca8200581de0b940ef4e6849a52a81a6064966629e80ee51c8262a1d41a724f94a64e6826a52b8e4229a81a651c82ca526833652889ee29e82022af949622ca8c90b2d39a2a782ca29e820227a82390b2d6663c389fe07ea1e2805a09aa018b4a1a8810285183ba63d41a7529939a52b91c617e80ee52896663c383360699499097d4ae03086a61aea83a51c93fa52982d652a40ef5298a7a09a94ae080949608e80ee27a9499092c90a52994ae4fe8e4209a949a444949208088c64e6944e1a982d651c40c31a980c108ed496529949223494ae29b8c3a08e949a31f92621dc9106528889e1ce423b52494a6525823a09294a23c38922599a0ce07ea56687ea706805424b5258c3a52b8e4209a822a16f824a803801a3519425092c9c652b8e4209a81ba85e8dd2509423b47186ba08286a60309f3e8838a7a14d817e41b807e01389ee380888908aca7a7d094a652594aa30e8a6e52b8e4227b8a9a09a849a47187522279426006949a27a822a513a8da4ea94724e6826e1ab8dda13793f908ac75229e89ee2af88b27d08a9a38082ca10d82e6354825e376895a4298da6453851255f91168974203444949224294a629e826a52b91c627b8abe21f94aa22c949a39087728ca845e41093fa08a85be1d6875239a801a07482ea27588c600a944e0808e020cc86a21709f7612c422b09a8a7a27b8abe22c887e52694ae52a890a529a32a44f8a6a52b94aa390890a529826a086d0a650941ff992966507ac4da51c41b752b8e4e09a8df289b88b28278a8a21881ea52641a77e7a00e380898282681029b4893612b84aa2778c45041c15a4fe949a51394a212694ae09aa16e525a2f60a886ce04ba7ea0419efa00641074fe8c8e37c8e9e45a8fbe11993ce45b81224598fe64588bba06e94a285b94962a182562a991c627481e604185be24b824a50985ce16c85161908e3e52a866e08a41072968ac64b7a39a25294a622c94921cd9ef1030c18651c825652891c61b086ba082849a52b826a4fe82a6393815a0418fae526896a525a2f60fa80c29fa86ea12f84c206393cd041c6c2041801a064c1d6803418708e803a513947209594aa11d84ca52a944e099802e5288a862a0949616f89c2061949a06486c60e2418752a8a865258a8216f94a251c944e28a89c213a84f209581fe11d81b6099818610486ce5248462007802e00fa46200681120d78922069821a84344f309581fe51c944e11d81b624e801e52891c6196a2c214c88260068df627f92923a088ba118877a52644eb099864612687ce1b194a6918a7b9132c6760a3447700b91c633181d200694268b085bd08ec02e51c94a247186c212694ae09a942639394aa196823a006a20616f8a8207489e20b9441307f893a067a845101c4060549495101c01a59981060c9944e52a810652889d210183e609594a20a38a261ad8c4a51c8e4619788269b687ce2b29152529949204890ce96a9499101c106077942616fa2c20e7c6b651c4107528849a0549496297808209a89d201f806e52a8c4a0e7944e041949a22e87f68aaa5a90e7d4aa1a986ba51ca4564fe83ea19784063bc9d8e35c8c29041d4ae39094a20549496297826a2748df289b826a52b87ea1189f0a4fe8c9204193cd0e2d4ae37c88ba37343738bd94950cbc9da29c895a50980221d4831200889da29c833e50f8a9a046853609581de07488722329f3e053813626d852a32c848a62f944250c942e22794450bdc11a0fd8e32357912a1b99ca27a2839e74642eb0538d510b9c28e8c48cbd0b2ce0208388329748ff5000c4ea000411744b8596106842a70d400311e81160b98d7e27f8eea0008e0238c81fa0408db61a8a5d680741170b2811639282e50b2c5ae045c46ea0e832e13d8e5220986f204582ca00041170b982ea01ba09a2f6a01638081161a8802a00b833240e42eb0b99f9ea0e832e11b8e5220984f611d80010b9e83a13d96661ae86c600042cf43e914a10a84126a242cb1ac855109ac34652b40030b3826a000846e35c832e13d84f20cf8c0635740030b982ca00042e757982e50b3c2e60008b522d982ca26589ba38c42cb1219f3d09ac2ce000416f09a816e0a9429b29d8c5a0cf419b1e9993210a9a11000c2e60cb84f613c846e12285ae000819a36188e62d98d5e8858c060cf419b0b98bd23bf8d89000c46e16b84f61b485fa12284860b98b1e0cb84f233985b63618d7e0a69f6a2d980020b2819a7979e667589e5a0ba9b350b2dd7279e9e766ce82ea79c419b10c841a75b9d7a4219b1e75d9d6639d8b722fe886620784c9000c4f213d832e0b9846e121848a16b85b60a69f6a) (ReplayFast.packedGroup 6 0x8b957608e901208c89fe057811a374824605f825e4548249097c122423a3668a387161d5873644e424b9c6811905fc11a01c817e270a3469f9424705780724eb423b3ba815e55d83ed08bd2ba08b807294780723c38aa227f802224ba4f62a09a5a9a985fe44d8cbe7ee9ae508cc15e01ca522590422f4ae815e3ba83ed08ac11a08a859a019422b0ce944d083cf26586402f386a3da09f802e490811900bc11a386822a19c8faa083997609f802e240420f08a820e1c48e1a8f6821108ac61219d402f00b99ce64b8576639402f00b857a16398dd00bd8d215f991100ac02a00ba745084c11a09f8212656421b1588119084cbee3a4420f35881c9080c33e50f41f73b78f1d07aca862ed41df05d943d074c2b610741a72a69341061c4fe000851105bc27e04c413b13880c1041c10615c854e77141071569dd1024c2d20b68cb1022e82a030810602489f2077824602d80f229e9f421cca21682c80722a6a45a022a51a212813a30f93e66828e1642287dd04ec072010410702489f2077824603c8a7a7d08511024c9f2077824643b81a609c81ce008a82a29e9f421cc8092885a0b201c82fa2e0804e061816e04d8c6607481f604e8106438413b2a6813a9df9f42319813604b89f2091802201c81ea37d8dfe3858e0e07d81062db88121b441f73198ad201041eb01c8a9a26f8c961df87ba1e38cb2357836e90688a222183ca1b9834e04583f633a9e4672885460bd41df43b81a6008809229e9f4227ca82a01c8a9a26889ba07e81f207d821222088da0be81361d18c6632c85121b4847a3978e6234a41a70088a7a01c828e80781f632f4093069802227c8a9a867823631e809223641a700881dea0a81a609886d5069c07200881de885a0b227ca82a2a689a60248cc637280b67d286da6b681a604088da212a0e6442409300881de05381a602441df27ca82a0958536865a63a1628cd9074e82a030409302489f2a0aa1961b6409329e9f4231980221d4a0b227ca82a14281b60bc8c9602480f226ea0be2458cc688386d906dca7a01c8c5e32c41a729e9f4227c80727e78e02061a5e606981363198c961428cb1069ca7a0089f9e80381ce38081fa06487527d0a21682c89f22a68cc637288da1298c8602e8a3a24588ae3068f2e9cb9145061df9e8038e0208c8a7a01c81927d089f22a68e6e3198c9632c957e1a88bca04041071d19dce86740c75098067030a67a0199666030839e095944e019801a17394aa5288a6203085fa8b0865a14685be2a08106061852e0318dc28c09e424548eea3ab81221f88c89031c06651394aa528801a8b085be19689e20308dfa27491c6823a8d652980c61f3802a0ba9495041c9e224b80c237e91c63af835e2d38c1629180efa2b8b19019d44e019947252a865a03083565288a6203ba73a4f3810619d8825041c5ca146865a030a3023ad913e4e68fde1b1822e4fe40ef513806651c851a52a865a27f83565288a6203094a60d7a3023ad91524e681221b181f2061a04e4fe852e52490824f3850e2e6830a1349ce1019d4a252a82620199ff616f80ee529835e041817f42d91429c641070d794a652882627fd85be27094aa29891c6813a346524913252540ef03086b63968dfa5138eea1aca4629ce93264fea0c606593cea1f830a6c29b1639c8aae6c4a5e26c3406727f80c20d594a252a86b603b94a60d7a6564548122423806606e81da55c85bd019d4a603086b60988e5a5288aa286085be270a3960198b120c79a661aca61e7c340ef0308e5a27f944e2a88eea1aca4629ce93fa328a0c60658b3213f830a1309b05030c26a52b80c2041939a0808a7a5259f4203b822a529944e52a85be1f48c3a37c8e428168926458882a52489ea52688be0a5a2d5041c0c2a0e80ee030853601f91c6041801a27b94aa05f85be074822a21f814e232824905fc26a52b944e030853604194aa81691622ee904e45b8e4229e89ee2af88b200681e637c8aaa0a482be3dca83a52981ba2a491c2062892624f89ca29a909a252894e05f949a23187765248dc64448c321fe882e525417f27a887e1ce4107030853601f91c607ca1a20738fae21ca7ea7be40c305f80c2041417f126966605f85be7fd81da279910d05fc1a65288a5a09a94ae51394aa390823a458914206d821a529410752881de513826a52b801a04186ae07a410710194ae51394a200689d237c91c6041825e0a88fae05f94aa24e94ae528801a2748df212691c608e8dce4588bba08394961fa8462202a3a2a118f5e1d3a54d083d1c68bd82ea06e820e16f425f4719f3e22388b237394a9041d3fa528944e09a94ae471949a041a16e3e5814e525423b52b826a81641df52b944e37c826a126803e38785be29689c252a8356390a05a37391622ee914255c894639e81ba207837106de83a513826a52b849a4e6966606d85be07f942652a96b651c41b751394ae4e6a83a5288df209a849a2498a5a27094aa06da05a37394724588262)) (q (ReplayFast.packedGroup 6 0x2af9fd2027815232ca83a142818635790e299e8a9a2aa830e0418116098828ea388ca60ca83da1f782ea1228125045c46a9558f222ea410701c89ee29ea09238683f63838cb24388a9a33a81161208ad20f68e6a1f782e9027c9ee61ea3da0278efe4038e29027e3da1408b6683e89ee7f4a67a61e85022cf8e022678a9a29e80822af8106142813a027a5da224a8e1027c50a27b8a7a2af808a99e8a9a09886aea388e3e16f80c20069722027413b0209fd20228a7a27b8abe99e8b3e2678ae62b88a9a0638272a38813a399418f29e9fd227b8b3e380a67a01c81a5041c0727f4a67a0209f6e61e808a29e89ee054a3061408ae608e8b3e380899e26e8b662b8810606381a7224828d063dfd20228a7a27b8abe99e8a9a2e1a0ca09c8156a3891123999092063a32204ec6ae0c480c1041c0720928aaa041813a0c3415305489ee02083022cf8e02069415307e815206c807204d816606d41b391c815305481a727ba67a7f480722a6808a29e988e2248abe39ba2e204d863a9e1415312481fa27b9fd200880722a68e021a89f66776808a29ea83a824820e04d9a96047816a9e181b2437a6a209c8b3694681de069801605480862b4972608b420f304820e42f9145083cb563ff41fb11b9fd2a0e850903fc67619c818502cc0723078d4101ec0b200b8232a0181fa8268e0208380fe27f9f9e69687ca01e824295f8ecd08cc20e02c86129e840b309f802e08c8236807a47e02c889908cc2e208380fe1e0811a08c81869468f4108cc23e008827e09e806e053a01e95180b2013420f00b8e2a04680fe3e98b1600ba76a37da0828059ed280741c7011951d03fc02e09f84ce09f823600b9bd603f827e87689fe008811a071a1c67eda01e41c81ee57b804e083814e08f420f01c835d071c27e82f418306097521979775047c06e12e8a8600b811e0a3826203c8a3629082da33481c68bd96664448e6a43f8ab61f78eaa38086d1069c23205d411f03c827204781860ec84ba2a182da7dc846e18b863a142a4067d3890a083411f01b813609c84ba0b680f200b811e069824643d81661278f960969665091e44a03c811e01b827212e8246444826a8328111096ca8604d816a20d906d091c4ba0b680f2081820f268a35e22d42072a181361d884a205a9f6620d86b2335416b18d9a85047c27212e8a8620f884a071a47218e86ae047416766890f61d8411f89e87ed03cc02e1c4824602482ca01b825e04d826643d84ba66887621a5820e2018a860969e4a3088a523a18cbe05d80b2807811e4448205002c166002816900cc0f200c42e701da2b1096c25e0b2825a01d83022b89e49096c02e1c482ca097824666890f609682e6174425b097871212483d23868712097802e1a582467928c2630882ca04d90f6668820e02485860b98e86294825a3d68f0608142e72a184b90b2c2ca00b82461c4826643d99a209783ce1248e060f883ce19f867a2e28fda0d242cb1c4802e0b2825e09986961a08e050b2c25e00b82461c4826604d80923c18f020b289fe43b8ed90b2d0de33282e60b2a3c90b9cc3e49542cb0b2837e68342cb777838671542bf382867a41842670979032792425f099802e1c4825e1a386960918cb20af82f28f683dd0afccb202080921ca8ade14042a735e891d099c25e09582461c4802e32c8092099a63a0a8c5ba02b82f9099c25e1c4802e0918cb22a38766091871200b8cb2912825e1a089621a3869e1a5825602080920b282663e582a610e814e26589b60af842610682a26c69cd61169d4a0b98d5643c87d90b9c712439853e74c859e27342bf1c4802e097896210e82460af840a6ca844273742cb02085ba9fa8a861ff88ea21642bf097871200b8246258869632c80827519cf211384526cc9e1e16ea7ea2c988962a188590a8c7120af841a74d425f091871200b8cb2169825e3c18cca1c4802e0918cb209290f2081a3363ce425f3c08f06091871200b8cb202486de27f90f20bca3da1d18d027ba82fa24882ba0a89e09092c25e09242bf00b9e620de88f90a8c2a23fb84261068d1274f42a30a88d2234642a37a58d1677b429777d9ea633f9eb109acc6e210924d092dd960929e21097dd96109840a76c424b1069d4d091e00225c884a20f8856214871200b81520928aa60958ed21a0885a3ca9aea1a7a5c64678245092e0028c18a31091c97221582561a09aea976a40d083c20e25c8a86083a00225c884a21482461c4802e63e8a323fe8f2a1a0869e3389ae9091c2460958a31091ca4e28d8a4228b863e9de423b7d6828e06ba55908cdf6606c9a95083c71200b8cb218b820d08bc5566e8979e777420f1c4802e32c8e066a58b021a2853100bc70e00b417f089801900bc02e05f8369057e8d6046807208b815e0838dd2100964108be47a374820e569981d074ceae3568f0d05fc17e074849904cc1326ed41d305f802e074801905fceea05f422b01985e2006417f01c83e63c3402f08a815e00b8ebe) (ReplayFast.packedGroup 6 0x8049d1a7a980aa11681c1038c01e1c481c63ee9eba0f284fa2aa9ea6038858104ac01e0049ace6d29ca20b0999a0619ea60d383b27988b2e2dc9d1a8fa8f921e8806212ea2429169d8e2e08c023679e8a17e871e01a90a26ee8da214ea555018c01e0d39b4a7469e6272899e667a884220d9e8a01a9bba79f85769559be206b8db614e86323a14013035801e06c9ace0079ca231c81e20778186004846e142a2ba35f8061004c01e0d39ca20169b4a0269d8e081881a004885e2199e9a36188422479e8a1e48b429ad4013007845604a834e0629ca2016809a0b0818e0589d1a3d38f4a0ed8f7e00487a27a99e629fe81a208342070079b4a763845604a834e728805a026a242081818e0589d1a3d38f4a0ed8f7e1e89ea6798a7fa083cd9e9559e7e17e9f75081c01e21788662468d867a641fb0728019078c01e3ee81df022801a00781cb0899e61071c01e1c48ac23ee41b300781b106dc18606cc7127f48fb906ac90a3ee418f02a845a3d4416f02a845a88c415f51987aa5f38ace1759125054c01e1ef413b2d282dd04cc36602884463e341270ac82b64049379018c01e7ac834e7a69ea680487aa2dc8b2e2ec90ea3cf8062798411b7a9837643c9e89045c0f2043c01e1c6410736c8ff22158c6903fcb761e58bb103bc01e1bca52d02cc66e91e407b007a47501cc01e0a3402b007807232c90f666891a600a804601f8efe3c09f5609c820501cc01e00091a600a802229d804601f8efe3c0818601c807a04da456895814a7cc9f560988ae20a0874101ec01e3579666049802206987667e09f3d01cc01e00a8b0a42e8df60a6404700a8e2900bc01e1bc402b0078be60088fa64698a7600b8e163888d7e6688cb243d802a007813609c8282236a55900ac01e2f08bd204d88e22f98fa6469807e0088a760138be20cf858600a863e6f9a33620ea7ed00bc01e2f98fa600b9f5e2918e020a6403b3098e8500bc01e2f98fa6469807e00b801e29d91a60a6a8c2078402f00791a601f8a7680581e1007c01e1698105007c0720118116046827e09e801e0868212490867600b89722a886923f19ae900bc9720728c5200b8ce21f59ae9007c07a09e827e0a28072011811600b811a19d823e25c995a3a4854a757a7a27dd869200e801e89ca0fe2c888d63388b4a57a881689e407b09e827e0a28152046807a884884a2148bde2d59b729d98aae36c841e2a89ae901ec04601c867609f81166568e92087807a043407301e8672011811a01c827e30d407301c934209f80460a28152045811a02c80ee2599186243815e6da86b604e40ef884861a1cb40b309f8262008802e02c83fe2df85668518ca66ba872d02cc15204680b21aa8c05011c04601e80ed011c70a09f8676054802e01c88c21bb81860118b8e86f40ef1c28369011c04604c8119011c0ee06d815200b8072011982e0ff85d9011cd6a352904603f815201c8fc2011a38e07140ff2d5802e2b640ef03f802e0ff802225c885620f818e35a9046314a2123d780ee38da7062628db28474153054810606a815306c816e09f828a00b811a57b81de054870a05b41df2f7897106ccdc206c416f05b867506cc02e16982f28c181fa06c415f370807a057416f09f816e0778262045802e0469b9263a98ee6df84166fc828a375820e31a9aea1898e5e33b856d083c02e07781166e4816e6df84166fc811a2d5997d05bc20e077802e09f82f28c1816e6fc420f09f820e077811600b9b926539ba5083c1de045802e09f9b922be9ba5077c262008802e04681ba077820e5c9822e16981522cea7062d59aae0a2883e2da8af639f422f08385a6077820e5c981ba098802e046822e2cea7068849aae2da8db26ba422f19c818608381ba01e802e046807205b9cca599855e1bb86a67c99e51083c1ba00b811a041997d07ec16e7b341df06ea8d606e861292685a62a0892e098802e0468b6a1879ae506fceba93541b713e81c906cc11600b9dbe7b3840e78b41ab00b82760464153045802e6e3815277541a701b812e0ab418f0a1818505fc0b64dc4153045802e6e39b9a7c4411718586761c2811504ec11a01c807a14781be56d95de3b28ed65734117045861619d411729f811503bc02200b8a4627880ed045c02e046813618a86167929f66915868a2b8847e140827e0a2827a2c58b066ed9a061088b0d041c02e2fd409f1b8907650e401700589ee29ea83a58e8abd005c09e0549fd201c8d5e0228016041811601f8b8683281564449092049c17e0b341170808a7a7f4808a01c828e14d8262510831230f9586060a3ad041c01627b8a7a8249fd2022809e054807232c818635790e20418e1a383811605d8db608e41177f4808a01f8b8683281e205581aa4449aa642483d9041c07216aa29242a401727b8a7a2af9fd2027815201c8cb2a0e850a35790e22a681060059f8642a9a5209c87c26b988424518dba891410799e9fd20cb40173788dde27b8a7a8248e0e386802201c8016))) (q (q (ReplayFast.packedGroup 6 0x79dfd017c01e79a405b0079cfd015c01e74e40530079e6d010c0f20078042014865e0154053010801e508866e0154043522801e510865603c805500ecc3e0014033150856a24c9c1d004c01e015400b007a67a3ba8055001c00aa0e801e0029fd299e80c22aa830e0019eb2004801e002a67a7f480c21428041004c48a1389df5002c01e3ee80f2007800a010801e0019eb20748fb9002c01e3ee80067ac8eae0304007001801200283a6018400b007800677d8032002844a10f8b466d282be763400b00780320179e9a77d8d0a001805a0048c72002806500cc006017801231c87e6364400b007805e7a68d0a001805a00493e20ea83ae0c89ace798815e7a9400700780060179e9a746803a77d8d0a01680326b3875e01484460048c720029d8e9378e8e01a81260c3406b02090d5002c49e4159411001c01e00c9ace746803a0179e9a77d8d0a0169b4a924816e30080060029d8d00cc01e746803a77d801201da44a7a99e6200c806e6d240330078c7201780129128d927a69df634280321bd94a5014c01e0049f6a7a2805e7a6803a77d8d0a0168c724f88d92412a44a0bf9ace014879e029403b00e8063018818500ec01e004803a6b3805e7a683c27b88119019d3be9499411017c08e01a805e0079ace7988042089801a5099f9e019408f007805e03c871900cc0760b481a604b85ba00ca6aa8f386969ee4033007a52a00ca15101ac01e00482d2023807601a82a2854406b007805e31c801202683c60a59ea60249d1a0239df601a9d8e10f805a1e487c6025409b0078092746808e02b805e77d806a763843e00480760168c7229985ee1e487c67a98296025de8a2ca80fe20685b9024c01e00482d202381a601d99e667a83aa2a3a57e27e81ee12a98f5023c01e01780120239bb2746408f0079b4a77d805a0048b7a9d88f9e91290ae7a99e620c685a67ad406b007801201d805e77da44a7a9806a0ea9e62746806e6d2808e7ad831a4368f1a0889e4618b8e09023c2e6004406f007801228f8f9e42b831a8ac9eb501ad972004405f06c8012017846e9b7801e142a2ba06a405f0079d8e007805e06d4063007805a1c48fba7ae830699e93e9017c01e004803a6b3805a0f083a679882c6746822602884520c58f9a3cf801a03780ea9a9805e1e485f27a2403b00483be00e405b00780120169ace007834e0189df606c8185018c01e0d3839a3e99ea5016c01e0d3803a77d80620169ea5018c01e0e59e61016cfa6004403b0718185004c01e004806232c849e0079ca2004803a0169e8a01a812e32c9df667999ea7869f323f68e3a09b86a68b8906285984ba7468fca04c9acd018c06200e801200781b2142a2ba3ee890a23f964d018c486004405b2108086859403b0079e6200e9ace31c80627a9806e007803a6b380120169e9a31c808e77d8d0a080408f03884720cf90c501bccb203883ca0614063007801200e9ace798805a7a68cfa080405b0079ca295585760089be206b81a500ec01e7a6803a77d806201b99ea0048472679a8c631c8142052a86209b8dee7c78ae27e69d1a0289ca20d6805a5859e8a2d0879e79882260398f363de82ee839a55501bc01e72880127e69d1a0d6805a76381ca114a3fe3e68f3e02880dd018c01e7289e9a31c9ea68048b2e2dc838e1ea8bb243a8f3e79882264a5403b00780d67a680127288c7212f8d0a0df8cb200e9ea636493e29ed83d6125808e052a1e500ec01e00484be32c803a1be9d1900ec01e00484be04b8cb2728837e7a6805a67999ea029879e0549e8a21380cd004c01e728801277d8cb20189ace016837e00e800b0079df66d28136072801e7a68866026844a31c81320379d1a3cc8f4600282921249406052a76d00ec01e6d2801277d80626b39ca20df805a0268cb204d99e667a806e08581320379d1a3cd8f7a12d9e8a7988b4213994360bb9ea67ada55615d8b8a2d29be204e88e200e406f007806207e9acd018c0120188092007806e32c8136055890a0478fb9024c01e728801277d809202d9d1a0d4809602a8062339806e32c81366d2844a03d8a167a28b4205588462429f023ee82a65e19ea5024c01e02a806201b801232c80ba024811102ec90612e4093007809201b8cbe32c81360138cc6951802a07a815502ac01e018801232c809231c8d9212e80ba02a80d300782f902ec01e6d2801277d9e9a31c9ca232c806212ea6c2219940636580b602e9d1a0d493d6034811d02ac06e0448bea8304063007806e0049df66d28c720189e9a2198d0a53b9f3a22aa6c20ae878a82c8111018c06e00480620078cb204d81561248165018c01e02a806e0048cb204d9ca205584b67a28b4201840ab01b812a0079ca20049df674683526d280aa1ed8f9240b8cb204d809231c99e667a815694684b62068a8620d9e8a01a8b4205a873e32f87927f4829d04ac01e0049df67288c722779ea60a583824f840130078c720049ace0389b4a728818604a834e0ec83ca) (ReplayFast.packedGroup 6 0xa1a85be07c859a00f89fe19985c6051851a257948e1ab808e50690824fa8b9a0c28059013c036000859a00c804e18191724088052015a86a006809e02ca81a0d8a2a5015c5be475809d014c00200c804e00da83a0c3805216f8a6a01e405329e906e00c806e8d5404f5448a7aa0e906e546803200ec06e7f7403700c8eca3b880caa0e9511001d48232d9439000c25600c803600e86c203080020ad8ee210b801a523809216f88765b48d4d000c20a7cf815a1b080c21ae825600c80fe013802e5fb9482503951219482d60c39e1a0fa84c601580ea1ba8d7253a800631294d62a180027c0404f0088a7a41b82560829f3e04b853601f89ee0048a7a1ae8ea222280a900ec03600c80a25128652013801a0ad9462a0e8a7a519906e00e945630e80ba001404f028803200d944a1948e460958012024802e51885be10b89c251b804e0229455013c012518809216f89c2028803219487ce002946500dc0321a980a200d842e1ad946d00dc6a60288032518a83a29e86b61ab906e0c3946e4fc88b2320915e45a91167b1403301380321a9803651a403300c93b6036805100dc04e03c951e48280321ab941602b801286881f254380a6537897a53ca16a05c8cc681780ae01380f25478032004950e02994de098809216f89c22968346023a66a23380369659e81029c0ae482804e1ab941603c951e37c80320d18a86029944299894f217186627ec40af482804e1ab941603c951e37c834600c801a03785d6a0e8a7a14d906e545a66601f88b262c8c822d6916a4458d3602b814e10681be056a4a502be83a5458c42537404f03c951e48280325228e4e02f801a004950e014a86a86885be29689c202b946a0139e8210c817a16880d222e94dd02bc0be00680125438032014a1a203c951e48286ba50589fe7f380fe7e7819207380ae3e180d253c897a53740bf03c951e522803208582aa03793b6a0e951602f946a1ae820a093941502fc03208580dea0e951603c951e52280be51040f3042801a03c946a99e803201486b607c948a51080e6171851a01a9f96807410b00ca67a0ad950d03cc6c200ca67a01440e703c864a1999489036c012036408b2a180e5015c64e0fa84c601540130048089030c01203041070048325031c01203140ff004819d032c01203240fb004a7e503dc01214340a3004944d026c01251c408700494a1020c0124e6407300494a5013c0121b3402b00493f9003c012046400343c885200a884e000895601c4003214802a0008b6236c8de5000c012214883a2108086213a27a000899a24e892e003812604482da04d802a061804e87380fa8c9400f24b800e17c4003214883a213890a81b8a5200490f202680020cf8aa60658082198a0c6632842a62e408300490f2026802a0008aa602080a204d83fa0fc811a5c940f398b9441037c0121b2408f037800a530810603786b651d80de03c94c603d8ee6041808e03782b64d986c6a1a803e03f85be73ba072a064107041939d023c08e514410703d82b203780f399e94bd037c0f253240bb3198a8658e906d023c0f253280ba1b0808e1aa9609023c0ba99e86c203d80de52f8ede1948e46023a066803962a042960102ee67a02e80f503fc0f613593fd037e67a1b080f603794bd03cc0fe29e89ee82480f23a3906e2aa94c603d830e01bcc3e19a806e001407b30f866a01e403b212803903cd4c603da83a03c40ff03d80f253140f7004949103cc42e52f40df0ac962d029e1a285a80a605c8cc502ec2b252f40b318185d6079a039023c2b6549407b1c0860501bcd6e58e4053948950d002cdfa3ba800a8708052008800a3ba8dfa86c8e2e3a28d3e32e8f128e1806d014ceea0028dfa0088eb238d400b004a67a27f9666004800a0cf866299e802e27f8eea1b0822a014400b004807a1ad89fe99e833e02c800901ec0120608009011c0125994043004835d00cd4aa004dfd2045871200c801225c84fa148880281080422bb83fe3298ffe215826202388de89e867a3c28e2d004c11603c8032004871213b8046010868613e813d011c0de01e811e04d8761004c03213e84ee1c480f20048af22f38cf29f182ba89580f5004c03213e84ee1c480421a180f2916868238e80460528aea123a12e004813e72d842a7b2404703c813e037403300c8042045867e14140333c0810e3c080f2011803225c83fe3148d6a008833e8518f5e38d898a278a72e9c1810602e40333c08042011867e03c833e04aa32e446922a41c972689580de03f8032033412b21a801103cc11603c85f5011ce2a35a8045007c01e07d412700790f5047c01e066411b00781fd044c01e43840ff0078d5d03dc01e36a40eb00788f1009c01e00940e70078f15038c01e2ae40df0078e51035c01e33040cf007882502ec01e05d40ab007a559029c01e8b940a30079979026c01e6684097007a2f5024c01e7fd408f0078c9d020c01e64640770079e6501bc01e32c406b0079e31019c01e7974063)) (q (ReplayFast.packedGroup 4 0x1da1de33aa56100ac01200b8005005c01600a8036001800200c943a011866680381ba07685be34395121af800600a803600080467e7a00e076943a00c866606e85be343951200f800a54281ce27f8146008a1de01390ba01480b6034834203e9f0630e808e0ae898d014c1021aa9f75013ce1a01883ca03d403f1afa09aa0180ee05f810100dc00600c8ebe3b780367f7800a542402b00182b200f800600a8031010c00200c938e9c693b100fc00600c8ee22aa800204182b2803a06602781ba16f8d4e1aa939500ac00210b93b9001c0c2001809a1aa80c5001c00601c80c299e804200c80862988002020a68600a86be031400700280c1000c00216680c600fa67a00c80020138052001859a520865201585bea1a85ea8a99f9601a405706e8a6a50e8dd2250400714d948219480ce166943a8a985c67f3801a00185bea35a7a201a40531ad803d013c3a27f3a1a2056a86a16f803e1b186b600c8ee206e81ce075802221d80e63eb8d4e55ca7164fd947a41f8a12002905a78d948500fc00200c80360138aaa0ad842e0069216a1aa1a216f803e53880d2025866a05e81ba027a3c255c85c6829403fa1a85be2708a62014803e19985c605186021644053) (ReplayFast.packedGroup 3 0xc801a002801e008801a002801200580060008032518951250e91d600385bd008c01a002802a0048016000803200893ae5188d325444023006800a001800200c801f01282b24ee400b00a8016001800200c801e298800a00880264e493b24e3939605185c681a9156408a4f1009c0060ac801d008c00600782b2002802200c801e298802a00480024ec938e00385be27080424548122423a04e8d1957202380fa06e8025007c00600080124eb8016518802a00c943a171814600794828a98e460948eb64a38a5612f80d6038401f0028012199950a007805e3868eae1ac8066))))) (ReplayFast.packedGroup 1 0x18032000800a0aa8216011a83a4ec803a83b400b0018002))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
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
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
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
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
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
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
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
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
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
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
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
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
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
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  intro h8 h16 h22 h70 h72 h78 h90 h92 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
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
  have good : Claims4 f s31502 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 28 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1094,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z1094,Z1094⟩,⟨bk109.1.1.2.2.1,(zp true [31,35,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z182,(m.conC 3 (by decide)),Z182,Z182⟩,⟨(R Z1249 u86 86),(R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2086,(zp false [17,23] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2848,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2848,Z2848⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1487 u31 31),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨bk45.1.2.2.2.1,(zp false [29,63] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [23,29,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(zp true [31,47] [16] 1 0 (by decide)),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u16 Z1645 16),(zp true [22,31,47] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.2.1.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R u124 (zu 63 1 [59,55,31] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1154,(R (R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u8 8) u72 72) u90 90) u126 126),Z1154,Z1154⟩,⟨(R u70 Z1982 70),(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u22 Z2750 22),(zp false [17,23,24] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 61 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1308,(zp true [11,19,26] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z2175,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2175,Z2175⟩,⟨Z2868,(zp false [20,23,51] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R Z615 u92 92),(zp true [11,37] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1517,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1517,Z1517⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z985,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z985,Z985⟩,⟨Z1755,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 41 1 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1181,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1181,Z1181⟩,⟨Z2025,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2025,Z2025⟩,⟨Z2796,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2796,Z2796⟩⟩,⟨⟨Z345,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),Z345,Z345⟩,⟨Z1324,(zp true [11,22,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u43 Z2225 43),(zp false [20,57] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,(zp false [20,29,33] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [22,26] [16] 1 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 Z1601 95),(zp true [19,26,38] [] 0 0 (by decide)),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,20,33] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3181,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3181,Z3181⟩⟩,⟨⟨Z1002,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),Z1002,Z1002⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 10 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u22 Z1202 22),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2054,(zp false [6,29] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2828,(zp false [17,53,54] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z483,(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),Z483,Z483⟩,⟨(R Z1410 u92 92),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2946,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u95 Z1617 95),(zp true [19,47,62] [] 0 0 (by decide)),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R Z2484 u80 80),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3266,(zp false [29,57,63] [] 0 0 (by decide)),Z3266,Z3266⟩⟩,⟨⟨Z1028,(R (R (R (zp true [7,19,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1028,Z1028⟩,⟨Z1875,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1875,Z1875⟩,⟨(R u124 Z2659 124),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1100 22),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨bk109.1.2.1.1.1,(zp true [31,37,62] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk113.2.2.1.1.1,(zp false [17,18,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 55 2 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2097 u72 72),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2852,(zp false [18,29,39] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z559,(R (R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72) u126 126),Z559,Z559⟩,⟨(R u95 Z1493 95),(zp true [14,31,37] [] 0 0 (by decide)),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨bk45.1.2.1.2.2.1,(zp false [53,63] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u124 Z3080 124),(zp false [23,39,63] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z958,(zp true [35,47] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R u95 Z1660 95),(zp true [22,37,47] [] 0 0 (by decide)),(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,18,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 37 3 (by decide)),Z35,Z35⟩,⟨Z1161,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z1161,Z1161⟩,⟨(R u70 Z1988 70),(zp true [35,37,62] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2763,(zp false [17,23,51] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 61 4 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1312,(zp true [11,19,38] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2195,(zp false [20,23] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨Z2873,(zp false [20,23,63] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1523,(zp true [19,22,31] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R u109 Z2328 109),(zp false [3,17,54] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk109.2.2.2.2.2.2,(zp false [24,53,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z990,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z990,Z990⟩,⟨Z1772,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,29,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u95 Z1185 95),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2035,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2035,Z2035⟩,⟨Z2808,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2808,Z2808⟩⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1330,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1330,Z1330⟩,⟨bk107.2.1.1.1.1,(zp false [23,29] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2889,(zp false [20,29,54] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z724,(zp true [22,41] [16] 1 0 (by decide)),Z724,Z724⟩,⟨(R u95 Z1605 95),(zp true [19,31,38] [] 0 0 (by decide)),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,23,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3232,(zp false [29,33,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z1006,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z1006,Z1006⟩,⟨Z1837,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,20,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 48 2 (by decide)),Z139,Z139⟩,⟨Z1208,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z1208,Z1208⟩,⟨Z2061,(zp false [9,17] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨Z2835,(zp false [17,57,63] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,35] [32] 0 0 (by decide)) u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1418,(zp true [11,47,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.2.2.1.2,(zp false [29,33] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2965,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u95 Z1621 95),(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨bk49.1.1.1.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 63 0 [62,55,31] (by decide))⟩,⟨⟨(R Z1037 u92 92),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1882,(zp true [28,31,37] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u124 Z2665 124),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩,(zb 25 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 31 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u22 Z1108 22),(R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1964,(zp true [31,41,55] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z193 u72 72),(zb 57 0 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1275,(zp true [11,14,31] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R Z2101 u72 72),(zp false [17,53] [40] 1 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2856,(zp false [18,29,63] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨Z579,(zp true [11,14] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1497,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1497,Z1497⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 Z3095 124),(zp false [23,53,57] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z967,(zp true [41,47] [32] 0 1 (by decide)),Z967,Z967⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [22,41,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1172 u31 31),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2003,(zp true [37,47,55] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨(R Z2783 u86 86),(zp false [17,23,63] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z323 u8 8),(zb 62 1 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1316,(zp true [11,19,62] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2204,(zp false [20,29] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z2877,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,47] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u22 Z1530 22),(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z994,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z994,Z994⟩,⟨Z1780,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z1780,Z1780⟩,⟨bk113.2.1.1.1.1,(zp false [9,17,23] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u95 Z1189 95),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2044,(zp false [3,29] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2815,(zp false [17,29,53] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z406,(R (R (R (zp true [7,25] [32] 0 0 (by decide)) u8 8) u72 72) u90 90),Z406,Z406⟩,⟨Z1368,(zp true [11,31,37] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨bk107.1.2.2.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2893,(zp false [20,39,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u95 Z767 95),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1609 95),(zp true [19,31,62] [] 0 0 (by decide)),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,23,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R Z3237 u31 31),(zp false [29,39,63] [] 0 0 (by decide)),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z1010,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z1010,Z1010⟩,⟨Z1851,(zp true [26,28,47] [] 0 0 (by decide)),Z1851,Z1851⟩,⟨Z2628,(zp false [9,23,53] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 51 2 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u22 Z1216 22),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z2072 u8 8),(zp false [9,53] [40] 1 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2839,(zp false [18,23,24] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1425,(zp true [14,19,22] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [29,51] [46] 0 1 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R u124 Z2986 124),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z883,(zp true [26,28] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1625,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 63 0 [61,47,31] (by decide))⟩,⟨⟨(R Z1041 u92 92),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1886,(zp true [28,31,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u124 Z2671 124),(zp false [9,29,53] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 33 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1148,(R (R (R (zp true [7,25,38] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1148,Z1148⟩,⟨(R Z1969 u6 6),(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2736,(zp false [17,20,53] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(m.conC 8 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1302 u90 90),(zp true [11,14,55] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,63] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2860,(zp false [20,23,24] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨Z606,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),Z606,Z606⟩,⟨(R u95 Z1505 95),(zp true [14,38,47] [] 0 0 (by decide)),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨bk109.2.1.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z979,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z979,Z979⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 39 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1177,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1177,Z1177⟩,⟨Z2020,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨Z2787,(zp false [17,24,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z341,(zb 62 5 (by decide)),Z341,Z341⟩,⟨Z1320,(zp true [11,22,37] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2881,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z2881,Z2881⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [19,47] [16] 1 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u78 Z1548 78),(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk109.2.2.1.1.1,(zp false [3,18,54] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3173,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z3173,Z3173⟩⟩,⟨⟨Z998,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z998,Z998⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 15 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 47 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1193,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1193,Z1193⟩,⟨Z2049,(zp false [3,39] [46] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2820,(zp false [17,39,53] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1383 u31 31),(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,63] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u95 Z1613 95),(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨Z2456,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2456,Z2456⟩,⟨(R u95 Z3252 95),(zp false [29,53,54] [] 0 0 (by decide)),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z1021,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),Z1021,Z1021⟩,⟨Z1862,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1862,Z1862⟩,⟨Z2651,(zp false [9,24,39] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 21 1 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 53 1 (by decide)),Z175,Z175⟩,⟨Z1234,(R (R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1234,Z1234⟩,⟨Z2078,(zp false [17,18] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2843,(zp false [18,23,53] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1435 u60 60),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨bk107.2.1.2.2.1.2,(zp false [29,54] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [23,29,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u16 Z1641 16),(zp true [22,28,31] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R u124 (zu 63 1 [62,59,31] (by decide)) 124)⟩,⟨⟨(R Z1089 u86 86),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1890,(zp true [31,35,37] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2677,(zp false [9,53,63] [] 0 0 (by decide)),Z2677,Z2677⟩,(zb 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 28 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u22 Z1096 22),(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨bk109.1.1.2.1.2,(zp true [31,37,47] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z183,(zb 54 5 (by decide)),Z183,Z183⟩,⟨(R (R Z1250 u72 72) u86 86),(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨Z2087,(zp false [17,24] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2849,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z2849,Z2849⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1488 u31 31),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨bk45.2.1.1.1.1,(zp false [33,53] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z936,(zp true [31,55] [16] 1 0 (by decide)),Z936,Z936⟩,⟨(R Z1647 u31 31),(zp true [22,31,55] [] 0 0 (by decide)),(R Z1647 u31 31),(R Z1647 u31 31)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,18,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R u124 (zu 63 1 [59,47,31] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 35 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1155,(R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1155,Z1155⟩,⟨(R u70 Z1984 70),(zp true [35,37,47] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u22 Z2753 22),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 7 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1309,(zp true [11,19,31] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2176,(zp false [18,29] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2869,(zp false [20,23,53] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [11,41] [32] 0 1 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1519,(zp true [14,47,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [24,29,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z986,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z986,Z986⟩,⟨Z1756,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1756,Z1756⟩,⟨bk113.1.2.2.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 41 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u95 Z1182 95),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2028,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),Z2028,Z2028⟩,⟨Z2797,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2797,Z2797⟩⟩,⟨⟨Z346,(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),Z346,Z346⟩,⟨Z1325,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1325,Z1325⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2886,(zp false [20,29,39] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z716 78),(zp true [22,28] [16] 1 0 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u95 Z1602 95),(zp true [19,26,47] [] 0 0 (by decide)),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,20,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3182,(zp false [29,33,39] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z1003,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),Z1003,Z1003⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u22 Z1203 22),(R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2055,(zp false [6,39] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨Z2831,(zp false [17,53,57] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1414,(zp true [11,38,62] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2952,(zp false [23,24,29] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u95 Z1618 95),(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R Z2485 u80 80),(zp false [3,29,39] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3267,(zp false [39,51,63] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨Z1031,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),Z1031,Z1031⟩,⟨Z1876,(zp true [26,41,47] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2660,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z2660,Z2660⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 31 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u22 Z1102 22),(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1939,(zp true [31,38,55] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.2.1.1,(zp false [17,18,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z190 u72 72),(zb 55 3 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1254,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1254,Z1254⟩,⟨(R Z2098 u72 72),(zp false [17,29] [40] 1 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2853,(zp false [18,29,51] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z565,(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),Z565,Z565⟩,⟨(R u95 Z1494 95),(zp true [14,31,38] [] 0 0 (by decide)),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨bk45.1.2.1.2.1,(zp false [53,63] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u124 Z3083 124),(zp false [23,51,53] [] 0 0 (by decide)),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z959,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z959,Z959⟩,⟨Z1666,(zp true [22,38,41] [] 0 0 (by decide)),Z1666,Z1666⟩,⟨bk113.1.1.1.1.1,(zp false [6,18,63] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 37 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1164,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1164,Z1164⟩,⟨(R u70 Z1989 70),(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2772,(zp false [17,23,53] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(zb 61 5 (by decide)),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1313,(zp true [11,19,41] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2201,(zp false [20,24] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2874,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u22 Z1524 22),(zp true [19,22,38] [] 0 0 (by decide)),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨Z2329,(zp false [3,17,63] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨bk109.2.2.2.2.2.1,(zp false [24,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z991,(R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z991,Z991⟩,⟨Z1774,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1774,Z1774⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 42 0 (by decide)),Z88,Z88⟩,⟨Z1186,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),Z1186,Z1186⟩,⟨Z2038,(zp false [3,17] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨Z2809,(zp false [17,29,33] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1333,(zp true [11,26,31] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨bk107.1.2.2.2.1.1,(zp false [23,33] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2890,(zp false [20,29,57] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨(R u16 Z726 16),(zp true [22,41] [32] 0 1 (by decide)),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u95 Z1606 95),(zp true [19,31,47] [] 0 0 (by decide)),(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,23,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3234 u31 31),(zp false [29,39,51] [] 0 0 (by decide)),(R Z3234 u31 31),(R Z3234 u31 31)⟩⟩,⟨⟨Z1007,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z1007,Z1007⟩,⟨Z1840,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1840,Z1840⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,23,24] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 48 4 (by decide)),Z141,Z141⟩,⟨Z1210,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1210,Z1210⟩,⟨Z2063,(zp false [9,20] [40] 1 0 (by decide)),Z2063,Z2063⟩,⟨Z2836,(zp false [18,20,23] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1419,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1419,Z1419⟩,⟨bk43.2.1.1.2.2.1,(zp false [29,33] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z2970 u60 60),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u95 Z1622 95),(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,29,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨Z1038,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),Z1038,Z1038⟩,⟨Z1883,(zp true [28,31,38] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2666,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z2666,Z2666⟩,(zb 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 11 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u22 Z1110 22),(R (R (R (zp true [7,25,31] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z1965 u6 6),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z194,(zb 57 1 (by decide)),Z194,Z194⟩,⟨Z1278,(zp true [11,14,35] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2857,(zp false [18,51,54] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,22] [16] 1 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1499,(zp true [14,31,62] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u124 Z3099 124),(zp false [23,53,63] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z968,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z968,Z968⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [22,41,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.1.1,(zp false [6,20,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 38 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1173 u31 31),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2006,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,⟨(R (R Z2784 u86 86) u126 126),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R Z324 u8 8),(zb 62 2 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1317,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z1317,Z1317⟩,⟨Z2206,(zp false [20,33] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z2878,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z2878,Z2878⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1532,(zp true [19,22,62] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk45.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R Z3153 u126 126),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z995,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z995,Z995⟩,⟨Z1781,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 44 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1190,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),Z1190,Z1190⟩,⟨Z2046,(zp false [3,29] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2816,(zp false [17,29,54] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [7,25] [32] 0 1 (by decide)) u8 8) u72 72) u90 90),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1369,(zp true [11,31,41] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨bk107.2.1.1.1.2.2,(zp false [23,54] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk49.2.2.2.1.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R Z772 u80 80),(zp true [22,62] [16] 1 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1610 95),(zp true [19,35,37] [] 0 0 (by decide)),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,24,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u95 Z3241 95),(zp false [29,51,53] [] 0 0 (by decide)),(R u95 Z3241 95),(R u95 Z3241 95)⟩⟩,⟨⟨Z1016,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),Z1016,Z1016⟩,⟨Z1853,(zp true [26,31,35] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2647,(zp false [9,23,63] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 51 3 (by decide)),Z165,Z165⟩,⟨Z1219,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1219,Z1219⟩,⟨(R Z2075 u8 8),(zp false [9,57] [46] 0 1 (by decide)),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2840,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z2840,Z2840⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1427,(zp true [14,19,31] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk107.2.1.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u22 Z894 22),(zp true [26,47] [16] 1 0 (by decide)),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u16 Z1637 16),(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 63 0 [55,47,31] (by decide))⟩,⟨⟨Z1042,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1042,Z1042⟩,⟨Z1887,(zp true [28,35,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u124 Z2672 124),(zp false [9,29,57] [] 0 0 (by decide)),(R u124 Z2672 124),(R u124 Z2672 124)⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1149,(R (R (R (zp true [7,25,41] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1149,Z1149⟩,⟨(R u70 Z1973 70),(zp true [31,47,62] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u22 Z2744 22),(zp false [17,20,54] [] 0 0 (by decide)),(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(m.conC 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1304 u90 90),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,63] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2864,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z2864,Z2864⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [11,26] [32] 0 1 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u95 Z1506 95),(zp true [14,38,55] [] 0 0 (by decide)),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk109.2.1.1.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z981,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z981,Z981⟩,⟨Z1731,(zp true [22,47,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 39 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1178,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z1178,Z1178⟩,⟨Z2021,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2021,Z2021⟩,⟨Z2790,(zp false [17,24,57] [] 0 0 (by decide)),Z2790,Z2790⟩⟩,⟨⟨Z342,(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),Z342,Z342⟩,⟨Z1321,(zp true [11,22,41] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk43.1.2.2.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2882,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3176,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3176,Z3176⟩⟩,⟨⟨Z999,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z999,Z999⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 47 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u95 Z1194 95),(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2050,(zp false [3,51] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2821,(zp false [17,39,63] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z455,(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),Z455,Z455⟩,⟨(R Z1385 u31 31),(zp true [11,31,62] [] 0 0 (by decide)),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u95 Z1614 95),(zp true [19,38,62] [] 0 0 (by decide)),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨Z2478,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z2478,Z2478⟩,⟨(R u95 Z3255 95),(zp false [29,53,57] [] 0 0 (by decide)),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z1022,(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1022,Z1022⟩,⟨Z1869,(zp true [26,31,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R Z2652 u60 60),(zp false [9,24,53] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 54 0 (by decide)),Z176,Z176⟩,⟨Z1236,(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),Z1236,Z1236⟩,⟨Z2080,(zp false [17,20] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨Z2845,(zp false [18,23,63] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1437 u60 60),(zp true [14,22,55] [] 0 0 (by decide)),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [29,63] [40] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [23,29,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(zp true [26,62] [16] 1 0 (by decide)),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u16 Z1642 16),(zp true [22,28,47] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨(R Z1090 u86 86),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨bk45.1.1.2.2.1,(zp true [31,35,47] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2681,(zp false [9,57,63] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 28 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u22 Z1097 22),(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨bk109.1.1.2.2.2.2,(zp true [31,37,55] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z187,(zb 55 0 (by decide)),Z187,Z187⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2089,(zp false [17,24] [46] 0 1 (by decide)),Z2089,Z2089⟩,⟨Z2850,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z2850,Z2850⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1489 u31 31),(zp true [14,28,35] [] 0 0 (by decide)),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨bk45.1.2.2.1.2.2,(zp false [39,54] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z941,(zp true [31,55] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R u95 Z1653 95),(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zu 63 1 [55,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1158,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z1158,Z1158⟩,⟨(R u70 Z1985 70),(zp true [35,37,55] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u22 Z2754 22),(zp false [17,23,29] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 61 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1310,(zp true [11,19,35] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2177,(zp false [18,29] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2870,(zp false [20,23,54] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11,47] [32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1520,(zp true [14,55,62] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk109.1.2.1.1.2,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk45.2.2.2.2.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z988,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Z988,Z988⟩,⟨Z1768,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u95 Z1183 95),(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2029,(zp true [47,55,62] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2806,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2806,Z2806⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1326,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1326,Z1326⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2887,(zp false [20,29,51] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [22,31] [16] 1 0 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u95 Z1603 95),(zp true [19,28,47] [] 0 0 (by decide)),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,20,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3184,(zp false [29,33,53] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z1004,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),Z1004,Z1004⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.1,(zp false [9,20,29] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 48 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1205 22),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2057,(zp false [6,53] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨Z2833,(zp false [17,53,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1415,(zp true [11,47,55] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk43.2.1.2.1.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2956,(zp false [23,24,39] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u95 Z1619 95),(zp true [19,55,62] [] 0 0 (by decide)),(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R Z2486 u80 80),(zp false [3,29,51] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3268,(zp false [39,53,63] [] 0 0 (by decide)),Z3268,Z3268⟩⟩,⟨⟨Z1034,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),Z1034,Z1034⟩,⟨Z1879,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1879,Z1879⟩,⟨(R u124 Z2662 124),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 31 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u22 Z1104 22),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1943,(zp true [31,38,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z191,(m.conC 9 (by decide)),Z191,Z191⟩,⟨Z1255,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),Z1255,Z1255⟩,⟨(R Z2099 u72 72),(zp false [17,29] [46] 0 1 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2854,(zp false [18,29,53] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u95 Z1495 95),(zp true [14,31,41] [] 0 0 (by decide)),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u124 Z3089 124),(zp false [23,51,63] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z960,(zp true [37,47] [32] 0 1 (by decide)),Z960,Z960⟩,⟨(R (R Z1677 u80 80) u92 92),(zp true [22,38,47] [] 0 0 (by decide)),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2521 113),(zp false [6,20,23] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1167,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1167,Z1167⟩,⟨Z1990,(zp true [35,47,62] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R Z2781 u126 126),(zp false [17,23,54] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z300,(zb 62 0 (by decide)),Z300,Z300⟩,⟨Z1314,(zp true [11,19,47] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2202,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2202,Z2202⟩,⟨Z2875,(zp false [20,24,29] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,62] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1526,(zp true [19,22,47] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z992,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z992,Z992⟩,⟨Z1775,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1775,Z1775⟩,⟨bk113.1.2.2.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 42 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1187,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Z1187,Z1187⟩,⟨Z2041,(zp false [3,20] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2810,(zp false [17,29,39] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R Z351 u72 72),(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1360,(zp true [11,26,47] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2891,(zp false [20,29,63] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨(R Z750 u31 31),(zp true [22,47] [16] 1 0 (by decide)),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u95 Z1607 95),(zp true [19,31,55] [] 0 0 (by decide)),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,23,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R Z3235 u31 31),(zp false [29,39,53] [] 0 0 (by decide)),(R Z3235 u31 31),(R Z3235 u31 31)⟩⟩,⟨⟨Z1008,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨Z1849,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),Z1849,Z1849⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 51 0 (by decide)),Z161,Z161⟩,⟨(R u22 Z1212 22),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2066,(zp false [9,23] [40] 1 0 (by decide)),Z2066,Z2066⟩,⟨Z2837,(zp false [18,20,29] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1421,(zp true [11,55,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.1.2.2,(zp false [29,39] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z2972 u60 60),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u95 Z1623 95),(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R u49 Z2505 49),(zp false [3,33,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 63 0 [61,55,47] (by decide))⟩,⟨⟨(R Z1039 u92 92),(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1884,(zp true [28,31,55] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u124 Z2668 124),(zp false [9,29,33] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(zb 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1113 22),(R (R (R (zp true [7,25,35] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z1966 u6 6),(zp true [31,41,62] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2731,(zp false [17,20,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 57 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1293,(zp true [11,14,41] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [17,57] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2858,(zp false [18,53,54] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z589,(zp true [11,22] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1501,(zp true [14,35,41] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk109.2.1.1.1.1,(zp false [3,9,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u124 (R Z3100 u92 92) 124),(zp false [23,54,63] [] 0 0 (by decide)),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z969,(zp true [47,55] [16] 1 0 (by decide)),Z969,Z969⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1175,(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1175,Z1175⟩,⟨Z2017,(zp true [37,47,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [17,24,29] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z325 u8 8),(zb 62 3 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1318,(zp true [11,22,26] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,39] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2879,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z2879,Z2879⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u22 Z1534 22),(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3169,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3169,Z3169⟩⟩,⟨⟨Z996,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),Z996,Z996⟩,⟨Z1782,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z1782,Z1782⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u95 Z1191 95),(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2047,(zp false [3,39] [40] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2817,(zp false [17,29,57] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1381 u31 31),(zp true [11,31,47] [] 0 0 (by decide)),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨bk107.2.1.1.2.1.1,(zp false [23,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk49.2.2.2.1.1,(zp false [20,51,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z783 16),(zp true [22,62] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1611 95),(zp true [19,37,47] [] 0 0 (by decide)),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨Z2435,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2435,Z2435⟩,⟨(R u95 Z3244 95),(zp false [29,51,54] [] 0 0 (by decide)),(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨Z1018,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),Z1018,Z1018⟩,⟨Z1856,(zp true [26,31,37] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R Z2649 u60 60),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R Z2649 u60 60),(R Z2649 u60 60)⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 51 4 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1226 u8 8),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2076,(zp false [9,63] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2841,(zp false [18,23,29] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1430,(zp true [14,19,38] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.2.2.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z2999,(zp false [23,29,33] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u22 Z901 22),(zp true [26,47] [32] 0 1 (by decide)),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1638,(zp true [22,26,31] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R u124 (zu 63 1 [62,59,55] (by decide)) 124)⟩,⟨⟨(R u22 Z1044 22),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1888,(zp true [28,47,55] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2673,(zp false [9,29,63] [] 0 0 (by decide)),Z2673,Z2673⟩,(zb 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1151,(R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1151,Z1151⟩,⟨(R u70 Z1976 70),(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2748,(zp false [17,20,57] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(m.conC 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1305 u90 90),(zp true [11,19,22] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [18,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2866,(zp false [20,23,29] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,28] [16] 1 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u95 Z1507 95),(zp true [14,38,62] [] 0 0 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u124 (R Z3104 u92 92) 124),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z983,(zp true [47,62] [32] 0 1 (by decide)),Z983,Z983⟩,⟨Z1742,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 39 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u95 Z1179 95),(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2022,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z2022,Z2022⟩,⟨Z2791,(zp false [17,24,63] [] 0 0 (by decide)),Z2791,Z2791⟩⟩,⟨⟨Z343,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),Z343,Z343⟩,⟨Z1322,(zp true [11,22,47] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2883,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zp true [19,62] [16] 1 0 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u95 Z1599 95),(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3179,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3179,Z3179⟩⟩,⟨⟨Z1000,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),Z1000,Z1000⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 47 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1197,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1197,Z1197⟩,⟨Z2051,(zp false [6,17] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2822,(zp false [17,51,53] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z459,(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),Z459,Z459⟩,⟨(R u95 Z1397 95),(zp true [11,35,47] [] 0 0 (by decide)),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk107.2.1.1.2.1.2,(zp false [24,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u95 Z1615 95),(zp true [19,47,55] [] 0 0 (by decide)),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨Z2482,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),Z2482,Z2482⟩,⟨Z3258,(zp false [29,53,63] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨Z1025,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),Z1025,Z1025⟩,⟨Z1870,(zp true [26,35,47] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R Z2653 u60 60),(zp false [9,24,57] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨Z177,(zb 54 1 (by decide)),Z177,Z177⟩,⟨Z1245,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1245,Z1245⟩,⟨Z2081,(zp false [17,20] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨Z2846,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2846,Z2846⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1466,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk107.2.1.1.2.2.1,(zp false [29,63] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [23,29,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R Z932 u86 86),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1643,(zp true [22,28,55] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨(R Z1091 u86 86),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨bk45.1.2.1.1.2.1,(zp true [31,35,55] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 28 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u22 Z1099 22),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z188 u72 72),(zb 55 1 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1252 u72 72),(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2092,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2092,Z2092⟩,⟨Z2851,(zp false [18,29,33] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u72 72) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1490 u31 31),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨bk45.1.2.2.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u124 Z3079 124),(zp false [23,39,57] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z957,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z957,Z957⟩,⟨(R u95 Z1655 95),(zp true [22,31,62] [] 0 0 (by decide)),(R u95 Z1655 95),(R u95 Z1655 95)⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,18,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 37 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Z1160,Z1160⟩,⟨(R u70 Z1987 70),(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2755,(zp false [17,23,39] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 61 3 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1311,(zp true [11,19,37] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2178,(zp false [20,23] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2872,(zp false [20,23,57] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z618,(zp true [11,55] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u22 Z1521 22),(zp true [19,22,26] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk109.2.1.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [24,29,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z989,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),Z989,Z989⟩,⟨Z1771,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1771,Z1771⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1184,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),Z1184,Z1184⟩,⟨Z2032,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2032,Z2032⟩,⟨Z2807,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1327,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1327,Z1327⟩,⟨bk107.1.2.2.2.1.2,(zp false [23,29] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2888,(zp false [20,29,53] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [22,31] [32] 0 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u95 Z1604 95),(zp true [19,28,62] [] 0 0 (by decide)),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3211,(zp false [29,33,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1005,(R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1005,Z1005⟩,⟨Z1833,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),Z1833,Z1833⟩,⟨bk113.2.1.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 48 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1206,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1206,Z1206⟩,⟨Z2060,(zp false [9,17] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2834,(zp false [17,54,63] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1416,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1416,Z1416⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2963,(zp false [23,24,53] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u95 Z1620 95),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3272,(zp false [53,57,63] [] 0 0 (by decide)),Z3272,Z3272⟩⟩,⟨⟨(R Z1036 u92 92),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1880,(zp true [26,47,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u124 Z2663 124),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩,(zb 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 31 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u22 Z1106 22),(R (R (R (zp true [7,25,26] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1955,(zp true [31,41,47] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z192 u72 72),(zb 56 1 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1267,(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1267,Z1267⟩,⟨(R Z2100 u72 72),(zp false [17,51] [46] 0 1 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2855,(zp false [18,29,54] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u95 Z1496 95),(zp true [14,31,55] [] 0 0 (by decide)),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u45 Z2312 45),(zp false [3,6,29] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3092 124),(zp false [23,53,54] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z962,(zp true [38,47] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2522,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1169 u31 31),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z1996,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1996,Z1996⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [17,23,57] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z320,(m.conC 6 (by decide)),Z320,Z320⟩,⟨Z1315,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1315,Z1315⟩,⟨Z2203,(zp false [20,29] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2876,(zp false [20,24,53] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u22 Z1528 22),(zp true [19,22,55] [] 0 0 (by decide)),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z993,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z993,Z993⟩,⟨Z1779,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 42 2 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨(R u95 Z1188 95),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2043,(zp false [3,23] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2813,(zp false [17,29,51] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨Z352,(R (R (R (zp true [7,25] [16] 1 0 (by decide)) u8 8) u72 72) u90 90),Z352,Z352⟩,⟨Z1362,(zp true [11,28,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.1.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2892,(zp false [20,33,63] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R u95 Z764 95),(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1608 95),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,23,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R Z3236 u31 31),(zp false [29,39,54] [] 0 0 (by decide)),(R Z3236 u31 31),(R Z3236 u31 31)⟩⟩,⟨⟨Z1009,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z1009,Z1009⟩,⟨Z1850,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1850,Z1850⟩,⟨Z2626,(zp false [9,23,29] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 51 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u22 Z1214 22),(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2070,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z2070,Z2070⟩,⟨Z2838,(zp false [18,20,53] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1424,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1424,Z1424⟩,⟨bk107.2.1.2.1.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u124 Z2975 124),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u95 Z1624 95),(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨bk113.1.1.1.2.1,(zp false [3,33,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 63 0 [61,55,31] (by decide))⟩,⟨⟨(R Z1040 u92 92),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1885,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1885,Z1885⟩,⟨(R u124 Z2669 124),(zp false [9,29,39] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u22 (R Z1119 u6 6) 22),(R (R (R (zp true [7,25,37] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨(R Z1967 u6 6),(zp true [31,47,55] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2734,(zp false [17,20,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(m.conC 2 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R Z1301 u90 90),(zp true [11,14,47] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2859,(zp false [18,53,63] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z593,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),Z593,Z593⟩,⟨(R u95 Z1503 95),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk109.1.2.2.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u124 (R Z3101 u92 92) 124),(zp false [23,57,63] [] 0 0 (by decide)),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z971,(zp true [47,55] [32] 0 1 (by decide)),Z971,Z971⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,47,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 39 1 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u95 Z1176 95),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z2018,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z2018,Z2018⟩,⟨(R (R Z2786 u86 86) u126 126),(zp false [17,24,39] [] 0 0 (by decide)),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z340,(zb 62 4 (by decide)),Z340,Z340⟩,⟨Z1319,(zp true [11,22,31] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨bk43.2.1.1.1.1,(zp false [20,39] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2880,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z2880,Z2880⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [19,26] [16] 1 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u22 Z1537 22),(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3171,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3171,Z3171⟩⟩,⟨⟨Z997,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),Z997,Z997⟩,⟨Z1784,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1784,Z1784⟩,⟨Z2574,(zp false [9,17,29] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u95 Z1192 95),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2048,(zp false [3,39] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2819,(zp false [17,29,63] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1382 u31 31),(zp true [11,31,55] [] 0 0 (by decide)),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨bk107.2.1.1.1.2.1,(zp false [23,63] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2916,(zp false [20,53,54] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1612 95),(zp true [19,38,55] [] 0 0 (by decide)),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u16 Z2455 16),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u95 Z3246 95),(zp false [29,51,63] [] 0 0 (by decide)),(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨Z1019,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),Z1019,Z1019⟩,⟨Z1858,(zp true [26,31,38] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2650 u60 60),(zp false [9,24,29] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 51 5 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1232,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),Z1232,Z1232⟩,⟨Z2077,(zp false [9,63] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨Z2842,(zp false [18,23,51] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1434,(zp true [14,19,55] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [29,54] [40] 1 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨bk43.2.2.2.1.1,(zp false [23,29,39] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z907,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z907,Z907⟩,⟨(R u16 Z1639 16),(zp true [22,26,47] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(R u124 (zu 63 1 [62,59,47] (by decide)) 124)⟩,⟨⟨Z1068,(R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1068,Z1068⟩,⟨Z1889,(zp true [28,47,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u124 Z2674 124),(zp false [9,33,63] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩,(zb 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 33 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1152,(R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1152,Z1152⟩,⟨(R u70 Z1979 70),(zp true [31,55,62] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u22 Z2749 22),(zp false [17,20,63] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 61 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1306,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1306,Z1306⟩,⟨Z2155,(zp false [18,23] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2867,(zp false [20,23,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [11,35] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1509,(zp true [14,41,47] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3105,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z984,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z984,Z984⟩,⟨Z1754,(zp true [22,55,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 41 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1180,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1180,Z1180⟩,⟨Z2023,(zp true [41,47,62] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z2795,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2795,Z2795⟩⟩,⟨⟨Z344,(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),Z344,Z344⟩,⟨Z1323,(zp true [11,22,55] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk43.2.1.1.2.1.2,(zp false [20,54] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2884,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z2884,Z2884⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u95 Z1600 95),(zp true [19,26,31] [] 0 0 (by decide)),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨bk109.2.1.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3180,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3180,Z3180⟩⟩,⟨⟨Z1001,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1001,Z1001⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,17,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 47 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1201,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1201,Z1201⟩,⟨Z2052,(zp false [6,20] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨Z2823,(zp false [17,51,54] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z475,(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),Z475,Z475⟩,⟨(R u95 Z1403 95),(zp true [11,37,55] [] 0 0 (by decide)),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2241 107),(zp false [24,63] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,(zp false [20,57,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u95 Z1616 95),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R Z2483 u80 80),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3264,(zp false [29,54,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z1027,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),Z1027,Z1027⟩,⟨Z1873,(zp true [26,37,47] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R Z2654 u60 60),(zp false [9,24,63] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z181,(zb 54 2 (by decide)),Z181,Z181⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2083,(zp false [17,23] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨Z2847,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2847,Z2847⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1471,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1471,Z1471⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [29,63] [46] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [23,29,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R Z933 u90 90),(zp true [31,38] [32] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u16 Z1644 16),(zp true [22,31,38] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.2.1.1,(zp false [6,17,29] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(R u124 (zu 63 1 [59,55,47] (by decide)) 124)⟩,⟨⟨(R Z1093 u86 86),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨bk109.1.1.2.1.1,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 27 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
