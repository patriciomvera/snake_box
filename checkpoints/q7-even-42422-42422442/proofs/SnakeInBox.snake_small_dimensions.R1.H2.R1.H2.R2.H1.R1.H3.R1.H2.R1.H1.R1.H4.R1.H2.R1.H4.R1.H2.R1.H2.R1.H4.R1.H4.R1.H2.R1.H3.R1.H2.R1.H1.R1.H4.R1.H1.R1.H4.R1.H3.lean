import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s39878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457101795695841518534718) (lf 6936768486617095995412) (lf 57349)) (node (lf 86441664369572064459407374) (lf 107215269134380) (lf 8560145031993947045938) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 954875276826345500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023623) (lf 122606687027238) (lf 2023623) (lf 2023623))) (node (node (lf 110511187370119) (lf 3506477) (lf 882802294725836848) (lf 110511187370119)) (node (lf 31339370061863) (lf 684626310076760080) (lf 31339370061863) (lf 31339370061863)) (node (lf 869299194305052832) (lf 7379535391378320605224) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2089183) (lf 6567707497755597504520) (lf 2089183) (lf 2089183))) (node (node (lf 10671480967) (lf 3473761) (lf 8560081973902582349860) (lf 10671480967)) (node (lf 16040468651) (lf 7527136352371890192400) (lf 16040468651) (lf 16040468651)) (node (lf 13758980235) (lf 7600923349557583544374) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 8707529812508821061644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 116558232961156) (lf 878307490654584856) (lf 846770192461004842) (lf 116558232961156)) (node (lf 7852204069) (lf 8264979098121896673304) (lf 7852204069) (lf 7852204069)) (node (lf 5436448841) (lf 1004380791624548364) (lf 5436448841) (lf 5436448841)) (node (lf 13577299093589848621104) (lf 7674701295563557027852) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 1062930883168108564) (lf 7158066364012550996100)) (node (lf 106113677910161) (lf 878307492667850806) (lf 1062953972912341048) (lf 106113677910161)) (node (lf 12886450362) (lf 900806791724892190) (lf 12886450362) (lf 12886450362)) (node (lf 1843417) (lf 1099000916034355242) (lf 1843417) (lf 1843417))) (node (node (lf 2885787659) (lf 3162431) (lf 114359947362360) (lf 2885787659)) (node (lf 97318121824421) (lf 819734300642738192) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115943859833552900) (lf 9371864816135868874792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 6272631650169745866760) (lf 1876163) (lf 1876163))) (node (node (lf 10035389090457605750792) (lf 3457393) (lf 1044925280483213348) (lf 10035389090457605750792)) (node (lf 16040583311) (lf 9371900831738748370960) (lf 16040583311) (lf 16040583311)) (node (lf 130306155323595) (lf 7600923351756606799930) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 6493992581253686394892) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282224791) (lf 107214597963804) (lf 8781713122063677227050) (lf 12282224791)) (node (lf 65425170161715) (lf 9371954879332323426328) (lf 65425170161715) (lf 65425170161715)) (node (lf 114912724066449) (lf 1062965519932293132) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 6493992582353198022670) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3522833) (lf 9003074038853966594068) (lf 13221666949)) (node (lf 417827) (lf 1144016570873266234) (lf 8781587031169715273788) (lf 417827)) (node (lf 106115691405471) (lf 7527109338470707314718) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810635) (lf 1098994319501459506) (lf 1810635) (lf 1810635))) (node (node (lf 42333143932939) (lf 3457353) (lf 1062963872007028816) (lf 42333143932939)) (node (lf 1400875) (lf 9371657637358869921808) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 954865381221548076) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 6936768480020026228744) (lf 7047258181) (lf 7047258181))) (node (node (lf 114909770817677) (lf 3178881) (lf 9002947946860493013028) (lf 114909770817677)) (node (lf 4362477585) (lf 6862900447727854010392) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132620) (lf 7822320312737077985344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960527) (lf 7231889365801174908940) (lf 7449960527) (lf 7449960527))) (node (node (lf 119307817394325) (lf 86864371671070) (lf 1098975073886732336) (lf 119307817394325)) (node (lf 3825655833) (lf 954855485616750620) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632900) (lf 122606553661476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16510779608) (lf 765699907515662356) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 1122313) (lf 3473695) (lf 91270202982438) (lf 1122313)) (node (lf 10847144904496058220550) (lf 1144024269602144328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140200551833759) (lf 8265096195010743402526) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321693) (lf 1062965523690389572) (lf 6510321693) (lf 6510321693))) (node (node (lf 112159850864772) (lf 3391829) (lf 6494019616045590200356) (lf 112159850864772)) (node (lf 59926403964941) (lf 1008885487811002384) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 1144026463994478636) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 8560226073697495678984) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 918841536031588368) (lf 8707709970787567370278) (lf 12013707411)) (node (lf 1089973376418857106) (lf 864774695634173976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8781650092566125297862) (lf 7822347338732888768584) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909417) (lf 6936777489418304241676) (lf 909417) (lf 909417))) (node (node (lf 12550660251) (lf 1144003926154002462) (lf 9002947953457562779696) (lf 12550660251)) (node (lf 94905178115550791936065562) (lf 1144014369366392860) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 679959) (lf 122606552809508) (lf 679959) (lf 679959)) (node (lf 16846332093) (lf 7010501419716539875348) (lf 16846332093) (lf 16846332093))))) (node (node (node (node (lf 1204357) (lf 1148553160883421374) (lf 8781442893991406600212) (lf 1204357)) (node (lf 105014166282391) (lf 113262784528428) (lf 9002947954557074407474) (lf 105014166282391)) (node (lf 1548349) (lf 1144027563506122780) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 1004399485335765034) (lf 1777753) (lf 1777753))) (node (node (lf 92919001391241) (lf 3506485) (lf 1071953479075741744) (lf 92919001391241)) (node (lf 57728185999399) (lf 6715299469142098378768) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115624206496) (lf 9371783751342576058408) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709890896033) (lf 7674512142180183867400) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9346855575561) (lf 3162467) (lf 801730897383931940) (lf 9346855575561)) (node (lf 12819243151) (lf 9371810759746200797200) (lf 12819243151) (lf 12819243151)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 747685508469276684) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080579607) (lf 954852741401444376) (lf 7010609518202224869418) (lf 2080579607)) (node (lf 7852236821) (lf 7600923333064909127704) (lf 7852236821) (lf 7852236821)) (node (lf 5436448785) (lf 950352989259120652) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 9002947933666353479692) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 7674692292762348781588) (lf 2483101701)) (node (lf 123705863905425) (lf 1008913531129298998) (lf 1062977062656868408) (lf 123705863905425)) (node (lf 69823350956091) (lf 1008893184392396830) (lf 69823350956091) (lf 69823350956091)) (node (lf 1777817) (lf 122607358115888) (lf 1777817) (lf 1777817))) (node (node (lf 10403029131) (lf 3440961) (lf 855787294031331388) (lf 10403029131)) (node (lf 128104984289447) (lf 918813493921284112) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111478853765) (lf 8265096200508301541416) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 7010501413119470108680) (lf 1892547) (lf 1892547))) (node (node (lf 97316511015053) (lf 3277175) (lf 7010609514903689986084) (lf 97316511015053)) (node (lf 1071961176731369614) (lf 83565836730392) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130305886871693) (lf 7822320309438543102010) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 7010501415318493364236) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301641) (lf 107215269134364) (lf 7010564485504485965872) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 837756396002066460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8265082710607389065360) (lf 1004392886789505044) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089207) (lf 6936741461720796839950) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2617319431) (lf 3473689) (lf 801730904363253796) (lf 2617319431)) (node (lf 1466531) (lf 918839888039215168) (lf 8781695118660283990078) (lf 1466531)) (node (lf 140200686117047) (lf 7379562407478526738462) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 129756532932664) (lf 2056415) (lf 2056415))) (node (node (lf 42334217707533) (lf 3375437) (lf 1099005863165591656) (lf 42334217707533)) (node (lf 15772115115) (lf 7084306408210998558736) (lf 15772115115) (lf 15772115115)) (node (lf 44535120437257) (lf 918839882200645676) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 8781442887394336833544) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559497) (lf 734173610343907344) (lf 9003083054849314373668) (lf 114910844559497)) (node (lf 106114751733905) (lf 7600770210677578252312) (lf 106114751733905) (lf 106114751733905)) (node (lf 61028331806735) (lf 7822338327135587500096) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485263) (lf 8781415867995595816972) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7969714099905612644488) (lf 819744752982736926) (lf 8560136023695180660784) (lf 7969714099905612644488)) (node (lf 4362543129) (lf 102258474057756) (lf 4362543129) (lf 4362543129)) (node (lf 134704738771093) (lf 116012436684880) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056315) (lf 846764700808478740) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40133852274697) (lf 3227941) (lf 801734202898137130) (lf 40133852274697)) (node (lf 11342766215) (lf 1008918479804039244) (lf 11342766215) (lf 11342766215)) (node (lf 35738356260921) (lf 837761893560320040) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101305045) (lf 1099009165928333422) (lf 15101305045) (lf 15101305045))) (node (node (lf 9961593089371192508422) (lf 3539285) (lf 7010528450110397169700) (lf 9961593089371192508422)) (node (lf 33538393350157) (lf 7527091316375616405520) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107668906121) (lf 1008922871206674476) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 720654015100207116) (lf 7047274535) (lf 7047274535))) (node (node (lf 5704425491) (lf 1008895936393117712) (lf 6936768498711723900970) (lf 5704425491)) (node (lf 3825623061) (lf 954846689523761176) (lf 3825623061) (lf 3825623061)) (node (lf 8781650092016033906830) (lf 7822347340931912024140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 909361) (lf 846753699786588172) (lf 909361) (lf 909361))) (node (node (lf 33537050976269) (lf 837761900606865448) (lf 9003074054247129382960) (lf 33537050976269)) (node (lf 138001528627387) (lf 927843783054671900) (lf 138001528627387) (lf 138001528627387)) (node (lf 103367511432038938879508502) (lf 950363985986175012) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443482301) (lf 9002749779680795328532) (lf 16443482301) (lf 16443482301))))) (node (node (node (node (lf 1204359) (lf 8523620417) (lf 7010564470111323176980) (lf 1204359)) (node (lf 8191075032088930599054) (lf 123156241842220) (lf 9003074055346641010738) (lf 8191075032088930599054)) (node (lf 4094124077) (lf 756691601769955358) (lf 4094124077) (lf 4094124077)) (node (lf 6510288969) (lf 122606955462698) (lf 6510288969) (lf 6510288969))) (node (node (lf 6198790635083801870468) (lf 3424567) (lf 855781796473192498) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 7526956208386795044880) (lf 57727649128485) (lf 57727649128485)) (node (lf 614467) (lf 7822284270745919422504) (lf 614467) (lf 614467)) (node (lf 1013431976714764448) (lf 765699906710355976) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 44531361898505) (lf 3211625) (lf 7674647265562168016932) (lf 44531361898505)) (node (lf 11476983951) (lf 8265042144118633463824) (lf 11476983951) (lf 11476983951)) (node (lf 59928820162573) (lf 9371864823832450269238) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241449) (lf 87970325921804) (lf 15638241449) (lf 15638241449))) (node (node (lf 3691241495) (lf 1144021517937393688) (lf 8707709972986590625834) (lf 3691241495)) (node (lf 11363716799950563344404) (lf 7822320290746845429784) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 6510223377) (lf 116007872430092) (lf 6510223377) (lf 6510223377)) (node (lf 7852564565) (lf 6272559595874242691086) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 9002857866071852417044) (lf 9463472261)) (node (lf 1008894837821472912) (lf 878307492936286266) (lf 7674701321951836094524) (lf 1008894837821472912)) (node (lf 34638576148511) (lf 7379517371482252951582) (lf 34638576148511) (lf 34638576148511)) (node (lf 680011) (lf 1004417077924724784) (lf 680011) (lf 680011))) (node (node (lf 11476787339) (lf 3178821) (lf 1062952876890751036) (lf 11476787339)) (node (lf 128104447385737) (lf 1143993478645252112) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670170696942895236) (lf 900819985864507436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 6936723444023752441864) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059465) (lf 3416479) (lf 8707709969688055742500) (lf 114908697059465)) (node (lf 26941055115281) (lf 900803493189877784) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510062301325) (lf 9371864826031473524794) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 8781388846397831544844) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028832560988180) (lf 113260637044764) (lf 8781451916583824146480) (lf 10330573028832560988180)) (node (lf 855784546461073558) (lf 954849988058529820) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008921229187940496) (lf 116008409301012) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880247) (lf 1098956382189060110) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 882795697656070180) (lf 9597689991)) (node (lf 125905424130181) (lf 954868685058244672) (lf 8781695128555888640080) (lf 125905424130181)) (node (lf 12819325111) (lf 8265006123018195828766) (lf 12819325111) (lf 12819325111)) (node (lf 1728667) (lf 950373883201585212) (lf 1728667) (lf 1728667))) (node (node (lf 81000834017453136196747268) (lf 3490125) (lf 6494001601647080685604) (lf 81000834017453136196747268)) (node (lf 33538393350187) (lf 7822176171160722800656) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135164195684672269221896) (lf 1144019866924613676) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 936823494652919816) (lf 16443580645) (lf 16443580645))) (node (node (lf 7674638247921714299016) (lf 107212047745040) (lf 7674638259462424887334) (lf 7674638247921714299016)) (node (lf 32439284424723) (lf 756688303235072024) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644900102929432590) (lf 8265069192104676802624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 6936768482219049484300) (lf 17114718439) (lf 17114718439))) (node (node (lf 972865490711117960) (lf 878307491057238046) (lf 8560145030894435418160) (lf 972865490711117960)) (node (lf 1531963) (lf 113254932512796) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 1004393987374891044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056427) (lf 1062937482922655764) (lf 2056427) (lf 2056427)))) (node (node (node (lf 79791760533807327459983364) (lf 3260711) (lf 936842191719497770) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 1008919579315667022) (lf 15503646887) (lf 15503646887)) (node (lf 4362592313) (lf 927833887449907240) (lf 4362592313) (lf 4362592313)) (node (lf 1810645) (lf 6936606350433440595976) (lf 1810645) (lf 1810645))) (node (node (lf 113809185431691) (lf 3359067) (lf 8781415881189735350308) (lf 113809185431691)) (node (lf 59927477723173) (lf 7084387473004291375120) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262138234951729288) (lf 7379535399074901999670) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 6051198665889813790732) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946329093) (lf 89620398440472) (lf 8707655929791062081578) (lf 1946329093)) (node (lf 7852236851) (lf 7084369463003828371480) (lf 7852236851) (lf 7852236851)) (node (lf 5436465229) (lf 9371954907919625748556) (lf 5436465229) (lf 5436465229)) (node (lf 7315726385) (lf 1098955282677432332) (lf 7315726385) (lf 7315726385))) (node (node (lf 10478164998020038606860) (lf 1008913530189774888) (lf 1062947375842525234) (lf 10478164998020038606860)) (node (lf 103916399583387) (lf 900825483422728220) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023641) (lf 1062965521542905892) (lf 2023641) (lf 2023641)) (node (lf 137455329837244) (lf 765693304271880212) (lf 137455329837244) (lf 137455329837244))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 9002812830075578630164) (lf 1335435)) (node (lf 8191210140077751713934) (lf 139651063988268) (lf 1044938474622779448) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 9371702681051725103134) (lf 4362575901) (lf 4362575901)) (node (lf 14564368585) (lf 1044951123436044330) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454317793767399558) (lf 3391803) (lf 1098976176351641650) (lf 7379454317793767399558)) (node (lf 31339370061833) (lf 9371630615761105649680) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 8265042157312772997160) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 846764700003172360) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398541) (lf 3285391) (lf 846766893926121508) (lf 44533509398541)) (node (lf 16040419471) (lf 9371864802941729341456) (lf 16040419471) (lf 16040419471)) (node (lf 100344827885064449117683724) (lf 9371900852629469298742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 1062937482385784844) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282175639) (lf 107213658325020) (lf 8707718980185845383210) (lf 12282175639)) (node (lf 31339772796967) (lf 9371864807339775852568) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573321) (lf 950363984375562252) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007269) (lf 738678309348737038) (lf 2007269) (lf 2007269)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 9002947938064399990804) (lf 10000375941)) (node (lf 1008911880453030032) (lf 954865386523361338) (lf 7674728343549600366652) (lf 1008911880453030032)) (node (lf 11732696719620923932726) (lf 8264961087021922041886) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007643) (lf 122607492333618) (lf 1007643) (lf 1007643))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 936856485370658884) (lf 7453250302387237781643)) (node (lf 8560081976655523119240) (lf 6862900443329807499280) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 98531217785703672605851654) (lf 1008906378532012076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 6936741458422261956616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 88520417976457) (lf 3441023) (lf 8781505953182282924068) (lf 88520417976457)) (node (lf 3288702993) (lf 1143997876691763224) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 9371900854828492554298) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 6567806579146423091212) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520954929301) (lf 123156241842204) (lf 936845484885475376) (lf 88520954929301)) (node (lf 1107989974220062870) (lf 819747494782369820) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990867) (lf 1004407180440879124) (lf 1990867) (lf 1990867)) (node (lf 16577896681) (lf 8707709957593427836942) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 1071946882005975076) (lf 13355835527)) (node (lf 125355399856260) (lf 1144019869408149568) (lf 125355399856260) (lf 125355399856260)) (node (lf 17114325179) (lf 7822338308443889827870) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956932425629850) (lf 1062965523287736382) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918813498284261508) (lf 3440975) (lf 7674593222366639472676) (lf 918813498284261508)) (node (lf 24741897609229) (lf 837748699420786704) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 1144024264971190316) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 8560136001704948105224) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 878304191582781456) (lf 936839987327336486) (lf 1204243)) (node (lf 133602945163411) (lf 8264898033328603856920) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858267791) (lf 9371954901322555981888) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976937) (lf 8707655913298387664908) (lf 7449976937) (lf 7449976937))) (node (node (lf 2080595987) (lf 954852741804097566) (lf 8707746005082144538672) (lf 2080595987)) (node (lf 34638576115755) (lf 837769590141796380) (lf 34638576115755) (lf 34638576115755)) (node (lf 729159) (lf 1004399484933111844) (lf 729159) (lf 729159)) (node (lf 17114816699) (lf 6493992585651732906004) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79791760605869320014209028) (lf 3195179) (lf 801737501433020464) (lf 79791760605869320014209028)) (node (lf 26940786663461) (lf 1144030864524427348) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691421873) (lf 6863008542915004121128) (lf 106115691421873) (lf 106115691421873)) (node (lf 1040479) (lf 6936615357632695353352) (lf 1040479) (lf 1040479))) (node (node (lf 113810124972175) (lf 3318163) (lf 6936768495413189017636) (lf 113810124972175)) (node (lf 90673421238059478307602444) (lf 7822257235954015617040) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 8264979114614571089974) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 666609714423037964) (lf 16040911047) (lf 16040911047))) (node (node (lf 83572884127876) (lf 107212584615960) (lf 6936777505910978658346) (lf 83572884127876)) (node (lf 4094107685) (lf 8264961083723387158552) (lf 4094107685) (lf 4094107685)) (node (lf 6510223439) (lf 9371954912317672259668) (lf 6510223439) (lf 6510223439)) (node (lf 860241) (lf 8560136003903971360780) (lf 860241) (lf 860241))) (node (node (lf 10551960965571011592206) (lf 107214597963820) (lf 8560136024794692288562) (lf 10551960965571011592206)) (node (lf 102816351084699) (lf 1008911876090232860) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 1098994318561935396) (lf 1728663) (lf 1728663)) (node (lf 8523833455) (lf 8707628896098669903892) (lf 8523833455) (lf 8523833455)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1148555360443678942) (lf 7010555462912068419604) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 112161125400620) (lf 8707718984583891894322) (lf 88521357615247)) (node (lf 9224227824150619963546) (lf 1008918473160097820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1630359) (lf 950362886608748582) (lf 1630359) (lf 1630359))) (node (node (lf 84122371432581) (lf 3375413) (lf 936845490254381104) (lf 84122371432581)) (node (lf 26940786663433) (lf 5829855753602429288464) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624304816) (lf 7527109343968265453608) (lf 106115624304816) (lf 106115624304816)) (node (lf 1826975) (lf 666607515399782408) (lf 1826975) (lf 1826975))) (node (node (lf 13892837519) (lf 3490145) (lf 8707655926492527198244) (lf 13892837519)) (node (lf 12819243175) (lf 7600923328666862616592) (lf 12819243175) (lf 12819243175)) (node (lf 15772278987) (lf 7822284278442500816950) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 8781316788803793485836) (lf 1908841) (lf 1908841))) (node (node (lf 116558434312324) (lf 900827138058944536) (lf 855777391849963562) (lf 116558434312324)) (node (lf 7852204053) (lf 9371783742546483036184) (lf 7852204053) (lf 7852204053)) (node (lf 44535388905489) (lf 950340894631034892) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679219) (lf 8707718963693170966540) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1089541) (lf 3293443) (lf 1071938082557067284) (lf 1089541)) (node (lf 123705863954577) (lf 927848737836482614) (lf 1071961172301299768) (lf 123705863954577)) (node (lf 1564735) (lf 918821190502809630) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 950357389721616432) (lf 15101272217) (lf 15101272217))) (node (node (lf 5033271307) (lf 3350935) (lf 127554087092280) (lf 5033271307)) (node (lf 92919941079177) (lf 837748699420655632) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747322053) (lf 7822347321140702724136) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 6493992579054663139336) (lf 1876131) (lf 1876131))) (node (node (lf 10035389090457605734408) (lf 3482023) (lf 1062939679261130788) (lf 10035389090457605734408)) (node (lf 855780697633505422) (lf 9371954874934276915216) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912724082829) (lf 7822284280641524072506) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 6567779557548658819084) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159239) (lf 102265520603164) (lf 9003074050948594499626) (lf 12282159239)) (node (lf 93694038668630720082395158) (lf 756691601501437980) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556881) (lf 1062972117002059788) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800631) (lf 6567779558648170446862) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 747687708834709540) (lf 13221798021)) (node (lf 1351843) (lf 1144021520219095098) (lf 8707908141265799938108) (lf 1351843)) (node (lf 140200686117051) (lf 7822257243650597011486) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056413) (lf 1099000916571226162) (lf 2056413) (lf 2056413))) (node (node (lf 15944059559941) (lf 3539273) (lf 1071971071261786192) (lf 15944059559941)) (node (lf 10994520700901422022666) (lf 756683905188560912) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8486430125394151096454) (lf 1008908577555300396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 7010555456314998652936) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559501) (lf 878285499884830736) (lf 8707908128071660404772) (lf 114910844559501)) (node (lf 12953460905) (lf 7084261376612771282968) (lf 12953460905) (lf 12953460905)) (node (lf 8707854107422429315212) (lf 8265042170506912530496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 7674611223571009454092) (lf 8523735143) (lf 8523735143))) (node (node (lf 119307280490633) (lf 89620801224734) (lf 7010609521500759752752) (lf 119307280490633)) (node (lf 35737953558553) (lf 1008898681950502940) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 116009886548010) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135256306680024) (lf 792721505279934484) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 40133852209159) (lf 3490079) (lf 846768000148668454) (lf 40133852209159)) (node (lf 88859811120682653817520134) (lf 927853686511222860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325151) (lf 9371900839435329765406) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 1062965524495695952) (lf 6241820749) (lf 6241820749))) (node (node (lf 1171471) (lf 3424597) (lf 6567806592340562624548) (lf 1171471)) (node (lf 33538393350181) (lf 1143993478645383184) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595131529) (lf 954876376337989676) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 8707800026287440527368) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 927848735286345744) (lf 8781496947082539794470) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 900803493190008856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191291231262545068174) (lf 8265069196502723313736) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449944145) (lf 7010564465713276665868) (lf 7449944145) (lf 7449944145))) (node (node (lf 12550627475) (lf 1144021518340046878) (lf 8707908134668730171440) (lf 12550627475)) (node (lf 105016045559987) (lf 864793387331960860) (lf 105016045559987) (lf 105016045559987)) (node (lf 974919) (lf 846766895469658148) (lf 974919) (lf 974919)) (node (lf 16846266557) (lf 7674584206371291693076) (lf 16846266557) (lf 16846266557))))) (node (node (node (node (lf 1335429) (lf 9408965512754617893054) (lf 9002803822876323872788) (lf 1335429)) (node (lf 105014166282383) (lf 116559171977260) (lf 8707908135768241799218) (lf 105014166282383)) (node (lf 4362575931) (lf 1008922871206674460) (lf 4362575931) (lf 4362575931)) (node (lf 6510288981) (lf 950357389318963242) (lf 6510288981) (lf 6510288981))) (node (node (lf 110511187435657) (lf 3522869) (lf 1098975076840013872) (lf 110511187435657)) (node (lf 57727112241161) (lf 6862873421732043227152) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115489988768) (lf 7379562412976084877352) (lf 106115489988768) (lf 106115489988768)) (node (lf 123709622460577) (lf 8559955857719852957704) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 26939175854093) (lf 3260771) (lf 6936777502612443775012) (lf 26939175854093)) (node (lf 16040583345) (lf 7527172381168909221904) (lf 16040583345) (lf 16040583345)) (node (lf 42336231399437) (lf 9371846809433940754486) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 765699906978791436) (lf 15638257865) (lf 15638257865))) (node (node (lf 3691192343) (lf 954870333587488792) (lf 7231970447087142141994) (lf 3691192343)) (node (lf 7852040213) (lf 7822284261949826400280) (lf 7852040213) (lf 7852040213)) (node (lf 6510223433) (lf 1004396184787566604) (lf 6510223433) (lf 6510223433)) (node (lf 16846315699) (lf 8707908114877520871436) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 8560136008302017871892) (lf 4630585349)) (node (lf 123708011454617) (lf 1144014371850010678) (lf 1071984262045827128) (lf 123708011454617)) (node (lf 35738356211743) (lf 1144001175226777630) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 950362887279837232) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 3473729) (lf 882808891795603516) (lf 11476770955)) (node (lf 128104447402121) (lf 927820693310242832) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 9371900844932887904296) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 8707601867903835865096) (lf 1892515) (lf 1892515))) (node (node (lf 114908697059469) (lf 3449251) (lf 7231970443788607258660) (lf 114908697059469)) (node (lf 1071961176731336846) (lf 819738698689249304) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130306155323589) (lf 8265042167208377647162) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 7674584201973245181964) (lf 16846250155) (lf 16846250155))) (node (node (lf 31337759285257) (lf 109964249595932) (lf 7674647272159237783600) (lf 31337759285257)) (node (lf 105015642841239) (lf 864777994168942620) (lf 105015642841239) (lf 105015642841239)) (node (lf 941365585509941392) (lf 950352989795991572) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023655) (lf 6936768483318561112078) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 90170691354660) (lf 4764803079)) (node (lf 1351717) (lf 918841539252813888) (lf 8781713133058793504830) (lf 1351717)) (node (lf 12953575583) (lf 7527136360068471586846) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 129757338239032) (lf 1826971) (lf 1826971))) (node (node (lf 42334217805837) (lf 3391821) (lf 1071986464424575084) (lf 42334217805837)) (node (lf 15771984011) (lf 7379454313390888255504) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 927847081589604396) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 6936777487219280986120) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844690577) (lf 878288798419763216) (lf 6936741474914936373286) (lf 114910844690577)) (node (lf 105564995911824) (lf 7822131139562495524888) (lf 105564995911824) (lf 105564995911824)) (node (lf 100949364644900102929465414) (lf 8265060184905422045248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718443) (lf 9002776796880513089548) (lf 17114718443) (lf 17114718443))) (node (node (lf 972865490711134356) (lf 837759151492251678) (lf 8707709976285125509168) (lf 972865490711134356)) (node (lf 3825541145) (lf 105557411594268) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206549) (lf 122609506451536) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833403) (lf 882793497827508244) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 93469226237994) (lf 40134926016521)) (node (lf 15503532199) (lf 1144026468625399884) (lf 15503532199) (lf 15503532199)) (node (lf 35738356260913) (lf 864783491727196200) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305037) (lf 720652915320127496) (lf 15101305037) (lf 15101305037))) (node (node (lf 9961593097067773902854) (lf 3359063) (lf 7674611236765148987428) (lf 9961593097067773902854)) (node (lf 59927477755949) (lf 7822239221555506102288) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769540) (lf 1144030862041055276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 6051171644292049518604) (lf 7449927719) (lf 7449927719))) (node (node (lf 1946361877) (lf 1008913528579162128) (lf 7010555475006696325162) (lf 1946361877)) (node (lf 7852204083) (lf 1008889885857513496) (lf 7852204083) (lf 7852204083)) (node (lf 1712209) (lf 8265069198701746569292) (lf 1712209) (lf 1712209)) (node (lf 7449747505) (lf 855760899175546892) (lf 7449747505) (lf 7449747505))) (node (node (lf 10478020865789331144716) (lf 864783498371137576) (lf 846774590507515954) (lf 10478020865789331144716)) (node (lf 103916399648939) (lf 954865381221548060) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777875) (lf 1004407181514620964) (lf 1777875) (lf 1777875)) (node (lf 15906611389) (lf 747678905762365460) (lf 15906611389) (lf 15906611389))))) (node (node (node (node (lf 1335431) (lf 794689) (lf 7674647256766074994708) (lf 1335431)) (node (lf 8191210140627843104918) (lf 123151745310764) (lf 9003083062545895768114) (lf 8191210140627843104918)) (node (lf 4094124061) (lf 6715371534432717832222) (lf 4094124061) (lf 4094124061)) (node (lf 6510288921) (lf 950362886877184042) (lf 6510288921) (lf 6510288921))) (node (node (lf 7379382255801213173892) (lf 3506487) (lf 936846589766008882) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 7600743184681767469072) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 8265006128515753967656) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 792721504474628104) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 44533509398543) (lf 3309929) (lf 8707664933691781955620) (lf 44533509398543)) (node (lf 16040419495) (lf 9371846788543219826704) (lf 16040419495) (lf 16040419495)) (node (lf 59928551661581) (lf 8265069186607118663734) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 846764700271607820) (lf 15638012073) (lf 15638012073))) (node (node (lf 10268893331) (lf 89620801110044) (lf 8781496949281563050026) (lf 10268893331)) (node (lf 11363716799950965997588) (lf 9371846792941266337816) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 114912858317001) (lf 122604942196748) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007283) (lf 6936642382528994508814) (lf 2007283) (lf 2007283)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 7674701299961603538964) (lf 10000343173)) (node (lf 1008911880453079192) (lf 900827140340645946) (lf 8560145037491505184828) (lf 1008911880453079192)) (node (lf 69823216705591) (lf 7527091324072197799966) (lf 69823216705591) (lf 69823216705591)) (node (lf 679963) (lf 1098994319367241776) (lf 679963) (lf 679963))) (node (node (lf 13624270987) (lf 3195205) (lf 1071960076145508412) (lf 13624270987)) (node (lf 128104984289417) (lf 6198817656675055681552) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172895966150788) (lf 918834384642424876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 7674593206973476683784) (lf 1990851) (lf 1990851))) (node (node (lf 97317584773263) (lf 3359103) (lf 8781496945983028166692) (lf 97317584773263)) (node (lf 3288703017) (lf 918817891967795224) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323533) (lf 7822347331036307374138) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 9002749775282748817420) (lf 7315497005) (lf 7315497005))) (node (node (lf 84628054252196339615170568) (lf 113262784528412) (lf 9002812845468741419056) (lf 84628054252196339615170568)) (node (lf 1107989974220161190) (lf 1008893184392282140) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 696403) (lf 122605479067668) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 7231970431693979353102) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208302727) (lf 3440925) (lf 936838893184614436) (lf 11208302727)) (node (lf 92370051022980) (lf 954870336271843392) (lf 8781713142954398154832) (lf 92370051022980)) (node (lf 105015911309471) (lf 9371810767442782191646) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 1004417078730031164) (lf 2056395) (lf 2056395))) (node (node (lf 112709673787531) (lf 3539277) (lf 6567788577942053109796) (lf 112709673787531)) (node (lf 26941055131661) (lf 8264898028930557345808) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877768) (lf 927851479636181036) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 1062924286098341896) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638256168252850316) (lf 819744752043212816) (lf 8560081975002093977638) (lf 7674638256168252850316)) (node (lf 63225878470707) (lf 6862945483724127797272) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644899552838074382) (lf 9371873836529263165504) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 7010555458514021908492) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 900827138461597726) (lf 8707718983484380266544) (lf 1269787)) (node (lf 34638710399027) (lf 116553870049308) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003002018649834406036) (lf 950352990869733412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056379) (lf 1071944682177413140) (lf 2056379) (lf 2056379)))) (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 1044928582776586282) (lf 79791760605864921497911300)) (node (lf 127005875298439) (lf 1144027568137027662) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738222010417) (lf 954855485616783400) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810637) (lf 7674476113383164837896) (lf 1810637) (lf 1810637))) (node (node (lf 87420906365063) (lf 3391835) (lf 9002776810074652622884) (lf 87420906365063)) (node (lf 59926403915789) (lf 7379535378184181071888) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 7527109351664846848054) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 6272559594774731063308) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704491029) (lf 107212584484888) (lf 8781442906086034505770) (lf 5704491029)) (node (lf 3422855189) (lf 7379517368183718068248) (lf 3422855189) (lf 3422855189)) (node (lf 44535523155985) (lf 8265096221399022469198) (lf 44535523155985) (lf 44535523155985)) (node (lf 893009) (lf 7010609501709550452748) (lf 893009) (lf 893009))) (node (node (lf 85837127663780156267462668) (lf 1144006675268616232) (lf 1098976173398360114) (lf 85837127663780156267462668)) (node (lf 138001394393259) (lf 918839882200645660) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777815) (lf 1062972118612672548) (lf 1777815) (lf 1777815)) (node (lf 137454792966332) (lf 6936741465019331723284) (lf 137454792966332) (lf 137454792966332))))) (node (node (node (node (lf 1597579) (lf 3195139) (lf 846758097833099284) (lf 1597579)) (node (lf 88521357598865) (lf 837769597188259894) (lf 1062952873400696888) (lf 88521357598865)) (node (lf 35738221912093) (lf 819741997224263710) (lf 35738221912093) (lf 35738221912093)) (node (lf 1777877) (lf 1062965521945559082) (lf 1777877) (lf 1777877))) (node (node (lf 7379454317793767399556) (lf 3473723) (lf 103364830920760) (lf 7379454317793767399556)) (node (lf 57728186064937) (lf 711647907975233552) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734412161093) (lf 9371846801737359360040) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 936836692550746120) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398537) (lf 3375473) (lf 855774093315080228) (lf 44533509398537)) (node (lf 12819161231) (lf 8265069165716397735952) (lf 12819161231) (lf 12819161231)) (node (lf 100344827939109294114947084) (lf 9371954895824997842998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 1071944681640542220) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671546515) (lf 10939105308) (lf 8707746001783609655338) (lf 10671546515)) (node (lf 34638441930791) (lf 7822347312344609701912) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858284177) (lf 1004407179904008204) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007253) (lf 765699907113009166) (lf 2007253) (lf 2007253)))) (node (node (node (lf 11074117765) (lf 3408145) (lf 8707908119275567382548) (lf 11074117765)) (node (lf 303139) (lf 954870335869190202) (lf 8707746011679214305340) (lf 303139)) (node (lf 11732696719620923899934) (lf 9371765731446508404766) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 104576584825608356753915930) (lf 950373882530496562) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1155085) (lf 3375433) (lf 1044942876427747396) (lf 1155085)) (node (lf 1044928033423917192) (lf 7084261372214724771856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893181639) (lf 1144014369366392876) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 7674611221371986198536) (lf 1876069) (lf 1876069))) (node (node (lf 97316510998665) (lf 3473791) (lf 9002866882067200196644) (lf 97316510998665)) (node (lf 35737416572945) (lf 6198817661073102192664) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306960629901) (lf 9371954898024021098554) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307833233612) (lf 765688906225369100) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 84122774184073) (lf 123158389325852) (lf 1044931877552980016) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 837761893560287260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 1062965520469164052) (lf 1728659) (lf 1728659)) (node (lf 16443580633) (lf 8781587005880947834894) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 1098968479770247204) (lf 11208417415)) (node (lf 1368103) (lf 1144021520621748288) (lf 1368103) (lf 1368103)) (node (lf 140200551866527) (lf 9371864810638310735902) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810525) (lf 1062972120357503038) (lf 1810525) (lf 1810525))) (node (node (lf 918813498284261508) (lf 3457359) (lf 8560036937906308562980) (lf 918813498284261508)) (node (lf 59926403964965) (lf 864770297587662864) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 927853678659469356) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 8707709954294892953608) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 1044926379994841126) (lf 3422724115)) (node (lf 837769598262853778) (lf 9371702677753190219800) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405666967695) (lf 7600977402648716738632) (lf 131405666967695) (lf 131405666967695)) (node (lf 909421) (lf 8781442889593360089100) (lf 909421) (lf 909421))) (node (node (lf 3959676955) (lf 954870333990141982) (lf 8560226095687728234544) (lf 3959676955)) (node (lf 67624193450027) (lf 864791188308672540) (lf 67624193450027) (lf 67624193450027)) (node (lf 974937) (lf 950357388916310052) (lf 974937) (lf 974937)) (node (lf 16846315707) (lf 6567779561946705330196) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 84122371432583) (lf 3244331) (lf 96767761121328) (lf 84122371432583)) (node (lf 31338833174565) (lf 1144030866671910996) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691421857) (lf 7527091329569755938856) (lf 106115691421857) (lf 106115691421857)) (node (lf 778271) (lf 7674485120582419595272) (lf 778271) (lf 778271))) (node (node (lf 13892722831) (lf 3375457) (lf 7010555471708161441828) (lf 13892722831)) (node (lf 11879669927) (lf 8264979093723850162192) (lf 11879669927) (lf 11879669927)) (node (lf 99740291179273090748661770) (lf 9371783759039157452854) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 6936642381429482881036) (lf 16040911015) (lf 16040911015))) (node (node (lf 954846693886673028) (lf 878301993096364056) (lf 7010564482205951082538) (lf 954846693886673028)) (node (lf 4094107669) (lf 9371765728147973521432) (lf 4094107669) (lf 4094107669)) (node (lf 53331750412305) (lf 1004379691844468744) (lf 53331750412305) (lf 53331750412305)) (node (lf 860209) (lf 8707709956493916209164) (lf 860209) (lf 860209))) (node (node (lf 10551960982613777399830) (lf 105557411594275) (lf 8707709977384637136946) (lf 10551960982613777399830)) (node (lf 138001260109995) (lf 1144019866924613660) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827015) (lf 1099000915631702052) (lf 1827015) (lf 1827015)) (node (lf 8523833407) (lf 9002776801278559600660) (lf 8523833407) (lf 8523833407)))))) (node (node (node (node (node (lf 1106053) (lf 1148555360443547838) (lf 8560081965106489327636) (lf 1106053)) (node (lf 105014166282395) (lf 112163272884268) (lf 8781505960878864318514) (lf 105014166282395)) (node (lf 9224218816401005428890) (lf 1144026463994478620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023575) (lf 1004406082137194534) (lf 2023575) (lf 2023575))) (node (node (lf 92918464454789) (lf 3391797) (lf 1044931881311469616) (lf 92918464454789)) (node (lf 57727649128487) (lf 6198790635077291409424) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115624304800) (lf 7822257249148155150376) (lf 106115624304800) (lf 106115624304800)) (node (lf 1843297) (lf 6936642379230459625480) (lf 1843297) (lf 1843297))) (node (node (lf 7600770206283894702214) (lf 3514795) (lf 8781442902787499622436) (lf 7600770206283894702214)) (node (lf 11879637135) (lf 7822284257551779889168) (lf 11879637135) (lf 11879637135)) (node (lf 13893197963) (lf 8265006136212335362102) (lf 13893197963) (lf 13893197963)) (node (lf 7047258185) (lf 9002677717688710758412) (lf 7047258185) (lf 7047258185))) (node (node (lf 1237015) (lf 918841536568459288) (lf 1062942977796014122) (lf 1237015)) (node (lf 4093943829) (lf 7379562404179991855128) (lf 4093943829) (lf 4093943829)) (node (lf 6510223437) (lf 950349690724188172) (lf 6510223437) (lf 6510223437)) (node (lf 8255365235) (lf 8707745985290935238668) (lf 8255365235) (lf 8255365235)))) (node (node (node (lf 872488965) (lf 3326211) (lf 1098959680723943444) (lf 872488965)) (node (lf 123708011454623) (lf 954863187500105782) (lf 1098982770468175928) (lf 123708011454623)) (node (lf 35738356244535) (lf 927828389891768350) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777865) (lf 1004400585250062384) (lf 1777865) (lf 1777865))) (node (node (lf 2885804043) (lf 3375425) (lf 129753110380600) (lf 2885804043)) (node (lf 128104447402149) (lf 864770297587531792) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713432342661) (lf 8265069178910537269288) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 6567779555349635563528) (lf 1925351) (lf 1925351))) (node (node (lf 79724190736521) (lf 3539313) (lf 1071946878650089508) (lf 79724190736521)) (node (lf 1071961176731369638) (lf 711652306021744664) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130305886871749) (lf 8265006138411358617658) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 738667308461096972) (lf 16846282987) (lf 16846282987))) (node (node (lf 6715326495144419672198) (lf 107214866432028) (lf 801737494453698608) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 86864371630108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085524113) (lf 1098994316951322636) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798732086116386390070) (lf 6936714440123032567822) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 7231862348606289805445) (lf 3408153) (lf 765702107344224292) (lf 7231862348606289805445)) (node (lf 1368227) (lf 900825489529700416) (lf 8781695117560772362300) (lf 1368227)) (node (lf 12953575607) (lf 8264979101420431556638) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 116011093688376) (lf 1810587) (lf 1810587))) (node (node (lf 24740957921293) (lf 3244363) (lf 1098992669026058320) (lf 24740957921293)) (node (lf 10994736881380117200906) (lf 6715371526736136437776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1646665) (lf 1144016568389681196) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 7674638242969750470664) (lf 7852630117) (lf 7852630117))) (node (node (lf 97317584773257) (lf 89619861569552) (lf 8781713118765142343716) (lf 97317584773257)) (node (lf 11879653521) (lf 7379409281792660979736) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898083468) (lf 9371846814931498893376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 8560054939110678544396) (lf 7449927759) (lf 7449927759))) (node (node (lf 119307817394313) (lf 86865915248670) (lf 7231970450385677025328) (lf 119307817394313)) (node (lf 31339772715033) (lf 1144006672784883740) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 122606956314666) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16510681304) (lf 801728704534691860) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 40133852209157) (lf 3522847) (lf 1062940782262845478) (lf 40133852209157)) (node (lf 10847144912192639614982) (lf 954875282128011340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9371810785588751548574) (lf 9371954882630858309662) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6241820701) (lf 1062972121565462608) (lf 6241820701) (lf 6241820701))) (node (node (lf 43432789811215) (lf 3473749) (lf 765702100364902436) (lf 43432789811215)) (node (lf 26941055082509) (lf 6863008529720864587792) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668971721) (lf 1008919572671741996) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 8781587002582412951560) (lf 1892455) (lf 1892455))) (node (node (lf 12013756563) (lf 954852740864573456) (lf 6567833617236861780010) (lf 12013756563)) (node (lf 4094107699) (lf 918817891967926296) (lf 4094107699) (lf 4094107699)) (node (lf 8781650092566125297806) (lf 8265096218100487585864) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449944113) (lf 8707664920497642422284) (lf 7449944113) (lf 7449944113))) (node (node (lf 12550627467) (lf 92369915838504) (lf 8781695110963702595632) (lf 12550627467)) (node (lf 105016045559979) (lf 900822184887795740) (lf 105016045559979) (lf 105016045559979)) (node (lf 581655) (lf 950362886474530852) (lf 581655) (lf 581655)) (node (lf 16443613405) (lf 8707601874500905631764) (lf 16443613405) (lf 16443613405))))) (node (node (node (node (lf 1597573) (lf 1040481) (lf 801722101290909716) (lf 1597573)) (node (lf 105014032031895) (lf 116561319460908) (lf 8781695112063214223410) (lf 105014032031895)) (node (lf 35738222026797) (lf 1144030862041055260) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973385289) (lf 1004400584847409194) (lf 5973385289) (lf 5973385289))) (node (node (lf 110512261177481) (lf 3359031) (lf 97867272749106) (lf 110512261177481)) (node (lf 31339370061861) (lf 7084234350616960499728) (lf 31339370061861) (lf 31339370061861)) (node (lf 565315) (lf 7527136365566029725736) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 8781316786604770230280) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44531361898509) (lf 3309923) (lf 7010564478907416199204) (lf 44531361898509)) (node (lf 16040468623) (lf 7600959357463881646096) (lf 16040468623) (lf 16040468623)) (node (lf 59928820162629) (lf 7822338321638029361206) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 792721504743063564) (lf 15638257833) (lf 15638257833))) (node (node (lf 2080563219) (lf 1008895936929988632) (lf 7674692304856976687146) (lf 2080563219)) (node (lf 11363716799950966112276) (lf 8265006119719660945432) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53331750363153) (lf 950356287794053132) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 8781713105571002810380) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 8707709960891962720276) (lf 2483134469)) (node (lf 123708011454609) (lf 1144021519950659638) (lf 1071986461069115448) (lf 123708011454609)) (node (lf 69823350956087) (lf 6863008537417445982238) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 1004406082808283184) (lf 1007709) (lf 1007709))) (node (node (lf 13624254603) (lf 3506497) (lf 936852087324147772) (lf 13624254603)) (node (lf 97318121808009) (lf 954842291477118992) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172896167502018) (lf 9371954888128416448552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 8781388844198808289288) (lf 1990891) (lf 1990891))) (node (node (lf 88520417992841) (lf 3187075) (lf 7674692301558441803812) (lf 88520417992841)) (node (lf 1071961176328683662) (lf 837753097467166744) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912724033677) (lf 9371846811632964010042) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 8560027917512914272268) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330428896601853558792) (lf 112161125400604) (lf 8560090987698906873904) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 900806791724777500) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008921229322190992) (lf 950356288330924052) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023607) (lf 846754799298215950) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 846766900637040676) (lf 2617368583)) (node (lf 3020234789) (lf 927847087293972544) (lf 9003074061943710777406) (lf 3020234789)) (node (lf 17114341567) (lf 7600923336363444011038) (lf 17114341567) (lf 17114341567)) (node (lf 1728715) (lf 134154579509304) (lf 1728715) (lf 1728715))) (node (node (lf 81000833945388945089052676) (lf 3440973) (lf 1099008062188847212) (lf 81000833945388945089052676)) (node (lf 1053944578863022218) (lf 7527028265980833103888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729796874249) (lf 954868679756480556) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 7674647250169005228040) (lf 6778560549) (lf 6778560549))) (node (node (lf 6493974569610265067656) (lf 878294295977984016) (lf 792724797640802342) (lf 6493974569610265067656)) (node (lf 1466419) (lf 8264852997332330070040) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 9371864829330008408128) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 6567833600744187363340) (lf 16040943823) (lf 16040943823))) (node (node (lf 972861642219094152) (lf 878304192522305566) (lf 8781496952580097933360) (lf 972861642219094152)) (node (lf 35737953443865) (lf 109955994976284) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704470204565) (lf 129756533358700) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089211) (lf 936836693356052500) (lf 2089211) (lf 2089211)))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 846770199171924010) (lf 40134926082057)) (node (lf 100616656707719) (lf 954876381639639118) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592317) (lf 900812289283031080) (lf 4362592317) (lf 4362592317)) (node (lf 1843421) (lf 6051162634893771505672) (lf 1843421) (lf 1843421))) (node (node (lf 87420906365067) (lf 3424599) (lf 8560054952304818077732) (lf 87420906365067)) (node (lf 59926672416781) (lf 8264961079325340647440) (lf 59926672416781) (lf 59926672416781)) (node (lf 7969930299079227113608) (lf 1144037459110920236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6912794663) (lf 6936615359831718608908) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190542357) (lf 1144003925214478352) (lf 7231916403891613597738) (lf 46731190542357)) (node (lf 4094058533) (lf 1143997876691894296) (lf 4094058533) (lf 4094058533)) (node (lf 44535523156041) (lf 8265096220299510841420) (lf 44535523156041) (lf 44535523156041)) (node (lf 893033) (lf 936825693676175372) (lf 893033) (lf 893033))) (node (node (lf 10478164980977407000588) (lf 878307491728326696) (lf 855781789896474674) (lf 10478164980977407000588)) (node (lf 103916399648923) (lf 1008908577555300380) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827033) (lf 950373881590972452) (lf 1827033) (lf 1827033)) (node (lf 137455329968348) (lf 6494019607249497178132) (lf 137455329968348) (lf 137455329968348))))) (node (node (node (node (lf 1597575) (lf 211114689036352) (lf 8707664924895688933396) (lf 1597575)) (node (lf 8191210140627843104910) (lf 123158389325868) (lf 855787287454646328) (lf 8191210140627843104910)) (node (lf 33539064438813) (lf 7822176178857304195102) (lf 33539064438813) (lf 33539064438813)) (node (lf 5973286937) (lf 1004406082405629994) (lf 5973286937) (lf 5973286937))) (node (node (lf 7379454313395251101828) (lf 3277113) (lf 1044932980823097394) (lf 7379454313395251101828)) (node (lf 57728185999397) (lf 7822104113566684741648) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 9371810772940340330536) (lf 1630403) (lf 1630403)) (node (lf 1013431976446263456) (lf 801728703729385480) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 26939175837705) (lf 3342697) (lf 8781451909986754379812) (lf 26939175837705)) (node (lf 12819193999) (lf 7600977371862391160848) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947140) (lf 9371873831031705026614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 882793497290637324) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671562903) (lf 107212987154460) (lf 9002857878166480322602) (lf 10671562903)) (node (lf 1499191) (lf 7822338305145354944536) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 950362884863918092) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443662549) (lf 7010429358823966933006) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 8707718968091217477652) (lf 11074084997)) (node (lf 1008911880453079184) (lf 918841538850160698) (lf 8707718990081450033212) (lf 1008911880453079184)) (node (lf 69823216705567) (lf 7600878300367170224158) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007691) (lf 1099000916437008432) (lf 1007691) (lf 1007691))) (node (node (lf 11476885643) (lf 3227973) (lf 1098981673909780540) (lf 11476885643)) (node (lf 792726454291169416) (lf 711647908914774032) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630279) (lf 927841584031383596) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 8707610875103090622472) (lf 1990819) (lf 1990819))) (node (node (lf 114909770817679) (lf 3383707) (lf 9002857874867945439268) (lf 114909770817679)) (node (lf 35737416605713) (lf 954846689523630104) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629957) (lf 8265069188806141919290) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429720636300764741676) (lf 6936723446222775697420) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330573028832560988168) (lf 116559171977244) (lf 846773490995888176) (lf 10330573028832560988168)) (node (lf 1107989974220161174) (lf 1144001175226662940) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1745107) (lf 950362885400789012) (lf 1745107) (lf 1745107)) (node (lf 17114783927) (lf 7674692289463813898254) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355786375) (lf 3473693) (lf 1044925284241702948) (lf 13355786375)) (node (lf 125355601207458) (lf 1008911880586788928) (lf 8781713156148537688168) (lf 125355601207458)) (node (lf 140200551866551) (lf 7822320294045380313118) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 1062972120223285308) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787525) (lf 3359055) (lf 747687701855387684) (lf 112709673787525)) (node (lf 59926672416811) (lf 9371702673355143708688) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485861384) (lf 954873077803057196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 1071931485487300616) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638256168252850312) (lf 878301992559493136) (lf 9002812839971183280166) (lf 7674638256168252850312)) (node (lf 102816619585683) (lf 7084306412609045069848) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967755) (lf 8265096213702441074752) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114718415) (lf 7231916387398939181068) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080612379) (lf 918841536971112478) (lf 8781505959779352690736) (lf 2080612379)) (node (lf 34638710399019) (lf 123151745122332) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002017000365523092) (lf 1004396186398179364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816755) (lf 1098966279941685268) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 1062942981286101034) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 1008922875703066708) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362575929) (lf 1008898681950535720) (lf 4362575929) (lf 4362575929)) (node (lf 794719) (lf 8707493781512778776584) (lf 794719) (lf 794719))) (node (node (lf 113809185431687) (lf 3490139) (lf 6567833613938326896676) (lf 113809185431687)) (node (lf 59927477723149) (lf 7527109330774125920272) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443753096) (lf 7600896327959819272246) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 6493920523659648335884) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235091) (lf 878288798956634136) (lf 9002803834970951778346) (lf 117108257235091)) (node (lf 7852154917) (lf 7527091320773662916632) (lf 7852154917) (lf 7852154917)) (node (lf 5436465225) (lf 9371900865823608832078) (lf 5436465225) (lf 5436465225)) (node (lf 892977) (lf 7231970430594467725324) (lf 892977) (lf 892977))) (node (node (lf 10478164998020038557708) (lf 1144021519011135528) (lf 7010609522600271380530) (lf 10478164998020038557708)) (node (lf 105015911276699) (lf 927847081589604380) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728711) (lf 1071972720797663268) (lf 1728711) (lf 1728711)) (node (lf 134156258083004) (lf 7010528441314304147476) (lf 134156258083004) (lf 134156258083004))))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 855765297222058004) (lf 1335443)) (node (lf 106113677910169) (lf 878304194132918326) (lf 1071960072789655608) (lf 106113677910169)) (node (lf 4094009373) (lf 837756396002181150) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 1071972721200316458) (lf 14564368537) (lf 14564368537))) (node (node (lf 1138699) (lf 3506491) (lf 104464342564920) (lf 1138699)) (node (lf 57727649128457) (lf 756683904920027152) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 7822338313941447966760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1044923083607834632) (lf 1925349) (lf 1925349))) (node (node (lf 10035389073414974177288) (lf 3408241) (lf 882795691481956388) (lf 10035389073414974177288)) (node (lf 16040583335) (lf 9371873810140984098832) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939107644646129676) (lf 7379562422871689527354) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 1098966279404814348) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159251) (lf 13086588956) (lf 8707800044979138199594) (lf 12282159251)) (node (lf 65425170178103) (lf 8265096191712208519192) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709085573265) (lf 950367282910494732) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443547861) (lf 792721504877281294) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221601413) (lf 3440913) (lf 8781695095570539806740) (lf 13221601413)) (node (lf 319523) (lf 1008908582051905594) (lf 8560226102284798001212) (lf 319523)) (node (lf 106115691405495) (lf 7084387480700872769566) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827037) (lf 1062965522482430002) (lf 1827037) (lf 1827037))) (node (node (lf 15944059559947) (lf 3408201) (lf 1062957274937262148) (lf 15944059559947)) (node (lf 1044931881915957384) (lf 7822131135164449013776) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15503794375) (lf 864793387331960876) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 8707628889501600137224) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697043081) (lf 3506559) (lf 8707800041680603316260) (lf 114908697043081)) (node (lf 4362477609) (lf 711652306961285144) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132676) (lf 7527172407557188288576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 6936741460621285212172) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929289) (lf 139648916504604) (lf 1062946276330897456) (lf 88520954929289)) (node (lf 4362543159) (lf 864783491727163420) (lf 4362543159) (lf 4362543159)) (node (lf 1744981) (lf 1062972117538930708) (lf 1744981) (lf 1744981)) (node (lf 135256306680024) (lf 738678309751390228) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 765703206855852070) (lf 13356032135)) (node (lf 10846928731713944436742) (lf 927851487487967304) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12819292319) (lf 7822347315643144585246) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 1099000917376532542) (lf 6510321749) (lf 6510321749))) (node (node (lf 112159850864778) (lf 3539279) (lf 8707610890496253411364) (lf 112159850864778)) (node (lf 33538124898317) (lf 900799095143497744) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147913) (lf 954875276826345516) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 8781496930589865377800) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 7674692302657953431590) (lf 10134659219)) (node (lf 1089973376620322978) (lf 819738698689380376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405532717199) (lf 7822338331533634011208) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976913) (lf 9002803818478277361676) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671579283) (lf 1008895937332641822) (lf 8707800048277673082928) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 918834384642424860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 729111) (lf 1004400584444756004) (lf 729111) (lf 729111)) (node (lf 16846250171) (lf 738671706507608084) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 92918464454791) (lf 3309867) (lf 846773497706807344) (lf 92918464454791)) (node (lf 22542605918217) (lf 1144037461594194016) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691323553) (lf 8264961092519480180776) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843423) (lf 8781289765007005958152) (lf 1843423) (lf 1843423))) (node (node (lf 10671480971) (lf 3408225) (lf 7231916400593078714404) (lf 10671480971)) (node (lf 12819243179) (lf 9371783738148436525072) (lf 12819243179) (lf 12819243179)) (node (lf 13893214411) (lf 7379562420672666271798) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 7010429357724455305228) (lf 16577781927) (lf 16577781927))) (node (node (lf 116558434312338) (lf 878304192119652376) (lf 8707664936990316838954) (lf 116558434312338)) (node (lf 7852236857) (lf 7084387477402337886232) (lf 7852236857) (lf 7852236857)) (node (lf 5436465169) (lf 950352988990685192) (lf 5436465169) (lf 5436465169)) (node (lf 7047094321) (lf 8781496932788888633356) (lf 7047094321) (lf 7047094321))) (node (node (lf 10551960982613777399822) (lf 105564055535660) (lf 9002857882564526833714) (lf 10551960982613777399822)) (node (lf 7010609527555859234970) (lf 954873077803057180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023647) (lf 950352991003951142) (lf 2023647) (lf 2023647)) (node (lf 8523800639) (lf 6567833605142233874452) (lf 8523800639) (lf 8523800639)))))) (node (node (node (node (node (lf 1138821) (lf 1148555359906676926) (lf 8707655917696434176020) (lf 1138821)) (node (lf 88521357582479) (lf 113260637044780) (lf 9002866889763781591090) (lf 88521357582479)) (node (lf 9224227823600260169882) (lf 954876376337989660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002143725928598) (lf 950356289807319082) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 92919001325701) (lf 3424565) (lf 1062946279820984368) (lf 92919001325701)) (node (lf 31338833174537) (lf 684626311150501904) (lf 31338833174537) (lf 31338833174537)) (node (lf 869299194305052832) (lf 8264979106917989695528) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12986944728738600517712) (lf 7231790284410349322248) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1187857) (lf 3539297) (lf 9002803831672416895012) (lf 1187857)) (node (lf 16040468647) (lf 8265006115321614434320) (lf 16040468647) (lf 16040468647)) (node (lf 8634004080183119200394) (lf 9371810780636921724982) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047028777) (lf 738678309214519308) (lf 7047028777) (lf 7047028777))) (node (node (lf 1677910035) (lf 927848735823216664) (lf 1098971775351849002) (lf 1677910035)) (node (lf 7852236837) (lf 7527136356769936703512) (lf 7852236837) (lf 7852236837)) (node (lf 53331750395921) (lf 1004392886252634124) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 8707800028486463782924) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 7010609506107596963860) (lf 1409359877)) (node (lf 106113677861009) (lf 1008906383028650038) (lf 1098992666072973368) (lf 106113677861009)) (node (lf 35738356244511) (lf 954849988058644510) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564270233) (lf 116010288349232) (lf 14564270233) (lf 14564270233))) (node (node (lf 9597722763) (lf 3408193) (lf 134151156957240) (lf 9597722763)) (node (lf 97318121824393) (lf 900799095143366672) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377215173) (lf 9371873823335123632168) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 6936714436824497684488) (lf 1990887) (lf 1990887))) (node (node (lf 88520417992845) (lf 3252619) (lf 1098968476816965668) (lf 88520417992845)) (node (lf 1071953479747289230) (lf 756688302966538264) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 112713566560397) (lf 9371810782835944980538) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 6936714439023520940044) (lf 16040943819) (lf 16040943819))) (node (node (lf 1253401) (lf 105564055535644) (lf 6936777509209513541680) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 819741997224149020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322191048) (lf 950349691261059092) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023667) (lf 6936723447322287325198) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 792723705108496420) (lf 1006706695)) (node (lf 1400995) (lf 900827140743299136) (lf 8781713131959281877052) (lf 1400995)) (node (lf 106115691372703) (lf 9371783745845017919518) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827019) (lf 116012436029496) (lf 1827019) (lf 1827019))) (node (node (lf 42333143965709) (lf 3342667) (lf 1062977066146562152) (lf 42333143965709)) (node (lf 12550758539) (lf 6862945479326081286160) (lf 12550758539) (lf 12550758539)) (node (lf 40136939708425) (lf 900825483422728236) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 8560081958509419560968) (lf 7315693637) (lf 7315693637))) (node (node (lf 114909770817673) (lf 107212047613968) (lf 9003074047650059616292) (lf 114909770817673)) (node (lf 12953460881) (lf 7526983234382605828120) (lf 12953460881) (lf 12953460881)) (node (lf 1695823) (lf 7600977398250670227520) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 8707628891700623392780) (lf 8523735119) (lf 8523735119))) (node (node (lf 720660063086346376) (lf 107212987269150) (lf 7674692308155511570480) (lf 720660063086346376)) (node (lf 4362543145) (lf 100059182366748) (lf 4362543145) (lf 4362543145)) (node (lf 102762974726246480931749908) (lf 122607358967856) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16376463576) (lf 87970862792724) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 792727003643379754) (lf 22541666230281)) (node (lf 12282306727) (lf 954875284275494988) (lf 12282306727) (lf 12282306727)) (node (lf 1581121) (lf 819747494782402600) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 1099008065611399276) (lf 6241755165) (lf 6241755165))) (node (node (lf 9961376916589078724614) (lf 3490133) (lf 6936741473815424745508) (lf 9961376916589078724614)) (node (lf 59926672416805) (lf 7084369458605781860368) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 1144027563506122796) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 9002947931467330224136) (lf 7449944167) (lf 7449944167))) (node (node (lf 1220629) (lf 954870333050617872) (lf 792726996664057898) (lf 1220629)) (node (lf 3825623077) (lf 927825091356885016) (lf 3825623077) (lf 3825623077)) (node (lf 8781650092566125265038) (lf 9371900862525073948744) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 909393) (lf 9002812825677532119052) (lf 909393) (lf 909393))) (node (node (lf 837756402512576650) (lf 107213658357800) (lf 8781713125362212110384) (lf 837756402512576650)) (node (lf 105016045559963) (lf 918836583665713180) (lf 105016045559963) (lf 105016045559963)) (node (lf 974871) (lf 1004406082002976804) (lf 974871) (lf 974871)) (node (lf 16443613373) (lf 8781388850795878055956) (lf 16443613373) (lf 16443613373))))) (node (node (node (node (lf 1138823) (lf 1040449) (lf 6936777493816350752788) (lf 1138823)) (node (lf 105014031999119) (lf 123151745122339) (lf 8781713126461723738162) (lf 105014031999119)) (node (lf 35738222026781) (lf 1144037459110920220) (lf 35738222026781) (lf 35738222026781)) (node (lf 5973385241) (lf 116009885696042) (lf 5973385241) (lf 5973385241))) (node (node (lf 110512261243017) (lf 3408183) (lf 846774597218435122) (lf 110512261243017)) (node (lf 26940786647049) (lf 7379382255796850196496) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 7600923341861002149928) (lf 581699) (lf 581699)) (node (lf 8302034753247350751392) (lf 738678308946083848) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 26939175854089) (lf 3178857) (lf 7231925407792333471780) (lf 26939175854089)) (node (lf 12819194023) (lf 7822320286348798918672) (lf 12819194023) (lf 12819194023)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 801728703997820940) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080563207) (lf 1008913529116033048) (lf 8560136020396645777450) (lf 2080563207)) (node (lf 11363716797751540088852) (lf 9371810764144247308312) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 5436416017) (lf 1004399483322499084) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 9003074034455920082956) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 8781496937186935144468) (lf 4630814725)) (node (lf 864779649745617040) (lf 864793393975787578) (lf 1099008059235991608) (lf 864779649745617040)) (node (lf 69823350956063) (lf 7084369466302363254814) (lf 69823350956063) (lf 69823350956063)) (node (lf 761883) (lf 950363986791481392) (lf 761883) (lf 761883))) (node (node (lf 10403045515) (lf 3547567) (lf 1044938478381236284) (lf 10403045515)) (node (lf 128104984289445) (lf 1008885487810871312) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 864791188308672556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 9002749773083725561864) (lf 1925315) (lf 1925315))) (node (node (lf 97316511015049) (lf 3219847) (lf 8560136017098110894116) (lf 97316511015049)) (node (lf 1450033) (lf 864774695634042904) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 8265060181606887161914) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 8707601870102859120652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573011789929414664) (lf 112163272884252) (lf 8707664940288851722288) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 918821190502694940) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322158224) (lf 1004399483859370004) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114783987) (lf 936826793187803150) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 855774099891798052) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 927848738507571264) (lf 8707908152260916215888) (lf 88255274378863047984037892)) (node (lf 140200686117023) (lf 7822284265248361283614) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056403) (lf 134155384815672) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 6272640672762163413028) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 7600815242275805528080) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877828) (lf 1008911876090232876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 846751500763332616) (lf 15906709733) (lf 15906709733))) (node (node (lf 7674566190327676371080) (lf 89619861700624) (lf 6936768496512700645414) (lf 7674566190327676371080)) (node (lf 3959873587) (lf 9371657641756916432920) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929465358) (lf 7822347334334842257472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 792710503989641228) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972865490711134344) (lf 864780749256523806) (lf 9002857881465015205936) (lf 972865490711134344)) (node (lf 11511056563710617518104) (lf 112155286667292) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9003002018649834406084) (lf 129757338665068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056435) (lf 1044923084413141012) (lf 2056435) (lf 2056435)))) (node (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 882798996190953514) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 954876383787122766) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356228145) (lf 918826688060948520) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045))) (node (node (lf 9731956875) (lf 3539287) (lf 8707628904894762926116) (lf 9731956875)) (node (lf 33538124849165) (lf 9371765723749927010320) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560226109437932765320) (lf 7084387493895012302902) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 720657313635139596) (lf 16040927463) (lf 16040927463))) (node (node (lf 5704458261) (lf 1144021517400522768) (lf 7674638261661448142890) (lf 5704458261)) (node (lf 4094058517) (lf 6863008534118911098904) (lf 4094058517) (lf 4094058517)) (node (lf 53331750412365) (lf 9371900864724097204300) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726417) (lf 1062926485121597452) (lf 7315726417) (lf 7315726417))) (node (node (lf 10478164998020038606868) (lf 1008898686447255592) (lf 936846584397103154) (lf 10478164998020038606868)) (node (lf 138001394393267) (lf 1144016568389681180) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777863) (lf 1004417077119418404) (lf 1777863) (lf 1777863)) (node (lf 137455329968316) (lf 6567806583544469602324) (lf 137455329968316) (lf 137455329968316))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 8781451901190661357588) (lf 1204363)) (node (lf 8191210140627843072142) (lf 139648916504620) (lf 936852081955274808) (lf 8191210140627843072142)) (node (lf 4362575917) (lf 8264898036627138740254) (lf 4362575917) (lf 4362575917)) (node (lf 15101272277) (lf 950367284923760682) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379454317793297612932) (lf 3359035) (lf 1062947379332612146) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 8264825971336519286800) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 7822320299542938452008) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 87970057486344) (lf 843877) (lf 843877))) (node (node (lf 44531361882121) (lf 3244397) (lf 9002812838871671652388) (lf 44531361882121)) (node (lf 16040583339) (lf 8265060158517142978576) (lf 16040583339) (lf 16040583339)) (node (lf 100344237589254090412032012) (lf 8265096208204882935862) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 1044923083876270092) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893319) (lf 92369915805724) (lf 8560145027595900534826) (lf 10268893319)) (node (lf 34638441930803) (lf 8265060162915189489688) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858316945) (lf 1004406080392364044) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662549) (lf 8781316789903305113614) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 9002866873271107174420) (lf 13221568645)) (node (lf 8265006124671624741008) (lf 927848738104918074) (lf 9002866895261339729980) (lf 8265006124671624741008)) (node (lf 69823216672799) (lf 7822239229252087496734) (lf 69823216672799) (lf 69823216672799)) (node (lf 614427) (lf 116010422566962) (lf 614427) (lf 614427))) (node (node (lf 13624500363) (lf 3342661) (lf 1098982773421408318) (lf 13624500363)) (node (lf 1044931881915957412) (lf 6715326490739862650896) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5302198343) (lf 954863182198259756) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 8781397851398063046664) (lf 1597603) (lf 1597603))) (node (node (lf 114910844559503) (lf 3408255) (lf 8707718976887310499876) (lf 114910844559503)) (node (lf 4362477613) (lf 1008889885857382424) (lf 4362477613) (lf 4362477613)) (node (lf 121509793800333) (lf 8265096210403906191418) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 6494019602851450667020) (lf 15906726093) (lf 15906726093))) (node (node (lf 10330573028832560971784) (lf 116561319460892) (lf 855780690384846896) (lf 10330573028832560971784)) (node (lf 1107986125593821334) (lf 92361929850908) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728707) (lf 1004406080929234964) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 8560136005003482988558) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 1062939682751217700) (lf 11208351879)) (node (lf 1026913085091496068) (lf 1008913531800387648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12819325087) (lf 9371846796239801221150) (lf 12819325087) (lf 12819325087)) (node (lf 2056347) (lf 1071979319478042684) (lf 2056347) (lf 2056347))) (node (node (lf 79174300680324) (lf 3408207) (lf 6936723459416915230756) (lf 79174300680324)) (node (lf 33538124898341) (lf 819734300642869264) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 1008916274136809516) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 7674692286165279014920) (lf 16443613413) (lf 16443613413))) (node (node (lf 7674638256168252833928) (lf 837759150552727568) (lf 846767993437749286) (lf 7674638256168252833928)) (node (lf 133603213631667) (lf 7822176175558769311768) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858300559) (lf 9371900858127027437632) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696983758) (lf 8560081960708442816524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3959660571) (lf 927848736225869854) (lf 9002866888664269963312) (lf 3959660571)) (node (lf 33539064487979) (lf 139646432804892) (lf 33539064487979) (lf 33539064487979)) (node (lf 729171) (lf 950356289404665892) (lf 729171) (lf 729171)) (node (lf 17114816747) (lf 6272631656766815633428) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 79791760605869320014209030) (lf 3162411) (lf 1098971778305130538) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 1008922877850550356) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 1144006672784916520) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778319) (lf 720654014831771656) (lf 778319) (lf 778319))) (node (node (lf 10671497359) (lf 3539291) (lf 792723698129174564) (lf 10671497359)) (node (lf 90673421238059478307651620) (lf 7600896307069098344464) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 7822257256844736544822) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 6567707499954620760076) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235077) (lf 89620398571544) (lf 801734195918815274) (lf 117108257235077)) (node (lf 7852154901) (lf 7822239225953552613400) (lf 7852154901) (lf 7852154901)) (node (lf 44535523123217) (lf 9371954909019137376334) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315529777) (lf 7674692288364302270476) (lf 7315529777) (lf 7315529777))) (node (node (lf 1302559) (lf 100066497314860) (lf 7231970451485188653106) (lf 1302559)) (node (lf 105015911211163) (lf 954868679756480540) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 1071979317867429924) (lf 2023635) (lf 2023635)) (node (lf 2089087) (lf 7674611227969055965204) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597587) (lf 3227907) (lf 936830091722686484) (lf 1597587)) (node (lf 123705863954585) (lf 864791194952532022) (lf 1098981670956531768) (lf 123705863954585)) (node (lf 12953559227) (lf 864777994169057310) (lf 12953559227) (lf 12953559227)) (node (lf 15101272265) (lf 1098994318964588586) (lf 15101272265) (lf 15101272265))) (node (node (lf 1006739467) (lf 3522875) (lf 107762877497400) (lf 1006739467)) (node (lf 57728185999369) (lf 79167790219280) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 8265060171711282511912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1062937482117349384) (lf 1990885) (lf 1990885))) (node (node (lf 10035389090457605750796) (lf 3441009) (lf 936838887815708708) (lf 10035389090457605750796)) (node (lf 16040386703) (lf 8265096187314162008080) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939109294114897932) (lf 7527136375461634375738) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 6272631652368769122316) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546503) (lf 100066497314844) (lf 8707908131370195288106) (lf 10671546503)) (node (lf 34638307680295) (lf 9371900836136794882072) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556937) (lf 950373879980359692) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547861) (lf 846764700405825550) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 8781713109969049321492) (lf 11074183301)) (node (lf 352291) (lf 1008913531397734458) (lf 8707800054874742849596) (lf 352291)) (node (lf 12953575611) (lf 7379535385880762466334) (lf 12953575611) (lf 12953575611)) (node (lf 1810643) (lf 1062972119552196658) (lf 1810643) (lf 1810643))) (node (node (lf 24740957888523) (lf 3424585) (lf 1098986071956291652) (lf 24740957888523)) (node (lf 1044931881915941000) (lf 8264852992934283558928) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15503843527) (lf 900822184887795756) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 792708304966385672) (lf 7852597349) (lf 7852597349))) (node (node (lf 97317584773261) (lf 3539327) (lf 8781587017975575740452) (lf 97317584773261)) (node (lf 3288670225) (lf 6715326495137909162008) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 7600959383852160712768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 7010528436916257636364) (lf 8523735147) (lf 8523735147))) (node (node (lf 88520954912905) (lf 139651063988252) (lf 1071953475719856176) (lf 88520954912905)) (node (lf 3825655849) (lf 900812289282998300) (lf 3825655849) (lf 3825655849)) (node (lf 64327135043605) (lf 116009483894820) (lf 64327135043605) (lf 64327135043605)) (node (lf 16510779624) (lf 747685509006147604) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 792724804620124198) (lf 7305658333200028598407)) (node (lf 10847144912192706764834) (lf 954873085252239432) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17114325175) (lf 9371873817837565493278) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 950373883738456132) (lf 6510321741) (lf 6510321741))) (node (node (lf 112159649513604) (lf 3375445) (lf 8781397866791225835556) (lf 112159649513604)) (node (lf 59927477723179) (lf 954842291477250064) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 1008918473160097836) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 7674728314962298044424) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403094675) (lf 900827137522073616) (lf 8560136018197622521894) (lf 10403094675)) (node (lf 1089971177395601554) (lf 837753097467297816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532684431) (lf 8265060189303468556360) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449976881) (lf 801717703244398604) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671579275) (lf 1008913529518686238) (lf 8781587024572645507120) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 1008906378532012060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 680007) (lf 116009483042852) (lf 680007) (lf 680007)) (node (lf 16846332141) (lf 6936714443421567451156) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 92919001325703) (lf 3457325) (lf 855780696961564720) (lf 92919001325703)) (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557105825) (lf 9371765736944066543656) (lf 106115557105825) (lf 106115557105825)) (node (lf 1827023) (lf 6051198663690790535176) (lf 1827023) (lf 1827023))) (node (node (lf 13892706443) (lf 3440993) (lf 7674638258362913259556) (lf 13892706443)) (node (lf 11879669903) (lf 7379562399781945344016) (lf 11879669903) (lf 11879669903)) (node (lf 15772262603) (lf 7527136373262611120182) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 7674512144379207122956) (lf 15503777959) (lf 15503777959))) (node (node (lf 954846693886673028) (lf 864780748853870616) (lf 9002812842170206535722) (lf 954846693886673028)) (node (lf 3825508373) (lf 7822257240352062128152) (lf 3825508373) (lf 3825508373)) (node (lf 53331750395977) (lf 950373879711924232) (lf 53331750395977) (lf 53331750395977)) (node (lf 663601) (lf 9002857861673805905932) (lf 663601) (lf 663601))) (node (node (lf 10551960982613777367054) (lf 105557613084716) (lf 7674701316454277955634) (lf 10551960982613777367054)) (node (lf 9224227824150620029098) (lf 1144024264971190300) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826967) (lf 1004399485067329574) (lf 1826967) (lf 1826967)) (node (lf 8523735103) (lf 792714902036152340) (lf 8523735103) (lf 8523735103)))))))
set_option maxRecDepth 524288 in
private def p39878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30443c787e9261d4c162179304a61f05cc33285b3102231d4310868d043e088c5a88ac30792183c2e288e111c624c4495884510a606dc0fa8069018e31b42cf8c6ea6174c14608930b102231d2986c931126d4c2e31086650b661e3c972821f02e60ef45a8860f03164c262e281b1260f23844988844a60b19e433285b30f1e07540b981ef10a2214c498892b10ba238c0fd85dd0b894c065db866508121a043d493010fb24c0c635880508b611546088c6702e64b7a981c7d90f521a042218804a6031ea43408bb70cca16cc3c78c6903ae1f84210880502e6108c227844908f63044633867b25fa31d430585c524c64bfe470893110b94bf631092e4a5f7171497cc8e31256214c0f752f7843a06540e552f58dde200a979c19903954bc60728120a5df1f04976c7930f321ae2975c8ad24ca4ba64828862a5cf24c442852e58cda1a42971c85b126a2292970c1990f6a0ed296fc1d524e24b760f792db90b624d442752d98c361f0296bc6130d0d093e017824ea5ab19bc25185d0a5a71b6425746fd8dfe1bf430352d18fb24b3e3da880480bb091437f805ca59b1ab4358816506c14b2e01c80de9097241442552c98d9e1cea961c24725854b1e09480d6a58b1c8c961c0ab05994af605a865881c31b5c3f840dd81ba001c07052bb8c4a181a95bc62903994a863c487c08df3092437c52898cd2174a92ec7ad1dcf189438987c290d700e443545278cb2498429380de9dcb037c771c5290a761962770c1611dbf00e40bc4ed18de21ae2766c48d0b7e127a762c6d10e293aee02085cd0301017602e82749d67010495047c78f0e0d723dfc7bf0be21f1a739c1e503c6008243cc43f07f921de36a8e7a90df19cc3f84817902e000a40dc81b000521ae06f884d8fd61f8c93044b3892614e4259453584864972292c5350a4a1962413c1b50feb209c42647ef8fde190c3fa4833892612ca410c05d0c0d0996377871484bf090c01d825284b31b7c12ac24304a9034612f80d107a2090c76882651d9a2074773838304b1207612192ba84b33a2401f816104b21a7c1b0481984864ada37cc1610dcd1a5e496886a84bf3b441208ecd047e3aec12186971d1200fc0b082590d3e1b7c1b08ee707d60df476b40d181a2090c12f86db04a903460688ecd04ca3b422afc82110dd0996121836906d63a24773803f0dbe096202cc49500b2157c37c84c281a30994762824301a23a2401f82590daa1b6c77087711dc51e0e38f87210cb1097e771826504bd09ce35c802104e61ae401087b70dcb068c1dc40d181a23aec34bc24325790346068839505863b9c1c18ed08587090c36f878704b200241af425f8eea3b12068ced107063b9c13b82651d8a090c36f878704b2002400680230076010c1af8e731dbe028416982c310ee21e440c881d10da03441338eb281a3123412f86970dca1bac06886b91dca144c38e8ee284cb090c76887831d120da4419837b070609947668ebb1dae3b9c13b82a1055e1e1c11f86df1d663b8412c86e9001200ec373835f1ce60f441ca825f251221b495cc92f10f109969608edf048609541328252a513028416287190fce3b8a73dc24304b135fe12192b8922f124c02186e1095d242624980430dc212c245ac2430daa0952458c7230e751e0e01f8ed1048635fc12c86e10dbe3b9c1b58ecd02c206040bc861d0ce24a2239ac5f30771151633985448e2f19c42e946e78f0e0d82132c03f1d1200ec739802300121234121869f0d761b5436d86df1dc23b8c77385130b7e128445888b5103220844358909122e099475d871905c21cd2132c30105fe0bec7728e7b1d661c5c373804d047a1a641328783072a0d7c76652c18486010c370825690d3249c43452bf8e5a02dc166483390663a2495eced106f60da41c18ed71d9a3b9c1f592bb8dbe1e1c1b0800904b120ce01f82590d3e1b7c7688ee706fa0dac76b8ecd07d605841b040d1906622c4068817309414ae61f192b786b60d74004869f04b14ad611f804d04c14ace41c92b1926a216a957c6d90fd94ab62f4885f125623b2955d2ad0b1e160495552ada55a4aac2b88b0ca55b16242be8d5aa5572c542ba8b0aa553012437482609183248c46052a78cfa188434850cf8cfa165427e85628acf19fc2b34d9b847a08ec11f90ce89c302ac06b44d789c2135c3034d999b32366c30352a58e4e1d5a3edc7dd0fb61ae2951d275043213d60ef802089df13d42f784eea543124c2e686dd09651c9e39387250cb14a7e31381cca53b189c0e7529b91fa4a6649888e0a52f19942e181ed252b238c949c92b10a54a4633081ed0d0e4a3e428893111f94a3627c8516a51714142b45289848609640c086df0b9d4a1e1158baaa50b19fc25d84fd0b26158a2b3c4bb0acd4a0e3ec8806a50319f42cf866b0d1949fe22b8b7ca4fb216c49a8842a4f718a40e7527990c6241449e52778f6e1ae20e8c1d708260f720e3c1d10be6071a1ffc3f1016a0b321fec3ff0cae0ff293ac19b03ba0862939c7370e721ae2206d27317da10345ea5273881e106c66152718cf60754932526f83c2084a936c3bd084a0d3c1d3526b8c0217c404784f0a4d30d3c205838ca4cf12342c58585093949962159263832207ea930c0a9015a196292fc6b10d3a497601f8258a4b705841af52598476093a92bc03901b1) (ReplayFast.packedGroup 6 0x189c0e5537d874e0f749bac88f266b24c444c488d926a2232997c6230d214ca63a587ae91d724d447585e88f5f1ebc3d986b898ef18742e94c7586da412a638c93b11b7248c46d4c6f80d206d2636c16d036131ae33e92e498d30d3c0e84c678d06116c9374b518fb62d42608c0f925092ede2dc865896a31144200840306ae4cba561c6f50e2923d693080208f8f1eb43e0409b813631dc33c93290f8e31ac9ba8c750c421f043d68c67176e089460881d5086e498c4318905127a216c49a88fb0f561e841168ac30f7e19f499a8b5111ea1a349688c690f9620043ad874718e216642ca8c6d01321c5463780dd00d21b3c0638e74a5a3107c968537b868e120a9bcc5e5035d4ca69ba9328a6ef01a40d753758136203463b536f8d064dba9b8c1dd00414cd604d8c7718d64dc41159334a6e718442c68686a6e3026c63b87c70c521f042fe92fd26694dbe220926ea6db0d341da52898b6a4a22432c8af10c94dae84d90b5070241329b4c66b0b461a3a635cc6b0136203c63b53678cae1fc2448c92b11214d9647f93639256211a9aac7ab0f4e1ae2968c7d30fe131ce2f48843126a23aa04dcbb70f8e026c63587a90f82188463a86750c522d443128c6d0b16186c639865d260631a496b88fd126221440eb935525a207ba9b0c681089e084c32b8804a6bf062c218935ca5f34be442d535d8c2619d40ed857f03f54d6e3eb87d50d714d6601c817926af005c06f52d18f521a043e384090f9a1fbc9688802a6ab1ea43e387c10c52186c5a8816d18e54d4e07c8562a6a316d42e9507f8946173a239d09d08e641fa9a7c5b50b9d240e482890281371f1c3d4809b0f814d3638e92c8a69705841ad534983ae103c0f7409b8f521a043e386090c52186c310862516a231cc63a865d0cea026c3e687f1100a10242118bb702da49f4608846108b6319c63483c30316075c9a3c1b1268b07bc991d2e7108949f60ea818925ba07ea2bfd27d0361026e63a8c7318da2d4433a865d0b6619cc5db8c6f02da15fc24d85c325364b5a04cc099000a026a982c7cd260319b43f852d18f821efc31289e78dde2796367871491eb196c336867318ea31bc2c392d691c71d2c3a886b88f8f23d463b87c718ea18843d48681260227944f387cd0cda1fcc401871d25da1bbc3e247c78f8e204c63547c791ea31dc3d486810f8e304422793228f8f2edc96888f518ee4c0c6348413260a076c33d87c70f1e238c63a860b268705cc97d534182da4bee2d992faa67f0d3c43181d1120a22723e3c8f518ee1a043e392fd18e91f1e3e3842311ea31dc99ec7a926771a04991c7cd10091f1e47a8c7726024c8c608933b18d61f1c8548419176d1f1e4f2846108b6319c634834f08161f1a99dc8f518ee4c0422784848f8f1f1c847532391ea31dc9918c6b260631a43d48681260227943c987cd100a1124633835d069e2edc209908ea6474b4499181d5176d4cae31481caa647182c99585b30f1e2edc20c817325f54c8630585b3031205bc0fd92ff0b894c3e1e083a6a5f324d447d52f38c524bca47acbb7260a23d45a8930f18d2075c3c7879b18e616cc0b9860f0b8a104c97c53058cca4b4247acbb7261e31a4314841311ea31ac3cd8c73260a20446088c750d06087c97248f591ea4b4298ac1df01da084247ad30f18d22edc209862903ae1f2c33c93010f1e19940b988f5120a227498a8c11043a1214211844703a20d3c6335315976e19942d9878f264231d430593150b894c8633e932291eb16cc42b88e711ea07cc2e285c70c76142c305860d18de31d49408c6ca61f2edc9908c6b261e30443cd8c7308324c1299bc3c9266d4c2630785b326114ce698385c4915b241445653378b66183c0c4816f0362210c42289351262216c47081fb0c5e1712990cbb7266e20349944933926a24ca471c1d50cca16cc33e822d264208ac5618b510c1e06242e288e111c624c4495885d108a214c0fc9333035d4cde9878c1103aa1e6c63986650b6619e43c78173101a31d433e822d04564c8c5618b510c1e06242e288e111c624c4495885d108a214c0fc9331266704240f6530fa6664c3c6358225266b203463a530fa6661a0c3cd8c730f1e204463a8bb70cda106498753338d064c044f287d30f264bf463a933308822044635533383c21a0c9378401033606841af5331836a0dec0d7532f85921ae2996c453034249ba980d30125a31e6c639445588aa4b42995c65d265331d4993c67d25f94c9633d842703b607ea98bc34709114c2e1a7838ca60310243c7930126164c5c63a93231822089497e5323976e4c8433285b303aa4be42e2860f16a208ac97e53218c4219942d9816702da2d4411586910396071c34a866b0c0a01842b58c6f0f8a1c0c2738c6d0c1a126c2e0931f89aa4c76470893111794c5e5db86650b661e3c3059317263705cc2e25317a6022edc332840911c624ac429931518224c5c20481ef03ae107c6345319869e0f7298bc16702da2d4497bc62925ed4c56471892b10a619940ea931382e607ba985cbb70cca16cc204878f0d0619f46088c7503aa182c98592faa62324ac471530b82e62eda980d30118ee2edc2048c6b260a30443418c6b260231dc5db84092622319c216930aa62310245db930118ee31ac9828c110842114c0d0926f08122edc9808c77260a)) (q (ReplayFast.packedGroup 6 0x162c96b92efa73e23f2761c1b7197a075c3148ec30d021f343d4880325de333c33693ef0f1e10843cd87990fe6333438e873b08264f34332928125f6183466352ef9d861ea431481b7197a075c33087c10f1e1e6c6668413279a4fb2867c7510e964bba761c629036e32f40eb809b19a22034667867d0cda4bf434693c50452307c56d834b067e4c6c663806b0e0e3b0c3d687c10f1e1e6c6668413279a199430692fa9d8732f466893c5183e10d433e92fd04522b6c314866d0d1a15ac0eb8465195e3b0c9ee81bf10b61c5c49a8ccd0c1a433a44cd30d11314fb630592faa7cf1eb43e253d98f9610cc63453cd82ce05cc38b8ccca73f24c44289392a6a71a0c25d859b26a54bae39887f2a59f126c26a48e188421fc2455c68308c24b3a2e9c0d50041170e2d985c288ab031c0f841b781361f4c0db81f703aa174c33e866d11c222ac97e8621045e1a342d285a3078e203c19e845503124bac21193b319c2336420c816b0cce4d1e30a9346a5d706240ea867b27f607ea22ac1b711c222ac2e9866d03ee188433e92fd045e1a342d1880f16da2d9422a93e90832199c5ae879b279a4b7a253c5cf20fe129c39d4cdb88b22012455c8e10ba619f40db809b25fa08a49cf834b078e026c33e833d0c4619b434687d31156108c21593b319761eb40cc83b91c4e1f143e082710c0e1e6426c8714915719f433692fd04520cf497586230d1a22ac940859901ba336a455c33d27da19f4975856b03aa19ec3e988a5115624d4491885b107e49c40fe80e527ce16549ec8cd927c201ac09152eb83aa19ec3e98ae3276611541e3841908462b5c975847699b7075433d93f9126a216c93881fd01ca32d466d8451018e3daa9fed2e7114d4fee42d893527f322949f6c41908ed4f9e673845519694e7e40788e18ba619b433e81b703ee026c4708b6103124bf4310822f0d1a16941e58cc70c2a1c1c9cf93bd27614e7e5b0867d0d221a34117856b0b4a16746638ccb00da4b4e25b84d291c3174c0db87d301364f9c33e92fd04522b6c33686230d1a0cfc500931b198e23843068ccd0b6a1e6c38b85cf0fda05dc29592d2a63715ac33d92810b323324665874701ca13e49e0938f0a9d238633e92fd04522b6c33686230d1a0cfc2b581d500d61c1c47090cf126a216c93187c7195d433e45d883909a6048409184b5096e038c0638ccb219e3322470c1d50cf61e3c3cd8ccd0b6619949a1931b081223843f989310e62217445e891d0f02134c3ff85e503f54e3e46a8838a4cb199c9c745d3836e07543e9809b273e49949f68b6b079a06249fc885b126a210c4278c6d0c1218543078cd719d216d43cd867120fe337c33385d2a7f3075433d927103f632e421793db19d931b663681b119d24fde0b393f58c361c5a9e6c17316d149960db939f01364fb431481d50cf610649e692650f364fcc67485dd0cca07bc96f8851197224c49ed885d19da10bc0fd52658c5210641e392650f8e32e2932c1d50cf64994215885b126a229419e8476a7e71e3c3cd8ce927e3199497d53ef8c521f029f6c813273d4fae3e286f30c0d4fa63d487c0a4c719ec9ee926319a2108c9d9539f8fa64e7c9f3d3d919a14f961bb837103dd208e00188f910454f8e0c481b098ef16d43388c76a7c32b8c9efc0c719c132ce56b80c71965174e33887f10ba610240b381eea7bb19ec21b9262a7b71a0422a53bb817607b20dbc7d3277606dc60f880f18564f6622c93b2a7af4b9c41d53bd91822122473c6672779210648288e6867722bc42041b7813606dc1e3833aa7ab06b49b1883c9d7f210c46ac93511a90cee33e862125fa088c10f81b70fa6026c22b93b327aa0cec1a58ebf250203747a780c7101e33829eac80f15c54f4e0198090a7a31bbc3ab4ebf8136026475f806700d62d8a9e7c03101ad06de33e809b25fa087c5b083cb0cfa4bf410f8b610136088c56d80670cda18844fe8a0103c21f4c99c93cf0fd906b60db85dd03594f3e3e087bf0bee1eac3d386cf0cb21c8435c53398f1e1e6c666816b0b6619943079339036d4f261118adaa78b19b4997c67d043e4cba9ddc7d3277630a460f93c927664f129e4d3bb1852307c22c93c5902230aa9ddd3c527761f4c22b93c8a79b059c0b9871719d14f2e3ff91bea7934ecc9e3c80f19d94f1640993baa7874d8c45447178b6a1c5a480c57b0cc219d427c93c1107220fc49a892311aa24042a685d90d0d41fe2da907ea783031c2b9811ea5ab16d496a53bba7764efe3e9845b276524864918920a77b031c0fa53bba73e33429dcc5f30c0a1f0294dc6610cea1e6c66685b30c164c6c94d8686a76f19cc3f6531b8f1e1e6c98d8ccca76b129c2e753b38d021ea440253b182d606c29d3c45303424e9a9d7c78f0f3633ac9d6c16b26114eae2c88ae2a753204c66847178f361c5a9d0c1e12742100a9d3c1e10d0649bc10c93a581ee08e29d1c60f18d94e863d6939503420c441dc539f901a333a9cec6730fe54e6e0b681eea7334c8c0d85397835e199c0639293908e4a4c0f653958d0606840f08218a727075c209816b03dd4e46301860107694e3e06381ec876713f432c43b1876218141d9538d83124c229c5c6430c8a1002996c68326594e2633e932ea70f022c94e5385810601ec01053838d021f343da844910094e060ed937ca6ff) (q (ReplayFast.packedGroup 6 0x32bc0c593a311d60e743d18cd108b649d40bd9032a523173c0308685046603dc3d2c34502a11d1638984ee8e8333345b0849902de170a34cc6d3095907663a287470e821a643d288ed073a208c0ec930c903f207c41a52878c3624ba2e7c5cf179549f601980370ba149a602a8606926b12ac9a749318dae1b643de860109d524be334868c925b0674010492b8cee5012494c61d27a1129e2da84a6924f197499049238cca4d0a48cc67b24f924563329340921b1a0c951490b8b664a5a482c675252123e633d933691ef0ef493448f387124fe2478c67526e5093e366824e919f0a2c95448af843e4a1a0fec67b03f9097611e825c84c308f413042c5847e0b1224ec48d0939127e246849e89431234250454d8cee15322e2c5b30b8917062d985c08b8f16cc2e342018cf608020fcc67b03f107fe33d81fe900319e440045538cee154a2a8c6770aa1152e33b854a8a9f19dc2a7489f915e227a445c8af1115215e48288568973249c25c481f924e207a416c9271059206e497881a916724bc4594867925e219a465c923119d21fe491887e907f248c41f48b9925622e2443c92b110d231649888c4918f24c4465488592622212451c935118d225e49a8896904b228c41248ef9146245245bc8a3116d20de47c8836905f23e441747a592321e9244ac9191129205e4968816914324b445047a592521e9234cc90b0d3123b648686988c7723dc31d48c791e218ea462c8f30c7517a647785e8917323b42f444fb918a13ea412c8c709f512e645c84b880072094001481f903e000a131c23d04c5504e0c881fb8cf607eaa08c6130d0f19d4343540f802e0d8283fc6190cde41faa06c19504254bd633892f48f671a043d953698cfa4da29f3c62927cd4d2e124934aa5cb1a0497246e784921b9a941c68125054a2e33f928a895b124c25644b1892612c23c6c5b90f190ffe12383fe84af090c12b42538486094a13ac24504e91a4e33e86928d2319f4348468f8cfa1a3a346c67d0d1917562da85d48ba316d42e84507892e141a257c493095d158e33f85628d2b19f434a44c3892a130a166c2470599159633f85648ac319fc2b045698cfe15a2405c6811015200e3408802900f1a04403436184920d821b1c24906c50d7e124835e86b709241ad435d84920d7292dc24924b5502e0cc927a842f1a0c10b42118d060842937c68324dd084e3418212842b1a0c10a48058d022012404c68110114e562299394a58b091c96252bf848e4afa940c61f250149d63419274a8131c0c3df42198d060862423c61b108d501e25e8606a80b07e431b854ca80712ec2cd84f2a6bb06249ae5401901a33429ffc03101214ed60a38098a5eb16d43cf93b48f671ecc97a53fb8cfe12ec30353f987060e2c88c53eda66a21729e8c1cb039e05d49c253158d064c529e6c49909d94f2626e8606a763334498ec7a90f8922f645e8845035e17940c484d3183e163c9e448d1920a2342764c78f0f7d3b1e36a87149cdf06640e64cdb8d021f6466d48518f1e1f02079d31d099d03b607680f300411c5e9a281ac89b713f433585950a7906de04d81b70b9e214476384db0c3618843128e6e89b7136c3e693b30f521a04401830b08463b1c42885cf036e026c1e3833d0e2e103c76453398b4608ba98dc7bd0fda1c0c454c7310f01211e3cd87c08e2f0f1c5af8cc30e2e19b4346841908ee22a4495884726714c3633d818903f5433e332816d2691214631484db0f9a1a042e781b701361ea49d9880310a2103c185833d078e3b22456c7cd0d021ea4867880290a31f343d488510d02200c2108cc10cca204c661866d278a4fbc3f98c1d0f1e1e6438e81d50e7610649a192810c1a32fa428c79b27dd136e2e781b701364c6c26d861b0c4218944568e6e89b7026c2e783c70b9e4c6c04d81b7261a103c409880f16da33b419e867d0cda31ac346885108ee109c2128c2b1976088c0d087ad06962b8c21080671c563b0430384db01312146336867d0d1a22a44958847114e24c4428816b272606b4333806719c2168c5715339835a019c0368ad90b4a32fa98dc6290b9e026c1e385cf036e3b1c986840f01364ce498d8ceca673203c2e7531b98d608a419e834b1d914c364078cc4a5fb1f443e786b8a5f7165c29e4ec79026173a45fc92b117d39be66b8cc319d22dac42dc06d079a216a456c8ad079a20445b648ad9d8e2044737471782ce05b438b8cc090c7218c45684769d9310848da4ec790223312761d3fd08ed216645788589cdf2db466c8ceb00da216e332816d035a4c8c9a445cf81363b0c5b0885b199e19f433686210d1a15ac2e792810b4a166466480dd15b60d2c6658667018e13e4033833f024639bc41d84e712623d5c465876d0a35173e42d8ccf0cfa18843368ec316c2026c663806d0b9e1f343d488031d8e0f2c99c4ec78fda279c3de45cf8136331c3838ec316c201b442d8ccf0c4219b433e868d036e32f466892fb0cca199c6668cc90b6a1e6c2d185950b9e2b6c1a58099199614ac19f87470fda3b243e893d11d8d4bee5b0806d27260f2c0b592d790a64d8c0d6485b813606dc65e8ec3101a33443e693b316c2075c97d8cc710b6117c657485b8c26198433a83c503164ec44218847126a24ac42d88ff24c64b5c60f85850af216446648ccb18222b6a97dc6610cea) (ReplayFast.packedGroup 6 0x19b49b8543f8cce4b9c46381ed0c6e145aa1ec03901ad50ee98381aca8731174372543789fe14f2a1ad26101b531ce63981aea8674a6445e543183c20862a17c01702f150b642f88d9125550ae031823889a3186c9fa879b02ce4d3c0d784990bca13422aec7270aba141aa14c4bb0ac5509e97e87f0a76320349d8540383160f040da4faf896e1532500c6d70f8524b627f8658811b029c06f4063a80633247d780630b9e16042b88cc71996187c0468a008347068c49654039f5e19ac031856b26e318843465337831207540fc52978fc619627d7cccf00c63ebc2e750c5a5b607e27d7c58b0af2331c665808d0c4a280638994028a2b126c2e1851513fb232c47240f38cc6126c07985c28353185c63540638352018c9934785833600820d4cb61199e184c0d480630b9e27f45009297218a23fc9b1878500c201f40428131035e06140c48c1f262a4dc41084785999e4a5c3c28ccd16c2184c0d490c511fe22fc2e78faf266e1e6c3389340a66f1e6c9904faf8f3616846638597199612dc337861b1f5d1e165b081a9218a23f45e5866125ce018c3c285cf16c2184c0d490c511fa4a645e586610b8a1e3c2e184992552331c24d8cc90b2e332c25b85b325ce23ec46a92b10cea018c4759337183e507c66887a32851507e231933ca66f075499b80bb12094316a08865b0cba431466653379256038c1a2814ca18b186ca08865f19921e6c9a7852b101a4cdc3f64fcd89363f2a0d4c1a90cda018c34981a89d374a6445c84c70b851e160c58189195e1e1460f41a980c6507c0d48ccd1d363f3430d86710f364d3c862804102f20dac0b09092a8471c0c3e14e9b82ce06a49fa8ccc83b31b7425741a9999e06a4a11865d16c2184c03185cf1d361a1c04688fd11fe331c94c88bf26c617140d7878f0bca07620d4d423199e19745b08613283e018c03081a90d0e23ec47e92b125ce2f2ca138c1f078250a65b08caf0f0b4cb43c2542783aa24140fc80bb01c6053aa12c66d0d25508e0b78b60a84318dc2a6541f80c64282a0ec7310fdd506e3e6880691db199c0b693a309361e92411c82311d9506630f868ca82f1b4c257541583a61962a04c7590a95501698381aea803099c19546e584ce0ee2136c26d0dc94fe605580dea7a31ca416649ff80861b8473d40c18f9a200a032c4f90a95018e2e780c100ca4f44032813500c62f2c5b086850cc2184c40f823311fa23fc973936327f227fc0d753f982d62d8240fc66128210196060861b00ca2f2c060881f00c62d843428613282208cc47e88ff25ce4d8c94b81af01ee27fa94bcb6102d62f2a031c0c10b9e018c94b93d1999e19a42d185a526e71e6c9a0534391aa152a9a0c61b0f7e4d3c9a8871113f5498e93193dd266f1f3466853218e261efa4ffcb61031627fc65752979796030403193f716c2184c330941111fe4d8c47e92e70d0a08cc09a89ff195e062c94b4fafa69e1264a0484ce93ff4e543c2d3931979018e5b08785199e184c0314785a50e03021cec6010f89018e060806316c24fdc030861b0b9e1e140d4818b195e1eb480f839d0f3619c49a787c30da627ee02084ae8f0b2f2c0608b61103e50449fb88ff26c606c40608bcb103e2d84a0888fd25ce1a143c28232925f19c49a7439d8c361c4c27986010f361f0a031cbcb0182207c03085cf16c20e74663861500c5207e30d866100c9018e060861b00c601964978cce80c72d842e780c100c20e74663806500c62f2c0b58509020e27fc4fd868504664c840d4818b030e32bc07b93951f5e32f40eb8905013e207c067532197961a141198b61282223fc9b188fd25ce05ac94bc1b10f0b0f049c98caf197a03dc9ca474589fa158a3a0c79b0f7d0e76251874481832f2c5b08ccd0c1e19940b680c1073a051c3c28cc90e821a1c66782230b4a307c6638189093606bc3d2d3070b851e161ce814b028e03045e58b61199a05b4332860f0b9e168c2d08597199e331c6659411096e23fc45f936309a606bc381818b057a099c657439d81822f2c5b08ccd02da199430785cf073a33243d2808d198e126c2e188e511d223043fa937909a10e761ce92968e0b099c1d8439d81822f2c5b08ccd02da199430785cf282223f447f9299117e4d8c2e281af0f1e17940c58caf24ba331c0ecd40909a503065e58b61199a05b4332860f0b6627fc4fd8061073a33243d287410d0e333c11185a50b3a307c6638ccb0cf607540c4806300ca126c25b84f91216170c06088df11ca23a495888d5114623ac46087f50a961e1426793a30e0a07623a0ccc916c233340b686650c1e173c47e92990b8617143a0849b0f1e331c954c6250e2613c430087c28f4b2f2c5b0816d0cca183c2e792a90b86237c47492992562216447e8687199e088c60f81d5031207e40f680e301761e92954c49909361d14663439d97962d84666816d0cca183c1ce85a30b42165c6678233198e332ca0884b711fa4a642e2878f2642062c65787ad25514c860b686650c1e504447e92990b8a1e3c47d86750b6623ac3d092a9a80219cc341933d0f9a1f0410287ed0bd64a8e2908658873b0e7494bcccf25231884819c66b0d190e760308bcb16c233340b686650c1e16cc2e786750d0a504411988fb11fa23fc94c93630b8612643a28cc7098e4a4405d80d5024e24140eb8cbd272a)))) (q (q (ReplayFast.packedGroup 6 0xaa438a54e9888e537e20f9395060a120a9f9cb6b185205b40ea818929be1e3c9f993090812104c1e58cc3013610f4a73c3490905537e0c4816d270633b43d686650f7e1f042f9862519ae539c6618cc9086a217442f891925324d8c20485c318da06bca7194dea9cf107c21e87ef09060ee4367834915855396227933c91631f4c20f81e108824b4420187ef0ce622c2a71ca11142a1fbc3df86cf0e1a332c97e8cd70fe2126c3398cdea9c351b49ee8cc3260633b292ec06700d2026c92e8cbea9bf01b404d54dd8812120aa6dc43112315366a268550a9af0f0498454d58c821a32998d33526c606d60d79331036a0da41ee54d382de53461e081b0a997014c9ff54c1892e1962967c18507692f4621f8482979f19743434b29997e163466148bd80c6532c59488bd17a52f363c792d0917b19b43078225174a06244ce899b045a2a7c31093710ad6533c5eb92cf178e1eb43e087c50f1e1c0c0b788bd179a01a498f81af179e210c2ca92b111aa24ac5e848bd8c1e4a043898bcf0136198c45e52cf8cda4dc42b5860f0f4610dca608bc919921f2c42f92e9117e24f440087610e8e2f442cc8595179a2f3c03492cea983183c968878f2981533e3e687a9267a200c23d93e90f8a1fcc3cc87930dde52eaa65cbd52996018aa66c80d17ad532e4068bd72993113499e54c7a56251b2a62c6ef26b51f56402880927d21f143eb87d50dde1b4435c54c391f64ac4a0954c1831205bc1e081b12612210c31792b127b952fe01d8e7aa97b0d0c13382b684d309a415a54bb8e3a1ae2a5cc343090551a607294690a9d52de38987c4a8c318dc28d545f8592100a954c0e519cd333607281f8999701840d5946125511126224935b100933260ed945e998f1d1c0324caf8316062456b822118352b6e56d8b690c2633a256dc60f0c162daa45ec0672809018e45e80630c462b6c6354c1fa6a24d3c3f6817717971b642574adb9996331c45e866d195e2f2c0db9373199a18346658cc7117a32bc031822917962b6c66480c7043e307c0ea948d1999332e03188bd0c4619b43468caf04522f2c0db8adb199216240638667043e307c0ea8599011e332c27c80e524c606142f2929f0a9a059ca1f88d6a91b126c0b9890aa4c7162427c80e503f2217443088c711b6146c3ad854e995f018c45e8bcb036e087c60f822915b6188c335868d0b2a332c0729281198e12dc2b581d5291a154446e886524c607f40fc8caf08460614372c7ad0dc952be40188050e7a108ca578550a96b07549ee54b383aa07ea261c4c30c0d52c62e089fd0a3d52be46e886503f952b642792b111aa51c6a3881f89edb3db41c08f2aa7834f043af851aa9574ac40fe4e9b8b6619ec0c893dd10ba3a6c42f54a98dba12b2a53c04700054eee0ea93baa94b029c06b54a389761582a50d273293f4bf43f6549d8c6a146aa4dc1d503dd526627c88a2a92f18140e55495807a1b74258549381ca07f2a48c4b700c94a6e07a802099a312c436c854081fb03f40808020925712dc4954ccfa5f21a1a45ecccf101a33440318629117a331c2c5929b1795523e04481c6a91b1cf43a38cd129171f34a44c7a91005521e04481cea90b1cc43f6529ba5364fa2a41c5ef0c060732412c8250005520638886b8a8ff13f42b4547d8dc220caa3dc5fd0f921962a3cc605039d51de0ca81cea8e751cc2e254758b8651ce94c88fd0d0d51c62f2854ca8df15bc03252eba5d6146a45ecccf179606dc0318627117951b621881db282551ae3d3835ca8d318dc0fc54678e8e1542a32c4bb0b59518624c85c28e971d443a592eca7631c7439d48bd8e264ec2031c8bd264e018aa1fd2e703d94d9633592a696c31f4c3f945cfa6ca207a031c5cf199a19c45b08bcb00c62b6c6678591103e23fc47e86130f36186c0b5934f093250fc664907f198e01a4a30543f818e50faa31c7cd0f6a117c4024ec988c2084a2e7cb61199e184c5e5816d0cc2018c56d8591103e23f494c85c3093217143c788ff26c622fc7648b610b9e4aa492e8061195e062c0d74ec9998e01a426a87031d914c7e24d8663263e170aa30c8bf26c61342a2fc435261951763c785c4a8b700f42575459831203940d793632859515e05380daa6f312dc072937928595016a0285c4a6f322fc26944d589aa134c2df9378a88f187c34854438ca6150aa19c0e3043150ae28d8cbd91962152639c7cd08c6201245ecc73288650ac34586890b9e22f466693f50f364d3c02087bf0e261c4425748bd80c62b6c6398cc928562f2c063866728861a2c344867d16c205b445e87c50bee3b2442981f503da10240e981d7288e1f4c65e4ec996c2183c9888ec90b8922f6a158bcb16c205b4307806315b631cc66480c7288615ac2e787030e26331c034849b287e22f2639d44328561a2c3448c73199a1e6c9a7852b0fde1fb43e9842098e72d84a158bcb02d6510c2cf8cc70b2a332c25b86770c2a018c56d80690b6650cc3d087ad195e062c6395433a8562f2c3328b6102d6510c2cf8cc700c62b6c034868b286524ae072892aa8ab185424d816d0a2a18dc485545388b651463ec8804a86718543e087c50f1e1c0ca1985c4a89f201440184230e7a07fc2a7944d91b62182a25c16f2611512697e8658a88f1fcc3f886590dae1c8439d5445873a13c2a21d42b2883) (q (ReplayFast.packedGroup 6 0x2d8e5b190f91e420b748704b6396c63c7c17490e696d30b3c17382e323212d9e16b82db23952d8e16982d11e4d2d7e16782e51e952d768e78f5d05ba45d2594c03f15b31b7c73d4ad78cba4e32543c1890afe4c32509c0411065055607d8154941f198c27c80f30eda1452506c06928b1139633185c489b3139426c860694171bcc3788606938b19742e249c188224c2a4bcc581263d25de463851a92a3198c28d89fd0b89253e3688cca927b0d3c57649338db639ea45ec18b036122c624d85c2904721044444743a01e16fc8fb473f83160d3c21987a327b24dd41d346cb9dd239dc08a8f9c86a3107c1a845c182d6534226ac8571139060e97c8bce82fb060c004817c817b4ac4a5a404f82064a12025c8bd00c602f4116822500962da456f8c2703aa062433684d5196e4e0c675804f19aa18542c780690c421eb43e2870302d606bc421884925622484664930d1982108c3ff87d3083e120c3f9832f115113563368225184e06241168adf009e335430a806909aa33aca5a885f26c6500a26aca0b141a13ea027c1d50c3e4a043468cdd0b32199c063926319c5012e03180bd044a08b445e804b09aa19b433285c1150e2cf40ea862126e21eb43e2848f0e061e3c36585dd0c1a013c5b146cb82e615ac336866512461714204841311ca23a45af892110b21f4c21e81ed0fe6120c0638731065e2d943c085950e8e2d9a2e0c66d0cca05b430785c1156a18849b887ad0f8a123c2b587030f1e171447288e9124221649c98c1d0fa6107c21e87f309061cc419787810e8e30942ca85991846308406394548b83170425c80a28b8306240ea860f02da1994247878f122a4c2420983cb08122b6404d843d297113560259383044a08b45b68ae309aa30aa285c445090512e63c7848f8c421f1a051c18903aa183c0b68665280a171446f88e92562216499981f8809719942d98225045a19b40258b5d150e2cf40c8867b03aa028c5b687a3296a217442f92e7118e4a640278b630b1e18349b888b9096e2d9c2ca8b65018e126c0f885c10a3e10241a9c78f2839028e025897912ee13ea027c1d50c3e4a043468b650b32031c9318b66809719b43328225045a05b430786cb0096306c55a8743183a075c02784131229013e332816d0e8630744e289c10c1e013a025c60f02da19b433281d50312012c56b873f1962188403484b9252606ba025c18903aa19e4307816d0cca16cc3d1843727ba246442e885f25d2219420492e725324d8c45c893d03da17142e181af091e1e3c74d804b0fe21f2431d88010146142c1a946cb844a1b2c4e189c709f630aa3a1c18b25a21e3ca6b44fb8cda13ea39fc18903aa187c34684b90b3207b439f8cb48d971354365473f81ca431226ac18903aa183c0b6866d0cca08b431093710e7e13549f08ce103da242c24d884f19b24ac42cc92a903f11cfe99e925d08461e3c376c1fb25fe1712365c66d045a253c4a88ae309f71884a6744b9996619ac940868d196215ac2ca8069097232d226ac66b25021a3466c856b0b2a01a467384b9896e516205ec8bd00c602f4674866116d2203467593832606539425c8cb71982309ca63884e89734c0c9c98cc086a71d1c3a1873f097213ea001c8b70005030e01d80d6817b22f43328adb00c602f49c187ad0186088422381a116520ee41a98b6b15c205b426a85c511d2216465f4353901a4eac34340c3817a199411880c327e50d4621e848281874e0c3328675101a2db461581d50312030c3c793af122a0f2c20489270136108ca7340c382da1eb49c186650f82189466c858b179e23f49738347088a5374a4d40bd8cca31b411094e5195e2dac65c816d0316535ca728ced04422b8465c8a13141e1e3c3df88b11986013e1e084330f96075c3d18679031605b433285b30362210c422888d126623ac9739299074e0ea440081ed0b860d441a9804f0dda1cfc06180bd0d96208a458c41f1162332e36787ee995f19944068ae316da32ec2c8816d03162f3c47e88ff25324d8c2e293a3035e1e3c1e280690f7e026c3898cd898db1994118810718da1e3c6658b6b197205b465794d6999720346658b3d16da0754981892308262d7a665c80d0cca05b4657930929920f0465d4c6d8462041c332925d19962dac6148cb919da05b465781d5086e2464a70840910ba217c94c93630b8631b40d783c529c6026a665d25d101a332c5b6525da67a11ec3df87ef0d9e537a665c1070cca05b465787bf24ba332c204847b267a32ec61594db1989332e3df925d02da19943f786cf2986108ca6f8cbb185633140ea81fb26be217442f92b1078a4a649b188fb013606bc3438ccb29d3162c66c54df8fde1f343d487f1100619cc9d854c3a67a120c65d8c2b198a0d249af83c5013549763e9841f26064b443f78cbb1856191433986cf03aa1cec67087230b0a100c5e78423298532fe9c994df198513560b681a10f5a111c1dc86650f1e1efc3e0870329d218946618cd729d6075c2c78069081207bc42988bf26c61352594c66511fa4b9c94c8b29197e1e3c0b985c4997f06843d68447077219943df87c129d218945af94eb03ae10249894b2991fe4d8c45f88fd25324b9c0d087ad088e0ee4332816d0b8a1e3c3df87c10e061894a7494eb081207bc0eb8ad9165232fc92e84d4a9d71bd43f784830d9e) (ReplayFast.packedGroup 6 0x1924ad78400a99704eca6555c1848e0b343578020ab7f0b3c6f355bd8016037aaddc81114e556e601d95369b8f37046e382cf1b8956de36a95a78076095a6e7cdc11b9e0b9c6e34d999bd617ec2fe85ff0bda569c6cc55b59c520bb472555b3ab62363c6cb82e31b0d56c6ad88dd905d2379aad8c2e505de38b2ad7c2fd080956b636a82b12b5300d412b55978556565a72ad5a905e60bbc72a55ab8d4a1ceaad4cde705ea37caad3c2f31cb55696159834aab470c8c37d8756ab4319f434181390461567e37d8274826319fc33e84e7026216baacec4e70129566e1878482ab331bd413a558980a601441934e01ab12314a6ffc43519dd37466e88e291bb209ec6ff4dd1ab3237441468e00ab330a0413c8de0ab2f1bd402982749c0b379c71682791c0956560198094aaf702c4abd5279a4f22002abdc67f0d060c4415a812d2af5564e217842d085230b2ac8c67d0d0608d2ac7cbc310222f12ac6c437086630f2ac5c04904c156262188d26ab0f012413155858cfe1a0c05381252af5560e0268260ab0310cc21a8c128dd71bbc33f86810e3a1d5a130c6eb04c155fe0ea866103d955f622283b8979f182c5e7557b80a20412abcc6290f890e961bd837f22690e8e1d285e7074555de3128629012d49660169258aaeb01ccab9c8b7106155c6ab8900d070a4422ab8c36f06da3f7239fc3c10e7d4976225925caadf299c5328020aad3188c11581caa4bb088492e501f8f0e0d7a107d569203e447c1b991ee840f083c1038488aadb00c40929456aad70dfc1b490f4aad355a4809837f222155a61b383691fc5559eab3837f06d2444aab3d12306e647c21d5c16307560d7a6adc5851ab555962b885751abd356e2bc858b1ab5558e30d86710f364d3aa24c6732891558627186d3006e12c2aafc5c5252a499265ac60d196928063678a00815f057c0578020a5f317642f2868725f207ea0e4c61d010605dc0e4555d9ea243e417991caaab71c8c36d873aaab300ec06f55578272051c29f55559452263c4dd8ccb14ed554e33886731065554600580190ce6037aaa7c00b0032035aaa6c6d90dba1fbaaa5d54b225e3de417291c8aa97552c7ab82e31e59552e17782e92201552633987390fe5551e1a380dc9ec3551c7b0917905de3ce27b0c2d705b23d82aa3d0e322160b747915545aa8a44b416c8f76aa8b0b7416b8f2aa67746347a182ef21d5201e99d87cd100d547eaa2951f1e7a0b6c793551f85c2547aaa2cf7b22620b648c85543aa860b7417790eeaa873d1c16b8f2eaa83119c113804aaa7f0014008817aaa7b09fc14290f8aa770f6487055398a660372a9bc6db04ad51ce3059472a32f465c1ec83d3231d465e91983d7232d54d619d8906aa67087410941838c16060aa98c413124554be0638122aa5b0d9c8c0552b883a268aa94c24d068627a2a93c5950d19548e1158c6a95eb548c06580c515e9549678582d71e0d548e55180c917cd548606580c515d1547e17990e6aa3b4b9c2c888fd103d546e39492c2aa33446c91094091ed5545e16782d505a644248f894091ebd5456930943ca55f19c43cf92af269d544e8d291b707b2459aa88c84525ce07aa947d28f03e1451e879914705aa441aa87cf33228e0bb4883550da57e1ca41ff865880ff021c03f8020aa170b6c7e8509da13a0d9c8275509855a094aa83d5072a120b6c16c8f64aa13444c1708f22aa0f45f487182f31e7154160c595038c264ccaa7fd4ff2a0646bc1679112aa070b5416d90f4aa03005c0c054ffa2fa459417390e2a9fb4984a2a80d6a9f70934a7cc3bf221153dea7b94f9222e0e0c7ed54f987020dfc80c54f7a3e640341c59108a9eb53d479182cf1e9953d616c82d321e953ce79c916529e30b9487154ef8db60952a76c039030153ae33380cb03e507d666180c515f507ae0f5862f03e9539e2c885851521538e01e9456a9c300fc2ea54df807e010c2e8497792ee23f2318c6310a95537643088db10be19ec07284b7117218c42a6543fa87e2172a6dc85d29a3031c333943ea99f185c33494b1a69e52c49a854c783c208c2a61d351269e0584a58c04102f15166321864508054b5630c92d4a8ab00e401e85d081db4eb4076541da5fa1fca076c0ed09eb4eb410b8215033e13d203ec08500fa0082a04c03b1265173e2e793a2a7e74d6c994c805100f4ca440353e18ca614f2260c1e1042903d626080f50ac54f7617390e899674f74659837306de41329eecfc5211e0e1482453afa7da0f729d6c1dd0336084a9d5c2cf234d4e669f283a693833ff41678fee9047171441189c0a71b10747e443538c1619942c380c70d0e241447e8637118e4a6428d83530b894dd617282f3200d4d7e4178912a66705ac330931fa7324e4a985c55b0b594c2601880d8a5ff13e42a752a98fa61002949c1e306bd1e160cf87848a2b160427c94090a29497607b8214997f19ac65f51f7818e3bba2bfc16d0c1e07542bf50c5817a237a774c59d0d253a6e2258e7781ee085a66ac44f1009332e332818b275933060ea930c997f168c3494cb78d5a1cea65ac663093652c2659cfc906da3ef22bfc1910afe504a506c4b7141932c62e28823071932be5af8c6d9eba0b648ba486990d220d2610c5f30d212d8e5b18c6d184245a41778f3698db0b3c17282e31e79308616b82d91ea1))) (q (ReplayFast.packedGroup 6 0x10942148c3a88ab199c22a45c1831617024bcc60d12f124c63678930ab4b0524ad2558d885a5632ab2c5792ac951ce32e9472874b0e0c1d24b67859e2d9aa4dc661293511ce34084728dbb1b74aec54cb854e532aa93c66b2a4d54ce0ca9532aab302acaac5509806a542274dc2211d353b2631093e8849f0684764423b8476093aafbc16f0c2619742e288df25624c32a3ac60b0cba51d22aec1950ab9577630b95dcaa47188ca9152f58c324bd2ab4c1992ad113ee27d93268abb08749b740b38cb202cc2ae55f583c21a0c3e986730cb157ce10d8195039e4c549c244738b6e125431487a90c0d11ae239846908d641eaaf8c5690b4d57be2fe8658abdb185c334934ea717125c24a859d01f6158a928c66b0d2116862d0938a837706ec303524fa49e476c3af9250abd753dc81283671fd157a61568256abcf195c3f955458926125431384f0a677551499d55e58496547c1789542abc70d9caefd557230a0b9c8b35557859e0b6c8de54f98c1a248a9d5d3ab22151bb633286eca4471ed491154938fa619629f2c435292525de32f856f09f225dc5e7538b89261254045862709d94d767a78f6f05aa3cea4e0c65d251e2f3a467c2af2b6d173e0eb95d688c3118440688130d72233c2e789c0a66718a42db84950f5a488e0cc8606938353244068493001a007c4df95630cc229ec0c08173138225bc91194730efe0d1c7e15223a446107c7e4837d1f8d488e006801f06c23f141ba8e7b1f7927060b98661003e16445e7947311fa1e3c973922306c2290c7e281d727c9173e35c88cf092653244df95630cc229ec0b989c1179e51cc47e878f25ce173c4b7922314864bbe20981d703dd488e20f92d106a619cc53545cf979e23f4973866102e651cc110822713c626440c4949b06fa173a4e0c493092e12542b5858b0b221614530896f138229aa493d2ef103d1d0e1be836b0e85233e24985b7092a296c34087a9267a558c2118a530c16197446786290c0e06140ca89d127d21e3c37689a88307060c0fd46ed82e6075437648cf8926558c529933d08461f3433a800d003e26040bf816f119e488c51093db11560d8451889d126ba076c7e2836b124d488e305842303160f044d493330afe28c422d89d0919f124cab18a53130205bc30587cd092e12544678a2103160f040d8936311fe2f3c2b5858b0b221614523895d1496270631284ed0ce6555a467c8ab0465118635c84931382233c52b880f14fe1a043d4933d2ac629dc911898f07921182911c4932ac629dc2db84950c52181c104819913be28a44dd8915883253e2230ca57131e118448a8a3f08b608ca48ac60f02de06c442292e7219e26ea230c189031611844ef48cf8d72270400f9223131e233c51f8361122a28a41a783c1271655562499562a717263c006801f14ee05fc0b7900c922b1ae44e0801f119e0d8451f92230f5a263c249800d003e558c53b817f0c1e26ec20981d72716245423d878f076a17cc3e0538b82de104c0eb900f20360dacaeb48cf8d722704911898f08ce124c00684970b6e007c9818a7f2ac6107c53b817f0c1e05bc9c583511cf636dc467865b0ce626ec534873b0fde1e3c2e288e910b2012c20e80cb03d5233e20f87d30fe61964a63813f0296233a9c5c98f14ee05bc307801f14520d7c0c583c10362210c9588a29083e26ecaaa94b50f1e277c96884412715488e249800d0b6e007c24a821d1376277c0ea9223147e4c0c53f956314ee06040b986652bbe28a4a5a885d25ce07bc20e8a14abbf107c31487ad033239ec3038db79b5236dc1bc8db2a44708744ef89bb03aa18a4249800d0b6e007c24a83d108260d84ab18a77030205cc33281ef109e4ac4a368a290f5a066430383b508f636da89cc625296d270635c89c114ae203c53f91390926558c52b8a77001a007c4dd818102e610647e451398926558c53b933d14ae102489c922327b6116caef52238812124cab18a77267a1ea43408a570b6e125451f92230c52181c0cc81952bbf28a44ef89bb29f305cc33292dea447102453b800d003e263c0bf89bb02de108c33289191f8a277c1a7846188c228a2902c62927d144e699e801f07c6117c1b149c193821ae4006801f1cf6578c51f83612bca11e49029139244628a41a78a15068653ec4f85223892e12541d887ad101229fc3a383052bbd481623c800d1cf60d0c1838a1513e20ec41268a29069e53e289cca3f001a007c00d801522720d0cae08a1513e2093487883d9222944e6911913906ce4812af2c01f06c21214af284451451579651f834f142a10448f583bf068627c2af1c41f2bc310fc24249c18d72124c006801f00360054244843f088a28fc1b18a292ac629dc0c089bb2b8239ec50a8173069e27047ed55df8ad229c228aca4b0936294a282c0f10a0a158a079c4b70cce185424d816d0b8603cc46f88d50a29577633485d0abb7099c22883b8abb3173425854818e1a5202aebc60f12291c9637787250d71575631087a90fa9574e31192e4ab4306fcad055d1ab9e120aadfd5d12b7e38541718dd4ab7f0b44adf55d19c5a376416b8e08ab9f10fc96255cd828e0252ae5c0052b93003c06d4dd1861e3742259c03d0db212caae3c267076d57160728c18ab8720346624e559caa365c6c382f11b45233e29f873a847b08f446755af8c96) (q (ReplayFast.packedGroup 6 0x350a812d01b204a0e1c7ee5723883a3beab90c6710f364b42a98c1d72a615c7e0b68a86ae3b05b448c571b83b6109c0fe5719901a355ab8bc80d1a0d5c5650f971383321eb4aec5711877a11dab87c3c708ed5b463a38d26a8d3235495896d0a517039495888d52dc6108c404873d28d124d63ce861b126911be237928a9263189449849c58c162712458c60d11612c6e0928b1a89a319c4268555f8cca557aa7ec5b529f9283e2ba8a0e983f19c460f54dd8aee5372495c577125523b630788eca91b1834a4644498f6a1122a02c60f280903ce2b880f2836b01a40da570d84ce06722f1c5e310015c2e27f872eae131e6c83f57058c365c12b83c71309e15c163cd87c6873b17bc1ce5703902620345845701a4e61fcab48c42b085e34622a7c0e52d22153ab7fd6e7080115ee2bd96e2ad8b0f2cb6256fd82de51cab7dc2ed1e4d5be63d587c4adef003435c56f595a201a464b56f38daa14d2b78c26b05795bbe38587c4addb0f8c1dc567d95b259f473d56eb86aa0ed2b74c4970926150ab73c5bb0b720d7a05cc2c701715b96942830d2d9d5b062c596c0adc7235495880e5284307fc0fe85e528415b5622896d516a114162cd8504a98316dca6056e18b16164457f45458a86151427e85aeadbf0664ae356dd81f65b6e2cb96d989fa1592b3cc4fd2cf215a21d9c67f07655b5e191832904e21d3435c56d584e20caab69c8b312215b460729469a8d217942a856cf89fa164ca51532988b24ca2b66c44529715b2e17f8402ad9315ec32f868711f64ac446a96c6976f1ae43ed8bb6ad8f13e4a38c0e528e15b160b78ad6ad87105469248038f9a200ab60c5791a7d23d62fc819711e95afe20e94eaad7b1024a758062a8f317c4a3c56bb882a018ab5cc74717e95ade0b685c4ad6b002c00e8178ad67498406f56b1882a59fab57d3510baa186448b56ad8b16161469e56ab8d3e0d82b54c2db20d95a9e01f81808dbb010436e56a585e6421ab51c6e109615a86133964483b317440ec9350ad3f00fc12954858f1e5212b4ec42b085e2f82ac9c191085607fa254c62702ee12a20abc14d02ae038c2b5854c88df10bcac9446988d211bc83e569ba5624c92854c46b21515a660b78c0cad2f092412383fc90675534419569581ea39cab49c05704e94ef60d993bd25a55a4646e886503f11d162cb8744ad1f1c8c1ff568d8e624d7417082ed22cd5a2e1269118810b02140a65689a7da0f7ab43c05100415a169fe81f0ad07031c24d890aad0307549f84cd199a214fa315c62b03e159fe33380cb03e14ace95981fcacfb12ac2ea53e583b64f92b3dc0c503e112a6254927d28aa537c02254918ada5242b3cc5f50cb11a3e2ca868ea95752ac4525677869a221c1c6567589ee146aa56c0e509f252b40f8405980b2181ab39c0c7285611526ffc4371bfd59c619d88e8acdf13e4b2d54078f6e501a689c0e51a254f362b593ccacdb0dac1ee48358abe20d2469c5890192234cb2d56558c3e5952283c72d0a0d4a362b9928ca513185c944566b8c3e12ec2cc84ec91a7047c19d88d2acd31f4c20182c90e75599e41c8120accb126428c5663918e596ab30c7970f19597e13382b4acbb1fd4469565b8b120324399851aa5674acc08f56598672048ab2bc67b2cad200e3da8802acaf13e407285732c1a07e42ef88c510b959562cc868caca710bc2158d1a8acf166c2b356518f621e32b27c4f911aa228c2ef8064ac9b5934692842f1a75593621384351ab1592e90f8385224d55c6ab8911923d60dcc80d56498dfa09d2b23c199077159161dc83b10f620d82b21cb5700d62a52a3ec04328f912b6aa684acac8300fc12b41558b360552b1fc03f126558f636782beac770bb47b5563982c20d82b1bc6a30d621ceab1ac2e51edd58ce399833901923d6265bc69f196d58c695f86588a3f1c8c16645198a3218ac28f562fac5e10d42188d1aac5f34ec21b8cf8ac5b46d41b791a4a82f137ca0b562b8dc214d2b14c1610801589e2f885f307695896072854cac4701440485621ac424292ad3c6df2b4d58867e881ab1d3d06761d883b9033a0d82914d1bd24521d94916561f83123332b0ed56720423f94b0dc367202958662f68658a5371b5c36c85d481e303c494d56178dbe095ab0ac7cd0fe5584e058832a8e6b17c439a546588464cf2277c4f128ca13ba282c4bb0a0958460298094ac1f15942b484bb0b6112061a38480894f186425355938856109c67d528bab264a2c623560d89f203940fc944d0a99527619e8337013547ee316949c87af440c5b3917087ab0f548cc920307ae48d21eac3d523220f4c8be43d587b20f548fd560b859a1a7473d5609892a16dc3035607860e0c0c405560585fa0bec1dc5147a28e581417382cf234558168f482db22e9580e7ae85bf1de9466eb0182ed05a6466ab01d1d905c245b2b00c5eb0bf2072aa4bc5f1292d57fea7782550dbe1fb2afecf011de20b9c77a55d9849209141db51cf8bee16e41b083b6a38b47148e785bf20014a2e21395d8963701440188094936b16242c28571163501e62d98663118901de4da89b70041000603b800100f103fe07f928a8983115c260526f88ae49ba610c215042e191461054298b3650a2afdc429084a2f82afcc1a108ba085a458c66311611aae3558245048e1ac43ab8324abb3) (ReplayFast.packedGroup 6 0x180c2fa8a0b0566137438a44a38cde128c29e4c1dadce196260dd2bf0e464af4166496792ce2ad6409806292cf119c0b586610c26069c4b38423156a30740eb93930826213c429889726c6170460d93832e0a30ac613817d00961f2c491966d1f8d2ad623381a7087a5c8460d817d00960f047e34967af02259c99e97052e4230ac60d873f1839259e233816b0cc2069c342817d00963f1c1e083cb1836026c1a48ab50b22249c4b38c1caf03119c0d3978100961222bc0c4830f36186c9f487c71856306c39f841f18395dfe27b965aaefb0d9c908577b8b720d82bbcc2b3038d0806a6e8200aeef5274031833306722b228eacf0d02123a4a8e8d1d123aa1d648e95775916e20c403852238d02488a934c19724d15dc6bb89046aee70b848705771a0ce0b64786576f848a091c19348f5832623d2a11c66d0d19501625b86770c2a16cc0b68665280a06bc3c78843109223ac46087a128464b4a2f4c8590bd15db63788a0b09ae186c25852bb8e2a1eb495d576b827e04a41084b67aed62da45b39168aed743e489882d521cd5da6307818903aa05cca388a8706fa1bb2bb3c61b0ce25d52bb2c3bf049a107488c5761a96a4b6c902575b81ba19cc930574185260a1c86b564b8dde1c742305025a2ba09ec89648f3a04a23ccb25573186e20df4b7ac38722115b4e1b88fbaad375a6c1b5838122155a6e88c837523d555a615788b4aa67058492d843d06c14c4e0e392f3292e4cacabc93ef03261b4480f97312ae149662ee969b109d48163329312964318a4a5b4b1f8832198496f4b0f804e1afc26585bf093e2c16b69870895f30fac1b04aeb8d920bcc92c4adf8f5a0ed255ec41d28e11a3e335868e8893259458f975b160a1124981880d16412ab6979940b0066060254ad45b0809259e21e841f046212124b2caad12ca107456f496588925d6c582841f155a4c9c1158a9502d605f44b28aeb0782406a4b2c4492eb62c1420f8aad264e08ac54a816b02fa406c1e596cd15a118fe0cc8445043a54cc24482172e7e0c142f883b888935d6c582976108924814590863f2de91a56ba082168c7f18a40cc87ad0cfa123c11595692e9a1a54abc940b0df218fc26c86d114160edc155871488935d843d6975b160a2be4222844904ce0ee40ce83b10be61e1c3e34449aeb62c142228a9515a20f2c5878a95155a05f40b5901d0c4a1eb4bad8b0512ce25943e387c50da21c2c2248b21101a10d458f8abd1d0708949934b0f952a2b441e58b0f01322ab40be816b1d055d8e04c83cb1d055d86bb09763157a0654bad8b05043a18a499581cf0066060422593acaec72bac57c84310322076cbb08aad03f62174902933527b22c82bb0caeb15f25d6c582896712ca2a541e0818b155a540c39f8b1f09f62c82baec5850d0d5d6ebad8813163d5d6ebad8467101e5d74590575f94021ceabaed327240a08ba496c92d0d715d6ea0f880f16415d66060874b27d14816902896712ca5d5e3d4874b01815d563f887bf0f821bc497e4081832e020494e56f5901a2c7ab5dc7370fe54c7e0b583c9263d590e0b58efa90c70ef44319412a4fb49f40ec53a58d9e1efa854c1a108d7084c9d2821888d342a423584692135516e21f82cca537103cb5d4619a53617549a885390c32516a1c4c3891f9242d41c1909a87130e247e3837d1fa90e261bd8389214d55b6ab68b0fadea01b40338b0eaadb590c5c850cb8a1a132424e46958c461a52861c14301b9016e02e827500b6181a860d0c10ece1dcc86550c1a1861d6c86051fd8ed21dfc3ba9252a26b003c0038094a22f41f413c9062a033445c8fe956d070e0db480c5117aeaa445c89a83772215445e1b78389222d5d567ed8fdf06e23fa2ab6d1fd201e0dd481851fd87160e141b991fcaa87003c0038090aa3f547caa182f505be3c7a43ec13b00621382074c0e9106e21f2a71d4e32ada13b245ec3c3117950662d29418a71308a49c44c6f8c2a31baba9c65f0b0e5042ba8c7a30322076c20887cb069e4df2ba7cfc726964232ba6c22b271150eea1d88b0ad8f235495881d52d8d13beba484ef0b6124f649e8afaae9712f427857498c4a18842d857478a0615a2ba2c15f03cd5d0e2b79472997b090c12282b483e7146c65e81f2aa6b54d408f55738d82132c000957309394d8610e81950f524d82ba0c6292e7f073c0e58051006602bab9ec21d09115ceea4780890a6a0ad2b9cc44b09115cde2dd85b503014a5e3f59296ae6b1e1c1ae56fb83b606442188200847b1b0411e9613893a5576459886ca43f5574b7d45e58bba179426951f3ac260b32395c72b05993eee7dd911723fa0de48f94fbb9f7644d41b3921e9f770d941b691269b9703947dd4dc99b92372c32c56f784865bdc73d57338f5a576a38fc7230e3e100ab98c0351cf55cbe1f5972b06c2005cb055121a1ee448414290d4ae5b3f741bb9126aabb5cb4aae82e305ca3deaaaed72d1eb20bbcaae572d85e20bcc1738f50adf75cb4b7d8f2105ea5572b7dc2eb2df55cb68818f2f05d244c2261c6fd098551c60b5891898e3235495894708aa7057c0bc41ff83fe07f42f285e70c6e18e42a98c7110014f0627c857301ca199c06381d503f2153c42e8861118e20fc9e0572b8012001c1f582cd0d5a0d82b94c0250d7a144cb93c4cb09395c9608396e10b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x419601a82529f3700a4a8490449b9b0acc27191349b8b024c6e1c00f01ad20ae09d86c9806244d406b45cb8fc21fa493080d68053092c05087310052128e1bf950a82b719cc29e402985ce0b6c83382f31e1600a4748813b006237143988dc30dc2037406b8017030205e4337861d24c2056c29687e1269d056e16d82f31e1600a4748803105ce419c09d873101ae03742809071094644d4159876f211500a616d82f31e160b9c83386c90e62092c03080291b9a056c050829310563f0401c906520e213247cd80dd01ae005c2808381030214f42e59076a0cb00e40a180dd01ae14c400b818102f218740e7934f0332407c1b3906895870aa45614f9b820e04a40a18f9b20e2011caba90ca9b9b0b6c1798f0b00c21cc44158fc120ca5f046e65065807a173436e818102fa064c94e4e9f814e4b1a415c24b06fe028240bc0750002011c08394a51f35056eb5490508143412c16d906a8047096459486df15b252fc13b8023008600d441597c31d3e55a4150972920ea3f4485e97d1218e5884832823f01421234374804900ea20a434b88172b0e056c1ca82c3212d5ca61708fc120de41cc835905d09965ca40d580491e1322dc4188074905709dc77797bf1e323c54735956905421b1c78b8f091e22132c02481ab00ea20ac459873309395f1ebe38f131e160b7c78c57cba08a415c16f904c9b9b41dc16d90cc9b87370c16d8dccad5342f416d906eaa17542c7e0508ba0e60b6c86346e18dc20bc4b5446e1a0ea0b5c85846c18d821b8416c8b3305e641d43f397c120ed1b06360908b2f96542474fce9f05c23a42be5d08b0db6095415787bf21161b6caf486c11d220b743f38e98abd300d4af446e18d82422c5998e8f208a36fc6e082e120ae1b8482a86cf05661cec1a587eb0f06107c23c92cd15ea413c1ec90488dc31c0c17097d920ad1b063608b332f960b8416c90570dc25f663f387be8dc30184367873b0fce1c7482c86e127725f643b39052afb34c9cba485b1039e137cab1817c8dc3412c03086e11f795f5e1f692ccaf971b0482282f320ea2ccc3f390770d824114be0c38120d52cce599904505de41b2599c2dd05b24132360c6c12f8e58fcbe082dd0d8201847e497cb0dc3071c59946c1af821b84a3e908b0d761b043f397c9aad21efa360c2e128fa009403090bd2f9255a412c9621218e5f4413b82a10d824194374804926bf1c249af8074af930b847e8947d217a5f2486657c18dc251f484597c10d7714d435d86db2fad5f0683597c10dc251f4837806121163f040e381ab2fb21f9cbed9076afb351f483790752fb21b1cab4825904ee0a8458257c1af8e58fcbe5906d00c23f040e381e903565f02599c1ab15232a4406480cb15012a4654880c516655f6e2df844901922e52becc061038e41d47e0907720d641bc0d585130b7e2e52bebd569004a00fc129827705422c1417090c7217a5f4483286e900921c244888913116620bc24e80c900e52c1683a907320de4174b9484cb0dd22c12beacfc120ee5f4e1c1906a8dc31e6c37057d1a18e132c85e46e18ce25abc29a86e12ac55f3683982dd215d5f2e83582dd21355f1ebe3907505ba42c2be3c2f505c241b2845d7c701ba422cbe697cf0db65f2c29a8043006a5f4c1698fc120de3a4408a87e720ee16fcbe88448afa7037484597cd2f8e5f4c3f38f1cafa7037484597cf2f9a5f2c0218f152f8e1b6c29a8eef0b7e5f4c19c8448afa71e3cbe8c7eb29c15f3ebe78f0b059e3c1abe7c2e505a64112be6d7cd05d20b4c83657cd9e260b4478557cb92665f1a845c0dd2f8e419c78682dd20fa1fac78682d9208e0b7483e87e70db614d47e189332116538402190812f9316fc22480c501923002be3d7c301ba5efabe2c3ef0f160d82be1d7c305da0b8483357c3a0ea0b4c84357c19502032459957bf9e1a3c6416a8f0aaf7b022493d57bb81ca07540628335023e18ae41c883b18e24b9c315578b811e0aeaaedc1992bb54f0e9e18476ae03109c0ed978aa9ab107c3e983572c1e19ccb8054a38c3e1664a6a94a2a843235c42e9420a88b1894a2254b78c4a1eb4a5b57adaf5a22c2a70c04329c1093e127865711555ee607b95f8af6f10ac1e1857eaf6b19940b68427081e2462bcac7ad0c525e549f357b38f524fa43e6948b0f261f143f9871d290108060c887a3086e0802bd8c4b70aee1542292c6710b6a4fd43cd95630fda01042928bcaaf5f1e6c30d93e8af5b237c46a9490af57108ca28c7a928a15ea611692a6aa070f2ca8156ff8fa657d420f84412dfd5e9e33296b692a318dc4a852d782d64b5c0f557a582da183caaf536f844a4dbc2f98c6aab9300c4ae48092af4719ac2ca853eaf4319940b681ec89e71c4c2794ee78f523b9abcfd3d703d531ae1128c6aa51b199c063928caf3b115ca18579b8ce21962a4fc6230cda1a343cd956327ea05dc9f787bf0f56505c369852b293d5e6695894b2af2f08a499357959d8a1f02bc9c6292be55e3e1fe978f08055e4601a81c6af1f078c80f578d883a526aae9c21f2ba552b60ea80c70ae652b23eac44d0c521f52bc5c3c902de2a1abc4c0f709815e1e3128714af0b18949fd5783a8f24fbabc0c4fd250a12ec29f812509d913ce31284f2ae7f02bc0cb973eae4f1b7cb20566d849209141d84c278d825c9a2fdc5fb0bde) (ReplayFast.packedGroup 6 0x28421f8cc318eb0d3cba74ba58686026a437c7cf10de32da293c5270e9641548404967a11a31d484d4527a102149c8348967174941a62338447034241dc2de9068a103149c65c8c292e0a4202842c44706a21f4c9ca841f03c25b2a840c4470342119c83bc04b20b341749d68489042e0c14b2245278a4e32e4233970500962dac674874b19da4174661843520d610244678bd48a4f41642939068a0e710d4a3850698e965c144068cea8a4f119c3a585bd0cba012c82e95c320de41ac204852720d227143c787c70c4a2034a74892717ad41be4068b6ca0d71114242506991be23a4958885929362f5c6648bc8a0cf225c0e8505d883e10f424250598e9641564068cba92cf259c59e45278b7a149a423c6d11f311d2e3a5881320a91d2e3d4874b108e33a23a5c7cd0e9622ac65c94e500c64114661840b077a0d3c5ea8173084247ac9a5901a9e130f0c0c58adba19e4c8c9d1474b942a2844a45874b15b5309e0158c2695b74cf421187a91852411496c93ef19d22b6c5b58f0900c64e0c65c8bd5078215fa82ad4c900c541461139486a08b1ea466d41a5802a007c0d29608a087062c1e18fcfa78631ba7e0d15b052245327cdd7411d613e663d4941b298a20123eac7a90fa93c2e35984609e13330c614970119d13ba60b7943a9d9b0754307971e9d3b184c2e04e93a5d251b266ac217042a181432b8cd49d23006c00f81e729813a3e9ec81d70826227442b920497a753bc12c87ee93f3019c38b49f7a95611da4e3c22d1dd1270e07294692ccd06ce98381b2919f1994b8e48b78cce52b243dc069280920b61a79380905733b45b58cb917aa1cfc66145cb83aa2a1a2afc5db26f9149e0b7816b17a513362b7881e87d3197c34340e993f232ec4fb845901d1078e4e189c701d35d5c210930481cf1e0c3f640a182ce05bc9fa8ce880e3059c0b793f519d500a61f383e91dc5008e02692b501ce20dc43940038a5a505a000c02900460b842e58f070006414416a90470e625f2c0008071014214dcaa340a1807a37046df9261068e035a038c479209e107c3e78347093e414c01e8e9f1f32124c38c80d70ede005c00c905506c21b4c6e6872520923a3c82c83d9008e044407440018052008c17085cb1e0e000c82880a105aa411c39897cb007a37046df87191d3e01c42108f99020e04ec0a183d10fa63a3c829804701d24164415800100e6554c36988b680e700f429340019f320f4402380a507da078c1f39049209e0e5c162887b0abe20b412e9043099a01cc0008027034e05e47de48b78ede4152418c6590f9a4a92415c287105503a6052854901d20b12266c4c5099a41543698ac290570c1c82145cb8006008c17082d513fe420478a85cb2172427c01d8ad9217e050c36283831f951b1601d8ad91d21172e1708f1505aa4204467876f2175127e0a1852d01b901c601e80dd0842035c29b87d324c1000e415849f00460b540148e93208e0284001807120860c1c3ad9058847f011c01586c70992432c088977480e33ef40d582e11e0e0b54823802b0d8e0124143807120a6132478490ca80e33ef46e08dbf02860da4824807102b30e0c82d407181ba148c29887e10b96196400483ed0dcd000e0148e9300460b8478382d5208e20ac24f80391d3e3e6402380031b8200ac36384991d3a069c0c085bd0c3a056445b88310ce24d3c3f094fd020e050c03884c920a5056601586c721961b14250400380561b1c246823f002e056406b812902863e6482980a5008e000c8654e9d807200ac246823f02fa4d640bc85bd0a12005c0ac84a101ae22dc0948f99014a529a749c82b00c21db424f802305c20b5474990851e2e428c01d8ad921923a7429a869f04be0a84766836b21293b360b0925b2c7205e41f194792c8d3a7601d8ad92192428c1c18fce9d27008c170873110ee55a4bdf482b8eda008c17082d510563b347498e6b119e3a72766d5ad2a124212415c0291d1e00a43b6905500460b5482382e11e0e20ac27380310276126439880dd01ae02b40ad482b856620aa748c0dd01ae14c400b818102f22c1630e934e9223525cabc42758276014ca658275012a06649bf481782760372362c5092186414a35dc0310276529224fc02305aa0b7c01487312f9641f424f82ad055e0a8474c90af20c6132c01587330479127e39880290d765f2a011d06b00524114398849f004641dc129803f07063f0235dc25f2f8d127e13b86c520de1b1c35d84c5005241143988817004655a4a8482a120ee41cc748905d0dd22c143848b0f1e1624447e0803b093d205e01490450e625f0c83397bf102e52fa362c02913fe411235dc029208a1aec4ff906e8d771cc401490451f361b148348277055e41cc35e82a120ba1ba474884cb0932008c83b8ecd007e1aec3848f0b1222127e459849ea0d300a4822969f0052411412c97d49d9b5f4c7e046c58052411439897c32f7e00ec1298029208a419c3628535102f1b543b89072893f00ac265849f184e16f42848181002e4b2a362c029208a1cc4be197bf00763e6c7488fc10d8a41bc48b96a30a6e59f2362c02704ee00a482287312f865efc01d86c5116e20c483581ab102e132c83988778daa52fa362c0270052411439897c32f7e00ec56c90770d8a3b34265887720e53e6e01490452b5a41cc7cd877120cd)) (q (ReplayFast.packedGroup 6 0x1fe4462407180e2203c1a98062904318549bb474b8cd65d322a6d4df15b1078e30a806926f106de332939a81d33b3423a88ce80e301c407481b71d9226744cd9756836f2f5c074c35300c601c4310867d0e9603a450c8a1719c219ac9408cd9036e1efc3e2878f0f361e643c985f70f5633ac35c92fd0c1a05cc20c84ff282a4fc20dbc0e900e21d2c67086210cd61a342d18ae306a6018c0db856b2a4e339c9408cd9142e286438187110e1a4bf40f187c10fda1e9c93941e3896e1e3c3cd8ceb0cca18340b984190b8a4fc446f88e511d218dc46a88c110b21534969810903d503a63a5835300c601c43108ec90f521e3c3e286d1264e51040db933d29161e6c3c9870d0846078c07497970b46088c5b28cdd11f2308a0f1c0712a4e1d245018a050d7103a61a9948b0e7a01c431087a90f8a06dc38994410ad63b243cd866d0f1e018c0f180e915ba259425b86650c1a05cc20c85c527e2237c31b934283c706dc0318a071412334c67197b30c1a05cc20c842127e24efc0ea8c2481d31ea466d80710f520d4ca45933d00c61084639946303c60c8407480e508320ef47d644c39042130a3a5c50906a601c43a58c7515c6510433681b72f2e16742d28b6d19ce3364079937319d531d60388ec90c421ea43e286d10a121f34336948b27621fcc66d84208e970d4c031850900e2188408383410b121d2c3d487c5288206dca4587130eaa16aa3a5c353036e1d2c5b68c7501ce33aa63ac35300c62b8466c8713296e1efc65d878f17ab0f0c6654ae182da01a445896712a5d1d2e1a981b7142e28640318071278a527c6158ceb03aa031ca46891519b252dc65d452783aa575a1d5d2872bda1b4c26f871486a701c423393272a46149a038c74b00e218a45ea93ef27721eb43d58353197232ec1d5822720a24cac9c3809b077e2b840b3841f18ea3312570c7bf129e1c521d5ccb907561d2c9d44353875620341a98cd700e22f549f787a70f5617f43df8ae10c520eac3a58a19142e33ac338956327ea1644369804125fa39ec3f694fd24e63384a0b80c71eda3e221a9c3ab15c2335c5ea86610e96182c0b98cb910261644031868711fa4b9c1a992ef2b850d4e968841f0ce60d4c6704cd787561d2c4068ae297ab2b841d5874b0f1e1e6c5ea8cb915c633ac0b9859128e52f563cc8cd717aa1aa43578f0a99af0eac3a5880d142d2f565ea807125da1eacabc870b07561d2c66b8cb929d1337e3208653083e1fca66bcae10f361e3c1d5874b197233ac614c17328e52f563cd878f15c20eac3a58bd50a0613fc6148063102233ac6738ce102e65d0a614cbd50c821f4439087f3083e1e6c3c78ae107561d2c65c8ceb18523312661c1d529364b6c0fd4bd597aa32e640683aa9853182ca984bd58f361e3c57083ab0e9633ac0b98bd50ce633842c2947297ab1d2c1d58ae10f1e1e6c6758bd502e6271494c88fd11d2216430587d10f2630a432c8ae1075601c43a58cb918560774bc94cb98fa21a94330949b0d0e10242c287f324e63382614c74b07562b8433080710c5217e42dd95f31856526c343841900c6089c9c394e897ab05cc4e2929911fa182c330867f19ce15e43434ae187561d2ca664a1183aa031c3d194b5032210dc42e885f25ce2244abf8455111f0dbc1bd83a68c7f139c2d843ab9b7201c43a58bd50c7e32e46768a1514220eac10e822718522b8421b819103aa52d442e92e7266a4f6466187d3083e5c84674817324ca337c33992d10fe61e3c3c992730dda1eac30695790e16335a1d5cdb90c7e32e43a58ced0756108c2198485083e330a1d5cdb900e21d2c5ea86290c7e32e46768a1514220eac20f8cc3069e226439e87690eb61d1c672867f111e4d2c5d287e70fd64fbc3df85f70c021eac3d394790d9e1ae401987832e7e5d1a5d2d1af08f2480a447c74b19da18fc65c8db900e22f541d5841f198622643ad834f27ea525c67493ef02e65cd43f39014875736e431f8071090a223c6e5949726564fbc3c983aa911f36e4245863f1972223c1df8ba491331e8c3e593d911322002447cdb9111e01c43a58bd519da18fc65c87a3262641dc661834f082647aa83bc55d185206441d3909b06e20db48538b292095223e6dc80710e962f5431f8cb919da223c449933525d24f64661855d296a30a26e5d53320de1e9c9f74db98e9641dc676463f8e9633b483b8bd5142a01c4508863f185211140cc874b19da18a43d693e72e0a4fbc56f83b90dea1b44674826702e61c546e58cc30dce1be421a85bb039a36e49e44dcb80e21d2c9f387ad27de1b44222819907721bd4133871515be2854508863f185233b41a8841f16a20d1c18283070ca2192c32a8ae129aa136467287470afa372a83bc80f00c541be3c3925aa0d311142445055a0aa46e48ac8279223d415682a90ff0502436282ac27b051a45425b5c60524d6023c759929e8aff4c8c0d740718e9601c4031857f278d20ae446926c8aff2ad4038c46700e2149e02580e78ce216d4ab1879b27ea1efc96c84930da60104b5a85fd0f561e9c2a986b925fa039a038c527072a1d2c038841f10561d2c8378071083e149c3a5880d17ae3314050c3c12a0901c6293874b014241bc4068485084601c41e08b6b2e4211046758c2b0afe2f5a5b5c3c1072a31d4ae140a1890a149c1ca8b6b0782) (q (ReplayFast.packedGroup 6 0x18844e8898122b6261c4d48a2114a629bc5258a7312ba088c9b44a73831615f431094410b3e21ee43d8a4694df0f444c38a53130226a40b6862122b6288400f86b306c600340bd801b0a1213344ae80d9018e0d3c77b44cd84464c9a03cc40b02fe124c26695630cda51042b580791302294c537895d283226a40798a4694df124cab18a530cc6062427c81db12c2153c3e487cb0e7a522452d4079a64e19b4249956303b607dc33e83d1045a3a443e487cd14de01e451189650cce258203cc4f903b619dc331807912c22174664896e94df13e40ed86771316250c4c8807910ba4f92530c9bf14f603cc53049618312595a266c1f70cfa102c1e884932ac64c9c3369441099a24fc2d1894308923a444a387cd0cca25bc21a9768927f292c1168960899b124cab181db02fe003400f801b002a13344c2956f031233344d7885d0cca4e7a266d281099a51042b5866d0cfa076c0c48ccd10be4d8c07281f707a23a443e487cd0bc626fc5318b6d14c1178e432893f10c2236c3a384350bc61542266d28101ca51042b5866d03ee19f41e88983096e3a443e689910e8e53649f2440b892613345398a6f03b645445438db712f6558c3a1898b030a4c94205885d25ce48144b94db7950e454433e8a7307a24ccc3368e910f9a32ee4078a2c950f13345398a6f22a22a1ca2097970ad619f41e8866d1d221f340bf880f137e25bc20797bb00e12a1e1ca86210cfa06943d4880f132129ce40984cd14e6263c4078209132129ce35786b30d6e1aa435093c508c129c610d8cba94df204c1e889df0cfa19b474887cd14bb203c4f149d7aac6276a239c19508e5133635986b70d421abc35484cd08c2069c4c38a6f14e21a144078209137e275c52e4a71901e29ec104c7a9041236da537c685030a062c6db87a9101e2972266c80f07a213348a8867d0cda3a443e68a632f6a26fa2b7c6a108c10fa62b783e8899b05fc407849313c61f34ab1868113b60f444ca8e91219e19b433992e713be275447e84cc94c7124cab18a7a946f124c51b4a5d94fe28b40d08742949f1d1c7e94a37aac629da511c493001a007c00d80152ac601da4ebc3c315b5082699e8209264d26ce1a7842523d9261e249800d003e05e4aee496383aa4d149f147438f5a36da2d0c7d30b4105fe3a1817f149e1abc35986b70d521a84230880f0cfa29cc31093270f9a1ea499e866d2c12258c1048e9092c74f6ca2981a48e8705fc52784930e8629c433e896313ae26cc99995631446245453749638e864f14538474382fe293c24989b30e86288c4088a7308e6558c0ca8a6f122a275a3a1c62902fe293c2db8495244656ea2d0c68303c253020c1d4f72bd60da41b9912682ff5554537817f1446060c0cc93b9130e1e3c30785a1150e28da2d0c17f1446060c9dc878f0332261c52e89d72aaa29bc1a889b301460d1c4b1418394ba16840c1817f14461eb4aaa8a6f0d5e1acc35486a11b6e29c43a18a37083e0d44b7b834714c51d0e0bf8a230e8617b43e3878f2aaa29bc3d68db714e2182c543d53113651d0eaaa8a6f02fe288c3d68db714e2182c52e89d70b42060c9c18a7309261acc00f9333130e05bc85e8a3706c2076c21a8adf150e57dc23d8742a17b0d441a382309b6f19f4310960894c71a144d9823102e636dc9994a5d8b4205fc51187ad2aaa29bc24b86b30b6e007c2239159044a068492e89b30c4a29c456f896302e629741b0858d28ea126cafa8a6299cb068456f45a1a64e29c40bf8a23270620345394183aaaa0034672417f82fe29c40c19523130d060eaaa8a6f02fe29c44d986650c420e5430785c1108631ac95889d7219242f4bb4417f803e1acc1ca835f2aaa29bc006880d14e64c0c51b834f0306261c0bf816f078240320c1c80d14e64c0c51b955514de4d8423989d7030a076c21881830b0a162c2c88a6314ba16844b146e18dc25f2a92ec2212f7147ae1108cb8a2b71eb48acc683034258228a8c6b3229b1adc35086af21b31aa423050c9a6064e0c51b946d1445431e33885d0a17f0754a6d94b2a17b29cc21b8a22a177193c3248606a17342e417282d922d542e67a982cf1e7d428e7928f3b05b63dba84fd5350d0d427620a967aa12b1914af3508b80024292840c2672575249e3308926a0ef093487b41e38312078a58cc0cb018a2c62828c14101b93eb6133834a9f131e1cb9a86e7033a007c93b4f6d87d6582a78bc31509053ba6be68f16836718340d988b09cd7042c7354ecd9e9e3c941678f3a8a2f232c28b4dcb81ce05f26dcc3c119cf05ac7e34ce5803e0602670d3110b893376753828321ad3366ab3902099af088434180f72f12497474d834719a619440ef85f30c0a016c35286fb059a0ca2669c22101ee5e2492e834706460cac0ef93d099770654bde4cb98882107c2424c758f361fc2571cae327be2f5a639c99b045d1fe603487f8984b09ec8dd4c238f061fca5b6c16d10412d960c5834f261d2b760ca821b24dd286684e9090942f232428d4a09832a03dc1084a07832a49ba502c03926ae05ea501c189278126760b59265264620824cdc1a10f5a50e247cc4b70e8e0394a6c8ccc8c6701a40729379285a1c0c3e287a129ba22e43198ccc918319b4bd447f987923ba22efc3c902de4f8a1a9c66703aa19e427c85732c1a33342a785df10ba) (ReplayFast.packedGroup 6 0x194432b81df2d1e17cc3028195033e543440595c106560d1c1a18c2101361294a2a80dd007a14f42b593b90f1e102446f8a85153a575c56848df91be2d6c4068b5891bf102446f8bc32dfa2f0246fd5d71952456464244a5a57e180c2b484a50a8316b486044a58a8216bc252854291470dcc537474386e60e2c1bf91a52e6a47022e5c1a12c89157e7e1934b20f1153e04492b6890318a410e947688e70604010819712510fde209834f0862076c0c883c128e2172c316855e86a710fc24042018cda1a4ca118623045d0696062811e82ff1814a2940a38c0a11aa03cc0a308e645440d2899500f2273498189e302fe0034357801f0d5200543ab8747040219ac94097a92e9a274c049894b12ea261c0bd806913b605b4746420193aa265499395230cda25ac96889d7045a25d40e9878f2f4a252a0d2c47300f2028c4e689d1208a2972051c1a512b20804051904514b5028e100895922a24c0c4df93272a4619b49688a63045a26443c780a312dd08068a8866d040206948a8862102fe1a34aaa8a5306a64e242d285a3130226a452380f314950d4e0d2820122a21884346856b2aaa294c4ac867d08e605fc006801f00360054082895d01ca25ac4c789a90302074c999866502e6288421b8f952dc60fdc1f3884f1f223e4c0f682dd00e108068a8862102fe5ea4ba6868d130e15ac10089b712ca262c0ea818906a64a0447c8a5e86a726dc1a98a6684034544310868d0ad65d34bd4817f040225cc4a380e50e8626bc3a3817f09f206248a889590a9e074c4b54743928e25cc00a8473003604143fb915102fe003435786a925021d5c4d580930e8e01a473e4201801a4544ba6801f130e05ec00a97a9254e1fdc4ac81a502fe1abc3548201128605b43a1893f25021d1c3ab809312be3a34036894d0686241a3a1d7a92e9a250c0b6860f031219940ea85b30cee13e43a1885d296a52cc4aa848f0f1e5adc46f87fb11451d0e94c8bcd0b890806332800d22a25d3400f898702f61884346856b002a11cc00d97a9020a25640bf80e504021d0c27c96c7018e52b441c88c9023e146c17580708e8726145e680a2840305fc07281d50fee454435786a925021d5c4b0898311f2183410081850e8625ea4b0c0e502da1d1c7cb4959834a4544310867d08e601e40bf8a31134a0754a91897d130e28ec307866502da19b4bd48e910d1a25643e4856b12c2283451a92811465069603c81a5101e27c4a318a4293e3203c8a8867d034a4ccc233847302fe41144c789f114d628562d1944093e32644a2085a5130e29824c7c22f264d25ae33e84970b6e19b4a4941a580f2069450e9045197521ee0ea81fc834b4544239887b034a01e44078a42834b188433e87a924d6069243dd0450b52203c48a8a628b53203c4df45a1886e1e8c93c94b488e74b1c03c817f001a125c2db801b0d421a0c992887b0b4228fc4b58a4f131e11cc9998a7f145210b44dd95f514d203642b980c708ae3e0450a85a9150e27c412b824d1e51293e96393250b4201e451f887b08ce069c11c89bb034e25ac00684970b6e007c00d8a370b7a05b4afa817b14d203648fb4a0781923e1a2d0c87b00f208244078a430cda168243dd32522a218846358079146221ec503898102fe0034357801f0d5226a44c38a5302f605b422b945114b61d5c527487b92ba05fc2be862122b6288403c8a31001a007c00d821f1302261c0bd89a90316294c0b6887b2502036452580c7260a3bfa43dc98112ba188443d5325a64a4c9c9928079258e5e2451f53258446454298bc08b253d0fa6308949111aa0fa2483c41f17a10476483833b02394c4e226941aa5a71c1c969530f883a248a983c16d11794c1634485a0997f08b465f52c78d0a454274dc5f31d354a761138488a2e7464c8b982e321e145be8c6916f05c643aa73bc21b032a118c73b528f84365ee293bc223197d49be33396728adb13e42b686672cfe032ca1550c78c3a431a936d5dd165257b2935c6810cda1f349e28e90a4bb01a492e8625148d4976249849500c201a4b838a46a4472354bd8515983ae198440f80c5082a4a3a2f1c0e50f9615f42f14cd583b6587a227c44f044203dc66a50cf87820d3c8f84183830653dc1b583752e590fa647d83e8a19308842259316a17b558c0c050b980e25794a8f4fd388f64cf26dbd0b921f643a41698f28999f17f43e04ccd9f762db4b7a969a96db3eec1be969a950f023c389954494e7333ca594a6f86fe42324ebc49313ad288e88491a5059e45da418c8311376199451b407980f24542418c6610cba288a402c30b1009102e32b87ec80f3102c0bf8079106229bcbcb895c94df29bc9e289d094df19f49998a2107a207dc07296fb0cda5104748856b0f921f342f18a5a9063548c03cc621081605fc03c8a6f130e20c463589da906305fc03c840b14de20c453984f90a1200344c3801f02f619f41e88677003616cc3319327044a08b44ca80d91296075c0b68573018e499477f884f0d12228c3e48e9094e718846358974906305fc205807914de261c5438831130a29cc4ba4a8793b6299c539c22526c920c60bf8079081629bc4c388c1001a007c0bd867d07a2125c2db801b0d520054539866b25024a9c049822503ce26544a58e9113a605b43e680691062278c3a38e8c94e7188463589d494df)))) (q (q (ReplayFast.packedGroup 6 0x46ae0be8182a2e3305c406933d183145a61138083038d25f64be94b48d2b08740ca8695281945661ae97350f124fba8a9c4fd25f501fe03f81c6823b04745e751218c42549a7accaeb220645c416c8f58a2035a1423b49b3877a26ca86fd74f20960dd485350dd88f24cf21ffc3ff2c61436ebe197be805b0bcc01650cb8c0a17c40a58149039d430685182e105e64392844d2612595418639c8542a06340c483091b306ce441a830c38106d643d2818d1c121ee0dd48d24fc1a35646e41b591e09f7752043df4f97abda27ec9444f9588323e4e0b98f91a40a3e0694a88b09edb1ffc2388d069eab0b6416e8de49dab1a6cad54ed38f261e32768c0711d9b000478c907505b2415a75bc61b0c0d3ad61e48ce69d5b1b5415787148a7f19cc29f4e938c4a13b2731d19d1f0e0b6489e4e1f80f24fcc3ab4e1382d605cc7098b4a9c3b225c1f04e1b8eea1d6c8444e19848a091c1924e17909e1774bcc4e138a262dda707d36d071927e60b583cb13f1143e2878eb09c1705cc0b58b8a9c0f001ca174dff85b2018a3cec61b1ba61e743de4dfd82de2fda587cb0f0f8d374e36986d1269d144e218851318d136ae1bf910c9b13075c33389cd109e4e4a6bec22703324e1a478c66111e12c3e36887c494df1bf435c450f8a1e457a514c2710339244e0b78b36921f05ac80783d91fe524260b5901a9053506411747c396c601c235fcb6700e11a5e2e085db16c9144e749889c8a233b0414591c88a1f0a5c86b42a18b765dea131c6290f8d01d603a8a6f1cc5033e2fb85f9076901d62878510804f37fc6e980272b5a17dc2f587c4804f383c6ff8dd3019e36ac0138d8900762b641c18e1e804f37fc6e989ff004e381c6be811504c638646ff8dd300ea033c6d581ab0532385c51485131c360e0c3f38e1e84c737fc6e980cf1b56098c1528dff116a374a131c07504c60da470542638b7216ec2fb85f906c25bb41af40759bfe374c2da85bb2d4e384c03a8e0e819f16d42dd96a680eb0dec6d540279bfe374c03a82591d5a35f46ff8dd300ea2ca46d5802704ee0a841578dfd1c1e386402486e90d7e385c26580cf10521a5c131839507320b0c70546bf9bfe27fc6e940759d5a37fc6e98e1f12121f0c13b82a1055e37f47078e190d7e58ac70c86e91afa012470b802b09961c2448789130d2e20bc13183c100e91f0e6ff8dd3007e17dc2f582570daa1f0a484ce0f1d5a35f46d580271bfe374c2da85f90bd606ac0e68e1d04ee0a841578dfd1c32012437486bf161e385c48484c526bd38767568d7d035637fc6e9864f0c9a16d42fa85f72582385c2df8b57050e37f418283072c0e38742b48b9f0e8e2e6a756cdff1ba617dc2f595e92b5a1b7c3e14e8d8dde3a3211ec4cb047937fe6ff8e0e9d1b16e42db86cf297539f6b688d209cc314cc8284dff86f20dfc1c08e131b56387c72f8dff1b11397e01c97369bff1f9c03882f31c3537c62dc85bb07c60d826afc0310b6e16ec053968699a717acb0c4ccd85a23dea65dc2d50a6a3bca612cc2519763cdc16f8f5099770bd41709168984b3d648b882dd2395307eb46935d05a646125e6d68d23792bae57582e505da0b4c8774aeb95a23cbc1678f4695a30b541738f1e950f0b941768df094e70e04bbe4a6f8a26397a288c5111cc129861d283e3030523ce47985890b0a2c42479cb0b0b22357a1d2c8f314c20e947ef8381206129ae535969b1f750806100823494d75b4c6664a698a8a16c2530c8f3074a0de41be8fe894bf3df489982f3248d29763d88ed094a7580c7aa4a4f9d9a293c87b82d321c9293e17282d922cd292ebe797709487290c8f2876d23cd290e3ad876123c5069619c81a4946b1f649944a338cca5da211ec02b047928a60159572943b10c4ba849b7896e26da44cc43311311b1e36390ca931716ec4c54a0fae563db2506c60f2f4d27c69c580788a0f02dc28349358cde24d24f1d76f2da9134630a84d084e759b413949d5883e5af24e9c6152779234e19c88d2939b19dcb2749b78c1a283a4cac61d183d264633f9678931717e48e74985889649fa4c1c42f1bfd25f696d845492f7059c66149758f561bd4abc49658cc229ca4b0c2710771257e20d967a839306540e480ec92b306446614955806252924a1d21f00e121a601880ab027a035a067c1ab00e900b6016886915d500b60168511021a033a2a0c3ed02ca1b9a14dd7d70e4d0a3617382ed1e0d08568d4910d05ca3d8a109c5ab24a216ba01bc0372e71081e891819f85da3c9201bc037257e11e418088df059a334c17f87231842583c2a04037806e1914225821504260bfc1034101833e04048908281051244020cfc19f1f820a3414a9152833f4354868829b21b5040613c827f184900de01b844b048e4eb446f95c1002a040427a403792aa067c13b92bf000e0b3439187290a864b0401b894292ab067c05592c3258a1ca42258cd301ae00c401d8943928641844aa827d22461d6c89249559da61d6c76a494d873e44224a1c94304f60a4c75b875b1d69250e4a190df0eb643724a1c2871d561d6c756493f849a01c2494cfd91de23f941768070920f539c54b8589172d237e1238007003602c427a480b84aa094c34e84a5800e0b320efcef91e0a0dac77b419f833e112c17f8488833f112c9d692bf0d06085410b864503a6) (q (ReplayFast.packedGroup 6 0x2f5e20f8bc908fe11ec5eb91b723da4dcc3f391d724424d5cb1d537388f6268c4d2922506ee0dd480e911b26bb497cb4f85350d3e3eea5ebc41f023a033c5ec84371752089449fc80d17d9033e08e847f08f6107c5eb87e90fc21f9c067893f17924d749b9870517922eec12c824d26be3784891950d21ca0b5487b5373a6e6475a9aecbd708f64d749b9c70504b14db6801836923514d7620f893f179211ec0678bd70fce1f843f483b1023a11fc6f5935d2ad64da41b387ff1c4a46c4a8694fea6d311fc7e9841f220637643ff8fd9220a543437d90e105c23c84930908926d60ecc952535da6ba1c145dd535d87960cc45968227154537ae6d5936921f637ac89b82ed26ba3e0c95f80ab26d6196249fc47b17ae1f9c3f087e9023a11fc20f870504b201c449f91d726da4da69b4836723514db612c91d7019e43ec6f5913705da4d747c192bf015619646d5936baa2a0884ba2536985ce0d9c901493f886a09643cd8adf033206840be8bb117462c9449f816f07963f729afd3cb245b1ffc89282e724594d7616a93dca6af1b7ca5f526b800e498456c8aeaa3af46dc91082e7223536ae8328dab202141961b383691fc12f5e23d9356937f475c1b591a883830a9445a411d88fe3f4c23d841f17ae2fbc935811d038226fc59c906517c24d5e9dc8adea54f0b3c16a951705a60f64a8c5065869e4a9c1e08c17aa2e45da4dfc1c124d63f4c20f8bef17ae11fc23d82271562305c5f083b103320ed42f889bf030607341339064982f089c5588339254d26fe0e0926b1fa62f5c23f847b182e3034338934f13fe40c41988705178907067e9841f03824d2c60b9705181907064df81c1083e0a8408e926b1fa611fc23d93f5181a4ee43df8d81167205bc96385ed0bde17c49ab83b90dea42029abc2a117ae2f841ae835b07821e2c00b800902ca293c77291e0a58f1f1ca3587c09b03098c8ac49bf9fa6107c34f9639137e4fd460649bf9b02107c34f96390d3a04749358fd3137e2f5c4de847f0f7e4fbc7dd86cf16722f140b7911d879647826c0c41f0d3e1eb41ae41c1a4d63f4c4df841f137a07041b080091cf6094c34e8fba8383107c40c847b0d3e1ec412a8267077249ac9dc411d8382473c20f81c11af64afc9358fd308fe11ec08e8017016a2be43c58d810fd6334c3e34d81883e070423d8fd308fe49ac08e801715f235ec3d8878b0d3e02ac0038bd70fda19c4aa98c0d030236041268bc504ce433e9dc83b8823b35ec5eb872b0a3e0b343f693b70d3a1ab4394866d0ce23014b1c8361181e303400480df2aa636041268bc504ce0ad4195806101c604b45588587019204726c0c9292a1e0e0c2df911c9af70d741ad86ad002e0b320e0d26b1fa6107c5f7847f08f635ec6c081c10e560b343f693b70ce230348678183258e305c5f050cf97de2f5c405925f2ab21c145f0834f254e433c17681df1ebe0e0c7b341c197de001c0e08e7b0daa1efa0e0c183258e381c5f081c10f8d4d0e31e86490fd936066bd841f257e49ac7e98bef08f65a3c28f80071266060c9638e072e6e2f840dc92970bfa0ed26bdc41f257e49ac7e98bd708fe092c0c1903105ca0b9c99492c52d1e147c00380b11c0e5cdc11381bf252e2ac46bd810f1b014ca653991f106ea48ba982d2bf05425cd42a0878726094c96125918506fe0d9c8fb86f929fd4c1632c85fd2e194bee93c837f1fda0b6c8035279aaae459a935c7e71fa6107c5f78bd708fe11ec3cd8799181a49ac5f09735069e433c95382ed05ce4b1c29a94bf1dee3d8c0b79278a54f0d3c8d492a72349433e1a79203219e49e2963c34f22124434953c3c124f310c459c821d176949ae7e9879b181a1f843f4878f083e2f5c23f847b182e49ac5e28259049a49e495f929506622ac4113822d04422ce460796c517692b5e1e58ad6a52b43dc6eb8fd91bb255ac93fc5410cb149e67e98bd7083e11ec23f87e90fc21f9c3cd8c0d182e49ac5e2824d04b21e4c3d6819d137e26f413892ed24f20ccc87b8dd71fb2376488183cb2ad60b8459c86e705363c8411380092e1650d293cd0e521c20a641988aeb1d4204e4558526b8f2648de3d6970ca3ef3fe47f682e71fad47867ff902105aa3fc260bc5bd083e05f40e08c170df21f1a60bc5bd02fa06e423d8ade872301c43e5847f08f610240b9866503ae3a3c977884f10a64ac444b8887072210d40fd83dd07be17741a682c12a620dac1ba9513203a446c16a963f24410e4610e952300e211ec20f8409101a30e41c881990f5a2b7c37c93ee872330e40cc87ad15be18a49f383b927de0d340e6878f07220aac1268c16a39f5cbcb95869f1cf539d67ea87e71fa139b673a82e705da39b273aceab05ca39d27c1cf8305ce3ca2847c1890c2625924b3cad5101a2b4a1c4c1e108050dc64068ad486df0dbc1b891cf07120e1e004901e86e30dbca99906f0d3e59041c3436f86de0dc484791e106f20df4824972721310dc61b3836b06ca0da485a904d2e4e3f221b7d09b211a259c1b783711f8e5c9c85351e1a11a423c1bd8fc4a39f0e24b0b91cf213641341bf8fc8a39f473c82583851f8d473e1bc837b1f790e1e9b591cf070e0df482551cfa14e0de482d50a190ae07aa849d05321420d9c84951b9a42a44a48dc838106fe48dc37c9026a3734854894836723e9) (ReplayFast.packedGroup 6 0x389c93fc5ed199d449e6fc82a121030dac6ed4e278fc601c41ee847f08f6107c60d8b3d1b6e0f7459e87e3083e306c0388ba308fe3f4c3ff8e27210240c278fcd8102f9389e78f82d321e643c41b5871d21c658e434f873b2c721a9c9a587570766389cba28d811c0d389e10e8e26967b1f8c20f8b3c9e3f3c7c1ec94f521034d2c6c08e27ae0a05f25d1c47f08f6107c7138de12236377c3ff819f0fd62e8a0cfd0f7224642040cf4ba38fc62e8a713c47f08f6107c8938e292062389c8db96390f1648b43f58ba2a45b3abc8de82f31e9d449e23f847b083e0b9c16782e5224a38443f591d71d5e3dba892c41f0f9e1f8cb1c93289c23449420f87ed1746364c9628e10a24b397c6c84ba388fe107c60d8a4f167b2134844936b1dc52c963f587e318352a860df803302f10f7603883dd15421f9c3f087e908fe11ec20f8b25167a460a592c3dd15421f9c3f087e908fe107c8328ba3224a2c949ba8928a24b419452792bf1b324d7c66c950d1d530bb47134d99854249fa592cba3083e11fc55087e90fc21f9c1ee9065086a10cc2048d99164a44945eb8ea9164e5c140b78bc0a24b05ac0628a85043a2aca5d1c41f08fe2a843f487e10fce0f7483284350866102434195b51b322c9455980c517454196afe9017a02e364c1bf8d86a02f36ac1bf95df1b223d3ca86922c9b571ffc6d54b25883e11ec23f87e90fc21f9c59e83cb049a24a43ff8b25202e361c6d55017843a093423f901715363aa41988dd8a02f05cc062879b08913aa63f087e9043a107c74880cf17ae2a6c4c982a10a8206643d68629019219649f58baf09fe4bb2592c24d0fce1f843f4847f08f6107c59286831b563aa40678bd7150215043c381a10f5a0cc410c819d063e4412754c173018a2a24b8284489b573cbc6c28f211e6254345684b2595062c9406283311e413666113822126ee0f2c1268b3f164a24a4b82817316952cf66d58db71b320a8494a43dd95421f9c3e5847f08f6107c23384090176449459e8dab20ca1b9c00b800901ae089c11682210272405c754937703b60f7444e885725d233245938b590cc207c2754c24d21f60a6475450178f36012a59ec071167a107c55087e7224a11fc893836706fe4de48fb80ab2a36035c00486e70ffe405a9bcc2c1059e4bea59ec435083e2a843f391250812089c110937707962cf41269126a6ef2e8c0eb8b3aa52b1504b185127886a107c55087e90fc21f9c892847f0ffe4ddc15085410dce449c00b80091bb24a548818fd901ae037c03985230272049c87e90ff1d463e840d5823ea6ef4ddc1b494ff2a3644529bbcfdb1fce0f64a8d91f699cb0f2c1989377043a3394544537795062adc8b8c19915bd2cee3c78b3b2bae1e6c60a512788f6107c37380170012035c1168221066645c2892c47f08f6460c89280710ffe4202892c0711d5f577ca8d935e95431f2c23f847b083e10240c1834d1cb201c4757912726da02ec70e8aa10ffe42041c5911d2a36408a840d0f7224a448c16a90809c3b075c1c083831fb23f940f582d51c3a213a9b6d36d07020e0c494536da6da081c87b537385da448a9b6c38b1ffe0b94afe51279cb23abc038841f03060a8423f87eb0fc6449c9258a4f1836364c6f082e51c51492e1c083831fb236a47788c1b244b0b4c7eb51278fd63964757841f08f611fc03892c50c323984893838107063f6489dc77f1fc5449e0c18aa1086a44747ee90f702e605ac92583310892089c1108b4aa23b0e2c7ff82cf1fe13abe038847f083e3abc8e0911d224d3abe20f847b08fe01c40c18f0522763fa43ff817302d645249128dfb08fe441c20f82a10fd61f8c60d90f305a63ccc30c924b05320cc475781390891492e6c08b569e0b0dfc80582e505ce0b3c7829041258a3fea912d1472a36543a88ec2e505ce0b3c7b8922f258a461a840d51b21c939665eb841f019e0a8423d92c70f5a4ee43df85ed0bde0ee437a8e592102396e34e869f281e0b3272ccbd7083e033c6c09705091e047488e8e5b1cb144764068c0a9cb7033c5eb87ad08f64ee41dc87bf0dea107c96385ef0bda119c6c097050096123c150847f02de396c13392bb17861b3c88e4e5b901a04725ebc0cf023a11fc23d841f2e6a4d2c40c835b1af6005c0048d81258e18849bb8bd7078239664068b3697af2a84219843717922ea4527822101ad2a86912901d0716446a067c11d019e2f5c550843508664de2550caa10fce1f843f4847f08f6107c8c180711cb238be7178deb16524db272cc775083e11ec23f8aa10fce460c9b987e10fd244dc72d8e59059e4664a86876924954dce594877526bb480c1b49034a30746dc910807105da475c9ab8f6aa2f7076cb44946c9543107c5eb847b08fe04740679373154210cc5e34215a21a085417382cf24064b148bd4bc788f60d3c8f6920700e20e041c1910d2022497cb1f920305da0b547b192c322f52a8620f847b08fe04740678bd726e62f1c550935d244a4a9c8f6837706ea460c80e911b24be58fc961963b24414d7623d89a1133e4df49038381070644349ae9010a6fb26844cf847b06d60d9c1b4913b26ba40da550cbc7086a2e9c110833915414dce9b989bf086a4de65d3822526ef20345ef49bf937e46da9b9c433069e46a25ebc0cf023a107c5ec8bd707822cb449fd523127d))) (q (ReplayFast.packedGroup 6 0x1f9c0628ce5202e1292482c58d00e2080c338809b08fe3f4c23d841f081224144d2867d2a4608b430b8b4117062a2c06281eb109e4ac4a5a8b6f0e0a530c3f087e70df23394afe49a58ce216d451e8d3b147e2e0462282270c3a07d40f5884f256252d467c81990e0a52f41338dd3056a0ee4b22808f037e49f42fe87b714ba059427f9448920b080c0d380e68b1b080c10e80e6840701c404d8fd3083e10244d2820302e634e45bf9523043a089c69b8c43089219840ea80c503e2213c97392b111fa52d44788cf7296e34a2101c47f0136080c0be81bf057e089c10e95231fa6107c389858d16a62e8c57d81f5067230ac790458d9a6e310c2248d2903aa03142c6861112092d4e7e9841f08122eec69d8d2b188a2d4c306968097773f4c20f8ba38c16203459d4b538f1e0e045d14b3b988e2bf40ea848f818a16444824203934a3f4c20f82031676548c1988d3b1a72182c247420388fe080a59dcfd3083e0cc45c149a588fe3f4c20f81a702d605f41988d390c1e123c101cfd9134a080c592c7691fcd26967ec87751fc9123e23f841f08120f749bc91f7257e123c6d78f1f1eba1fa43f08d98891f199417282e703d64084429838119c10f7623f841f07b90cc623f847b083e0cc47ec8fe10ffe3f9c10189291fca546c16a8fd6840736a46d38fdd013611fc7e9841f0fd61f9c3f1871d03063fa43df92c724961c3438893b10bde398442687570a523b8c2b181650406079a198c47f083e0cc41eec7eb0fce1f8c0c182a1258e17b460d83dd059e3d721eecff107023fea198c09b08fe11ec20f937923ee067c0c193b9258e35ecb5085f106b25c320cfc09b08fe11ec20f87e90fc237a4982836707b9026e198819f083e3f4c6448c7f01ce107c0cf83311776102404d8fd3191231fc5a9816b190a26942478c78934b0cc40cf841f190a2eec04d8fd3191231fc0be8b5302d611fc23d83c1199640747ee8db11b6644745928b3a891f123c563822d1349123e06281eb10a64b9c98888fd141a1e3c3e3848f0c4a321c4788c8098ff548c4d2c80d190d0cc60cf847f083e0cc46f58071049a43dc1e58b2d01ce05f46508b7e8dfb449c6ef43319bd6089ca918331033e11fc23d841f00e209346ec90fb1bae1ffc8828c2b1bee2bd4339862918fe033c5eb89a51346360414d81990dfa4bb263fc80d03e930ae23f90f71bb2089c20f8eaf185653b478f8fd90dce0e0c8834c2b883e089c06e8673043a11fc30e8ce50fc21f3c818963926a10cc60cf847f1fa6107c5f78cc51856089c57e83311cba2b8a615c41f1fa6067c6628bef08fe0ccc71146198fce18620cfcc2b033e04747e98e2720ee2d6c63f822d195a1dfc49350778136089c19c8ad49f071e3c3e34e279bd630aa37ec6fd1416040263fcad50672026a615c19f023a11fc7e9841f081230ac3398e2700e2397456a80c51bee3abc7c18167007207ac0c08179109e08749588c1928da5c1463f4f839e3e0d84373878b0fda186465581731fb23d767ff838120153c7e78f8f5d1ffe0dcc8d24f5d86fe0d9c7fe4f1fa1ee55ac7ec4eaf802e002406b4e5d883e11fc0388673049a376487b8dd71cba3f641c1956b220e150437387e10fce196400b800922064afc06b90e105c237da72ec47f083e01c47e9811d1c4619cc0dc8e5d1b0240c272ec47f049a43dc1df8dd71bb204747e9847b083e1f8437c95151bee031456f8aee9c4f089c03881d71c46039c0be8e269c47093487b83cb01ce2e7c0be8ca182e63f62615cae3044e32841108c2b169e30641e5907699432b8c116822703ae328403880cb1bee05049ac8e27049a388c87b83cb1741389e5ad816b1ffe3f641c080e72bae32aa711c24d0b0a43fa650cb99194235c40c4950295c703746fb8b1915c537de7908f4f06ce0e041bf8f4d1eba1be477a4deb866601c259ec7eb1cbe2cf2672d4fd0c2e187411844a59f063d4a1eed4ff07ba1ffc10ac21523510f761ee82e71c7e483c71e950c87bb3894711950d2361067e3e5847f083e10241ee816700e212943f386f9019e067c6f4836729fe0b046724de988fe11ec59d918299cb075c1f0889d10ae07ac17282f3235d2cee9168eaf05ce58d20cfc41f08f611fc03884a50fd21f843f383dd0df2304c21a84331c4e033c0eb8409033e53fc57583d91cbe3754a8a822704420ccc59d4c13a3ae37a46f5419fa57e11ec23f8e27086a1ffc0cf8c131bee37d48a2865905da02d49b58daa98271ca418982cd0762381c10e822719ca304a713cdd921f6375c87a87ff07b24414a8690e0894b0f7423f841f094a397481896390f163c7c71387ec9e3f107c3388f1e9cbb12941ee8071174611fc23d841f1cba19cc3f5867102fa089c06e8aeb2a1e0dac73482cd0d5a1ca4b1c91150ffe4432734c0072a01397625283dd00e22e8c23f841f1c4e1fb43e787d12c7239741b5911329fe0bb49618f229cbb451c961950e894b0f740388ba308fe11ec1c0824d1cba39a425282e705ca4a546578e5f1b494a5633987eb228e3e3c892c0ab25951296734847f083e40c4719963902c21ab465787eb0ce2451c2528180995f32bc3f64e6988fe107c3e791252c720b9c8184caf88fe107c3f18c1b167a32ba72ec6830bfe17f472e8e352b020b3c3ff83b91c420c4c7344e2787ba01c45d1841f224e) (q (ReplayFast.packedGroup 6 0x240b28ee480e7107c0c682a1049200b404d847f00e62bac0678203031e067c1c191470fd21f843c386e70a825cd400b8009003e3abc06f8139056a0afc13786d10d7213fc32c8df305aa37520c7c6f9031d080e87282d52245067e8fb82d51fc9063eb1c81610f1653b433887ec819f0b3caef82e707024c948d14073831a00b423f841f00e6577c97d83810df2451a039c18d069a00b4067820308fe11ec20f840921f643dc88190e105c20f6c6fb8c2b031e01cc3f087cf228e58e470e418f831a0d3401680cf040611fc20486730fd24d6470e914680e711fc6ec9103083e063415080cf0fda1be437385411fb23abc039816b0272049c0a090fd1d463e8411f90fe831b00b4101809b08fe11ec20f8071031a063c0cf82410fd21f84af18c132a76090460983d9004e3754872926b06d247dc01c951521124dac11381390cb253040bc817d2d6a0ad427f815d0b921e5c3cf8a6e848340c48a3836b06ea4a9c872419f88f611fc101802d00e206340c787e7030649fc59e418f949e36dc1b3836b07b2438487987e715d50636038802d08fe53fc3f381832062063459e94f529e23ce20c6ce0d059e377205fce69030502be0c782411b0d00b620f92bf013611fc05f802d1af606343f487e10fce02bc05580b51c0e3c7c038819f150e063c32c419f88fe1744afe40af883e02fc0168d7b031a1f9c3f087e9019e080c23f8fd308f60b3439480af1e3e01c40cf826985ce559c10ad61b19b1067e0388f1f18262c94038817302d6067c88a87ff01ce2e7a0cfc34f06d24d7c5bd40af883e0b3405f802d1af606343f387e10fd24afc04d847f08f6059c0be85cd0b6a02bc10a82690cb25d149b582210a8601c420f8311017e00b46bd818d0fce033c23f8fd30596067c58c8ae306630b9c7b283671edd0b2e3f387e10fd2033c101847f1fa611ec20f8c1306620b2c7979113069e5482198c7e70fc21fa4067847f1fa6107c9b48ae285970bb47368f231dd636ac1a7810f15dd09a66bd8071048237cc3ba8dd8848309041738e3f06ce392a120ce2906ce389210acd7b257e2a840af86592b4201c40c78df71b0e0b9c6d1418fab6a063c6f982ed1bb1063e1b382f31c7d02be39486af048e0ad419580332af601440578658831b060c0be8e070ce2147c39587ec805b02fc04d827708fe11ec20f8705297a099c15082b500e206340ec818f0cda1fac338817d246e1ab41ac92c3059a172c9b6809d016208c4a8781471e0a489c9178f71005a3ec20ecc7cf281e1caa0c7c7ed18361c8c37591f2831b107c3f487e1260902fe0388227043a548c10180cf03ae026c23f8fd3081202fc0c68c651582198406281f125ce23f44788ba318ad063605f95230406033c0eb809b1fa611ec204818d240a213c958946d031e0cc468d418f8406033c0eb8409031a481442792b128da4b9c47e88532622225c113841f1fa605cc05f809b08fe11ec4e28bcf03b21c140cc818f2d421fac0b08eaf26d907662c88aee831f4afc16084090e0a099c0cc834d05425a841dc83e102ca51ea0c6c0bf044e033c101809b08fe3f4c0c6884f25ce4ac447e946d031e085433881d8842b112468c88f104ce28fc6b341d9817e107c95f8247013611fc7e985b50c3a07640df817502ee0ad415f826904d6099c6e995c1145a35ec05a82cb25fa196435c85fd2cc1076630e80bf044e026c23f8fd308f6107c9a887e1260a1c1478f833915dd063ea91841f257e091c04d847f1fa611ec6bc8a7f1a3616d4338861d0e0a099c0cc8e5b2d420ad41dc800902c2059404785fd0f6e51240ec418d817e089ca9180cf0406026c23f8fd3083e10240c68b231af20314338861d03d6059c9a887e10fce12942e8418d844e075c2048661293607c40b380c502e34fd422440bf844e0874a9182c10406033c0eb809b08fe11ec20f84090cf21f2c1c8858d086a45ec1ef889d266a227c481885725d224dc0fe94b301c617742f085e7031a063c400873d280235ec10a8241017e2bb406281eb06d20dcc88d40bfacfe1984a4d868703e218ec0b88549017e124438d88248b1b075c2c6834d069e1c1461c8ab70cc203140f892e711fa23c45d18c308b1b1f2c16081d707c2227442b967f0b1a35ec10a843318722adc330967a8b1b4afc123870504ce06641508e5b077259142fe87b7003e059497e94490cb219c462c40cf813611ec5eb80cf0663066437240cf97ae033c04d847b083e039c3d6817d1cb21e1cb86420f8f96076c21a93af1991080e1078203083e2cb45e4811d01ce2fac0be816f0661083e20f8203127e0472101c09b08fe3f4c20f8409040601c42c6820f120a26941138b5325ce23f452e8afd11e234b45d1c08f0e260afa5a9d49b03d6031455c4a5d96a62ae49fa97050f364d2c52e4b53a936213c95894b527ea5c143cd934b15ca297619c9030947f023c15a49a581ce080a482d3f70405174623f847b1bee2bac982956705ce3c941b48f22894b059c9a88eaf29fa515437380d71e3e559c05582d505ce3752107c071040619c423f8fd308f6107c482816702d6269469d8b81044e187457d81f526a217443f087e7094a3abc06e94fd0dce4b54296867f1a56083c2bb8d34894b419425249a582d6059c2c68071040619c423f8fd308f6107c33e9523045a4a245c18a8b0fc2) (ReplayFast.packedGroup 6 0x5ac5bf40fd81fa13d2412d27921ed0216bdc8cd701ee02123d8c0390076060a3c6c2670b951c6e30e818c8dcb59141dc8161292d1b4673497448c77094cb4f91688bcf18a42f0d3550f8115362c0849b0a3112066e7865887bf000424083df210d1206000907487bf0b3c82b42f7868641a2146c2f7051a415c1728f1885ef411cb528f0c859700b4244403785f600da120c02d2e7104be225812e81372bac04d412fa5ee12040198195275a085cb9e818100a204bcab1879b0f7e0acc271959483eb150c2d3411d88961a52016c07107be0bdc113821d2a46090408e839517ae3f4c20f8409005a15340fa82cb18862ae4622817316a6174697388fd0b222f3a165d4b503aa2174973920503e2198469b41f5818a07d42248ab902e62562016c3df083e00b408e8395103211fc23d834f23522f1c9ab82cb05da3d8a1efc2f7044e0874a918241023a0e545eb841f1fa6102403883df0a9a075c2188c6318ca2b0406285911381153669c8d3b02e6182c59d43df883e047417b821d2a4610cc21b880d18890f7601a95ad06b32b643df42f786b204741ca8bd7083e00b440c847f08f60bdc44c8433069e1da48d442f788f611fc016811d083e0e5440c8bd708ce0904025817d06b20f745bf817305ee4074801901106d640dc9ab82cb05da3bf217bc11d072a2f5c120841f08f611fc016881908ce012c0be835907ba2dfc0b984371682088454580c505ed0f761e0816b203a40343ff839f20463fac18985d11fe10d66120817d023a0e545eb841f005a20647e9847b0b1a0d645c18d390782332c80e900d0f1e0e7c3df81c11fd50d667e9811d072a2f5c120841f08ce012c2c6817d005a206423f847b069e40447fe900d08620f045a7822106722a62120c5e10059063633889ff07b90476038802d1fa6107c2048241023a0d6440c8cfb07be075c2a685e11a3248144299311031a1e3caeb89c516f6548c68d418d945a090c3df88b50daa1c4c38692fd1a1622c4688818d276d17864ff95628a9b27fc0b9816b1a322dec338861d0a9a17322eac585124d17468f08fff28120b4c77c45cd8ce217522e4c2d31ffa402c1b58ffe8b1b05cc0b58b9e8af70bb48b245498a923fc48c3837722ed15262a48ffb06d245fa2a4c38306d63fba120c359048113567f682ed1de512968ba8f4b05da468a248c49105a60b8480344919dea0b5478043e1833208c21edd4bf1d5e5aaa1c8c5350d3e58e21acc41f08f608fc016426d9cb65cac73d424b983e2f32120c241072209b4125843506b1092e20f8ae5045a092a1c8c241083e0f6c1f0839116de548c1254391886a0e4459f822509490e465eb802d13fe08741c890c7186d0f861ef802c87b700b41ed83df96525bcc3df43db883e2f5c0b580c5005a206423f82f786723ffc7fe8ef506d64d5c805424197ae107c016881908fe11ec2048241018a0f6c3e581d707c205ac0f5884f112e0f7c2488b292c7e26fc16a82f68923400c77e82d5281240d21f0cbd708fe0904062802d08f612441f0821d094b20345bc449193fe548c936817d16ee05cc19c900287c32f5c204841f07b6041c01689ff04620e444068d170ce218741eec54d269d0f6e1ed8b6f2a46087467c8c2d0cc207540f8884f25ce4ac42bd88fd03fa52cc67a88f101c617746788687250a161c67943db82d607ac42792b1198230b4112824b901a33e2120cbd7083e10241208ae5044e08b41108b6f19f2092c616424184820f6c1ee821d04422a221eecbd7005a27fc23d840907ba089c1c8956308910f760eb87cb151208b45bc866103e2213c4299563112e4c440be8b771c26074480e836b13890f6e5eb8241081205ac0f5884f256233241368359956e08b44068c3884db0884112880d15d909065eb841f005a206423f847b081209b4120821d044208945728a8915da1f2c0eb866107be13549c9424197ae107c2048241185a2b94113822d16de33e4125c66128e1090623d847f083e00b440c826d17ae27fc20487cb03ae0f7c44d889d10fe215c902824b05da0b2c17b87eb2c7e175461b84490482089c5bb42f7a40648841b5924c859700b423f847b0fce460c594935c849700b4125847f08f6107c20491b705ee26fc39887e90fc238ba136c2d305c226fc3f391d28483075c3e5816b1992217499a83df05a6400c59489be847f08fc0e083b1103a063a11fc7ad0f7e1f1440e9626840710d4467418f8f5a433a0c6c73724e64d543c640cf8eb6441204dcf5901360bccbb9409b9e420b6c79b4073abbe080a016c071005a11fc03980cf047e026c5278e2921ee2cf488e409b847e033c0c6809b08fe107c1c08383031e3f6211fc0cf00e61f8c3f387eb083e0634150847f2382441c71a8caf1e09033e03987e7005a11fc20f80cf059e08fc8c38e211e0a2cf45af423f819e0b9416780730fc61f9c3f5838b070238441ee40cf80e6033c11f8e612276063404d847f083e063a11fc0730fc61f9c3f5841f031a0a84016809b08fe293c0b2924b031f05849a58aa12cbd033e03987e30fce1fac20f818d054200b423f8167019e293c92581659e660b4c87940cf80e61f8c20f818d0542092404d847f08f605941c18de1019d059603987e70fc6107c0c682a10492026c23f847b1bf6033e42680cf06b60d8435987b104da0084018965e819f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112427d81e31311363e07284b70aee52ba484c02d0a120d5c6c78c61044214241ab8d3729ca35e46058b9d1b4624245ce84491aca01a4605817d08261cfc0b58d171d0a266c04c4da38f5a365e39f8d16921314241ab8c0b082614241ab8b9d181644e4654817d079624226c7c50906ae302c69b81f7046253246bc87cb1b0e35cc6c5ca6d2dba345c39e85a09b0f1f2c3a385a11a2e29b61a380ee83c701e43d486210f8a1c0c0f18a6d09f523660eb873f13f2345c4cd8ca889a7163c25b97b111b2237445f833b09a61dec09049c3980e1d1c4e14d35ad9a32aa686c1eb27ae048a64ecb9d044a2d2a600cc0b044a2ec21abc0a306ae22aea648d348a27532460640a38a26028ca0f8c668147012c051851318ce19cc1e886810f9a3a4421087f12eae204c52845139156028c02594c90a2635bc097c21d025d144e31483d10a26066422297130f5a03bc56f87c7161e0ee46c086e70f0e09c4183801f24e61ae497e970a8a27104c33083d114724564218819128da144c1a78cc310ba1f2c0b392e71802112451d80709803089c6408c01211931a644b8c68957b045483d4a3b83ae4272455c0a3147622ac64e80a11b0d28ee0518a3b27062ad449380ef068e164422440ef888a03ba51dd4c9156a028451cc80d1a3122ae64e8c670f9a22ac633933d0846198420994711026313a051c0a317d635a41abc81317ed028e0518357157a28ec51c87d51a9103be834802d090502e6069850103ca03bc05c435786ae4114633cc671a19361e4098d02902315a403c43578096028c1ab88109adf20346314357833210f43d683b904e2576c56f83572cda19cc1a88b532f2a49ccb7280789adb0d1c94e4c01877e32aa408d303101a34649818a7914f619cc3e9841f25a22d4caa480710f261cdc939841d26aa55e438688b519560efcb4540a3814630045f58d6917ee20449ed8c0c9ad34c0c69ac80d1819300669a8c01157934d66008d3501461a149d3868504664f6c0be8d691d6a355a6b4d3db18cd300669a80a3270630048428d489abb4e54201841f05fe120a600cc01270635264068d3898032034038841f27061a140be8c0102d61074118835120360d241e58caa9a6b028c5bf93db156b20345cf45d381a6174a2c6d4651a71028e55a858d1a6a2af4342823303c23434a29845b014534d62c687f718cf2044b8c458d956a1634a728221089220345ca8d19181a184c3308c598b221a1c58fc8ff26c63a722c6c80d172a316498180711a323034631841d0b1a3a74991949a956b2ad458f8c671a1a05fc55e4d0d9026355a65cc0c503d5319e58f881117162fdc681817d1b712c7e55a94e5101a32e469c4abd9026348a55acc67101a2c7c99e8423193a2ad44098bf7189e198455e4c9d90262e2a58fcd1918c630346ab858d163d319e4068c0118b3532469c4c0182fa4c0c20f8071181a10742c68fc8972b2e7c9818b7e94cf0684223905894cb0934793404b94ca35bc025880d1ad9299669a8d8a82ff05fc633404b94ce3524336804b0c3f5ea4224404b9b1e31645338d491b0e2e540c48a651ade041c0258d5d00d24c9c0168c0102fa05ac4108843256252d468696cd2ec63272025cd871b1e31645338a651ade19b430f9655288e508c6008d690ad603943a39469107206940254d8f94ca35bc3108c6b101e35226c3d5231b0d362ea648d489b0f34d46a44d818332581269aca67102635b2533c80f1ade29965338a651a5b5d5c7644d2badd62ab267accf51a5644bc17a8f2c9a570bc41798f7899eb3e2c8a182ef248533c60bb916899cb185403692d28a0f141c32c4ce197c2342c68a8d1101e6346266cc06907924f540914879848e092443c4cd78c4a024a666c0352a6d332e1e49570998b382c6fe8b2e995f4bb43f740f581ea13f45e64ca1a182461485182d922452eee51f94ec974745bc5dd82d717452eee5dd912c94e7328464282e714e532861b3836b2a1d322677892251fb1321679190f505da444a615cc2b29fd3206113948e98ff53d4a794c1fa28e307ca7f4c79ac5e2772615c07306d2067a612ca4f20620d9c1b58164983f0dac0394c139f1e0ddc7b24bd792662b643f74bcd800a003c06f44058fa610121b1c7cf06c52f2609a8326978f0a9437a9692977745bc16890fe9747463416791c696d3413483682cf20f92d9e24a84970ac201e21ebc07105d72d9c1eb8b6905a20bac8774b69a2060b7c87043d796ce2da417883d694bb29740384b6f81564b145b0c72b0fe52d76b178c39188a10cc6324b53883e2d8259ec5c1186d2cee18b8482964b02aca2d4aeb95d644648c082cf23692bae575916705c64392575c2d705a243da572c6710f9e1e5c3f84ae3803256f2550cb5d15423dfc169919495430ba41688f4a94ff2a8453f8ffe954358b453fca7f06f60da48d34a7fa0020d947fe4a6f94de38b46c782dd1c1129be5378e1505d2362a537c2d305a2365a52ecc2514ba29bc1698ccc94df29748c882e91e8d297617582ed05aa3cf251fc0170012037a0cfd1f726f2067c7ec49c58fce0f7a4e0c5b52f3526fe5258070934b1f9c04d493f82d60fda412c00b003a0602039c0731049070e22289048377070cb9b81ba920b18a43e3819925e61be456f490387be02ac146489f81565702426d1a522120b9c8f844f582e6) (ReplayFast.packedGroup 6 0x35e433388f111fa4b9c51d8cea82af5b242ee93c082ab548ca648d79009616143338227068e055c0aa8d670c221a1c47e92e703c633aa0abc347044e548ca648d7918c6012c2c286750cce35d427c821d1afa022c68c8989032210c442e886125f2259446388db28de175c0ab873d118a02ec2b9421da99235d40258d790b0a169c6b390830ed20fa20aac08b02a906d610e8e83043a19b419d81b517d62d4c96886d72606303420f805900963004224858917622cd421f94b92cd22f040e98067067e0d4cb2a89c286a73004224833f06762cd410e866d036a2fac5a987312606303402c804b0b122ec40c48bfd0e0e0f2c637884310924ac4490930d0ffe1e020dac33b0a260cec5d881db1802112410e866d166a06243e584351992217442f85e3266a4d8c603965517fa18540da433b87ee08749b78353043a19b402c804b07ee1f4c20f87f30e622d2c1e88b952f5211242c488d9173659545c8843f29722d5c19f956d0e0e54bc41c883d06764ac445f89250bca1e043ff94b291b3031c33384f92d8e285a1a9c3f7083e087421f94b90fa619b43f987f10dae0164b3481d300960d4c224858911b2271c60a48d980b2012c224858907ee107c10e843f29721f4c33687f30fe21b5cb3481d3018e199c0c49263139a5954ab688d9133a325a4e6c5891946271e03388d9867e54bc0b594d110750d4e20f822d06a5187e01884f087ef08741fb82250cda511ca1280590c3e2ad42d5461f9d3631aa2b9ce1b23f513d603880dd11b10fde3ea821d0cda0164025857307ee2dfc6218d3311820624b2a84491a52185403484f5272d0fde2b9821d0cda016402583f716962e6c4e38449018e53245cf9327086a00b444e43f78ae61f5410e866d00b2012c33388c10892031ca649327140600b4b2a83f718aa01a40be841302d613ee74295c91df50fde0c486670c3e4c9c016841302d627e41fb84fa8c3f10d40b590be8ae708743368059009615cc5bf8c4303124f0430f4573843a19b42b98b4b29922e7cbd48daf089115ce3ea80590096300422494c9139a1f2c20985729803230410e4ab5844a112c0818c2094073174a648d75082641ca4e6ca0318c515ce22a884f0cce13e42b989cd0eb649ba4c4cc6328da34623eac1d503ae310a10ec21d0faa35a460547d5843a1f545ce9303156922ae20e80708fab087402c804b0faa47ac22480c7083e01c406e817d083a590a3eac21d083e1f5411895e08fab107c21f937a8bab583c2d6421d843a16364558c0a843b08742ea858d29ca35222c6c21d0baa2dfc02c804b18861614406858d211d175610e85d50fa9236620a8f768fab532455a45d5843a01642ea804a843b01640258667173a34dc10e94e51af21f546cb489d80e2037420a83391e263dcc23e8f508fab34dca728d7914ce0884224841311b108765ce80590096199c630821d1a2e51b49cf885c8c6719041abc6530fe108765ce805900964e0c6bc8cc910ba4b9c03881e383ae5ac202cc50906ae01643a58a7514ee302c0f186290ce61f4c20f8b5325a2552439b807126aa4bb420e95790e1a32a412a824d2232379c6f283bf27d6066468b41e38a120d5c02c874b18161d2c0f181c31a2e34dc53a8a77043a35e49ec889d25d252d408e8c60843b1d2c53b8a750fa9078e3a58d37005a104c10e8c61299235e40f18d1728da4fb49ec41e38e964f9c69b843501de1114ab491b880b301649b280590a120d5c6058b9d03c6107c038817d02d64e320f1c50906ae34dc5ce8c0b00b22624630863303c635e46b28da3227232a40be83cb19cd262669b8a6729ca345c39f8d7883c7185469b81d70312078c6b986331af21f2c21a8cc910ba217c99a9363131206d422449898c6635e43e58d8a8c674e0c49f8d1683c706240eb8575299235e447c8d870891016602c91210a120d5c53b81e280b3016403c81e30cd64a04116822517fa2e446b0844918aa039499b8861107e4dc42b58c3683c714241ab81e300b235943128a750ce61f4c20f8b5325a2552439b879308c24d54b77405980b24484319805909fa078c284835718c2078422087d3083e3574b7f463380b244840fb805909fa078c284835714ea302c5ce82310b2e19cc3e9841f16a64b44aa487370f2601c40be846102d6107425f90290ac61dfc099900080b314241ab8cd50cd608b422493710ad601646008c9d00d236ac038405999aa19ac9b8856b0c42078c981822d089219f403c84c50fa6107c5a995490e6e14cc038863313122cd45cd8b9f26aa075406280e50e8e23e420e8eed1b2a3df40c280588c6701a43198c071b57031419c816b1a6b10746864cd5898a078c284835714ea302c5ce8d730ce64c0c3e9841f16a64b446bc954900e21d1c2ba879302fa05ac20e902f2052592c2d7834720561dec800490981c6488a0f1c909250208b4112844903c62ff46948b9118aa33548908d6099ab039466a857d10c220fc61bc1a500e1078e484912103c513ee69a8d1883c724241168449005a089494086730a120d5c03c93710ad6078c6218c01193a276403484fb18c605f4209873f02d630dc74296cd0131078e116844903c636ac5bf8b9f173636be2f193e49b57188430a8069031218cc6038d331aea07543e5843519922174998885e8c67062430a867b096e18ca0f1c079045a)) (q (ReplayFast.packedGroup 6 0x34ec2338195251e086c07b8d1b04220ef432286570bb61e3c470433d883205cc56e8c65131207543d6819908a225941319205195a0ed43c78853078e59da074c80f102619942de846702e605f423689150cfa1884993944101d208bc54c8afd0c1e4c7ca98818503161e3c57787ad08ba266c3de8ad5067a216c58984d90ca20a846d68219060a0eea48ac1730cca119c69d8ba10832075c3078979263e4fc40c5878f1a36252c32288ed8cae2382236c80f0b7a05f40b984670fa6270c993866d11da03a4117899b00e22b54a4e834b2bfe09347ec40e9a8821884407817307ee13342d2859d122a07544b680e908da24624b6cb991f2a2e4a48cc1d50cca07bc42993630c1e246423893e2922b2d3c62d8c5701e6317a476d4410ad64c9c33686210cfa1f4c0b9846711da08bc54c896f12da2bbc0f0860f031623dc1e18bd5083201c4422878f25ce1fb40f58b192a4e167c29087390e6e2c745899355176e05543de870d15a923b6a2086210b7a0fdc26685a50b3a23b46708b7a91db24545a78c5b11da315a4e1c80f102619942338ba10792227463288f1030a512c3c793b8933b2bbc48a8ac09313319448a8d1a924b1144492497998ca5ed469d49658f5a576a1b7d3d506dd087610e8cb900e1257e081835292a71c0c4bc494b88ba42a24a4c7c11d8a1f1244ec1d50c1e106444e492583321eb469549058f4619e4a5a8191255923de307930691db062c1e188ec91e3078422b846a91c719cc47048d9818a5e7c0d248c583aa49c496d895e91871834b41489d8bbe4c8c902488faf624e3c1b748478f1e2832127c239049d20ae93a835e88b704cc22d472f9f9242ac2df90b48baf1904397445ba8a6116c302943089eb026c038441b91fa4b9c97743e987d2106c822882b2ba61a043e6866d1d220d0499e842309ea34b42eb8419267a108c764878f1051175e4e589c90832175a415c3e9083641143e695d30d0220ac3368e91108d130e26c84c2905307544144847af2e13d4696891512a520aeae99797129625246964829a40a385c4914827940219b43cc87ec90131d5403c88e28fab4d6ca44441b9026106c1f484670b7a507c11a87d508be4b84556816125e51f568228467046a1f541a0933d29161d54190831d06163e7482f88091a2630e2404d15920f60e6483c47d5957e24545764745852643e22b9c1d7084a15ca33ac34d078e0e322edc34f11ee32c444185dd0bb620aa2f1d15f0eda45822c6c2630f1e15de0ea866503de49649f8441b87d2106c4098419267a1f34a44830b084615dc2f181d5122a4814973858d114e5c3c63e45e39cee4cf42118577208a311461c85d783ae15ca20dc3e9102615dc20d833d065e163448a8c7c8b1b522c3aa8079267a0c7431487a901121f0415a82432ead15de34093e72e264ccc22f884704c5106e4098e770c521ea44ee89df2eb10fa61f4841b0c42119ca0f822f25c9106ea0f841a8ae748149fe971087d3507c1f4455d8c4a1ef207cc0f92db5144e07c874487d30fa420d862107ee13d42898b471866062c1e18adb208a3102289c62107ee144c48a8b748a275ed4bdb80e92f5633ca20dd4630836144c2ae441b90264cf421180e9083515764098b4c87ef168c81943e9a9161cf41fb83e910262d34a2085a50b3a2d145a481732f590fa61fb81d50aba51042d2891528c60fa22aed33d1026117c20dc91516f10fde99e842301d2144ca2085a50b3a411420d946307ed144e99e842301d21ea44098cdb08be31147848c3889eb1ea422f88090eaa01e4b3695d48837062c1e188ed15b630fa1fbcc3501e630c21f4cf9516e50dbe034857702410d4e0ca979c8677018c07181a4843b106c03841f19052511a0f1d3630b8106d62b892fe82af09e4896415599ca01b441388c280b301640da95230b1901660ab81b502aa15749818d6f00b205540ab9303083e012c0f18449018e07c451c8a11087e52e406e8ceb195610741df8f6883e30164025815703c611242c381b502aa107c3e98199087a18a43d6826327ce0d4458783b905522b0c6c080dd04b251642018b530ca2192c39893fb09b2236499d8ce283c706d40aa841f044e078c242848b06920dba0f1c1b5044e41740aa4157836a05542ae80590096548c9818c611af207540ab8d17032210dc3d181e3089225f4a5a90bf10be224444741e382aa06d4a9181571a2e548c113841f09160d246748bd32eca32a20abc155083e06d4a9180590096066421e87ad06a24f9c24283b9044e0aa42248ca9018e037467488b5083a29920aac1b502aa548ca728157101a29d453b811c82af29ec53c811c82ab05540da81572a4607c20abc1550fee06d40ab952303c5055e02c804b02ae112406381550faa06d421a880d2a46087468b841312f9087622280ef120a11fc44e4157836a548c0aa815703e3203469b4157836a548c0aa87f702ae078e6b78c6082af055440681b52a460164025834714da345c8ac8ce9143a22641a780cb077e1da46548f4d177632020aac1e300b2012c0da87d5299234e40aa8449018e199c0ab840903e2213c95881c31311078e0168157836a532402c804b0faa34e40aa81e31ace548c6bc8c630892055c6ba867f018e161410e898910ba4b9c2098454843b06642228adf27ce1eb427a82a109b1078e22495232992) (q (ReplayFast.packedGroup 6 0x48405180e9043a103c0bb97af101e28b4515949e82ef0754215932728821e6c9fa956325b21efc0bb81bf09261eaca0b83ab293e14ac65e87ef065e1024431440faf5e275ca4f880f13c108760738120842347443bd87692491048623b80a301d2087420c862128821eb42b3840f2f2e11241a094630b3e098c2b58211101e07540908d752a4e012c33380c708aa440442a83c7107e32aca9796df00c21be47374121adc6039441c89f702420f1c0308cab1cde1be4b6f421188ce08422cfc467084e10bc1088d388acf19b4233859f03e2103ca318419101e07545cf8d67031205ac1e49346881f518c34b421d88ee028c074821d081e5e5c224856708325a441a081d5101e218c68c4567af2e11241a081d50cda19f43e68567208a3a4420c8d2d10c62892207c69713b2276c696421d88ee510433693270c42028c07484670b3e08bc0f883f70b3a012c32d880f043a1f6cb488b9f1a72103ca3847dba916159c39e841928e22ddc5c88b9b24e25134a48421da08a5a4410e8b9e8cb718842339327045e0fdc02594410b3a19b40f88b4b18ba196c34bc80f18c5196e62a861529161cf459e8ebf2921167e32d86670d221a3499c804a8acf108c213842b28a233da26bd0b7209e0dd4848447781d211dcb82846709ae518c63344d7901e518c6bc447781d2028c23b881309ad03c6078856689af5ebc9fa846709ae167c232880f2696346c4d98d3a8b3f5ebc0ea879b0ce21f4c3f8840900e2594c407833710c6346a2c3c3e3269511de233858718ce11da2c3c8130b0e18a451b8a751159161e409817d08ce08cc68b8db91739135e4078c6488ef203c6bc435587fa4a4c201421d883251c20e4c4bb1d25028e07481c9014608749e280e6843b507ca2093c50cda203c2248071018a0cd42b58b9f02d6336410e8d6710aa167cb2a88cb009635d4333966e8147203c0e480e90146204c23b97af01ce10649fa81670f3634ec59182631a360d041de84252e220d54452862d18d111de233941f18ce35e21d1c1d713f1028e0e480e9124a028a10dc7db1259028e22493bf014635e4233821b1a324cb41d182388437161c9df821b173e0e8e4af835319d635d407183351201086e3338b1f2821072640784cd11c603a4233941f03920e8c338879b124a039c10d88ed14110e8e2338c668393298c3418d7914fa35c43cd93f50cce059c4928d3b081e4d2442792e7111a229c26b819514e2086c0ba8263195a4c540e493851a3620a49a58423069e11dc1d182831d29135e6b8866727ea059c9a4885326c6213c446956300821e6c338861b0b6a2e84a58869702ba346c3d687bd0f3a135c25749258f3619c42da868303c21f4c47b87ed0f06129a34bc4250d2d24660ee94b0922b158c03c48e381d249dc284868308ce507c05189350cde1e6cb848a6311ee238c32b89150436282248ac7d127ea1e6c30d85b529625ad40ae92fd26aa282c3de48f78d0607843e9852491c309141238322918b41fc38a40a3814635e22c1c58315c1227633b9498910f19149b3485b87ca0fac1da4847818e0eea414c3bd078e31f233ac42d085233e22edc0cb162d15ce1798f128983194410c446d941a521428d43e98b0601aca9743bb9f0207aa1aac40f1d864bba19ec6732941084613187930f3219f499993e72e2606643d69797288211444b283b9076a09c41aa97950d72136427382c90ca24a7c5a88b2929da01c41a589a481d30fa407484190682203c19e8211278a510433e846d0776098c2c6878f084605cc4148665188e4d24a9892e70c1a229c62b8477296e0f1c60c43bb901e0d040b9846f0ad619942608c3b0776213c42992b12dc64c44a598d150bba16542cc85c31a22126c68544c18cca4b7c2b98c4688db1f4ca20867d020e119c03880c508da1eb40cc845112ca4f9c1dc834b04e25e542cf84d901ba3632236c071278a5104332846d118a05cc1de821d10a6221c98884c10f1e17141c9860d049a315c60c859f0aef1c4c5b58b20898351042b5866d264e1fb43988e6100e20314310821d1a1a2154030887f09820be2236c56b18760754bdd8d150b2a166423644c1877a1f049dc8f71039a1e9c1ba925b1ebd084620c880f067a0d0426081730b7a05f40838467264e08bca2080710842087406290011df6214c1a580dd0a664c444cd87ef108e0842260c173020e119c993822f288215ac336867d0cca1f4c0f0845700e20874429885526c620fc46581a501c64e54a1881850bf2196427b965b09822dec1e493a2898301c406281730b7a05f42608b99077a148c77c44c182da23dc991821c867b204c407834109820cf469d81d7081e05cc9028853110e15cc68d82630f1e176c2bb8c648bb71eb40ca845d13360ed433a8cac8ae7103c2b9433d820e16f4233833d046a24944c4433d867a0d4a260c1070b7a119c5d0823902da130469d840f02fa10847e444c19742041c2338239113a3194260833d81c6040c19e458da7ce06643d683b507720a84133827109b25e52236cd111f2a342a1ddccfb03ae481219ec34119da35dc20b80c502e615f4bcf811e842310645bd8573170503a61f4880f102603a41089797278a2b044ce8173083207543d6819904c648143c788531052221c21184711c1d08463328b2302e6106419e8d3b042231942c689888423) (ReplayFast.packedGroup 6 0x4cf2130cb770146324c4068c9482b73274038815b04c200c406b9543192e2ff4370876d037e44c490d837f18c509860388c070696119c61a82610612143c62f86c684c301c461a8c070696119c62f82610616143c363cc610a0301241cd825d10e222541e781a703562784631426180e22f541a5415b98aa098401880d701ba14046e6815a84c301c45ce8c0701ba14241a58c350092328c08886e1180211f4a52830d0a1e318462f803d07362e7c12e82612aba1b1a651c34b18be2b4c40694c915a93276ad387ee941308d45044c9789ce44d2645cc6f24861d6c9224c6f8ec21db49234c6b827600c4b084c6998ca1dcc898916104f6486a632d025242d318e7f98fdf05b640b2630d18124360b6c88c4c4398863b5a13ed0631d3209f48264bd597aa0cb2479c58f11e5317e62f8f9b22ad317e62f827d2e82446262fcea704f63b3a62ed163226609f476e4c5598aa48fc3b6923c98ab1dcc3bc9242988b3114920875b247d31163b38773248d2f5623e86e089e70e74279428997aa0a2490c827b225d310e896827d22b9310689982db232530fe76b8e71021a39e2130d2472262098476d4b9f973e48ea61cd243231e0b847bc46bd8d7a1b0c8984bfd97fa490a13fd04d20c609fc85743fb827e0fea61acea71db60b6c75c4c339862442c1b48fde98630d9c1bf900e984309247c4428985122f525cecb9d247d0a7e610912f1d4e0a7c88c4c2198420a4c14a8ed89843486414b8ece8a1f462489482db24690a26144827f22310a2e145850e982b3ee477682f31f49302e894923505e63dca2b9c14b0ae5301e5cd916097fb44bc16d918e85172ff413f828b1d4d30067dc8fa505b63ea25fed12f1db209f48af4bf78b6a3ada5ead15f21ae0a548ab4bc1a47e44b41798f76977f457475881111f4d2e7e89582db23152e768c682db22592e6e86b82db22951c963e7894f0e492d6e18b880696ab2d6c5aa4b9584fa3b025c8c76d239123d647a8f50873346d48a78399234d2dfe0888faa96ef563c5de4b75967201a45ff41c5838a06f43034b738486091c35f4b5b8fde1e4c4a786ef048e1ca42304b57901a2fea5aacbd30d7d2d361238729195d2c363aa8079048e0c5c7cc4097801e001c04b47958f2a4b62068c11501a10a461488279050a44ba148d0d70522457a3c2c6ef0dee1f12366c7750ef6490a1fdca0900e1046e3c28218822b046c08a8f7686c71b3476b81131cf103361fd8362813f027c0664acf8076010c2a146cb83221b2a549cacf152601b458640d19ce20464068410f821e39c40858e78821f043c08a8eec96974bb49aa87c50bde1c0204ac095013218a49344b498c421f1214ec29d0506457a140c2811d9d2d1e14c9156968b046c8564b3d967a3a9c14e912e967b0a441478ed893c7337414782791d611b3608d810f1f69049e093848a899313248e5875b239913263ba8769248d0336012810901990986366802f04fa0124264961304c120d6367824700a6565c1888031258a39cc4f140cdab0620d40664b1f89ce2b8258ec31d1c3d2b7e2738ade961f00c409e959c95b7164456d4b0b8db657a2570c6ef05623b1a56dc58515b52b7e0a485b095b7162c5854ad1954e126c2244ab5953a2c9c0348bbe955b352c6aa849b1a8529f6b298d59086e341253dc0312c4529e6b5c8bfa885b29e4afd8bef085a2f6253ccbe317f610cc5ed4a778cda585253ad5651ac616046b54a658b022c5a531c589160d19d633a8d3b084a346a37cc6f9039928ee5468b8500d62d5251cc49b17c928de31287c6945b4b3432c4427884e2f8c21a8bfa944b0324602442f954a03945fa4427885e109c5f74a1d9dde3c542df8f1c91bf237c28f4a1780023f42508c1790aa658a2504c0012161280e7b4911905b246022b9d0b10ae641324fbc0311b892786703943c871b07541c649df85ca4dca4eec9752f29276e126833305f127662cb84fd2d2a0eca4ebc3671e9927363c7826315cd185e30b8854938f0584a7649c3814603140658b00936744cc7be82d92325269649a859e933b00b49934989a5ba4cda1f4c5dd03f50e9e1bb8383074d0f9eaaa949e867f0cfc1f443b587ce0fb41da41b58e8e06d24bcc56d039d25be0eb8f9082ef1eb43cd817692db25b4564806d15fd25b60348067191525865848067192925563cd817c9297112c11284868f1b112c3c6492d8d463e5a3dbc7b712c1245e8da82e5223107760cd81dd08d5240611a81ce91f304b419548f59d8204247d540c39052029c06182b48bb703142ed48ed81ba19bca7e48e3800e22b222dc45b02fd23863328667009522b62808cd08c2f232c28c42b98c2e19a49a78f97122e1b4c15c48a580d201ac5ad486f8f5a36020ecc3fb03b121ae339906090c70bb4568482d8f4e3b4a414c12512a91b1e01586c6902301645fb4003807a000a3edc8e12dad1b2e218882c84eb00c413a46978afa23e232dc69b2ed9167e3cd97668adb17fc47a45678d9e592a23bce5f10d5008e0528022885721bc3f744198b365e02207c6cb23aa043c73543ab93fe49b21c6c7330ad906a624a8497102104863c7838c81d310ac43140a3814611dc09081a901d105de94495ed008218840bb421d8f36098a0d4c79b04c61e6c3d6862108ce4a24af6804102ef06a494387bd045e168ca0b40e988ee)))) (q (q (ReplayFast.packedGroup 6 0x29c36685330b5a16c4ba480db0ab21c4c01e861e8d9b0c9408286cd020a20a415d46d5847a48f2366cb6706e21b540114325820a01c43668719065a0d0c01183250dc203842908709046a19cc34182050cb21f7c3df4719804e3d546ca47098ce6148438985af0ad217bc30087c10fbe264410282348dc301c43668546864b01c436681c481c31754192864101c11b36011849f0d99038632980e08d9b043c082834306e206a401186e104721b3416246e183521b5638682c486e31e4c21543258e761c842ea42c5aa9e49cc06e4105820a0dc43e182c5024f049c193410586e204141628325089a259c3e1802300e203743e1853317460ce43b391cc8d77379471582cf004d197636b93a486e30b141a38105058a0dc432e80230d764c4c196814508fa205c29990ac86e30dc432ec2c500e226cc0829313028a008c0e2847d065a038c2f187ff195a197435fc7610d7b44bc7bc82d9231d19764f98ad513ea01c419786cf0b3e32ac305865d213e03145e245e3a252462416c8f7286e3008c24f8371020a0b1498981450baf48f43b0924086e3008c3678371093f14cc861437196ce0b1408284672916043c23e81451dae48c490b915d225a4904ac587ff073621c465689f3112a167c1c083cf2dfa32aa0a2c14515a615f42c4858f194a327cb728c98828b16441b8410fa15a1d9c8594105821e1f0c2648501058a043c3e184c9052256245878104821f051408741c596663c4a0a2cc5f026305145ea410f8512317c0118bd50bae127c087876718c9043e36785fb06c6139c098810f13ca1bc40e245d79c06379413d8e448a8f26cc3b3933a8a234bb4baa4501827213a688b904c820b0c9c192844b2b12029c58d810509d21374b6794e2858b0b14a458260858b0b143e184c92b1209e614884c9161e055e0ab877f04f2453a0abd1c702ae4572148c291229e54f48e444c9972a278c8a744c5a5da509a162c6e1098a0b121b1c6cf0bf60d8a262c0a31026203c3638c0e858b0b14144449fa2c644cc13d921c86c72b7c273852118510b161a582c518ba44cc8c9813b1bfe3df2162c34b00e21d9c16295a504f90b16621813b2675043e27393b48047008c08783630992144415295b705890d8e011810f06c6132214bcb3d21f23b0414b91c887f70c6c24143dba6aa55e21b1c3130d7d0b161898a5c81d70d8c0758ec0855b1b541528257000a00fc7379598821f008c17d810e84bb2e4474c4111822230fa11dc09504c5043e0118307021e322a0adc0051b85043e08783070045043e011830503521bd4122894f25fa32bc2eb87f2813b043c47a4023813a008c52e8b7302b6132428887290dde1c4411d409d80462dcc0ad809d09921444158870d0e221afc39484610d662d3204ec02302b6144438894bf013908ee23086b3195d03ae5bf91c6813b056c15a80238a02178c0ad8345004614041808c8a80471404075815b0686056c04e90b9055a140413b823b248646447bd8fb91db61ba4084802303ee0fec038423b8eda30e4038409d813a1404075c30d19150276280815b013a3ee41a182772322490c37492b510da22cc07582ad1db603742848c272476127c62a40eb84ee464492186e9256a21d44778873106e21b4433804d22621af462a80eb098a1c22075d191014a16bc2d885470a5a03ac91d81f7141208ea04ec50102b61eec3b682ad14be012401d80d7013a09dc8c792190e32322c18592330736097443692b9058a0f448cb83db23f1297e3b68ed88f7714043b68bfd00e114060ad85010f764584180875b22c51eee1579161173601c2280c07102b60d140ad82af0a0242e45aa8f7b24360acc76d82ff055e30540848343055e42e418082fd14be302c238839b0ffe2b9c4018b088a0301c40ad8b55055e44c490d85011d3e00e43dd450196aa140409f90b08a032d540ad82af2262486c28080ab287a1eee1bf902c8a030374aa78b5502b60acc76d82af243609dc2808c450a621eea5aacb5500e12e4678981091f3d04460888f7702123ed2088c11702223bb25aac15b055e2d5485c875b0602297a5aac15b055e1d6c5aa830101563114899921d028650f41bf902e96ab056c15782b30eb62d543b9827718c22e740a18c410a030c2c28784710a012d5661a83011db91eee0d4870d0e225072366c7ab2af10a167168e2b1801056e0ad82850a231b345c891ca850b056c5aa84c8812b1ee43dd809484f309e487c4095a7920252141c511050a0a0c76c4b47a29e2d1c7584c01838a41f2140cc0105060a02600cec1050e46d213cc27b04f246d25cac9e3172a43e22b9c6df0fdd0a2e5cf87f282b72f4c0ad90b9048e4254600828b00e20bfc72a85730ce61fccb74864f0ca62e7c180954d068e512464584df0de630a62b485ae8ae701c40ad90b918020a2c2b982ff0b6216b418084bb01fe5d1c2ea8cdf0599301e3238a0a98032f4c0ad90b9060231125ead04d20c609ec84d48058f522014a444b9f8c86510a145cbd3051509f60a5827c85171fbc3c7834b0f360a2c13096150ce62ddc0518c93191a32442c28c2896ef2ef44098bc28517317c0a48c6884ff0a2c0a2827e93c30bf4a0d4219832a08621fdc2352f8d056e1fd834702b60fec06e867316a62dba1fdc34b027e04ec3708c9d04f9056e1fd815a8dc30984363d48b0616) (q (ReplayFast.packedGroup 6 0x2dc012830b0602008c38e86cf055e0acc377934d0bc6044412e852b2ac61184005801d2cda5a5c11c80a5032a060495b40a588de31e44068a5880ab00bc1a2802500aa008ca0483450e3a197415d839d276200c42948533009a158c3ab86f72af2371202ac37100461bbc9a6853301060b12024c131183500be0248055005e044c012404980aa00bc012802304c2029436d8119004656e438e86ef0eae03ec2ad80b72b5a0122052c2610992014418c82790f85015601194ef014a098401780550f862cec012405581b60154017810b028242bc3bd907c82af1e6c259410b82161dfc3bc91c8814b036c01780a50045049e03c85a726aa1572085d1c70ef648f204bcd5b14e90156017802300aa56e404b8967199a027204bc02300aa1b6c06d802f024d015606d8055005e008c01282910216025a098d4c70cb104363c98460821754e459d87c2812f00bc011896700de009406d810b0e3a1b2449880968217008c04e80eb0a6613bc3a084b281b7008c012871d0dde1d5c4f3928526990156017802304c20154052c2910db6049a02ac0b7005e009401180552b72027458f806e80ab008c012871d0dde1d5c4f3928504c200bc264863f02ad00be012830d02620d1c0118025021a04c438e94ef0512259c02a80710602051499d80db00c20c2c2f18467065e19749d885090a5600bc062804d013216bcabc8753132e0a72026c6252dca06f43e2402f9b363cd47938f791e7a3bb47b48f7502460134374839b0d86029495a848d005e20f4436887126c622cc40d8895094212740b483cf030e208206dc65d2762142429580db021609f40848fa7047a3eca13eceb905b23a9a06dcf351ef239c411e8f7480ab008c08680250e3a53bc1448967028a036c3648055102e5b94abc81bd8f561d5a06dc0250046036c32e93b081b7142429c853324723b5c36a8bbe80ab550c01880db0a7214cc02a4131821a008ca77834b04fe0982086c023004a1c7436786ef13ce1d5cb7293b082173b640848fb680df01bc085810c825b031c96b412785220466ad4828282270c8424140978062553c04b80d680ab02649ff862500aa13aa060c0a314a9020e24a8497122901be0898eec804b01bc012941b062a01bc0418023004a06a4391824701821ebc4a78718821b3eac08691c6810700944f0806f80de020c38c41139ea2044c7bb4083804a008c17f81a900de1c8c123865d010502deb818b07101e2c8a04bc01b07b6550a041cb4b0f7d01be012802300de1b3c082870d29dd01be011802500de020c08c80970d9e1c8c038873b2b6606ac339848328b6111400b80b7016a19643ef80cd14d5025e0558031012e035a08cc083068e0094037808300460bfc0d4887d0d9e1c8c96482b3048e0d8c17e83710d721c2c04c86290b3e1214ab081bd0a7e1934603410b8232042c7da40978e46516c47c8486810701bc01186cf004a1c8c12380710e76041433986a90e1a1c2c3d586f304c2049c702812d0a0206ac04b86291416020c9dc81930a421f7c95e9384825b5ddc1428098824f008c01286cf020a1c34130806f02620d2a08ace570ece394a041c62901061bcc3d5870b0d5219cc0dd8a0b27ea064c4569384812f13a40968233012e147c22b832a80df01bc15a802500de132408a80232ba219d409386cf0e4601c439d95b30ce614ac290956303561c8c2458483044e516c0038017016a05ec32c87df074906ae6f28e2b05ca3652093c0232ba2259c78b809c822b01bc26482b504c104163918247014f0dc4230406f80461b3c0128723048e0bfc96481a906e21ae4a40870b0de601bc05385210ad20d1c2d740a7804600941a380a68187001c25840a785fe5b6462f82fd028a259c72892411f6a48c408887ff258a14a465395f52b8901be012824700461c8c1b882ff035252041a5826118ba1d9c13e8c428093012403791c7022a3b5a037c11702323b02024cf51022a39c2012c0a7004a00d41ac80a72b5a009608280c3004a0d0c15e4025864a041c06180a7055e09dc0118071024e1c248a791cd1d823d448da80252b160124439882f00de06acb1f9000824f041405382af024d0c960618713014e0abc01182430cea0c942d8429d8f4e1182140c72f089104160538281020a00d41ac41058502522c0828283057a0982141c283053a453a140c105064e008c05382432b5a0dc414087130e1a156407d807924e6169c33a45598db6090c30f84610e6e16c42ac4281820a522c1408260820b04141a280c28ac3028c4078813181d0d5e33983570a7d041605380c3055e0e743df802316161b6c1218bd713fe0034a228b4b0e6e1c842d8856102091c6638c91cd0ec2472238cc7690ef6491214ec28305391c263b4919305a63df214ec29d1d611b8677d8f750b7e3dfa140c281168d03460688ec11ea2045c8e34105a556175a061c0a729de008a053c0c3014e1f0c0828327024a0ad2366cb6900e1030e0538105064e030c3e146758ab2187e3b3877f239915668e387692481029e0828345014d0c9632e83710e6e43647dd9481169508de1b882c4814f0c94184941b064a0c2408280710686008c1b880a713661c642f187ff0ece4cec11b85210e6e15640e28235133657d440986748ab3296452d94810d7d08de2d685b102061c4c0e2978b046d029e08283250046) (ReplayFast.packedGroup 6 0x1c74122810d00061bec011871d010200960018025060e1bd40288023005e09140d4837124e603845e9807105f603742a340258046014400186f50d9e1c540178245009a016c0d487d5016e009407a80eb00a620d4018959727fe045419483af04c60254bbb8e2a81eb14cc070405b8dea1b3c122871d1e1608f2026c02300a2000c37a86cf0e2a0914285805d2b32565c002801500b63a4caa992fd009a055c3f8405b8006008c028802f0a16566402685332b9501360269599002a1bd436787150c4a091438e8e8d0dd64d5402d405180a2043c0d4800305560aa401186cf0dea00bc12287130faa02dc07a809c821f014400182ab0552008c36786f5005e091438e81271e1602dc08984c501d619ccba4405180060aa4241831d061e112c028410582a63b02028c00305520a943e18051091503d607580838a6616c2028c1a90006008c36786f5005e0914068873701b900be017805100060c1c0a1813f021d0206122806e80a30144082948a80a301c4028802f0006020438c80030df6008c38e8757063a00bc189805100e20204adc837101ea098414b8053006204f4acf957701061eb450087da81eb0c7407784872b3e050407a4081804656e412286f50d9e1c543128371010206a435c92730e461aecadf8329037a061c3d683af08ba181c2cf813117761374a4141bd81de061e5e6959881031b3c37a871d0eae1bec122818713cd00be0178003037a0204181941a810306f401780510006008c100808104c108f612286f50e2a189408940818cba0bec038808104aa052635f89b2810301c417d83030cba1bd438a8bd3140626cc2f184710ffe1d9c99d814902960204a0583cb171d02066839599078a02045c74201868e06f6028802f0006008c38c804d8cba06a412286f50e2a1894089872303821f0a017c02f060e000a017c00300a2008c18987c30db61bec38e8245063a01340c389e7005d061e2cd94290c4a020c320851080a30d14028416984fa39c20a9ceb9059e3a9a085cea71d0a0dcc765405180a2042ca45413184662da2093c6fb048a1d5458e410d8d423c2a082c1050005042e0018051020b0c7499e405180a219d4085800300a201c4011826b020a5024391810c8217000c135805106e206a4122810a820b049c3e1865d0209049e12281a906e249cc36d82a505461ae40a8872113fe51141ce95f082174bb47dd4051800609ac12280230e3a0dc42b7800304d6008c38e8757048a0c4c02887c306e201c497686b90c66042c2b1810d82822da2085c5ef0c02280206dc02300060144152871880df4bb43df4051854a1b6c13582450e3a00be08687be804b01bc273809c8007008c012802f01b6054c36380030262507c0de40038006036c093802302a656e401786c7052208043e680250e3a1d543a8807925da1fc4028853b0b4e042a001c02f0d8e4cf40128321004a008c09386ef0d9e054cadc80db0e3a000c04183710d72091c10081870991000e4f395b901761cc4299813d0006166c264956316ee028c6468c93191e25dc648415382a605a2060c0c1137108064f5881313dd06f611a90ad0efe41f20b4c127005e008c01281690e722f4c10087c282d3008c012802f267a4ec436d83170f8504c62998130824f049c0a9c6c7005d049e093802328120adc017802502a605a43398127005e1a043e6802300e20094a04873904021aec9308ee306461164231811902d2049c0119409037908063aa8079048e2d6a0dec0230e7200bc0128b0d056a061e09c86cc82d3008c0939409056e00949a6802282a70c8499e41318eaa16b2093c025005e1d5403c87510f9a036c34080230e3a507c3d49045267a0c8418b845f0f86090c36d8809098a4bb42dc8ae5105a19cca3e934b06b6058c093806f0262080414041318a9e08cc0a941278b4e136409341199d5e079a06dd4c9005d01463d4855c809b1c7412186db1c3d00be028804d005e05a415e40a582c60d6a028c0a500460094377802f0d9e013402882b10231029e9a583a480a30294011802500a21c74377875701f61b3c02681510b2e4ec2052c023004a014438e86ef009a00bc05281390562008c3678071020a2da2052c6cf197a029a028c04d005e009402884830916112c18b80a50f86036c15e8483062e0f743e140db8486008c32e871d0dde0344359856681a31ae49aa879327de08c2052c023005e013406d8023005e013405280d10a6618fa068c023004a013402884830642020c3778236814b502415a4051809a00bc01180250e3a02dc0988319014a1f0c12186db01a2014401a82b10f7e1e4c23086f70f8a55e466b40d18e3a03442ad930b0eae16bc29586ef0c4a5d2a098c04d016e029404e802f0046009432e813102d30f7415b41318dde1c4c5708119820a1f0a089d2ed0bc102960128023005e013406d86ef0cba1c741b893b108c214cc00586b7014a32f206dd409056d02961b880710046197405b804d005e009438e86ef0e260ac4a4081051746004c12480930672163c2c8971307323422026c025061a013202aca97101a2a62026c02f004a0d0c1a28055014a0dc403880b706160c04011871d0cba4ec402680db04862c2c23081110ea616ba06dc0230cba02dc38e85e3140611c4b92933b0b5e1d4c2308a59101a2952052c055005e0d0c1b88071068a))) (q (ReplayFast.packedGroup 6 0x3434485878f098e098c4828d0083f300bc0ed80a30cd60134311868d0ad61d2c20481a500c5076e01780a30cd60134311868d0ad6549c997874b27124a0420480fd01ea273c6268c530e8e1f4c1f38063021a031419c866502e6183468681eb10a6215498889210b8a170c3c784cb11524eda017c04d0c46549c335868d0ad61d2c9c49281047600bc0ff8aa517e22fd421787a903f22f8c0ed82018f9a363a0fcd3db0fb207e45ed41ff805e0134311952700f219ac9c481ff128a34b20ffc02f009a188ca93807903fe26c469641ff805e08ec02686232a4e01e4335868d0ad64a041a087a9040201843e6948b104e4c741328d2d0d8e32f20fcc1911b1e18dca27402f847619ac02686230d1a15aca93874b27124a040178aa517e22fd42178bfb14f212dc2a888dd10ca4f940ff8be3086e08dc5ed402f809a19ac9c481f9009a188ca93825d250201343a5866b0c46549c346856b047608f41a0842700f20394407802f137a2ffc5f788bb10720f9c25b971b023e303443080bb0c1a236cb1297b109ee1d8426784990a8621ac3f387370bcd08f611d866b009a188ca9393892502102403881f9066a08f412ec80f181108f6072880f046e2f84b4e959325c65c4211dc04d0c46549c03c866b265e1d2c5d589931a5a203c5da42378f5a06644b2845113ba0ee20d2c0e503aa031431581a484034a2c41c8110809b28540264187a8ba4c6a0a4c46f010504862909296809b19ac3108691005a0132029d4690ffe5b8a026c04d0cd61884348941f045d013633586210d2208bc346856b2a4e4a04204804d00a62cbc5468b8517122e3c33b84b70e8e04845b887a311322df40f088f700e22e2c66280c50b6618340f5884f11aa23ac2a88185130a50ca090c6212a4e01340298b89171e1d1c9408b85151a2cbc3358691045e1a342b5842102924e54484883880a7028c100404d8cd61884348822f0d1a15aca939281009a028c02980eb16062c2430a84b70e8e06f457387ad024204143e0878f0f3654c422441218f5a12dc47b93950892038c2a888d72532214450640538cd61884348822f009a1024940812100a601a40c341bd8cee08da0c3c66b0c421a342b58071067203140b58d0c80a7028c6a28cfd0e7e0f0468e88f700a63502090c66b0c421a44117804d0812108433586210d1a15ac0a4807110760314973816b03d5013633586210d2208bc346856b2a4e4a040268bfb17ea2fc45528679096e18540348121037a2f6c47b818b0f46500c40888430b6623aa090d28117e21884a938bf514f210849ca807101c60ce4447404d8cd61884348822f0d1a15aca939281081208ec026842d03f20d040c3404d8fa623dc026880f18122ffc5588b7517c23034b4c8677096e0f2430a81872806062c2d9823d108621144e988eb123e22143b087a10742048498d423b8cd61884348822f0476108211ec8bf26c61344b4c81ac84771884a93928111ee4e5402680e3101e30245ff8ab116ea5a641e4836e846f062c3d185c11086235431888ea8403203c59c41f9901e2ac20dec42d17f629e45fa8bf117c62f6c33c84b70c2a1f2c0c587a3100224e449d88b911b618c20c3c80f17fe410c5f0411583aa062408a4157888e4eb43c641538e0e3a2a029c18b0146014c06280628293028c19d9394828b0f0c0c584251f9d04c62fb87ab2549049ead18328824b183c0b681ae822b183c0db816d0afd04462be92f0821f292405189ac821b313c0518bb0820b2bc40518aa281fb2aec0518a9a81eb31240518bac81d72bfc0518aa681c30d2c7d684512e660ec42fc83eb07de19642aa85570659036e5c783c11a0d03460ea887b03f2108c96740959d2e2af4788408380ae38046834081989e10d469140579306015a037d3ad01f901760c481d50cca05b49a293a280b73134a5a8d0080af5634617405382da54449d140518c6a47ec9e6851c809b028c19b8341153d00c61f98506805f15f4b7140258b121ccc5034023914a326a001c003004a0c140118003004a013418880530f86049453d82451abe00c4ac2802f033208ec9f3402f824a29ec4ba9692804700bc0018057009a008c02d95b900a2009418f880304c20c440389777020a1d14575402f80b6000c012831f005d015e011804d00b656e400180250636014402b82452d26566434d86a9052e201c130405b8006009418887c300a7008ca77804d804a000c18f804d05561c62026c003004a0c6c18f941b00a20134188802301b60afc3e18713010602dc5b3805308d25c9476b8b45238d014e012800306221f0c011865d009a09ac18d80530d5a0b12029c26b048a1314976935501a219149dc93ef08d5014600183fb004901360018025063e1c64133831f06222f1c3e1802f825619d2012c04d000600941538051005e0d2a012c023009a00940288003060e06a4017834b04d608da012c051000601341838303004a00bc011941b016e04441a5830703520914135806f0e6e0382028c003009a0c1c0d48303004a00bc1a1805300a2000c63594cb0c4e008c12280dd0a7214cc27586ff00ba49cc9c887870855014e011804d06860144adc8025053e0144a64804d0686000c1838025005e008c0a280dd0a66175a028c04d00e20d0c001830705f6009401194ef0291013602680250e31013600186fb0046) (q (ReplayFast.packedGroup 6 0x1ccc068812302e607ac42788552562232cb2d84f900b50346a20867d0f5a4f9c13181990fce368426c40b381462c0462581a51a8d00c602693c50062039c26693c50c42102405980d1036a04b44cd8146836b07f40da81fd0146211c5c28d1d0c1e1cfca988f8319f903469e284cd02fa00bc47094410ad619b4051867d08121f4c0f080dd00c6270c0ed844901a204b20edc1fd03d6360c42a86590e66232cb3a41b5820a25bc0754187814607f41dd81eb170a34fc429885509f24c44465846c816700bca20856b014610245808b871a7a0974034806313860ce46864031a78a039c026866d2caa13349e294410ad6028c0be80b300622a34581874704ba061c0da8104830f19b4b2a84cd009a028c017867d03c2037403189c30e66360c7818f011daa4a92018c0b3009a4f140be802f11c219b4b2a94410ad6028c0c38b8b1a9e05ac3a380311a4606d63e58d88830f031c336965500f213349e294410ad6028c310840903fa07ac427885310aa23549b19311119624840da818703b62e24680860f0b81076e06381eb10aa232c4299311109e23542d980a309f24a3428d84990e621d1c3ba80651a1a12d42ec806109e21714387870b0f1e1fb43e492fd113a075c517418783fa031c05187ad034252dc0c38b891a420e8c647418789f2146c3a3877500ca12d42ec90bb030d06d6063866d014600bc33e87d303c203740318d832efe1962059c04d278a05f401788e10cda595426680a308122c045c38d470e8e09740188d1f03ae1cfc4fc8cff296e3232018c4cd0cda0134051802f0cfa1f4c0f080dd00c6270c19c8d831e063bd401892a501660c2c20386a7272a20aa0d8c0a311ce2c22096c0a31a062e2c2248d41078201a4096414781462e2c224956d1922031c1e592d6828b028c61781ff19f9048e051810d0892012c0418d02809b00bc026866d2f2e13349939441283215ac2ce814b028e048c5fd8c0516722ed45ff8c09031218540da83c903b605540d88c0d178a210c3cd81771f2e0ae44468be12d3a1e7412d87a10751048e02694410b3a5e5c3369419005e203c5f98bf114f22fd4a4888d72532097445880e7102103a61e483bd165503460388733019219b4310802f0cfa1eb406887c10f8a1f9cab48f011ede0dfc79740d186720324b198d8d0f065d7a026c20101a22ac45fd89bd009a4f141f38bb5181a198c0918be12d3a0d04204807101d25c4431b9663114d048e06889bd009a0f9c6069441040200bc9f382630f5a06643c787e7156215ac33e80dd00e203243998da1196a13645ff404d81a22fec5588341264e51041008409167208bc0918be104ca30242cc8bff028a2fbc492804c84cb03445fd8b3904024c9c117812317c22ac427c81b5084224940388c0d0c1e198c45e965d2cb5048e59c8ab1068251042b583c9036a09940d68849107e048c064807084cb2ce45ba8067296e2f120dac16727ea5a62068c80f134e03441f38811264e22bc55294410ad6080401780dd00e2032439981b517b61e8c21b819104ca2fc42a68cb5119223344469311074e22c2132caa506720324a20856b0b3209e42178639256506d64d383e7102251042b5867d27ce098c3d681990f1e1f9c65a8da109b22fc2068c80f154a4c9ca208201165e08bc1358be30f9609740da8bdb085a1e8c0c58b65112622444258939104220040688bf0836b097459794410c421eb40da8bf100d209920dac1a10f5a15ac310867d0b320344a5b8bf5177a13e403383cb035a210c46a81b50a96038c25a860708ba130213cc733019251042b5859901a22fd440084f9126e231cb2d85190cc61264ab1881084d74c9c1178aa50cda00bc33e892503c20374038817d04ba03243998f011b061e0c133c65d0e75099607387c512a6204212ec16727ea331211ed4a90d321efa0edc61503b508ee0d38067156908060178bf3101e30120ffc1d51f2107f62de80a31989076e331816f09361e942ef40d18b3229e2041c1d512f901363fc8c0c805f19ac02693890e96188ca938079005e028c04180d112b634b2068c083005e028c02686232a4e01e43a580d1149a34b2068c083005e1ea406881d50402020c0268623005e028ca9380790e964a045228d2c81a3020c01780a3009a188ca9380790cd64cbc3a589cf1a59020e01780a3009a188ca93866b265e1d2c9c492810812076c04180eb01fa2c0c584895b020a07543a387cb0b422b9c131878f07ce53e4224408383b600bc051804d0c46549c3a592810812020c6a98d211a7e29340eb83e71a9e03447478d0081a3098c3c794f881071024940804d0e9619ac99786232a4e1a342b5802f03b6028c0ff81d501ca08ec0688083284207f499a886111b65ec47d78e7d0e8e18d498c8d0681a3075405182630f5a1e3c3cd80d129f2355a068c19901ca07543a386972f62177446e84d310ca018437c80d0847735146d78d1c83ff01343a5866b265e00bc05181db250203d44e78c53187a1d1c1f3810d0c1a07fc44c8c2e83ff098c3c7953083f31eb40cc83b683b700bc051866b009a188ca93874b27124a0420481db03aa07e40758b031612256c25b83e7089216cc30694f9120a27320fcc02f03b60754051866b009a188c346856b2a4e1d2c940840903f2354c69f8a4d07ce018c6a780c5067216cc0b9860d29f2) (ReplayFast.packedGroup 6 0x2ada015d4c900560a9c02c817300c620346238057044e070c67d80710322107466184231ad9015e031880d188e01640b9860b0cc205f45c1805719f60f04455896280af016451984230c16198434280570006121420e954080af28cc21181d502e61024016892312c608fc023c3811f7900ae02c812d101a182c330802b02e654c4977878f109e4b9c13193b9256223f4a368bcf15de162c11393871a1500ae096880d0c1619840b984132a624bbc3c78791109e214c97392b1262223f4a3685c3179e162c1028963022a015c1e5802b008e55d4933420596f628dc5c9412d901a182c03186610d0a2b040b98413000600b4038812d038630ec8ac834f040a1e3c3cc87e710460efc60c948f06925cec29a929d061e53fa102d3ef0f7e4ee4a3c95ad2f7a53ec60c412d8c16018c5a795310142249c3c78c3b0b161f1c3128c5680c7018c492820480c708149df812d101a04bc33080a31aae182c2c8868711fa4b9c1278062840b0814097880d0146507c693412d825a203409780a305124efc56e8b08851304b44068205025e028c5788e771a4d0a06973824f82e60a7a102c685025e078e1e884212536000a0d8c01f092642f2037c44b00dd00460628070800b0014008820482ff1d648ef412f825e04b60d88685025a0a0411c824f055a05fc0f1859105110ab60d88685025a028c14082390cc22a340bf8b7d04ba5ebc97785d11715093e0d88685025a0a041274289814604140508ae6836306c43098685025a028c1408661051202dc62c9716851306c4342812d050208e49968289016d0aaea5b82608513028c4068591124e349a0d8c0a303620a06a728685052e0a241558613025a1984156951d18b21984406828085731644a0842ad854e02844068aee85571a14533802d05210a9e4068afc85471894561429f883a32e2144c289053b1a1414bc41f052322ac0014289a9ca039c144880d17050a263428413000601640b9812d0cc200b453392ef25ce23f45e7859115323a3c544412d825a4efc144868505090a26227812c83c7184c051881f124e23fc0f18cee850b028c031842104fb1074001412da192028c342827d0c262034096881f124e23fc6939363274e0a12096c80d0b0a04b2142c0a30b82341a141c6730a2617d41d941c98b36072213ed0c904f90a069c98cfa84ff20346a6427d814606c213cc80d1a4d03462b880d0823302a408c41ff85da07fa074c0a301d109d608388f284d756b4156426586f230c212dc02f129508ee3d3879484231f3c416420588e605e20aac61502a90216225808483770cbc5394033806606ea100c381223907fe65d886283fb1eac9f541fb854e09d20f9c0a313a905965af816483e31f74a2f41ef96c6147c90f41eb8e2613ca0edc80f181d06962be81a483a321fc42a41bd833257620dac80d18a506c64068b8e825b35342c58579025a35120c3c9bb0146295a0bbcd0501462f7a0a3ca4b0a3e0a320a2cc5101462eca098c3052bf104b66088d5282474c5c11a411fa00e47642df91e8821b10c48bd40f388f611e41ef40db81462d0c0868c4d01e603d2068c3390192039427c811f11a620e43178c70805f267401780bda08a1082040c2050f0501ae33380cb01a100be4ce802e80b71efc3e084e728f1015e0ea8988809b239431b8516806308ec55a806b166100be0178409009a028c336944100623534333805718a6016c2d293890b3a35145c78d530c2a03cc6ab93f502ee059c06d896280b70134051803100ae314c0ea8a59005e3534993866d08122c2411780c7116e0f9c6a98d572caa52346a24057805e013405180311a9a51042b58409278a13345c78b0904ba06c4427885310aa235445f93631196015c6a28069108e13446ab405781462c240638667288215ac33686212caa354c27c928d0a3612643ba875b1a1a01940308961096a5c1a018d4410ad64c9c336804d014600bc33e84090062016c05e93890296167409180812ac61e6c9fa817700822f2c7cb8553282e1fb43ce81310fa6119402b82108103199c0518409025a05145c5810d010251c20a2c667014607f40a281d51f222e148398d1c828b31344db80f4825b199c05184090fa6018c0658187021a35041c68d4e824719e4a20856b0146312c5c38d3d1a8e07540b581890c2a12dc3a381bd19fe05dc470804b28e207bc2d980e18ffa17a205ec05b00624c9c017822f017a0f9c3cd892c817b0134018805b025a102405e80fd089203ac0ea8f92817b0134018805b025a4c9c11794410ad6028c0178409017a1eb49f3826303320384381878f024604346a08d23010207543e58455109e214c9588897117e07ec0e885e5069a01acae38c908247031c051817303d6211c4278c491a3a4ac40ea843507d254c205ec12302e6031c05181eb108e051442780bd189103860518063005e0374993822f288219b433e87ad04c606643f383b50b560384b19412da64e08bc051802f0812043c6258d3d07ce0754025920529f2213c3c792b104c652d467f40b3a5b652d202dc0310cda0134051802f081250640f8965500b60f9c4ad89cf149a22dc087405b805e23843369655283251042b580a30812018c4e180b300b603f42248b0303aa05cc27c80d18e6607ca02dc409005e51042b5866d2832595405180630166270c06e88e103e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c412382430016006407d801f0822000c993822d08fa054a00fc0fb003e11f4993817a803f01c4123824316c60bacb1b801f02f70a444dc89a3088620344de40fb848e09241fe8071030e54ac123824907fa4cf40388243001609140bd86ab064638645b180fb28ae156c4ab8ba3003e164451e417b82f6091c12483fd00e2090c122834313d2093489490d7073e59b450d417b848e09241fe8071048645e4885952902f5061e038824704860924208818703163d8488582db07aa58dc001801f8016006400f418b830e01c4208824704920ff412183d92371061e0388411048e090c12491792a5a439a0bdc24304924eaa0a9c0d716c5047632193e0819b53bc129803b14b901ee009807b000a071a048c2ef21d90016006800f000901e615e96f3056901de4068c04809f00343f7865d0cda1884baa4049901a00349b089bd0239007e65f80d6803719b4b2a401588820e22006d15113e20124066800d1302028c4b9400d8d5e1acc35b86a90d4211840248015001a05ac4d480cd264e08bc10485a8802b251c051895c801b012406680790926003400f86a90d42005400d8091009e26a44cc83cd00ce06b49b188ff00ee261cb35817b13561c540a94077830e20c415c404f802a0034066801b0122012435786b30d6e1aa435080a313da019c027401b8092033403c867f001a16dc24a80150036018404986250e260cac2b58599030e20c4309868711fe4d8c0d781850316181c3d689a10146288200dc0490d5e1acc35b86a90d42006c051925d009f118402480cd00f2124c006801f130e59ac0bd8a471d0e163c28a85951d11006e02480cd00f2124c006801f003600544d4804f047208bc4c386212cd6456c0bd807713562684034858f0786062c74481b30b2a26ba027c0cd00f2124c006801f0036005402789870c421a3cb35817b00ee26bc7e689aa809f01244d48813030d0126006801b01ae125c35785b7003e1a8400a8049009e57041a095f5083e1cec1b7404f801a1a8473d86af0d42033402481b11d06003439d804f005a000c00f84932ac605ec2db84972bea1acc1b08264809f012435786a10362003403c873b009e040c225801b01ae1aa410b85f30c0a06a41a189488363003400d80d700e21a840d84049801a006c06b80710d42012412b81b183620d0c20d42578092003400d80d700e2033424986af0d66007c350873b2ac61094339805902f608c40d4834304ae10ac21f8426885701e433f8493092e16dc00f801b03ce3a4494b87df16662872213c41f20ba1f4c1aa41a980e200343508e7b14950126006801b01ae01c406680790cfe125c35785b7003e1a8400a945b2b8206a41a084270e76107c3e98673090e10940244427801a006c06b836f005e08c4146441b84ae0dbc20bc47f1d9906c6038800d0d4239ec04d40cd819a4c9c8a840cd882e033411580790cfe4ccc00686b3003e1a84016835f1cf606c41328002819b033411a436f80e242e40d4921e819b510434480cd0d42106c21286af0e75033620d802f019a06a485c8341801a1a8473d40cd80f2106c017867f2666003400f8a5d2c2a42543f9896b019a05240d88a7f0682028c4e88a2114b60dbc518442580f2124c24b97a28837003400d80d6882f1acc10f914c868326a41a0894687f714cc81943ef8f9a31d21f4c18b29a50f9e22887b716a10cbe249954d0b3d0aee19782bb0631048e0cc812325e506f63da81bc87c3352c0518c0287b719c43cf8dd309561b8a1ccc41d0822105c5f1417f82fe476c8f1875d23c905fe0bf876f0ec6479a0bfc17f23b90c66927876b0eee495215dc7650efa494a14eca430ef61da43ba9254852f0a5c14e802d03850a7614b819927061a140019705005601643d681c30c520dc49f38263044e45343c782bb073255f433987990c5209144ba83632d764bb214bc685053a000c01693832e0a29b417b802b00b20aec144829700ce0f2c0b78318808f011c7e3429d853a4e0c0389705005610441e7c80d17dd0f261688ef30b7e3d021e2c2e905ba3fb42df916c853b1f4c20f843d27420a7420f843d27061a14b82905d06a20164118834905460c7c14b816f05121e3c56b43b585ba45aa0e2cb332a4a07120d4c30105fe06a2011c02315a90ebe49a88c48753066437283b0855b0ab45f0843117690e9e3378b0487470754a1f8cc081e303c403c859b16cd09d613a8adb14ca2c421d0c70d2de10996ab8826506f60d947ed43998b2251cc0b3838506f60734ad6863f223d0c7e18f8bb485770aec19d438d92a25e921b7c7cb267e52d2151c7bf031e1f1c4a782a286c7193c3248a0b25f90d66595806316f104be5d0812f1671070e82e81c286772ac40158b22864b00bc192433586ba5cd495040a7814e29aa196c70d2df10cae24a849309d50c96115848a86430f841dc431f901a2eca18dc7ab0c4a5bba18cce971f8e54fc9e9405b8c52016a162cbdf181e2fb45d983bf05890c365a0843717050b163e587a30d950aee4068aae855b10d42198ba6854f1cfc5764297966e203459c4289978a20345e1424f897a12fc2d5423fa0920da482542058826330a015c685052e00ac02c820500e207540b9860b091d0816a648059005605cc0318661101a1644623841b179d04b64068c46822b14a494b402b853a00aa02bcac10e7e) (q (ReplayFast.packedGroup 6 0x1c40c19359021502866e5818280b732dc20f80a106ba016a050c02d14cd016e03b8071196e107c02494ef00b6032c398802f081202845c08c8702d6093419982f921422202050c07700e232dc20f804929de016c06594e50d061fac3f18731005e075c07d834f014204bc656816b049a3f6c6ed90891e4503ee065802f08120d6463e816b049a0cccb5f81d105f10286017840927b2226439f889b16b221fc3b4824d05f1016ea72802d00e200bc5f68c0f1786299c126833306ba2f7c1a7843321ea11e48864049805a1f9c20f80490db624cc39d80070012016c3df95692e71016e39087e70fd61f8c0f38cd3199e1e0c2fb87c08093016c050841f196e0a5c1ae87e70fd646ac02481831cd25d1432e93ef0e7617dc2fe878280b7003401687e70fd61f8c00980e7132a12a402d80dd0ada4e1a02dc7eb0fce1f8c0738995094e1c8c07d81f702ca028420f8cb7052e0d7403b82970b0a2034038810b21ba016c5f7410b984a31fa02dc02d08f243745f082ad069e016c8ff40fbaac602843f186d90e764ec407d8049005e522418f40fb8e421f9c3f587e3101a03eca448bb481f71a0c4e0861b1231028614b807700e21f9c3f5841f0e621024065802b00c602842c280fb185a075c4938b3f18ee2c140b384990c2e5afa07dc0cb0cbe0754b3f885525ce232c47e85190d0e1264304892e81431fac3f3802b02ca018c03b80710196107c65b829706ba00b439884090b0a03ec99e80a103aa59fc26b885310aa10c49b188cb1d3a146418684991609028601593f7083e1f9c03b8cb7052e0d743f5802b02ca03ec99e858500c601c406587310216075c050880d2d7e2d3c42a8b0511965992085c41f0fce01dc65b829706ba1fac015816501f64cf4031812c81f7161403180710812108c0c18167101a256407d81d7069e5afc035884f0c6a419a07dd4c9188d01de20f8cb700ee042c087839506ba437423c802d0fce10240a9802b00c6203462d8d31127e03ea0b2d63f2d5d054e0178d2f1ae20d3c39f889908662e5c3b3876123fe48049f78adf28f1043e08584790fce3b54017810f1a1e1f1c32e87bf2772063c2f585ed0bde0aa495d410b805a00bc085810f20d2343a087c297101a5324688410b80ee107c65b839506ba00bc085834f1a5e53244068d30821700b43f387eb00e200bc0858d2f005641e4199880d190634c47739340821700b43f3802f021653246b8873f11322e5c3b4865d277240c429a932a82171f9c204802b01422034a6480fb80c6316c5cc8191086225ec63b4077805e300ca64807681b30d0c40540b3936a02cc2bc857d162d02ce4da8b150b2235aa049c02f260100768cd8f408033059463691068027006400f80d9143e004c1218249134e018c4e78191003a294430581730126296499e842319865cc43764093934e05cc03189cf032210dc4558cc2803b007400f8019134e004c03189cf01b2287c12182490f365ebc04980b314b1007600f8019134e004c03189cf01b2287c342801d00160914124817904ba08cc0c38fc5073e3efa06cc01f0032004c3428243003a002c124971312fe184c4d3817904ba018c33089cf046632cc7e28fbd08120d9c4b1409398ee059ca4d840914d500664098013803e0304005801d003205e401782430492004c0518ccb12e1006600980a3005e024c0de899f0cda004c1de809304860074005824907de0604ab840138126007c52a802f0032269c06c8013139e19b407d8a2f021606f450f410b88260754218941310ba4b9c1f7920514a103ee01784592d2d036600f802f04860074005824902f232cc009822e8033007c52a8019003e2954017824704925e5c0c380d908460ff451740d9803e269c2098247003a002c124897f02f2243c0c34093803e05ec07d81530033273c009c01f003a002c993821f02f2269c0178243001609240098223043e256c4bf816b00324a04522809300d2042c73f836d1d010066121800b0032092408780d9018e3bc477b836d1df5054e07d802f04860924535801f02f6054c0c397150322269c07d878f0f364c9c528822902e61bb44ad860d217e29149408a48830f007c4d3801d001605e44bf8a3327ea29420bdc80f003e05ea0a9c01f02a605ee52c80a31379054e0068247049203ec017842307fa007c35a86b1003a002c00c86a302a628bc2198273143d054e1238249005e108c1fe80a30852268a0a3c6830cb104561328c3281f7007c06040f3848e090c3e1401f81e6007c016841f00e200bc00e8019048a03ec2448147144e111c4c581e70229051e00f8071005e107c51e80fb048e090c124834f18fe53fc511955115c61f9c1e0853903062634582882481f7003401780710d6a1ac400e800b00321a8c23c8273144e03ec1a189ee81e7007c016841f00e2090c00e801904920a5c0798a1b133e018c01589c903ce16d408a90dd08f228ac21a8a18822b091c1218019028e371c1ef811515c503ce00f802d00e2091c121824902a61224079834f18fe53fcaa88ae30fce14e40c18825160a5ad2079c423005a107c2048071048e090c00c89a300c600ac4e586710322330c079814702ce18620a9c41f21ba054c4068a4082a701c423c80fb21ba054c219834313e5054e23c802d0486092450c40fb84860914124824d077e446c4a690d4803f) (ReplayFast.packedGroup 6 0x3b8c0af8182819f374460d409b84ee18ec94e809b00e2093418b8333019e440a04dc00d00e20934113807b253a004c13b863b00b6026c2e985bb032611143148333039e3764881813d2c921dcc82a422982f205f4020892e843f312c0518bae842f5b046a185751aa1056693a9395203d011e023821706fe056210bd0a70716412a10ac215114608fa10acfc51f8e0d9c7de4047808e3f52104c209177a0efc5ed4209878e0ef45dc4207adc25c9458341d18352377c72683751c6d06a60d490811bf106a61b383811c81043e2a4810f03fd0066527801902160e0c1c0925b03a206a47ec420184023dc41ba8f5e84030d9c1c08f66821f0e0c1bb810e83ff17240ef41fb854228b20e8d25b06be3fc47fd8009070224cc7eb41bda5b24fbc0be41b38366461c1b3917e83670e041ba9176836301c45b1847b149506be04d8a4f0fce00641008383191106a61698ef0829b43c41778f4880ff44f41778f8680ab0154038802d00b601fc0d7803f083e582c000407f812a01fc02a802d00b6012403881a900b205340b781b10596107c03889ff003a09b418b81df05da1d6c804414d8352036402a802d005e01c40a682f70e662f740158d0e829b01c402a802d00b605340d8d5590001053620f805b072a20640d4805901b201fc0178071029a00ac0b981df0196176c6408b96829b016c038804913fe015403f80950352016400e82cb062a00b41ee840f029a071c54041a980fe016c4ff85cc82e30ddc853401d82e2129400e85bf09a905c616a82e114a50366016805b04a6001c12a869d012a0154038800128b6122204ac05b02e2107c06c407f80b609641a1800d005a016c5948ad9000e0964009800900fe02543f087e9083e00d49ab802f02e24afc16687290912112c18a81e7029a17544838dc882e300b4038800100a9055e0ab817106d207fc7f641718af63ce20abc49105aa0b8406fc3691e99025602a802d00e20004016805b00aa4d5c56c803504b20d0c04a8489078201c418a8445081e05343998ae8812b09649ab8b29068601c404a8fff05da3be204acad9006a2ca49ab807102de00042448095062a05340b84055883e0034016805b01be2ca456c800704b2004c004807f006a4d5c024802f103a0d0cb1080710912067c18a844d081e053402a40df805a016c06f97c90911037e20f80df00b601240ab818b888a206206fc41f0092016c016803f035e037c1c8925f00e206a4244945b031506be734871b1c0d062e0c5824a8353016c1a1969e833f092c0c3836902c9055e0ab819f23e20ddc917419f82ae0e0c1b492108317061c1b591e91f1e0b4c8d14187a35e3d94169917c82cb12447fc4157a08240541b59020816732148d782e51ec9016e20f805a80e7071c1d4827103f5016e0ab80b300b6012406e8a3f06c21b9c3c587ed0ce22eec1a38071033e451c1c1807282af02cc02d92c30d5a28fc57c40b380e2016c0ab8d7b088a02cc126816482f74dd4afe416bab6a364a0b2c29705964afc024802f00e20bfc1808343068e175464f802515a502ce0ab92bf009200bc05982ca82af01240ab807082a73f5c7f282e11de1016e024807100b6054c0abc4170135054e02d804900e2551ca7f80732bc60dac1b49147033e2eec96580a9015a1f844e08dd51be60b546ec40fb81f60dcc1bf956705b645da07dc21505b63fc41b38fee80b701c4024805b02a60c0407d405ba57e0124017805b01670bfc1808347016504b6b9b8ddf1b4e0da46ed40bf9bda37bc32c40b3ac1e1754059913d0eb644fa02dc05b059502be6f08ddd06d236a202dc05b257e0124038847908f61fa43f0815302ae02bc05f8a3f0156112c0f38dbf090102fe03880b5990a04b449440af80e211e40a992bf224a02bc05f80b482af4afc6eb8dd91e3e02d632c80b508965d120a9c153224a055c0b282f313ae3d3a0b2d1af06ce46f20abc2e50661054e1348f1e825b0da410340bf9bae2a1c6c2405ba57e0124017802d025a19c43f6872b0162016c18080be825b060c892804900e204b4097d031037621344ef8f7106ea3c92096c1831cd20b3439480fb805a4afc01782ff017f0d1cb0785d50166424a03bd11122820dac88f405b920601c2024c41f0fc61fac3f380490e46556cb4792bf0a3e1cec6698e5b255e02fa024c7e700b6098c20f8cb706ba016c0a9804900ee00b403887e70fd61f8c0978183025a11e493f816501f64ee40ab4165801a1f8c3f587e700b6107c65b835d005a04bc096847900261a520abc02f08122d740ab80c901960b1455797bd1785055e7b18f6b06ce3ca2096c071030600b4085812d01ba2eec2ff93871329054e01687e70fd61f8c340938321ba0d74096812fac7e5e44499412d80e2060c08580fb9cbe422202dc0fb00b61f9c76a87bf0cba5e1c3e340fb80b653bc3f3841f196e0d74050405b805a107c65b805b05ee0d7202dc02d05ee016c024807700e21f9c3f5841f025e032c09680fa825f00bc0388bb317da2cdc5ef834f08620f048f6917708f2043ea8b91a480b7012401680710fce107c65b8ed5005e016c0878bed166e299c3df835d17be1c4c050834f07823ab460b91a4821f016c20f802d02ae01dc03880cb0fce1fac20f8cb706ba043c096d4092c7e059402c817303bd043e20f8cb706ba016c3f380fb8686))) (q (ReplayFast.packedGroup 6 0x2e456e845705920774235811b00fa17e40a895f50a421fb40fec3a101b107be4098b5681f7028c0ed406f81ee19cc037408583c2115c954406f97ae001c07d87d303c2115c3f88159080100de1218221089601bc1a38037010905fe0bf82bb0ee20c620f5c6a509fe09120f4c2d517ed054601d803502a106ce8e18f7305a646220b1c08f0e262c840f587bf0b262daa0adc5b50f36186c49a927f277208ec0fe82c482a74a1c334802f27ea1e6cab180930fde01043e8852b094e2f2a096c1a1280d047e27b865325d50466a1e8e5f1cd219bc93041019cf60d7c01a8e6e81df009c07782d1059e3792077ce2b05ae375a076c01d017603cc0578071243e2d8c391865d04da0464a2d80ef01da0bbc17494c902020c941448e6903d23f62080c01d015e01c405d921f0cba03cc13680ef020203b208cc01d0905040603882ef05d201640be8fd903d205bc59340ef815e03bc080801d00e202bc05d959b16c503be03880af003a02ec5b1959b01dd04360388b19144a0cea077c0ef00e203b417780af05d2434400e80bb243e1b3c6eb8b630e4656c439d8673090643dc21f828718363a8c3ef84e709c60d5a077c07101da0bbc05782e921a2007405d921f0d9e2d8c391873b0ce601c407682ef05d2007405780bb243e2d8c39180f30906122c87b830d28b60a1c007800711c6573475140ed80e2007405780bb01de03b408691b521f20a4c14a827b1d82552cacb914e821b007428540ed803a142c00e80ed1182000a076c0ed00e2007405780bb16c607bc058921f03560b04ad880032a4619b412d9543183602743e48ac51566043456340ef80e20ccc00e8071015e000c12d94c91182548c1728de3023203140658ad515662a14566928101322b2c07791211d4e18545628a93096e241208cc07106722a7207dc51f16c103b600e8bd0815f00745e940ad8fa62a54954405b9542016c8e286e105a63fcc2df918a80e74a0439d405b878a0f2452940158fa6005200ec41f005a00740568073003a00b420f80af0032122408c821500b605f2057c073003a00b4038841f091202bc08c821502ce03b482590df05ce1f9c85240ed80e2107c0168489023202bc07680fa8233161cb9a804681f700b46df8dc100e20854824836b20b61f9c3f087e92a2a0a32076c2e706fe0e041b38e752696425c3f39098815f41ec823874306ce157a03dd2c129de097c03d4073803a01ca056c07129de097c40590da80e700b4834401d802600b423c8073023e02b400e83b105f609c402a8ed10fc61f9cb288078803b02b408f90dd08f20074016841f00e200bc50c8b5d015e0934824904b072e0dac82d879b00560ab45ec40af805e107c016847921ba047c056801d14322d7402d802b051102b605687890f0e047c01681bd008d02b608f8073005a107c03883612c720d740b180470fce1f843f48ecd257e36642fe960480e70d1c12f802d083e3abc0398039008e1b9c10a4073803a107c08c815b1d5e0154339825f002601c444f801f015a01cc1ad80ed00b6060407d812d015d016e02d80e68263000482b40ed8fc61f9c29c8cd3030624bca76407380263abc0ad801f015a007420f811900aa19cc12f802d00e61f8c3f3853919a624bc0c0804680e7004c757815b003e107c44f80550ce6097c23c802d00e201cc70380d5a1160004251905680e7097c0098073075253b413883070c3a0f6c0d887ed2e161e5c01040af830602bc3f08658806f0354076401d803a00b420f844b0596004c03780390896097c0988214803b00b420f801d006e054a0c3c1b321c643cc1b590e482cb0b641004153803a00b420f8479026201c408f816502a61f9c00980550e6e1ce416a81bc82cb00b4038811f1d99054e0c187e72a0e328407d836902a5047e12c88b50f7d007620f807106624b04a77825504a65a7c12c880b0b9a1a7c004805906c2007408f818702ca304c1bb82d309490cc620f802d066201c4146844b11bd0cc601689be8657150c02a4131a75a0d6c09885ca82f701c40bd892883471eb40d183b8801b00341f34323801a0d8a037c00d00dd0c7e0068724822700340894315801a276208dc00d02350c3600689a48437003410d42f9801a174a175c00d195d0b560069354858b003419e407d801a01f215cc00d0ad90aa60068a3484e70034baa426d801a167a134c00d176d068e00681a284af0034a404245801a5122076c00d01d9089e00697568363003497e40d9801a4bb2053c00d121901e600692728043003435c401f801a008200cc01901120d246408079044e51e4314927b253a1f149f7819303821e6ca76830f0361006600c9523003e2f0c113834720d25324244848b18fa32b421f80d9190e226439e87472dba329200fc01f0056091200fd523003e091438d8cf104ad016e38d879b2e424b6405387bf00b61eac1d74257801a01c420e85b50006016c3cd823b126a558c93f93b90f7e196c19e4245a9920064a918288847f0f941f18c2a839f17ac2fc81ce827b1b6c2b940cf819e450c16b919e819f0bc416f90ec80ff2f0403f82f105ea3caa04dc00d027603544bc4019868e006203dcb9f2bfd0066113848b044e41a411382770c764a7404d87e724fe107c02d86730fc601c412686fd019e01ec00c8629066a084200cc00d002601c400c835d0ba6) (q (ReplayFast.packedGroup 6 0x17d42dd805e83d707ac2874289973a0a2416f82f121d50a268ce82d72279092e75082df1d55024635e809105ba092a137d0e51e760bbc8c04267a342491c16b914484cb3e3492382ef228901fe2d592ab00fd092e16b8f2c84931c8431986d70e75033e0678bfc84873df479882e31eb5090679d8f4f05a23da210dc66d19a6508a0fec2df1edd07d679d82d71e4902460488f4483df1c8ca2d41eb83d60b7c16b913683d743a41789198837b001c49940cd819a1f0a0d4c7d3183a4aa20d1cb5316de250a0cfc8b113fa15320c3c7d7054105ae34e81ea815b107c0564165acda068a0abc32f2ac5055630783e882871024132412b84921e1c01040518c5a0142090c57502a9046651c8bea820f06c43f94031820e0254051803082032974b1f8b6280bf017c00f40d3805e0e94535817d02c2533a04ac96d147500d60698ad9006a4d5c12c8b2904861f9c04a81010232067a080c0950caa191c32681430f261fa43f38259005e1b7c12182c3020252dc152826f0242008204ac1430fd21f843f380d3012a4d5c12c8b2902560b0c2a081010f5a334c15287c48257067c09583f10cb238fc1b48dbc82871fa43f380d313fe4d5c594881d0842067c95f832a825738f41b48dba81a71b7c398809516524d5c06981570f0e090c0958259058609bc01082a515b20024be283ad0a82207401a89ff005e1fa4a2287c50bd617b466981218536086c28185a702fd034e56c8007141e1cc412c8b2901a62b6412c803502420af2069c2a501a504ae398809526ae2ca436f815702032ca43c386df15b2002440e83e305861cd40808259006a0af43dc8713024e17e430181a113fe107c0c681ef03e904863f48ad90e620964121879304ae1cb456780550592108204ad3570fce2b64003824b026e05ac08b8095006a096412187e90cb2046639681fc822f36447548e4881a70c4c14a4049866e0ce402440958fce025456c8009000e034c1f8824103cd034e9ab824a812b4d5c04a824a81430784210409587e21082046c11901b901265838063154900160028165030602840df9048800b0594024800505122db2002c08d0092059400280771d4a01c40c18b6d08421f4c04a81870232444ca8383010eba445204acb6d005e03740de811713862abc2c28aa8811b01240b28b6d051201240b28071011a061ca83813f209102360248165000a01dc1808187222a1d74889404982ca001403b877f206100160b28ea5011a3e8c5b681a9030601c400281bd0212050c090804901a6444c04a89c30e662aa2024c12b16da40c4642872300921cecb1e977682432db40d4818300e200140908b6d04ce061c210950707e64eda133cb6d08fe5e0c0504143828604840a58165209104865b681a9030601c4002816502163214b47812082872db40d4818300e200140b28143190a01c45b681a90306001409581bb8e46099a0a1c14b2091034e0698b6c82572db4a838c7f01a702540c34005802604ac0a18141000a034c892847729fd034e0a180d30a62148c29982f929fe057c32c813787e61caa095d43d01ba39a4703852d074d023604687b102565292046c1651d4a04dc818829900e2023405881a916da06f40dd83112d1e147c86982b507e60f9412d910d07620e6c63d80cb177104de038816505fe02360468137051a1ec4a52428d96da541c0c3828988fe4122046c10b29fe1ec4299808c82cb01c41b3838103522db40b287b1051240c417382cf242245fc9fc968f258a0fcc771428996da0d9c1c0828908fe4262144cb6d0306059421087d3030e08a63f693b70ce22eea0b2c367070206a45b681bd055a059417991b322fe484439182fd0fc61fac90383ff06020bec20f941b24260ec48aa839b1ed90806100838106ce390a100cdfb06d637720dec2010519061e0c18a6b03a21efc36787eb00e200bc009842124fe06f410893b90ace17c437882d5058a1c8c3c18477030e057c0f0816504520a243b380772b4a432c48042c180260aa215dce4f06ea3782156c2e50401044608888392562235449542a18d021c9ca4441f5823633147e887751f8507be0178233033208d4303863d0c8e19fc0f782a1028207d2150ce310eea399214ac295054246f48d78369200d0a8615082ad06d240243ac9004855b46ec3ac91be854346c43ac91ac852b0a543af8771207a48341b4922a852b48a414a836920761d9481f4295a4161d9490742938c3a2c144fd9350851b3c8c1b58f32851344541b59148850f112457f849b160104b6341812c84f717ac3f387bc84bf0a840e8425b8a5e4a8a11dc23b228244441bb8fe2847708ec90483732071094e8f7911f06ea489a07cc02f02ee03e40ed80a3171a1cfc6ac41db805e076c5fc423b86ea0e2c80942218b0a298a10ac2151aa215f458342158b2215e458141ef805e046c10b41dd87d635ea0a8c383142d049eb7683b68237204c40780a308ce00bc2109045181d03eea4587490e9e03649f440f99a4a028c5f640e981d22cbc1e08bda81731034b618bf880fb1cf43a380f91aa100de93b803680df07843f384050806114c80f4037806e01bc03181ee80df00dc07d8bf9052200dc210803700de19cc3e981e100f60a0c53881e10d0603dc22b88f1068a0ca409385f90e4d01be3398037048603dc037802f00f60d1421087d303c2) (ReplayFast.packedGroup 6 0x1f4c39541d3986a092c17882d71d79071601188a500da02da0e1c7ad1691029e17e80a683774aa417e8404835b06b40dd918505ea3cea0ddc2dd03f906b614c918083573104133410f821e0bf490a8f6b05de446a087c10f1405015e02b8b0882df43ac1708f2a825b1db4096415b80e200bc85c81eb01ba11f492841558e7200aa096c76104cd04261b283791d4a3c8c8878fa3021211d41434115822a55c2086c2b30f8903f608680fc825756b43e24121849e1c02086c7cd002618843d487c5140252243d9871d0225041608681ab05d20bbc6eb40db81b6087a07ec02f14ed02de05b805729922a6205bca8d01462a0202bc05700361fdc05b401b80ae203c0a9844902422a3455281050f1e006c57380fd15fe1834a98823715e103f69f387ad03325104017867d250201c4a5b84d901ba107412c834b0355006e082878f00ae19b44078121151a4cbc07e8aa502a61124a20856b032252d421b88610dda236c2ec860d01d6006c9408b03198e2c02082c057101e04845468aa502a6112404982630fa62b9c74781048243015c407895b02a61124310802f034e183c0908aa502fa04ac082873f2a622b9c3c787ad0342024c3f787bd14020c8a095c621154a05bc336802f0fa6078404987f30f1e1e6450688e911161fd40aa8ae7272a114c954871f08060d3409582ff065a069c56483cb035a0e3c04a828f1b5a04b2090c1a7131e015e0dd81c500561ce439b880d00ae25145408aaf0c423a0c890802f00e62a6c5558371154e062403c8121065a2a7202bc1c500561cdc39c807102b601cc017867d002619cc0dd8e8302a651041b882d5224211240be807900ae1f4c968878f03862a0c54781d50c1a4c3a0e1c02b00e205b4307841d124636d40e9825a80af16cc0dd80710cf2015c5458af315722bdc20e860f03aa03860c48a33096e0384902405780ae3a3c54484451451015e03884150fee080c2e784b900ad056e00981c5005620340dd8071152e09f420e841f005a056c0e18afb14ce11241018abe838b20340e287ef002606ec03881df155e19b45a987f315461f4420887990c420bac16a87c506360cb437a8099015e317c54e41df838a1fbc00980710f3209f40ef86210cda0cb408341df815e06ec073817d08920714038827d083a05cc741866d20363f7c5a9824d06ce2a14563820f156507160dd802f003a107c016880d05ee070e54b8aaf054e2bea090c3cb024106ee0388629101a06eca91896904fa00b400e841f03860cb457d8335127a2bb42198899042201543b4875b00f22e920ddc80d2a462aba03ac0751b3a36842868d9e822f045c0e281bb1b060e0c6d241c5822e36ec1c18e6683771cc417681171b5a0e0c7194027804e06ec6ca82d11b1906ee16e82d31c55050e02c8b8b01462cd2094c2af0f89043e0fa82dd04dd03b607690e905de0712086c1430355037e087854903fe037c16991b306d2470206fc10f01be3dc2076c5e305ba0712015c0ed037600ac094847f021a08b4115963703be0d0c05742439fea0b7481341df80e22a440ab805902fa05bc0ef82d905ba3f7a0efcff305de3f5a086c0ed025211f499e81df005611fcb1b8071048620340ab810c83bf0d1c094c0ed005a092401581bb025201c43e181010db639ec00481df04da0a54548816f00b20eac5728243052e0d7c53f82d322f20da48c0429581da08ac001426d9fe60b4c800424981da00ac0dd8129045a01c401681010006077e17482dd03be0dec7f640c981922b42121c5db18060324557424185420ed20f2c1df243a1da48da41df85d20b748b340df821e077c1b48f66805700ac057834300e200ac32e93b100aa1cec0dd8129090607947a8824101be0df455040df83ca363453782410fca2ca406f878307ea20720f2c76903ca3d2206fc0df1de907963b482d11ef905960b281e505a23de43b28f7c83cb3d243b28f4482cb3d5c3b08f5a829b06cc1508f52805705341a1802a81a307940b2402b80e219740a680ed08fa4ec4a0d8129037611fc02d81c50ffe58dc65b8ed50362055c0688685052e00ac001835508222fba068c0710cba0534076847d2762506c0dd812908fe016c3b3933b02963b543b0809113ca58dc0d882490e7632dc0e287ff03ea119c40a8941114203441ca82a30f5a10e43f283d1033a0c142ea867d03f63d841e983d91e79034623e847f00e203441cb8f6106aa0d72068c07108ce2bbc6888d1b0876528c0688d14838b178c79f82d71e51053609480ed037600b43e141439b1a0b8c6c2413b8276245c17782e921ed04ee7a78f6905c63c9209ccf1d1e0e0dd478740ed80aa122c1a1813b0e461cec02a955b02521214367807105fa0c5caa580ed0ec2090a02dc1391365010e3e1807129c2010c01f805b00b104ee02a848b00e204ec36d93b1015e015409482af06921b0478d87611dd104ee02a80710252071209cc14d05ba0b5c79841298252037409c813b00aa122a094d40901ba29b406e80550252573c9bd412981ba00645718055147e19741368249276212cc50288c100060a6c24f813f025215940018071052a025c31284ed0c021f0480f8142853701c4245905117461d9c3bf829a85430ba41688f3e853745cc16b910483eb07d47b44299a4360b847b44295a0e242b416b9052851b1cac32c405f8bf2)))) (q (q (ReplayFast.packedGroup 6 0x350c45888e910b25afc03840338cfe05cc2de81f7097601ac0cc87ad02465e145098033039e072411a406b814635643328a7d02ee0644a5a90bf10ba015c94c808b0b8e12640e4406582e6017402681d500e201862b884f9083a01aa028c0a30022002c01d8b8d1ab20174026826302ee01442ec80611aa21d1c2b8806511ba2194a5a406181460044005803b171a01443068d4300ba01341318177032229f43328d5902e642fc02b808b0f4607540b194b50392098442e885f09320efc973929911224e642e340518146002c01d8d5900222e341318177218a002c02e804d0076028c0088b8d00e2028c6ac826302ee1e8c0c88a7d0c5219942d981d50cf6032c39981731162170cb5f90bf1a861264427885500ae23ac465808b096a0144749889d0b36354201dc05d009a00440ea81f701461614305880d179e29645c788fb11fa18a495892e7253201841319717282601c4b3f8409110e00ec3f740618f1e05cc272405d8016018402e829080c3002c04180130f321e3c00885bd03ee028c6ac8b8d0c52018468281990f5a4f9c1918071050a09f409387e710b625d413580b901b2048cb85831d060e45c44e384f4817305cc33280a31a8618342e288e910b24eec56184f480c30a4420480608107002c00880a300ce102402e8d59171a098c0bb806183aa5d8202ec173081219cc00886650146526c305880d10a64b9c5c7931111fa18a42e18687093216442bc858b00ae354c20c8d44802316f40ea81f70016028c0d3816d04660044026806100ce1024aeb805d119e05f41e083cb0702108c1308fbd0f7e0a940c7971714f9019e00586730146000c3f880710fa6105413c80b880c31e3c29384090521014e18d86250f7e1f0438787a70589013600580a304fe0f8201dc4230f8219743d682d50e3e0522008c60f02da0754008885d10be4b9c94c9363036e28341be93e28023075400892e72f4200c6065807080231424307816d034e19942de800b014623f4008823d2eba07dc1198aad02fa3f2a008c189108a049447e8cc10016028c00880572ea6019c1558a7c8023069c0b688450312049403088fd266e038c66081f7001608cc33285b303aa028c008856b0b36207c6a88d590ff62274038884f2d7d0046312814f01760754307816d2f42242c429849926223a4c506860110a1002e0a980a30cda00c49c480570016059c0b9866d27124f14310802f0146313c6ab8071018a0ce420e81a51a9e549c02580dd01063d44681834b0f5a0434737400b814619b4018938900ae4f1400594410ad6054c310802f0cfa00ec0298011189e355c0259527009a353a008c6650c1a00443e980930f1e17144748859053e01c2008c60d0cca004c017801110a64c4410785c4802319949e280a300224bbc61e40118cca075400881ec80a719f4017862102a619b4a20800b00624f14051938900ae00ec2b58d451a7a03d4a938d3f009b03940298839186d00ee2b580a3007635146a080f503aa499442792b1296a33f413182370f1e1634aaf84230bba42fa01dc0c70cce004c051803b189e355c0ea9265109e2154958883f119652d419f811f1a0632440cc82630f5a4f9cb9996df065a1e4c3cc8257036207ea01dc0c70cce230c458849b009900c600581530146080c07080570062031c01d8143170a22ac1dd403b8146038402b803102a6080c00594410ad619b4017803b0fa61fcc04987310f1e075c063860f071900ee01880a301c2015c0a9820302fa004c005802f0076350468e860f2a62083e3c7804e8077031c28480a300d2083c691841309f500c607080a300ae00ec0a9820302fa002ca20856b00622e2c0ebc2111a8100c6993822f288200bc051821f1a8a34f45c2822d0c1e347439f81d719fa266c018421fa64e08bc00994410c4200bc051860d043e2e3c5c3952717121d1c1168b7d08262264a98902f16e21e3c3d68093063e1ef2116c66d005e19f43e981e100e21fcc12d841d1b69075e33281d7082654c438b83811fbd087ea20856b042301a403880c5067234d2107c0c70b061dd40cf40e182a600ec0be802f28824c9c0a0814b12861f0c391862107ee1cec3cc80db8126076480c403b82a6080c0be800b264e5104310802f014601c45eb803b041e0fdc111859d01b619ec0ea9723019635340258d3d1a8e2e1c20e85b30c1e0382107c02f00e22f4c5eb82510076054c101817d00264c9c33686210cfa028c02b822f018a0ce46c18efb1dea0e6409487d303c2308c16a420381460972048c3f70e75002e005944125024144993400b82a6002c048820307ba5112101c713116902463369419005e024438787130e16004c10181b101b21fcc391834b0f85024618d866d005e004c3df879901b201c40d887f30e461c74048400b8cda50649409441005e51f4419954d09be002c01e820f0fe642e44a187d103620c0416a82fb0241083e017954d250220cc00582030f2600f4a2084df28fa0c6c038802127621c8c048c05b0ec20242101d281005e024c3f781ff9daa06c20fec58f00d259620e2d28109b61654943949481db03b42f140eb86720cdc02b40b78c0a17c49e7943d039902562f9862911e208ca036c1b100f21fca018c031012a02dc07580a300da2ad2011c023038a2c4c0338b928357099c0d582df05e243c20fac7f303bf) (q (ReplayFast.packedGroup 6 0x1c4c00980530f4e00cc38882c50362095c3d4800528f200b43d6925b0c0217f42fb802f009201f403581350b4e1d34ba3406b80d6046cb56800b03b501f63f5878280d73f048fe872900e214d4114810a809300b401785b104ea3f040758070800b014c3d387ad24b617f40198013005e0224047808700d61efc38882b1058a01242d8800480d717f42fb8013005e1ee43cd87e901b21f9c0c0815f0e4e05ac2d8817e80a72c8431487c10dba00cc00995630fd203643f387e11cd201aca768e5f00720ae40af805324f600b403e8141286e4b2a03ed59102d6495a029c08900a606fc1d984ff042614f2035c6290f821f843f38033002603643f48b210dba558c017806b0112021c0958a690a8a5cdc0c084f500aa09d40af81610e5a051c01d406b964218a43e086dd2ac600cc00980d900d600b403887e7006a108416484f480d739a43f38033002603643f4862924f6073ca3b85ff00e200d427a82c90da201aa03dd2c30602250a03bc14b069501ae95f828c80d321a429e400d8a42096c0d485f90019019e0d982410299018e32b864b0ca219141fc8c1a80bb00d403191cf00020174845406380c6019c7ea83692131019e1b583831f890196211870480c742340b88fc680c3271c5828ee080bb05448664025a99200941e78bec804b01c44608aa3004a0ce49b29281224208941158be517d22ea4596818900d20442012c02517d201c446080dd15ea2f9c015802f17de017439987471f1a0c041a18bd32171009603888c101ba2f9c0158aa300c2166401240619182018403880dd15ea00ac0178be702321ccc2568f8480c300bc4d1815680bb2a8c038802b17ce0374b1940578eea5872029c0892611001613a800506ce01da028c1cb03320292018c0311e3d013610082bb1c71012601785b104ea094a01dc02f046a424a01bce6900262eeca1e813f013500c605a82e505ce3dbc1b380b2803f398c00f82f302dd007e7958f8705b63d0a008c561002220340058bfa80232fe4005c00b0022007c0a28285006e00c40d097328063002c00f81770022002c00f814500e2028c018827d01420a143cd8d5502e619943c78457007650c410c818529ae2e3201dc00b003e028c0188071083a1e6c6aa817300220514071810301ee085446c8056806f0044005801f028a01c40518031050a10743cd8d5502e619943c78d5904c20964199824d006e05dc1df83931106222446a8841141a17145c685d912be0d4c56e8d51042a038ca3340378d061eb40d0932d272a114c4788103251e02549f3821506960ee487f8dd7098500ce314832c806301c4005801f0146078c6928011028a00c43f780330f7e07844a7873b08ae1c7a018c00b0146007c008814503c634944928d55006601340658733006210240b9819f1a8600dc44089db2642098201bc0cb0cce215c468946129d500ce01880110016007c0a286830182028c6ac867300ce00cc6a1862500e20a1405087d30fda1ce439b82d50f7a1c2c38982c504d2098403d85b90a4213f41268d51254a1d1c89f403380e2019c00586730062004400f81450d0603040518d59050a02843e989250fda355439887390e6e05cc16a803300ae012406280370f7a1c0c01d883b123a07f43c08b8d0e8e257c6a8403b8146015c0058011003e051414289250502355201bc5eb0c523b8c12d817d1dfd00ce033800b0146007c0088145050a24946aa81730ce61f4c3f68731014200c46ac807d006e0a0c6a884b7006613dc29085290a96235448d803b04c229c40be823b1fc63bfc1f582d91fed00ee38383330f0100ce008800b003e051401b80a31ab201f439b80c10e720b5405082850ce61a0cafa826904f63a343868df5049a0982018c0a30016007c0088145006200cc10b820709fa144c2fa95f5050900ce0608052806315ac008800b003e0514051804d0b0208842b88d431aa24d4c32086530a061fb4498873a803f00440518063036900460518011003e1984633880d0c361e6cab1867127ea29640b38031171e184c01986870b1616146a29709009900ce47e92e729361024aa682728063004400f8c6727ea059cab184990ce21e6c40681d503ee028c10e9717032200c46a29709009a16140198149040a349a019c7d30fe21fb403881f30e62032c30b4031803e004463393f502ce1984308858b0d0e23f4973978d00e1007e00881d50016028c6ac80c11aaa186c3cd867127ea059c00f8d510e8e00c410e8177113234943e992af0fda01c4030804d0e6e0b549f740318146002c00880e71aa9007e00580a300223554ab193f5008219c43cd861b0b6a030433f801f006200cc25784fd2962154c0ae816b048a12fc0f440338ce2558c30d879d2a9a4abc3d687d301f100c6051800b003e2e3433f80111aaa558c9fa80410ce21e6c2da970925ea0134018964d0fa61fb42a987830e7500c633393f502ce00c41d1401f8cfe002c05180111aaa558c9fa804102ce030410e817514fa05dc0c880332e124bd425d804d217e015c28280f1003e065c3a681e88067002c05180111aaa19c433f956327ea01043cd861b0b6a03040fb803300ce01c40c682850fa60c5429288ed00ae08d41f680c5027100ce33895630f360a4c36987be8023002c051801100ba013401d8b8d00a21e3c3cc80651aa200cc0ea81730146) (ReplayFast.packedGroup 6 0x243d6801728824c9c3368621001a00bc00f87f300821f44003802317ae01dc4a1401f8f32004c00487ad002e5104993866d0c420034017867d0e461f7c39d80730b461484011834b04aa041460d8237003757d41174017a88202ac00f80410f321c8c299873a801351049938621001a004c01780090282006c3d6801f0f324d5c01e83d7002e0cb41a5403d8012009ea208e61264d007ea208621005e1fbc0498533140207fa00dc009288200bc993801b1cc20f5c9ab87ee8037006ca209327001205040178371002603f4006834b01ba127c1cc939d0fde002c3e8842d26ae095c0f580cf061631ba00dd441264e0024336802f0fa639843f9400980120034993944102960d2c3368621002600bc33e801b003e1eb47d6899b0252013c011822f21721f7c39081fb03f1007e00680fd00360e640058009264e51040a5834b002610b400f93c501d24c9c3368621005e19f40278023035a48547228080803f006c017837106ba003407e8399001610b4009846501da47d47b9804f242a2ca41b482428037003407e9327288200240a5834b04ee00bc1b8801302a619b431087d30fe6024c36b801b06aa108c184845706160c0c1178033004601e439085770b5652a42b486030c020e742fd81cd025241bc087805b1ec2002c0848367225605a47d290d71e4e032404f401b92ca31ca004d441005e4c9c0098621001a03343e18a5d02020f745eb800900361f4c049806f003e39bc0e18023045e070438e8bc8803f006c0178a5d0fa61f0c5eb80090126003407e800b0db604040669441264e19b4310901f003e4e241fb813501d24ec419382a503ca059200fc0eb14fd006e01780fd001a002c3e183dd264e0e6400f842d00ce11941058223013a006c558401f805e1f0c5eb800906e20d84003802714ba03343368621002619f43d6804f0386008c03281c10f06019c1db820d03cd00369938153001a007c01e82551cf6001c017804103de52e2020c02f0cda07d200fc03d001a095473d94bf13fe00bc336801f051601043ef8343008501063108093007a003412a94bf003e00bc4ff866d05161cdc0098023865a036200fc03d002600ac00b86210659003611580d30092230400680dd0cd6007c24f9370803f012400680712992230406e9281292a08ac4fb866b007a004c01787f316a6005c3e8811d25861a2c0ad81d30f0a0cb401187ff0355003601e8013001a4a04015831b002f00bc3368106801b012401e88c100e2004c017800d005642e403f866d28821fcc0d881df0602093c07f400d80920d0c024803d005e19ac310804b15864dc423e822b02fa2304009867d01321c5435280510a561f7c0228017022a3084bc780d10019005e115817d118202643359371005e00f402486210096007c028852b008a1f7c29087b91586004c33e82ff002e017c32c80630229005e024847d045605f401780170082407c08a4051a1721fcc0ef80c3173d012e00987c506e21eac036404980e200bc33e8049009600ac33580510f8604143ef8bd118350146025802b0c420fea025c8c1005e250c1eb80dd0cd6068a024c02f0fde08ac0be802f0056012429980db0f850126948802a807b00bc09e8155005e253c34e94c900e2230402880dd0d3600f40e28757009208ac3358eaf1dbe00bc02580cf16a64b0a025c7610eda31bc81f8385228900f6038802f0dc6012c4608071005e00f406e84e10a5a0a243bc80ce8093230402486e300a2037429b852d0d250146038802f00950126038802f0092012e67a802f2172250c03883010ec21db413240498d3a1a6ca6488c100e200bc06e866b038a1d5c5a992c3025a033a020c2fb058e067201fc00512a900ee01790450021007e34f86a70e290016002801d003e004c1138052806f1914205401f800a18a49f4801d00a500163148005003e098c9f787bf27721e9c2a781cd05660ac40c1835d07d60d7c00b8071016e06ba00fc005003e00dc01d8071005e10841ee87e70fc208fc9d98010807700dc0028629256e39bc0c98071203e00d478f87e700ad00de00f8005005e00dc01d92b7032a0d1411a403b803e18a408687a900a5007e002801f08fe00debbc8910803f006403880050c5200d43f387e1005a107c028932b038e580401885ff010e5d6c06b4005803e0014314802f27d21efc9dc82b324f611fc008401f800a18a4009802f0f361fa43f387e1006e007c32a815f0a823aec0c08543007e15dc02a8049007601042d340498fd21f9c00f8655000a1e6c31487e1006e057c75d854300aa15dc009802f012e010607d8010807700141a280a10075007e00287e90f3618a43f080370fce00cc00980d9003e13fc2a186dd00822c84b9b95ee803f00143f4879b0c521f8401b87990fce00cc00980d90f1e059c0178eb30aee012415782b300aa012c2d3809700d6007c05f93b3030e37c471d83671c8d012e33f85030cb2073c025814b14d1012e2fa856300ea04cc1f0804b04ea51ca035c05500a700bc008401f8e5a007a024c577000a1fa43cd86290fc200dc3cc87e70066004c06c802f0f8a17dc2fe86590e5a140c2d38097003f01c429a801e800b014c00280490f720afc01a80708093014c3d387ad24b600cc00987bf0e261c4412b81b1058a2654024864502be1fb4a7680712c7e1c8c08540498f7e))) (q (ReplayFast.packedGroup 5 0x2ca436b800f048e4b0c154801700322c9450840178a5214cc00b815f0436004200bcedf27120042007c0010a7256fc0778ee302be00e485e400b800216e407782470e460082004c001000500161758001805e002400880050002003c038803500165024b1f80df0596107c0c5400b800a0004038803513fe0154004802d0ce64edc3e88b9f023a21dca5f829d0d361d5c8a986c500b900260028001017a01c401a800f27060024005963f01be35fc99e400b8f9a001400080bd00e200d49db805480131f340028001017a01c401a805528124eda002c017005e1b1c008400180e20014000800f084200b44e28005084200b402380050842002402a8673007200743f1853900c2006c0af800a803b00240028001001e08a400f8c1e801300040028421005a003c5254005800a0022005c001001e002c085804d03a23b8a004c41f1b96000400e823f0011007600e800f0fce1f8c01180391cbe3b849ac8553080e013401440238fce2984004401d801e00046e581ae8003005c0008421005e4efc0084001800a003c00e8001002e00bc1198ecc803f1f3cb1c4001802e10840028017003a00bc3e980010142008c0138239003d009e0008017005e116c00840238d063b7c046819b2ed500060028017003a003c0178233000204c4845801f06ce3b8484b401f801e035200ec01d068600bc00887e31009007600e803b0841006e0bc83a70301003e038800f003e0f9418092830036014a00fc4210037003c00bc3430039003e00b800f0841005e00b87e30fd61f9c968801b037a147a00dc0170fd61f9c96882cb04be306c22281dd0099005e00b801b083e00d4002802f007e039c018817b00b25cd40b982971225005e00d80050026005c95f801d01ce4d0c01b87bf02fa0154388870d022e091200dc2cb164a1a74a5f83e508f641a40ee830f257e02ac09b8005003a039c02a800b0fd20ad415b956100d1005e20f800f87ca0022005c183045204ba004d33d00a5001e0068013005e19b40a9932706e25104004800b0fe601043f787d30fa2001c055879901b22f5c16a894300f6052c1a582fb04ae1c0409084bd00a1002e00486210e46009c00f800b0f320242005c0090e46005ca209327002603f4006802f003e1e6406c873b0a42003c01982550696002c104813a801f003411787df005e003c5eb82c3000e021428f400f8cda0034009802f001e006c0f081052dce06ea007c723005e19f41668c1b001e001c05885f9014e041200fc02f0012024c0ef800717ae076453540178012510499380130c42003401787ad002e1fbc04982630f7a1c8c50083230e76068499c40178026) (q (ReplayFast.packedGroup 4 0xc0400182c905fe00840008003004e01c45a980050c8219cc18d960f004900061808003059221bc01086290056197416a867325a21e6c089957906361bcca3f85af0002191c00e838719a10006001867325a210fc00f864d0ca2000200fc003087e005c31480270c0e064c0dc8013a03e007a007c00f088208c40094027815e009c21f800d0005009e1a1800e800300040d44025800201fa011c00103e100860008878803f000408a401d800256ba00dc001217100660008402802f0004242401580022f4400140138002122a001c0010006004c455802480270004001841100e1002e0388019002e000400d87390e6e003400980710ce6000c13e8411004a0dc416a92d10fa6005403c801d2b7e1f0c0778351001614cc771978f17460fd43bf8a7e803b0004006827d0006104401283470002003421f978f20d609c4190401b80020034038801d0fa6006c001401d80024e7200cd4c90031006e13e84110049006600080710d8e0f5c39c80070002000c1608398801f0004241400b80022ca400587c30e460414ad980f30dae1f7c3f28c1b05520b1c0078017800e0042007c00128b6120a005c00116521b5c01c87df0fca003c76a873b00161c8cadf96b2801f1f7c594800f287a000405580a92b7e03bc771400f80021cdc3f287df0072) (ReplayFast.packedGroup 2 0x1c400380010012000c1cc8070800741140088001800200341a38014800300340018001001e000c000843f002e531c00282c705fe008c0568231286205649dc40058fa60062000c0270002001400d800b00550016000802700160372000c003002a18a4013886f058e000475780b7287a004c3e04001802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39878 : (runProg 6 (evenMask 217) (s39878,get4 s39878 0) p39878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h86 h87 h90 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3237,Z7229,(R u1 Z3 1)⟩,⟨Z750,(R Z4332 u86 86),Z7707,Z750⟩,⟨Z1515,(R Z5166 u78 78),Z1515,Z1515⟩,⟨(R u107 Z2238 107),(R Z6364 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z176,Z3533,(R Z7336 u16 16),Z176⟩,⟨Z994,(R Z4733 u78 78),Z994,Z994⟩,⟨(R Z1672 u92 92),Z5364,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6753,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u87 Z343 87),Z3761,Z7429,(R u87 Z343 87)⟩,⟨(R u87 Z1178 87),Z4860,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1925 109),Z5665,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z6913,Z2626,Z2626⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4084,(R Z7588 u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1322 26),Z5007,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u56 Z2061 56),Z6032,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2863 56),Z7010,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3322,(R Z7253 u92 92),(R u65 Z34 65)⟩,⟨Z811,Z4476,(R Z7744 u92 92),Z811⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R Z5213 u86 86),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6444,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3606,(R (R Z7356 u16 16) u92 92),(R u1 Z200 1)⟩,⟨Z1016,(R Z4756 u78 78),Z1016,Z1016⟩,⟨Z1756,Z5396,Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6780,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3829,(R Z7448 u92 92),(R Z378 u16 16)⟩,⟨(R u87 Z1194 87),Z4893,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1972,Z5710,Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6934,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4144 u78 78),Z7627,(R u107 Z557 107)⟩,⟨Z1373,Z5050,Z1373,Z1373⟩,⟨Z2088,Z6086,Z2088,Z2088⟩,⟨Z2999,Z7070,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3399,Z7288,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4550,Z7784,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,Z5260,Z1601,Z1601⟩,⟨(R u109 Z2315 109),Z6526,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z256,Z3656,(R Z7384 u16 16),Z256⟩,⟨Z1042,Z4783,Z1042,Z1042⟩,⟨(R u107 Z1828 107),(R Z5458 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z6820,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z394,Z3887,Z7477,Z394⟩,⟨(R u56 Z1221 56),Z4926,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1993,Z5755,Z1993,Z1993⟩,⟨(R u56 Z2790 56),Z6964,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z604,(R Z4193 u86 86),(R Z7650 u92 92),Z604⟩,⟨(R u26 Z1416 26),(R Z5082 u78 78),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2176,(R Z6236 u16 16),Z2176,Z2176⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z7175 u16 16),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3464,(R (R Z7310 u16 16) u92 92),Z141⟩,⟨(R Z959 u23 23),Z4620,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1617,Z5298,Z1617,Z1617⟩,⟨(R u45 Z2333 45),Z6638,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3708,Z7411,(R (R Z299 u78 78) u86 86)⟩,⟨Z1105,(R Z4808 u86 86),Z1105,Z1105⟩,⟨Z1877,(R Z5487 u86 86),Z1877,Z1877⟩,⟨(R u113 Z2558 113),Z6869,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4020,Z7535,(R u65 Z440 65)⟩,⟨(R Z1305 u90 90),(R Z4956 u86 86),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2043,Z5796,Z2043,Z2043⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6983,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4250,Z7676,(R u109 Z660 109)⟩,⟨Z1491,(R Z5137 u78 78),Z1491,Z1491⟩,⟨(R u43 Z2218 43),(R Z6312 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z3191 126),Z7194,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3262 u128 128),Z7235,(R u65 Z21 65)⟩,⟨Z756,(R Z4344 u86 86),Z7721,Z756⟩,⟨Z1519,(R Z5177 u78 78),Z1519,Z1519⟩,⟨Z2242,Z6404,Z2242,Z2242⟩⟩,⟨⟨Z184,Z3569,(R Z7340 u16 16),Z184⟩,⟨Z998,Z4739,Z998,Z998⟩,⟨(R (R Z1676 u92 92) u128 128),Z5372,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2476,Z6758,Z2476,Z2476⟩⟩,⟨⟨Z354,Z3765,(R Z7434 u92 92),Z354⟩,⟨(R u87 Z1182 87),Z4867,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1943,Z5675,Z1943,Z1943⟩,⟨(R Z2652 u60 60),(R Z6918 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4098,Z7597,(R u43 Z519 43)⟩,⟨(R u26 Z1326 26),Z5014,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u56 Z2065 56),Z6050,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2934 113),Z7025,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,Z7259,(R u1 Z38 1)⟩,⟨Z821,Z4496,(R Z7759 u92 92),Z821⟩,⟨Z1576,(R Z5217 u86 86),Z1576,Z1576⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6456 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3616,(R Z7362 u16 16),(R u65 Z225 65)⟩,⟨Z1022,(R Z4760 u78 78),Z1022,Z1022⟩,⟨Z1772,Z5403,Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z6785,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z382,Z3855,Z7453,Z382⟩,⟨(R u87 Z1198 87),(R (R Z4906 u78 78) u86 86),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1979,Z5719,Z1979,Z1979⟩,⟨(R u113 Z2720 113),Z6938,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z573,(R Z4152 u78 78),Z7635,Z573⟩,⟨Z1385,(R Z5062 u78 78),Z1385,Z1385⟩,⟨Z2097,Z6176,Z2097,Z2097⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7098,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3436,(R Z7296 u16 16),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4558,Z7809,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1605,Z5268,Z1605,Z1605⟩,⟨(R u109 Z2320 109),(R Z6554 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z263,Z3671,(R Z7390 u16 16),Z263⟩,⟨(R u87 Z1083 87),Z4789,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1850,(R Z5465 u86 86),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6826,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z398,Z3982,Z7486,Z398⟩,⟨Z1244,Z4930,Z1244,Z1244⟩,⟨Z2006,Z5762,Z2006,Z2006⟩,⟨Z2827,Z6968,Z2827,Z2827⟩⟩,⟨⟨Z613,Z4206,Z7655,Z613⟩,⟨(R u26 Z1425 26),(R (R Z5091 u78 78) u86 86),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2197,(R Z6270 u16 16),Z2197,Z2197⟩,⟨Z3105,(R Z7179 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z159,Z3491,(R Z7321 u16 16),Z159⟩,⟨(R u87 Z968 87),Z4632,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1626,(R Z5316 u86 86),Z1626,Z1626⟩,⟨(R u109 Z2356 109),Z6704,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z323 u23 23),Z3715,Z7415,(R Z323 u23 23)⟩,⟨Z1109,Z4841,Z1109,Z1109⟩,⟨Z1883,(R Z5494 u86 86),Z1883,Z1883⟩,⟨(R u49 Z2579 49),(R Z6885 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u26 Z469 26),Z4030,Z7569,(R u26 Z469 26)⟩,⟨(R u26 Z1310 26),(R Z4960 u86 86),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2048,Z5817,Z2048,Z2048⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6992 u92 92),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z688,Z4270,Z7683,Z688⟩,⟨Z1496,(R Z5141 u78 78),Z1496,Z1496⟩,⟨(R u43 Z2225 43),Z6318,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z3203 126),Z7200,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3274 64),Z7240,(R u65 Z25 65)⟩,⟨Z772,(R Z4350 u86 86),Z7728,Z772⟩,⟨(R u26 Z1524 26),(R Z5193 u86 86),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2247 43),(R Z6412 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z188,Z3575,(R Z7345 u16 16),Z188⟩,⟨Z1002,Z4743,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5376,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2484 u128 128),(R Z6766 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z360,Z3794,Z7438,Z360⟩,⟨(R u87 Z1186 87),Z4871,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1959,Z5686,Z1959,Z1959⟩,⟨(R u124 Z2669 124),(R (R Z6922 u16 16) u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4120,Z7601,(R u43 Z531 43)⟩,⟨(R u26 Z1332 26),Z5023,(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u56 Z2069 56),(R Z6062 u92 92),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u26 Z2966 26),Z7040,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,Z7263,(R u65 Z62 65)⟩,⟨(R Z825 u78 78),Z4516,Z7770,(R Z825 u78 78)⟩,⟨Z1584,Z5249,Z1584,Z1584⟩,⟨(R u45 Z2306 45),Z6472,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R Z7366 u16 16),(R u65 Z232 65)⟩,⟨Z1031,(R Z4767 u78 78),Z1031,Z1031⟩,⟨Z1781,(R Z5445 u86 86),Z1781,Z1781⟩,⟨(R u113 Z2517 113),Z6797,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z386,Z3875,Z7457,Z386⟩,⟨Z1213,(R Z4912 u78 78),Z1213,Z1213⟩,⟨Z1984,Z5731,Z1984,Z1984⟩,⟨Z2734,Z6943,Z2734,Z2734⟩⟩,⟨⟨(R Z588 u16 16),(R Z4162 u78 78),Z7640,(R Z588 u16 16)⟩,⟨(R Z1407 u92 92),(R Z5067 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2101 u120 120),(R Z6194 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3041 107),(R Z7135 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R Z7300 u16 16),(R u65 Z115 65)⟩,⟨Z925,Z4566,Z7834,Z925⟩,⟨(R u87 Z1609 87),Z5272,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2324 109),Z6578,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z272,Z3677,Z7399,Z272⟩,⟨Z1097,Z4793,Z1097,Z1097⟩,⟨Z1859,(R Z5472 u86 86),Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z6842 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z402,(R Z3992 u86 86),Z7506,Z402⟩,⟨Z1266,(R Z4937 u86 86),Z1266,Z1266⟩,⟨Z2021,Z5769,Z2021,Z2021⟩,⟨(R u87 Z2831 87),Z6973,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z617 u92 92),Z4216,Z7662,(R Z617 u92 92)⟩,⟨Z1466,(R (R Z5095 u78 78) u86 86),Z1466,Z1466⟩,⟨Z2203,Z6296,Z2203,Z2203⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7184 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z163,Z3503,(R Z7326 u16 16),Z163⟩,⟨(R u87 Z980 87),Z4656,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u64 Z1632 64),(R Z5320 u86 86),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6722,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z330,Z3733,Z7420,Z330⟩,⟨Z1113,Z4849,Z1113,Z1113⟩,⟨Z1887,Z5654,Z1887,Z1887⟩,⟨(R u113 Z2603 113),Z6902,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4050 u78 78),Z7574,(R u26 Z476 26)⟩,⟨(R u26 Z1314 26),Z4992,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u56 Z2052 56),Z5831,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2853 56),(R Z6999 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z695 u16 16),Z4296,(R Z7693 u92 92),(R Z695 u16 16)⟩,⟨Z1500,(R Z5148 u78 78),Z1500,Z1500⟩,⟨(R u107 Z2229 107),Z6334,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7217 u92 92),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3318,Z7246,(R u65 Z29 65)⟩,⟨Z776,(R Z4368 u86 86),(R Z7736 u92 92),Z776⟩,⟨(R u26 Z1531 26),Z5207,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u107 Z2270 107),Z6430,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z192,Z3591,(R Z7351 u16 16),Z192⟩,⟨Z1006,Z4750,Z1006,Z1006⟩,⟨Z1731,Z5385,Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R Z6770 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z369,Z3823,(R Z7444 u92 92),Z369⟩,⟨(R u87 Z1190 87),Z4882,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1966,Z5697,Z1966,Z1966⟩,⟨(R u49 Z2688 49),(R Z6928 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4128 u78 78),Z7608,(R u107 Z548 107)⟩,⟨Z1362,Z5035,Z1362,Z1362⟩,⟨Z2080,Z6070,Z2080,Z2080⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7053 u16 16),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,Z7281,(R u65 Z66 65)⟩,⟨(R Z829 u78 78),Z4530,Z7776,(R Z829 u78 78)⟩,⟨(R Z1594 u23 23),Z5253,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2311 45),(R Z6496 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z244,Z3645,(R Z7377 u16 16),Z244⟩,⟨Z1038,Z4773,Z1038,Z1038⟩,⟨Z1807,(R Z5449 u86 86),Z1807,Z1807⟩,⟨(R u113 Z2521 113),Z6809,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z390,Z3883,Z7465,Z390⟩,⟨(R u56 Z1217 56),(R Z4920 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1988,Z5742,Z1988,Z1988⟩,⟨(R u126 Z2777 126),Z6960,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z592,(R Z4170 u78 78),(R Z7646 u92 92),Z592⟩,⟨(R Z1411 u92 92),(R Z5076 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6204,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3080 124),Z7141,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R Z7304 u16 16),(R u65 Z127 65)⟩,⟨(R (R Z934 u86 86) u90 90),Z4586,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u87 Z1613 87),Z5286,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2328 109),Z6614,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3683,Z7405,(R Z295 u78 78)⟩,⟨Z1101,(R Z4802 u86 86),Z1101,Z1101⟩,⟨Z1869,(R Z5480 u86 86),Z1869,Z1869⟩,⟨(R u113 Z2554 113),Z6851,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z4008,(R Z7525 u92 92),Z406⟩,⟨Z1296,Z4947,Z1296,Z1296⟩,⟨Z2029,Z5782,Z2029,Z2029⟩,⟨(R u56 Z2841 56),Z6978,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u45 Z631 45),Z4230,Z7669,(R u45 Z631 45)⟩,⟨Z1477,(R Z5127 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2212 43),Z6304,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3147 109),Z7190,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z167,Z3519,(R Z7332 u16 16),Z167⟩,⟨Z990,Z4690,Z990,Z990⟩,⟨Z1653,Z5352,Z1653,Z1653⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6739,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z335,Z3756,Z7425,Z335⟩,⟨Z1121,Z4853,Z1121,Z1121⟩,⟨(R u45 Z1892 45),Z5658,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),(R Z6907 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4064 u86 86),Z7579,(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1318 26),Z4997,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u56 Z2057 56),Z5856,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7004,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4324 u86 86),Z7700,(R Z746 u16 16)⟩,⟨Z1509,(R Z5152 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2234 107),Z6342,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3213 64),Z7223,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3258 u128 128),Z7230,(R u1 Z18 1)⟩,⟨Z752,(R Z4338 u86 86),Z7708,Z752⟩,⟨Z1516,(R Z5167 u78 78),Z1516,Z1516⟩,⟨(R u107 Z2239 107),Z6366,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z178,Z3563,(R Z7337 u16 16),Z178⟩,⟨Z995,Z4734,Z995,Z995⟩,⟨(R (R Z1673 u92 92) u128 128),Z5365,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6754 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u87 Z346 87),Z3762,Z7430,(R u87 Z346 87)⟩,⟨(R u87 Z1179 87),Z4861,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1930 109),Z5666,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z6914,Z2628,Z2628⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4088,(R Z7589 u92 92),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1323 26),Z5011,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2062,Z6034,Z2062,Z2062⟩,⟨(R u49 Z2902 49),Z7012,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R Z7254 u92 92),Z35⟩,⟨Z812,Z4488,(R Z7745 u92 92),Z812⟩,⟨Z1572,(R Z5214 u86 86),Z1572,Z1572⟩,⟨(R u107 Z2275 107),Z6450,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,(R (R Z7357 u16 16) u92 92),(R u1 Z201 1)⟩,⟨Z1018,(R Z4757 u78 78),Z1018,Z1018⟩,⟨Z1768,Z5397,Z1768,Z1768⟩,⟨(R u113 Z2510 113),Z6781,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3830,(R Z7449 u92 92),(R Z379 u16 16)⟩,⟨(R u87 Z1195 87),Z4897,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1973,Z5711,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6935,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4146 u78 78),Z7628,(R u107 Z558 107)⟩,⟨Z1381,(R Z5057 u78 78),Z1381,Z1381⟩,⟨Z2090,Z6088,Z2090,Z2090⟩,⟨(R u43 Z3018 43),Z7071,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,(R Z7293 u16 16),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4552,Z7787,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,Z5262,Z1602,Z1602⟩,⟨(R u109 Z2316 109),Z6528,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z258,Z3660,(R Z7385 u16 16),Z258⟩,⟨(R Z1063 u23 23),(R Z4784 u86 86),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1833,(R Z5459 u86 86),Z1833,Z1833⟩,⟨(R u49 Z2526 49),Z6821,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z395,Z3976,Z7479,Z395⟩,⟨(R u87 Z1232 87),Z4927,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1994,Z5756,Z1994,Z1994⟩,⟨(R u56 Z2792 56),Z6965,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z606,(R Z4194 u86 86),Z7652,Z606⟩,⟨Z1419,(R Z5083 u78 78),Z1419,Z1419⟩,⟨Z2177,(R Z6242 u16 16),Z2177,Z2177⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7176 u16 16),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨Z150,Z3465,(R Z7311 u16 16),Z150⟩,⟨Z960,Z4624,Z960,Z960⟩,⟨(R u87 Z1618 87),Z5302,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2334 45),Z6658,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z300,Z3710,Z7412,Z300⟩,⟨Z1106,(R Z4812 u86 86),Z1106,Z1106⟩,⟨Z1879,(R Z5488 u86 86),Z1879,Z1879⟩,⟨Z2574,Z6870,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z4024,Z7536,(R u65 Z446 65)⟩,⟨Z1306,(R Z4957 u86 86),Z1306,Z1306⟩,⟨Z2044,Z5797,Z2044,Z2044⟩,⟨(R u56 Z2846 56),Z6984,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4252,Z7678,(R u109 Z663 109)⟩,⟨Z1493,(R Z5138 u78 78),Z1493,Z1493⟩,⟨(R u43 Z2222 43),Z6313,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z3193 126),Z7196,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3263,Z7236,(R u65 Z22 65)⟩,⟨Z758,(R Z4346 u86 86),Z7723,Z758⟩,⟨(R u26 Z1520 26),(R Z5178 u78 78),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2243 43),Z6406,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z185,Z3570,(R Z7341 u16 16),Z185⟩,⟨Z999,Z4740,Z999,Z999⟩,⟨(R (R Z1677 u92 92) u128 128),Z5373,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2479,Z6759,Z2479,Z2479⟩⟩,⟨⟨Z356,Z3771,Z7435,Z356⟩,⟨(R u87 Z1183 87),Z4868,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1950,Z5679,Z1950,Z1950⟩,⟨(R u124 Z2662 124),(R Z6919 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4100,Z7598,(R u43 Z522 43)⟩,⟨(R u26 Z1327 26),Z5015,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u56 Z2066 56),Z6052,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2937 113),Z7027,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,Z7260,(R u1 Z39 1)⟩,⟨Z822,Z4510,(R Z7760 u92 92),Z822⟩,⟨Z1578,(R Z5221 u86 86),Z1578,Z1578⟩,⟨(R u45 Z2299 45),Z6458,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3617,(R Z7363 u16 16),(R u65 Z226 65)⟩,⟨Z1025,(R Z4761 u78 78),Z1025,Z1025⟩,⟨Z1774,Z5407,Z1774,Z1774⟩,⟨(R u113 Z2514 113),Z6789,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z383,Z3861,Z7454,Z383⟩,⟨(R u87 Z1199 87),(R Z4909 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1981,Z5720,Z1981,Z1981⟩,⟨(R u113 Z2725 113),Z6940,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z579,(R Z4156 u78 78),Z7637,Z579⟩,⟨Z1398,(R Z5063 u78 78),Z1398,Z1398⟩,⟨(R Z2098 u120 120),Z6182,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7109,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,(R (R Z7297 u16 16) u92 92),(R u1 Z92 1)⟩,⟨Z883,Z4560,Z7812,Z883⟩,⟨(R u87 Z1606 87),Z5269,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2321 109),(R Z6556 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z267,Z3672,(R Z7392 u16 16),Z267⟩,⟨(R u87 Z1084 87),Z4790,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1853,(R Z5466 u86 86),Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6830,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z399,Z3984,Z7492,Z399⟩,⟨(R (R Z1253 u86 86) u120 120),Z4931,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2017,Z5763,Z2017,Z2017⟩,⟨(R u87 Z2828 87),Z6969,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z614 u92 92),Z4210,Z7656,(R Z614 u92 92)⟩,⟨(R u26 Z1427 26),(R (R Z5092 u78 78) u86 86),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2200,(R Z6272 u16 16),Z2200,Z2200⟩,⟨(R u45 Z3121 45),(R Z7181 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z160,Z3498,(R (R Z7322 u16 16) u92 92),Z160⟩,⟨(R u87 Z969 87),Z4648,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1627,(R Z5317 u86 86),Z1627,Z1627⟩,⟨(R u109 Z2357 109),(R Z6715 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z326 u23 23),Z3716,Z7417,(R Z326 u23 23)⟩,⟨Z1110,Z4843,Z1110,Z1110⟩,⟨Z1884,(R Z5498 u86 86),Z1884,Z1884⟩,⟨(R u49 Z2588 49),Z6886,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u26 Z471 26),Z4032,Z7570,(R u26 Z471 26)⟩,⟨(R u26 Z1311 26),(R Z4961 u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2049,Z5818,Z2049,Z2049⟩,⟨(R u56 Z2850 56),(R Z6993 u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z692 u16 16),Z4274,(R Z7688 u92 92),(R Z692 u16 16)⟩,⟨Z1497,(R Z5142 u78 78),Z1497,Z1497⟩,⟨(R u107 Z2226 107),Z6320,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3204 126),(R Z7205 u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u56 Z3284 56) 64),Z7242,(R u65 Z26 65)⟩,⟨Z773,(R Z4351 u86 86),Z7730,Z773⟩,⟨(R u26 Z1525 26),Z5196,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u43 Z2249 43),Z6414,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z189,Z3578,(R Z7347 u16 16),Z189⟩,⟨Z1003,Z4744,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5377,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2485 u128 128),(R Z6767 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z363,Z3799,Z7440,Z363⟩,⟨(R u87 Z1187 87),Z4875,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1962,Z5688,Z1962,Z1962⟩,⟨(R u124 Z2674 124),(R Z6923 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4122 u78 78),Z7602,(R u107 Z542 107)⟩,⟨(R u26 Z1333 26),Z5028,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2076,(R Z6064 u92 92),Z2076,Z2076⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7044,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,Z7266,(R u65 Z63 65)⟩,⟨(R Z826 u78 78),Z4520,Z7771,(R Z826 u78 78)⟩,⟨Z1585,Z5250,Z1585,Z1585⟩,⟨(R u45 Z2308 45),Z6486,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R Z7367 u16 16),(R u65 Z233 65)⟩,⟨Z1034,Z4768,Z1034,Z1034⟩,⟨Z1782,(R Z5446 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2518 113),Z6800,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z387,Z3880,Z7458,Z387⟩,⟨(R u56 Z1214 56),(R Z4913 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1985,Z5732,Z1985,Z1985⟩,⟨(R u56 Z2750 56),Z6944,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z589,(R Z4164 u78 78),Z7641,Z589⟩,⟨(R Z1408 u92 92),(R Z5068 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6196 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),Z7138,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3454,(R Z7301 u16 16),(R u65 Z117 65)⟩,⟨(R (R Z930 u86 86) u90 90),Z4568,Z7837,(R (R Z930 u86 86) u90 90)⟩,⟨Z1610,Z5276,Z1610,Z1610⟩,⟨(R u109 Z2325 109),Z6580,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z277,Z3679,Z7400,Z277⟩,⟨Z1098,Z4794,Z1098,Z1098⟩,⟨Z1862,(R Z5474 u86 86),Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z6844 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z403,Z4002,Z7507,Z403⟩,⟨Z1267,Z4941,Z1267,Z1267⟩,⟨Z2022,Z5773,Z2022,Z2022⟩,⟨(R u87 Z2832 87),Z6974,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z618,Z4220,Z7663,Z618⟩,⟨Z1467,(R (R Z5096 u78 78) u86 86),Z1467,Z1467⟩,⟨Z2204,Z6298,Z2204,Z2204⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7185 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨Z164,Z3505,(R Z7327 u16 16),Z164⟩,⟨Z982,Z4672,Z982,Z982⟩,⟨Z1636,(R Z5321 u86 86),Z1636,Z1636⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6725,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z331,Z3735,Z7421,Z331⟩,⟨Z1114,Z4850,Z1114,Z1114⟩,⟨Z1888,Z5655,Z1888,Z1888⟩,⟨(R u113 Z2604 113),Z6904,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4052 u78 78),Z7575,(R u26 Z478 26)⟩,⟨(R u26 Z1315 26),Z4993,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2053,Z5838,Z2053,Z2053⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7001,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z696,Z4310,(R Z7695 u92 92),Z696⟩,⟨Z1501,(R Z5149 u78 78),Z1501,Z1501⟩,⟨(R u107 Z2230 107),Z6336,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u126 Z3208 126) u128 128),Z7218,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3319,(R Z7248 u92 92),(R u65 Z30 65)⟩,⟨Z808,Z4470,(R Z7737 u92 92),Z808⟩,⟨Z1533,(R Z5210 u86 86),Z1533,Z1533⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6434,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z193,Z3594,(R (R Z7353 u16 16) u92 92),Z193⟩,⟨Z1007,(R Z4751 u78 78),Z1007,Z1007⟩,⟨Z1742,Z5389,Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z6773 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z372,Z3826,(R Z7445 u92 92),Z372⟩,⟨(R u87 Z1191 87),Z4884,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1967,Z5701,Z1967,Z1967⟩,⟨(R u49 Z2693 49),(R Z6929 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4130 u78 78) u86 86),Z7614,(R u107 Z551 107)⟩,⟨Z1365,Z5036,Z1365,Z1365⟩,⟨Z2082,Z6072,Z2082,Z2082⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7055 u16 16),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3393,Z7283,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4532,Z7778,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1597 u23 23),Z5257,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u45 Z2312 45),Z6510,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z247,Z3652,(R Z7378 u16 16),Z247⟩,⟨(R Z1039 u92 92),Z4774,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1815 107),(R Z5453 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,Z6812,Z2522,Z2522⟩⟩,⟨⟨Z391,Z3884,Z7466,Z391⟩,⟨Z1218,Z4921,Z1218,Z1218⟩,⟨Z1989,Z5746,Z1989,Z1989⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z6961 u92 92),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z593,(R Z4172 u78 78),(R Z7647 u92 92),Z593⟩,⟨Z1412,(R Z5077 u78 78),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6218,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3092 124),Z7160,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,(R Z7305 u16 16),(R u65 Z128 65)⟩,⟨Z936,Z4588,Z936,Z936⟩,⟨Z1614,Z5291,Z1614,Z1614⟩,⟨Z2329,Z6616,Z2329,Z2329⟩⟩,⟨⟨(R Z296 u86 86),Z3684,Z7406,(R Z296 u86 86)⟩,⟨Z1102,(R Z4803 u86 86),Z1102,Z1102⟩,⟨Z1870,(R Z5481 u86 86),Z1870,Z1870⟩,⟨(R u113 Z2555 113),Z6852,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4010,(R Z7526 u92 92),(R u1 Z414 1)⟩,⟨(R Z1301 u90 90),Z4951,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2032,Z5789,Z2032,Z2032⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6979,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4232,Z7673,(R u45 Z634 45)⟩,⟨Z1481,(R Z5128 u78 78),Z1481,Z1481⟩,⟨(R u43 Z2213 43),Z6306,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3150 109),Z7191,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z172,Z3521,(R (R Z7333 u16 16) u92 92),Z172⟩,⟨Z991,Z4692,Z991,Z991⟩,⟨Z1654,Z5355,Z1654,Z1654⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6742,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u87 Z336 87),Z3758,Z7426,(R u87 Z336 87)⟩,⟨(R u87 Z1175 87),Z4854,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1913,Z5662,Z1913,Z1913⟩,⟨(R u113 Z2614 113),Z6908,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4076,Z7580,(R Z507 u78 78)⟩,⟨(R u26 Z1319 26),Z5001,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2058,Z5956,Z2058,Z2058⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7005,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4329 u86 86),Z7701,(R Z747 u16 16)⟩,⟨Z1510,(R Z5156 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2235 107),Z6344,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3215 64),Z7225,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3260 u128 128),Z7233,(R u65 Z19 65)⟩,⟨Z753,(R Z4340 u86 86),Z7709,Z753⟩,⟨Z1517,(R Z5171 u78 78),Z1517,Z1517⟩,⟨(R u107 Z2240 107),Z6368,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z179,Z3564,(R Z7338 u16 16),Z179⟩,⟨Z996,Z4735,Z996,Z996⟩,⟨(R (R Z1674 u92 92) u128 128),Z5367,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2435,Z6755,Z2435,Z2435⟩⟩,⟨⟨Z348,Z3763,Z7431,Z348⟩,⟨(R u87 Z1180 87),Z4862,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1931 109),Z5667,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2640 56),Z6915,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z512,Z4092,(R Z7593 u92 92),Z512⟩,⟨(R u26 Z1324 26),Z5012,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u56 Z2063 56),Z6042,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u49 Z2904 49),Z7018,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,(R Z7255 u92 92),(R u1 Z36 1)⟩,⟨Z813,Z4490,(R Z7746 u92 92),Z813⟩,⟨Z1573,(R Z5215 u86 86),Z1573,Z1573⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6452,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R (R Z7358 u16 16) u92 92),(R u1 Z206 1)⟩,⟨Z1019,(R Z4758 u78 78),Z1019,Z1019⟩,⟨Z1770,Z5398,Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6782,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z380,Z3832,(R Z7450 u92 92),Z380⟩,⟨(R u87 Z1196 87),(R Z4904 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1975,Z5712,Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z6936 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z559,(R Z4148 u78 78),(R Z7633 u92 92),Z559⟩,⟨Z1382,(R (R Z5058 u78 78) u86 86),Z1382,Z1382⟩,⟨Z2093,Z6094,Z2093,Z2093⟩,⟨(R Z3021 u60 60),Z7073,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨Z87,Z3433,(R Z7294 u16 16),Z87⟩,⟨(R u113 (R u65 Z872 65) 113),Z4554,Z7788,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1603 87),Z5263,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2317 109),(R Z6534 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z261,Z3665,(R Z7386 u16 16),Z261⟩,⟨(R Z1068 u23 23),Z4787,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1837,(R Z5463 u86 86),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6823,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z396,(R Z3978 u78 78),Z7483,Z396⟩,⟨(R u87 Z1233 87),Z4928,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z1995,Z5760,Z1995,Z1995⟩,⟨(R u56 Z2793 56),Z6966,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z609,(R Z4195 u86 86),Z7653,Z609⟩,⟨Z1421,(R Z5087 u78 78),Z1421,Z1421⟩,⟨Z2178,(R Z6244 u16 16),Z2178,Z2178⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z7177 u16 16),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z156,Z3467,(R Z7316 u16 16),Z156⟩,⟨(R Z962 u23 23),Z4626,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1621,Z5306,Z1621,Z1621⟩,⟨(R u45 Z2336 45),Z6660,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z309,Z3712,(R Z7413 u92 92),Z309⟩,⟨Z1107,Z4838,Z1107,Z1107⟩,⟨Z1880,(R Z5489 u86 86),Z1880,Z1880⟩,⟨Z2575,Z6871,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z449 65),Z4026,Z7567,(R u65 Z449 65)⟩,⟨(R u26 Z1308 26),(R Z4958 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2046,Z5802,Z2046,Z2046⟩,⟨(R u56 Z2847 56),Z6988,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4254 u86 86),Z7679,(R u109 Z664 109)⟩,⟨Z1494,(R Z5139 u78 78),Z1494,Z1494⟩,⟨(R u43 Z2223 43),Z6314,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3201 126),Z7198,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u56 Z3272 56) 64),(R Z7238 u92 92),(R u65 Z23 65)⟩,⟨Z762,(R Z4348 u86 86),Z7724,Z762⟩,⟨Z1521,(R Z5182 u78 78),Z1521,Z1521⟩,⟨(R u43 Z2244 43),Z6408,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z186,Z3572,(R (R Z7343 u16 16) u92 92),Z186⟩,⟨Z1000,Z4741,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5374,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2482 u128 128),Z6761,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z357,Z3773,Z7436,Z357⟩,⟨(R u87 Z1184 87),Z4869,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1955,Z5681,Z1955,Z1955⟩,⟨(R u124 Z2663 124),(R Z6920 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u43 Z525 43),Z4102,Z7599,(R u43 Z525 43)⟩,⟨(R u26 Z1330 26),Z5016,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2067,Z6054,Z2067,Z2067⟩,⟨Z2942,Z7031,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z7261,(R u1 Z41 1)⟩,⟨Z823,Z4512,(R Z7763 u92 92),Z823⟩,⟨Z1579,Z5247,Z1579,Z1579⟩,⟨(R u45 Z2300 45),Z6460,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3618,(R Z7364 u16 16),(R u65 Z227 65)⟩,⟨Z1027,(R Z4762 u78 78),Z1027,Z1027⟩,⟨Z1778,Z5411,Z1778,Z1778⟩,⟨(R u113 Z2515 113),Z6790,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z384,Z3866,Z7455,Z384⟩,⟨(R u87 Z1200 87),(R Z4910 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1982,Z5724,Z1982,Z1982⟩,⟨(R u113 Z2726 113),Z6941,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4158 u78 78),Z7638,(R Z586 u16 16)⟩,⟨Z1401,(R Z5064 u78 78),Z1401,Z1401⟩,⟨(R Z2099 u120 120),Z6186,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7128 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,(R Z7298 u16 16),(R u1 Z100 1)⟩,⟨(R u26 Z894 26),Z4562,Z7813,(R u26 Z894 26)⟩,⟨(R u87 Z1607 87),Z5270,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2322 109),(R Z6562 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z269,Z3674,(R Z7393 u16 16),Z269⟩,⟨(R Z1093 u86 86),Z4791,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1856,(R Z5467 u86 86),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6833,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z400,Z3988,(R Z7502 u92 92),Z400⟩,⟨Z1254,Z4932,Z1254,Z1254⟩,⟨Z2018,Z5767,Z2018,Z2018⟩,⟨(R u87 Z2829 87),Z6971,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z615 u92 92),Z4212,Z7657,(R Z615 u92 92)⟩,⟨Z1430,(R (R Z5093 u78 78) u86 86),Z1430,Z1430⟩,⟨Z2201,(R Z6278 u16 16),Z2201,Z2201⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7182 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨Z161,Z3500,(R Z7323 u16 16),Z161⟩,⟨Z970,Z4650,Z970,Z970⟩,⟨(R u64 Z1629 64),(R Z5318 u86 86),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6716,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z328,Z3719,Z7418,Z328⟩,⟨Z1111,Z4844,Z1111,Z1111⟩,⟨Z1885,(R Z5502 u86 86),Z1885,Z1885⟩,⟨(R u49 Z2591 49),Z6892,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z472,Z4046,Z7571,Z472⟩,⟨(R u26 Z1312 26),(R Z4965 u86 86),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2050,Z5823,Z2050,Z2050⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6995 u92 92),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4276,(R Z7689 u92 92),(R Z693 u16 16)⟩,⟨Z1498,(R Z5143 u78 78),Z1498,Z1498⟩,⟨(R u107 Z2227 107),Z6326,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u126 Z3205 126) u128 128),Z7215,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R (R Z3287 u60 60) u62 62) 64),Z7244,(R u65 Z27 65)⟩,⟨Z774,(R Z4352 u86 86),(R Z7733 u92 92),Z774⟩,⟨Z1527,Z5202,Z1527,Z1527⟩,⟨(R u43 Z2251 43),Z6416,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z190,Z3585,(R Z7348 u16 16),Z190⟩,⟨Z1004,Z4745,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5381,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2486 u128 128),(R Z6768 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z365,Z3800,Z7441,Z365⟩,⟨(R u87 Z1188 87),Z4876,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1964,Z5692,Z1964,Z1964⟩,⟨(R Z2677 u120 120),(R Z6925 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4124 u78 78),Z7603,(R u107 Z545 107)⟩,⟨Z1360,Z5030,Z1360,Z1360⟩,⟨Z2077,Z6066,Z2077,Z2077⟩,⟨(R u124 Z2975 124),Z7045,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,Z7268,(R u65 Z64 65)⟩,⟨(R Z827 u78 78),Z4524,Z7772,(R Z827 u78 78)⟩,⟨Z1588,Z5251,Z1588,Z1588⟩,⟨(R u45 Z2309 45),Z6488,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,(R Z7368 u16 16),(R u65 Z237 65)⟩,⟨(R Z1036 u92 92),(R Z4769 u86 86),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1784,(R Z5447 u86 86),Z1784,Z1784⟩,⟨(R u113 Z2519 113),Z6802,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z388,Z3881,Z7459,Z388⟩,⟨Z1215,(R Z4915 u78 78),Z1215,Z1215⟩,⟨Z1986,Z5733,Z1986,Z1986⟩,⟨(R Z2759 u62 62),Z6950,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4166 u78 78),(R Z7643 u92 92),(R Z590 u16 16)⟩,⟨(R Z1409 u92 92),(R Z5072 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6198,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3044 107),Z7139,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,(R Z7302 u16 16),(R u65 Z118 65)⟩,⟨(R (R Z931 u86 86) u90 90),Z4570,Z7843,(R (R Z931 u86 86) u90 90)⟩,⟨Z1611,Z5279,Z1611,Z1611⟩,⟨(R u109 Z2326 109),Z6588,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z286,Z3680,(R Z7401 u92 92),Z286⟩,⟨Z1099,Z4798,Z1099,Z1099⟩,⟨Z1863,(R Z5475 u86 86),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z6845 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z404,Z4004,Z7520,Z404⟩,⟨Z1292,Z4942,Z1292,Z1292⟩,⟨Z2025,Z5774,Z2025,Z2025⟩,⟨(R u87 Z2833 87),Z6975,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u45 Z622 45),Z4224,Z7664,(R u45 Z622 45)⟩,⟨Z1468,(R (R Z5097 u78 78) u86 86),Z1468,Z1468⟩,⟨Z2206,Z6300,Z2206,Z2206⟩,⟨(R u109 Z3143 109),(R Z7186 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z165,Z3506,(R Z7328 u16 16),Z165⟩,⟨Z986,Z4674,Z986,Z986⟩,⟨(R u64 Z1638 64),(R Z5322 u86 86),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6727,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z333,Z3739,Z7423,Z333⟩,⟨Z1115,Z4851,Z1115,Z1115⟩,⟨Z1889,Z5656,Z1889,Z1889⟩,⟨(R u113 Z2605 113),Z6905,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z489,Z4056,Z7576,Z489⟩,⟨(R u26 Z1316 26),Z4994,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u56 Z2055 56),Z5842,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7002,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4312,Z7697,(R Z697 u16 16)⟩,⟨Z1504,(R Z5150 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2232 107),Z6338,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7219,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3320,(R Z7249 u92 92),(R u65 Z31 65)⟩,⟨Z809,Z4472,(R Z7738 u92 92),Z809⟩,⟨(R u26 Z1536 26),(R Z5211 u86 86),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u107 Z2272 107),Z6438,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z194,Z3595,(R (R Z7354 u16 16) u92 92),Z194⟩,⟨Z1008,(R Z4752 u78 78),Z1008,Z1008⟩,⟨Z1754,Z5391,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z6774 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3827,(R Z7446 u92 92),(R Z375 u16 16)⟩,⟨(R u87 Z1192 87),Z4888,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1968,Z5708,Z1968,Z1968⟩,⟨(R u113 Z2708 113),(R Z6930 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4132 u78 78) u86 86),Z7619,(R u107 Z554 107)⟩,⟨Z1367,Z5042,Z1367,Z1367⟩,⟨Z2084,Z6074,Z2084,Z2084⟩,⟨(R u124 Z2986 124),(R Z7056 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3394,Z7284,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4534,Z7782,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,Z5258,Z1599,Z1599⟩,⟨(R u109 Z2313 109),Z6518,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z249,Z3653,(R Z7379 u16 16),Z249⟩,⟨(R Z1040 u92 92),Z4778,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1818 107),(R Z5454 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),Z6814,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z392,Z3885,Z7475,Z392⟩,⟨(R u56 Z1219 56),(R Z4922 u86 86),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1990,Z5753,Z1990,Z1990⟩,⟨Z2787,Z6962,Z2787,Z2787⟩⟩,⟨⟨Z596,(R Z4186 u78 78),(R Z7648 u92 92),Z596⟩,⟨(R u26 Z1414 26),(R Z5078 u78 78),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2155,Z6220,Z2155,Z2155⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7173 u16 16),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,(R Z7307 u16 16),(R u65 Z130 65)⟩,⟨(R Z957 u23 23),Z4596,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1615 87),Z5292,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2330 45),Z6624,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3688,Z7407,(R (R Z297 u78 78) u86 86)⟩,⟨Z1103,(R Z4804 u86 86),Z1103,Z1103⟩,⟨Z1873,(R Z5482 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2556 113),Z6853,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4012,Z7533,(R u65 Z434 65)⟩,⟨(R Z1302 u90 90),(R Z4954 u86 86),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2038,Z5790,Z2038,Z2038⟩,⟨(R u56 Z2843 56),Z6980,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u109 Z657 109),Z4234,Z7674,(R u109 Z657 109)⟩,⟨Z1489,(R Z5130 u78 78),Z1489,Z1489⟩,⟨(R u43 Z2214 43),Z6308,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3151 109),(R Z7192 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z173,Z3524,(R Z7334 u16 16),Z173⟩,⟨Z992,Z4706,Z992,Z992⟩,⟨Z1659,Z5358,Z1659,Z1659⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6745,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u87 Z340 87),Z3759,Z7427,(R u87 Z340 87)⟩,⟨(R u87 Z1176 87),Z4858,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 Z1918 109),Z5663,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),Z6909,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4080,Z7584,(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1320 26),Z5002,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u56 Z2059 56),Z5978,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2859 56),Z7006,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4330 u86 86),Z7703,(R Z748 u16 16)⟩,⟨Z1513,(R Z5159 u78 78),Z1513,Z1513⟩,⟨(R u107 Z2236 107),Z6350,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3218 64),Z7227,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z3261 u128 128),Z7234,(R u65 Z20 65)⟩,⟨Z755,(R Z4342 u86 86),Z7710,Z755⟩,⟨Z1518,(R Z5172 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2241 107),Z6402,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z181,Z3566,(R Z7339 u16 16),Z181⟩,⟨Z997,(R Z4736 u86 86),Z997,Z997⟩,⟨(R Z1675 u128 128),Z5368,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R Z2457 u16 16),Z6757,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z353,Z3764,Z7432,Z353⟩,⟨(R u87 Z1181 87),Z4863,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1939,Z5671,Z1939,Z1939⟩,⟨(R u56 Z2647 56),(R Z6917 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u43 Z516 43),Z4096,(R Z7595 u92 92),(R u43 Z516 43)⟩,⟨(R u26 Z1325 26),Z5013,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2064,Z6044,Z2064,Z2064⟩,⟨(R u113 Z2928 113),Z7023,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,Z7257,(R u1 Z37 1)⟩,⟨Z820,Z4494,(R Z7757 u92 92),Z820⟩,⟨Z1575,(R Z5216 u86 86),Z1575,Z1575⟩,⟨(R u107 Z2277 107),(R Z6454 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R (R Z7360 u16 16) u92 92),(R u65 Z221 65)⟩,⟨Z1021,(R Z4759 u78 78),Z1021,Z1021⟩,⟨Z1771,Z5402,Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6784,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z381,Z3854,(R Z7451 u92 92),Z381⟩,⟨(R u87 Z1197 87),(R Z4905 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1976,Z5716,Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z6937,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z565,(R Z4150 u78 78),Z7634,Z565⟩,⟨Z1383,(R Z5061 u78 78),Z1383,Z1383⟩,⟨(R Z2096 u120 120),Z6174,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7086,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,(R Z7295 u16 16),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4556,Z7791,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,Z5267,Z1604,Z1604⟩,⟨(R u109 Z2319 109),(R Z6546 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z262,Z3670,(R Z7388 u16 16),Z262⟩,⟨(R u87 Z1082 87),Z4788,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1841,(R Z5464 u86 86),Z1841,Z1841⟩,⟨(R u49 Z2528 49),Z6824,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z397,(R Z3980 u78 78),Z7484,Z397⟩,⟨(R u87 Z1235 87),Z4929,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1996,Z5761,Z1996,Z1996⟩,⟨(R u56 Z2795 56),Z6967,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4196 u86 86),Z7654,(R Z612 u92 92)⟩,⟨(R u26 Z1424 26),(R (R Z5090 u78 78) u86 86),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2180,(R Z6248 u16 16),Z2180,Z2180⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R Z7178 u16 16) u92 92),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3489,(R Z7320 u16 16),Z158⟩,⟨(R u87 Z967 87),Z4628,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1625,(R Z5315 u86 86),Z1625,Z1625⟩,⟨(R u45 Z2338 45),Z6694,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z321 u23 23),Z3713,Z7414,(R Z321 u23 23)⟩,⟨Z1108,Z4839,Z1108,Z1108⟩,⟨Z1882,(R Z5493 u86 86),Z1882,Z1882⟩,⟨(R u49 Z2576 49),Z6872,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z459,Z4028,(R Z7568 u92 92),Z459⟩,⟨(R u26 Z1309 26),(R Z4959 u86 86),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2047,Z5806,Z2047,Z2047⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6990,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4256 u86 86),Z7682,(R Z665 u78 78)⟩,⟨Z1495,(R Z5140 u78 78),Z1495,Z1495⟩,⟨(R u43 Z2224 43),Z6316,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3202 126),Z7199,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u56 Z3273 56) 64),Z7239,(R u65 Z24 65)⟩,⟨Z767,(R Z4349 u86 86),Z7727,Z767⟩,⟨Z1522,(R Z5186 u78 78),Z1522,Z1522⟩,⟨(R u43 Z2246 43),(R Z6410 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z187,Z3574,(R Z7344 u16 16),Z187⟩,⟨Z1001,Z4742,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5375,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2483,(R Z6764 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z359,Z3793,Z7437,Z359⟩,⟨(R u87 Z1185 87),Z4870,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1956,Z5682,Z1956,Z1956⟩,⟨(R u124 Z2668 124),(R Z6921 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u43 Z530 43),Z4104,Z7600,(R u43 Z530 43)⟩,⟨(R u26 Z1331 26),Z5020,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R u56 Z2068 56),Z6056,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2946,Z7032,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,Z7262,(R u1 Z45 1)⟩,⟨(R Z824 u78 78),Z4514,(R Z7764 u92 92),(R Z824 u78 78)⟩,⟨Z1582,Z5248,Z1582,Z1582⟩,⟨(R u45 Z2301 45),Z6462,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3620,(R Z7365 u16 16),(R u65 Z231 65)⟩,⟨Z1028,(R Z4763 u78 78),Z1028,Z1028⟩,⟨Z1780,(R Z5444 u86 86),Z1780,Z1780⟩,⟨(R u113 Z2516 113),Z6791,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z385,Z3868,Z7456,Z385⟩,⟨Z1201,(R Z4911 u78 78),Z1201,Z1201⟩,⟨Z1983,Z5727,Z1983,Z1983⟩,⟨Z2731,Z6942,Z2731,Z2731⟩⟩,⟨⟨(R Z587 u16 16),(R Z4160 u78 78),Z7639,(R Z587 u16 16)⟩,⟨Z1403,(R Z5065 u78 78),Z1403,Z1403⟩,⟨(R Z2100 u120 120),Z6188,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3037 107),(R Z7131 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,(R Z7299 u16 16),(R u1 Z104 1)⟩,⟨Z906,Z4564,Z7833,Z906⟩,⟨Z1608,Z5271,Z1608,Z1608⟩,⟨(R u109 Z2323 109),(R Z6564 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z270,Z3675,Z7398,Z270⟩,⟨Z1096,Z4792,Z1096,Z1096⟩,⟨Z1858,(R Z5468 u86 86),Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R Z6839 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z401,(R Z3990 u86 86),Z7503,Z401⟩,⟨(R u26 Z1255 26),Z4936,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2020,Z5768,Z2020,Z2020⟩,⟨Z2830,(R Z6972 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R Z616 u92 92),Z4214,Z7658,(R Z616 u92 92)⟩,⟨(R Z1438 u60 60),(R (R Z5094 u78 78) u86 86),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2202,(R Z6280 u16 16),Z2202,Z2202⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7183 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z162,Z3501,(R Z7325 u16 16),Z162⟩,⟨Z971,Z4652,Z971,Z971⟩,⟨Z1630,(R Z5319 u86 86),Z1630,Z1630⟩,⟨(R u109 Z2360 109),Z6719,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3724,Z7419,(R u87 Z329 87)⟩,⟨Z1112,Z4848,Z1112,Z1112⟩,⟨Z1886,Z5653,Z1886,Z1886⟩,⟨(R u113 Z2602 113),(R Z6901 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4048,Z7572,(R u26 Z475 26)⟩,⟨(R u26 Z1313 26),Z4991,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2051,Z5827,Z2051,Z2051⟩,⟨(R u56 Z2852 56),(R Z6997 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z694 u16 16),Z4294,(R Z7691 u92 92),(R Z694 u16 16)⟩,⟨Z1499,(R Z5147 u78 78),Z1499,Z1499⟩,⟨(R u107 Z2228 107),Z6328,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u126 Z3206 126) u128 128),Z7216,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,Z7245,(R u65 Z28 65)⟩,⟨Z775,(R Z4366 u86 86),(R Z7735 u92 92),Z775⟩,⟨(R u26 Z1530 26),Z5203,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2269 107),Z6422,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z191,Z3589,(R Z7349 u16 16),Z191⟩,⟨Z1005,Z4746,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5384,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z366,Z3813,Z7442,Z366⟩,⟨(R u87 Z1189 87),Z4878,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1965,Z5693,Z1965,Z1965⟩,⟨(R u49 Z2682 49),(R Z6927 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4126 u78 78),Z7607,(R u107 Z547 107)⟩,⟨Z1361,Z5031,Z1361,Z1361⟩,⟨Z2079,Z6068,Z2079,Z2079⟩,⟨(R u126 Z2978 126),Z7050,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,Z7270,(R u65 Z65 65)⟩,⟨Z828,Z4528,Z7774,Z828⟩,⟨Z1591,Z5252,Z1591,Z1591⟩,⟨(R u45 Z2310 45),(R Z6494 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R Z7375 u16 16),(R u65 Z239 65)⟩,⟨(R Z1037 u92 92),Z4772,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u43 Z1789 43),(R Z5448 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),Z6803,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z389,Z3882,Z7464,Z389⟩,⟨(R u56 Z1216 56),(R Z4916 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1987,Z5738,Z1987,Z1987⟩,⟨(R u126 Z2768 126),Z6959,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4168 u78 78),(R Z7644 u92 92),(R Z591 u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z5073 u78 78) u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6200,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3045 107),Z7140,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R Z7303 u16 16),(R u65 Z126 65)⟩,⟨(R Z932 u86 86),Z4572,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u87 Z1612 87),Z5284,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2327 109),Z6592,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3682,Z7402,(R (R Z294 u78 78) u86 86)⟩,⟨Z1100,(R Z4801 u86 86),Z1100,Z1100⟩,⟨Z1866,(R Z5476 u86 86),Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z6850,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z405,Z4006,(R Z7522 u92 92),Z405⟩,⟨Z1293,Z4946,Z1293,Z1293⟩,⟨Z2026,Z5778,Z2026,Z2026⟩,⟨(R Z2834 u120 120),Z6977,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u45 Z628 45),Z4228,Z7665,(R u45 Z628 45)⟩,⟨Z1471,(R (R Z5101 u78 78) u86 86),Z1471,Z1471⟩,⟨(R u43 Z2210 43),Z6302,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3145 109),Z7189,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z166,Z3517,(R Z7330 u16 16),Z166⟩,⟨Z989,Z4676,Z989,Z989⟩,⟨(R Z1646 u16 16),(R Z5326 u86 86),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u87 Z334 87),Z3741,(R Z7424 u92 92),(R u87 Z334 87)⟩,⟨Z1117,Z4852,Z1117,Z1117⟩,⟨Z1890,Z5657,Z1890,Z1890⟩,⟨(R u113 Z2612 113),Z6906,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z500,(R Z4062 u86 86),(R Z7578 u92 92),Z500⟩,⟨(R u26 Z1317 26),Z4996,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2056,Z5846,Z2056,Z2056⟩,⟨(R u56 Z2856 56),Z7003,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z724,(R Z4322 u86 86),Z7698,Z724⟩,⟨Z1506,(R Z5151 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2233 107),Z6340,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3211,Z7221,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R Z7251 u92 92),(R u65 Z32 65)⟩,⟨Z810,Z4474,(R Z7739 u92 92),Z810⟩,⟨(R u126 Z1549 126),(R Z5212 u86 86),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2273 107),Z6442,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,(R (R Z7355 u16 16) u92 92),(R u1 Z195 1)⟩,⟨Z1009,(R (R Z4753 u78 78) u86 86),Z1009,Z1009⟩,⟨Z1755,Z5392,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z6775 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3828,(R Z7447 u92 92),(R Z377 u16 16)⟩,⟨(R u87 Z1193 87),Z4889,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1969,Z5709,Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z6933,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4142 u78 78),Z7623,(R u107 Z556 107)⟩,⟨Z1371,Z5046,Z1371,Z1371⟩,⟨Z2086,Z6078,Z2086,Z2086⟩,⟨(R u126 Z2989 126),(R Z7059 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,Z7287,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4536,Z7783,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1600 87),Z5259,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2314 109),Z6520,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z255,Z3654,(R Z7381 u16 16),Z255⟩,⟨(R Z1041 u92 92),Z4779,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z1827 107),(R Z5455 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R Z6819 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z393,Z3886,Z7476,Z393⟩,⟨(R u56 Z1220 56),Z4925,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1991,Z5754,Z1991,Z1991⟩,⟨(R u56 Z2789 56),Z6963,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z602,(R Z4188 u78 78),(R Z7649 u92 92),Z602⟩,⟨(R u26 Z1415 26),(R Z5079 u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2175,(R Z6234 u16 16),Z2175,Z2175⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7174 u16 16),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3463,(R Z7308 u16 16),Z139⟩,⟨(R Z958 u23 23),Z4600,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1616 87),Z5297,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2331 45),Z6630,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3707,Z7408,(R (R Z298 u78 78) u86 86)⟩,⟨Z1104,(R Z4807 u86 86),Z1104,Z1104⟩,⟨Z1875,(R Z5483 u86 86),Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z6863,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4016,Z7534,(R u65 Z437 65)⟩,⟨(R Z1304 u90 90),(R Z4955 u86 86),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2041,Z5791,Z2041,Z2041⟩,⟨(R u56 Z2844 56),(R Z6982 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u109 Z659 109),Z4236,Z7675,(R u109 Z659 109)⟩,⟨Z1490,(R Z5133 u78 78),Z1490,Z1490⟩,⟨(R u43 Z2216 43),(R Z6310 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z3189 126),Z7193,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z175,Z3531,(R Z7335 u16 16),Z175⟩,⟨Z993,Z4708,Z993,Z993⟩,⟨Z1665,Z5362,Z1665,Z1665⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6749,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u87 Z342 87),Z3760,Z7428,(R u87 Z342 87)⟩,⟨(R u87 Z1177 87),Z4859,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1924 109),Z5664,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z6911,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4082,Z7586,(R Z509 u90 90)⟩,⟨(R u26 Z1321 26),Z5006,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2060,Z6006,Z2060,Z2060⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7007,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4331 u86 86),Z7706,(R Z749 u16 16)⟩,⟨Z1514,(R Z5164 u78 78),Z1514,Z1514⟩,⟨(R u107 Z2237 107),Z6356,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3220 64),(R Z7228 u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39878 ok39878)
