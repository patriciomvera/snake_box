import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27061 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 31769153) (lf 5637) (lf 5637)) (node (lf 15277104901262) (lf 45162512) (lf 15277104901262) (lf 15277104901262)) (node (lf 95803) (lf 52516936) (lf 95803) (lf 95803)) (node (lf 38427) (lf 16385212210224) (lf 38427) (lf 38427))) (node (node (lf 22722974343) (lf 214327) (lf 22722974343) (lf 22722974343)) (node (lf 14103629349) (lf 30104666136) (lf 14103629349) (lf 14103629349)) (node (lf 98976) (lf 25012237366) (lf 98976) (lf 98976)) (node (lf 118467) (lf 6202638773266444) (lf 118467) (lf 118467))) (node (node (lf 6132957785691270) (lf 197999) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 6589009423) (lf 7470652983365662) (lf 6589009423) (lf 6589009423)) (node (lf 8247326714725514) (lf 53540940) (lf 8247326714725514) (lf 8247326714725514)) (lf 29152811)) (node (node (lf 14588969297028) (lf 47793718) (lf 14588969297028) (lf 14588969297028)) (node (lf 32664022707) (lf 8949360036965416) (lf 32664022707) (lf 32664022707)) (node (lf 109267) (lf 15346760698894) (lf 109267) (lf 109267)) (lf 17075377121460))) (node (node (node (lf 99979) (lf 211217) (lf 99979) (lf 99979)) (node (lf 18979) (lf 12801182561296) (lf 18979) (lf 18979)) (node (lf 17205014647962) (lf 7260510969424942) (lf 17205014647962) (lf 17205014647962)) (node (lf 8811378329097370) (lf 31733897278) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 71179) (lf 198981) (lf 71179) (lf 71179)) (node (lf 31317118629) (lf 22581104668) (lf 31317118629) (lf 31317118629)) (node (lf 30791799493) (lf 47773750) (lf 30791799493) (lf 30791799493)) (node (lf 30722597) (lf 11426508327950) (lf 30722597) (lf 30722597))) (node (node (lf 9573450028423176) (lf 210303) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 5444222897855681550) (lf 24200636446) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8318658068976836) (lf 33344778336) (lf 8318658068976836) (lf 8318658068976836)) (lf 31871310509)) (node (node (lf 41758343) (lf 51216448) (lf 41758343) (lf 41758343)) (node (lf 15718443557) (lf 7191378370007080) (lf 15718443557) (lf 15718443557)) (node (lf 8599858840176788) (lf 29973626916) (lf 8599858840176788) (lf 8599858840176788)) (lf 127609))) (node (node (node (lf 51712645) (lf 210207) (lf 51712645) (lf 51712645)) (node (lf 30781297317) (lf 10878110940184) (lf 30781297317) (lf 30781297317)) (node (lf 17062723131) (lf 8950048037044270) (lf 17062723131) (lf 17062723131)) (node (lf 49759) (lf 7328125834763272) (lf 49759) (lf 49759))) (node (node (lf 10342375949) (lf 213327) (lf 10342375949) (lf 10342375949)) (node (lf 23533541003) (lf 47212572) (lf 23533541003) (lf 23533541003)) (node (lf 8106588688450694) (lf 34140126266) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29150759) (lf 16386415975528) (lf 29150759) (lf 29150759))) (node (node (lf 28089588361) (lf 26212366360) (lf 28089588361) (lf 28089588361)) (node (lf 8737021481) (lf 27690310686) (lf 8737021481) (lf 8737021481)) (node (lf 32132404879) (lf 15347295998984) (lf 32132404879) (lf 32132404879)) (lf 34288279215)) (node (node (lf 14864921996436) (lf 63523) (lf 14864921996436) (lf 14864921996436)) (node (lf 5588619149531696150) (lf 8741140020903976) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 114375) (lf 29973576740) (lf 114375) (lf 114375)) (lf 33355371))) (node (node (node (lf 39657095) (lf 197931) (lf 39657095) (lf 39657095)) (node (lf 5299825684776764422) (lf 24199063576) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062190623) (lf 7190417907938356) (lf 17062190623) (lf 17062190623)) (node (lf 15491735330976) (lf 18269892616) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 10615529999) (lf 211297) (lf 10615529999) (lf 10615529999)) (node (lf 23801973389) (lf 55617564) (lf 23801973389) (lf 23801973389)) (node (lf 31325522569) (lf 50395200) (lf 31325522569) (lf 31325522569)) (node (lf 33481412297) (lf 15965762908202) (lf 33481412297) (lf 33481412297))) (node (node (lf 7121154581) (lf 15419379335208) (lf 7121154581) (lf 7121154581)) (node (lf 25950509713) (lf 45174824) (lf 25950509713) (lf 25950509713)) (node (lf 13040390673) (lf 15346491738124) (lf 13040390673) (lf 13040390673)) (lf 16808995413)) (node (node (lf 3899402765) (lf 21244165136) (lf 3899402765) (lf 3899402765)) (node (lf 16257413687) (lf 14592733390900) (lf 16257413687) (lf 16257413687)) (node (lf 23368217) (lf 29975146538) (lf 23368217) (lf 23368217)) (lf 17076903487)))) (node (node (node (node (lf 9739) (lf 203659) (lf 9739) (lf 9739)) (node (lf 25946308241) (lf 23391656976) (lf 25946308241) (lf 25946308241)) (node (lf 32276027) (lf 55662676) (lf 32276027) (lf 32276027)) (node (lf 113363) (lf 15350796683314) (lf 113363) (lf 113363))) (node (node (lf 22722974341) (lf 202041) (lf 22722974341) (lf 22722974341)) (node (lf 14103629321) (lf 17062863892504) (lf 14103629321) (lf 14103629321)) (node (lf 35395) (lf 25817546806) (lf 35395) (lf 35395)) (node (lf 124611) (lf 21511568396) (lf 124611) (lf 124611))) (node (node (lf 7259959083474566) (lf 218023) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 14911036943) (lf 8948396622106654) (lf 14911036943) (lf 14911036943)) (node (lf 14651005509) (lf 28508203086) (lf 14651005509) (lf 14651005509)) (lf 62248651)) (node (node (lf 77335) (lf 13770116599866) (lf 77335) (lf 77335)) (node (lf 92725) (lf 7894103744345128) (lf 92725) (lf 92725)) (node (lf 109141) (lf 28357196814) (lf 109141) (lf 109141)) (lf 31780407))) (node (node (node (lf 68101) (lf 198933) (lf 68101) (lf 68101)) (node (lf 84643) (lf 14175572106256) (lf 84643) (lf 84643)) (node (lf 32798261) (lf 6768204634420270) (lf 32798261) (lf 32798261)) (node (lf 25475613) (lf 16797534316612) (lf 25475613) (lf 25475613))) (node (node (lf 11286027) (lf 206149) (lf 11286027) (lf 11286027)) (node (lf 12117354301576) (lf 27425544220) (lf 12117354301576) (lf 12117354301576)) (node (lf 30789700229) (lf 25818595386) (lf 30789700229) (lf 30789700229)) (node (lf 61196997) (lf 19880505364) (lf 61196997) (lf 61196997))) (node (node (lf 9575653213214728) (lf 221567) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 32124526251) (lf 24469072926) (lf 32124526251) (lf 32124526251)) (node (lf 8318657665534092) (lf 17484844955744) (lf 8318657665534092) (lf 8318657665534092)) (lf 31871047852)) (node (node (lf 78361) (lf 14595423774792) (lf 78361) (lf 78361)) (node (lf 32930883221) (lf 8739490753450024) (lf 32930883221) (lf 32930883221)) (node (lf 45591) (lf 29977296946) (lf 45591) (lf 45591)) (lf 16271069753))) (node (node (node (lf 43330181) (lf 218399) (lf 43330181) (lf 43330181)) (node (lf 30783392389) (lf 22588444696) (lf 30783392389) (lf 30783392389)) (node (lf 8740691487) (lf 14179598638126) (lf 8740691487) (lf 8740691487)) (node (lf 115423) (lf 21510519816) (lf 115423) (lf 115423))) (node (node (lf 23257750149) (lf 211285) (lf 23257750149) (lf 23257750149)) (node (lf 31590276779) (lf 17479207775260) (lf 31590276779) (lf 31590276779)) (node (lf 10890807817) (lf 14044575602752) (lf 10890807817) (lf 10890807817)) (node (lf 61198023) (lf 12254093272100) (lf 61198023) (lf 61198023))) (node (node (lf 28093784713) (lf 26222821404) (lf 28093784713) (lf 28093784713)) (node (lf 20899323730984) (lf 30106239006) (lf 20899323730984) (lf 20899323730984)) (node (lf 8389164252630158) (lf 29966236680) (lf 8389164252630158) (lf 8389164252630158)) (lf 17486886575278)) (node (node (lf 79387) (lf 66668158) (lf 79387) (lf 79387)) (node (lf 24608590998) (lf 44103720) (lf 24608590998) (lf 24608590998)) (node (lf 102039) (lf 16247770109988) (lf 102039) (lf 102039)) (lf 66975419))) (node (node (node (lf 52252295) (lf 207147) (lf 52252295) (lf 52252295)) (node (lf 24606232199) (lf 24467500056) (lf 24606232199) (lf 24606232199)) (node (lf 98881) (lf 13218331263028) (lf 98881) (lf 98881)) (node (lf 51747) (lf 16373517938696) (lf 51747) (lf 51747))) (node (node (lf 4866635141830415366) (lf 221537) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 12117892221068) (lf 17072526508060) (lf 12117892221068) (lf 12117892221068)) (node (lf 8177095005538440) (lf 7895482428857416) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33481411241) (lf 15969252575288) (lf 33481411241) (lf 33481411241))) (node (node (lf 11422415381) (lf 24204314164) (lf 11422415381) (lf 11422415381)) (node (lf 13217941770384) (lf 7259960408300584) (lf 13217941770384) (lf 13217941770384)) (node (lf 28105872017) (lf 15348370793484) (lf 28105872017) (lf 28105872017)) (lf 6705727369736931380)) (node (node (lf 81439) (lf 6415119933788176) (lf 81439) (lf 81439)) (node (lf 8739121689) (lf 12806295417910) (lf 8739121689) (lf 8739121689)) (node (lf 65385173) (lf 15972893773866) (lf 65385173) (lf 65385173)) (lf 34291178718)))) (node (node (node (node (lf 75397) (lf 209815) (lf 75397) (lf 75397)) (node (lf 30241272465) (lf 24196966416) (lf 30241272465) (lf 30241272465)) (node (lf 8471209515) (lf 88188) (lf 8471209515) (lf 8471209515)) (node (lf 114379) (lf 31197024312) (lf 114379) (lf 114379))) (node (node (lf 27017945737) (lf 203069) (lf 27017945737) (lf 27017945737)) (node (lf 7661177353) (lf 17063668104220) (lf 7661177353) (lf 7661177353)) (node (lf 104131) (lf 27428165686) (lf 104131) (lf 104131)) (node (lf 28627557) (lf 16376747056140) (lf 28627557) (lf 28627557))) (node (node (lf 6581132813) (lf 202101) (lf 6581132813) (lf 6581132813)) (node (lf 8468059663) (lf 45169694) (lf 8468059663) (lf 8468059663)) (node (lf 5984022775292528652) (lf 54065230) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 62772907)) (node (node (lf 14430743) (lf 48842298) (lf 14430743) (lf 14430743)) (node (lf 13919781) (lf 7050091124785192) (lf 13919781) (lf 13919781)) (node (lf 6128138514200037396) (lf 16247764342798) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 65400551))) (node (node (node (lf 9705989) (lf 214297) (lf 9705989) (lf 9705989)) (node (lf 84517) (lf 37812240) (lf 84517) (lf 84517)) (node (lf 32795165) (lf 12805209093166) (lf 32795165) (lf 32795165)) (node (lf 32815693) (lf 16386432490600) (lf 32815693) (lf 32815693))) (node (node (lf 44898955) (lf 214345) (lf 44898955) (lf 44898955)) (node (lf 15966585309320) (lf 14179586563100) (lf 15966585309320) (lf 15966585309320)) (node (lf 8036632260609156) (lf 14043770296378) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62245541) (lf 12116950016038) (lf 62245541) (lf 62245541))) (node (node (lf 28089589389) (lf 13426105548816) (lf 28089589389) (lf 28089589389)) (node (lf 23533014671) (lf 7894102402167838) (lf 23533014671) (lf 23533014671)) (node (lf 14919441935) (lf 17488066181240) (lf 14919441935) (lf 14919441935)) (lf 17074802255)) (node (node (lf 9857674860046344) (lf 27431598156) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 32796664980) (lf 8950871865464872) (lf 32796664980) (lf 32796664980)) (node (lf 6165082517612825622) (lf 31197053032) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 17144231350488))) (node (node (node (lf 69127) (lf 202021) (lf 69127) (lf 69127)) (node (lf 8034428933981316) (lf 12804947997720) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8471211551) (lf 8952247060316206) (lf 8471211551) (lf 8471211551)) (node (lf 115297) (lf 7329637663262728) (lf 115297) (lf 115297))) (node (node (lf 14041896524426) (lf 221525) (lf 14041896524426) (lf 14041896524426)) (node (lf 8245948021818506) (lf 15418957791260) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5911824443228325896) (lf 8951012525644864) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62770855) (lf 15964957604900) (lf 62770855) (lf 62770855))) (node (node (lf 13380115) (lf 42792988) (lf 13380115) (lf 13380115)) (node (lf 23802501801) (lf 34132786206) (lf 23802501801) (lf 23802501801)) (node (lf 13040393805) (lf 15352396292104) (lf 13040393805) (lf 13040393805)) (lf 30729779)) (node (node (lf 15481371) (lf 20438855696) (lf 15481371) (lf 15481371)) (node (lf 33065618582) (lf 12392904812590) (lf 33065618582) (lf 33065618582)) (node (lf 25473621) (lf 29974097958) (lf 25473621) (lf 25473621)) (lf 64117))) (node (node (node (lf 5509489161) (lf 203057) (lf 5509489161) (lf 5509489161)) (node (lf 6415535501558918) (lf 25004373016) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740696625) (lf 30112006196) (lf 8740696625) (lf 8740696625)) (node (lf 6381115388755739682) (lf 7331836686534664) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 23529857679) (lf 202089) (lf 23529857679) (lf 23529857679)) (node (lf 16241060825228) (lf 66649116) (lf 16241060825228) (lf 16241060825228)) (node (lf 104011) (lf 30117249096) (lf 104011) (lf 104011)) (lf 17073763371176)) (node (node (lf 4974933053049678340) (lf 13426113413166) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 5516420680164066322) (lf 24203257896) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 30253879953) (lf 15350786721804) (lf 30253879953) (lf 30253879953)) (lf 33484564149)) (node (node (lf 10069198377856014) (lf 7259544870211600) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16257413673) (lf 47798326) (lf 16257413673) (lf 16257413673)) (node (lf 59093657) (lf 15348380230704) (lf 59093657) (lf 59093657)) (lf 33356385)))) (node (node (node (node (lf 75399) (lf 198925) (lf 75399) (lf 75399)) (node (lf 15414813339792) (lf 8738250581634064) (lf 15414813339792) (lf 15414813339792)) (node (lf 33603544234) (lf 12392892229678) (lf 33603544234) (lf 33603544234)) (node (lf 108187) (lf 29981968446) (lf 108187) (lf 108187))) (node (node (lf 7047339141565572) (lf 203071) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14105727497) (lf 13216704909340) (lf 14105727497) (lf 14105727497)) (node (lf 5840189336398889988) (lf 14592989243446) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30726757) (lf 11428945218574) (lf 30726757) (lf 30726757))) (node (node (lf 10884489743) (lf 215971) (lf 10884489743) (lf 10884489743)) (node (lf 14914706983) (lf 7893277768440862) (lf 14914706983) (lf 14914706983)) (node (lf 31864494789) (lf 55638100) (lf 31864494789) (lf 31864494789)) (lf 25030561158244)) (node (node (lf 40185479) (lf 13770118172736) (lf 40185479) (lf 40185479)) (node (lf 14969381) (lf 25813876776) (lf 14969381) (lf 14969381)) (node (lf 32939281045) (lf 29969382420) (lf 32939281045) (lf 32939281045)) (lf 66973415))) (node (node (node (lf 18106885) (lf 212253) (lf 18106885) (lf 18106885)) (node (lf 10280713976038404) (lf 12389920552984) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 21732014450716) (lf 7261198164197422) (lf 21732014450716) (lf 21732014450716)) (node (lf 59095757) (lf 5216926054750216) (lf 59095757) (lf 59095757))) (node (node (lf 7118946179815563) (lf 212301) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 10492233332311050) (lf 17478134029340) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 54366919) (lf 28502960186) (lf 54366919) (lf 54366919)) (node (lf 118375) (lf 26348652600) (lf 118375) (lf 118375))) (node (node (lf 28093784719) (lf 13426107645976) (lf 28093784719) (lf 28093784719)) (node (lf 12118160657550) (lf 7894514719031326) (lf 12118160657550) (lf 12118160657550)) (node (lf 6020685853485732878) (lf 15344343197704) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 34288293583)) (node (node (lf 9857679021582344) (lf 58820192) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 7664854567) (lf 8951009304419368) (lf 7664854567) (lf 7664854567)) (node (lf 111255) (lf 15346766466084) (lf 111255) (lf 111255)) (lf 33484820696))) (node (node (node (lf 18619911) (lf 197927) (lf 18619911) (lf 18619911)) (node (lf 5298136284355380230) (lf 6767377047903256) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062196767) (lf 17065816682542) (lf 17062196767) (lf 17062196767)) (node (lf 15491736383696) (lf 7330049980126216) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 10607664651) (lf 212315) (lf 10607664651) (lf 10607664651)) (node (lf 31856089771) (lf 17480549957660) (lf 31856089771) (lf 31856089771)) (node (lf 27030030985) (lf 8741143242129472) (lf 27030030985) (lf 27030030985)) (node (lf 16267907625) (lf 16789862903846) (lf 16267907625) (lf 16267907625))) (node (node (lf 47000211) (lf 13422887981086) (lf 47000211) (lf 47000211)) (node (lf 23802499729) (lf 12530074283048) (lf 23802499729) (lf 23802499729)) (node (lf 13040393745) (lf 16797518587912) (lf 13040393745) (lf 13040393745)) (lf 64874163)) (node (node (lf 49102491) (lf 37763088) (lf 49102491) (lf 49102491)) (node (lf 7664855577) (lf 45701166) (lf 7664855577) (lf 7664855577)) (node (lf 25473609) (lf 16247770634278) (lf 25473609) (lf 25473609)) (lf 33355375))) (node (node (node (lf 4757210232804084740) (lf 199987) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8104935922943110) (lf 8738938850148376) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 33337) (lf 8953897133076532) (lf 33337) (lf 33337)) (node (lf 117443) (lf 8599298724896776) (lf 117443) (lf 117443))) (node (node (lf 27824823947) (lf 200045) (lf 27824823947) (lf 27824823947)) (node (lf 8468586027) (lf 6555859302240286) (lf 8468586027) (lf 8468586027)) (node (lf 54368971) (lf 17481623730248) (lf 54368971) (lf 54368971)) (lf 120427)) (node (node (lf 28628560517) (lf 13425310200886) (lf 28628560517) (lf 28628560517)) (node (lf 32662973107) (lf 7260510164118568) (lf 32662973107) (lf 32662973107)) (node (lf 15421268400272) (lf 16385202773004) (lf 15421268400272) (lf 15421268400272)) (lf 33484548789)) (node (node (lf 7821947101064334) (lf 8737288508952592) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5624718865320142888) (lf 17067439878202) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 47691) (lf 15350796159024) (lf 47691) (lf 47691)) (lf 33342017))))) (node (node (node (node (node (lf 9733) (lf 197891) (lf 9733) (lf 9733)) (node (lf 21650813585) (lf 6345163505949712) (lf 21650813585) (lf 21650813585)) (node (lf 16545331) (lf 53565516) (lf 16545331) (lf 16545331)) (node (lf 63003) (lf 16797529073712) (lf 63003) (lf 63003))) (node (node (lf 27017941639) (lf 219447) (lf 27017941639) (lf 27017941639)) (node (lf 7663276583) (lf 33325903896) (lf 7663276583) (lf 7663276583)) (node (lf 50684064) (lf 8738530559816758) (lf 50684064) (lf 50684064)) (node (lf 124651) (lf 7328538688497676) (lf 124651) (lf 124651))) (node (node (lf 7258857692533894) (lf 201071) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14911036967) (lf 7892865451577374) (lf 14911036967) (lf 14911036967)) (node (lf 105037) (lf 34144844876) (lf 105037) (lf 105037)) (lf 28087851)) (node (node (lf 14592728181394) (lf 47744566) (lf 14592728181394) (lf 14592728181394)) (node (lf 8527149196461202) (lf 6768203829113896) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 108227) (lf 15347297571854) (lf 108227) (lf 108227)) (lf 16868812368052))) (node (node (node (lf 83603) (lf 213265) (lf 83603) (lf 83603)) (node (lf 20003) (lf 8949631693648912) (lf 20003) (lf 20003)) (node (lf 17069597) (lf 24473267246) (lf 17069597) (lf 17069597)) (node (lf 25475669) (lf 32002333758) (lf 25475669) (lf 25475669))) (node (node (lf 3938827) (lf 200005) (lf 3938827) (lf 3938827)) (node (lf 31319216807) (lf 17477328719900) (lf 31319216807) (lf 31319216807)) (node (lf 28641168005) (lf 34139077686) (lf 28641168005) (lf 28641168005)) (node (lf 26511909) (lf 16374323248142) (lf 26511909) (lf 26511909))) (node (node (lf 9575649051678728) (lf 211867) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 5444222897855679502) (lf 6556821374921758) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 7754883078391948) (lf 58783840) (lf 7754883078391948) (lf 7754883078391948)) (lf 31869737645)) (node (node (lf 48053911) (lf 26222852160) (lf 48053911) (lf 48053911)) (node (lf 30698021) (lf 7261747114709032) (lf 30698021) (lf 30698021)) (node (lf 8600133718083732) (lf 29974151206) (lf 8600133718083732) (lf 8600133718083732)) (lf 16271594041))) (node (node (node (lf 39131781) (lf 213279) (lf 39131781) (lf 39131781)) (node (lf 30783394469) (lf 6415121007530008) (lf 30783394469) (lf 30783394469)) (node (lf 8740695599) (lf 14042159683630) (lf 8740695599) (lf 8740695599)) (node (lf 48719) (lf 10188750858248) (lf 48719) (lf 48719))) (node (node (lf 9434638161548292) (lf 215375) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 31587130027) (lf 24191723548) (lf 31587130027) (lf 31587130027)) (node (lf 102985) (lf 26893914176) (lf 102985) (lf 102985)) (node (lf 27037223) (lf 16798732839016) (lf 27037223) (lf 27037223))) (node (node (lf 23798817421) (lf 24201947164) (lf 23798817421) (lf 23798817421)) (node (lf 6589010449) (lf 8951007962242078) (lf 6589010449) (lf 6589010449)) (node (lf 32132402831) (lf 15348101308424) (lf 32132402831) (lf 32132402831)) (lf 17486886587598)) (node (node (lf 14863981684872) (lf 83580) (lf 14863981684872) (lf 14863981684872)) (node (lf 5588619561984085014) (lf 15415743922216) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126687) (lf 15350793013284) (lf 126687) (lf 126687)) (lf 33355323))) (node (node (node (lf 43851399) (lf 199979) (lf 43851399) (lf 43851399)) (node (lf 24607806119) (lf 12389939439640) (lf 24607806119) (lf 24607806119)) (node (lf 5733016363415923758) (lf 25011713076) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 52837) (lf 14311925772296) (lf 52837) (lf 52837))) (node (node (lf 10611334667) (lf 213345) (lf 10611334667) (lf 10611334667)) (node (lf 31856089765) (lf 17070915889180) (lf 31856089765) (lf 31856089765)) (node (lf 31327621769) (lf 34141699136) (lf 31327621769) (lf 31327621769)) (node (lf 33481412265) (lf 23638601776) (lf 33481412265) (lf 33481412265))) (node (node (lf 11416121877) (lf 51204136) (lf 11416121877) (lf 11416121877)) (node (lf 25950507665) (lf 6415535471877160) (lf 25950507665) (lf 25950507665)) (node (lf 28105874121) (lf 15346760174604) (lf 28105874121) (lf 28105874121)) (lf 16808995381)) (node (node (lf 7616021) (lf 10877037198352) (lf 7616021) (lf 7616021)) (node (lf 7664849433) (lf 47274036) (lf 7664849433) (lf 7664849433)) (node (lf 31765017) (lf 29975149610) (lf 31765017) (lf 31765017)) (lf 6885977045520137278)))) (node (node (node (node (lf 4650039322884967428) (lf 205711) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30241275537) (lf 11976548834320) (lf 30241275537) (lf 30241275537)) (node (lf 15492651) (lf 28499310676) (lf 15492651) (lf 15492651)) (node (lf 113355) (lf 58489912) (lf 113355) (lf 113355))) (node (node (lf 27017941637) (lf 205113) (lf 27017941637) (lf 27017941637)) (node (lf 7663276581) (lf 17475181279256) (lf 7663276581) (lf 7663276581)) (node (lf 38467) (lf 8738942876680246) (lf 38467) (lf 38467)) (node (lf 124579) (lf 13490529011724) (lf 124579) (lf 124579))) (node (node (lf 7259959083209862) (lf 214387) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8468059687) (lf 11980315843614) (lf 8468059687) (lf 8468059687)) (node (lf 10891856397) (lf 8740320487450702) (lf 10891856397) (lf 10891856397)) (lf 62248619)) (node (node (lf 6565395) (lf 14044994508858) (lf 6565395) (lf 6565395)) (node (lf 14969395) (lf 25008567336) (lf 14969395) (lf 14969395)) (node (lf 15727897109) (lf 29967809550) (lf 15727897109) (lf 15727897109)) (lf 33353271))) (node (node (node (lf 5509637) (lf 202005) (lf 5509637) (lf 5509637)) (node (lf 85667) (lf 28491950096) (lf 85667) (lf 85667)) (node (lf 32798237) (lf 7260785847333934) (lf 32798237) (lf 32798237)) (node (lf 24422989) (lf 15972903735376) (lf 24422989) (lf 24422989))) (node (node (lf 19682827) (lf 209221) (lf 19682827) (lf 19682827)) (node (lf 15966585310372) (lf 88092) (lf 15966585310372) (lf 15966585310372)) (node (lf 8036632798268098) (lf 13219136569402) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61196965) (lf 16787446984724) (lf 61196965) (lf 61196965))) (node (node (lf 19499129481) (lf 11564209948176) (lf 19499129481) (lf 19499129481)) (node (lf 23802498703) (lf 12528183700510) (lf 23802498703) (lf 23802498703)) (node (lf 8318658068973708) (lf 65075320) (lf 8318658068973708) (lf 8318658068973708)) (lf 31869474988)) (node (node (lf 7656975881) (lf 52528712) (lf 7656975881) (lf 7656975881)) (node (lf 32930876053) (lf 27424495656) (lf 32930876053) (lf 32930876053)) (node (lf 42567) (lf 58540088) (lf 42567) (lf 42567)) (lf 31773241))) (node (node (node (lf 51718789) (lf 220447) (lf 51718789) (lf 51718789)) (node (lf 6345029317903492) (lf 8737289582694424) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 17062723119) (lf 8951010109725742) (lf 17062723119) (lf 17062723119)) (node (lf 114383) (lf 14315161690120) (lf 114383) (lf 114383))) (node (node (lf 27560059533) (lf 212309) (lf 27560059533) (lf 27560059533)) (node (lf 6556273527833738) (lf 13219120837660) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 14112033289) (lf 8950875086690368) (lf 14112033289) (lf 14112033289)) (node (lf 61197991) (lf 8597240898675748) (lf 61197991) (lf 61197991))) (node (node (lf 28097987217) (lf 83484) (lf 28097987217) (lf 28097987217)) (node (lf 20897309675536) (lf 15414401744926) (lf 20897309675536) (lf 20897309675536)) (node (lf 8389164117101710) (lf 14311926571016) (lf 8389164117101710) (lf 8389164117101710)) (lf 17486885526702)) (node (node (lf 8141339) (lf 66684542) (lf 8141339) (lf 8141339)) (node (lf 33065624742) (lf 34135407656) (lf 33065624742) (lf 33065624742)) (node (lf 126615) (lf 16385209064484) (lf 126615) (lf 126615)) (lf 65922747))) (node (node (node (lf 70153) (lf 216367) (lf 70153) (lf 70153)) (node (lf 24607805063) (lf 8738251655375896) (lf 24607805063) (lf 24607805063)) (node (lf 17071673) (lf 28501387316) (lf 17071673) (lf 17071673)) (node (lf 54887) (lf 16785836371976) (lf 54887) (lf 54887))) (node (node (lf 21378702987) (lf 197987) (lf 21378702987) (lf 21378702987)) (node (lf 16241464267940) (lf 30097326108) (lf 16241464267940) (lf 16241464267940)) (node (lf 8177644761352328) (lf 28506630216) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31332864681) (lf 16248963387448) (lf 31332864681) (lf 31332864681))) (node (node (lf 4973805503337735172) (lf 26221303866) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 91699) (lf 7893279110618152) (lf 91699) (lf 91699)) (node (lf 30253883025) (lf 29967282188) (lf 30253883025) (lf 30253883025)) (lf 6705727163172169780)) (node (node (lf 10069194215795726) (lf 6555857423192080) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 7664325145) (lf 13218612281398) (lf 7664325145) (lf 7664325145)) (node (lf 56994457) (lf 16247771682858) (lf 56994457) (lf 56994457)) (lf 34290130142)))) (node (node (node (node (lf 83589) (lf 211867) (lf 83589) (lf 83589)) (node (lf 30249665177) (lf 12388865697808) (lf 30249665177) (lf 30249665177)) (node (lf 25145726619) (lf 66672766) (lf 25145726619) (lf 25145726619)) (node (lf 128735) (lf 31733897272) (lf 128735) (lf 128735))) (node (node (lf 27022140041) (lf 205117) (lf 27022140041) (lf 27022140041)) (node (lf 14107824677) (lf 17475986537500) (lf 14107824677) (lf 14107824677)) (node (lf 100933) (lf 27696602166) (lf 100933) (lf 100933)) (node (lf 30724709) (lf 16789063919628) (lf 30724709) (lf 30724709))) (node (node (lf 10876100109) (lf 205173) (lf 10876100109) (lf 10876100109)) (node (lf 14914706987) (lf 6415534129699870) (lf 14914706987) (lf 14914706987)) (node (lf 5984585725245949964) (lf 34145369166) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 65918635)) (node (node (lf 14433815) (lf 51213370) (lf 14433815) (lf 14433815)) (node (lf 13919765) (lf 7190828614189096) (lf 13919765) (lf 13919765)) (node (lf 6128983214411523092) (lf 16385203297294) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65400503))) (node (node (node (lf 18094597) (lf 217369) (lf 18094597) (lf 18094597)) (node (lf 13569905189) (lf 34129116176) (lf 13569905189) (lf 13569905189)) (node (lf 21723959814172) (lf 8949635720180782) (lf 21723959814172) (lf 21723959814172)) (node (lf 24418845) (lf 16798749354088) (lf 24418845) (lf 24418845))) (node (node (lf 53287563) (lf 216393) (lf 53287563) (lf 53287563)) (node (lf 87595) (lf 45636636) (lf 87595) (lf 87595)) (node (lf 8036632797480068) (lf 7895480549809210) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64342725) (lf 22322114598) (lf 64342725) (lf 64342725))) (node (node (lf 21647138441) (lf 13770105589776) (lf 21647138441) (lf 21647138441)) (node (lf 32123999911) (lf 25005945886) (lf 32123999911) (lf 32123999911)) (node (lf 14918915599) (lf 29976733232) (lf 14918915599) (lf 14918915599)) (lf 17074789935)) (node (node (lf 9857679021583380) (lf 54101582) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 32796657812) (lf 7895478133890088) (lf 32796657812) (lf 32796657812)) (node (lf 114393) (lf 31733923948) (lf 114393) (lf 114393)) (lf 33484826856))) (node (node (node (lf 3936775) (lf 204069) (lf 3936775) (lf 3936775)) (node (lf 8034429470852228) (lf 13217264861208) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 17062196791) (lf 33331671086) (lf 17062196791) (lf 17062196791)) (node (lf 12391577405141072) (lf 11425701448712) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 14041896524420) (lf 210263) (lf 14041896524420) (lf 14041896524420)) (node (lf 8245948290253962) (lf 50364444) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5912387943877872648) (lf 28504533056) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64868007) (lf 8385997494050854) (lf 64868007) (lf 64868007))) (node (node (lf 13383187) (lf 51181596) (lf 13383187) (lf 13383187)) (node (lf 25950510765) (lf 17475986585630) (lf 25950510765) (lf 25950510765)) (node (lf 10892384785) (lf 15972884860936) (lf 10892384785) (lf 10892384785)) (lf 6669628066400871474)) (node (node (lf 15482395) (lf 11564209944592) (lf 15482395) (lf 15482395)) (node (lf 16929599868054) (lf 12530343767086) (lf 16929599868054) (lf 16929599868054)) (node (lf 23374409) (lf 29974101030) (lf 23374409) (lf 23374409)) (lf 64109))) (node (node (node (lf 9804456457) (lf 204081) (lf 9804456457) (lf 9804456457)) (node (lf 8104935923207842) (lf 8738526533284888) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17071673) (lf 33333243956) (lf 17071673) (lf 17071673)) (node (lf 118501) (lf 8177086256685064) (lf 118501) (lf 118501))) (node (node (lf 27824824975) (lf 204137) (lf 27824824975) (lf 27824824975)) (node (lf 16241464264844) (lf 33318563868) (lf 16241464264844) (lf 16241464264844)) (node (lf 20748875) (lf 33338486856) (lf 20748875) (lf 20748875)) (lf 16042568028328)) (node (node (lf 24333593235) (lf 15419380908078) (lf 24333593235) (lf 24333593235)) (node (lf 5516420955041973266) (lf 6556822717099048) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 15421268400328) (lf 15352397340684) (lf 15421268400328) (lf 15421268400328)) (lf 32947153589)) (node (node (lf 5155429569463331854) (lf 7470651104317456) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16257413657) (lf 13219149152314) (lf 16257413657) (lf 16257413657)) (node (lf 65385161) (lf 29976719408) (lf 65385161) (lf 65385161)) (lf 33356353)))) (node (node (node (node (lf 83591) (lf 203021) (lf 83591) (lf 83591)) (node (lf 15418974878872) (lf 12526304652304) (lf 15418974878872) (lf 15418974878872)) (node (lf 33603544218) (lf 8949223403317294) (lf 33603544218) (lf 33603544218)) (node (lf 128715) (lf 29985120318) (lf 128715) (lf 128715))) (node (node (lf 7048438653193348) (lf 205119) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14107824649) (lf 15415736553500) (lf 14107824649) (lf 14107824649)) (node (lf 5840189336935760900) (lf 30112530486) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28625477) (lf 12116139991054) (lf 28625477) (lf 28625477))) (node (node (lf 6581131785) (lf 199555) (lf 6581131785) (lf 6581131785)) (node (lf 14910508559) (lf 23395327006) (lf 14910508559) (lf 14910508559)) (node (lf 28105345677) (lf 34146942036) (lf 28105345677) (lf 28105345677)) (lf 25028547102796)) (node (node (lf 48050839) (lf 14594751899712) (lf 48050839) (lf 48050839)) (node (lf 14969365) (lf 8738940997632040) (lf 14969365) (lf 14969365)) (node (lf 8600134121530564) (lf 15350788818964) (lf 8600134121530564) (lf 8600134121530564)) (lf 66973367))) (node (node (node (lf 37032581) (lf 215325) (lf 37032581) (lf 37032581)) (node (lf 5263726380768838660) (lf 39860248) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8740697655) (lf 7894516866514990) (lf 8740697655) (lf 8740697655)) (node (lf 58043085) (lf 7327988395808776) (lf 58043085) (lf 58043085))) (node (node (lf 72205) (lf 215373) (lf 72205) (lf 72205)) (node (lf 10492234942923786) (lf 12805997094940) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 60658375) (lf 30113579066) (lf 60658375) (lf 60658375)) (node (lf 29151847) (lf 31180509240) (lf 29151847) (lf 29151847))) (node (node (lf 28097979023) (lf 13770107686936) (lf 28097979023) (lf 28097979023)) (node (lf 16378903745702) (lf 25811255326) (lf 16378903745702) (lf 16378903745702)) (node (lf 6020685853485730830) (lf 29972566024) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 34288293551)) (node (node (lf 21649239701) (lf 30115952736) (lf 21649239701) (lf 21649239701)) (node (lf 8470687271) (lf 14591110195240) (lf 8470687271) (lf 8470687271)) (node (lf 108231) (lf 15347303339044) (lf 108231) (lf 108231)) (lf 33484296408))) (node (node (node (lf 37556871) (lf 200999) (lf 37556871) (lf 37556871)) (node (lf 5299825684777029154) (lf 23393754136) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8470158879) (lf 17478134069294) (lf 8470158879) (lf 8470158879)) (node (lf 7931769028452512) (lf 12112896221192) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 10607664647) (lf 215387) (lf 10607664647) (lf 10607664647)) (node (lf 23264578189) (lf 52465692) (lf 23264578189) (lf 23264578189)) (node (lf 31327621829) (lf 15418965147712) (lf 31327621829) (lf 31327621829)) (node (lf 12674634408839208) (lf 16240104995878) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 7400970914441363) (lf 12528168758302) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25950510737) (lf 12804952192040) (lf 25950510737) (lf 25950510737)) (node (lf 13040392777) (lf 15343538936844) (lf 13040392777) (lf 13040392777)) (lf 65922739)) (node (node (lf 49100435) (lf 5921851526102032) (lf 49100435) (lf 49100435)) (node (lf 16255315509) (lf 12531149073460) (lf 16255315509) (lf 16255315509)) (node (lf 31769177) (lf 16385209588774) (lf 31769177) (lf 31769177)) (lf 33353327))) (node (node (node (lf 4758337232222555140) (lf 202035) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 86569) (lf 13214573166616) (lf 86569) (lf 86569)) (node (lf 33329) (lf 17478939375668) (lf 33329) (lf 33329)) (node (lf 117411) (lf 11014211902476) (lf 117411) (lf 117411))) (node (node (lf 23529856647) (lf 203117) (lf 23529856647) (lf 23529856647)) (node (lf 6589011471) (lf 6766965536346142) (lf 6589011471) (lf 6589011471)) (node (lf 61709003) (lf 28507678796) (lf 61709003) (lf 61709003)) (lf 29153899)) (node (node (lf 28635902613) (lf 13426115510326) (lf 28635902613) (lf 28635902613)) (node (lf 25146254995) (lf 24471694376) (lf 25146254995) (lf 25146254995)) (node (lf 15421268398224) (lf 16797519636492) (lf 15421268398224) (lf 15421268398224)) (lf 32943483573)) (node (node (lf 15277240431766) (lf 11564231970832) (lf 15277240431766) (lf 15277240431766)) (node (lf 5624718865320142872) (lf 50419776) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 42571) (lf 15352406777904) (lf 42571) (lf 42571)) (lf 32830049))))) (node (node (node (node (node (lf 5639) (lf 199555) (lf 5639) (lf 5639)) (node (lf 25946308249) (lf 6415532250651664) (lf 25946308249) (lf 25946308249)) (node (lf 16545323) (lf 17069855797324) (lf 16545323) (lf 16545323)) (node (lf 6237280849675981850) (lf 29977243698) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 27022135943) (lf 198969) (lf 27022135943) (lf 27022135943)) (node (lf 7661178377) (lf 39909400) (lf 7661178377) (lf 7661178377)) (node (lf 50684064) (lf 12806282834998) (lf 50684064) (lf 50684064)) (node (lf 120515) (lf 12116139466764) (lf 120515) (lf 120515))) (node (node (lf 7259957204161670) (lf 203119) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8468585999) (lf 22590017566) (lf 8468585999) (lf 8468585999)) (node (lf 10891859469) (lf 8953900354302028) (lf 10891859469) (lf 10891859469)) (lf 62773995)) (node (node (lf 14592727393412) (lf 51211318) (lf 14592727393412) (lf 14592727393412)) (node (lf 8527424074368146) (lf 7190416297325608) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 124627) (lf 15348102881294) (lf 124627) (lf 124627)) (lf 17075373451444))) (node (node (node (lf 99987) (lf 216337) (lf 99987) (lf 99987)) (node (lf 22051) (lf 7050087903559696) (lf 22051) (lf 22051)) (node (lf 32801339) (lf 12530331184174) (lf 32801339) (lf 32801339)) (node (lf 25475661) (lf 32807643198) (lf 25475661) (lf 25475661))) (node (node (lf 11278859) (lf 202053) (lf 11278859) (lf 11278859)) (node (lf 31317118601) (lf 23398997020) (lf 31317118601) (lf 31317118601)) (node (lf 30791801541) (lf 17479207811126) (lf 30791801541) (lf 30791801541)) (node (lf 62247653) (lf 16376749153300) (lf 62247653) (lf 62247653))) (node (node (lf 9575653213215756) (lf 217471) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 23802500775) (lf 6767927609027614) (lf 23802500775) (lf 23802500775)) (node (lf 8317833031813260) (lf 34150087776) (lf 8317833031813260) (lf 8317833031813260)) (lf 31871060172)) (node (node (lf 48049799) (lf 17480559688768) (lf 48049799) (lf 48049799)) (node (lf 24340417173) (lf 7895065817026600) (lf 24340417173) (lf 24340417173)) (node (lf 45639) (lf 29975199786) (lf 45639) (lf 45639)) (lf 31779433))) (node (node (node (lf 43326085) (lf 215327) (lf 43326085) (lf 43326085)) (node (lf 24338844293) (lf 6555858496933912) (lf 24338844293) (lf 24338844293)) (node (lf 8740695583) (lf 8950872670771246) (lf 8740695583) (lf 8740695583)) (node (lf 65119) (lf 10188752431112) (lf 65119) (lf 65119))) (node (node (lf 23257750155) (lf 216399) (lf 23257750155) (lf 23257750155)) (node (lf 25144153739) (lf 47737884) (lf 25144153739) (lf 25144153739)) (node (lf 10890808901) (lf 8950600208781376) (lf 10890808901) (lf 10890808901)) (node (lf 62771943) (lf 16386952846444) (lf 62771943) (lf 62771943))) (node (node (lf 28093784717) (lf 25007256604) (lf 28093784717) (lf 28093784717)) (node (lf 8737021457) (lf 28495620126) (lf 8737021457) (lf 8737021457)) (node (lf 8389164252632262) (lf 28355620872) (lf 8389164252632262) (lf 8389164252632262)) (lf 17486886587566)) (node (node (lf 14864921996424) (lf 63555) (lf 14864921996424) (lf 14864921996424)) (node (lf 24608853655) (lf 8952246255009832) (lf 24608853655) (lf 24608853655)) (node (lf 114327) (lf 15352403632164) (lf 114327) (lf 114327)) (lf 66975475))) (node (node (node (lf 52240007) (lf 203051) (lf 52240007) (lf 52240007)) (node (lf 23532490375) (lf 6556820569615384) (lf 23532490375) (lf 23532490375)) (node (lf 5733016363415923742) (lf 12806014399540) (lf 5733016363415923742) (lf 5733016363415923742)) (node (lf 54885) (lf 15961199505416) (lf 54885) (lf 54885))) (node (node (lf 10611334663) (lf 215393) (lf 10611334663) (lf 10611334663)) (node (lf 31856089741) (lf 17483234322460) (lf 31856089741) (lf 31856089741)) (node (lf 8177645701663940) (lf 8953898743689280) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 31333388969) (lf 16791473516594) (lf 31333388969) (lf 31333388969))) (node (node (lf 11422413333) (lf 26216560680) (lf 11422413333) (lf 11422413333)) (node (lf 12186746441872) (lf 6556272961281064) (lf 12186746441872) (lf 12186746441872)) (node (lf 30253883085) (lf 15347297047564) (lf 30253883085) (lf 30253883085)) (lf 16271059509)) (node (node (lf 7612941) (lf 11842336346128) (lf 7612941) (lf 7612941)) (node (lf 16255315497) (lf 24204343348) (lf 16255315497) (lf 16255315497)) (node (lf 59093717) (lf 15350794586154) (lf 59093717) (lf 59093717)) (lf 17557085609182)))) (node (node (node (node (lf 69253) (lf 206083) (lf 69253) (lf 69253)) (node (lf 30249665183) (lf 8948807059921936) (lf 30249665183) (lf 30249665183)) (node (lf 15488539) (lf 58808416) (lf 15488539) (lf 15488539)) (node (lf 128733) (lf 29981968440) (lf 128733) (lf 128733))) (node (node (lf 27022135941) (lf 198973) (lf 27022135941) (lf 27022135941)) (node (lf 6587435529) (lf 11566088993820) (lf 6587435529) (lf 6587435529)) (node (lf 101059) (lf 8950049110786102) (lf 101059) (lf 101059)) (node (lf 8530729332999330) (lf 14315162738700) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 74257) (lf 199029) (lf 74257) (lf 74257)) (node (lf 6319525391) (lf 12392632707102) (lf 6319525391) (lf 6319525391)) (node (lf 14651005453) (lf 14596210468942) (lf 14651005453) (lf 14651005453)) (lf 65920747)) (node (node (lf 8139287) (lf 14594750326842) (lf 8139287) (lf 8139287)) (node (lf 7664330277) (lf 12804403786792) (lf 7664330277) (lf 7664330277)) (node (lf 15725791765) (lf 15352397864974) (lf 15725791765) (lf 15725791765)) (lf 65400563))) (node (node (node (lf 9703941) (lf 211225) (lf 9703941) (lf 9703941)) (node (lf 87715) (lf 30102568976) (lf 87715) (lf 87715)) (node (lf 17066525) (lf 25010140206) (lf 17066525) (lf 17066525)) (node (lf 32815701) (lf 16385220598864) (lf 32815701) (lf 32815701))) (node (node (lf 37558923) (lf 211273) (lf 37558923) (lf 37558923)) (node (lf 15965644998792) (lf 12392873352220) (lf 15965644998792) (lf 15965644998792)) (node (lf 7473132551373956) (lf 8950049647657018) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64346853) (lf 8598475701782548) (lf 64346853) (lf 64346853))) (node (node (lf 21647138445) (lf 11564217028624) (lf 21647138445) (lf 21647138445)) (node (lf 32124526247) (lf 8949358694788126) (lf 32124526247) (lf 32124526247)) (node (lf 106063) (lf 34156379256) (lf 106063) (lf 106063)) (lf 122479)) (node (node (lf 7656974857) (lf 26894727240) (lf 7656974857) (lf 7656974857)) (node (lf 24340154516) (lf 8739765631359016) (lf 24340154516) (lf 24340154516)) (node (lf 61011) (lf 58540094) (lf 61011) (lf 61011)) (lf 6777679273082794040))) (node (node (node (lf 51726981) (lf 198949) (lf 51726981) (lf 51726981)) (node (lf 8034429471640226) (lf 11565305712664) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 17062723103) (lf 28499814446) (lf 17062723103) (lf 17062723103)) (node (lf 130783) (lf 11288262494216) (lf 130783) (lf 130783))) (node (node (lf 11839114384516) (lf 214357) (lf 11839114384516) (lf 11839114384516)) (node (lf 8245948290520738) (lf 15418152481820) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14114132489) (lf 7895481355115584) (lf 14114132489) (lf 14114132489)) (node (lf 64872167) (lf 15964957601828) (lf 64872167) (lf 64872167))) (node (node (lf 6203464102779016) (lf 99868) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 20899323730960) (lf 33327476766) (lf 20899323730960) (lf 20899323730960)) (node (lf 107089) (lf 14527762571272) (lf 107089) (lf 107089)) (lf 8953285932850350)) (node (node (lf 7616019) (lf 34142485628) (lf 7616019) (lf 7616019)) (node (lf 33065624726) (lf 8953895522463784) (lf 33065624726) (lf 33065624726)) (node (lf 8670640303869078) (lf 15347303863334) (lf 8670640303869078) (lf 8670640303869078)) (lf 65918651))) (node (node (node (lf 3359904263) (lf 198961) (lf 3359904263) (lf 3359904263)) (node (lf 31052357287) (lf 12527378394136) (lf 31052357287) (lf 31052357287)) (node (lf 17071665) (lf 14592720807988) (lf 17071665) (lf 17071665)) (node (lf 58983) (lf 14311925775368) (lf 58983) (lf 58983))) (node (node (lf 23526186635) (lf 199017) (lf 23526186635) (lf 23526186635)) (node (lf 8315629705185420) (lf 65073180) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 8177645701663880) (lf 8740319682144328) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481396905) (lf 16381571008574) (lf 33481396905) (lf 33481396905))) (node (node (lf 4974933052512019460) (lf 26222876736) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5514450355327091730) (lf 23397948456) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 30253882057) (lf 28356672524) (lf 30253882057) (lf 30253882057)) (lf 6705727369733253172)) (node (node (lf 10069198377858070) (lf 6766963657297936) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 16255314457) (lf 14043246008374) (lf 16255314457) (lf 16255314457)) (node (lf 59093705) (lf 16385210637354) (lf 59093705) (lf 59093705)) (lf 17557085609182)))) (node (node (node (node (lf 99973) (lf 201993) (lf 99973) (lf 99973)) (node (lf 30249665169) (lf 6556819495873552) (lf 30249665169) (lf 30249665169)) (node (lf 33737762475) (lf 7190004785768494) (lf 33737762475) (lf 33737762475)) (node (lf 114331) (lf 32002333752) (lf 114331) (lf 114331))) (node (node (lf 27022144137) (lf 197951) (lf 27022144137) (lf 27022144137)) (node (lf 7663276553) (lf 12529507520540) (lf 7663276553) (lf 7663276553)) (node (lf 11428729413) (lf 8951011183467574) (lf 11428729413) (lf 11428729413)) (node (lf 27576901) (lf 14312462643212) (lf 27576901) (lf 27576901))) (node (node (lf 6581132809) (lf 203659) (lf 6581132809) (lf 6581132809)) (node (lf 14910510607) (lf 6556271619103774) (lf 14910510607) (lf 14910510607)) (node (lf 5984586550283113484) (lf 30120394836) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 8812479994762410)) (node (node (lf 40185491) (lf 26221279290) (lf 40185491) (lf 40185491)) (node (lf 30698035) (lf 7261197358891048) (lf 30698035) (lf 30698035)) (node (lf 32940337813) (lf 15347299144724) (lf 32940337813) (lf 32940337813)) (lf 66973427))) (node (node (node (lf 9710085) (lf 218393) (lf 9710085) (lf 9710085)) (node (lf 10277415441155076) (lf 17061790150672) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 21732014453812) (lf 7050091930091566) (lf 21732014453812) (lf 21732014453812)) (node (lf 32815645) (lf 16386969361516) (lf 32815645) (lf 32815645))) (node (node (lf 44899979) (lf 206155) (lf 44899979) (lf 44899979)) (node (lf 10488934797427722) (lf 17065815596060) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 101959) (lf 27697650746) (lf 101959) (lf 101959)) (node (lf 64342693) (lf 16377557605414) (lf 64342693) (lf 64342693))) (node (node (lf 23794622089) (lf 51191824) (lf 23794622089) (lf 23794622089)) (node (lf 32123999887) (lf 12803061609502) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853485732934) (lf 15343269451784) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 12886153764588590)) (node (node (lf 5047131659050690568) (lf 55674452) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 93751) (lf 27692932136) (lf 93751) (lf 93751)) (node (lf 111303) (lf 32002359406) (lf 111303) (lf 111303)) (lf 33484826840))) (node (node (node (lf 10228231) (lf 207141) (lf 10228231) (lf 10228231)) (node (lf 85543) (lf 45166616) (lf 85543) (lf 85543)) (node (lf 8471207455) (lf 45676590) (lf 8471207455) (lf 8471207455)) (node (lf 30257029793) (lf 11425703021576) (lf 30257029793) (lf 30257029793))) (node (node (lf 73231) (lf 214359) (lf 73231) (lf 73231)) (node (lf 23801976485) (lf 17068231524380) (lf 23801976485) (lf 23801976485)) (node (lf 5912387943877871624) (lf 8951424842508352) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 60657319) (lf 22296424486) (lf 60657319) (lf 60657319))) (node (node (lf 39660179) (lf 34134096924) (lf 39660179) (lf 39660179)) (node (lf 23802501777) (lf 11980318465064) (lf 23802501777) (lf 23802501777)) (node (lf 13040393801) (lf 16247762769928) (lf 13040393801) (lf 13040393801)) (lf 64875251)) (node (node (lf 41760403) (lf 11976528377872) (lf 41760403) (lf 41760403)) (node (lf 8739122741) (lf 12805221676078) (lf 8739122741) (lf 8739122741)) (node (lf 31765077) (lf 15352404156454) (lf 31765077) (lf 31765077)) (lf 32828013))) (node (node (node (lf 9808650761) (lf 207153) (lf 9808650761) (lf 9808650761)) (node (lf 8104385361822854) (lf 7050088977301528) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17071665) (lf 47249460) (lf 17071665) (lf 17071665)) (node (lf 120549) (lf 8317823746088968) (lf 120549) (lf 120549))) (node (node (lf 27829019279) (lf 209257) (lf 27829019279) (lf 27829019279)) (node (lf 89647) (lf 6133646834028574) (lf 89647) (lf 89647)) (node (lf 20747787) (lf 52492360) (lf 20747787) (lf 20747787)) (lf 17073763356840)) (node (node (lf 28635900563) (lf 51207214) (lf 28635900563) (lf 28635900563)) (node (lf 25146780339) (lf 6767928951204904) (lf 25146780339) (lf 25146780339)) (node (lf 7895689420968080) (lf 15972885909516) (lf 7895689420968080) (lf 7895689420968080)) (lf 33484557013)) (node (node (lf 21650814607) (lf 7892863572529168) (lf 21650814607) (lf 21650814607)) (node (lf 16255308313) (lf 14593538697274) (lf 16255308313) (lf 16255308313)) (node (lf 56988313) (lf 29976722480) (lf 56988313) (lf 56988313)) (lf 33354337)))) (node (node (node (node (lf 99975) (lf 204045) (lf 99975) (lf 99975)) (node (lf 15418974878864) (lf 8949356815739920) (lf 15418974878864) (lf 15418974878864)) (node (lf 33603540122) (lf 6556823522405422) (lf 33603540122) (lf 33603540122)) (node (lf 104091) (lf 31197024318) (lf 104091) (lf 104091))) (node (node (lf 7048439728771718) (lf 209815) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 23800925861) (lf 44060700) (lf 23800925861) (lf 23800925861)) (node (lf 28642218693) (lf 15417622970422) (lf 28642218693) (lf 28642218693)) (node (lf 28625445) (lf 16376747580430) (lf 28625445) (lf 28625445))) (node (node (lf 10876099081) (lf 201607) (lf 10876099081) (lf 10876099081)) (node (lf 14914706959) (lf 11978427882526) (lf 14914706959) (lf 14914706959)) (node (lf 31864494733) (lf 17070916956244) (lf 31864494733) (lf 31864494733)) (lf 12815647313021004)) (node (node (lf 41758355) (lf 15419385626688) (lf 41758355) (lf 41758355)) (node (lf 30700085) (lf 13216720650280) (lf 30700085) (lf 30700085)) (node (lf 7755433910044820) (lf 15972888006676) (lf 7755433910044820) (lf 7755433910044820)) (lf 64868023))) (node (node (node (lf 39129733) (lf 217373) (lf 39129733) (lf 39129733)) (node (lf 10280715586651140) (lf 17475181230104) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8740697647) (lf 25815449646) (lf 8740697647) (lf 8740697647)) (node (lf 30122813644) (lf 8313150821636104) (lf 30122813644) (lf 30122813644))) (node (node (lf 3896777227) (lf 216397) (lf 3896777227) (lf 3896777227)) (node (lf 5372024291182003210) (lf 13218315528220) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 60661447) (lf 33334816826) (lf 60661447) (lf 60661447)) (node (lf 27577895) (lf 32791128120) (lf 27577895) (lf 27577895))) (node (node (lf 21647137417) (lf 14044985595928) (lf 21647137417) (lf 21647137417)) (node (lf 16378903745678) (lf 13215378472990) (lf 16378903745678) (lf 16378903745678)) (node (lf 32132931215) (lf 15346490689544) (lf 32132931215) (lf 32132931215)) (lf 34288291535)) (node (node (lf 21649238665) (lf 17484863044704) (lf 21649238665) (lf 21649238665)) (node (lf 8470160935) (lf 8951421621282856) (lf 8470160935) (lf 8470160935)) (node (lf 126675) (lf 15348108648484) (lf 126675) (lf 126675)) (lf 128635))) (node (node (node (lf 43848327) (lf 202023) (lf 43848327) (lf 43848327)) (node (lf 5299825134215644166) (lf 8737701899557912) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062194735) (lf 24474840116) (lf 17062194735) (lf 17062194735)) (node (lf 15491736383648) (lf 7330462296989704) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 6316368399) (lf 221531) (lf 6316368399) (lf 6316368399)) (node (lf 31855040165) (lf 53516316) (lf 31855040165) (lf 31855040165)) (node (lf 28104297097) (lf 8952249476235328) (lf 28104297097) (lf 28104297097)) (node (lf 12673603213496360) (lf 16377544473638) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 76309) (lf 51199006) (lf 76309) (lf 76309)) (node (lf 25950509737) (lf 13217269055528) (lf 25950509737) (lf 25950509737)) (node (lf 10891858449) (lf 15344344246284) (lf 10891858449) (lf 10891858449)) (lf 8813030826419378)) (node (node (lf 49100427) (lf 6344063994313744) (lf 49100427) (lf 49100427)) (node (lf 8739122729) (lf 13218343845940) (lf 8739122729) (lf 8739122729)) (node (lf 25473561) (lf 15348110221354) (lf 25473561) (lf 25473561)) (lf 33353279))) (node (node (node (lf 20573393543) (lf 205107) (lf 20573393543) (lf 20573393543)) (node (lf 6587436581) (lf 8950045084254232) (lf 6587436581) (lf 6587436581)) (node (lf 50684064) (lf 7260786921075766) (lf 50684064) (lf 50684064)) (node (lf 120551) (lf 9776970865676) (lf 120551) (lf 120551))) (node (node (lf 27824823943) (lf 204141) (lf 27824823943) (lf 27824823943)) (node (lf 14911036971) (lf 7189178004557854) (lf 14911036971) (lf 14911036971)) (node (lf 53843595) (lf 30118297676) (lf 53843595) (lf 53843595)) (lf 28628523)) (node (node (lf 28635900549) (lf 15419383005238) (lf 28635900549) (lf 28635900549)) (node (lf 32664021683) (lf 8738253802859560) (lf 32664021683) (lf 32664021683)) (node (lf 15421267873936) (lf 29972569102) (lf 15421267873936) (lf 15421267873936)) (lf 17075377129684)) (node (node (lf 15277240431758) (lf 8948394743058448) (lf 15277240431758) (lf 15277240431758)) (node (lf 5624718865320136728) (lf 17068245184576) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 63059) (lf 15972895346736) (lf 63059) (lf 63059)) (lf 32830017))))) (node (node (node (node (node (lf 9735) (lf 201607) (lf 9735) (lf 9735)) (node (lf 30241275545) (lf 6556269740055568) (lf 30241275545) (lf 30241275545)) (node (lf 16545307) (lf 54089806) (lf 16545307) (lf 16545307)) (node (lf 114397) (lf 29977246770) (lf 114397) (lf 114397))) (node (node (lf 20573393541) (lf 201017) (lf 20573393541) (lf 20573393541)) (node (lf 14107824679) (lf 34131213336) (lf 14107824679) (lf 14107824679)) (node (lf 50684064) (lf 8949636793922614) (lf 50684064) (lf 50684064)) (node (lf 120483) (lf 21511565324) (lf 120483) (lf 120483))) (node (node (lf 7259959083474570) (lf 205711) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14914708015) (lf 11566111019038) (lf 14914708015) (lf 14914708015)) (node (lf 10354461197) (lf 17482160601164) (lf 10354461197) (lf 10354461197)) (lf 65919723)) (node (node (lf 14592728181380) (lf 13426116558906) (lf 14592728181380) (lf 14592728181380)) (node (lf 8527424342803602) (lf 7260785042027560) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108179) (lf 29967806478) (lf 108179) (lf 108179)) (lf 126583))) (node (node (node (lf 6836920372497540) (lf 220433) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 26147) (lf 25807585296) (lf 26147) (lf 26147)) (node (lf 15493661) (lf 8949360842271790) (lf 15493661) (lf 15493661)) (node (lf 32817757) (lf 16247778498628) (lf 32817757) (lf 32817757))) (node (node (lf 11279883) (lf 204101) (lf 11279883) (lf 11279883)) (node (lf 31319216805) (lf 24204306460) (lf 31319216805) (lf 31319216805)) (node (lf 28642216581) (lf 7894518477127738) (lf 28642216581) (lf 28642216581)) (node (lf 64344805) (lf 16789066016788) (lf 64344805) (lf 64344805))) (node (node (lf 9575653213215752) (lf 219519) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 23802500751) (lf 7260508821941278) (lf 23802500751) (lf 23802500751)) (node (lf 8318658068976780) (lf 17072527568992) (lf 8318658068976780) (lf 8318658068976780)) (lf 31871060140)) (node (node (lf 6414433838244998) (lf 17480969944128) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 32930883237) (lf 26887622696) (lf 32930883237) (lf 32930883237)) (node (lf 61017) (lf 29976772656) (lf 61017) (lf 61017)) (lf 31779385))) (node (node (node (lf 51714693) (lf 217375) (lf 51714693) (lf 51714693)) (node (lf 30783396517) (lf 6766964731039768) (lf 30783396517) (lf 30783396517)) (node (lf 17062723127) (lf 27694505006) (lf 17062723127) (lf 17062723127)) (node (lf 48671) (lf 7328538151626760) (lf 48671) (lf 48671))) (node (node (lf 27560057483) (lf 221519) (lf 27560057483) (lf 27560057483)) (node (lf 31590275755) (lf 17066889341980) (lf 31590275755) (lf 31590275755)) (node (lf 14114132549) (lf 27430787136) (lf 14114132549) (lf 14114132549)) (node (lf 64869095) (lf 11429461117988) (lf 64869095) (lf 64869095))) (node (node (lf 23798817417) (lf 26221245468) (lf 23798817417) (lf 23798817417)) (node (lf 10700453750263824) (lf 14589768017950) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 7825252091006094) (lf 29966233608) (lf 7825252091006094) (lf 7825252091006094)) (lf 16455422287022)) (node (node (lf 14864921995400) (lf 99964) (lf 14864921995400) (lf 14864921995400)) (node (lf 33199842983) (lf 33330098216) (lf 33199842983) (lf 33199842983)) (node (lf 126663) (lf 15972892200996) (lf 126663) (lf 126663)) (lf 66975467))) (node (node (node (lf 43855495) (lf 204075) (lf 43855495) (lf 43855495)) (node (lf 31050257063) (lf 6767926803721240) (lf 31050257063) (lf 31050257063)) (node (lf 5733016294024305694) (lf 25817022516) (lf 5733016294024305694) (lf 5733016294024305694)) (node (lf 58981) (lf 16236078460936) (lf 58981) (lf 58981))) (node (node (lf 10615537167) (lf 220075) (lf 10615537167) (lf 10615537167)) (node (lf 31855037069) (lf 58769436) (lf 31855037069) (lf 31855037069)) (node (lf 7614145052117128) (lf 17480549988416) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33481411273) (lf 31703727160) (lf 33481411273) (lf 33481411273))) (node (node (lf 11416119813) (lf 17480963652648) (lf 11416119813) (lf 11416119813)) (node (lf 13217941772432) (lf 7048854174194728) (lf 13217941772432) (lf 13217941772432)) (node (lf 30253883081) (lf 15348102357004) (lf 30253883081) (lf 30253883081)) (lf 16807930421)) (node (node (lf 9998687764228108) (lf 6133644954980368) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 16255315481) (lf 17478951435316) (lf 16255315481) (lf 16255315481)) (node (lf 56994505) (lf 15352405205034) (lf 56994505) (lf 56994505)) (lf 34291182814)))) (node (node (node (node (lf 71301) (lf 208131) (lf 71301) (lf 71301)) (node (lf 25946305169) (lf 6415944567515152) (lf 25946305169) (lf 25946305169)) (node (lf 32273963) (lf 65099896) (lf 32273963) (lf 32273963)) (node (lf 113307) (lf 29985120312) (lf 113307) (lf 113307))) (node (node (lf 22722978441) (lf 199997) (lf 22722978441) (lf 22722978441)) (node (lf 14105727525) (lf 41434140) (lf 14105727525) (lf 14105727525)) (node (lf 102083) (lf 26891292726) (lf 102083) (lf 102083)) (node (lf 117349) (lf 16239308101644) (lf 117349) (lf 117349))) (node (node (lf 2285640201) (lf 200053) (lf 2285640201) (lf 2285640201)) (node (lf 14910510631) (lf 13217266434078) (lf 14910510631) (lf 14910510631)) (node (lf 14649952781) (lf 30118821966) (lf 14649952781) (lf 14649952781)) (lf 62772939)) (node (node (lf 6565383) (lf 15419384053818) (lf 6565383) (lf 6565383)) (node (lf 15718443571) (lf 8949634914874408) (lf 15718443571) (lf 15718443571)) (node (lf 6128983214411523140) (lf 15972886433806) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66974455))) (node (node (node (lf 5511685) (lf 213273) (lf 5511685) (lf 5511685)) (node (lf 91811) (lf 33323806736) (lf 91811) (lf 91811)) (node (lf 32801309) (lf 8738529486074926) (lf 32801309) (lf 32801309)) (node (lf 24422941) (lf 16248993536104) (lf 24422941) (lf 24422941))) (node (node (lf 40704651) (lf 213321) (lf 40704651) (lf 40704651)) (node (lf 15966585310344) (lf 12805191785500) (lf 15966585310344) (lf 15966585310344)) (node (lf 8036082504795268) (lf 26892341306) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62245573) (lf 8600949602963476) (lf 62245573) (lf 62245573))) (node (node (lf 23794622093) (lf 13425300239376) (lf 23794622093) (lf 23794622093)) (node (lf 32124526223) (lf 6768202486936606) (lf 32124526223) (lf 32124526223)) (node (lf 10892381711) (lf 66649212) (lf 10892381711) (lf 10892381711)) (lf 17074804271)) (node (node (lf 9855475836790792) (lf 53577292) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 32796664996) (lf 14041354377256) (lf 32796664996) (lf 32796664996)) (node (lf 36375) (lf 29982015556) (lf 36375) (lf 36375)) (lf 33485089513))) (node (node (node (lf 6907426824589445) (lf 199973) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8033879178167428) (lf 8948395816800280) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8471211567) (lf 30110433326) (lf 8471211567) (lf 8471211567)) (node (lf 114335) (lf 11288264067080) (lf 114335) (lf 114335))) (node (node (lf 14038137640068) (lf 217429) (lf 14038137640068) (lf 14038137640068)) (node (lf 8245123388097674) (lf 48788508) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5912387943877872708) (lf 27699223616) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62770887) (lf 16789594468388) (lf 62770887) (lf 62770887))) (node (node (lf 75283) (lf 33328787484) (lf 75283) (lf 75283)) (node (lf 20899323727888) (lf 41482270) (lf 20899323727888) (lf 20899323727888)) (node (lf 10892384841) (lf 14311929716744) (lf 10892384841) (lf 10892384841)) (lf 124531)) (node (node (lf 7616011) (lf 6765864145661968) (lf 7616011) (lf 7616011)) (node (lf 16929599868054) (lf 17477328762920) (lf 16929599868054) (lf 16929599868054)) (node (lf 111193) (lf 15348109172774) (lf 111193) (lf 111193)) (lf 64123))) (node (node (node (lf 3359904261) (lf 201009) (lf 3359904261) (lf 3359904261)) (node (lf 31052353159) (lf 7894101596861464) (lf 31052353159) (lf 31052353159)) (node (lf 33343) (lf 8951423231895604) (lf 33343) (lf 33343)) (node (lf 58987) (lf 15961199508488) (lf 58987) (lf 58987))) (node (node (lf 23526186631) (lf 201065) (lf 23526186631) (lf 23526186631)) (node (lf 16241464267916) (lf 63516) (lf 16241464267916) (lf 16241464267916)) (node (lf 8177645701662856) (lf 14595405162568) (lf 8177645701662856) (lf 8177645701662856)) (lf 17073763371208)) (node (node (lf 4974933053048890372) (lf 100012) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 5516420955310679586) (lf 8948810281147432) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 30253882001) (lf 29967285260) (lf 30253882001) (lf 30253882001)) (lf 33484564181)) (node (node (lf 10069198377858062) (lf 7189176125509648) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8739115545) (lf 14593001826358) (lf 8739115545) (lf 8739115545)) (node (lf 65389273) (lf 16797527500842) (lf 65389273) (lf 65389273)) (lf 33356409)))) (node (node (node (node (lf 71303) (lf 206089) (lf 71303) (lf 71303)) (node (lf 13215790084240) (lf 24465402896) (lf 13215790084240) (lf 13215790084240)) (node (lf 25145463962) (lf 24204830766) (lf 25145463962) (lf 25145463962)) (node (lf 128723) (lf 32807643192) (lf 128723) (lf 128723))) (node (node (lf 5921439234722948) (lf 201023) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14107828777) (lf 12804386476060) (lf 14107828777) (lf 14107828777)) (node (lf 5840188786643076100) (lf 28501911606) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27576869) (lf 8599299261767692) (lf 27576869) (lf 27576869))) (node (node (lf 10876100105) (lf 213369) (lf 10876100105) (lf 10876100105)) (node (lf 8468057615) (lf 6767377853209630) (lf 8468057615) (lf 8468057615)) (node (lf 5984586550283110412) (lf 33341632596) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 121453)) (node (node (lf 41759383) (lf 17480968371258) (lf 41759383) (lf 41759383)) (node (lf 15717393957) (lf 7894516061208616) (lf 15717393957) (lf 15717393957)) (node (lf 32941386389) (lf 15348104454164) (lf 32941386389) (lf 32941386389)) (lf 64874167))) (node (node (node (lf 18098693) (lf 211229) (lf 18098693) (lf 18098693)) (node (lf 10280715587439138) (lf 17474107537424) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 11126791400351772) (lf 7190829419495470) (lf 11126791400351772) (lf 11126791400351772)) (node (lf 59095765) (lf 16799286225004) (lf 59095765) (lf 59095765))) (node (node (lf 53288587) (lf 211277) (lf 53288587) (lf 53288587)) (node (lf 10492234943714850) (lf 23386414108) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 20746823) (lf 8951011720338490) (lf 20746823) (lf 20746823)) (node (lf 60132005) (lf 16378899782704) (lf 60132005) (lf 60132005))) (node (node (lf 23798817423) (lf 13425302336536) (lf 23798817423) (lf 23798817423)) (node (lf 32123997839) (lf 8949633572697118) (lf 32123997839) (lf 32123997839)) (node (lf 6020121941324106766) (lf 15343537888264) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 12886153764576302)) (node (node (lf 9857679021583368) (lf 28505339988) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8470687283) (lf 14178793331752) (lf 8470687283) (lf 8470687283)) (node (lf 126681) (lf 32807665780) (lf 126681) (lf 126681)) (lf 17144231350488))) (node (node (node (lf 10231303) (lf 208165) (lf 10231303) (lf 10231303)) (node (lf 7394316839) (lf 6556270813797400) (lf 7394316839) (lf 7394316839)) (node (lf 17062196783) (lf 34136980526) (lf 17062196783) (lf 17062196783)) (node (lf 30255981217) (lf 7329775102217224) (lf 30255981217) (lf 30255981217))) (node (node (lf 4165213707) (lf 210267) (lf 4165213707) (lf 4165213707)) (node (lf 23801976461) (lf 25802342428) (lf 23801976461) (lf 23801976461)) (node (lf 31325523653) (lf 30115151936) (lf 31325523653) (lf 31325523653)) (node (lf 119401) (lf 16240104992806) (lf 119401) (lf 119401))) (node (node (lf 40708755) (lf 11566088996382) (lf 40708755) (lf 40708755)) (node (lf 25950510761) (lf 12392635328552) (lf 25950510761) (lf 25950510761)) (node (lf 10892382737) (lf 16385201724424) (lf 10892382737) (lf 10892382737)) (lf 64349875)) (node (node (lf 41760395) (lf 14175560022032) (lf 41760395) (lf 41760395)) (node (lf 7664855593) (lf 13217538539566) (lf 7664855593) (lf 7664855593)) (node (lf 23374361) (lf 15972892725286) (lf 23374361) (lf 23374361)) (lf 130687))) (node (node (node (lf 9808654857) (lf 197939) (lf 9808654857) (lf 9808654857)) (node (lf 8104935117636742) (lf 25809682456) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17068593) (lf 34138553396) (lf 17068593) (lf 17068593)) (node (lf 124645) (lf 8388192490790920) (lf 124645) (lf 124645))) (node (node (lf 23529856651) (lf 199021) (lf 23529856651) (lf 23529856651)) (node (lf 6589011495) (lf 6415121812836382) (lf 6589011495) (lf 6589011495)) (node (lf 5948486421909898250) (lf 34143796296) (lf 5948486421909898250) (lf 5948486421909898250)) (lf 17073762832552)) (node (node (lf 24333593221) (lf 13218341486644) (lf 24333593221) (lf 24333593221)) (node (lf 24609384083) (lf 7190141419416616) (lf 24609384083) (lf 24609384083)) (node (lf 14390073069712) (lf 16247763818508) (lf 14390073069712) (lf 14390073069712)) (lf 33484556981)) (node (node (lf 21650812559) (lf 22586347536) (lf 21650812559) (lf 21650812559)) (node (lf 5622748059043647512) (lf 48846906) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 65385113) (lf 14526162438192) (lf 65385113) (lf 65385113)) (lf 33354305)))) (node (node (node (node (lf 75403) (lf 200975) (lf 75403) (lf 75403)) (node (lf 15418974875792) (lf 25002275856) (lf 15418974875792) (lf 15418974875792)) (node (lf 17205014647962) (lf 6767929756511278) (lf 17205014647962) (lf 17205014647962)) (node (lf 128667) (lf 31703737918) (lf 128667) (lf 128667))) (node (node (lf 7048439728771716) (lf 222127) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 22726658697) (lf 17065010286620) (lf 22726658697) (lf 22726658697)) (node (lf 30789702341) (lf 33333768246) (lf 30789702341) (lf 30789702341)) (node (lf 30722629) (lf 16789064443918) (lf 30722629) (lf 30722629))) (node (node (lf 10884489737) (lf 213919) (lf 10884489737) (lf 10884489737)) (node (lf 5442533085787212814) (lf 8948808938970142) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 31863442061) (lf 17483234342996) (lf 31863442061) (lf 31863442061)) (lf 25030561155148)) (node (node (lf 48049811) (lf 50415168) (lf 48049811) (lf 48049811)) (node (lf 7664323093) (lf 8950047231737896) (lf 7664323093) (lf 7664323093)) (node (lf 8600134121530516) (lf 16247765915668) (lf 8600134121530516) (lf 8600134121530516)) (lf 8953906156129462))) (node (node (node (lf 43324037) (lf 220445) (lf 43324037) (lf 43324037)) (node (lf 24338846373) (lf 21246262296) (lf 24338846373) (lf 24338846373)) (node (lf 8740697631) (lf 8738941802938414) (lf 8740697631) (lf 8740697631)) (node (lf 114271) (lf 9776433994760) (lf 114271) (lf 114271))) (node (node (lf 3896777221) (lf 210255) (lf 3896777221) (lf 3896777221)) (node (lf 25144679083) (lf 14042952394780) (lf 25144679083) (lf 25144679083)) (node (lf 54365831) (lf 48822330) (lf 54365831) (lf 54365831)) (node (lf 29150791) (lf 16795511613520) (lf 29150791) (lf 29150791))) (node (node (lf 23794621065) (lf 51195928) (lf 23794621065) (lf 23794621065)) (node (lf 90673) (lf 8950045889560606) (lf 90673) (lf 90673)) (node (lf 27836386959) (lf 15346759126024) (lf 27836386959) (lf 27836386959)) (lf 34288291503)) (node (node (lf 11015690987656) (lf 65111672) (lf 11015690987656) (lf 11015690987656)) (node (lf 5588619561984091158) (lf 30108860456) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108183) (lf 29973573668) (lf 108183) (lf 108183)) (lf 33356411))) (node (node (node (lf 52236935) (lf 204071) (lf 52236935) (lf 52236935)) (node (lf 5299825683971458054) (lf 11977622576152) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062194719) (lf 6768205439726644) (lf 17062194719) (lf 17062194719)) (node (lf 15491736379552) (lf 7330599735944200) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 10611335695) (lf 207763) (lf 10611335695) (lf 10611335695)) (node (lf 31855040141) (lf 54041628) (lf 31855040141) (lf 31855040141)) (node (lf 31329718981) (lf 33336389696) (lf 31329718981) (lf 31329718981)) (node (lf 6489412817325690920) (lf 16789862906918) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 11416119827) (lf 13425306530856) (lf 11416119827) (lf 11416119827)) (node (lf 23801975441) (lf 14041902782504) (lf 23801975441) (lf 23801975441)) (node (lf 13040392721) (lf 29972568076) (lf 13040392721) (lf 13040392721)) (lf 125557)) (node (node (lf 12803069781130) (lf 6414432739015696) (lf 12803069781130) (lf 12803069781130)) (node (lf 8739122713) (lf 14042977572916) (lf 8739122713) (lf 8739122713)) (node (lf 31765065) (lf 15348378657834) (lf 31765065) (lf 31765065)) (lf 33349183))) (node (node (node (lf 22720877191) (lf 210231) (lf 22720877191) (lf 22720877191)) (node (lf 7661178405) (lf 28494047256) (lf 7661178405) (lf 7661178405)) (node (lf 98992) (lf 7894105623393334) (lf 98992) (lf 98992)) (node (lf 124647) (lf 11015017211916) (lf 124647) (lf 124647))) (node (node (lf 27829026447) (lf 209261) (lf 27829026447) (lf 27829026447)) (node (lf 8468586023) (lf 7259546749259806) (lf 8468586023) (lf 8468586023)) (node (lf 54367883) (lf 33339535436) (lf 54367883) (lf 54367883)) (lf 29152843)) (node (node (lf 12389946041476) (lf 47737891) (lf 12389946041476) (lf 12389946041476)) (node (lf 25146779283) (lf 12529525877800) (lf 25146779283) (lf 25146779283)) (node (lf 43603) (lf 15346492262414) (lf 43603) (lf 43603)) (lf 17075377129652)) (node (node (lf 15277240429710) (lf 12392629037072) (lf 15277240429710) (lf 15277240429710)) (node (lf 5624718865319612440) (lf 17480562048064) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 42523) (lf 16247773255728) (lf 42523) (lf 42523)) (lf 32817729))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc88d21219c95292cd2629246cb0a79cc67b29ce234f90367398f5235e850e36f9cc61438d7a11184b612f85ea02b9c827b086c940dc00e723829e7b29ce22c68452355849e0229c760f290351b3dc7672383ca1b39ce1414d236430503734f9cc679f8fa21c7cf4e3b69222404912221c46cf73a82de2879551121c26e1b3400f0a78452024848673a8d6212784a615387121d287567399cbe73c8d263e8800d168d0b648e90f1121c0920a79cc6114848671d871e1c4874a1d59cbe73c8faa1138ea234c800e1278cea3559ce63d48ed2486900a43b90321b788022059cb205885a140cc76e736400f3a8844e0039cc51c7c48671d80920a79cc611484a61258d1e3558d6a14e9ce672b871e72c9cf23d484f640c819a0a19c9540ccd7a0569c827a38dbf42c900a292d1da36d471f0a784520249dee125848671d816216786b279544871c78a4a72c80920a79cc61c4874a1d59cbe73c8faa1138ea234c84867b2800f13d853a1539cae73987723d48ed2486900a42c90ee12f800e1b8448773c9cbe05d8e2e0a79cc61149ce20b78a1e121849e14e854e72b9ce61dc8f525f6980a3c9879e2dc8f6d121c29e73184523398cea355848673996be1439cae1928d3713a8a5700b859d292c14a40d871f05d8e2e024829e7318452129849633b8d5635b8d6a14e9ce67389cf22878f520b797be602871e72f9de63c98f6e2dc87a10b7ca563058a490a7c45217185c216a9cea71d9cb237e814a7b48d367388d6e0b784a213d86a214e854e72b9cc67398d7a40c9c8e0a7830a348891a2c48b3273c8faa1ce8f523b6921e488900e40491de47d8dbe38e8986281895d0a7c44a0a782b272f88161dc8576432922a1c590f61b650337319c760f28736556861673642df34d9ce235b85c673a85c271d85aa72c9ed20528dfa1c4903672382de72f874e73c8d3273c8faa7319c8e0528dfa112903240290c215d880a736503301783ca2469032414911a486818621c8a062598b120b887e63b642df01783ca246814a11288160a88576430900a40c905206182de2818b1225950371c48dfa112874a1d59cc672f9cf22058d323ea8ea215d90c2432900a404911a48690f621a8ed21f086dd34dc5c271d85aa72c814a1719cea37e844a34d8a1e0199e9a40d9cbe2058576430900a40c91ee0618e3a0f28faa723875673c503701989121d2874e7239cf20f28b1a061893640d914b48a91497a6c5c271d80661719cea2878d3624485aa72c9ed20528dfa11284527b584a233b8d6a73c8faa38e91ee47d900a40490c2452857624d88022058b1a72f9e9a7235ed71709c761719cea2878d3616a9cb237e845213d86a214e854e1af9cae7319ce635e9ed640291ee38d5ed773a9c762878d3624989120528dfa11290b243091d67a3857215d8ce2720861e20088163a79cee72f870a00c803e0ac820a7238a820f28736292957d7b4c14a37e844a1148022014809a12280927389c8e2448d3628783ca061903240d900a40490c2452857624d88022058b1a72f9cf27b3ceae1c244930249c8e0229c76014802200789121148cea33b8d1e3558d6235a84927399cea73c8a1e2c68936450914a402901242c91d640d9ece72c814a0f281857b3c59e17a8652193864a73b9c8272b8df635d80ae1118ce21308ea21da870672f5ecb114809a35b849d7b1d22a4285ec309b9c957afcd3a01a84797aadeaa7aedc8e7adc7367315eb335a9eaf3ab870a00884a57aac0927a9c4a635a9ea37319e9f1ce9cf17a6c2b21c25e977209cee7a4c16a388859d395cc6e2f28cb5394ce5233a8e557a3c44a02b861a12e5e8b4109e8749190817a0cd5237742132d8908a48c91a9083c20e00b8211521c7e21f087e652154cf1f287ea5335e7f23c9cc579ecfde3fe99c579dc0aa35e84b979cc55e1548d563775e6f3ab8d4e3be5e6b05a8e161695e673688e0a3a65167484916537bdcae72e85ee72c4deb37b8ce637a5e633248b022f28b99797cc922f78cb9796cc922b289f22a35e5705885ae06649bf1999bf126bc9be26b8b996fcce223a35bef6fc9bee2e65adb6b69ade2e64e27389859d277cf9a3e58d190ebde0610083ae01344bf35e84bd274c9de2da89d1387c91a2cc8d662594e1b3878e1a3105e532fa8385793cbea0e25e4b48f9195791cc5e2c89e430f39e3f4669e3b48c907578dcc520f38ca641c923e4715e332798a2178bcbda3248ace7888c1632c5e2b0bd8385789cc9625c89f22b18a8d788c972787cc922b38a8d786cf923f45e173248ada31c8cb1784cc9a3cd8f923f6866a20e5e0f38885a53a5ccfe3418eb63a38fd93a4ce9633e8e91782c36e493d082491905920ccbee0e2438f42491ce493437f0e38b720df482f20c8c3e20b5e070ce83aa1005e0319b84f177fcd4e3775df7323839677d5dfb0ec83f577dc88a77cc3260f6416705781663105def3438cea02484a577ac44a189880a15b5de70ac8705778c44211c5ddf021819d) (ReplayFast.packedGroup 6 0x918699004c00e72e88ee02282d617382a273c9cea3ea8d3216d9cb237e844a408873640c8e3247b91f64029012430905648885723b6800200487ea0b650330a89cf273a8faa34c8dfa0039cba38c86925af91f118bc7360039cba355848e739852e5b842d70039cba114849e3559ce614b96c10a8d03640c85ba16d9c764779eaa0a8982a15f98c10a8c7360039cba1d5874e7239cc672f83ca01788ee11382a2219911a4479122402900e40490ee437905618b86921f182d5630dc7673a873635b9ce20b78a1e6305eab35a84522009eae12880227b39ea97abc74e7aad1fe72f582b71d9cea1cd8d6e73882de28798297a8c0c613a56bf48e90dd477d0360039cba11485ea47788027a89cae5af84ea00b80c67839c821849ced7a8c5ea0039cba11486061809e9f73b9c8205a9e0d5afc5ea0039cba1148cfa36885a673b816a1849c81554dcae13884e600b8cfa16951df17a903640c85b671d800e35a85ba1cd9cba114955212887561d39c8e7319cbe0f2805e23b844e0a88866446911e448900a403901243b91de415862e1b982d61da87723338cda1f187ce72b8db6139957f3659ce5554dc7673a8736026848a0249ce20b79c8e28783ca55f503335a87360039cba114849a12787561d3808a7239cc672f9c760f288ee40c91ff2019cd940cc44e219911a40290ee40c862d40dcd6a1cd800e72e845272c844a40891fe126849e1d5874e0229c8e7319cbe71d88ee205903547fd02272c844a35a87360039cba11491fe73a8dfa1779552022886e12890c243287561d3900a4049c8e7319cbe43691ee43d82a223b869a18b86e61a4821a1da8772333852e72b8e367398a06365819e00b84ed554dcb235a800e11488161779cbe022874e12851ff72c8d6a11491fe200881672f874e7b3802212851ff1739c764089cb211287360039cba47f87567239cc623b9035408dcb20039cba37b85f640880c672051ff1739c7672c844a35a87360039cba11484a20068092723902223d9035408dcb20039cba11485ea37b85fa13a8da273b4b2b1149eb11cdc7362ca4b2f40891fd1cdc7360ac9eb91cdc73655488021c484525af482748d90b11cdc712114844a1139cb272f9ea27319e9e12087361ce9c8e73c82b27b38eae162858e20a88262cb5e9f73187121149eb672380921298d6a7a755535549ea135bc4520268d6e1285ea734c89120198a1e24d8ece38e5ea37a887121148d6a12880927ae5e9b40490b9554d5522cadcbe2a1c71673149d32ca8b322e689d224780ca2a18d9e26055531c484527ad9c8e02495527a95e9737e856d554d5527315def430900a43686915f6ce4a3838e1231055535549cb20039dee21b90c240290da13d97d97a3c8ee1a45def72c9cba602c5f273657db72e829e73655537ad9c8e0ac871211495525afdece7a85553120882a209858a16395523ab9ea1556d0b248d90d9554c7122cb9ea1487c73a7314b2f1149de60ac80926a69aa213789223108b2e0c244df346804e1378d1a0138f3a0d287a1476c03e162870944cd0da1a54d3723d869121bc6da15b9c7637e85ce73a46db05285690a7c8e21a4400f114829e00387127aa449342d848748e90c5003dcda12184921b6800d14ec53a114864a21b849e3398cea34d449314e84920a78452112844e72c9cbe192886e1278ce633a84e61ba849521bc01a00784ea33e859d1b6c53a0a78452200880a72c864a125859633a801e12744971928599124c29e7b29ce2114849a1248495003c00e723829e121853a7b29ce21b69cf22c68d3e731845221b801e00b81421278ce63558d6213a9ce673a85ea1928f5272c8dfa15e90c2402921a3ea8ed921bc00e0a7848614e9eca73886da73c9cc6114886e022849e3558d627399cea3d49c8e2c68d3e01b89123ea8eda489901645389367258a060a1819d21bdc760039c8e0a7848614e9eca73886da73c8b1a34f9cc623586ce0f28d623e8886e44890124888eda3d08f527398d9637846db121853a0039c8e0a79cc61148d6a127849a022874e71d9cbe0f282a2201876e23586da43b900a446886518bc2a21b6454f185862e72c4487736848673c8d6a0a7845215388022019cbe1d39ead153c4520a79cae73691da72c862e73188d61dd84460039c8e1539c760f2921e194864e73b9c8236080ae13090ba4049132552cfbe231521f1149cda552862f17a863218b9e95153dcae0a79cc673687761219cf235a84460039c8e114808a058849e12984f6153874e7399cbe35e82a21b690f240390b612d85ea18c91e71678e2273b51db0a79cc673688d672b87761219cf235a84460039c8e1148616202903671d808a12784a613d854e1d39ce672f8d7a0a884b616886d940dc3ca052886615a8dbf4149119292ce16393448772b9cc612186cb1dd9cd912fc91a0268d6e257448772b86ca1539ce635e829e7318f5234984f61118a4a40290b212d84be17a80ae720848644590164798db5121dcc6)) (q (ReplayFast.packedGroup 6 0x37d85a61949ced207c2b216c9cea16b9c76447800e728844234e8062731873211e90a64839226117870a7b38e9e73c8faa207511f0039ca21108d3a0189cc61cc847a42a91be45490a248a91222009cda235886a2198faa0f29cf272387520ac82fe0c18096447503342c90c240c51df0039ca2110900615a9cee053865e720514b33584c1447dce22c489122878935442d05242650ef46f9151415cfa273c503b3509cf140dc0ae1305033185880a15b856a335800a130502337e8e39405cfaa38c4b2b17d814e2ca50131178cfa34184f200c870d403dcee402dcda401ce0277a4f7742796be1a44f6700b803e13c8cfe1c34f5f0039ca2014807201a9ce27238b320ac83090a8cd5a0039ca2014807201a80627389c8e71d891a2cc82a1387c442350874611b4def37d8e31259d0a248a91222594cdf43090b215b856a335800a12e4b2b1108569157c14a0039ca27368442157880a15a455f432901243d855e72b90c640390b6426800e7288062736800e72884422ca9de233184b61dd9cc52cac00e7288a8713f9cc521bcbce2e6455f450909a0039ca20189cda1579ce6365886e72f89ae1c48a867788cde7388dee73a8b2a73884f63ab8d4a2448de626189322c48f0537bc9120039ca2426806277884f647b914237e8a1e7a9892e73c89863538de5337c7120039ca24879cf2731873e72382b20258b320c24b2b73c87427314a871c4800e7288d1e3508d4673c9ce23ab8f062cc9cc61cf9c8d26bcd96115800e72884426a69aa211e846a3478d4235184f673c9ce23788de63d789ae1e280ce13b486f426800e728806211088222a1847a33387371b7871f1db9cc51c6c71a731455f426800e728806234b9de21499cc5150c0d213b408b0258e1d004ceae779400f1c79cb20039cba602800e72e9cc623b808a1578cd633280121509ce673184f60039cba1a490e24048f564788db51b2cf662db8f75157c55e736462f48a91e1157c71e72c800e72e85f220280120039cba73188ee1c79cb211284f60eeddee15b429f0ee83b6013408b1c7800e37b9cae72c844a00484f61cd9cc60a7808a72f877212d90b640390c643c881618b8cde15b408b0a79cc61c7800e37b9cae72c844a00484f6736877612d90b640390c6022880a21b408b00484f61c79cb21129cae0038dee0a79cc6736877612d90b2402911a72e88e21cd808a1d3880a334408b00484f67319cae73687761cd800e72e88e21c79cb21128dee0a784b642c900a44287f23d090b640390c6450855e35584524b497a21298676014808a02680923629c767389c8e79c814a1b6898615c88023328b2a24c8b1a73c429f7319cae1b2801272b800e731871e37b9cb211284f672e829e00284b242c900a4369e8d0a7dcda1c7800e37b9cb2112801213d8cd615c90c240290da731829e72e4edb3809ced3b5d006005471f0039cba731871e2389cd938fd7b213197e11c7c71e00388fe5fd4d6319880c61678cfa13c4cd373c89673e888691c7c736004847e16e9cea3e998e91b3c3b620d462f11187721b742e33ab9cf10b6d22a44842d717a84461dd84b612c8d8202b9cee19a9c810a8ca3e25941872448d3e2c68935017d23643b401373182a273c800e72e88ee0049c760b8805e3328cd234f9ce27b28d6e16e9cb2408814a15c90c2402911a0619c8e1d28fa20b6418771d9cf21cd83ca3e88871017c2a273c8fa20b88d620049c760039cba23b82a273c873611482da18b82d612885ba1d29cb24089c8e112814a0f2805e21c911a4489126402901240590c2488903a15c81863378a063b58b122c69ce21a6c91a259462f0049c760039cba23b82a273c873602680927389c8e0f28b1a1c7449b3d38ed90b6c2e235882a21149cbe0b682d612680921d842db11382e20039cba23b873616e9cb240882d90b8c01271d800e72e88ee0a89cf21cd9cea34c8faa1a6862e1b3891a0268d6e38f8a062598b120b8874a72f8ea23b59222404912247f8869409c0d22e642e32c49cf23ea8d3272383ca01788725509122404905648882e21fa8ed938fc6ce35b800e72e88ee0a89cf273a8faa34c801271d873638f9cbe1d29c8e0f28872409912538fc2a273c9cea3ea8d321cd8ea238f91f640492222074e3f0a89cf273a8faa34c8e3d1b3c2a273c9cea3ea8d320049c767388a1e1b3902740591fa38f4b173628de51b3dce20049c7673a82a273c8d320039cba23b8faa1a6862e1cd86ce723845202484a21d29cbe3a89226207cf4e3b4481b3628de11b3ca1e01989123ea8d320f28b1a21c893645291211a6c0127b282d602486cd004c00e72e88ee0a89cf21cd845202282d616d85ce72c902273a844a3ea862e1288012723874a72f82db205886e36f8869004c00e72e88ee02282d617382a273c9cea3ea862e34c85b672c8dfa112902205d9a9e6a580122c48b1a2c59ce224689662818e3a47b91f2402900e43090de21b8572206881e055814e30291ae4099042) (ReplayFast.packedGroup 6 0x3688e2229584f10b5dcda0b89cc6117800e6a8855e1fd84f60b5855a235900a426923642c859a5f992da2029cb23a7849616597ae404802e007816a22a878a0eb961d166c55e13d845e402909a48d90c273188d600382d61569ce60b89ca21ab881e73a859a72c880a40197aa73b86223689c820319e021da921d207c55e13d900a428922a4489cc6235881e47e9cb1207c6ae00382d615682e211784961658e22404816a73b876a720863a38f459b38584950b5c4f61519cae11782e21539cc61dd855e0039ca2110900a426923642c903212d9cb236082d673b8e2216647f71fd9cda0b89cc6117800e728844240384fe149881e72b9ce672c98c2720862205388d620294a215a97aa1f190c6196923a73b912e552500f73682e24039cb220296b5403dcda15782e2731845e4038e9e42c92364269009403d6aa165859a153802e33e84ea72b47f71579cda1fd900e72c91da207c2e2731845e0039ca213f852672b9ce6365881d403c45e73188d60b8800e72884426a69aa220296b613f852672b9ce636598c2720862205397aa15a865a4319cee48e912e403876a552500f5ad845e5f484ee1f2803203480ce5fc870e2fb8eb22e647f7403845e7319cda235835215782e213d86ae402909a427923648e90b2430910e1fb87f61da877672c9cae20290065ea9cee1888da2554dc82488c0c613c500f7319cda235855e0b897e62029cb240384f6476d00a426909e48d923a42c910e1fd500f73188d60b8845e5f9880a72c800e72896ba40384fe1669cae33e881d403c8d60039ca25ae97e613f880a72b864a72c481f192859600b84e91fdc3521579cda0b89cc61179aa23a78596166802e007803e010816a3418e221c39c8273b876a0cd863a1fb83ae5ea887e585455f731800e728873e1d09c8e1fd9cf10b8dcc60039ca211087321579cb216c85ae73a9c7634e806211e90a248a91f60b89cee37d881e4059cf1207dcc61579cb20039ca2110873216c9cea34e85ae71d806211e909a48d90b23a790a248a9122207858e79f900d207c55e72c881e1fdc45e48842e3731855e72c800e72884421cc85b273a8d3a16b9c76018847a426923642c8e9e428922a44882e20d48e221fd9cf273688d6403cfa640347f70039ca21109cc61cc8d3a018847a428922a448909e48e910e1178faa79f8f4e21a87fe1fd880213d84fe1da9551403ceae731800e7288732117887221a83ca2009c8e1698752476455f731855e5af9cad26bce0a178455f731800e7288732117844226b900e1499ce66309c82736814e18888d6202856a4309236446855e21a9c761728fa673a500f731800e72887320b88352402909a427923648e90c2443849a778865a4035de3117800e728844277a84e600c80c633f8da21c39c8273b88020538e0218a857926bdcc60039ca21cc844213d86a2402909a48d90c226b8da27789cee720982b380862a053857126bc2e20d484f6731800e7288732402909e48e910e12686a211784f20319c82736814e18889ad126dcc60039ca21cc876a1fb88d673642e3117982a72b82e26309ce6031865655f849a72c9cc60039ca21cc9de213c876a73688d64875de3031957e731800e7288732402909a48d90c27785deb55f9cc60039ca21cc900a4269236430845e13a9de3368900d630c65636585467a8557f731845e0039ca213d852655f84e90b8c49a72c9c820b8862273652d33e999c10b8c49a72c814e731800e72887320b889ad402c00e72884424b449af0039ca21109cda202856a43290c248a9236428855e11b9c7634e85ca73a42e3731800e728873260a9cae402849a72c845e11085267398d9673688d6202856a43290c248a9236428911a15789ae21a9c7601c85ca7389cea2468d523ea82e2346582b1269cb25af9cc5602c0ae186844260284ba3318cd611b910a47f580b11090b242d923648e909a431846e33291fd5afc00e72884fe1109cda1dd873240c923642692d311b8e1e11a8d3a73c82a273a503b1d49039449d20e44952273628e89488c2b21d49ecd487c44234b8f5611b87f2427923a44351ff053861a15c500b731800e728900a71d87321729cea34e8df21269cb211091fe11e9ebe014800272382b273688d620285764309236446886a3ea9cf21d482fd47fd0a248a9122731800e72887321729cea73688d647ec80a447cfa621a500b1269cb2731800e72880624479cea3829cee1cc89ae4269236430900926bdcc60039ca2110847a11a8d2e13f9ce626b9cad447c49a003817638b85e1287cc6e2cf449b126881f16b9c7672383ca16c9cea3e9800e728844234e8062731873211e90a248a912279f8871126dcc60039ca211085b273a8d3a16b9c76018873211e911e428922a47d845e207875273c8faa2878faa0ac800e728844234e8062731873211e90a648392260c08b1212651e311084fe18c84b53a7c00e728864a72b9cda13f82d5287c00e7288d3a00780967388a1e38e8df2))) (q (q (ReplayFast.packedGroup 6 0x3808df672c9cea16c8d5a39342a3192865a3b69cb1061dcda0049cbe061871e73685ea0049cbe0039ca211082a273b8652196865e72c9cae720882202b814e15e90ca48a90ba2a184b10a8ccda73685ea0049cbe0039ca21108d8272b864a1959cb27208822053857a432922a43d871a1b741870619cea0b582a273b42d773685ea0049cbe0039ca21108652196865e72c9cae72083ba1de80ae4329e9a13042a30619cea73685ea0049cbe0039ca211082d648e90c60ee9cb2193864a7209cae02b877a0a884c10eec4422089e950ebdcda17a801272f876e3a788e672c882223142d773685ea4818fbe39a42a342e8fbe48a920a39a41870a8801272f800e7288722736880617a844211e909a48d90b2430856e0619cb272b864e1de903672041a7130800a15e401373681a617a9cc60049cba238800e0eb9ca1069dcc60049cba238800e72885160b59cb217c81a50b5dcc60049cba23882d6731800e728801272e83af14581a73dd81a50b5c2d60049cba117860e1829e9d0b5dcc60039ca20049cba145845e2009cda23882d672c8732069909a42790a248d923a48a912a4439122219886a0eb85ea17f860e1829cae73b9c82368816a0319e021da849a1fc8bc60ee8fde23243bb7259c826a783d20e5831a08083d6096908271d92460f2905a0d843af0039ca20049cba069909e48e90de7319cda23885161a442e31dd8d8247842db36592210b5dcc60049cba73688e2200800e7288516117844217c82d6069909a427923648e90c244a8cde437856a15b9cae1a381420538df2368821a720866e0318e8a78082023eb876a0f488cd0b5dcda0049cba17c800e7289cc62388802145844273b8e020ee41a7731800e728801272e85161cc9009068c45e3d9419b068801e0694013731800e72887320b580121ba876a0eb88d273682e2731845e0039ca206696ae1ab97a21539cae151921e739419b0b580121ba876a0eb880273682e2731845e0039ca211084fe1499cae73998c2720819a17a864a1969cb273b814e0b6856a44d920e43342db2349549066dcc60039ca213f9cae117957e5e8802e188863a4799cb1061c5ea19291de72c40130eb88d20b588020b883c613d8186004871240288660b690a1004c01255341870eb83c61b186ae13d82d673682e2731845e0039ca26a8818671d806215680125ed93fe5e8877606088ba22d9cae5ef97ce5868f920ec819a1c1803e7818d6220e419b1178cfe3ac8e9613c89f203180d22a34013731845e0038012728418706183ae0f186c61ab84f60b5880273682e2731845e0039ca21109e560669cb200b803e050815a72086225e9856a1dd90ca72b922a15184f24289ce633f8d2e1c1871211b41870eb83c61b186ae13d88d20b5880273682e20039ca21108052157871211a90a248a9122219855a0619c75157c0220069cc6117800e728870633f8eae13c9cf272b87421dd97b5156c8d2200800e72884421c4846a42883ca48a9c8e44887523344187014801e00688d2731845e0039ca2110808602381a27239ce2281873e2448d4611a909e42a923a46f910e45489360618b120b19cf21ff87ee3ab8f421dd9cae13c8ce63be43c70eb88d20b5880273682e219f9cc61179a9e0039a9615696b21dd9cae1578712402909a428923648a90c2448886621a8c6a1e29c8e1d983ca0f19c7672582864f282523e78fa64109cea4918d5a46b8c0a1e3801a13b8cfa393478f0039ca21109e560669cb20508e0615d478b1d49055157dcc6117800e72880125ab455b20082e2731845e0039ca26a69aa213f852672b9ce636584e613b864a1ad801a00b803203480ce72c855e43290c248a9236428911a156870633b8eb23798de2166cbe62e6455b23488020039ca21108712219819a71d80620f2847a40e9c8d0ebdcda0b89cc6117800e7289a9a6a883ae15688d65f596ba1f187761f285265299cae5fe9ce62fb8d9613984ee19680d20339cee2e68f1e3ef97fd165cbee0e1455f731845e0039ca211084fe1499cae7398d9663084e672085ea0538569156c2d673682e273186ea12588e65ee4497731800e1cc9ca10ebc2d62009cda0b89cc6117800e728844213d83ae72c849672b87761538cde48d909a15686ea1cc800e728844211b846a3508f5e73c455b73188e65f5449713d83ae72c82d62009cc6117800e72884421519ce634b849617a84c61969cee380856e432922a428846e1c480131cf8742723801273c44970039ca27398d2e0eb9cb20b59cda0b89cc61109a9a6a884961da86fe1ba878a1e388e65ee97ae1cf874218886267239cf27209cee3d789d211c909e48e910e3d587fa0d48305125c8027369cc6117800e728844212584f23689cee380862615b97ae5e990ca1ea922a428846d125dcda73180c6720862223597ad0ebc2d673682e2731845e0039ca26a8882a1cc88d640297ba42686ea48d97d642c87763a79cae5eb88ba5ff83ae73b8fda18e8da655443af) (ReplayFast.packedGroup 6 0x46d8c0945ad1ae302501f46c8c092d8d1aa2d849ef45a89ed005d01e00557a70c983db32383d95e8cbba329cc823294b372f38c762cd4f5f3248f5d4b6cbee4b642db11582d95afc44a60a56bb1159ea15adc45a79a49bf36889bd389c45a38956b33269e195abc45a78344a711484a5128c45212849572468955258c91a2584ebb2c28eb90adcb0e0ad449f114849d13bc45613b44f311584f132fcc9232f4cbb3248cb932dcc9232d4cb33248cb113ac45613a44e711584e5138c4561384b472c08b452cecb022ce4b432c08b41280c922280495b24689595aac15e777495f246895d2a3cc962a34cc33248cc1260c91e26045a711685a5167c45a1674a8b3258a892a4cc962a44a973258a953f2cc9a3f24fd33268fd11c2c45e1c2470f117870d1c1c45e1c1561f1179de5586c33620c43ff32783fd0fccc9e0fc43f732783f50fecc9e0fe4fd73268fd5528cbda528561711598c114ec5aa14e557f2f69e15554cc9e7814403327840125dc9762e6554f0f58c0229b4e970c884932ee8c820db8e96124554b0c88785529cc9625c8b991dbc7c60c8876d528cc9231c8ada32d50a30cd83853d6cbc63b090be4288f5942fcbc631a90bd4ffc32e3dd455f324840e15750c70bd90c54f2cc8e0c683d9458d4aa0b1981144fd232458507f44f907d43dd22a43d52db3c98f71492c18274642d732782d52c8cafe2c85243317922f0b1876d488cdb2600521f25b89a5435d212435864543fcc6643f52072fb8f6947ecf1e3da51e74228e9e1e1501b00591be40651e30c68365477c0e20db51db32388be77c43af32683ad473cafe0ae8b25469c1220df519b32388b677c504f44f904d45fd24645f43733628e850d7c3722d4835d465c8ba44d5073324840e41c518b2d48b4e1e14b372c08b3511dcb0211d51532dc8b963da45a31ba85a1446cf364468cdd452c1e210f500f2eb900d44dc4ae1e1512f48490d544ac56620f4b3f2c08b3d446cf920ec910220e9e127a450630d88c66060906278e83cd42fcafe0b190bd443c2fa0ba804d440cc9e0d183b210050ff06083cd43ec9f2310479732483ad1e4c7922e5879543ccc5e0b1831a1db50c70cd8bd60e050c33068c1e20d50bf3b08b251fdcc9e1fd50bb324907142cc12279350a3792922d425c10e03e804d424cafe24a8b1d420d24643f50732f88cb939dce76415506b49191a62d850573ca8f32346503b4929037484918940cc2c63b0876d404c0e60db500f0b183652cfc2f62cf500b3658de53f6cf263da4fcf03983613ddcc9e77e4bb32ec8ac23294a1f2c08a1d3d9d13e4254f5f31c8ade32d4edb422877e3a7d2324404e974728e5748c9061393cf223c68d1938fcb6241692464694e0732683f630f8fcd358c3222288d61233c8ce4204d632ee8c820e9813e0f64d0f3e38f8a3464cdf3268f923f64cdb2c08c762cf4cd32c08b3d2cdc93a2cd4cc72c08b3504fd24e0d9413b04e801a04f4a8736b8f71295ce7639f8d19292c0e626849ff3b88eee34649d31ba882d239c6ea20d48e32fb8381233d24647048cb32783460fd48c72fb87191fccc921fc476f2eb8afe1db482b4919241208c21e0f3481f3c983461fec6ea1e647f70d19df91fccbd231b8cb91eac97227646b71ad89091e3c9aa1e2d19648f915d1ded232466476f2c983661d0d19648f905d1cfcf921cdcf1e1cbcc9a3f3471f465923e421471b0cd83811b8d1ce42446df48f9071168c33615ecf361e6455f0cb9df9156cc92395454f3c785433bc849b2f48f69125c96e26844932ee8ca511cc07211c447731d893a2ce446727f9e210f1cdaa3698b990eece223a243af3e482d73cd8fcd0a8c45636a8541069cd0e33e80ba13a40134739069003c4960049cba73685ea0039ca273185162388f7640241873528de1004dcda17a801272f800e72884420619cf21cb8d423a881a62089cb2193864a1949c8272b9cee02b877a36084c242c90b648d923a42690f21b880062a18475069c01272f818673c8ea20039ca21cb9cda17a84420b59cb20699cae19582a2720814e15e90ca48a90f61cd41a70b59cb20049cbe0619cf23a8800e728872e73685ea110877a1b790fa48390be43383ae720865e73b8e0236081a50ebc14e02b914a15e42d70049cbe0619cf23a8800e728872e73685ea110864e19286527209cae73b877a02b8d821b785a213041870039ca20b581863478d3a73a83ae16c8a490ebc2d60619cda17a801272f800e7289cb220883ae720865672b83c61de90ca48a83b90f1dcda0049cbe20885ea47743bb3338cc611090ba43d84b611986dd0ebdcda0049cbe72c88220ee9cee0039ca20b585ea110814e15e90ca431922a48e9cc642e912e3ef83ad0eec2d60618cc673685ea0049cbe0039ca21108652196865e72c9cae72088221de80ae05384c212485790b5dcda17a801272f800e728844233582a272b877a0b59cee194865e72c9c8220880ae05384c242d923a43185690b5cdf2)) (q (ReplayFast.packedGroup 6 0x451c60275a513b22e8a6940fc0860238b3929ace6625b89e629a8fc539dc1da077804d320c15a0824a5f1cb8e763f44a172b09ced262cdba44e90ad074c41224141470ec83f902cd1ca48f40670c88f123118afe2ee8c820b19de60e5813e416905e39588b67a1906a1b79e4a47283d60f38b227be8a5e02c814601982262628a16074892e451903d0eac3aa5f4433b0ce8f757e4ca7a2bc5f8f01d819d7e2c57e20b5f8730d8fd17e0c3b61c15f7f3ad87053c2c3423c25f6f07883f9739cc727db413f0b18bae0e5813d381dce632e8b6e2dc8e057dedf7a5195ce73078c1a739872d7decfde5185f772f68ae2330522f317832248b5f730e593c97dbcade32f5f6b2f180e66a646e31b891055fccc5624a97f104fc32604f97a5364c96e3645f67306872d129c09235a84a57d8df5e7d888c222b96457d8d62622c98397d7df5a22988be58a5f5b22d889e22e966d7d5c31a04f93c97d4c0961a65cef0398491364c0e673b4d8f3648d8e2e643670c883657d3c92a2c84e2720d8e2620b5f4b15f88397d1c6ba1795f1b1638d197c4c48643743070c198117c1df1227250c30b09f190c1c30652a430f1ba90c10c1d7f66069556106842a50096226088fa220840230c380220c15eff2af818246f581b7c19efe6065f075fb9f0660657ef5fb95557d0cd9613c57ef60898261cf88565fb5f3f1c086ea3c15f3b2f78fd9208c31a0e58bae0b18c5e5ea8b2646491a27a1907e20883d51c7c3da1c78b257cdd24e4765f334558015042c10a0135f2f1b188fd7cac80621a5f27365834a13a5f233058cb17c7c6fa3465f1b1ec8365477c7ea4775f1742090597c4c0821a65f0f2488c417c2d13a0055f076088ff66075f030c487997bac8c27ba5eff3f898217becc463295ef73c991fa3dc872e3f58eee3628d0d7bccb961004f8b1cb8fd647e8f723e38f8a3628d4e3465eef22d9eeb06e83e17b9cb722db87f97b8c3a67b7c8aa0f75edb1318555372cdca3758d197b5c4ca1545ed31ab88fd7b3cdd624f89c97b2c6ea7b0cf9220d5e0306f9e0229c5ebf3768f717aecc0228a5eb706f82457acc1be0f55eaf343872d746c3a67465eab0388e9539cce7a39c8d197a9cb961cb51db0e591d97a8c3960f65e9f2608b995fccb1e5fc8a2d784de120f55cb30359cb24b65e9735989552a2c9722a25e9319a9bf17a3c08e2565e7f2e58381491c96e4915e771009e7307b81f601346e703186e547ac96e47a5e6f2338ca579ac11e0df5e573c78fc9793c11e0e25e472da8b920e14dd33748d19790cabe3295e3b1d69e6e1d95e372e58389786c32e0e25e172c99e4a4718ca5784cb5e29b5e0f24989d5781c8a20e997a5780cc020f5520f2f2920d77ec0ba1555df331c9e5d77acb8e2a55caf0609cad779c3221f3900d43ac96a43a5de32498a211e3c92a315878e2c85d1b22c93c973bc31a06f836273ace564615ce72e583f5738c96e06f9ce246157ab5ea8b25738d13e2695cdb2f68cb915ec34615e5a9f2f08ebe2d1892626a9a9e2685cc73cd8fc943ac0d6275501b40690e947ac1be47a5cbf3e4872d72ed03642351cf3af91cd72ccdae2695caf31986de45c83ce3008a21728c9f63464ebb3cb86f23ae5c8f04689462735c830ec840171dc07a04c478b1e28b1d0adc33e0ad5187422918647a5a9f2d78f520db4a832d789a1280ce1a2a08a016a6c3221f3836d6a5c96e29b58c3020895960ad20204c57ff27d8c4147cc34a47c57fb2f78cb142fcc6a0b19e4242f503b0c683960f54a6b40e8a695fcd17a4674f0b0ce804d0adc6ee0ad4f03359895d33bcf0a33b8f015f9cbde33057d73008a6d5f4c33a0ad57cf2d184be1d9522b31982c6403892a48a57bf3cd872d5eecbda32c57b7354895d5ebcbc60b190be5eac7420d8554f13187a1533cc6e2f28cb1491c9e629a523f31497a148ec6ea1e452373318cd20be895d48ccb8e3dc522b1d08b21485cc7232c521325c89c9483cc6e32e4e971f18e95480c07a0208b3902fc34a02f8b9947fc94a33151f30cf804d47acc8655351d72bf9e4546fcc8278d51973c591952eccc822ec4473351847137bcd2237b444711191fd1b6c7e253345131449e75112c44a1b651bb1129e9546dcbd678a43df32383dd12cc44612c46e71159e01113c44e1b944bb11184b9130c44613044b711184b515cc44a15c456b112856915dc44a15d456f112856d24bc91224b4933244893124dc91224d446f110846d11ec44211e4a6f3218a6d2c9cafe2c94b1f2bf8b1d0f9cc8e0f943d732383d50f8cc8e0f84fc73228fc529dcc8629d4a6b3218a6929ccc8629c446b110846940ad22a40a511348a9111451d23a451509f48e909d46cd23a47c517b4849179412d2124124ea748c8ea52d8d2322d8501f48f901d45cd23e45c516b491916944ed13a47a515744e915527bd1be27b502f46f902d445d20e4454ce348d8ce13b5d2363b551af48d92013a9d2163a94ce34758ce1302d1ba30251ab) (ReplayFast.packedGroup 6 0x30a8c267d241c730a8c26071880a22f883a5b941c76a18b8a2d981c62058fe26f8874a6f983866cb92bf0d6949906cc5c26c2815a096847e12292be06c819d06dd1c228441af22c9be9063dabe06b818e4e981b5244cc2a30989114e9c47e4f493a64af93de06c8c9632493e68128af23258b862e28c9e6c6815a083820613587a14f7cc965da53d34af93d2325832622f83e24239e8640d91c206c93de5da41b306581b14f7d3e64f7a04a31289e63298b4a29b53e70a2825a6c68aa25d552bf3258c9a5dc93fa0a2819609692be5d853d33258c9e57f93b60a2819609692be57e53a732593d25bc828a065825a5bb92bf2a89b1906dc47e324977d063c1ae015847e06d818e406925a32497862159535496cfe25e4501b0e98c963268c925e297722ac91125c0901a4709e8620283dd406cc9a324978a284977a4068bb62ee979a52792573bc9ff9444cc9a324978a32597722ac8b8a2d99e064239e8641291c209180d6284977a4448bba78a949d444cc9a324978a32597722ac901b3298c4e5e74a132e89ef9063c47e30a8c26326818e20e971d063c47e30a8c262e18c922d9818e5c4883e1d397863f78f6a5e0418f086847e12284523258c2a3098b863248b8a07185f222f883a5b2970e4af96e62ac879a1e886ee135804e056818e2bc9b19244c6ea20f41c70718fe25c641c73258c2a3098c0e2d9883e1ba874a1d38cd23f8976e5bf97762ac83262e89efa23383e106dc47e0af41af0159abe11f81ae09e81b607182bf3278c925818c9a0af9611071cc963268c9206f81c65dc44773258c9e57a81be5b442cf3258c9e57c81be5c342bf3f8960d071d7663f8976d06dc5ce3268c924fe93ea0718ff24f641af015814e17d85ce6af81ae23482be0869b6e1a38dfa436905206d85690afdabe01581ae234814e17d85ce11f81c608a9aaa37e9dee15c41c7234814e17d8c2a30993ce6db9f4a37e93d606dc80a71041b33f893f506bcc92327843a173847e1238c92327828a065843630a8c262e28b660e187561d282f620f9f5206b88ee7099c0a70b9c1e70688163ea8a1265841af54c973a2159705015c5ce6af847e3258c92327a04601581ae6a081b26c1822a06d843a0a281966f09bce23b972e5ca8aa25c941b76f58b8a2d9841e0e187566f78faa4fd41b36f58c962e18b8a3278b66096815a08180c66e69bc20e187561d29bde6ef879e3ea87725bf41af015835211f848a1c48c963248c9e09e837a10e9bc2546818e06ba04e6c141af3258c9e06d81ae4ed81c64f841af3258c9e06b81b257f41b72348c9632481b604d80ba6e686020af82322bd9bcd0afc8d23268c924fe93ea1a390e24448fea1ff41b76ca8c963278b6611d81b64ed925a4f893a649593e607381ca0af82ce406868d06dcc9632782326f389ba6f2891201b81b65da551b09e9faa6c192ae6f3823281252af3248c962bc41b706f81b607092ae54696021a482be40640575d780566ca604f02d8205812cc9632493ea4f88aa24f740573248c9e10d8432234821a09e828a065825a6a09bce6c180a6015869e438902a03d898626484be6f2575f1739bd611f8c963248c9e1d584326f7828a0658faa6f397865db8aa25d760478109bba1709ac9810c5aa16d9acd80ecb822e18b8a2d99ad97c4cfaa5505b6f7c4868d6afc47e6af85b617385c26d29b666d39b5623b9b6e6da9b4e8109b5623b8dfa80e5b6f37e85fa1a490da437905246c856e2059b521d39b6e34c9015810c5ea17d85ee6be9b4680fcda25ae603b1a490da414856e2029b5980dc06211a602f3258c9e80b603317a8c9632785f21829bda6c9a02f05a80c6085602b3258c9a3279796582976a808c8c23999c45147e0227089be61479b7d809cbee3dc60238089bfa1499b79808c51614b9b8d768dbea6ee86267005cdf76885261489cdd768dda214d9c9d807c75e2cc87597c4df1215c601702ba015806c66a167601735e8602556c69655684b9804cbe21088f5d803c96e2aa8a6d802cbe210983817dbc4127db600707f91017eac0760959fa9800ce0a39249632708d5202089617fecbee0bd8cda7fe8b417adcaa67ad5e3f2c99e3e43f57f32e997f17ffc0c67e85ffb3c983363db83867fdc08235489c22575ff312b88ba76a5fef1a988fd7fad30a49f87ce4da930a49f922e4a652235b092226075fe71d982b21c35fe323486c210783057f7c61615b5fdb00680320c05fd728e8af100dc03600e90557f4c6ba23f5e172e89e15241c6c22415fcf41391d17f2c40a0fd5fc706082517f0c6c223f5fbf2b28cb17eec8b65034103040804d1b9cda21b95fb729c8bf23295fb307e81f20135faf0239fab056819d026c0920268b397e9cd023428e8d7e8c4f23cc8da23f25f9b42390364228c8e06f896e2d88bf72fd8a6d7e5ce825ac561f2f28c6e7e58eae5879f997e7c3b210c5f9b3bf8d662ce5f973348cc60ac80960bf5de73068c1e20e5cef0608aba09157d32f38475)))) (q (q (q (ReplayFast.packedGroup 6 0x6d08432065828a09e9b8a2769a7a266974a5d18aa25d042730159ac26e485ca6de9b7e23b827215883720478c923278dbb10e9b4109ccc963248c9e5cb972a6d0843a065828a09c972506bce2e06b45871a4911643943733248c9e071c4366d041af6dd8c2a30985d61a886a620e9b8206b880a5c141af6dd8c2a3098c9e20e9b82202889a57c406f0159ac216b9b7a01b81ae16181c60dc88ee6df437316f9b8e16b9b7a16185ea0dc4d2302b8d7a12e462f3d59b7d0dcdb921a490e218b8d22324837236d8fa6173cfea69143733258c9a35c8d763a19b95071c1c66dc86666e58fbe6e041c717a8c9632685ce6bf81c60dc9b95071cd8207145cf17a81623258c9e19a9b826e588da36086924389e9a12e80a202a82060a3c25669e41af16b9b7a0588c96327828e0af9b9606b9b721818d820719afe083821608680a255641c702b84ba20990da34d41af0af9b9616b9b7a325a02e6bf861206b84765b481c64f341af0af9b9616b9b7a80b9afe184854a69e822a50482be6e585ae6de861232581ae6e28a62623428f16b9b7a16f9b926e3828e80b9afe16d9b9618485ce086869643791b2294cfa637b45cf6e39b9635d9b7a1849b9237d94123488c9632482326e29b7e23b869243890de18b91b236e8e362618a062ba45b73258c9a173428f16b8c96327828e6bf820e121c25a6d0428f6dc9b8e6de8602805855611d406f0159ac216b9b7a16f9b920588c96326806e0a4828e80b9afe1219b8e16d9b96173ce223688e9916dcc963268c9e37d861235d963e6258e6a06f91ae44c448780b9afe16b9b7a3258c9a15282be69e9b9608a86125069896071ca62071428f6de9b7215582be6e58df6181828d0afcc963268e223628e990a4cc963268c9232796125e297725b781ce6bf820e06582625d882732a89b8901bc0566b085ae6de85be15f806e3268c9e5849b8223681cb7f4967d01bc5ea6de9b926b081623258c9a01b996e5c782726e58df60a39b721989afe06f8a626d081ca511428f3258c9e0a342733258c9a65b866a1999afe06f9b42511827a154406f17a9b926b08c962e18c9a2e2806e09c9b9619a86666e09afe6dc88a223680ae12c8826436868e06f87a264a427317a81623258c9e37d82726dc828f3608e6a48291ae7a690da12e869602880ae08682066bf42733258c9a19884c66e09afe228992a6d081be298943a072c28a6e2406f17a9b926b08c96326977201b9b9637d81ca6dc86626bf81be29893fa071db8a06bc28a6d0406f2e18c9a2e286660a39b81015cb863268b8a327847e6af805616e85b6810806e20081c6584827206b9af21999ade0a3c8a21e8970106bc80209c85ea3268c965dc8c9e5849aee37d81ca6b186626b79ab620181be2989ad24fe9ae60a481ad072cc9a325977232796123608e6a48291ae7a690da12e84b61a581ca44442733268c965dc8c9e58496de0739ab605aa02e5ab9ac61819af1071c47e01585b601b925a2e08b863268c922e28c9e2d9978a58188b26b6418f05a96ad01bc05616d9abe11f8c962e08c9a3248c9e2d9806e5e297665819712163857e5b58e660739af26ad8e9a0838d8a09982726ba9a6a2769ae6266974901bc05616d85ba6af847e01b857e0af8c963088c9a3278c0e49697725b781ce6ad820e09c9ae62938aa25d8406f01b818e06b8c9a5c78c9e57c8b862e29ade22f879a5b941b322f96e5063cc9632782924f582ce6ad816a813406f325970e3088c0e6b98a4e12140576af847e30a8c2632780566b281b2035806e0ae874a0de883e6b4818e20595f2522831a2ee836241786de54b81230e58c520f3406f01581b26b29abe11f8b822e18c922e28c9e2d98122234806e10c821a1b082666b39ab605385f61a390da414856a2029ad901bc47e6af805606c8c0e04888d26ae87123258c22324835210781c66b9806e2bc8af626e8a5101bdad63258c922bc8af62818a3226189c66b89aea01b8d2a24b914e4458f561ff41c74fb8c96324977e2ac9769048cc963248c9e10d843a04882920a39ad66b99ace23b972e5ca8aaa5c841b30159aca11f8c2a30981b2071874a20f9ad22059719071dad669a8b8a2d99aba0e192bd06cc1b23e89af506cda6a6b28c2a3098b8a2d9874e1d583866b5883e6b49aba0d6881652241af6bb9a6a2e28b661d2874e6ae9af60e181b26b5418f6b28c2a3098c9220f90b66b440576af847e30a8c2632485ce170805606381ae40681c620f9be242dc8165c4501b3278c925818c965d9827a4fa81be6c2815a81341af17385c20639bfe0159abe11f8c9632781ae406874e0719c0609e8faa58393f606f976d406cc9630a8c2620f9be220582ce5c393d60a281966fd84872a89709071da866ff8b8a2d9874a1d39b2e7019be60e181b33ea92bd06bc5ce170818e6ff80566af847e3258c9e6c2825a056820e08185ea02880b60319b9e06c82be4e9901a071876a12c90b612181ae46e501b326901a5c753a7) (ReplayFast.packedGroup 6 0x7d1965d0b3cc9a32782ce12d88ae2208dba134df4658b44b732682ce327963e584887a0b8df4659f42cf22c887e22a81cb5b79f4662041b33268c9e7d681b27d7963e228986506cc5ae1929ac61dd9ad5021c0f201b87126b385be6ff8d3a11b909a4298826445808606c9b9e07287766f941cb17a84b612c8d8202b9c0219a9b0906cc71216f9bfe34e846e4268826429911602185ea42b8b2e46b816211684423258c9a32786661989c026c282e206c84c60b381ca1349686229964d134cc9632688b22289929072cc9a2988a666fd81ca22c88a206f9b4e0a29439072da663268c9e134965a21d81c9134c812201880e37d8c7e32788a63f08e624ad8ce238d8e323188faa3a991a90b3c71234e846e42b8b2e42a902e3268c9e0b38fbe59b42cf3269b4e0b384d206f942a22f9445134cc96326996e22f98f90b3cdf634e8c96324821a09e828a6a19bf601680a603d8a6238d8ab665941b332581b213482ce5c393d62989b4e15ac28a6fd44d31da87123258c9a2019be21bb9be623587ee0d484d222c97724b381be01381924fe44d33248c9e57d92b223e804e064843106ccdf632784ee06c8d7239a88a622c95ed0b8dbfe37d803213584ca06c88066f8870e3ab901670141b33268c9e57c81b25c74087058845a32685a65ab8cfa3418d0a70082e26e7a02e6c2863a36e808600c84d21c390e66f8880661940871c48b862e284f21da879a6f986ee23587ee01380760219a860d69b2d0b8cc963278d8218c84ba02880ae0859b0903cc06e01587123258c9a03c9ace1759bba20282e2426882641490067008e9217a856e15a8cd6002814e12e9b0a19b9b9d0b8c4422e08b862e28b6611c846a3879bee01a9c0628f808a6cb40f301b871203c899a19d909a42b88264148b2e34890060b88a526f442e337b8dba1519bc20b89b9937bc63218e9b9a5859b0536ecc9a32796ca5b788b257a4d234019aca1729bd519dc44211c846a11b805a01a8d2e3508d3a19d88ea1729ae269a9aba19e9af5266cc9a32786a21a98586202898f5c195f2226971d23adaaa6cf9c6e713867b2cc8961161daca1729bd6121cd3a37d846e097d0ae2cb81af3e98e3103cc06e01587123258c9a06b848603c9bd234b846e42688263a4865e6c185ea1968d226e640f309781aa6028622071865a03c85ca6b140f303c8dfa6ec425f3258c9e161867a1789b22097865e083467b3258c9a1729ab61978e9119ddc5e1729ae9161ce2e37e81c617a865a19780f1121cc963279af26f69c621728d2e2029c6a11b8dfa426905215b85ea1889b2609fc25e08341af01b871206b9af26f685ca2029c6a37e8d3a11b909a414856e7f786226ed96166c941af1c48c963268d8a0a18e923a185ea196865e37c80f26f59b9a6c18d3a02b846e426882612c87766f040f303c9b226c08d3a2029fde442846d03cc14e60285726ec90ca34e9ec611b406f0158c2a3099ac201b9b7603c81ae09f9b961219b7a1a886aa197883a6e09afe20282ce4f544870a1867e17543733268c920a3d9c66708fe266b42873628c963268e0a3a1427f06b9b7630a8c266e0827e6de86a220e880a5c5427f3968c96327867e19e867605680c6121820506bdb7609f9b7a0719b966e085fa3808fbe23a81ad09fc28e3258c9a09f85863a49b9509fcb8a2d9828609f838a0dc45876dd8c96327820e2639afe444862a24487fe2029b810a3db763258c9a32788d20a386c21ae820e3a49afe6e5829318a84764f3428f6dd8c963248c9e6de85d60719b9638085fa0a3820e6bf814e6db82327f59b890a3c5fa3808c96327821a0629b6e1a3800a05390e26bf9e9a08580c66dc827336084b906bcc963268c9206b821a0659b6e6289896622814e2a89afe0989b89071cc963268e9106bcc96327820e6bf85f618b40f303c80560719ac103cc1ae01b80566b08c9232780f236e829217a83526e3871223486a66de85866df40f30159ac201b81ae0a485ea0d49b761aa9b7a03c901a09c40f30868dfa1a590e2436902a4148572000800a05380f20a39afd0a4c29226386be0478561263db763258c9e0839afe18b86226e0462f3258c9a327963e62581be50641af0159b8e01b9b766b087123258c9e06b81c60d4899a2349b7e263820e6bf862e6de85f6161498f2e28b66065841e1b090b20e283826de811e09582820bd9afe6e29e8e17d9b8626396cd266db8e6dd8b823248c9e2d99b4210e828609e828a0969b7a69e85626e289da6bf85f626696cd071cc923278dee071511330a8c266e0883a439cc9a3279f6137bdb423248c9e37b84321ae827a158462f6e38b862d986ba3dc862e5e347ff3258c9e58a985606f940d06bc05601b9ac206b9b9209c8c2630a9f4a1728c9232787fe7b68556158845613380766d0827a10c837a1d9875a3568eae1c3803e012819e42dce4234647ff2349b7a17a9b8e1c49b7e37b8352161cf5616187fd406c41e6d04def6e38c962e08c923278b66)) (q (ReplayFast.packedGroup 6 0x818216086866e050868d01cc0720659b25023cc963269bda0a19bd21449b9a799866e6f19b06236822a1a340873258c9e17a808e056821608380c60969b4617b9b4901ac006002867e01b80561c48c96327806a17585d202185ea023815a02982166a080c617b9a7d023c5ea3258c9a0239e6603d9b0617b9b0103dc5f61809b99023dbda17d9b25021c08e6f69aae02180a66c9980a6ed807603d9c6234b846e4269052065cb2a054c80a71140f702e854a04d89c671682324fb40a73258c9e03d408f3258c9e0a1808e6f49aa602980f66c740a70a1980a01c9bad023cd2e11b909e437808e1a488da6a4408f3258c9e029808e03dc15a054408f34b846e42790de0238691029cc963248a3a0a08af1023cd2e11b909e437808e1a540733828c963268da23a1406b001800a01b871201a85be6bc9a6a0a19aea34b846e426882601c808b0229ac619985b5022cc963278d7a12e80a202b9ab605a866a08540733258c9a32785ea7999ac61809ab605a808901ac006002867e01b80561c485e6058806a42790de01c85ea03d9aae0299b260508c96327869e06e81c25a0414323b9c2903dc5ea07140a73258c9e022c0b6085408709e9b6901cc692236805323b9c15001c06e00280861c482e200185be014807209f808901ac44211c846a11b8e1e01a8d2e34e81b1023c8ee70782326c3408b01b800a02187120b8800616f805201c86920028c9232788d223b843a6d540731c485ea181861201c84866c840733258c9e083a02e0959a7d014c5be1c482e23258c9e01485ea181861201c808a083821a1a7408b016846a42b8b2e06b9b2101cc07223b9b0d01ccc96327820e096a02e6d140531c482e201486921a5823e2369c35014c712016846a42a90ee16f82e2014898601c827e4ab4073281819628d805a3248c9e01c843a234869101cdb666d78d3a24b40533258c9203d81962bd40071c4806e00280860b8867e01585d6001909a42a882641491ae43b902e014808a351807202380a605089920988a3a03d42636f3900670d414312c8c96327892e28180f61a5821a08a823e6c6815a08180a203182726ea40f73258c922b940a70358c962e08c922d989862738a3a2bc821a0a2826203d80a66be408f02280723518e2e0b8808e12d892e12c8c96324869608684d20508aae2b09a1d134cc963248a3a2ba41433258c9e05044b712c8c963248c9e28186960868aea12d81436f39aa238096be15c9b1a050a04d12dcc963248abe2a98aba6744153095a04d023c08a261893224b8afe31584b20238e025af856e15c81560548c7e1a584b628a916e45f916a3e18e6e39a8d7e29b44b73258c922af8aa6687408f1a488ee6f0405300187120238a3e357895e26184b601440071c4846a001846d014c4b2357808e28f895e0148e02426905215c8142067827f0868695014dbd209f805112dcd2e35d898a11b44b33258c9e17a85fa18186126e69b06031815a085427f26d9bce08f8695022dbca4019c31014da822709bd1001cd4234b8d463338cca34787120148002001805a01a827e17e857243290f60229b3671487527048816113408b28f895e12c808a7199ff66ac44b369c89c26ce42e311090e24369ec6414847211a846e000805a01a8d1e3328d2e3508d3a06c85be09f85fa15c427f6f29b2a6f78a3e2cc9f5106cc8ea7174087002806e1c481b209f846a42790de23d869217a808509fcd426bd8d2e6ba8d466b8805a01a9a6a19e9ab9021cc963278692021869d06cc7123258c9e11b909e43788f61a4869e17a8087184821a0839ab5002cb822e18b8a2d9808606c800a16b9ad9053c0ae18d8271002c71201b81b219d909a414808609f800a6f1814e6029b161979c45053c5ea0b8814e15c8dfa80e85ca710400b17a86764269052209858638096be15c800a09c82e36c586566e9427f1c4806e06c867642690520218c963279ade6f181c671196be09f9b150b3ce926da41af34e8df606b41b30219be903cc802447408701b80561c48c2a3098c9a3248c9e021880220e883615f86ea03c9ace16f9bfe34e846e429911644981b20b3984e589889a60f886a3ea9be623e9c061fb87520d49b2e10c835a09e9a850b3cc9632682ce22f98966d39be61dd9b9e80b85b66c29c0218b8a6215a42cf1c48c9a327963e223911d06cc1b26f987766e7a02e16d9b0a18e9c0106ccc963268c9e06c95ee593965a3999c020af81cb16d855506ccc963268c9e230992a0739b0a6d3825a08340f332685b216b80f206c81ca23088925c09f4664641cb06c8c9a32795ee5969f46225964906ccc9a32788ba22d88860b8961103ccc9a32780f206c963e57a888e13441b322f888a07240f33268c9e5b1984e5899f46226983d021c06e015871203c808616c85ae19d909a20981b20b385ea192864e6b19ab602b84b10b3cc9a0b384b620198665c788927d19959201c4b60b3889a23098527d18db912dc2ce3268c9e59b962a57c8896) (ReplayFast.packedGroup 6 0x23480061c48c2a309805620088361ba80a603c83ca6cc874a1d49b82712896680d414f7f0843103cc0863098c2a01588361ba80a620e880201488d2001871221991227b1a0366e085ba1d39c427c49c49029cc9e03c80a657a88be5b140f33268c9e58480f25b740fb029961203cc8b65c040a723088ba57b408b0e38fc5015c08602980523258c9e015808a7f0820e4f384766c5408b0298c963268c9e0229b1603e80f257f96124ed8e661b09c466fa85b61809ba503ecc9606e81ce7f093e1022cc96327820e05a86c25ab808a71140f33258c9e07081ba57f405702180523258c9a32780561b0820e3a480f236e80f66c1863a6f640f718986226c940f33278c960839bc66c5829271140570218052234800605d8c9632785d217780f603e9bc601580f208684760839b15015cc9632685fa17b805671140fb3258c9a36e85f217f860e6e69e666f640f73258c9a6fa9bba36e86167689e666e740f31a390da4148b862d99bc6705814a6db844a38088167119c0e0a1874a1d39c3a6cc8f6e7128f520f2953d02acc0e2d9874a1d38cd101ccb862e28071021dfee01440731e686ee1bc84dd014c07202180aa1a8808e01440ab0218c2a30980aa7d2816102ac08601486aa09640530148071021c0860658071023c8da2359be5021c072021808e1af80fa071408f30a8c2620e8162096823e6d6408701c8c9a02180fa1af80f63fc9795021c5b203c80063258c9a6d082ce1c4a03642b8b2e06b9b6501cc0f200187123258c9a32780aa02180721af80fa0838e926d09afa6daa03642690ae20990522cb814e5af9b466d2854616c9b622949b6501cc08602a81b203c800605d8c9632785e6174807208d81a2023803a010821607242376d382361ba9b5a02285fe1829b6a6d186e66be42375ad9b5a1829af901cc00605d80f217485e602180aa06c87124b881a201c858a0509b59068ce161178c9232780fa10d811e15485623528d9634686f21be81a216941cb0228235023c286072408b022860e023408b0229be908ddb26711860a700408702a81b203c800605d87123248c9e17a86a2174857e160807203e84361178b8a2d9811e0e185520ac82ee13184ca1c38d1201340733258c9e6d09b4e80d909e437868e086823601ca04e021425b03e9b5906cc1b202a81b203c800605d8c9a324825a03e86be17985d2385845a09a826e66e99b609c8fde66c42733258c926668c9a66e933a1d789fe37185561338da2808987509bc1b2326826e67381b23268c9609b99a2001817603c825a03e86be174845a1798e1631382723fd99c909cd34e1d6875e0ae8ebe3bc89fe66a8dc678585622aa8126662426f3f881b2670426b06c8c9a3248c9e59f826359c8fe259e425b06c871200180f26d0a03642991260988c2a3098c92096885609a8fe220d994d09acc2a3098c9a20d9959098db521c49f2a6d6425b3268c9256c95a23f8887106ccc2a30981c603e81b220d823e0148c9e096889a2238882591425b3268c9e096990e21f9659096cc9a3278876222966d014c0526fa423f3258c9a1af829609b86aa0588e927119c366c58a625da41b32e18b8a1e6419723c88f66f940fb3248c9e10e40f306c819611f8452001817630a8c2603e883e1d286f603c81c723c9b5503ccc2a3088c922e28c9e2d9843610e83520e1821a099817207180f103ec1b2065847e12284523248c9e16a858a08f874a1bd825610d843a03e8352086804e03c92c23f892c903ecc922e28c9e2d9843610e80fa0e142576d388da6d6423f30a8c2620d423313a803a34641b30658c2a30981b21d3883506cc47e324972e2d98c9a5cf8b8606c419711f819602a41b33fa8f6a5cd419711f81b2065422309990961608171071cc923fc8fe65e141b32118c9a32495363fc9545065c47e3268c925c48ff25c741633268c9e2638c9a327816257d88b25cf41633268c9e21f888258441433268c9e614962e22c988103dcc9a32497863f9978903ccc9a2e28b664fe949e4b390960e140ab3268c925ce973e3f8972d029cc963268e9280a8db9028c66280b408f17a863a18c9b0a80b9b9d022c5ea18486066c5a02e6e940873248c9e086843a69d40733248c9e086822210e9af901bc8aa22b967d01acda213a405b3258c9e09a820d015de666e9400b3268c9e225889221e966d001c06e01587123258c9a002867e001806a016846a426909e2099052437807202185e66bc82866ba808a17a8e91021c05601b800a001806a1c4805a11a909a209905242790de01c90a64498c9632785be0588d3617a8086086868a08a820e6c89b2603c96ad021c00a01a871201b805a11a909e4378d3617a8c963268e92002800601a871201b805a11a909e43781421a7407319f844217585d2021808e01c80a60a180a21a5822a6c785126c040a31a5821a08f8c9e325815a08180a23828c9a3248e8635c84ba6ea8a3a7e440a76ed80aa12e8cd6054856d01ccc96327807205680c6))) (q (q (ReplayFast.packedGroup 6 0x8840576e99a9236580ba13b405337e8571002c052002805619f800613d823618385fe17c805a6e89bb66e6852e0af9bad016c60e03da031014c05262a400b015867e23f8292016848e114805600184f62e18b8a06c879a00286f2705852e14a9c3a6a481a6068405b015867e0298005015c05601c800613d8b862e281b201b87a20029c166e085261489c3a0589a91015c07201480061c48c2a309815201b814a002880220e85b216b88de050886a09c91227b180566df9c266b58d3a0188479015c0566bf805a0289a7a1429b71015c4f613f852614880566c0805a69f414b13d9c166e084fe1498522072406f05480720148c2a30985aa17085c620e800a7059bc623c8b862d98b822e29ada0529c4237e871201b9c0e205886a36f857501bcb862d98b822e29ada1d2806e6cc415301c80520018c2a30980a66f99bea09aa042235800a20d874a6cb806f0f295ad002cc9a327800a06b806e05040f736884e502bc8be612407323f80ae115823e014800613d87123258c2a3088c9a1b08e92097825a03d9c2a6e5848a170807205c9c6214d9aae02e84e213a812e340804e0b982b501cc00613d8d9613a803a00b801a1398c963268e921158c26308848e1718e2a01c40f708f80ae096871200180520978c963268e921b0815217082866c19ab6380827e03d9b150a1c712001805208f80ae1b0825e0a1863a18a9bc5054db760e38151096c71200180520978c963268e921b084f611881520b382e211085261489bd2015862a244825a70e44436f0838f18a82850b8c0063258c9a3a482ce13d8d9613984ea24480ba0b885226f0862a0969c150b8da8218a825a6a442cf13d82ce70a425f3258c9a3a486c213d85aa16c85ae054825e70a9b960b3c5261489c620589aad097c25e6e0863a62a425f3258c920979c266b58df634e806211e90ae2cb8e3a2818a1a2bc9c1d097c4f63258c92149852209780ba13a8d966ba9c5e0188df634e847a42b8b2e38e8a062868af2715425f3258c9269a9aaa0188df634e847a42b8b2e38e8a062868af26a8415313d9b0e6bf85261489b1e0589a6d02bc23e00187123258c9a02b86c23a4825e05485aa0a19b0e0b39b01054c7120018c963268e9209786c201481520a19b0e6c18e0209f9b0213f9ab61709afd09fc8d20528572433912621a880a6c541532349b266ed9bda09f85c671a8dfa11190ce449815221a425f09782e26c99bb61869bd90b8c2e218d861e6c142e36c0862a6e6425f16a85b216b827e0b89b726ec9ac634e8df6018825e11e42e318d9b0e0b3c4fe6bf427f6ed9c2a13f9b9502bc23e0019b0a6f99b9e1439bfa02b86361869c020af9bb902bcc9632680ae3a49c0102bc23e6c29b9e02b9be600180a60148d8209f96be81182ce6cb83ca55b42cf6e79be62e18b8a1d29be21e78772612427f4329e9a13087766fa423f0018c9632781aa08386c208f9b9e6f9850a09f4053014826d0a4cb862e287a10a0c0c6138405301488fd08fc4f63258c9e08f9b0a08396ba3659bfa6f9853609fda860999b4d08fc4f608f827e6c78d9613a80ba6c3852a69b427f14b9b0d08fc4f63258c9e08396ba365823e0999b6214b9b5508fc27e08f9aa509fc53214a9c2109adbea30a8c266ee883a20281af06b800b002826906bcc9a327814259788c265641433268c9e620814206c827d014c0523258c9a3278e9206b826e1b0820e6c98fa66c885b26c186266c5426f3268c9209b83723ff9a4909bcfe60dc41af3268c920a098ad014cc92014826e06b86c20a0862d0a1cc96327941258d81be62342833f8989d06bc26e32681ae3f998ad09bc26e0148c9632682866f1862a1869c466e99e660a0428716c82833e99c4109bc0523258c9a09b863a1888e926f685b23e99c6909ccc9e09c889622b88c222e965e06c964909ccc9a327827259f800a22181b259642733258c9a22481ce668426f0148c9a327827206c826e09f963e613888a620427f09f962e223962509fc89a22f983d09bcc961b0862e09b88be61081be502426f1b0862e3248c9e09b42733248c9e09a81421b087fe18b88b209bcfe258c426b3268c9e09a9866226962909acc9a327887e220963d096cc9e1b087fe18b88b258d4053014825a30a8c2620e826a02388fe050426b001826a3e89c4909ac0a62e18b8a1d3879a08d425b096860a17d9bc5096dbea1889bb908fc52e14c9a8d08dc4f66fa9c16141852a14b81cb0159ba5071cc923278435014c00601480a506bcc9a32481ad06ccc2a30988e506bd8763f89881068cd9608c40a714781ae0689be613f852202941af14784f66de9b7e141852a6dc816269e41a313d84fa145851a6e881626a340a713d851e6e781626a1408702e84e9015c4e61388d9602e9aa5014c00616e85aa0298052015808613d852a14b81a202e84ea3658fa671741a33e99aa9058c0ba03ccd9613a40a70158506021cfa670940573e99bfd014cfa66ec40070149fd20218052) (ReplayFast.packedGroup 3 0x718196001806202384f6028805a705850614a8055016c00a0018b862e2806e11786ee70587a2145852a1359b826a480aa1d3874a01689624cd9c4a6cc8b1a70c406f0028b863268c922e28b661e7845613580a60e182e601b40a70028b8a2e1879e135845630a8c9a324837a0ad806f01b8059028c0626fa408f6fa9c1614b9c3901cc7c604f406f4d393463f89339018c00a30a8c267d2808e3248c9e01882620188c9222c99563f8994d016c00a30a8c223248b8a3278b6610d843a01683860bb804e16081da0628171016cc2a3088059018cc9a56c995a21599cd016c27a)) (ReplayFast.packedGroup 0 0x1c8fe00182560dc4007))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,29978091693),(2,29978090669),(3,14317174956040),(4,219929),(5,7316170302288301060),(8,28501422229),(13,17556679805063),(20,20493045880330),(23,199475),(25,572330432022095276554777),(26,16447352950406),(28,1533409089457764889),(33,15828877659785),(34,10106658568592446),(38,15147331832453),(43,3284751353502260255),(44,28875220335129),(47,4439367835577029255),(60,16035036089990),(61,16448428265639),(62,4582072343223623208),(64,1792384318899919327876),(66,1857398530029719720580),(72,9999031630833676),(78,13766483845257),(79,1533409160056289817),(81,25140739726),(83,7894585468861592),(89,8811378329066123),(97,17074301029544),(99,16448965138063),(102,27425579149),(108,29979668149),(109,55323175504),(116,25950240401),(131,14179607584911),(132,5174290599591316502),(140,2236279510267093667490),(155,58556541),(160,12530342776463),(163,34150121536),(167,6838640511356036),(168,26757124263),(173,12599998097555),(181,34291150495),(182,16036111404687),(183,16245767637132),(193,14591656800320),(195,29711232693),(206,25140739731),(215,19248976242696),(217,9857679029449236),(220,58556480),(223,21515020424),(234,23932512403),(235,66942647),(238,17486885510315),(241,8142874722520726),(245,19657937923086),(246,19662099985430),(247,19662099985422),(248,19662099983374),(249,10066995192540174),(252,11016497343630),(253,21516596374),(254,21516596366),(255,21516594318),(256,21381065870),(275,10774259677816338),(281,15489718099083),(286,20079522630148),(292,1750639122732821512),(293,5911824444034418696),(294,33484826837),(295,15691170269828),(296,15692244011652),(297,16860476164757),(303,27432946341),(311,1144975072032303952237700),(312,12530342776454),(313,15829952975015),(314,15828877659782),(315,15829951401606),(316,15829952974470),(334,23801450149),(336,33484810933),(339,34290903733),(342,30254932128),(343,30248091289),(349,20492646372874),(350,34273584287),(357,17131724417160),(358,4494255868357217430),(359,16103756617354),(360,17548613347993),(371,30098126969),(422,15696548432516),(429,25949978769),(434,65399016),(435,33603544211),(438,6767926818665001),(439,213789),(440,159519),(449,16654588274322),(450,16655125145234),(451,16655125669522),(454,14868010840724),(455,548644650502274721262612),(459,66974966),(461,66974969),(463,66974395),(464,174873),(475,2092913037880341012),(478,215893),(482,11583642247670340),(483,960818955081270700040),(484,48063654),(485,34284598967),(490,8177645703238280),(508,33479305888),(509,25146769567),(510,16930138057366),(518,17074569463976),(519,17136296487583),(520,4087232486191633),(522,211839),(523,49112234),(524,17132664728712),(539,4439367629423348886),(561,17135753573012),(562,24603868826),(563,181023),(568,17132664728724),(577,25949454481),(588,11406619797654020),(589,11406619798702596),(597,15696548434117),(598,14595962014340),(599,15695473642116),(605,4439684908055106198),(608,15833181032070),(619,8425237270579340),(623,32132126375),(628,25146780330),(631,8847113526539938),(635,7299566310121047050),(639,4494221511301360290),(640,1130697148568463250890378),(644,47270111824),(645,1750638641696484369),(647,16797808044692),(658,3026854114932902867473),(661,4602202692570930850),(663,8989225404423842),(666,600867923232154303364143),(667,11757088458443790),(668,11759150178276366),(669,11759150178274318),(672,5911824443227778568),(673,33484812393),(674,16383207118025),(675,14321487285390),(676,16383207115918),(677,16383071587470),(709,16455287541928),(711,11970670340647492),(712,11969020535539732),(713,11970670340647444),(717,32805067465),(718,15147331848340),(719,8600134121515673),(720,16796599290004),(721,16797136160916),(728,7588219999861902358),(748,24202299085329),(765,11757294752402446),(770,7786519121491432474),(800,7259957204163206),(809,24202299093072),(812,30256771280),(813,15491466895520),(814,30256771232),(815,30256767136),(816,30255718560),(817,16797136956100),(820,16797136956052),(822,16796599294612),(823,34290130107),(824,7011619336587609122),(827,33350330548),(835,8989294401258658),(856,1749476389053805076),(859,26488164517),(867,8213862748890262),(868,813100675710062962705),(882,4367733621030212258),(884,2300987370801761702562),(890,33347178664),(897,34284585119),(902,8425243860378778),(905,6591733046523018),(911,5066204208534424598),(915,8777913827689634),(916,62232748),(917,215833),(924,4602202692574348450),(925,3500961728144154244),(932,34154060974),(933,1750639122602799624),(935,215863),(942,17212682104501),(949,7009925527627107332),(950,5174288396266005526),(960,16863704746628),(962,6836922120737924),(982,1155105405740649560601),(983,15490927116433),(985,221983),(989,25140739734),(994,8989159106643106),(1009,13449173917031486),(1010,34291182830),(1011,5047132827281795089),(1012,66974958),(1013,66972910),(1014,33484288183),(1026,16042292236455),(1027,9857472864203286),(1028,5047132831443332113),(1031,7516303143849202714),(1032,12815647311435819),(1033,4439367835572841607),(1036,1155104489637405798934),(1037,217935),(1038,19657938711054),(1039,15147331820165),(1042,217873),(1043,221969),(1044,199467),(1045,8989020060222626),(1048,416278973473437990789640),(1050,7444104811786046486),(1052,30256742041),(1055,221981),(1056,211767),(1060,6128983214411520585),(1064,14868009003144),(1069,2236333553466789681826),(1070,30256742553),(1071,2256062967762661900),(1072,5047131594091147798),(1073,14661857919129),(1077,7659993914521963534),(1082,8177644760763913),(1084,4087235842161177),(1086,4511425704499190426),(1087,9997656972077073),(1088,25146769038),(1091,3843905110712587398),(1094,8984890031817887),(1098,17205014639659),(1099,217903),(1101,2861373215735853896214),(1102,600867923232154303360559),(1103,215881),(1105,4293278460916555279),(1106,4041992713124262031),(1108,65398935),(1109,208709),(1112,14591654378005),(1113,217929),(1114,7444245549811274778),(1116,213837),(1118,217933),(1119,211791),(1121,7568867561991580686),(1122,10913279717174822),(1125,5588935808879710742),(1126,19661164658202),(1129,13834129844369),(1130,7570346339377648666),(1133,14661582138504),(1135,1750498381620848652),(1139,11979542804607061),(1141,1588262417285523468),(1142,19670830431773),(1143,5048294944501148689),(1144,9857679023157780),(1145,5174288396265999382),(1146,3085761198471618767889),(1148,6838365632402564),(1150,34290919640),(1151,8600753134480077),(1152,15147331818117),(1153,33484826777),(1155,59091616),(1156,8177645703238340),(1157,30255718605),(1159,5912387943879447048),(1160,17069318951017),(1161,17486886589102),(1162,813190677337222689302),(1163,4087235848452633),(1164,33481142471),(1165,2254617815286635663541),(1166,25146780326),(1167,24202295917081),(1168,4087235841634838),(1169,11759150178277961),(1170,3752634020990827025),(1171,147225),(1173,17139786148505),(1204,50387520),(1206,33481125529),(1266,19662099985433),(1279,25140739737),(1313,6415121025106489),(1320,30252831392),(1321,8670227180917398),(1331,59091664),(1362,5588619561984085017),(1363,16929599083158),(1364,41756302),(1375,59087561),(1414,17135753573000),(1415,4475501975794968216),(1450,14039616135309),(1452,66968763),(1454,15828877659791),(1512,24202299088921),(1513,19662106279450),(1514,1071571583007286896648),(1515,2256062967762398216),(1517,16039071025796),(1518,30256767177),(1519,66974903),(1523,4403268462854630036),(1524,28642218644),(1525,11757088457373198),(1526,4277449768890374298),(1529,33479303328),(1531,65362046),(1532,2093475991198667276),(1534,33479309520),(1535,4511883240118262426),(1542,114860),(1546,2033040466221687968390),(1584,14595962014345),(1701,11757088458445326),(1702,9859951067148808),(1703,406722372232463794016123892232),(1788,16454879108267),(1821,7047339814490758),(1824,25140472974),(1827,3898618669983945349),(1832,4367592540483716258),(1835,7514824228755220497),(1836,1551236128045983034544710),(1838,171807),(1839,66972859),(1841,34291178679),(1846,30256763552),(1847,8174062588686889),(1848,491939214894153164399112),(1849,30252810385),(1850,5064866169173584910),(1851,4902630611648519176),(1862,19670831480345),(1911,14038809516682),(1912,5987717959399019532),(1913,58029738),(1914,17005708940430),(1916,33479301792),(1917,19662508932637),(1918,8174891678372487),(1919,17075374771400),(1920,3085762254072306215953),(1921,38401764895),(1922,10103969626205192),(1923,8177644761321541),(1924,3085761198471752987662),(1926,14864923570824),(1927,7930735816445070),(1928,15489718391438),(1929,27836912270),(1931,30253355662),(1932,5984022775561750540),(1933,17002743804552),(1934,8741764417800340),(1935,548644650503305244977169),(1936,12391577135651345),(1937,26749511816),(1938,213845),(1939,7611459477777553),(1940,13833189533832),(1941,34291184366),(1942,15489719176334),(1943,33479309472),(1944,16935246204054),(1946,11635106588817),(1947,19735533105232),(1948,3500961729889246852),(1949,1792492405704369972356),(1950,34141698681),(1951,17002743804564),(1952,17073763356869),(1953,211743),(1954,147217),(1956,16454879106703),(1957,16864779538629),(1959,1163827537165161588665478),(1960,19662099986966),(1961,66974871),(1962,1750639122602799633),(1963,8988950803874978),(1964,10068163423644689),(1965,4902701255539038216),(1966,5984586550283089420),(1967,17144223994537),(1968,34274632858),(1969,203557),(1970,17548613347994),(1971,4132911404261149865),(1972,50683561),(1973,6204498121920647),(1975,10066791182906382),(1976,19661701529102),(1977,29174361781),(1978,10071464107322385),(1979,10066516304997393),(1980,33193538702),(1981,4602447398061304482),(1983,1750498175462418449),(1984,33065624599),(1985,1097695851433646593772681),(1986,6505522369361611780),(1987,8811378329093786),(1989,159513),(1990,2236207379969595496098),(1991,2162420403674759390882),(1992,30255718603),(1993,8210557758951063),(1995,50680465),(1996,5857004023020260356),(1997,19327233048093),(1998,33484292791),(1999,8635867705732787),(2000,16036111404678),(2001,8316797936027788),(2002,17205013863066),(2003,6128138514198729236),(2005,1587452352362197524),(2009,66972893),(2010,9859949053882897),(2011,13286388872337),(2012,19662099986969),(2013,30251761809),(2014,34129113616),(2015,17273063564946),(2016,8527493062551195),(2017,66968779),(2018,25145466541),(2019,14038137640073),(2021,34279880367),(2022,1356409126571194286091281),(2023,7894171539812496),(2024,8989219225161350),(2025,32132138670),(2026,27417975433),(2027,14045251968653),(2028,3735817413582200452),(2029,3252647643033599254030),(2030,1718686775082345053712),(2031,15491466895053),(2032,50682513),(2033,4902736442195976712),(2034,13284240077462),(2035,181009),(2036,50682537),(2038,28494080647),(2040,14594479571601),(2041,4404040660656940708),(2042,7472511648330356),(2043,50683565),(2044,5849340670926377),(2045,31326309001),(2047,8989219225161359),(2048,32140282060),(2049,14250078461599),(2050,15487826472084),(2051,11758256689549838),(2052,30252806801),(2054,8425168417136266),(2055,14663736976548),(2057,33484820633),(2063,16447352950415)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27061,get4 s27061 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27061 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d9cdce3708d0d2d2d17e7a18b652aad08e2aa90362d28a7536fceea2f491fd130c4161304b1f2e88b1d12ecba612e4dbb3179e3d019c7ce0194d9f2ab9f9929aca9e29a4d833c5913935fcaae47a4d7b2eb922935ccbae5ea4d4777a8fd52daceae3c14a732da923106dcab235181b527bc1be27b8a71357c68612b8d4b435908d351cab22b44cdb3369515350c00e25f982934dcdc23dc4d2f15f86aa1774d231bf8799347d3f20399751258c9623b44cfb6718fe26704ce363b8fe263a4cdb3f89509335c7c64654ccf5428ccb3f8950d1acda263f89a2103fc6b203f4c4f0388c4d32dcbd23364c7f03b8e95313c7c60db4c4700e804224782022a34ad345f9e8606f83e20f78b5e5f544c72b484c521ac1ba21a4c2311fa01d303cb067c3456f117856d2c7cc462c74bf32ac99252e2cc9643e4b872538b392e0c1ce5144b6706f9e022d78a752a5c3a62a54b2f27c8ac62a24b2b039824d2c6c3de190912e4234aeb3129e412b9c9e606f9e112aad08e7a190364709fb52a5c1ba7b7429b1ac8e760a64a9322d83965e94a6f2db9e35299c2c62c94a630ae83cd283ca0e1444a533348b462f384bd292cd5e1a6497b1aa8979197c65e7314a3f1ba9f8928ec3960b09f5528dc1aa78944c725c84c528bc45e116882d26fcf3633787a626f8841289c32622d9135287cd5e3568cc5280c32622d919a12b91e527bd18e3d983d51afc47e1af85e5175c47e15f85d5270d1922c749b32799de1267cdb25cc499b0c69e0a0f549933b98eb9263c0b6013498b0c68326536497b15f85d11a2c18224a91d5154c7e21f096fd0e2d8aa1a294610ccc11e1af838a15885520cc9f41259c1120bb837d258cce2486495f7a2824d252d89206f94151fbc7ee0f7492f2b39925245d03e067409f251920240f809a02749132a79245243ca5673148f73cd87a11f9c7e67d548ef252826123ac8922229849239c96a78348e315f9de521ec92a21e48db41391a1229d9121f297311edd9121ed98cd225c9e620948872b3998521ecbaa3158b1d21dcf36337429332683363cd829226c9e5121ccbda1dd486f2a99e3121ac68a09248671ba814920fc92643a48272a98a6d1c7cbca28745871c7858663a48172f689722b389cd204caba292480f2f2903e199480b24a9811201cace25c8bda7c185351ffcd5e35289c91fbde8a092478f39c8fc91e2cc8e27981be2a985320f58b5640790851ddcace32c42731d98d5a09c477333c8d123bf471f1618eca68c470f3408d123cf85251c2ccf23408ddd0b6c5520b685611b9cd0213a423f340891e342892208f46c702d82011a7c6ba24346972d891a9024c092128469311f87651a3dfe61d7467b056820119dc4e213980ce0f146672f28a1e3c080a9198c4ea0338799195c9ba480895d192d1f22e640ff03f9ed518bc562372862d18eca262fc8a2d18bc5621548d9677f462b16e8cb9189c47e7d1461b1868d5e3108f9a392462326d97b5187cf9220e461b3578e1239246173858e49183cb6e2dc8799182c0b604b46031e487a20cf870917fc31a7ac45fb3cd8fd517dc58a20e45f335a84a117bcc9625c8291172c8aa00245c305a847e77e813116fd3024c2804d16ecb6e72f4143356814116dd3ee039974d169c7ea1f696e1161cec23b198d5160ccd22f397cd15cc8c262a456f114875915ac1ba0f7454b006801e08045372f68ace1ea453327981be0f59cba29b410b3ce897a79840832f68ace25c89ca2768082042452b11f8551149c91e2c18b99064d5b636c9539062c18a064804d147cb6e79f451b11784561e7451727689ce3548699144cafe315901d143cbbe318892a3b0878a267450b0cd9e4d141cf360cd954d13ec7661d68eae1c344d73cd8f2a1c144d32f68ace32d44cf0d183fd131c1ea3a08a91130cad632d8b6a2dc8a8e30e83f112ecc567d34233115823112dc32243044b32f191dd129cba61e344870c99eed11dcbce72344732f19a9911bc91627b4187362818511acc727ef44630cb9fc9112cbde47e44473ac8d0633f8e8e3ad8fc90afc32e0af40ab2f280a9110c41a381438f1d584a50decd9e3a3437331a90310b8c33680242cf109920d0afc40a3dd42932c0886d0a1cc4205b8a0109fcf361fe427b0cd812a46d42731d9875a3ab8ef909bc9e6803426b1b1890d098cbca31b8cc5049c91a2478d0233c8bda2b889ca2738126378425f3c7a025096c91a3448cf22f58b3a33182f63bf42573e18f7e4ca423f3a28a9508dd396088ce664ba41db2ae97f1065cc5e06541cb3268b0624781a73cd81a5071cbd22ce41af2fb8b062478f26069c3362e641a30cb88e1065c2d20e5871d05cc3461e8416b11f86ba15841632fb91f9054c9de20d414b11f875d050e0023928e0e3f240ab31b8b39029cdc637440a32f78f1e3e2408f05a8e22806406f6909a563f89a59018c0ba04b405b36584e5002c3a64f2400700280061a9837200280061a98c9a324826e015da5e3fc9a45) (ReplayFast.packedGroup 6 0x64f91522158d6d09bc01664b90d664099423b080df64f873e40a401714781aa3af942e156993609b81fe6118016036cac22af9015005c3865348bba2c48ebe56293064bf923e47191ca474913e395904e0059922060824a091868603780e603696f65f8839a0ae82c21a498b90e6d1721b78c522da9cae43f8d3224c839a0e79f31005cb123af958a0e194d24c192fe2818b36186991e0ae80e6091835e0d8817e05e8b5e0c5831e0d580162688d26455893509bc38653499362ee8ebe562942e4c192fe6498bf2210923e47091ca474917e44f8e564138a320ae826e6488b3631d991e039a00e25b921e2ca82460d783623d489ea29d852e3498d7636d817e0c5831e7c2426f0e194d2562923e474904e4719172470917e06089e621b882609b8246249896a64780d62f389cd28cc386534958a2fc923e4728e5644f91c645c91c245f99262ee8ebe186992221b826e249991e2f38b41186cebe0e194d22cd8c7632d991e64f80e63d4455b2c0851e3278ebe56293024c28c6e098871e025907e644841a110855a65199422158faa38599020ba83b23dd9e723c2984635a81f26498e667628a32186451f427851d439cffa65050bb106920d427d0ba42750df18886c942ec3b23b190b9433ce663f148130e194d225a89726478bc2204449741e917a41d913e0e194d2562886e6488b366478bc20398aae125486f319818221b50bb644907f562885e650451f562851e37dcdf66404f536a782ba0d783623d48355147d9367208b96147501b0c48b7256283865348cc633489260ae836272b80e6405d9222cd991d147dcbe40643870e190161479945298cfe665149c74378ac264744ef10884ed147cfe66504387405994665083863f7993d0e1c38650b9016651991242e99366508f7e5628c6a1098be24338c8a1fc992e38a8cc22bf8c726488182439991e2b399262798c0a41f8a620df851e271a025439c38650b958a42e99366448e2a31c99221098be23308a9a1fc992e65084a63af90e5129c6ca4818dae12950e70608fa65fc438764490ba64d842624197e1044c1120e150db06e90d9438cef21c850df2af8bf27899921436c8c20f750d737d9589433d58a0e583a259482be64050cb0ae90fd42ed016406d01a65150af3538d8e37943f70cb840e42e8c1e0fd5017562901664490ae2119901430cae641b50b355f992142bcf9240599126508ffa1cd993d405d01664d90a710989013f4ce823f4501740590a542aca962af9e6d429c72e3e4909f65099022159589381ce0664f509b3629ead425ce1665050336508ffe64450173c7901664f456b2248569051c1e2051478f2f98f1e47e8f723bb8ee22d9878d40bcd523d8502b3f89945406cfe265050173fd9941404d9021cf994537dc8566504d6f3dd9901276cbe62764d6b29e8e91024cd6a024882e779874e3ab8d6e37d500735a80913facf1e7d99e5d3f2c45e1158791187c3b21874fc331d893a290465b23f865a17e4b6b0609eba46f4af73c98bee4b68f6a3538b69191c6861914a6f66f8ff667044a71478a6e0ae80d6129453b1ba923a20b875e14e88f92bcc21e0d848432bc8b362bd415f057819d116c45e11688413b3c32e0fc43e736783e505bc16e0824e1b343878d069cc9a06945871619a566398ece68b437b2e68e1a0de4f8b2f083653e1cf2615047472f88422142459b3798de23c985991cac7c6038836917dc74676441171ca8715041c106045829f013829e17d4f6f8098d4e0584f3f10193fd3c0c40e13b4ec710683f93aecf261e641531fe833648e8f261ba9ee63f689023dc8eee7e78d9605448c7231961a01e83092fecf122804a6b323896e0738bfa29a47fb3c987f93adc0d213a466731b92021994eb30fd914a10046373c78fd513bcbe233042a30a884ee0338b99184c39628046071819d6e4519d39181c6061848636758460774d860674c4ea77eb9faa2734e9730f84010d9c7be0d94e6f1059f750f8c3260f84e6b2b897b9398c42242e4e3b2f0901138dcc4a2af97a138cd19212e4e2f07f83463cd9cc61e88e7a5ae4e2b10990b92b9d17e7a183962b944c32b584c100cc03200f8209292ce1e5df49d729289d5387d78e3fd9791385d58a384c86262e4e0f3fd95dd381d942380cff664d4dfb5a6969e3fd9691158c41e4694557158855602e84f1023c3b272f96b22e5808e1004d573fd8fde69244a335584a12cfce6675a40931d58091269c2867bc47337e89ffe0d084010d5cbc22d7835626947232f58b3d027cbce02747171c59d961cc9dc91c5c7161c89d9d191c4ae1914df73c181c63bf4df30f19e9d37bcf161e14ddf1a988f9374cac648442af0ab82fd17bd4a617b8b0a3c14dcf376812a14d4b2b2b08b29301cabe79b84852e4cf121f28a25130c1e613084163058c1e2a38b920fc4bfb3018bfa08483e50ffc32e10383fd372c8ba12b9db933fc2c67d546631e48cfe3cb86610d2c34a1e64dc70cd8f26146490f343890d)) (q (ReplayFast.packedGroup 6 0x4c0930a50b80162a6800e53399362718ac22af8bf2036991e64889f225c8b2e24e8bce5f48c763f08dd22738a463568e0a362920202d815a34685be4438eaa0aa85ed003d58a64b800e64d9942048cff63f88856404993d003d942562942e0e194d200388225948122217993e6448fde1109945057cc5e29941230058a9a003942e0e194d25629942217991209b94ce594882264b4017005991204890e664f4123005991256299423f9885640440b37e18d45005d58a0058df5027c2c62eb8db9005c09e005958a50b8386534800e02c9652208992e0c6816a0578122422913e39583620db82ba0b0871e02a97d262e89266478ef226a8f5664f415f50b838653480e6057416b0e194d22f0815f55f991d048c016562942e0e194d2003882264b8c6e2f283960c69eb20f5992606a81ba2b29e267968d42611409f562942e0e194d200380b2594882264b83960c680166488182027991e2f080e64188c6e2f28386534958a0ae82c21c780aa199880e62e8d663bc994264f8fa63f79c7a651a0025ac409f02c965250b99225628386534800e208992e0058c6e2f2809e048877664941230608ae64109eb5037cc6e2f28775027c0b259480de0278386534942e03896f60359922562800e208992e005822e060839643f906e2b999262b38466205897211d819e2cc9d05027c386534942e03896f6035992202c9652562800e208992e005822e0608c6e4c0930a0ae82c20d680aa02798ba3bc8ee65f8847e1ae816a18b89b63e6858e74a815e20e40df50b958a64881823198386534800e208992e0e5831a00581aa0f5908642386de45c904a43f82460ae835a02a89267eb9e3224b9d2902cc016003958a0e194d250b841a0ec8f760fe831206a994231a80b264b82c62eb8b2635c919e039904a64794a26488182089824902cd0ba005d58a64d801662e884e64099423fd80dd005c4920038386534958a64d8c522ee923e4719e4a299992e005992231d91d241391ca44f942e0488b3602c991e0ae83ca03984962d1825264f8926253867e26a8dae36c851e5bd41230038386534958a64d8c522ee923e4719e4a299812264b40b302c800e0e194d256299363148bba48f91c67928a6664b80166488c764728e5644f86de50b93064bf8b36406991e03983620d78b5e0c5831e0d589a236b8d2a2498cc62d18bd20be993e1fa96f614b81aa05e83ce0e4840105ec17e05e8ed6450893514bd42e0e194d264780e6124958a64d923e474904e093867e147c5c25f844973bc8cb5124d03264d40b300599220e194d2562993648f91d241391ca39591c27a18bba50b965210c831a0e593ca7ac83d664981aa789991e0398e3a0d8958a0f288d602c8251089c67e23e40175628386534993648f91c62ee8c52005800e7928a6664b994238581233bc8e05005d42e562818228199360038386534801659481226478afa0399d2e73c813301d8132087c02e0674123650800e0e194d25628c522ee923e4719e4a299992e50b818245c86de0488c0207ecfa628a4123562818221599020ec8bce4c0930a43f82ba38597e23348b423068926251883a20d9e3216286f66498f0a16f81fa720401750b958a0608a06003838653499363148bba48f91c67928a6664b86de4709e860f4831a0e5812210c83d60ae9d2675f81ba0668afa6118bce6508cd221588e2640400f5628386534942e3af8016594831a0e5822600380e6647849264d8c5248f91c24719e861b791727ac83d664981aa0879e260e783ce648992e0ae8bce2d089266508faa18e449350b8386534800e039991e035822600596523af90b256283960e194d2060822e64b82c62eb91d60e7892641b88162b9992508bd58a0608c660e58386534831a098871e24982ba72b90fe421907a12583d645e992606a8a222789e21003c226562801659483960e194d20c68ebe50b822e64b800e6488c660608492098871e24982ba72b90fe421915e417907a12583d60d8917a64981aa2f08a22204991e2789e1d124d42e562800e6488c66089801659483960e194d20c6993610c923e12491c24749e8641393ca7f188d602cc67e23e9911003d42e0059652089822e64b8386534831a3af958a2cd991e2f0800e0d882ba1c7861a64d913e02c400f50b8016594822608b992e3af8b3656283960e194d20c6905a3959e864729eb20f5923e64981aa06e99367968aca611871e25f9c76003422f56283960e194d20c68c5e0b18bae0d8905a4178e567a186de79291ca7ac839e43f8b2248f992605d9922249993627c8c722b28a45089d58a00596520e58386534831a3af942e08b851e64b82c62eb8362416905e7a186de0f582260e7451f50b8ebe2a680da533993508bd58a0e58386534831a039823a08b991e0f590861b7839e64b80da2cd993664890ca1c7439f31782c60f3439b37689d909bcbde1068cc1005c01664b826e64d839a6448ebe6508ec264f99421128a610e6c41a5628ebe6508ec2) (ReplayFast.packedGroup 6 0xc749b755f9355199c91a00a804a02a8666098453b3bc84950c2cc9e0ec8c0d0b8c42600a804a0b8853a0c2425b31b8259125cbd612545273248bde14949ab3c98c9e0d1852525fcc2e3098b99258dfce2ca492f21f9981128c09a12848db0c6892d202da5a3fe9a5d167c59e62746af2b28cbd195d17a288463b3f798ad167d8aa3f898ad111ce261678d061c1432f11187050c7c32e0c745bf02f920204b4583057801634f8961125c2f62d043870bd849508ad16e28a419b0398bbe0c69ce23d581f902cc19a02c8fde60840b302c9825066c22a60797ee26a981a2f797ee555826e1068a9a32e8c1e31c88ca39498223df9806003819a50084c239b9f6e603980236097b1066c21a060819a3e99d1d08ad81e08a9621048c1be048422b08a83865fb8c8a6068bde52a98060c68c7255f846a32c98026038a9a2b78bc225b940214cc0e606f9ce24618dae3dc8f0e129cd9e2d88bfe7ac43875fb98226068fe65fd894e601422b5fb8c8a606822a14c97f65558396319940205a842a0e18c6e5f99f762a68ad66088f7e60498026038afe24a8ba612989e645a8ebe27043875558c665fb8c8a606816a10a8c6e5f99f762b598223df981245898026038afe0e1453325f97ed0e1c9e645a8e3108ad55616f8352086981a08a8a9a533880a5f9422b5fb85be0c6853206083962818582421905e74691da0f590da7a897b25fb889a5fd831a0d4821a08a82ba1a4838620289010e1d81a31b88d908ac21a06683526068bde0e19cfe7418caa20280aa1c78d661959c72038822a5b086ae74043876068bde0b083861c78ef25f143870b18352606880a0e197ea5f7830e32e45830608352281981a1b7917243f839e0ae82c21608fa618e892602a9161160d81a60597ca31b8ef21604533319839632289e62a985327ac89ee2d590863ec901d16fc21a16f89b66068ace27149db0e590c243f49c76039822037955526dd7ee60694ce5f9880a10989a9202c42e0c1c8d20c145bf600821a281819a5558182281981a52a89b610982ce16f880a74549b75fb89ab5fd897f3f99821255c67e23f46932f08fcd0e4c89a23540b33eb97ee02c83925fd4357224855907ec1be2ab896e0c69cea38e40df31889e62a98ae6060916e07e40b33eb97ee607897e6068442588869250080de26a98020d58bbe52a831a38e905a7a1917e35f980e3a080b206a895655549ab50088d2606898655f9806555819a0609d0e109830652a8c6e2f1895606f88d9255c39626680e27b496c1037c692500981a110962225f88d25ec81ba255957e601955606681827439cfa1098306037820d255d81a11096221a4940206e897e6008bbe0d594aa039899a0e595550d5d802606897e1098e2a0b38c72604980624a83551a4cfae5fb981a10a9ce67dd920e6019802604892a25594aa2f88e2a30689aa1a48de926ad81a10a9ce67dd920e16f8e2a3068be225f8fae5fb9dd248886937a9869116fc5be630837d255d81a10a9f76600920e6049ce66018442588897e26a95550d5dd727a58956354835526ac31a35e497f606844223488fe19f890210a84260c194ce2a6897e588955652a87ea5b086ae5ec94020c6839660681ba0f5908e412824e09280e6060980255f980525fcfae5fb981d256c7ce003494f31c8e2924ec18273d49372b584ed24ccebe208492f2f080e673848db606980221c980d235c8f2156486f4098df1210c7be48b48330b180e612e88da7f148271098fe9204d4ce0988d5226d8de5184cc5a184480f0c88cd51ddcc4a30146e3314839679b91991a4c41e79346673bc82fd18bc03a012834e149461b3c78be62d98f71184cba62c945ef0f591c22d48ca5170cf1e426863516fc096256455b0e58bae33f45472ee852f0c88c4d147c32233586e27ba44cf28986e212140f713980f63698fd5124cf1618443bf010804a0ef8c0d11dcabe7aa43870b08385119d1ca38d43cb03883c90f9c41a1fd43cb0e989990e4d8223fe981d0e1c2c65f0436f0e59f550d6c54640243570d59d7a3d59d850d5cf4e3d29d750c7c11e20c43173fe9a0d05fc41605f42ab10587f5094c6a2174422f2f68ace7c88a89089cbe63c99ebd05ec17a12e417f07884cd04fc88a1ef813d048c3263c588be0f940db25b8aae29d40170b18b21003d942562800e0489935003d942003801664f8ffa64480b710a8901005c0da31c99223078c1a5628386534801664b82c62bf994231a800e02d817e6518c8a3df9f765f9991e2b584ba6499192279917e45a89120e897e239999027d2984505fd58a0e194d20b1800e7959f765f98e5a6478ad612e992605ed19245f891102dd58a65080b6003416b10a9e5d036d58a650800e036993e3fe8fde644994610a862a2159901036c00e650958a2f78cba02dc42a2179911005d942003958a0058c6e39a94ce4838ade10a99123f98ffa651993e3c78e1231b8bca3bc826240b9235005d94242599363808fe264f854e651400f))) (q (q (ReplayFast.packedGroup 6 0x2eb815d09bc92209b423f08f80290d3cc7636f43333f284dd0c7c50a0cc42e32f187e50afcf9226f42930bd829109bcc4600a426b3c88d9680942573148a65088c4da1e8405319ba03d000d1ee47d90527b180520008479082cc762e1418f19a818d067c47e379417b00384ae5e4412f1a885d5049c1ce22483dd00ac12e00a8afa4d0402b00a812e2c89371012c47e78e402b04b8f423448cf200a8efa2d58d1233c812e3d0802a3bf891a3be80aa1d482ba082825a31b8bca05e8cb2067812e4d9804a2b69f7a49f93562ef8255012ca9a4a6819e04b93667de89da4d7402b4e3936604b819e00a826a00e83d20108f42049820624682623b0804a49a81be74f84267fa404b04b819e082929a00a826a3d0812624682620b88ec2181402b04b819e4a690a6246826200a804a0c0826e49d82224d482c62089d4e10a926509bc91a0988b4609a938e00a891a098804a0c08f421c2927e0c682c65eb9d5a2659d5d09ac91a0989369095caae36442372f8842d082ca324c9419f0828a3204b92ba067931e08d932e3f7932908dc4420d3420b06793724ae820a0f982363e482d508dc12e79e938d082c12e4ae82be0c783c20c48b720ec8f42010803a08d826a3b1820a095800e2d1929a4da927e1f39241095c91a098826e095426b144934108dc5124d9812e4ae82be0c783c22e58f4204981467e98cde08d93423d0870a09a8b52760451304b8a760c784632e59cbd0f0cb960c483c272f8a750f0c41a49c93464bd92921f383724cd8c6e0c28f92118431f4ae83b2010803a0c78f7672084160828b5e4b7431f4ae82be327812e3d0870e2f68bca0c783c23dd44633f7934d0f0c416106926249c93464bd93364cc929203983225eb431f29d812d0afd2ba0c782be067812e157933a3fe93750c7d2ba067812e28c931e0c7834f4c38ffa4ca431f1188c1e38a430f3c4832241a42cf33187562ce426f24682ce2ce875209b882d0b3dde609bc64e23e4257246802a01282fe1dc8b41088cb2a4d442170ec9cbe2e58eb1067cb2204b417b3428d025ac882e23f86523a3416b244918245c8c662798c8624a817a14483c2288412f09b92ba04b82561a0937d04bc2560c7937e00a80423408cf205a8c1a3078c6e31c82ce04b82160678222109830e0d3852637986ca3af929a4da860749a882249f452733c8d0a39286264b7434f344804a1c188350c3cc6e3448cf27ce830e3c142230c7816a31c821604b937e2bb97e5085c31e0b3816a31c8c1e3068fae095826e4d98d0a34480423408cf200e842a3a18e4a0889d8a4b786c27d2869e08582323e9860662a42230889f4a4b7412f0c782ce04b842a7dd412f0c7816a31c937e0b3826e4d9802a010803a081819e04b929a4d7893a49a412f2f7891a00a891e00e842632a89ca04b89cd05ac16a0b3c7164d0416b4df831e38a86664da929a0c7937e05a926a0e5831e4df8e2a2f78cb22a693660b3834e2b9818241b839e03792810d3d27a2088fa24d842cf4d9831e49f8bae0b18d9226d42571c5937e0c78bde324826e28c93664c3928e0e5834e4cb82ce49b86664c68bae31782c6095816a0ef8cb24978f7a2a6878a364931655f9311095d28e0b386664c68c5e49b839631c82564c5878a497842a24192d50b3d28e0e58c9232181ae38a82ce09592f231c931a4c589e61449086476434f0c7937e28c87164c3826e2098f1e149928e012803a0d3926e28986667ce8c1a4c68ebe05a8822497408b22f8f1602291d909bc26e1c5d37e28c932627186831cf939509bc26e4df831e49a802a01093421069e5e31c819e1fc8a3201293264d7929a4da82be060927e0c082c673f431f1c5937109bc7164df8a324d98d0a340803a0c7826e4c7933a0ec873e10488ca7db937a4be92e63a684f23998dca09a92c109bca3209b86824d3873e4c34683110939509bcbde1058f5e28c93663428d023eb8e864d7841609b81464c9426f09b82224ba86824c9426f2a6826d1a0cbde26a86822b8826f09b93411a0d30a24688ba4d58d823de8f7e0c28c6e4db892a776431f4df8a324d98d0a3408b663eb8b6a27b8e862f789aa4c98146088930a4ba802a012831e199830249f89ea75282c64da431f00e8d022f789aa13c83fe0c792c61a084ae76982765f949ef1c589ee2d94b6b1c58b6610589ed2d9ca324e593261cf937d04bcdda04b47174df8a321c593252d7cf9232689222c188e231047171cf87150d9c2c60d94aab0ec8ec517bcc520e58ab206f8aaa2d285ed2d5c42a4834b534d58db24b14b474da8ec24e34b2b3b093592c8cff64e34afb3fe938d078c1e23b34a773fb8ffa4e64a632c1891e2f581a50f2cbc61fa83c90e3c0aa0e382611cec2d60d18e9517fc3a617f46b710486b51c5ca624e545f71c585f61ce8715299de6e7a84a633f8938d24ec1be24e4a47215936d28cd29a215938d289cbde3248f1e5ef862d1e2c31a1e249ef3f9937527acfe64a949c73f9938d270c406) (ReplayFast.packedGroup 6 0x403874200541733cd8171263cc12529496772f8b96720422b2a98229253c2c61db490b3a0802a29549071f682d521ec85a63a47ff27a97851f9c73e1f4c846217997d1cbc8d65a7461b211997d0a1cc7a0a1460b2b79215146c85e69145170eb800d110cffe65f430f2168a5d0a6cc862f19f6a2ab896e416917e2fd830d047c7d228e40ff11f84221f9811e03f89660b9818a0a643e721e9cd90c7c1fe789421f029821d0c1c41605142772cb89727b38e71087d9a668b8ffa68c40a702995c107ec4ae76f40a7029851a42981f9043c2ee043419b107890504cc47e0c740b71078901029c0a6570401b006821d029c51a029819a67d80b6110841a2aa83e63dd834209d945606094fe68d800e604830604c989a22e9d127ea9fae724881603999d504cc1323a48c8274843071068ddd09dc51a02980b61068f762dc8aaa3308276074422b0608c662798ae608a413368d861a68440b753f851a029819a67d80b6515813268c968a67580de2f69a1225c8ace21c822e3308c163068c1e0c18a8e7d28ea615285161b1860a16286ba17787fe800442b2b38cc104cc19a67d80b6515818214680a62618aba039872e24281322bb9f9610a9e5e3068c1e7d298111cbc0e65a2989a06e872e40e490b7fb830502dc0b602948e72638909236c8c229a472f423904a091461b399989904cd24a04c9c95146da322159971029c0a607ecafa68a40a7570997253f9a2a07e814e23688e602980b206699f63198026215861a64c40a723983463ae86f23c9851a17e872e30f8f8e29180a5236c8da3f8837e26948db21398d918ac52e7c5880d14cc7da5ef41fb2949a29066c19a2538995066c19a2658c7277c81fa18a842907ed4fe07e89960669df214c968e110842914cc19a2659ce651581fa31c8cbe2b29df255f88da67741fb066899677c8b0e11081fa65c419b066899655f99d5066c19a2878996271846a2db9cbe10acb0e68c419b265841a5a2899631c819a5fe8a9a2f7842a5159a1214c94fd066c996106968a53f8996287842a51588da0668b0d236cb46686419b10a945672f8b6e06695c60e588d914cc31a2f08c8e25b85312d1c8c668e4b0f68b8fde68d4a1f68c997221595c1066d57e675921611a8a9a0669a11029c3461e880a610045c33bb85c1265ca1e68a48db0c6842a515873e3e4872e55f8b6e3c399da11a8bc22659a1517fc7ca28041fb55f8c7277c8cba32f9ce62e78a9a2b2945653f968a6759a2e684831a23685fe07e8f463674a1f28795c1072cbee37181ca2c34b3b0c884b12cadfee02c4b237f480b1053c0b20538901287ca1e2159a31186d36e3c7872e2409fd2186841251599de5dd8ac231f4b0f2fb9ef60df439b04a83992bdcaf61e64b070e0812e7e28e463909f1d2beca521cf88e52b6cce67cf86c9239c8e668d4a7f0c688927a84a7715f861d299da323ff99a5287ca1e294da323fd9a2d287c8e668d873e65c49a757298de2189a3d239cfe268c40a7368805227f80a5118c4623dd48273e48825231caae06648977cd8471209c3b23279cbe26996b1185cd2223145f322588e678c45e71c185f1174c5e61748a1e185470712f82cd17cc09a1c185f2294460731c8b8905bc0ca2dd8c42181816d1b3c6ce209958621198c9297d4c621794711b3d8be634885655e46831079e690c0c6f61b340473158681009c026011830215b4a331f19ff1289ce0a48949ef230955d13ec57e02c438339f8f32337432b0e0832a13e434b48e88761ba8da20d248073a4869e20144e720b9f7e20e434b13984ea3cd8349273d79627b979116dc5b652447ab5df89ce5e4437f3c787da1cb40fb03e87aa5b1410f107810e0df49ef3f7978d27ad7162159539273cfe25e549c72f784691f8d52a1f8958d269cb7a26940a702986c9068c40e06849bf26f948e521949526fc9be5ba87ce5cd49bf1ef94865be49b731d8b8926bcef633449ab3fd9501169d8e616994c1265cd9e7ac43cb06e83c9193c64e244493b3fd98e51f6c7da24e885626587da2188939265cf9263147db3e4959e560885224e400b002959d0b2c7da0b28eca75548fb23e8fd9263c6c202c493b24e95dd258cd523538cc5252c84e655493b63a8f92248c84e65f491f2ac9a21246c962244cc522ec48fb3538f71233c85665e48cb3ff8ffa690487b39a842d20dc5d202c4827217884a55d47f32fb8fd91f9c42279a47ab5b788be57a477367199c23f799bd1d5cfee19b475314f80851c5cb7a2df87991c3c48e02c470b11f80b1099c266182415b3828e8d01dc0762c18b0e056898d1c1c4be4018cc50c5c316665469f3398cea3a2420300e804208046832e9909119bcfe6695464f2338a95189cbea04a87a9181cc962dd8a7e31043170c59a0917dd8e66338ffa63a411704585f5175ce8a0ee89ad0acc2b20c045270ec9ec1144c94a06e8b81142cec221e44df3e48a5d11dcc4a11d447b0cd88f5005cbae00543df3c78f6d0f0cd3a408415f)) (q (ReplayFast.packedGroup 6 0x29d80b1049c11e3fe969e0478ffa086838a1f4811e3fe96b225983ae1578e5a06a800e237861e159950a62a8366190912e419403700d8841042c126073810a42340ab26c80a90afdf1a20e42932a989d90a3cc4a42a425b3c988f9015c0560a3420b2a98ae5078c4060784017317801507bd002047405f3d0805d041ca2e041416b2a7816900dc0364834167059891505bcf96264410b40d859500dc11e00d81ee234811e79e803700d840e0478f420968c6e07d93865a7885e1c88ef6042800e3c487c22229df60c9804e42286d63a7878605b84de1f4416f0bd80aa62a817a30880b1042d4ce2a682f602a892631b87223bd840e5a7842251893863d0825a2f28b0206983360eb82925ef896a65f9e4667a8d0e21f80d62ef810a2689a222b4915900dc7d200d811e05b81ef3fb9a5d05bc11e2349e7900dcc6e0478f4223482e210b816e20989960ec8f9231b8b0200d8b8a0af803105bc8d20b8842e31b811e3d0882610b83b20828f920ec845a31b8bca3248b024408f3607b834605b42e310585160c280ca07d950a31b8bca04794ce39a938e5a79a024e199ea2a68ad60e5888a77d9a220b8908e27982ba40d9a9626b81ce13798a90c2c1f654281f631b811e3d088d217d8e6a0b0830e5a741f73fe811d032cbca182404f0c98eda77d40373248c6e2c083b23e48c4227d89fa116830a2f281f63c2804e72080ca79880363bd88ed0afc3b231b8f920c2845a15783b231b8bca2c08c923e4820a31081f627e8f0a79d82ea1bd83a9082d61e7b041f70be820907bd10207d81ee801802a0ec83463cd8f9221d83820af865e446864a19a86fe1c08a3a17682fd192cb025f4820a2608649188c9ae34645db40f809a17645972798835047ca46017c72e017884604792561658fe621e4597223925619b411f165872e017884623c8c6e1888ef2047837e14e411f234889a3f9950a63a88d604748f35a7893e3bc88f259083ae213966524fc44a23ccfe65a8488f32481ae37180a1188cf262f788d21c78262025920e5338f6210b8ade18848471cb805e31b8846438885f217887921acc6e39848471cb805e165886a2118c6e234800e77d908a395837e223950a63a84b6235cbc20f999e9223cfe621898ed0c3d9ea77d908a3958f8a0c3486b16589c5211c05e1cb85963bc871e0be82622f788d248394ce10b860a437405f01788432179a3120dca9e6a543873bc838520cc82e7e088390e1d1520e14597017872e16587d116fcb0216f46672159981165c83231b907220c859621e8ef2098871e0be86660ec8c9e53390de4e18c6e2c0834e20a854100cc032554483368c85973f9873e14ec85e69743873bc83860bd853a1659ff61b2482b3c88e4e27797fd1f9c9462d0479f105920d1cbc05601786a22348a6668a47172508b411a8c54e0df466f216885e63d405f1a8805e19b46a301787e6696469b1528699183caba20c43930e4875d08cc6ea2748792183871616383c608c41df0778e76062848a25e461712b9da9160caba03a9fc515fc72e652416f05b8b99113c8de235405f01787d10f3cebe08ecfda003420f0d8823a0e7413f28e82de293893e728405f295813e1f9805e217887a5189a5e234855e5a7839622683ce0e298aa43681ba423912e08397921b4844e287800d113cbde3248f260cd86ea1e784aa0a9863e30b8c3244a420f518855e5a7839669783ce62a90da423904a2268bde0838dce11a844e67a420f518969e62a81ba6979a223a4820e3999d45113da020608aba21a43cf2268c5e0db800e3c58326476908642286de3a780b215f83ce5e487ba1df86d620b43cf0c98f16226839611f86a220d81760f382ba1d686d623c877d052c47e052839347387590dbc3361fe42a72e683c63ad425311f857e094405f04f87e6017885e697950a518887a2eb82c620786ea5a7889a0db88221f78ebe02c814a5e4405f20087e62bf885e697950a4e293820038c8a2eb888e3c583660c887be210905a4178e561d0908220a906a7928d3e1df8dee361885a3a88bae3228c5e2bf85823b48f824868fc60178dfe11382a646a43570ec9f4904fc84604f83563f9997d0d5c13e1f98846660413f2c48a5604f835610886150d5c85e295813e0aa87e60d58a3e0e4950928fca5604f82aa271c85e5a7435754596a621698f61ba89c262d835629f80b21f790865e79e4a2718149270ca3e02c46170cd8f261fe861504fca562f78c921f98afe217860a003813e10889363989f763049a5e68899ea2e9896e084969e0c189c23a4867662a817a2cf42133c58c8a4768326084413f04f8e6e5429a0229799e91cbda0e5458a5e67c413f04f888e1cb950904fd51604f96a50d9cbae0d94a5f0c887be35e4a571f98055294cf260cd8af5015c0563ff8fe669248cb2329a551f9c7e6291c85e69541332f8842204c468b2e9868928ece4642d4a1f1ee9dc5044c2ee04449c73af815d269dcbe5ac8f326fc49970d1827d1d0cc5e) (ReplayFast.packedGroup 6 0xc884b61ec88ba18a8e5628587aa47299ea5e88be63769d522a68a721b280222cc89c90fecb2a328806e11183463c987a244081aa051856a075833a0b0832e0048c9e0fe822667a895624643fb15a806e1ea87e602187d60388022721433b0048ce10cbc0122188ce10c3cb0226d403300c832d075ccce004837e2174147328814613886421388012074c0361b38862252414700d8cfa104801211183b2074830e051833a0fe81d611044e73c588ba43344470048ce221399823f8997d110c44613940131108012328804d110c5460048036328873e11086b721599c1151c01211dc03633e415361796ca2ce9839023c6d61d84013054885a5428476187886e3e483b27b2873262a873e695800e3c487ce14986d600488fe18786ba023401300383225e4817a759878210491065188012151447721e8b2221686b6518950a31497921f7800e0c884761f19eaa2859a022ac99ea0c79a2121ec85a65f8b22054885a62a950a5e487de003817a22787c61f8486f29d808d217cca2173485b2ca815221683b27b2800e1878f921cf87322c88ca217380b2387844e23f8fa61f184ae16c9dad216c0b27f488460548c5220a854e2158fa21ce80a65c5894e003484721594e120acff623347df1ce8151197cef60be8765054cca22ca8151194c7ce194453f1f7865d000cd3a000406314f8061126cf1a12645f32a985f11e1cb7a20a42772b182750cac71a0ca474b00d8785054c15262a950a69780b22ee81d2518806e1d2800e18a9fd25e4481f2448aea67a8b2e680474b518950a62a83462078f863ae8f267f4997e02987a25e488ae0b180860389c8a730874a7f680f273741531388cca01b859e02c8fe22158fa24e4939666081527f4800e5e58342210c4ae1f1922e76c8ef202944e310488e50d0c282138834272041333cb813120dc036547461b18694ed202cfe2660452376a9d8e1489ca91fdcc12290473b1ce81711f9cb022f482a51cec5fa01487391f8c0f676a47bb2c08bd60bd87ba21b47d32bf8c5a40747c317b9a211eecbce1f945cb62185ca65847172f387151e6cfca7bd42cb0d48b120b2400b00294751e1c7e21ee87c254f47732348ffa14e47570c68bc20e58c6632289e625b86963028fba3d99f711d1ca9a53380a5195d19e30086551cbcae213b44233988c121089f762f78c924b687f20cd874642b46ff0c986950b2c02233b82c9129c96e2ef8c8e0c98f12129918516ec5ba182466f19b99c11bbc6ee54146db1b696991bdcb4a3ef8ad11bcc03667046ef5428fde54346db5a88fde5a7467b3fe866f00d95dd177cc5a17743632eb82c60d8466b25694ed197c3521b687c664543d70e59f020f546533c4954904cc6f21e640ff03f813102ec40e02e45df31899f50fac6da26f40bb2f89e19021c08636980ba03c83ea177464b671803657840cf15b89fd006c01a19e405b033805913cd9e667a8ff667840cf36580f203480cd0fad2da09a84f1063c3ea063453b14e803666f459716595a5190c73e01346234ec803651345d736285d5186c03651d45f75cc803654e459b66b803657340cf0338599177cf722f98139173d50626a9509146c5e202c444365d8442654449b3b78499081d5da5778fde578407f14685ce4008ffa575406301f8061013c20601388c9176d9fe67e8ff668045cf5748ffe57945973ff95dd15fc9ea550456b51994623f89459154c7721d5880914ed5a65768ffa577451b56a95a23fd95ad145d5da38395cd137d5e25738fe2577445b17780b1113d8a66278ff662a420729b99ad030c0c2081406f01b8d561739a5d10ad4625168ff651744074ec868655943eb19483aa35a8d9a72f43ab29e9e910e2cbda10a40eb4e794ea03a948d073c38a4eb81ce4ea438b06e81be55843670e2836624b99c50e2d6765a88882599436722688b265442230398bc244f8e56088430f10487f50c2d98624a998d059cb0205940ef0c293da03b94490c2c0e603897210b9c3ea78842bf6678e6661e42ab27782bd088ca821a441d31b081d107dcf3a088404f400804d07bc48202c414b0b986ee0ea403707b8035047c962378410b3e38c1a2988bd60bd862100dc036146404f3fe9a4500dc11e3fb87d20aa80360138e62017c8e202c404f01781f6518403707d82aa0c2839600da01210898aa68089367dd9a2204299e900dc11e01781f60aa830a697839600d8c5e2ea885a5099416168889250d8f121f09df60138a0242186d605293f50c2c1f60aa855e5a742ab07d80360aa844e54242ab07d805e0aa969e04994610aac1f6017946e5a982aa07d805e00d946e5a9841639b9ce615f41271058461017c126017853a1f4811e72f83ae0038f0e1f0888a01386d60b8df8a02c405f049803614e87d20478ffa0e58c5e2ea885a01788d20eb88ea0b885f662a800e15a8f121f0804e42186d6052c14a02c42e30e5811e154979262a8bfa003414b7928149049c036047853a3fe81265a7811e3fe861a)))) (q (q (q (ReplayFast.packedGroup 6 0x43c0660bd8bd610785620ca84be1258ef6043417b053810a044808e0018ca2262817a6958bb610a800e228819f1768abe095417b0538112262810a0238006328806e00380b22289e061b0908a3958e9e6958bb609585da5428aa22ad84721949a2207d80d612a84c6113852a05e414f0238ca2053853201b414f04d808e0198ca202f806d04dc30e328814d04cc1120239a55044c08e06d820e042c08e07540bf431841e0bd8bd642883362c08c9a2988f3611e80be04c83c604284ea1d4827a1d98ef6069410b0cd81320bd856e2f58c9a2c083c60429cc64288f3602f8a6204485063a08ef61c587ba04d408f01986a2023997e202808f019808e0e18445023c446110819e21580663bc85421268f0e02c868e11f898a328800e33687aa2289e061f1908a3588e9e0ae808e1df419f0198f861114007001826e07540070c38066001826e09d819e06b87da7958e5a17b8c7632683be0d387da795932265a849a39c427709b997e202826f09b8006119426f001837e0018445083c84e24e41af0c3969e001830e3fd969a0c3837e11d4007067806632881b606b997e02c800609d82f67fb97d2113864e07dcca213c40073e18005069cc9a15b8f36069847a42880be36a8e1a260419f06781f665f84660df844507dcfe207d88560df998107dcff60cb98e5067c066328841210a854e15a40070018b022f4834e3bc8b361b2849a4548d8e067868d06dc0663f88856660854e20a41af019830e0c7854e10f41972159665044c1f6243406706b871201980a632881b6044826e083806e1f683ae5ac800e39685ee065844e3f49a21065c3261c48ba222d8586065420f09b80a62e881ae0b4806604483967bf81b61c4873e0838cda2948b2a0b6420f0e58ba2314831a1388bb248f8ab20839a0267a86b228d903909dc21a0c38ca2127426f06b81b6248411304481b721881af06d819a06b41b706b828e06d806609b83925ac9f9639687c109bc1ae0a38a2e11885a21cf81b6019821a0298ba20c38ca20e4839a113800e72f86e21dd84862db8f2a2a68ac2680908a09b9a5613c8e9e2e48276387439b328844e003891e1b8439306d81110a3cb2a06d846201980a62e8828e0b6c30e328969e01b859e06e800e12186e222d908e7a18a9a2b08ab244b91c267a86b2207897239686460e687a90a3c46206b836e05141b72ca828e06b846206d85a21cf8066328800e02c844e5ac9fd206e848622d8e5a3578e1d0a3c1ae06d873e0c384b506dc46206b80660298ca21108fe202c806e3e88bee0db800e06d9fee62b41b7328806e2e881ba12186e222d8776421908e2b08ab26819e4a44b99ee1ac8b2e2c78e5a24986463748dda1ea41af06b83fa33841af2ca8462151997e18a81ae1738462151806608680a62e8830e31480b262a81ba2a5864e0a388aa421908e7a181b6792912e47083922848a9a003826e67a9a02688881e1e39e263968646387847e1ae812a0b6462b06b85ce118854601980a6328859e02c9fd21ea997e06e8ba22a588aa4239e8606d912e47086b2003881e396864506bc5ce118806606b81ca11e85fa23f84aa1968e5a19f8ca211381d606e8a9622a8d4906bcb2a328806e11887f23b88ebe4b68f263718bee0cd85ce15180660298ca216780b200181ae65f8ba22a5864e0a388aa4219e8606d9e4a47086b22c78a122498a9a67a9a025298dc227c8a3a1fd45cf1188112151c30e3f8885659985461738b2a07580660298ba24c8985a4c9800e22d86e206d8ac265a878e65745cf3f88665151d98207281d5083c2c6421908a1b78e5608344e34728e5647186de4709e860e582c60c6903a2bc839d127c432240431f0c381d6215969d066cce21cf831d019c49e328806610a40b750e919a5064067127819a02980b6328830e31484b605183ae7cb800e1738e1e0c982c61f1876e1d08fa234f8066695407322d807112dd69a3fd969d127c19a1cf8ca2104856911dcfe25a8439311784520e44467213831d066c19a50f84137f080b1066c85602c8412118410f043841e06686821278329118c30e328890210c89027f888fd111c84e33844430c3843f5a88fe25a744130669461044c30e5a741032f591b604481010c3c0360c3801229b430f0c3873e0ce430f0c3801200d99510cec01211d430f21580121bc42cb2679985075d97a3fd997d074c89e1854147328806d00cc45e33d84523458efa1d740233c88975004c0121028901004c1d23288146008843e0048031074c0360088cf900cc4620744023051801232881d62ee80221f6837e0ce83b2104842a5ef80b27d2852600c886269582ca00380a612d830e3958466176441300480220fec37e0c7433b00480220df831e2488ff60cbc84e65e431f24e98e903cc7d60389c85031c0c65ae80f22b640230ce832e0758bba05180123148ca215a83fa6978022003859e0c884b61ec8e5628591ca67a97a238d8ab2680831e1ac4023328806e0b08bba314800e) (ReplayFast.packedGroup 6 0x479ca67359cca024850272640bf0ba941200384ae1f888b64f040af5338c6e04e815626e957e0569bf20b39f8e178406b51f806e52e94d622d84ae3e8806a0428092148406f003823252d406b3e8947e04e815655f815a6fc9f8e1788092003810a52d403f7fb803e1bb86da09e8396218819e3f798e500fdfee0778f9272f96b223f8f323ca883216c9bf2055803e01980e221885a63e99ccd019c862530403f4e882ea3e9823e773400700f89020018432019873a002801202b403f240800610c806600f9fee0314067240800a001843200f806a0049a4610c806631a80120df854e02981b22158fa225394dd01ac0121cf9fee0d09502167806a64e8a32694406b00388623e88842638403f002890200184320049a460028902001843200481b6002890200184320049fee23f88624dc806e09598e1001c06a240840a002806e00f80061fc836e7fb8a5204c813500fdfee01a800a00f800700180af691806721580ad00fc06a15a8902102800a00f806610f9695019c59e01b9a46019800e0b683862d38ce21eb84cd00fc06a240840a00f843e5a4403f00288623e7880201a859e15a806e02f800e00f88b60e1814e02940bf02f819901ac00a01a873e00180c22159a45030c73e65d406b240840a002842a01a83ae00181b6691406b0309fee003844e01a81ba2a488b6422908e3a7912e2e486466938e5a5ac8005030dfee003844e01a81ba2a488b6423912e1918e5a5ac800606d406b051800609d9661002d5de240816210980ce51d81be2f7806a3c98f720969f3a7fb841a4ec80e254788fe002813a0d68b161e480c21f595821ba874e57880d272a84fe72740c37309ca67348fbe18c9571002c90206f80ce058806a7fb842651d841a5478c8e4ec80e21018bde3c98f720969f3a55f80c25788f7e0349566002959e56e81ba4238f660e98c621e2904a56f824e090822e2828a1a2899c3e30240c30a98fca54794764ec80e204c8bde3c98f72324811207589de0aa95823c1801e30787d604385be21c80c20739c7d01ac902058841a10980ce51d88fe1a993b2003806a547851e559416313780cf06f89023c79fee058841a2f78f7200a80cd009c62e009416324081be03381ca1ce8431033c1be1cf9fee033959e03d9476559800e1f181d1033dfee06f89020f7825e0588bee3c7837e1cd863630b8f8e2c58d8a3a394a60dd929a03341bf06f820501ac06a56441bf240820214584261069fee06f95d9080c3ae7fb851603d84261069476080958e55a952222d82dd080d5665478232003415704e86c678b40b70e580e261680b665e402b2f7825a5ef853217e879a30d8b1600a8202788408f03898b65a98156698403b0448396218819e1ba803a02380a624c875d0c7cef215086ca3c888110bed43e21594610bac7ea1f19431031cc9e0d1810e3c987a23ae80c644042df1f186150a9cf222f98d350a1c8b622f98b5095c40a3279f9e1878f9272f8a2e0c096b2259858e26985ae16c85aa2de8f3241583aa7ec865e0a189520b7423f095823e22d9436218941d075c7fa7c99239034c8b227b406b51e957254981d61f188b6121908a3958e9e462852d014d7be3e38c3630b85fa3cd8c9a23d805201a8da20a980d23a38cae2a340270df85c215380250a7c1ba257419f03898f21fa819d0a3c03a42280a6395836106fc1be567427b7de945d055c39602dc1ba1fa80b5053c4ae0538c8e0e59a4a06e91da02290864238e5a3978e661f4904a44b9a1e278863e0558576434846e06085821fb99e22a68a8909dc8565a5426f1ff800615f426b3c485fd095d3c621893b908fd406218941508cc7ca083c4ae22d9da9077cf9200741a70c684b249383d902bc80a65d40732eb82c601c80ae06941535998396077815107ecfa243c41f722a88a261241eb510966a64298620e588b6054c4f65e9908a3958e9e07a815214b8b4e28041eb5398b9252b41df0e581de07a983a64194ca06e8bc6038899907ac8b661641df7ee9429075d57212b959106fd3b251d951e0f2956506dc85665d41b363f885664e41af07a802a077414f053989d069d3c6595963a03883222039f160da40af15688c202b407365298b601c96a5067d83663c81ba02dcbc626640430b18bae1568396478905a7a180b6476804105ec1be129416f4159cbd053c686516410b22d81f9010d40a23093bd00fc862638402f2809831007c04200b801e00f8109051c73e37e4137044833628b810e3c98eea30a87a209a82a904cc20208f41131c08661024c5aa024410f3c987e61e840bf02c81360e580060198ca27fb838604380be23f867e1b086ba10a800e1138a4a5ac81ba46684ae22d8e5a352410f01981360e18145042ca2e0a7403b1ba8792042803a1b9410b274858e16286ea05b808e1d6875e0be82ea3bd8331023c9d216281b228b848a12391f208c4007044830e5a7810a0238466053810a0238006328817a04c8bb6043842a00388a20c9819d)) (q (ReplayFast.packedGroup 6 0x569802a32480e231b855219b80960d38856218995201083b20288541025c0e2569866e0258ef203dc862010409753382621c78096437409b00180d20048622192806602696761e780e1026c06659d855239b99862e984c2667896e1059ce666389e65698c5e3228afe2f78cba19b8c1e3df816a3ed82be0c1817e0789952003861a0e883221a540673f9866d004c64a32383d2188802a02680e21548bde182866e3df8fe617795a6663839603d861a004886242180427dc91da0d988c200389d21fe923a61e859245484da01940f72f7860a6638afe32389361cb8422667998600389e625b8ba63c586fd026c55231b8e62186831a5338ad648382960a283d20f98b023248bde182866e3df8fe6569998e661999e1d58bc22d688da61e80f2179870612f838e0268042071848221382ae5f68d2e65440f317480b1038d5c200d99a5034c00616640cf11f875900fc03e04f40c700f9fb1030c03e05b40bf00f810102dc03e0aa40af00f8a39028c03e1e1409300f80fd023c03e2c1408700f8105020c03e020407300f818901bc03e028406b00f8e71019c03e27f405b00f8d19014c192576402f3cd845611783461e940270168036014800600992a200b88523c79cbe4a2405b0148006114845e4bb81163458cf60df8efd014c0064cf805a00d8051016c0064d280364aa40533f992a1010c04200198cd010c036560403f00f800700180b100fd34200d929900ecc721ab402f00d92a23fe929d00ad33e00d9295009d2ee00d9285004de4a1b7839e2838015001dfc2001400b0c88729001dfd200197920048006240802a109841a00280267ce8ebe00b831e029949258288224fb402f21896e1009c00a00a801200189ce1e5803d004c0065e4800e0018902004841a00989ce002802e7fb960a03e83220d49ea2218908a3d98e5649497965b696e23df808a0c784e639680a65da822e16d8361009c00a24080121068c9200b83520019fee00993ee5b6960a003803a00fc8565c5403b23f9cbe5ac867e2db8f0e39683960c881ba22d84862c6908a42385663a7904a779882e32c86d62a6877e093824a1f38d1e060957e5d6401300b800600287aa0d4890210c8012001803a1cf88565c4403b0018a4900bc006240802a109949100ac00609b87aa1cf8a49002d53a001c006240841a00e969e240800a0018426106802e7fb802a00e950a324803e2f79f3a3c98ebe51888220298c6e53385be2a68f263dc8f8612880e27fb88fe043867e0cf804206e895e40e404303898b660c82c21f580f273082fe3ef903e1759cd100fc39609e808e6958572069403b240800a001802e7fb802a106842600f803a065802a32480422f79f3a3c98f720968ebe0be88220298b023e1849a0168601010c31a09e806a038868606e903a422908e395904a0d88746093403b240800a001841a00b9fee00a803a1b68bde3c98f720758862590403b00b88fe19f80067fb8112240800a109802a00f831a00e8bde7ce8f263dc825a0758f065338a9a218942203898ee60b829e7ba403b00289020018426106802e7fb802a00f831a04c827a01a803a03888623f79eea0a398e500fc8467fb86ee2f78f263dc81d6019402b10684265ef83ae0148c1a2dc831200a803e010969e32c8a9a23f867e51883960389a561fa8bc612c899a41690661449e86412846a7f185c9010c196010885650f404321580b500fc846542402b3cd802a3dc402f00f8902001800a01b80720109fee106842600b8091010dfee240800a001803e01b807210684260038042021827901cdfee10986ee02f950901bc03e24080061068426324800a7fb806e01c8026024d69e024839669587ea06981f607a409351a82ea51093c650d94163c483a228040737fb841a1098c92009841a1098072021c00e1f18856054407310693c200394120ba83962808f12517406f0018902109950a0019fee240841a1098c9201b80272f78f1e11280263dc406f4e8800e51f88fe03d809201b94b900fdfee24080061068426002803e021873e00bc00e109841a5428bde32487c601c80a62c0831e19d80ae00b963a7fc96a500bc0e21f183960a19f724228e5614b835e2d382c200b40af4f0946e1249415021c0861bb86da09e808e00380e2225851e62c408703d808600398aa1f1820e5a7408754494da520823252f403f7fb803e1cf800e010c902002800602f8bde1068c921f18042021963621881fa029831e60b40873248bde02f87c60388086106842602b80c1021c0866a28675030dff25a840431f193c201080a62c08676083941102fcbde106842632493a251f94b600380af23f81ba02488b60a09b1219d409312b81ba22d9d423e9854a76d8266171852100fdfee24080061068426002803e1bb86da09e839601a800e14788b60699a5901ac63a629403f240800a0018426106803e7fb81de72f96b223f80f62db8f3201a80be038800e3e887c67fb8902001841a109800a48b80a631b80ae) (ReplayFast.packedGroup 6 0x13806e04280b5022cc6e39a8089030c00a013806e02d80c2042c0963fe800601640cb20d8101030c00a16e804d023c08e045408704d8aba01fd5ba00d80c9007c0b6087808601f811200780c1021c21e3f7810a043801e04c40070018085033c006033413b001866904dc0061884133001831504bc006267412700187b5048c0061b4411f001842d045c00666741130019991043c00653e410b00195b1041c00661e4103001967503fc00666f40ef00199a503ac006654401f2ae801d039cf360d194a5038d4a202a409b55f8045017c292008805d000cf9213e883a0ed9de60b89cbe0138b6e00084d5011c00602695a6001809a01199c1035c006013806e14e40472158045032c006663409b19e8099011c04602540c300194f502fc006670407f00195ad011c00601f804602f407300180fd011c0c201380ae72f8006188855e01b861e0ec8b962de8f3672081aa011807256980063e480aa13e983e03994b27da829a4199872412860673b986d01cc00613e987d011c06e02d80063cd85ea188855e01b804602780ea03b813a1a186d272d404700185ea2e59c822db8622157806e18780aa5ac804601c867e06394ce48580ca08740470018f323cd8f0e157806e1878dae0119e8253b95a619a82623d6821d01cca2e01c81ee3cd8f3215540cb00195a6004860e66340c303080060498f3e085861e25981e626940c3001807e02fd97601b80fe65e407f001830e01f8ffe565407f001830e328873e01f40af3fe809b00180b602f806e02b8ffe02640bf1cf80b7001853902bc03602b95e600d806e57540af328804d02ac0e20019985022c0062f28c6e483842e0328706022401f0b1801d022cbca31b94ce483808a0a580f1027c00617d40030008cb9015c00601540735ac8072187404f001804d025c00619b405b00195a5011c0460168525023c03656f405b3538059022ccb20a28cb9021c0361ad9951015c0d20c395a5013c056013407338880c1015c056019c73e01b8006026859600d80662159951019c00601b809a1bc8595017c2d2087405301b8009008caa602a401f0608c661a284ba24a8655000ca2e3e483020e08c9a00189c2027805e13e82e220e86fa30c96b2242870e0008022025808a19c80660a284ca007806e3c784362fb82a1007c00672f8b6e32c804d000dcbe0018f92027843a10b96b23e4809e001805e0358b8e2e5806e0b886fa28b890a1c38e8213e89c20e085ea00780862bb8dea28180ae01c80361d2805200040732bb8a0637a807200082ca14e40031c49d9a7709dd60008fa60f040872f8883a0c0957e0219e520bb82f65aa851a06189d501cc8a666f401f28b8f9200783021c2807202d808e02f9dde09c40ab31981820a4820a0ae916e02a40ff3fe995101bc02a01b40e300d95b500ac00600a40a702980e103ecaae05e402715b8025016c45e3ab8059039d86a03994b103bc9be1d283ea14f94f100cc03200940eb03b80e9035ccb208d8cbd02cc6ea02c40cf59283ae597409b02695d6568884a566409b00d994e21599b5004c006186400b001809a033967633e859a0028011033c09a569833a005409b19280ce3fc8099033c64a3fc800a03440b303380b100fc03e02c401f00780b102ec6be02c40b709480b102bc0ae02c40a321980b1027c35602c409706b80b1024c09202c408f02380b1012c04a02c408702180b1022c97a02c407304b80b1019c07202c404716380b1008c6aa02c401700180d2026800b192821a00283d201995a619b85522f7809666380b20058022038823a037999e0608f7e0228fa23e98e5a076822e6614023533920e098871e10b82f2437401701995a666383960f48ebe005809e0f4806656983966638ebe00580de6678bde00a80e2008906e41d9e861de91da011800e66183363c9898e21c40233af998e0608bde0e590fe21582d23e9995201080223b88eee32c8c1e07699860a980b5025c5522f7866e002864a01995a60f4821a31c957e11a921632e99866678a9a10b896e1bd915a46480963af809e0388afe2e9861208482ba0039cb2428409f0e180f5025c21a0f48bde32e842e0e587f200381222e980e21c880f5008c1822a6822a5fc88866674017086861a10b809e48380e1002c64a019967615495a60258c5e00294ee41c8f020ff8c722a681aa19b998e06080ba03582464118fa61b7917228a81a230090c9002cbde56980963178b122bf864a322821a2eb80a2661957e66380226678aa6279800a37682260038f160c880fa395877a2d8836220f801503ec18203e400b2798aa656981820b18c5e17d800a03ed1764b48a29002cbae395877a00283ce2c9402355f8bde3248ace21c838a08b9e2e25c8c1207f83ee3a9869e20180228008dda0ee86d211640a30b18bde3178986028999e11a998e0c281821a28aba0888c0245d8a21028c0e60b18bae2bf8aae25b80a20038f263da8ebe057919e4598a8648740a33228f160c88e3e1a44097))) (q (q (ReplayFast.packedGroup 5 0x585a2002401700d80e9001c00600d80ea004811e01581ba0e5800e00d86ea00e807e060801602c82ba43f906e7a190da40e83d63cd810d005c05617a809e048868674d801a7424007001808d004c006023800e004804e2c08bca00280e601140130138052003804e0048c722b2800a00b80460058bda7898b2e0398e7a2c2807600f4013003804e004800a005c3463cd802e0118bda25c853620580e625f8d522c2806a7314013005801200380320ad804e00884c20d185ea009801e3cd804605c8bda25c8402018897e07c9e3a0208e2d007c05600780aa78b822e031869e201811a206401f00d801d00cc00e0138012005802201e82b215e8009008c3462f8840e052871a43183f20bb80c63718031005c04e0198c3a30782e613440130038906002400701380163248a5a00385ea00180462f683463cd85fa0b58c1a30b8c3e0de4007025800603280de0154007002807e026805601f802a01b80b60328006004811e23180e1001c00e0088e5a21d8005008c00e0cd805603281c201f809600d957e02a80da4638f667b880ea09f80f5003c04e0038056002808601b80b600880aa01180fa0324023003800a01b80b601c808601581c20228396121826a421908e027917240d802255f807d008c12a015800a01b8be2319818201780220a485f201082ba012408b01c80360fd8101021c07200d808602a81160138ace3c0804e002807202180aa2fa80360458ace01b80b6003802a17a80ca0e5826a027812a18988163759e2e11a94ce1a6408700280720138be2261803601b804602d805600381160328f1206e83960c988b60f8826a421908a423809e1b79e4a3a7904a0218042049877e022846a01f408b1c990fd021c09601b80b62f8870a11a80863e48005021c02a015803601f8086060850a09280ee19f8c6e02280f101cc00a004804e01b80b600d802a00380a20c880960dc80ee31b920e047804655f88262158071028c00e00487be1f380fd005cca2005409319e805202d408b2f28c9231b8165019c046002405704d802b002802a03280460258e6e0348ffe015402b028808a025800a035801201980c201f802a01384ee24d872e21a8a9a02380aa029896e143809204b40a3025800a02b80420258862016408b0228096019c0661dc408b025805a03d80a202983520f4808a01340670198009028c10a01683960c68096030800a035886201083520dc90be04e8176270834a3cd80ba05080a1042c00a) (ReplayFast.packedGroup 1 0x8006041400302f800203a885601640030008009001c05a0138096215802a00180f60254007004800e1da803600180ce00240070038006)) (ReplayFast.packedGroup 0 0x138092))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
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
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1595:=zl 30 0 [31,28,26,14,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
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
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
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
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  intro h16 h22 h30 h56 h64 h78 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u94 := (R u30 (m.sepC 29 (by decide)) 30)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27061 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z776 u95 95),(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1466,(R (R (R (zp true [21,35,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1466,Z1466⟩,⟨bk45.1.2.1.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z175,(zb 26 2 (by decide)),Z175,Z175⟩,⟨Z993,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z993,Z993⟩,⟨(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128)⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z347,(zb 54 0 (by decide)),Z347,Z347⟩,⟨Z1154,(zp true [14,19,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1939,(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1939,Z1939⟩,bk49.2.2.1.2.1⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1293,(zp true [19,26,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,18] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 7 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1518 u95 95),(zp true [22,26,38] [] 0 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2328 109),(R (zp false [30,53] [46] 0 1 (by decide)) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z194,(zb 33 0 (by decide)),Z194,Z194⟩,⟨Z1019,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u126 126),Z1019,Z1019⟩,⟨Z1771,(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1771,Z1771⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [6,18,30] [] 0 0 (by decide)) u95 95),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z374 u16 16),(zb 62 0 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1172,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1172,Z1172⟩,⟨Z1990,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1990,Z1990⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1322,(zp true [19,35,37] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2205,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2205,Z2205⟩,(m.sepC 59 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 14 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z922,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z922,Z922⟩,⟨Z1576,(zp true [22,31,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,6,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z262,(zb 38 1 (by decide)),Z262,Z262⟩,⟨Z1071,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1071,Z1071⟩,⟨Z1833,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1833,Z1833⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z392,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z392,Z392⟩,⟨Z1206,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1206,Z1206⟩,⟨Z2038,(zp false [3,20] [46] 0 1 (by decide)),Z2038,Z2038⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (R (zp true [55,61] [16] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1384,(zp true [19,47,59] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk45.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 20 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z962,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z962,Z962⟩,⟨Z1592,(zp true [25,28,37] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R Z2486 u128 128),(R (R (zp false [3,27,30] [] 0 0 (by decide)) u92 92) u95 95),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z310,(zb 47 0 (by decide)),Z310,Z310⟩,⟨Z1133,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1133,Z1133⟩,⟨Z1879,(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1879,Z1879⟩,⟨Z2662,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z2662,Z2662⟩⟩,⟨⟨Z471,(zp true [19,47] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1241,(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1241,Z1241⟩,⟨Z2067,(zp false [5,17] [46] 0 1 (by decide)),Z2067,Z2067⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z676,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z676,Z676⟩,⟨Z1420,(R (zp true [21,25,41] [] 0 0 (by decide)) u22 22),Z1420,Z1420⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 62 0 [58,54,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z811,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z811,Z811⟩,⟨(R u30 Z1470 30),(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨bk109.1.2.2.2.2.1,(zp false [24,33] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z181,(zb 27 2 (by decide)),Z181,Z181⟩,⟨Z999,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u95 95),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z351,(m.conC 9 (by decide)),Z351,Z351⟩,⟨Z1158,(zp true [14,19,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1955,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1955,Z1955⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z512,(zp true [28,35] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1307,(zp true [19,28,47] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2155,(R (zp false [6,30] [40] 1 0 (by decide)) u95 95),Z2155,Z2155⟩,bk43.2.2.2.1.2.1⟩⟩,⟨⟨⟨Z35,(zb 9 0 (by decide)),Z35,Z35⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u30 Z1526 30),(zp true [22,28,31] [] 0 0 (by decide)),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨bk45.2.1.2.2.2.2,(zp false [33,57] [46] 0 1 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 33 4 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R Z1036 u92 92),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1776,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1776,Z1776⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [9,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z379 u16 16),(zb 62 5 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1178,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1178,Z1178⟩,⟨Z1994,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1994,Z1994⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120) u126 126)⟩,⟨⟨Z565,(zp true [35,41] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1343,(zp true [19,35,59] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 14 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z929,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z929,Z929⟩,⟨Z1580,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u95 95),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z285,(zb 41 0 (by decide)),Z285,Z285⟩,⟨Z1083,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1083,Z1083⟩,⟨Z1850,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z397,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z397,Z397⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2047,(R (zp false [3,30] [46] 0 1 (by decide)) u95 95),Z2047,Z2047⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩,⟨⟨Z618,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),Z618,Z618⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 20 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z970,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z970,Z970⟩,⟨Z1625,(R (zp true [25,31,61] [] 0 0 (by decide)) u126 126),Z1625,Z1625⟩,⟨bk49.1.1.1.1.1,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z323,(zb 47 5 (by decide)),Z323,Z323⟩,⟨(R Z1142 u94 94),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1886,(zp true [35,38,47] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2669,(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z478,(R (zp true [21,25] [32] 0 0 (by decide)) u22 22),Z478,Z478⟩,⟨(R Z1252 u120 120),(zp true [19,22,38] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2082,(zp false [5,24] [46] 0 1 (by decide)),Z2082,Z2082⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨Z724,(zp true [7,19,26] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1425,(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),Z1425,Z1425⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,51] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z821,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z821,Z821⟩,⟨Z1477,(R (R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u22 22) u56 56) u120 120) u126 126),Z1477,Z1477⟩,⟨bk109.2.1.1.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z185,(zb 29 2 (by decide)),Z185,Z185⟩,⟨Z1003,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z356,(zb 57 2 (by decide)),Z356,Z356⟩,⟨Z1162,(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1162,Z1162⟩,⟨Z1965,(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1965,Z1965⟩,bk113.2.2.1.2.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u30 Z1312 30),(zp true [19,31,35] [] 0 0 (by decide)),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2177,(zp false [6,53] [46] 0 1 (by decide)),Z2177,Z2177⟩,bk107.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 11 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z883,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z883,Z883⟩,⟨(R u30 Z1538 30),(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨bk45.2.1.2.1.2.1,(zp false [51,54] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 35 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1041 u92 92),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1781,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z383,(zp true [7,31] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1186,(zp true [14,28,47] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2006,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(zp true [19,37,62] [] 0 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2225 43),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z88,(zb 17 2 (by decide)),Z88,Z88⟩,⟨Z933,(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),Z933,Z933⟩,⟨Z1584,(zp true [22,47,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2435,(zp false [3,17,39] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨(R Z297 u78 78),(zb 41 5 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1093,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨Z1859,(zp true [31,38,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,30,51] [] 0 0 (by decide)) u95 95),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [13,61] [16] 1 0 (by decide)) u78 78) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1228,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1228,Z1228⟩,⟨Z2051,(zp false [3,39] [46] 0 1 (by decide)),Z2051,Z2051⟩,bk49.2.2.2.1.1⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R Z1411 u92 92) u95 95),(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u64 (R u30 (zu 61 0 [63,57,29] (by decide)) 30) 64)⟩⟩,⟨⟨⟨Z158,(zb 23 2 (by decide)),Z158,Z158⟩,⟨Z983,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z983,Z983⟩,⟨Z1630,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1630,Z1630⟩,⟨(R u49 Z2505 49),(zp false [3,33,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z334,(zb 51 2 (by decide)),Z334,Z334⟩,⟨(R Z1146 u94 94),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1890,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1890,Z1890⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120)⟩,⟨⟨Z485,(zp true [22,31] [32] 0 1 (by decide)),Z485,Z485⟩,⟨Z1278,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1278,Z1278⟩,⟨Z2093,(zp false [5,33] [46] 0 1 (by decide)),Z2093,Z2093⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R Z749 u16 16),(zp true [7,19,38] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1431,(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1431,Z1431⟩,⟨bk107.2.1.2.2.1.2,(zp false [23,24] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u64 (zu 63 0 [62,61,47] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 5 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z825 u78 78),(zp true [7,26,59] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (zp true [22,25,61] [] 0 0 (by decide)) u126 126),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [30,33] [46] 0 1 (by decide)) u95 95),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z189,(zb 30 2 (by decide)),Z189,Z189⟩,⟨Z1008,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1755,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨bk49.1.2.2.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z363,(m.conC 8 (by decide)),Z363,Z363⟩,⟨Z1166,(zp true [14,22,47] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1981,(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1981,Z1981⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u22 22) u56 56)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u30 Z1318 30),(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2201,(R (zp false [9,30] [46] 0 1 (by decide)) u95 95),Z2201,Z2201⟩,bk107.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 13 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z906 u22 22),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u30 (R Z1545 u22 22) 30),(zp true [22,31,38] [] 0 0 (by decide)),(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,5,9] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z244,(zb 37 1 (by decide)),Z244,Z244⟩,⟨(R Z1065 u22 22),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2575,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z388,(zp true [11,31] [32] 0 1 (by decide)),Z388,Z388⟩,⟨(R Z1195 u95 95),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2020,(zp false [3,9] [46] 0 1 (by decide)),Z2020,Z2020⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1362,(zp true [19,38,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 18 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z957,(zp true [11,22,31] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1588,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨(R Z2482 u128 128),(zp false [3,20,39] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z304,(zb 44 1 (by decide)),Z304,Z304⟩,⟨Z1125,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1125,Z1125⟩,⟨Z1867,(zp true [31,47,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2648,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,19] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1233,(R (zp true [19,21,26] [] 0 0 (by decide)) u22 22),Z1233,Z1233⟩,⟨Z2058,(zp false [3,57] [46] 0 1 (by decide)),Z2058,Z2058⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1416,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1416,Z1416⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,53] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩⟩,⟨⟨⟨Z162,(zb 24 1 (by decide)),Z162,Z162⟩,⟨Z988,(zp true [11,31,59] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u64 (R u30 Z1638 30) 64),(zp true [25,59,62] [] 0 0 (by decide)),(R u64 (R u30 Z1638 30) 64),(R u64 (R u30 Z1638 30) 64)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z341,(zb 53 1 (by decide)),Z341,Z341⟩,⟨Z1150,(zp true [14,19,28] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨bk109.1.1.2.1.1,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z500,(zp true [26,28] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1284,(zp true [19,26,38] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨(R Z2099 u120 120),(zp false [5,54] [46] 0 1 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z772,(zp true [7,19,59] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1435,(R (zp true [21,28,59] [] 0 0 (by decide)) u22 22),Z1435,Z1435⟩,⟨bk45.1.2.2.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 0 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z808,(zp true [7,22,25] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R u30 Z1467 30),(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨bk45.2.1.1.2.2.2,(zp false [23,57] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z176,(zb 26 4 (by decide)),Z176,Z176⟩,⟨Z994,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z994,Z994⟩,⟨(R (R (R Z1675 u94 94) u95 95) u128 128),(zp true [26,28,59] [] 0 0 (by decide)),(R (R (R Z1675 u94 94) u95 95) u128 128),(R (R (R Z1675 u94 94) u95 95) u128 128)⟩,⟨bk113.1.2.1.1.1,(zp false [5,9,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z348,(zb 54 1 (by decide)),Z348,Z348⟩,⟨Z1155,(zp true [14,19,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1943,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1943,Z1943⟩,bk49.2.1.2.2.1⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1304,(zp true [19,28,31] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,20] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 7 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,28,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u30 Z1522 30),(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 33 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1022,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨Z1772,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1772,Z1772⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z375 u16 16),(m.conC 6 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1173,(zp true [14,26,28] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1991,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1991,Z1991⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u30 Z1325 30),(zp true [19,35,38] [] 0 0 (by decide)),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2206,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z2206,Z2206⟩,(zu 59 0 [58,51,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 14 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z924,(zp true [11,19,26] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1577,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R Z272 u22 22),(zb 38 2 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1072,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),Z1072,Z1072⟩,⟨Z1837,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1837,Z1837⟩,⟨bk49.2.1.1.1.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z393,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z393,Z393⟩,⟨Z1207,(zp true [14,38,62] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2041,(zp false [3,23] [46] 0 1 (by decide)),Z2041,Z2041⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨(R Z615 u92 92),(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1385,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1385,Z1385⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,33] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 20 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z967,(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),Z967,Z967⟩,⟨Z1594,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1594,Z1594⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z315,(zb 47 1 (by decide)),Z315,Z315⟩,⟨Z1134,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1134,Z1134⟩,⟨Z1882,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1882,Z1882⟩,⟨Z2663,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z2663,Z2663⟩⟩,⟨⟨Z472,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),Z472,Z472⟩,⟨Z1244,(zp true [19,22,26] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2076,(zp false [5,18] [46] 0 1 (by decide)),Z2076,Z2076⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R u30 Z677 30),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1421,(R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1421,Z1421⟩,⟨bk43.2.2.1.1.1,(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z812,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z812,Z812⟩,⟨(R u30 Z1471 30),(R (R (zp true [21,41,61] [] 0 0 (by decide)) u22 22) u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [27,30] [46] 0 1 (by decide)) u92 92) u95 95),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z182,(zb 27 3 (by decide)),Z182,Z182⟩,⟨Z1000,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1000,Z1000⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [26,31,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z352,(zb 56 2 (by decide)),Z352,Z352⟩,⟨Z1159,(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),Z1159,Z1159⟩,⟨Z1956,(zp true [38,41,59] [] 0 0 (by decide)),Z1956,Z1956⟩,bk113.2.2.1.1.1⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [28,37] [32] 0 1 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u30 Z1308 30),(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2174,(R (zp false [6,30] [46] 0 1 (by decide)) u95 95),Z2174,Z2174⟩,bk43.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 9 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u30 Z1529 30),(zp true [22,28,38] [] 0 0 (by decide)),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨bk45.2.1.2.2.1,(zp false [39,51] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 33 5 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1037 u92 92),(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u22 22) u56 56) u78 78) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1778,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1778,Z1778⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z380,(zp true [7,19] [16] 0 0 (by decide)),Z380,Z380⟩,⟨Z1180,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1180,Z1180⟩,⟨Z1995,(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1995,Z1995⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120) u126 126)⟩,⟨⟨Z573,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z573,Z573⟩,⟨Z1353,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1353,Z1353⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 14 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z930,(zp true [11,19,59] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1581,(zp true [22,38,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z289,(zb 41 1 (by decide)),Z289,Z289⟩,⟨Z1089,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1089,Z1089⟩,⟨Z1853,(zp true [31,37,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z399,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),Z399,Z399⟩,⟨(R (R Z1224 u22 22) u56 56),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2048,(zp false [3,39] [40] 0 0 (by decide)),Z2048,Z2048⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,54] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨Z141,(zb 22 3 (by decide)),Z141,Z141⟩,⟨Z979,(zp true [11,26,59] [] 0 0 (by decide)),Z979,Z979⟩,⟨(R u30 Z1626 30),(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z328,(zb 48 0 (by decide)),Z328,Z328⟩,⟨(R Z1143 u94 94),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1887,Z1887⟩,⟨Z2670,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z2670,Z2670⟩⟩,⟨⟨Z480,(R (zp true [21,28] [32] 0 1 (by decide)) u22 22),Z480,Z480⟩,⟨Z1254,(zp true [19,22,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2084,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z2084,Z2084⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨(R Z746 u16 16),(zp true [7,19,28] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1427,(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),Z1427,Z1427⟩,⟨bk107.2.1.2.1.1,(zp false [20,53] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 6 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z822,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Z822,Z822⟩,⟨Z1509,(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1509,Z1509⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z186,(zb 29 3 (by decide)),Z186,Z186⟩,⟨Z1004,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨Z1731,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1731,Z1731⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z357,(zb 57 3 (by decide)),Z357,Z357⟩,⟨Z1163,(zp true [14,22,26] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1966,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1966,Z1966⟩,bk113.2.1.2.2.2.2⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u30 Z1313 30),(zp true [19,31,37] [] 0 0 (by decide)),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2178,(zp false [6,54] [46] 0 1 (by decide)),Z2178,Z2178⟩,bk107.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 11 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z898,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z898,Z898⟩,⟨(R u30 (R Z1540 u22 22) 30),(zp true [22,28,62] [] 0 0 (by decide)),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨bk45.2.1.2.1.1,(zp false [51,57] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 35 3 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1042,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1042,Z1042⟩,⟨Z1782,(zp true [28,38,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z384,(zp true [7,35] [32] 0 1 (by decide)),Z384,Z384⟩,⟨Z1187,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1187,Z1187⟩,⟨Z2012,(zp false [23] [40,46] 0 1 (by decide)),Z2012,Z2012⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(zp true [19,38,47] [] 0 0 (by decide)),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 17 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z934,(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),Z934,Z934⟩,⟨Z1585,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1585,Z1585⟩,⟨(R Z2457 u16 16),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z299 u78 78),(zb 42 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1094,(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1094,Z1094⟩,⟨Z1862,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1862,Z1862⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,23,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1229,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1229,Z1229⟩,⟨Z2053,(zp false [3,51] [46] 0 1 (by decide)),Z2053,Z2053⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1412 u95 95),(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [18,30] [46] 0 1 (by decide)) u95 95),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (R u30 (zu 61 0 [63,53,29] (by decide)) 30) 64)⟩⟩,⟨⟨⟨Z159,(zb 23 3 (by decide)),Z159,Z159⟩,⟨Z984,(zp true [11,28,59] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R u64 Z1632 64),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.1.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z335,(zb 51 3 (by decide)),Z335,Z335⟩,⟨(R Z1147 u94 94),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨Z488,(zp true [22,47] [32] 0 1 (by decide)),Z488,Z488⟩,⟨Z1279,(zp true [19,26,28] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R Z2096 u120 120),(zp false [5,39] [46] 0 1 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z750,(zp true [7,19,41] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1432,(R (zp true [21,28,31] [] 0 0 (by decide)) u22 22),Z1432,Z1432⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 5 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z826 u78 78),(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),(zp true [22,25,62] [] 0 0 (by decide)),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk109.1.2.1.2.1,(R (zp false [30,39] [46] 0 1 (by decide)) u95 95),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z190,(zb 30 3 (by decide)),Z190,Z190⟩,⟨Z1009,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨Z1756,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1756,Z1756⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z365,(m.conC 0 (by decide)),Z365,Z365⟩,⟨Z1167,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1167,Z1167⟩,⟨Z1982,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1982,Z1982⟩,(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u22 22) u56 56)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u30 Z1319 30),(zp true [19,31,59] [] 0 0 (by decide)),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2202,(zp false [9,33] [46] 0 1 (by decide)),Z2202,Z2202⟩,bk107.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 13 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z907,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z907,Z907⟩,⟨Z1573,(zp true [22,31,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.2.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z247,(zb 37 2 (by decide)),Z247,Z247⟩,⟨(R Z1067 u22 22),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z389,(zp true [11,35] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R Z1196 u95 95),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2021,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z2021,Z2021⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z592,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z592,Z592⟩,⟨Z1365,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1365,Z1365⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 18 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z958,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z958,Z958⟩,⟨Z1589,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1589,Z1589⟩,⟨Z2483,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z2483,Z2483⟩⟩,⟨⟨Z307,(zb 44 2 (by decide)),Z307,Z307⟩,⟨Z1127,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1127,Z1127⟩,⟨Z1875,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z1875,Z1875⟩,⟨(R Z2650 u56 56),(R (zp false [18,30,53] [] 0 0 (by decide)) u95 95),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z455,(zp true [14,26] [32] 0 0 (by decide)),Z455,Z455⟩,⟨Z1235,(R (zp true [19,21,28] [] 0 0 (by decide)) u22 22),Z1235,Z1235⟩,⟨Z2060,(zp false [5,6] [46] 0 1 (by decide)),Z2060,Z2060⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,14,19] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1417,(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),Z1417,Z1417⟩,⟨bk43.2.1.2.2.2.2,(zp false [18,54] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u64 (zu 62 0 [63,58,54] (by decide)) 64)⟩⟩,⟨⟨⟨Z164,(zb 24 2 (by decide)),Z164,Z164⟩,⟨Z989,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z989,Z989⟩,⟨(R u64 (R u30 Z1640 30) 64),(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),(R u64 (R u30 Z1640 30) 64),(R u64 (R u30 Z1640 30) 64)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z343,(zb 53 2 (by decide)),Z343,Z343⟩,⟨Z1151,(zp true [14,19,31] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z501,(zp true [26,31] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1286,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1286,Z1286⟩,⟨(R Z2100 u120 120),(zp false [5,57] [46] 0 1 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R Z773 u95 95),(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1436,(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1436,Z1436⟩,⟨bk45.1.2.2.1.1,(zp false [23,39] [46] 0 1 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z809,(zp true [7,22,26] [] 0 0 (by decide)),Z809,Z809⟩,⟨(R u30 Z1468 30),(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2312 45),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z177,(zb 27 0 (by decide)),Z177,Z177⟩,⟨Z997,(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z997,Z997⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z349,(zb 54 2 (by decide)),Z349,Z349⟩,⟨Z1156,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1156,Z1156⟩,⟨Z1947,(zp true [37,59,62] [] 0 0 (by decide)),Z1947,Z1947⟩,bk113.2.2.1.2.1⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1305,(zp true [19,28,37] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 7 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,31,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u30 Z1523 30),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨bk45.2.2.1.1.1,(R (zp false [30,57] [46] 0 1 (by decide)) u95 95),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 33 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1025,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),Z1025,Z1025⟩,⟨Z1774,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk113.1.2.2.1.1,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z377 u16 16),(zb 62 3 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1175,(zp true [14,26,31] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1992,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1992,Z1992⟩,(R (R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120) u126 126)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,62] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1341,(zp true [19,35,47] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 14 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z926,(zp true [11,19,28] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1578,(zp true [22,37,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,9,30] [] 0 0 (by decide)) u95 95),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z276,(zb 38 3 (by decide)),Z276,Z276⟩,⟨Z1076,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1076,Z1076⟩,⟨Z1838,(zp true [31,35,62] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z394,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z394,Z394⟩,⟨Z1209,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1209,Z1209⟩,⟨Z2043,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z2043,Z2043⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩,⟨⟨(R Z616 u92 92),(R (R (R (zp true [55,61] [32] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1400,(zp true [19,47,62] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 20 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z968,(zp true [11,26,28] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1595,(R (zp true [25,28,61] [] 0 0 (by decide)) u126 126),Z1595,Z1595⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z318,(zb 47 2 (by decide)),Z318,Z318⟩,⟨Z1137,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1137,Z1137⟩,⟨Z1884,(zp true [31,59,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2664,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2664,Z2664⟩⟩,⟨⟨Z475,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),Z475,Z475⟩,⟨(R Z1250 u120 120),(zp true [19,22,28] [] 0 0 (by decide)),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2077,(zp false [5,20] [46] 0 1 (by decide)),Z2077,Z2077⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u30 Z688 30),(R (zp true [7,19,21] [] 0 0 (by decide)) u22 22),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1422,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u22 22) u126 126),Z1422,Z1422⟩,⟨bk107.2.1.2.1.2.2,(zp false [20,33] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 0 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z813,(zp true [7,22,62] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R u30 Z1474 30),(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨bk109.2.1.1.1.1,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z183,(zb 29 0 (by decide)),Z183,Z183⟩,⟨Z1001,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,31,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 Z2521 113),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z353,(zb 57 0 (by decide)),Z353,Z353⟩,⟨Z1160,(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),Z1160,Z1160⟩,⟨Z1959,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z1959,Z1959⟩,bk113.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.1.1,(zp true [28,41] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1309,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1309,Z1309⟩,⟨Z2175,(zp false [6,39] [46] 0 1 (by decide)),Z2175,Z2175⟩,bk107.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 11 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u30 Z1531 30),(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨bk45.2.1.2.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 35 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1039 u92 92),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1779,(zp true [28,31,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,33,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z381,(zp true [7,19] [32] 0 0 (by decide)),Z381,Z381⟩,⟨Z1181,(zp true [14,26,62] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1996,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z1996,Z1996⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z579,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z579,Z579⟩,⟨(R (R Z1354 u92 92) u94 94),(zp true [19,37,59] [] 0 0 (by decide)),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk43.1.2.2.1.2.2,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u95 95),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 17 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z931,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z931,Z931⟩,⟨Z1582,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨(R Z294 u78 78),(zb 41 2 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1090,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1090,Z1090⟩,⟨Z1856,(zp true [31,38,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z400,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),Z400,Z400⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z2049,(zp false [3,39] [40] 1 0 (by decide)),Z2049,Z2049⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R (R Z1409 u92 92) u95 95),(zp true [19,59,62] [] 0 0 (by decide)),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u107 Z2241 107),(zp false [18,20] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨Z146,(zb 23 0 (by decide)),Z146,Z146⟩,⟨Z980,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z980,Z980⟩,⟨(R u30 Z1627 30),(R (zp true [25,41,61] [] 0 0 (by decide)) u126 126),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z329,(zb 51 0 (by decide)),Z329,Z329⟩,⟨Z1144,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1144,Z1144⟩,⟨Z1888,(zp true [35,41,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2674,(R (zp false [30,33,54] [] 0 0 (by decide)) u95 95),Z2674,Z2674⟩⟩,⟨⟨Z483,(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),Z483,Z483⟩,⟨Z1275,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1275,Z1275⟩,⟨Z2086,(R (zp false [5,30] [40] 1 0 (by decide)) u95 95),Z2086,Z2086⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩,⟨⟨(R Z747 u16 16),(zp true [7,19,31] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1429,(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),Z1429,Z1429⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 3 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z823,(zp true [7,26,28] [] 0 0 (by decide)),Z823,Z823⟩,⟨Z1510,(zp true [22,25,37] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.2.1.1.1.2,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z187,(zb 30 0 (by decide)),Z187,Z187⟩,⟨Z1006,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨Z1742,(zp true [26,38,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z359,(m.conC 2 (by decide)),Z359,Z359⟩,⟨Z1164,(zp true [14,22,28] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1967,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1967,Z1967⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u30 Z1314 30),(zp true [19,31,38] [] 0 0 (by decide)),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2197,(zp false [9,20] [46] 0 1 (by decide)),Z2197,Z2197⟩,bk107.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 11 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z904 u22 22),(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u30 (R Z1541 u22 22) 30),(zp true [22,31,35] [] 0 0 (by decide)),(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨bk45.2.2.1.2.1,(zp false [53,54] [46] 0 1 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 36 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1063 u22 22),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1784,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1784,Z1784⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z385,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z385,Z385⟩,⟨Z1190,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1190,Z1190⟩,⟨Z2017,(zp false [3,5] [46] 0 1 (by decide)),Z2017,Z2017⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨Z589,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z589,Z589⟩,⟨Z1360,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1360,Z1360⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 17 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z936,(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z936,Z936⟩,⟨Z1586,(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1586,Z1586⟩,⟨Z2476,(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),Z2476,Z2476⟩⟩,⟨⟨Z300,(zb 42 2 (by decide)),Z300,Z300⟩,⟨Z1122,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1122,Z1122⟩,⟨Z1863,(zp true [31,41,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [18,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1230,(R (zp true [19,21,22] [] 0 0 (by decide)) u22 22),Z1230,Z1230⟩,⟨Z2054,(zp false [3,53] [46] 0 1 (by decide)),Z2054,Z2054⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1414,(R (zp true [21,22,28] [] 0 0 (by decide)) u22 22),Z1414,Z1414⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,39] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u30 (zu 61 0 [57,53,29] (by decide)) 30)⟩⟩,⟨⟨⟨Z160,(zb 23 4 (by decide)),Z160,Z160⟩,⟨Z985,(zp true [11,31,35] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u64 Z1634 64),(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z336,(zb 51 5 (by decide)),Z336,Z336⟩,⟨Z1148,(zp true [14,19,22] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨bk45.1.2.1.1.1,(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨Z495,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z495,Z495⟩,⟨Z1281,(zp true [19,26,31] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2097,(zp false [5,51] [46] 0 1 (by decide)),Z2097,Z2097⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z752,(zp true [7,19,47] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1433,(R (zp true [21,28,41] [] 0 0 (by decide)) u22 22),Z1433,Z1433⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 5 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z827 u78 78),(zp true [7,26,62] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1516 u94 94) u95 95),(zp true [22,26,28] [] 0 0 (by decide)),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk109.1.2.1.1.2,(R (zp false [30,51] [46] 0 1 (by decide)) u95 95),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z192,(m.conC 5 (by decide)),Z192,Z192⟩,⟨Z1016,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1016,Z1016⟩,⟨Z1768,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z366,(m.conC 1 (by decide)),Z366,Z366⟩,⟨Z1168,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1168,Z1168⟩,⟨Z1985,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z1985,Z1985⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u22 22)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,47] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u30 Z1320 30),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2203,(zp false [9,51] [46] 0 1 (by decide)),Z2203,Z2203⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 13 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z908 u22 22),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1574,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1574,Z1574⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [3,5,53] [] 0 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z249,(zb 37 3 (by decide)),Z249,Z249⟩,⟨Z1068,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z390,(zp true [11,37] [32] 0 1 (by decide)),Z390,Z390⟩,⟨(R Z1198 u95 95),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2032,(zp false [3,17] [46] 0 1 (by decide)),Z2032,Z2032⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z602,(zp true [47,62] [32] 0 1 (by decide)),Z602,Z602⟩,⟨Z1371,(zp true [19,41,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 18 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z959,(zp true [11,22,59] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1590,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1590,Z1590⟩,⟨(R Z2484 u128 128),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z308,(zb 44 5 (by decide)),Z308,Z308⟩,⟨Z1128,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1128,Z1128⟩,⟨Z1876,(zp true [31,47,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2651 u56 56),(R (zp false [18,30,54] [] 0 0 (by decide)) u95 95),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z459,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨Z1238,(R (zp true [19,21,31] [] 0 0 (by decide)) u22 22),Z1238,Z1238⟩,⟨Z2062,(zp false [5,9] [46] 0 1 (by decide)),Z2062,Z2062⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,14,25] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1418,(R (zp true [21,25,31] [] 0 0 (by decide)) u22 22),Z1418,Z1418⟩,⟨bk43.2.1.2.2.1.2,(zp false [20,23] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩⟩,⟨⟨⟨Z172,(zb 24 3 (by decide)),Z172,Z172⟩,⟨Z990,(zp true [11,31,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R (R (R Z1672 u92 92) u94 94) u95 95),(zp true [26,28,38] [] 0 0 (by decide)),(R (R (R Z1672 u92 92) u94 94) u95 95),(R (R (R Z1672 u92 92) u94 94) u95 95)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z344,(zb 53 3 (by decide)),Z344,Z344⟩,⟨Z1152,(zp true [14,19,37] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z505,(zp true [26,47] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1287,(zp true [19,26,59] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨(R Z2101 u120 120),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨(R Z774 u95 95),(zp true [7,19,62] [] 0 0 (by decide)),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1438,(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22),Z1438,Z1438⟩,⟨bk45.1.2.2.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z810,(zp true [7,22,28] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R u30 Z1469 30),(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [24,30] [46] 0 1 (by decide)) u95 95),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z178,(zb 27 1 (by decide)),Z178,Z178⟩,⟨Z998,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z998,Z998⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(zp true [26,28,62] [] 0 0 (by decide)),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z350,(m.conC 3 (by decide)),Z350,Z350⟩,⟨Z1157,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1157,Z1157⟩,⟨Z1950,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1950,Z1950⟩,bk113.2.2.1.1.2.2⟩,⟨⟨(R Z511 u78 78),(zp true [28,31] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1306,(zp true [19,28,38] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.sepC 58 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 7 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u30 Z1525 30),(zp true [22,26,62] [] 0 0 (by decide)),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨bk45.2.2.1.1.2.2,(zp false [33,53] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 33 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1028,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Z1028,Z1028⟩,⟨Z1775,(zp true [28,31,47] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 62 4 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1177,(zp true [14,26,38] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1993,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z1993,Z1993⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120) u126 126)⟩,⟨⟨Z559,(zp true [31,62] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1342,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1342,Z1342⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 14 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z927,(zp true [11,19,31] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1579,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,9,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z283,(zb 38 5 (by decide)),Z283,Z283⟩,⟨Z1077,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨Z1849,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1849,Z1849⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z396,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z396,Z396⟩,⟨(R Z1222 u22 22),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2044,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2044,Z2044⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨(R Z617 u92 92),(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1401,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1401,Z1401⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 20 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z969,(zp true [11,26,31] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1598,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1598,Z1598⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z320,(m.conC 10 (by decide)),Z320,Z320⟩,⟨Z1140,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1140,Z1140⟩,⟨Z1885,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1885,Z1885⟩,⟨Z2668,(R (R (zp false [27,30,53] [] 0 0 (by decide)) u92 92) u95 95),Z2668,Z2668⟩⟩,⟨⟨Z477,(zp true [19,62] [32] 0 1 (by decide)),Z477,Z477⟩,⟨(R Z1251 u120 120),(zp true [19,22,35] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2080,(zp false [5,23] [46] 0 1 (by decide)),Z2080,Z2080⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R Z693 u16 16),(zp true [7,19,22] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1423,(R (zp true [21,25,62] [] 0 0 (by decide)) u22 22),Z1423,Z1423⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,39] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 0 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z820,(zp true [7,25,26] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R u30 Z1475 30),(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨bk109.1.2.2.1.2,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z184,(zb 29 1 (by decide)),Z184,Z184⟩,⟨Z1002,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1002,Z1002⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩⟩,⟨⟨Z354,(zb 57 1 (by decide)),Z354,Z354⟩,⟨Z1161,(R (zp true [14,21,31] [] 0 0 (by decide)) u22 22),Z1161,Z1161⟩,⟨Z1962,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1962,Z1962⟩,bk113.2.2.1.2.2.2⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [28,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1311,(zp true [19,28,62] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2176,(zp false [6,51] [46] 0 1 (by decide)),Z2176,Z2176⟩,bk107.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 11 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u30 Z1535 30),(zp true [22,28,59] [] 0 0 (by decide)),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨bk45.2.1.2.1.2.2,(zp false [51,53] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 35 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1040 u92 92),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1780,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1780,Z1780⟩,⟨bk113.1.2.2.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z382,(zp true [7,28] [32] 0 1 (by decide)),Z382,Z382⟩,⟨Z1184,(zp true [14,28,31] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2003,(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2003,Z2003⟩,(zu 54 0 [52,62,22] (by decide))⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩⟩,⟨⟨⟨Z87,(zb 17 1 (by decide)),Z87,Z87⟩,⟨Z932,(zp true [11,19,62] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1583,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨(R Z295 u78 78),(zb 41 3 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1091,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1091,Z1091⟩,⟨Z1858,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1858,Z1858⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z406,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z406,Z406⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2050,(zp false [3,39] [46] 0 0 (by decide)),Z2050,Z2050⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [7,11,31] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R Z1410 u92 92),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2242,(zp false [18,23] [46] 0 1 (by decide)),Z2242,Z2242⟩,(R u64 (R u30 (zu 61 0 [60,63,29] (by decide)) 30) 64)⟩⟩,⟨⟨⟨Z152,(zb 23 1 (by decide)),Z152,Z152⟩,⟨Z982,(zp true [11,28,47] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R u64 (R u30 Z1629 30) 64),(zp true [25,41,62] [] 0 0 (by decide)),(R u64 (R u30 Z1629 30) 64),(R u64 (R u30 Z1629 30) 64)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,30,51] [] 0 0 (by decide)) u95 95),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z332,(zb 51 1 (by decide)),Z332,Z332⟩,⟨(R Z1145 u94 94),(R (R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1889,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1889,Z1889⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120)⟩,⟨⟨Z484,(R (R (R (zp true [21,55] [32] 0 1 (by decide)) u22 22) u56 56) u120 120),Z484,Z484⟩,⟨Z1276,(zp true [19,22,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2090,(R (zp false [5,30] [46] 0 1 (by decide)) u95 95),Z2090,Z2090⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R Z748 u16 16),(zp true [7,19,37] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1430,(R (zp true [21,26,41] [] 0 0 (by decide)) u22 22),Z1430,Z1430⟩,⟨bk107.2.1.2.2.2.2,(zp false [20,57] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u64 (zu 63 0 [62,61,59] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 3 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z824 u78 78),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨bk109.1.2.2.1.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z188,(zb 30 1 (by decide)),Z188,Z188⟩,⟨Z1007,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨Z1754,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1754,Z1754⟩,⟨bk49.1.2.1.2.1,(zp false [5,39,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z360,(zb 59 1 (by decide)),Z360,Z360⟩,⟨Z1165,(zp true [14,22,31] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1969,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1969,Z1969⟩,(m.sepC 53 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,62] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1316,(zp true [19,31,47] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2200,(zp false [9,23] [46] 0 1 (by decide)),Z2200,Z2200⟩,bk107.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 13 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z905 u22 22),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u30 Z1542 30),(zp true [22,31,37] [] 0 0 (by decide)),(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨bk109.2.2.1.1.1,(zp false [53,57] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 37 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1064 u22 22),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨bk43.1.1.2.1.2.2,(zp true [28,38,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z387,(zp true [11,28] [32] 0 1 (by decide)),Z387,Z387⟩,⟨Z1193,(zp true [14,28,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2018,(zp false [3,6] [46] 0 1 (by decide)),Z2018,Z2018⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56)⟩,⟨⟨(R Z590 u16 16),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1361,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z1361,Z1361⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 17 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z941,(zp true [11,22,28] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1587,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1587,Z1587⟩,⟨Z2479,(zp false [3,18,39] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z302,(zb 44 0 (by decide)),Z302,Z302⟩,⟨Z1124,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u126 126),Z1124,Z1124⟩,⟨Z1866,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1866,Z1866⟩,⟨Z2628,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,19] [16] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1232,(R (zp true [19,21,25] [] 0 0 (by decide)) u22 22),Z1232,Z1232⟩,⟨Z2056,(zp false [3,54] [46] 0 1 (by decide)),Z2056,Z2056⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1415,(R (zp true [21,22,31] [] 0 0 (by decide)) u22 22),Z1415,Z1415⟩,⟨bk43.2.1.2.1.1,(zp false [18,51] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 24 0 (by decide)),Z161,Z161⟩,⟨Z986,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z986,Z986⟩,⟨(R u30 Z1636 30),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z340,(zb 53 0 (by decide)),Z340,Z340⟩,⟨Z1149,(zp true [14,19,26] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1913,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1913,Z1913⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨Z499,(zp true [25,31] [16] 1 0 (by decide)),Z499,Z499⟩,⟨Z1283,(zp true [19,26,37] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨(R Z2098 u120 120),(zp false [5,53] [46] 0 1 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z755,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z755,Z755⟩,⟨Z1434,(R (R (R (zp true [21,28,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1434,Z1434⟩,⟨bk107.2.2.1.1.1,(zp false [23,33] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 6 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z829 u78 78),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1517 u94 94),(zp true [22,26,31] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.2.1.1,(R (zp false [30,53] [40] 0 0 (by decide)) u95 95),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z193,(m.conC 11 (by decide)),Z193,Z193⟩,⟨Z1018,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1769,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1769,Z1769⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z372,(m.conC 7 (by decide)),Z372,Z372⟩,⟨Z1169,(zp true [14,22,62] [] 0 0 (by decide)),Z1169,Z1169⟩,⟨Z1988,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1988,Z1988⟩,(R (R (zl 53 0 [55,49,61,37,21] (by decide)) u22 22) u56 56)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1321,(zp true [19,31,62] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2204,(zp false [9,53] [46] 0 1 (by decide)),Z2204,Z2204⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 13 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z920,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z920,Z920⟩,⟨Z1575,(zp true [22,31,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2382,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z2382,Z2382⟩⟩,⟨⟨Z258,(zb 38 0 (by decide)),Z258,Z258⟩,⟨Z1070,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨bk107.1.1.2.2.2.1,(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z391,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z391,Z391⟩,⟨Z1201,(zp true [14,31,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2035,(zp false [3,18] [46] 0 1 (by decide)),Z2035,Z2035⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1383,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1383,Z1383⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk45.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 18 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z960,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z960,Z960⟩,⟨Z1591,(zp true [25,28,31] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2485 u128 128),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z309,(m.conC 4 (by decide)),Z309,Z309⟩,⟨Z1131,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1131,Z1131⟩,⟨Z1877,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1877,Z1877⟩,⟨Z2652,(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),Z2652,Z2652⟩⟩,⟨⟨Z466,(zp true [19,28] [32] 0 1 (by decide)),Z466,Z466⟩,⟨Z1239,(R (zp true [19,21,37] [] 0 0 (by decide)) u22 22),Z1239,Z1239⟩,⟨Z2064,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2064,Z2064⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R Z665 u78 78),(zp true [7,14,26] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1419,(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),Z1419,Z1419⟩,⟨bk43.2.1.1.2.2.2,(zp false [20,24] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩⟩,⟨⟨⟨Z173,(zb 26 0 (by decide)),Z173,Z173⟩,⟨Z991,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z991,Z991⟩,⟨(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(zp true [26,28,47] [] 0 0 (by decide)),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128)⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z346,(zb 53 5 (by decide)),Z346,Z346⟩,⟨Z1153,(zp true [14,19,38] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk49.2.2.1.2.2.1⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1292,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1292,Z1292⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,17] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨(R Z775 u95 95),(R (zp true [7,21,25] [] 0 0 (by decide)) u22 22),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1439,(R (zp true [21,31,62] [] 0 0 (by decide)) u22 22),Z1439,Z1439⟩,⟨bk45.1.2.1.2.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
