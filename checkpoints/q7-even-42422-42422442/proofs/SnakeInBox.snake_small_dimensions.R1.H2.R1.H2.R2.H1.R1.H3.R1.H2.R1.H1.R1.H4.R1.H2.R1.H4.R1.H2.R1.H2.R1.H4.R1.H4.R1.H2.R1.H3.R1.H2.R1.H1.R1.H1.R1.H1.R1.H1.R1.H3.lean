import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 8707628904894762926116) (lf 57349)) (node (lf 88255274414894044227608610) (lf 1335420) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738356211759) (lf 1144026463994478636) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321693) (lf 7674611221371986198536) (lf 6510321693) (lf 6510321693))) (node (node (lf 40134926082057) (lf 3457359) (lf 103365502025770) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 1144037459110920208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 9371873831031705026614) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 6567806579146423091212) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854093) (lf 100066497314832) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071952929991475342) (lf 10603446300) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 123159127523406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538449985582) (lf 87970862792724) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 88520954929301) (lf 1597484) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098981675319459988) (lf 112160789856286) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 974937) (lf 116011094638640) (lf 974937) (lf 974937)) (node (lf 68727732084845) (lf 103365234393126) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1335435) (lf 3162419) (lf 9002812838871671652388) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 95660598853648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 96114251527134608856891438) (lf 9371783754641110941742) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1827023) (lf 7674728314962298044424) (lf 1827023) (lf 1827023))) (node (node (lf 900812294652502148) (lf 3318163) (lf 103365904678960) (lf 900812294652502148)) (node (lf 1053944578863022218) (lf 7379454317788934766616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035209) (lf 900822188377571386) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 882782497342423052) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961000) (lf 900825483422728220) (lf 105564995961000) (lf 105564995961000)) (node (lf 8781650092566125297806) (lf 1004384090159480844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 6494001592850987663380) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959660571) (lf 918841538581725238) (lf 3959660571) (lf 3959660571)) (node (lf 135252212596902) (lf 819747494782402600) (lf 135252212596902) (lf 135252212596902)) (node (lf 1826967) (lf 129757338894444) (lf 1826967) (lf 1826967)) (node (lf 8523620417) (lf 1098971778305130538) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 6494019617145101828134) (lf 9463472261)) (node (lf 31338833174565) (lf 360464) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 102266661453876) (lf 581699) (lf 581699)) (node (lf 942183) (lf 7674512144379207122956) (lf 942183) (lf 942183))) (node (node (lf 15944059559947) (lf 3178861) (lf 1071960077353467954) (lf 15944059559947)) (node (lf 26941189349391) (lf 7822230218754297856024) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197963) (lf 109964048269376) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 9003074034455920082956) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 112163272884252) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929061901273753084066) (lf 756691607138664478) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858317001) (lf 90170691575844) (lf 114912858317001) (lf 114912858317001)) (node (lf 1103514964915290292) (lf 7674647256766074994708) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960982613777399830) (lf 12483584058) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11511056563710617616424) (lf 8265042157312772997160) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101272265) (lf 8781280757807751200776) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 12617777208) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 1062952877293404198) (lf 9597689991)) (node (lf 57728186064937) (lf 918839882200645648) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172896167502018) (lf 7822257256844736544822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1071944681640542220) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43433863553039) (lf 3252619) (lf 129754989428798) (lf 43433863553039)) (node (lf 61026049777679) (lf 9371810764144247308312) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 113263120072776) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 792711603501269006) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268893319) (lf 918841536971112478) (lf 10268893319) (lf 10268893319)) (node (lf 11363716796102272647188) (lf 7600878300367170224158) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972254741) (lf 122608164306980) (lf 48933972254741) (lf 48933972254741)) (node (lf 135256306680024) (lf 765702107344224292) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1008911880453079192) (lf 954875284275494988) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 138001394393259) (lf 864790088797028396) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608356753915930) (lf 936836692550746120) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522841) (lf 1044949473497514064) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 792723698129174564) (lf 548875)) (node (lf 99517145063557) (lf 17046683715) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823350956079) (lf 15033172012) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369933) (lf 8560081958509419560968) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 1062952877561839658) (lf 79791760605869320014209030)) (node (lf 32438747504683) (lf 918817891967795224) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874249) (lf 9371900852629469298742) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 8707628891700623392780) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398543) (lf 112163272884240) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622121) (lf 102258474057756) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 123159530176596) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452495) (lf 1062937482922655764) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119307280490633) (lf 11677491246) (lf 119307280490633) (lf 119307280490633)) (node (lf 65424767508531) (lf 927828392979054622) (lf 65424767508531) (lf 65424767508531)) (node (lf 581655) (lf 14161510456) (lf 581655) (lf 581655)) (node (lf 8523833455) (lf 1062940782262845478) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 1044925280483213348) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 229392) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356228145) (lf 113261375242286) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 9002947931467330224136) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885804043) (lf 3490145) (lf 1062952877964492848) (lf 2885804043)) (node (lf 59926672416811) (lf 9371702677753190219800) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 927843786141843514) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621353597059760168) (lf 882808890453426188) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7748434236364146507923) (lf 954870333587488792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439150206995) (lf 13422362652) (lf 32439150206995) (lf 32439150206995)) (node (lf 44535523156041) (lf 1004396184787566604) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 846770198366470164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550660251) (lf 12215148598) (lf 12550660251) (lf 12550660251)) (node (lf 1107986125593821334) (lf 7379481348182792060968) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002143725928598) (lf 1062972121565462608) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3195139) (lf 882802294725836848) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3211583) (lf 792724798043455526) (lf 10000375941)) (node (lf 26940786663433) (lf 12080021520) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 918833288352202804) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 738678309214519308) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3162479) (lf 12616974392) (lf 42334217707533)) (node (lf 61026184060967) (lf 7822239225953552613400) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 8265069192104676802624) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 747685508603494414) (lf 7181262891) (lf 7181262891))) (node (node (lf 954862087250813074) (lf 123158389325852) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 10603560990) (lf 1482805) (lf 1482805)) (node (lf 114912791199944) (lf 116009886548010) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800631) (lf 81368021663764) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521357615247) (lf 1144021520219095098) (lf 88521357615247) (lf 88521357615247)) (node (lf 11511056563710483300376) (lf 8265096200508301541416) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14564270233) (lf 720657313366704136) (lf 14564270233) (lf 14564270233)) (node (lf 3440913) (lf 129753110380600) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134610055) (lf 3408201) (lf 792726996664057898) (lf 10134610055)) (node (lf 92919941079177) (lf 13422362640) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 9371783759039157452854) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 6567779557548658819084) (lf 7047258181) (lf 7047258181))) (node (node (lf 113811198697611) (lf 3375485) (lf 1071964476071067716) (lf 113811198697611)) (node (lf 131403519221931) (lf 112160387203096) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724033677) (lf 1008916276016054344) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906717924) (lf 103363622977550) (lf 15906717924) (lf 15906717924))) (node (node (lf 12282224791) (lf 10940039198) (lf 12282224791) (lf 12282224791)) (node (lf 134702859460787) (lf 9371765731446508404766) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632852) (lf 116011094556710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16510681304) (lf 103365100175396) (lf 16510681304) (lf 16510681304))) (node (node (lf 319523) (lf 13826023502) (lf 319523) (lf 319523)) (node (lf 1126003273486385306) (lf 837769590141796396) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 2056413) (lf 6125057697579801018376) (lf 2056413) (lf 2056413)) (node (lf 3473693) (lf 1099008062188847212) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 8560081973902582349860) (lf 1204357)) (node (lf 1026919682362613922) (lf 711652306021711888) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 69823216705591) (lf 6863008546213539004462) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 936823494652919816) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261111943) (lf 3490133) (lf 801737494453698608) (lf 110512261111943)) (node (lf 90068884532267570048622626) (lf 7822131139562495524888) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 110514274869385) (lf 12214829110) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 846773496364531724) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035244958226898321416) (lf 10939760656) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737416605713) (lf 11677319196) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929465358) (lf 139653010145376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983726) (lf 6567779561946705330196) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 972865490711134356) (lf 12080930868) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 65425170161703) (lf 123155906297886) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827033) (lf 14161510462) (lf 1827033) (lf 1827033)) (node (lf 140204578889967) (lf 93469226237994) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 882808892064038948) (lf 2483101701)) (node (lf 127005875298439) (lf 1144001175226662928) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047669808) (lf 123156980039726) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8302034753247350751392) (lf 8707502790911056789516) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476770955) (lf 3195235) (lf 103366038847538) (lf 11476770955)) (node (lf 26941055082509) (lf 10200907800) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 123157785346106) (lf 1663051) (lf 1663051)) (node (lf 1621353596925313064) (lf 1071960074803331084) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 29139004497941) (lf 89620399226904) (lf 29139004497941) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 14227767324) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523123217) (lf 1004399483456716814) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724936101522781798452) (lf 6567833605142233874452) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1279038238836817932) (lf 107214598537270) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35737953558569) (lf 6863008542915004121128) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385241) (lf 720652915320127496) (lf 5973385241) (lf 5973385241)) (node (lf 3285391) (lf 1098975076840013872) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 846774597621006374) (lf 13221666949)) (node (lf 57727112241161) (lf 12214255632) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 954862085371232308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 801728703997820940) (lf 1990887) (lf 1990887))) (node (node (lf 112159649513604) (lf 3342703) (lf 130854501072952) (lf 112159649513604)) (node (lf 34637770743847) (lf 7822257240352062128152) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344237589254090412032012) (lf 116561118134336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 87970460188686) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910035) (lf 13087244316) (lf 1677910035) (lf 1677910035)) (node (lf 29140480991253) (lf 95668115193886) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 12617777247) (lf 696403) (lf 696403)) (node (lf 2023607) (lf 103364025630740) (lf 2023607) (lf 2023607))) (node (node (lf 999887088878010510) (lf 1008913531800387648) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 11585104751532957909034) (lf 1008898683830009896) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1007709) (lf 7674512142180183867400) (lf 1007709) (lf 1007709)) (node (lf 3178773) (lf 114361827065936) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 9002803834970951778346) (lf 13356032135)) (node (lf 128104447402121) (lf 112158508154896) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 9371810780636921724982) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 7674584201973245181964) (lf 7315693605) (lf 7315693605))) (node (node (lf 113811198828687) (lf 3506557) (lf 1098992670905106512) (lf 113811198828687)) (node (lf 96218744414351) (lf 8265096191712208519192) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 9371873843126332932172) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906668748) (lf 1062952875682791438) (lf 15906668748) (lf 15906668748))) (node (node (lf 31337759301641) (lf 1144021518340046878) (lf 31337759301641) (lf 31337759301641)) (node (lf 103915996881045) (lf 102265185058846) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206549) (lf 122606955462698) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615675) (lf 1044925284241702948) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368227) (lf 14228676692) (lf 1368227) (lf 1368227)) (node (lf 105565801365684) (lf 12214255660) (lf 105565801365684) (lf 105565801365684)) (node (lf 2056403) (lf 8560027915313891016712) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 846768000416923684) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 846774597486788644) (lf 1204359)) (node (lf 30239724216359) (lf 918817891967762448) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638307647519) (lf 9371765740242601426990) (lf 34638307647519) (lf 34638307647519)) (node (lf 778319) (lf 1044938476770623496) (lf 778319) (lf 778319))) (node (node (lf 756688309476966532) (lf 3473751) (lf 936845484885475376) (lf 756688309476966532)) (node (lf 129205167055019) (lf 9371657641756916432920) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455598217) (lf 105565599039546) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 7231925394598193938444) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605734408) (lf 756694357796782104) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11215841098488869093392) (lf 918836583665713180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 113813078204559) (lf 116011094310920) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372022478413690945710) (lf 7674584206371291693076) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 837769597188259894) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407757334) (lf 139648580960286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728711) (lf 127558315638888) (lf 1728711) (lf 1728711)) (node (lf 140204243271902) (lf 936842191719497770) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 4630618117) (lf 3227961) (lf 1071960076413943844) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 92367298560016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953551008) (lf 1144009971320455214) (lf 12953551008) (lf 12953551008)) (node (lf 843877) (lf 6567707499954620760076) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3228009) (lf 1098976173398360114) (lf 13624270987)) (node (lf 11068532859376786243596) (lf 95667712540696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 99740291179273090748661770) (lf 139650460008506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241449) (lf 1062926485121646604) (lf 15638241449) (lf 15638241449))) (node (node (lf 83418980840614172431630340) (lf 100066497314844) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 133602945179827) (lf 17046683676) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395921) (lf 122605076463630) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662517) (lf 8781442893991406600212) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478164980977407000588) (lf 918841538850160698) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953542169) (lf 102265856147496) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272277) (lf 846753704886501384) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 936846589766008882) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 103365233590310) (lf 2617319431)) (node (lf 31338833158153) (lf 918836583665713168) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377215173) (lf 12080611380) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 882793497290637324) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 3228021) (lf 1062963868517138488) (lf 1171471)) (node (lf 61027123585067) (lf 7822284261949826400280) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114897932) (lf 12885917760) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 8781388847497343172622) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080563207) (lf 819744752982736926) (lf 2080563207) (lf 2080563207)) (node (lf 64325255864357) (lf 9371756724247253647390) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728707) (lf 1004396186398179364) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 1062930883168157716) (lf 17114783927) (lf 17114783927))) (node (node (lf 123708011454623) (lf 107215269625920) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399648939) (lf 819750793317302316) (lf 103916399648939) (lf 103916399648939)) (node (lf 679963) (lf 792721504474628104) (lf 679963) (lf 679963)) (node (lf 3375385) (lf 134153036365940) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271621) (lf 3457357) (lf 9002812842170206535722) (lf 13745036271621)) (node (lf 128104984289417) (lf 14227767312) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 918834387863830582) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 7231871351402665394188) (lf 15906709733) (lf 15906709733))) (node (node (lf 927837191354310794) (lf 3506559) (lf 1099008064067895404) (lf 927837191354310794)) (node (lf 792729753094504590) (lf 1008889887736987672) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8707854109071898132676) (lf 13691224140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438094895) (lf 747685509006147604) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573028832560988180) (lf 107213659013160) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 846776247694688404) (lf 105563719991326) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9003002018649834406036) (lf 1044957720505810986) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816699) (lf 765703206855852070) (lf 17114816699) (lf 17114816699))) (node (node (lf 29140078370853) (lf 15033983072) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356244535) (lf 12885426220) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 7674593206973476683784) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 6567806592340562624548) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 8781415881189735350308) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1597564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211743) (lf 13825065004) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 846773496096096264) (lf 6241820749) (lf 6241820749))) (node (node (lf 79790579942186610048679940) (lf 3539279) (lf 882808892466692138) (lf 79790579942186610048679940)) (node (lf 1044931881915957384) (lf 1015824) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535120437257) (lf 8265096208204882935862) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 765688906225369100) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898509) (lf 107214866432016) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450033) (lf 86869740339228) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 9371954909019137376334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503584176538181550126) (lf 103364831641620) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 84122774184073) (lf 819750800632234030) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 918821193724297246) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 122608164405296) (lf 729111) (lf 729111)) (node (lf 8389566573) (lf 91270203031590) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1597579) (lf 3195187) (lf 103365099323428) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 102258473926672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 96114251527134608856825886) (lf 8265006131814288850990) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 2089183) (lf 8560226073697495678984) (lf 2089183) (lf 2089183))) (node (node (lf 1138699) (lf 3375457) (lf 882808892869345328) (lf 1138699)) (node (lf 8633913991695749628042) (lf 8264898033328603856920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107668906121) (lf 112162668904506) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 936825693676175372) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403094675) (lf 900827138058944536) (lf 10403094675) (lf 10403094675)) (node (lf 12886352040) (lf 1008911876090232860) (lf 12886352040) (lf 12886352040)) (node (lf 8781650092566125265038) (lf 87970326142988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 846767999343181844) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959676955) (lf 1008906383028650038) (lf 3959676955) (lf 3959676955)) (node (lf 135252212596886) (lf 864783491727196200) (lf 135252212596886) (lf 135252212596886)) (node (lf 2023623) (lf 130856045215854) (lf 2023623) (lf 2023623)) (node (lf 8389402689) (lf 801737501433020464) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 846770199574429734) (lf 10000343173)) (node (lf 22542605918217) (lf 139646432804880) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 8707529812508821061644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559941) (lf 3195245) (lf 1098981675117740082) (lf 15944059559941)) (node (lf 61026184060971) (lf 98966247473176) (lf 61026184060971) (lf 61026184060971)) (node (lf 8634004080183119200394) (lf 112163071557696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 720657313769357326) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136283269) (lf 116559171977244) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 783713199668428830) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085573325) (lf 116009483894820) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 8707664924895688933396) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 13087752250) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11511056563710617616408) (lf 109962437656616) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843417) (lf 720654014831771656) (lf 1843417) (lf 1843417)) (node (lf 3326217) (lf 10737926200) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 1071960076548161574) (lf 10134560903)) (node (lf 57727649128457) (lf 12885426192) (lf 57727649128457) (lf 57727649128457)) (node (lf 7822338331541218279556) (lf 8264979114614571089974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1098966279404814348) (lf 1876069) (lf 1876069))) (node (node (lf 43433863667727) (lf 3449251) (lf 130854501072958) (lf 43433863667727)) (node (lf 61027123585039) (lf 8265042148516679974936) (lf 61027123585039) (lf 61027123585039)) (node (lf 130305886871693) (lf 116561655005256) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 846773496498749454) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12282175639) (lf 954870333990141982) (lf 12282175639) (lf 12282175639)) (node (lf 11363716797751741415444) (lf 7822239229252087496734) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 64327135043605) (lf 1062965521542905892) (lf 64327135043605) (lf 64327135043605)) (node (lf 16510779624) (lf 792723705108496420) (lf 16510779624) (lf 16510779624))) (node (node (lf 123158188531870) (lf 13691543628) (lf 123158188531870) (lf 123158188531870)) (node (lf 846779546229620890) (lf 918833285130780716) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827037) (lf 1044923083607834632) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 1098992669026058320) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 846773497975144484) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 17047249022) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823350956063) (lf 1015852) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 8707655911099364409352) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 1071960076816597034) (lf 79791760605869320014209028)) (node (lf 25841543503883) (lf 10200776728) (lf 25841543503883) (lf 25841543503883)) (node (lf 99135164195684672269221896) (lf 123157516910646) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 9002776796880513089548) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175837705) (lf 123156241842192) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189333009) (lf 123151745122332) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028197556239) (lf 14228095060) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452463) (lf 1098966279941685268) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307817394313) (lf 13087653934) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638441930791) (lf 9371873817837565493278) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 14966816824) (lf 974871) (lf 974871)) (node (lf 8523833407) (lf 1098969579281874982) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1062939679261130788) (lf 1089541)) (node (lf 127005875314855) (lf 900806791724777488) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592313) (lf 8265096203806836424750) (lf 4362592313) (lf 4362592313)) (node (lf 123709890896033) (lf 9003083039456151584776) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5033287691) (lf 3514795) (lf 1071960077219250224) (lf 5033287691)) (node (lf 24741897609229) (lf 918817891967926296) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 9371873833230728282170) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282128667113555558440) (lf 936852085981970444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 1008895936929988632) (lf 1220629) (lf 1220629)) (node (lf 63225610002451) (lf 13690830876) (lf 63225610002451) (lf 63225610002451)) (node (lf 53331750412365) (lf 122606285078542) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 765693304674533396) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 12214362166) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558581) (lf 8264952085320225423400) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1071986468652433516) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 936845490254381104) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3277119) (lf 7674638259462424887334) (lf 11074117765)) (node (lf 57727649128487) (lf 98964368424976) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 9371864822732938641460) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 747685508469276684) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3211631) (lf 114361826410552) (lf 42334217805837)) (node (lf 34637904994319) (lf 8264961083723387158552) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 113262583201856) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 765699907113009166) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087049461892) (lf 1335324) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638579237) (lf 1144001175226777630) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329751244) (lf 122606956314666) (lf 123159329751244) (lf 123159329751244)) (node (lf 2023667) (lf 936830091722686484) (lf 2023667) (lf 2023667))) (node (node (lf 8191075032088930599054) (lf 954868685058244672) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1531963) (lf 116559507521576) (lf 1531963) (lf 1531963)) (node (lf 1777817) (lf 6493920521460625080328) (lf 1777817) (lf 1777817)) (node (lf 3457297) (lf 134151156957240) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 846773498377797674) (lf 11208351879)) (node (lf 128104447402149) (lf 109959484866576) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 738667308461096972) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3391869) (lf 1044949475376562256) (lf 96217938911367)) (node (lf 97318524477583) (lf 918817895189413912) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960662733) (lf 13422788680) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233612) (lf 882808890587643918) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12282159239) (lf 13087522846) (lf 12282159239) (lf 12282159239)) (node (lf 99517816152213) (lf 7084387480700872769566) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 122608164323366) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16376463576) (lf 90170691403812) (lf 16376463576) (lf 16376463576))) (node (node (lf 352291) (lf 113260637421646) (lf 352291) (lf 352291)) (node (lf 1126002723126591642) (lf 864791188308672556) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810587) (lf 6493992579054663139336) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 1099009161700474990) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 8707655926492527198244) (lf 1335429)) (node (lf 1026913085091496068) (lf 783709901133381648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 34638576082975) (lf 8264961095818015064110) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832804045) (lf 103363220324360) (lf 14832804045) (lf 14832804045))) (node (node (lf 92919001325701) (lf 3539285) (lf 8707664940288851722288) (lf 92919001325701)) (node (lf 90068884478223274941366282) (lf 8264852997332330070040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 139650191573046) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 792710504392294412) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389073414974177288) (lf 107212584484888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416572945) (lf 12080021532) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929432590) (lf 1144037459111149664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1076488969238724782) (lf 738671706507608084) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 972861642219094152) (lf 13087703092) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93694038668630720082395158) (lf 1008893186271871006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777863) (lf 14966816830) (lf 1777863) (lf 1777863)) (node (lf 1148555360443678942) (lf 103365502828586) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 936852087592583204) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 783718697226534928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115557105825) (lf 1008901982364893230) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976714764448) (lf 720657313635139596) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13624254603) (lf 3342691) (lf 97860696080434) (lf 13624254603)) (node (lf 59926672416805) (lf 7084333434206809341976) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 1008908579434659898) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 1098981672567603212) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190542357) (lf 107212585271320) (lf 46731190542357) (lf 46731190542357)) (node (lf 92487031319405306755432466) (lf 15033171996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412305) (lf 122605076414478) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724904574675183108148) (lf 792714902036152340) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164980977407000588) (lf 1144021519950659638) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558553) (lf 100066832859176) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 6051162634893771505672) (lf 6510288969) (lf 6510288969)) (node (lf 3293443) (lf 97867272749106) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 103365233541158) (lf 13221798021)) (node (lf 31339370061861) (lf 100063880069136) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115941660810297348) (lf 9371900851529957670964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 87970325921804) (lf 1892547) (lf 1892547))) (node (node (lf 13691363466) (lf 3482023) (lf 134153036005432) (lf 13691363466)) (node (lf 25841409253391) (lf 8264979098121896673304) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 954868682440998976) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 1098966279539032078) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 139651063988252) (lf 2080579607) (lf 2080579607)) (node (lf 64324987412517) (lf 783713204902936606) (lf 64324987412517) (lf 64324987412517)) (node (lf 942163) (lf 14966816928) (lf 942163) (lf 942163)) (node (lf 17114783987) (lf 1062952876085444628) (lf 17114783987) (lf 17114783987))) (node (node (lf 999886538786652302) (lf 12886237248) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11585104751532957909018) (lf 11275305000) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761883) (lf 738678308946083848) (lf 761883) (lf 761883)) (node (lf 3277077) (lf 127555966599272) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3375437) (lf 801734195918815274) (lf 1122313)) (node (lf 97318121808009) (lf 1144026463994478608) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503794375) (lf 109963377180726) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 8707601870102859120652) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206178758790) (lf 3539325) (lf 1062977068025610344) (lf 783713206178758790)) (node (lf 131403384971431) (lf 116558433779736) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 116561923440716) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1071960074937548814) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 11275624488) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460773) (lf 837756400431480862) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 122608164356138) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833403) (lf 1062939682751217700) (lf 8523833403) (lf 8523833403))) (node (node (lf 1400995) (lf 116559172304980) (lf 1400995) (lf 1400995)) (node (lf 12886450362) (lf 918836583665713196) (lf 12886450362) (lf 12886450362)) (node (lf 2056395) (lf 8707601867903835865096) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 7674593222366639472676) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 801730897786585124) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 10200743952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672815) (lf 7822257252446690033710) (lf 69823216672815) (lf 69823216672815)) (node (lf 1040479) (lf 1062952875280138248) (lf 1040479) (lf 1040479))) (node (node (lf 900803497552822404) (lf 3359067) (lf 1044931877552980016) (lf 900803497552822404)) (node (lf 837765199679471754) (lf 756688303235072024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119310502109321) (lf 864793391358541882) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 8707664920497642422284) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 819744752580083736) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 954865381221548060) (lf 106114751783081) (lf 106114751783081)) (node (lf 131405532684431) (lf 122608164077576) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 8707601874500905631764) (lf 1990771) (lf 1990771))) (node (node (lf 2080612379) (lf 878304194132918326) (lf 2080612379) (lf 2080612379)) (node (lf 100617327796375) (lf 1144001175227432990) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023635) (lf 129754989428819) (lf 2023635) (lf 2023635)) (node (lf 1148555360443678942) (lf 1044928582776586282) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 1098981674178215972) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1144006672784883728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953452704) (lf 7379517383576880857140) (lf 12953452704) (lf 12953452704)) (node (lf 942181) (lf 666609714423037964) (lf 942181) (lf 942181))) (node (node (lf 11476885643) (lf 3260777) (lf 103366038896690) (lf 11476885643)) (node (lf 1433647) (lf 783709906368053272) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 1144016568390221882) (lf 13893214411) (lf 13893214411)) (node (lf 15638012073) (lf 8707745985290935238668) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108257235091) (lf 107214597963804) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816619585683) (lf 756691601769955358) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 1062972117136277518) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443547861) (lf 801722101290909716) (lf 16443547861) (lf 16443547861))) (node (node (lf 1279072873654419468) (lf 954870335869190202) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 31339638497305) (lf 837761897989619752) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368585) (lf 630578718783406088) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 1044932980823097394) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 882808892198256678) (lf 4764803079)) (node (lf 57728185999397) (lf 12482723856) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111478853765) (lf 139650057355316) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 936836692819181580) (lf 1925283) (lf 1925283))) (node (node (lf 43431850270727) (lf 3277173) (lf 107764756545598) (lf 43431850270727)) (node (lf 61026049810447) (lf 8265006119719660945432) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323595) (lf 139650862661696) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 6494001589552452780046) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 837759151492251678) (lf 3691241495) (lf 3691241495)) (node (lf 64325255864341) (lf 6863008537417445982238) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 950356289404665892) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 1098959680723992596) (lf 16577781943) (lf 16577781943))) (node (node (lf 123708011454617) (lf 918844288233209928) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399648923) (lf 864786790262095916) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007691) (lf 801728703729385480) (lf 1007691) (lf 1007691)) (node (lf 3408153) (lf 129753110380606) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 103365501976618) (lf 22541666230281)) (node (lf 792726454291169416) (lf 116556554731536) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486430125394151096454) (lf 9371864823832450269238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 7674593209172499939340) (lf 16443580645) (lf 16443580645))) (node (node (lf 927837191354310790) (lf 107212584452112) (lf 1062963868517138494) (lf 927837191354310790)) (node (lf 1071953480082866342) (lf 10201563160) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8117504253868195217548) (lf 139651667968076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538450182222) (lf 765699907515662356) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 84628054252196339615170568) (lf 107214866432044) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1098981675319574692) (lf 864777998195752990) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9002984002601856041108) (lf 1071979318270083114) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315707) (lf 792724804620124198) (lf 16846315707) (lf 16846315707))) (node (node (lf 24741763391493) (lf 123156242071648) (lf 24741763391493) (lf 24741763391493)) (node (lf 35738356244527) (lf 1144019866924613676) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 8560036922513145774088) (lf 6510321749) (lf 6510321749)) (node (lf 3178789) (lf 765702100364902436) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 9002776810074652622884) (lf 90119)) (node (lf 88255274414891845003001860) (lf 17046683683) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823350956087) (lf 1008922871206674476) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369941) (lf 792708305369038856) (lf 8389369941) (lf 8389369941))) (node (node (lf 79791760605864921497911300) (lf 3244369) (lf 936852087995236394) (lf 79791760605864921497911300)) (node (lf 1044931881915941000) (lf 17046683664) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 48933166948361) (lf 116560447045686) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 846770197829599244) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854089) (lf 107215269134352) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189365801) (lf 11274616860) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 13825441870) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 936836693356052500) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88520954929289) (lf 1008901984982138926) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638441930803) (lf 9371864810638310735902) (lf 34638441930803) (lf 34638441930803)) (node (lf 680007) (lf 1071979318672736304) (lf 680007) (lf 680007)) (node (lf 14020088513050675347548) (lf 936839992696242214) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335443) (lf 3227955) (lf 90164114685988) (lf 1335443)) (node (lf 100617059377319) (lf 105557411463184) (lf 100617059377319) (lf 100617059377319)) (node (lf 96114251527134608588390430) (lf 105564793733166) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826975) (lf 8707800026287440527368) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3408225) (lf 936852088397889584) (lf 1006739467)) (node (lf 26941055131685) (lf 92369177608216) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 918836586887086138) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1062926485121597452) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 918823944382414872) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 12885426204) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 950349690724188172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 6567806583544469602324) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579283) (lf 1008913531129298998) (lf 10671579283) (lf 10671579283)) (node (lf 1107986125593821334) (lf 954855485616783400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630359) (lf 130856850522222) (lf 1630359) (lf 1630359)) (node (lf 3162371) (lf 96767761121328) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 792724797640802342) (lf 11074084997)) (node (lf 57727112241189) (lf 900815587817930768) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 109963242962996) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 8781316788803793485836) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3244397) (lf 1062947375842574386) (lf 24740957921293)) (node (lf 34637904994343) (lf 810731504132325400) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 918839885421969472) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 846758103335731214) (lf 7449960523) (lf 7449960523))) (node (node (lf 810731505810817156) (lf 116561319460892) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8929061900174174208146) (lf 918821190502809630) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573321) (lf 90170691674148) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800691) (lf 9002812830075578630164) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777367054) (lf 102265521143866) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11511025036863824265240) (lf 112161460944936) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272217) (lf 846754804398145544) (lf 15101272217) (lf 15101272217)) (node (lf 3375377) (lf 114359947362360) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 1062940778772807718) (lf 11208302727)) (node (lf 57728185999369) (lf 105561438289936) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412634141899923931268) (lf 102266795671606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 6272631652368769122316) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911371) (lf 3187075) (lf 1044942878306795588) (lf 96217938911371)) (node (lf 97318524510375) (lf 109961363914776) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 954873080487510088) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 846774596010393614) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546515) (lf 1008895937332641822) (lf 10671546515) (lf 10671546515)) (node (lf 103915996995749) (lf 100066161770526) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632900) (lf 1062972118612672548) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16510779608) (lf 801730904363253796) (lf 16510779608) (lf 16510779608))) (node (node (lf 123158188531864) (lf 13691805772) (lf 123158188531864) (lf 123158188531864)) (node (lf 1126003273486450858) (lf 954862082686615596) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1810643) (lf 1062937482117349384) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 1062977066146562152) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 792723698531827748) (lf 1106053)) (node (lf 125906229436549) (lf 139651063988348) (lf 125906229436549) (lf 125906229436549)) (node (lf 34638576148527) (lf 17046683692) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369885) (lf 7674647250169005228040) (lf 8389369885) (lf 8389369885))) (node (node (lf 92919001325703) (lf 3424597) (lf 1062942977796063274) (lf 92919001325703)) (node (lf 32438613270539) (lf 83571205439512) (lf 32438613270539) (lf 32438613270539)) (node (lf 99135754527527676485877768) (lf 1008906380411404342) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 6567833600744187363340) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 1335312) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416622097) (lf 360476) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465414) (lf 139652204838996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773255855) (lf 6272631656766815633428) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 720660063086346376) (lf 95668451377198) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 65425170178103) (lf 8265096195010743402526) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511432038938879508502) (lf 129757338239032) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523735103) (lf 792727003643379754) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 872488965) (lf 3506485) (lf 1098968476816965668) (lf 872488965)) (node (lf 100617059360903) (lf 918821190502694928) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592305) (lf 116559910174766) (lf 4362592305) (lf 4362592305)) (node (lf 123709622460577) (lf 720654015100207116) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9597722763) (lf 3539297) (lf 1098981674983522352) (lf 9597722763)) (node (lf 59926403964965) (lf 954846689523761176) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 8265096210403906191418) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 1044938477039058956) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46730922074131) (lf 10939990040) (lf 46730922074131) (lf 46730922074131)) (node (lf 92484965266054652776169490) (lf 13825064988) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523155985) (lf 1004393985898496014) (lf 44535523155985) (lf 44535523155985)) (node (lf 64329148440629) (lf 8707628896098669903892) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12550627467) (lf 13087719478) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813353) (lf 810740300225347624) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288981) (lf 5239505895649074839560) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 1044931881311469616) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 8560081975002093977638) (lf 13221601413)) (node (lf 31338833174537) (lf 864791188308672528) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 113261777895476) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 765699906978791436) (lf 1876131) (lf 1876131))) (node (node (lf 9463480452) (lf 3244399) (lf 127555966140472) (lf 9463480452)) (node (lf 61027123601455) (lf 100065759117336) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928820162573) (lf 927847084676726848) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 792721504877281294) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087250813060) (lf 1597468) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638579221) (lf 6715398556030482104350) (lf 31339638579221) (lf 31339638579221)) (node (lf 123159329751240) (lf 14966587448) (lf 123159329751240) (lf 123159329751240)) (node (lf 2089207) (lf 1062930883168108564) (lf 2089207) (lf 2089207))) (node (node (lf 999887088878043286) (lf 954870336271843392) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 34638576115755) (lf 9371900844932887904296) (lf 34638576115755) (lf 34638576115755)) (node (lf 761939) (lf 666607515399782408) (lf 761939) (lf 761939)) (node (lf 3522833) (lf 12617777214) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 792726997066711082) (lf 13355835527)) (node (lf 97318121824393) (lf 1144024264971190288) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302198343) (lf 105565330604086) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 846766899294666764) (lf 7852630117) (lf 7852630117))) (node (node (lf 113810124955783) (lf 3416479) (lf 1062963873886077008) (lf 113810124955783)) (node (lf 131403519221927) (lf 9371864807339775852568) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301325) (lf 139651399532616) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906717900) (lf 936852086116188174) (lf 15906717900) (lf 15906717900))) (node (node (lf 6715326495144419672198) (lf 89620801880094) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322573477) (lf 7527109338470707314718) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 1071979318001647654) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056315) (lf 882795697656070180) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 14227767331) (lf 417827) (lf 417827)) (node (lf 106115557187765) (lf 954863182198259756) (lf 106115557187765) (lf 106115557187765)) (node (lf 2056415) (lf 846766899026231304) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 6494001601647080685604) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 9002803831672416895012) (lf 1597573)) (node (lf 8412526037914533249156) (lf 837753097467133968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705583) (lf 100067235512366) (lf 69823216705583) (lf 69823216705583)) (node (lf 123160135106764) (lf 882808890184990728) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 110512261111941) (lf 3359063) (lf 9002812845468741419056) (lf 110512261111941)) (node (lf 90068884532266470469812234) (lf 86871619387416) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147913) (lf 7379562422871689527354) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 8707655913298387664908) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605750796) (lf 734173610880778264) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 91880723694654925561987088) (lf 1008906378532012060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858267791) (lf 17046683772) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696787118) (lf 846766899831537684) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 972865490711134344) (lf 107214464319540) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 93696104730989123407855654) (lf 9371954882630858309662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023641) (lf 116012436914256) (lf 2023641) (lf 2023641)) (node (lf 140204511772894) (lf 93469226287146) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 1044938478649671716) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 1008898681950502928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115489988768) (lf 11677958190) (lf 106115489988768) (lf 106115489988768)) (node (lf 1013431976714698912) (lf 6051198665889813790732) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10403045515) (lf 3178857) (lf 936846584397103154) (lf 10403045515)) (node (lf 59926672416781) (lf 7379481339386699038744) (lf 59926672416781) (lf 59926672416781)) (node (lf 7181295691) (lf 9371954898024021098554) (lf 7181295691) (lf 7181295691)) (node (lf 15638257833) (lf 882782497342472204) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801155093) (lf 89620801110044) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816619602099) (lf 123153624596508) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395977) (lf 116011094360078) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434676543674628493180980) (lf 846773496901402644) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1279072873654468628) (lf 878307492936286266) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 31339772715033) (lf 819747499480105000) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 6493884492663606050824) (lf 6510288921) (lf 6510288921)) (node (lf 3318163) (lf 103366039699506) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 936839987327336486) (lf 1006706695)) (node (lf 26940786647049) (lf 1144014369366392848) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115943859833552900) (lf 123157382692916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 103364831576076) (lf 1892515) (lf 1892515))) (node (node (lf 112159649513604) (lf 3178869) (lf 129749620342840) (lf 112159649513604)) (node (lf 61026049810471) (lf 102264782405656) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 123158187999296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 6493992582353198022670) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910023) (lf 107212987269150) (lf 1677910023) (lf 1677910023)) (node (lf 64324987412501) (lf 7527082316872943042590) (lf 64324987412501) (lf 64324987412501)) (node (lf 679955) (lf 14966587454) (lf 679955) (lf 679955)) (node (lf 16577880247) (lf 1071960075340202004) (lf 16577880247) (lf 16577880247))) (node (node (lf 106113677910169) (lf 13087801408) (lf 106113677910169) (lf 106113677910169)) (node (lf 11585104751532957843482) (lf 139649252048936) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778267) (lf 747685508200841224) (lf 778267) (lf 778267)) (node (lf 3293461) (lf 129754989854828) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3391821) (lf 846774597889441834) (lf 13745036271623)) (node (lf 128104984289445) (lf 13825064976) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512007) (lf 900819989354315830) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 9002749775282748817420) (lf 7852564517) (lf 7852564517))) (node (node (lf 927828394254614662) (lf 3359103) (lf 1071984267280367720) (lf 927828394254614662)) (node (lf 131403384971407) (lf 954846692208443416) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 123158993305676) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 1071934784022233102) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10330428896601853558792) (lf 13087604776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134702859460757) (lf 9371783745845017919518) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406084) (lf 122606955511850) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816755) (lf 1071946882005975076) (lf 17114816755) (lf 17114816755))) (node (node (lf 1466531) (lf 116561319788628) (lf 1466531) (lf 1466531)) (node (lf 12685099188) (lf 954865381221548076) (lf 12685099188) (lf 12685099188)) (node (lf 2056347) (lf 6494001586253917896712) (lf 2056347) (lf 2056347)) (node (lf 3473695) (lf 8560036937906308562980) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 7674647265562168016932) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 83571205406736) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216672799) (lf 102266258800686) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 1071960074534895624) (lf 778271) (lf 778271))) (node (node (lf 900812293645844612) (lf 3391835) (lf 1062946276330897456) (lf 900812293645844612)) (node (lf 1053944579064422562) (lf 6420223625954293252120) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 128106595131529) (lf 9371810782835944980538) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 103363488710668) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422724115) (lf 878304192119652376) (lf 3422724115) (lf 3422724115)) (node (lf 11879694504) (lf 12482723868) (lf 11879694504) (lf 11879694504)) (node (lf 8781650092566125297862) (lf 950373879711924232) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 8781388850795878055956) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946378259) (lf 864791194952532022) (lf 1946378259) (lf 1946378259)) (node (lf 135801968418983) (lf 783718697226567720) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827015) (lf 129756533588076) (lf 1827015) (lf 1827015)) (node (lf 8523849825) (lf 1062942981286101034) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4630683653) (lf 3326265) (lf 1062939679261179940) (lf 4630683653)) (node (lf 1384489) (lf 98959536521232) (lf 1384489) (lf 1384489)) (node (lf 106115489988768) (lf 7527091336166825705524) (lf 106115489988768) (lf 106115489988768)) (node (lf 827459) (lf 846758103201513484) (lf 827459) (lf 827459))) (node (node (lf 13624500363) (lf 3309929) (lf 1044938479589195826) (lf 13624500363)) (node (lf 26941189349415) (lf 7379508360984463310872) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 7822320312737077985344) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 8707800028486463782924) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136283283) (lf 107214866432028) (lf 117110136283283) (lf 117110136283283)) (node (lf 133603213631667) (lf 6715371534432717832222) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396644407632502292552) (lf 1071979316391034894) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16443547829) (lf 846774596413046804) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 1008908582051905594) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777877) (lf 7674476113383164837896) (lf 1777877) (lf 1777877)) (node (lf 3457287) (lf 1062947379332612146) (lf 3457287) (lf 3457287)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 936852087726800934) (lf 2617368583)) (node (lf 57727112224777) (lf 102262903357456) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 1144013269855338548) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1044923083876270092) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3309941) (lf 114361826410558) (lf 25840603766799)) (node (lf 34637770711055) (lf 105563317338136) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 112163608428616) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 846767998940528654) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 878304192522305566) (lf 10268893331) (lf 10268893331)) (node (lf 64324987297813) (lf 7084369466302363254814) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 1004399484933111844) (lf 1728659) (lf 1728659)) (node (lf 16577896681) (lf 9003074038853966594068) (lf 16577896681) (lf 16577896681))) (node (node (lf 105563922088088) (lf 13423370312) (lf 105563922088088) (lf 105563922088088)) (node (lf 138001394393267) (lf 11677319212) (lf 138001394393267) (lf 138001394393267)) (node (lf 614427) (lf 87970057486344) (lf 614427) (lf 614427)) (node (lf 3424537) (lf 134151156957246) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 1062942977796014122) (lf 40133852274697)) (node (lf 1044931881915957412) (lf 15033171984) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1646665) (lf 113261912113206) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 8707610877302113878028) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600842271574514024582) (lf 13086457872) (lf 8781713142954398154832) (lf 7600842271574514024582)) (node (lf 1071953480082866318) (lf 139648178307096) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8707800064226900869260) (lf 1144026463994871884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538450182190) (lf 792721505279934484) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10330573028832560988168) (lf 112163272884268) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1098981675319574676) (lf 9371810767442782191646) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9003002017000365523092) (lf 1004400585250062384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 801732003874881574) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894308389) (lf 123158389555296) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356244511) (lf 13422362668) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 6494019600652427411464) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 846770199440212004) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 6567833613938326896676) (lf 155655)) (node (lf 88255274414894044026257412) (lf 17046986878) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356146207) (lf 14227767340) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820701) (lf 7674638242969750470664) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605869319544422404) (lf 3293521) (lf 1044938479052324906) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 139646433460240) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 954863184882860086) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 765688906628022284) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 109964249595920) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365777) (lf 92367298560028) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028331806791) (lf 139651802185806) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773485231) (lf 1044923084413141012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954912905) (lf 11678277678) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772796967) (lf 113260301500446) (lf 31339772796967) (lf 31339772796967)) (node (lf 679959) (lf 1062972119552196658) (lf 679959) (lf 679959)) (node (lf 2089087) (lf 1044926383753330726) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3277107) (lf 936838887815708708) (lf 1597587)) (node (lf 127005338443943) (lf 113254932381712) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581121) (lf 918829989817319470) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8781587002582412951560) (lf 1843297) (lf 1843297))) (node (node (lf 2885787659) (lf 3440993) (lf 1044938479454978096) (lf 2885787659)) (node (lf 26941055131661) (lf 756688308603781144) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 9371864826031473524794) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621353597059760200) (lf 103363488759820) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013756563) (lf 918841536568459288) (lf 12013756563) (lf 12013756563)) (node (lf 32439284441139) (lf 105561438289948) (lf 32439284441139) (lf 32439284441139)) (node (lf 1712209) (lf 1004392886252634124) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 765693304271880212) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579275) (lf 12214255651) (lf 10671579275) (lf 10671579275)) (node (lf 135252212498582) (lf 11274649640) (lf 135252212498582) (lf 135252212498582)) (node (lf 2023575) (lf 130856849883198) (lf 2023575) (lf 2023575)) (node (lf 3187075) (lf 103365905481776) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3162431) (lf 846773498109362214) (lf 13221568645)) (node (lf 31339370061863) (lf 11677319184) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630403) (lf 112162266251316) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 9002677717688710758412) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3260781) (lf 8707800049377184710706) (lf 42333143965709)) (node (lf 26941189316623) (lf 7527091320773662916632) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 7822347334334842257472) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 738678309348737038) (lf 7449960491) (lf 7449960491))) (node (node (lf 954846693886673028) (lf 123156241842204) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8929061901273685835922) (lf 1008893184392396830) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085556937) (lf 122606553661476) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986896951) (lf 103364025581588) (lf 7986896951) (lf 7986896951))) (node (node (lf 86441664369572064459407374) (lf 107214866972730) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11511056563710617518104) (lf 113260972589096) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777865) (lf 7674485120582419595272) (lf 1777865) (lf 1777865)) (node (lf 3408145) (lf 127554087092280) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 6567833617236861780010) (lf 13355786375)) (node (lf 97318121824421) (lf 1144019866924613648) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 837769594571014198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 6493992581253686394892) (lf 7852597349) (lf 7852597349))) (node (node (lf 113810124955787) (lf 3219847) (lf 1062957276816310340) (lf 113810124955787)) (node (lf 97318524510351) (lf 900803496679899160) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 123158724870216) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833233612) (lf 103363622928398) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12282159251) (lf 1008913529518686238) (lf 12282159251) (lf 12282159251)) (node (lf 103915996995733) (lf 819742001921966110) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762089264516544363790356) (lf 1004396186532397094) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135256306680024) (lf 90170691354660) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 303139) (lf 112163273277516) (lf 303139) (lf 303139)) (node (lf 1126003273486450842) (lf 12080021548) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810635) (lf 1098966279136378888) (lf 1810635) (lf 1810635)) (node (lf 3440925) (lf 1099005863165591656) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 7674638258362913259556) (lf 1138821)) (node (lf 810740302977712260) (lf 83564762955792) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 34638576148511) (lf 98967723868206) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 103363220275208) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370119) (lf 3473749) (lf 9003074050948594499626) (lf 110511187370119)) (node (lf 90067113590792198824411146) (lf 7526983234382605828120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485861384) (lf 9371954895824997842998) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 792710503989641228) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398537) (lf 1597456) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941055115281) (lf 927837185984806940) (lf 26941055115281) (lf 26941055115281)) (node (lf 100948774286038799349235726) (lf 15033401440) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983758) (lf 6493992585651732906004) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7969714099905612644488) (lf 1008913530995081268) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307680295) (lf 116558836432926) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 130856849883192) (lf 1777875) (lf 1777875)) (node (lf 115457101795695841518534718) (lf 801734202898137130) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 103365099372580) (lf 1409359877)) (node (lf 127005875364007) (lf 10603446288) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 954858786836348974) (lf 4362543153) (lf 4362543153)) (node (lf 1013431976714764496) (lf 846754804666581004) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10403029131) (lf 3162467) (lf 1062946276330946608) (lf 10403029131)) (node (lf 59926403964941) (lf 1008889885857513496) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 116560715481146) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621353597059530792) (lf 1062952875548573708) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 46731190509587) (lf 13087473688) (lf 46731190509587) (lf 46731190509587)) (node (lf 92487031319406406334308386) (lf 1008922871206674460) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412361) (lf 1004396184921784334) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329169461) (lf 9002776801278559600660) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 837756402512576650) (lf 100066497888310) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339772813337) (lf 9371756729744811786280) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385289) (lf 5460866824533992112136) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 1062946279820984368) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 801731996895559718) (lf 11074183301)) (node (lf 57728185999399) (lf 900819985864507408) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943860034904130) (lf 116560312827956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 792721504743063564) (lf 1925351) (lf 1925351))) (node (node (lf 112159649513604) (lf 3285391) (lf 129754989428792) (lf 112159649513604)) (node (lf 61026184060943) (lf 7527109335172172431384) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 8265096213702441074752) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 103364831592462) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 10939760668) (lf 1237015) (lf 1237015)) (node (lf 64325255864371) (lf 6862972508620426952734) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329734856) (lf 12617777235) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023655) (lf 1098959680723943444) (lf 2023655) (lf 2023655))) (node (node (lf 999887088878043278) (lf 1008911880586788928) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 11584834533905444192282) (lf 123156577386536) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 761931) (lf 846758102933078024) (lf 761931) (lf 761931)) (node (lf 3358995) (lf 107764757299268) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11208417415) (lf 3539273) (lf 8707655929791062081578) (lf 11208417415)) (node (lf 128104984289447) (lf 13690830864) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217785703672605851654) (lf 864791192335286326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 738667308863750156) (lf 7315693637) (lf 7315693637))) (node (node (lf 113811198697607) (lf 3441021) (lf 1071971073140834384) (lf 113811198697607)) (node (lf 131403519221903) (lf 113259898847256) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 113263388508236) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233612) (lf 1044938477173276686) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1253401) (lf 107212987924510) (lf 1253401) (lf 1253401)) (node (lf 134702322573461) (lf 7822257243650597011486) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 1004399485335765034) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523849851) (lf 936838893184614436) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 14228414548) (lf 1351843) (lf 1351843)) (node (lf 105565801365684) (lf 1008906378532012076) (lf 105565801365684) (lf 105565801365684)) (node (lf 1826971) (lf 7674584199774221926408) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 747687701855387684) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 801730897383931940) (lf 1138823)) (node (lf 1026919682161262724) (lf 900803493189845008) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 69823216705567) (lf 819750798014988334) (lf 69823216705567) (lf 69823216705567)) (node (lf 794719) (lf 936852085713534984) (lf 794719) (lf 794719))) (node (node (lf 110512261243017) (lf 3424599) (lf 103365904629808) (lf 110512261243017)) (node (lf 90068884532267569981440010) (lf 711652312329994264) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035269) (lf 8265006138411358617658) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 9002803818478277361676) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605750792) (lf 878288798956634136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11215908654132681343016) (lf 12214255644) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 131405666967695) (lf 1004396184519131144) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712428351662) (lf 738671706910261268) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 972865490711117960) (lf 1144021519816441908) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 93696104730989123407855638) (lf 10604216350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777815) (lf 127557510332520) (lf 1777815) (lf 1777815)) (node (lf 140204511707358) (lf 882798996190953514) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 2483134469) (lf 3211577) (lf 1062952877159186468) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 11274616848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953551024) (lf 139649654702126) (lf 12953551024) (lf 12953551024)) (node (lf 1013431976446263456) (lf 6493920523659648335884) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11476787339) (lf 3211625) (lf 1062947375842525234) (lf 11476787339)) (node (lf 59926403915789) (lf 8264925054926368129048) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 12483264570) (lf 5302214667) (lf 5302214667)) (node (lf 15638241481) (lf 936825693676224524) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 107212987154460) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617462112403) (lf 1015836) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535388905489) (lf 122608164126734) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662549) (lf 8707655917696434176020) (lf 16443662549) (lf 16443662549))) (node (node (lf 1279072873654468620) (lf 900827140340645946) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35737953542185) (lf 9371765736944066543656) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 630578718380752904) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 97867272798258) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1044926379994841126) (lf 1543577607)) (node (lf 57727649128485) (lf 864793387331960848) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 1008905280899776564) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 87970325970956) (lf 1990891) (lf 1990891))) (node (node (lf 13691363460) (lf 3195253) (lf 134148203724856) (lf 13691363460)) (node (lf 34637770743823) (lf 837753101896597528) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939107644646129676) (lf 1008911877969543232) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 846766899428884494) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691192343) (lf 783715955963707422) (lf 3691192343) (lf 3691192343)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 129756533358700) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 1098981673104474132) (lf 17114783975) (lf 17114783975))) (node (node (lf 123705863954585) (lf 105564056027200) (lf 123705863954585) (lf 123705863954585)) (node (lf 11585104749883086422042) (lf 810743593928343596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 680011) (lf 765699906710355976) (lf 680011) (lf 680011)) (node (lf 3326229) (lf 130854501482606) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133315338247) (lf 3440973) (lf 8707664936990316838954) (lf 40133315338247)) (node (lf 128104447385737) (lf 1144027563506122768) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503843527) (lf 112162400469046) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 846767998806310924) (lf 6778560549) (lf 6778560549))) (node (node (lf 927837190347636870) (lf 3383707) (lf 1071986466303623276) (lf 927837190347636870)) (node (lf 131403384938639) (lf 123155503644696) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 1008918475039309900) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438291535) (lf 738678309751390228) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10330573011789929414664) (lf 92369916493864) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702322458773) (lf 8265006123018195828766) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 1004417077522071594) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816747) (lf 1098968479770247204) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351717) (lf 15033720928) (lf 1351717) (lf 1351717)) (node (lf 12886450356) (lf 12482723884) (lf 12886450356) (lf 12886450356)) (node (lf 9224371956932425629850) (lf 846767998537875464) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 6494019616045590200356) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 8707664933691781955620) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1143997876691730448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216607263) (lf 837765196524503086) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843423) (lf 936823494652968968) (lf 1843423) (lf 1843423))) (node (node (lf 900812294652502150) (lf 3539291) (lf 1098975073886732336) (lf 900812294652502150)) (node (lf 1053937981793255562) (lf 6641584554839210524696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107668971721) (lf 109963645616186) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 76969975152652) (lf 16040911015) (lf 16040911015))) (node (node (lf 82814444134824463330082835) (lf 864780748853870616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12886352046) (lf 102262903357468) (lf 12886352046) (lf 12886352046)) (node (lf 8191291231262545068174) (lf 1004417075240370184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 9002749779680795328532) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946378251) (lf 878307492667850806) (lf 1946378251) (lf 1946378251)) (node (lf 100617260679318) (lf 810740295393443880) (lf 100617260679318) (lf 100617260679318)) (node (lf 2023647) (lf 129754989428831) (lf 2023647) (lf 2023647)) (node (lf 8523849793) (lf 1071950180540858410) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 9003074047650059616292) (lf 4630814725)) (node (lf 26940786663461) (lf 102258474057744) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 100067638165556) (lf 565315) (lf 565315)) (node (lf 876647) (lf 7231790286609372577804) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3342697) (lf 1062952878098710578) (lf 1155085)) (node (lf 34637904994347) (lf 7527082313574408159256) (lf 34637904994347) (lf 34637904994347)) (node (lf 13758980235) (lf 8265042170506912530496) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 9002947933666353479692) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235077) (lf 105564055535644) (lf 117108257235077) (lf 117108257235077)) (node (lf 6863008549520194945170) (lf 92369580261406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396576851988690042896) (lf 122606285127700) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443416757) (lf 801722101693562900) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960965571011592206) (lf 1008913531397734458) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94298575369917379513745432) (lf 864783495753891880) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564368537) (lf 8707493781512778776584) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 1098976176351641650) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79187223900077411688054791) (lf 3260741) (lf 1044938478783889446) (lf 79187223900077411688054791)) (node (lf 31339370061833) (lf 1144016568389681168) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747289221) (lf 7084387493895012302902) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1062937482385784844) (lf 1990819) (lf 1990819))) (node (node (lf 43432789811215) (lf 3342709) (lf 127555966140478) (lf 43432789811215)) (node (lf 61027123585063) (lf 864774699660869656) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871749) (lf 9371864833728054919240) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429645) (lf 846770197963816974) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 11363716797751741530132) (lf 7527091324072197799966) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1744981) (lf 116011094540324) (lf 1744981) (lf 1744981)) (node (lf 16443580633) (lf 747687708834709540) (lf 16443580633) (lf 16443580633))) (node (node (lf 123156108132504) (lf 954875282128011340) (lf 123156108132504) (lf 123156108132504)) (node (lf 103916399583387) (lf 819754091852234796) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007643) (lf 103364831543304) (lf 1007643) (lf 1007643)) (node (lf 3473689) (lf 1062957274937262148) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 1098971775351849002) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 123153624596496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 40136939708425) (lf 927841587118587958) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 6494019602851450667020) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 107212987154448) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071953480082833550) (lf 1143997876692549656) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8707854109071898132620) (lf 116562057658446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503516619794991923246) (lf 801728704534691860) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10330573028832560971784) (lf 1335340) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1098977826827436180) (lf 109961766567966) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729159) (lf 122607358115888) (lf 729159) (lf 729159)) (node (lf 1144052310303654074) (lf 91270202982438) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 88253503491431971867082756) (lf 1144037463741677664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823350956091) (lf 13690830892) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 846770197561163784) (lf 8389402717) (lf 8389402717)) (node (lf 3227941) (lf 765702100767555620) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p34504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c34482168adb15b42b985a90952440e223806d0a361a7423d45038692083470381ef0a06374402781252206085c3248685068a38948da91bd23760aec8d7829f016e387c1658dc6a37b0aa48dc51bb847a0c5c40e87a7102246dc8dcd15f1c0146de3618290a36b08347038e1f085238428d9c8110f4e207418b51b18d9a1b3c2fb51af9c0246b670391ab857e387a8d4c163074d08c6330802904621984014875b234f05ac1d345038a0638048aec1ef069245728d2c04b1b7a003c1068e0703de0ad470b8e2522ef0f648bb51a386b638428acc1ef0d121c8c10b80110685140e708835b0a0638a23eac0a7054e0a3a281c23d0692083470381ef0d12085c0258dbd014e0a9c70f82bf051e20443d3881d1c2210a418b420d83de38442818dd10faa0d241a6915906b608347068e011c5208f413382750e4607ac3448df91c46085c348801100960a541a18dbd07960e0c70f9197043a466c8d0c8092333239c40947d59c3e1f548d08267041a468c8cc516d84ce07bc17291a504261914323916ca343099c10681ef03d607b47008e0d05ca469410986450c8e08d419a91a0a34b003400782370c9e0a7a8d1c267041a07bc1e5917d1c020b948d0829b0c8e003c109517d879a45f28d0c2e5053908368b38e2103de0844106820ea33338448cc838522fb45f470651998a061f5413391671c4246648be8dd11c52158c3398e0d0e3a4674410919f8f4e235439951998faa099c8b0c1ef0d1208441b98e168fab140c6e88e1103de37e40f487d51c521a2470f838b1c2e0dcc1088217047a09d400780110096014c7118dbd0d2246648cb821d10121eac4098823233638048ce91611c19467608e832ca337029c14b86bf0d861ba4712519785a2465c70051999c4236f41e582951c1a0f3470082a10da2389427e84cf188d465e15d82df05ba45528cac29f0dae389a8c9c3c1232320848c7c8e510694636700918b8da21ba23eacdf91c221f548c4c38b1c3d461e22280530d1611928c2c6570dd1460e2af85631c42460622280530d16119a8bbc6d105411f566fc87d504ea388c3488667047a07a48bb87a7100e087415d918110761ec445d86a8a30338441e08427063d45fe2de857aa2ef199c8ab47d59c22459c710867322ee388c348824f22de3844127869103d2087415d831c8f6b1ed43ea5177a2ee38340f7867f042245f61b28e16a2f7239440851798da21baa8bbc1e90a063744708811d0e3a0e1c19888210f4e23548bb91671c4219cc2b18732a2ef38441c381e90e3a140c6e8811d0662208c3d5880910421e9c41a823d04ea388c34883c1043a109c8b4c2bb063d140e0f7804f0a0638943429169042d45d6404917391ce208a281d1690a0530f61c28e1e895f07b41278387095d140e2818dbd009e07bc10b820f0cc619fc1338e231bf230f4700823d019a1a440568dc722e3453c8b7c8070f4e455e45a86a8987b013c281913f1b79140e36e804f03de02fc2818e0122d2085c10791590c9219fc345868904ce388427e8e17099e455c7088df91c1a0e1c8b78c3c895f12bc003c007066145be3a883a50b2e1d9a8b6c23722d7005c14f4503855e140c8b4c3711c2d140e05f86dd009e38440f78217041e192433f868b0d12099c7108e29099e13f45f1834f1c1a44043a887670b2e0e9a27ec5030bce13f242ec8e110b90a563918344841b013c6e8804b1b7a00ac008800f087e07bc32386490cc619fc3428689041a388c7128e29099e158c22a88590f4e201c40888af22d238040f586c3014e0abc14a83cb07ea385a8b4c29f05760ba417382e51c4e371c6fc86c10d1e01740f4864304461c741c183431c19459e0f780530d16084a8b2c8c511c21ffa8b1c12522c31c8c1ec8344a2b345646e8915da2ba38428afc3d91c2d45761a6835b1c2e383471483d922b71a2439183450022085a8acc04f042e19243448e111c520d3c70b8e0d22af0f640928344a2ab371c71380b722a71b5c14f5151867e0d040088649042d1bb637686470de1453e0f5805d05a6087a8a6c7c5229723dc3f740fb8b1a1fcc471889681f303e400b80faa293452c8a48a6f0a5229d28a5ca6919ba14b467051498a6e14c4677514780b21a4410f486d91a621b215ecdf91c0e0af470051458c3e155c2dc85a89be3092c11f8df0a287187c2e18632a283187c2a184bb0a3d148e3108522a27f02c406650db8866436a89ec6d9053d069e3be877b0cc106960d281d3034e00a2257c691044112a62578593095144ee22285730d0e11a289cc6d50da617da89bc5c9032544d62e481948d6323b444546af8d6218e435751338c0e159c0d99131911a238c3f3512f8c0206cc314912d8fca23b4452512b89661342894c5c10c3e151489285e70c5d449e31084710976150428f452388e2148a892c4712247187c2a2851ea2431de43cb511f8c3e151c308862ea23b1de439383448e2f1b5c15147158e2e193c38a511b8fde23dc3ec51198b96065247cc7f7115623e288bc1a107a5065e36d85f6831b065c2cb818c87cb0f7c05d82a087c70f942fa83e2a22b1a3c36386fe834b05940d281d2a2270bdc11d51118c3a066c885510f83520732886c32706bd442e201910982b60702883c5fd0a721342882c0af016617da881c65b0c8e013c10b5101824a0d0a87fc1e70405) (ReplayFast.packedGroup 6 0x465627184f70bed463e0248144a31310fc2b18452a30700641a3517d8ffa46bc18b517783ea001c6f782b1054a0acc6de8e011c4a02c48bb5151800e37bc015803f007638846e88573024a052a234c681000e37bc015803f007600dc7108dd11b7a11142b98468987b20444038291051e18fc002821e97af001c6f782a5054238025d2c2411c2128f62dd85a891bf381c46ac2531c211ee633d86bc8f5701442b9814a8f4f0cbc281c3851c210b160038def041b0d2c708403580e208e2004c7232201001e00382c51c0200d4281820d1c0e07bc00486c30d8e389471386850f4e085c0258a3d05ee46ac5eb47a7801218fc7088e1706ca383461e91948ed71ee446f40099c2e2e94003826b1c4600243478e271c220b1470081eb006a08f4281820d1c0e1dac3d38bd705ee387c6e38429015246cc14947a7858a380410691ac8ed700243208639174a001c1358e23058a38040f5823d0a060d941b883731c1a3744714811d0ed61eac1c1833110421e9c45a88d523061aba3b5c3651c1a454470f47638ec616543b55151974a38441628e0103d600d411e8503041a381c214917d070a0a441e0918f102100261628e01041a381c70b8e1f057e45441b280091c1945465d280071c2208347038e1f08520b1470082bf03d600d411e850317ae08945ef83851c1a45441e59188a32b0b1470081eb0a060dc41b98dd11c52047438e919f232900265d2800704d6388c1628e0103d600d41b883731ba238a438e8667232a1e9c40888af052600243215195974a001c1358e230cce08f428188b511aa1ab48c1c73308fa460a45cc8e111711eae00382c51c02083470381ef0f5546268d98290903b06b40d580288f570b0c1608e271b8e1a7c0359112800f2e9411e8e111bf2387c1c58503041a381c21482c51c0207ac15e8007043a1eac40347af800a0a4a003cdf90c7e2e941068e11058a0af470081eb006a08f42818e07000e012c6de80a70526387c408842907161eae3d388350781001e3208ba5041a0a0c33f82c5057a37e470081eb047a140c0f782170f56385c1b2918d1c1a3744003811d000a20723d5ce11231237e2003c2c5041a0af46fc8e0103d600d45d2823d0a0618fc3208293102620543d587af1c2220244128387000e086a8aac6c71c4d2076198917504351e963d2800a858b08347038e11058a10a470f42c59c3e38445d2823d041a381c0f7881d0f4e201c8ca8df903d20b141c586f1043a086c349805d22a946568de9195016202dc8e65195806a2e941068e0703de2fc48e782252329473e5ee822517e146f68de8e11006a08341c28e0d06ca10dc5fc51cd9b7a00d41068e071b8e04045205195859a465240ec81d239a00d45d2823d041a381c05880b71b7a371c16581010629473640e8035174a08f41068e07239a1b5c71382cd062d473640e8ba5006a08f41068e0703de0a7c15d8316947b36f401a8503041a381c6e38101147946f601a850317cd464e3d4800a89e31a1437440359c22083470380350d0a38941548e010c8e07bc15a8dbd01620a8470f91bd1c1a0f2c3448e29174a08f428184f108520e148c94035806a385a378c2bb03d20e2c10e821b0d26017471382f51b8d13c60f6871d187a0cba01ac20d1c0e46346e884f1005600d401e8dbd1c421bc471282a9227e3802378c4f50de113c61068e0709e2389415a82a91b7a3804025913ea3931b642fb4673884e0fca278d18d1ba2140c0f784f11b7a012c10b837306ca38a470691c90de2131427a8e210ce6471c8d251cb91ae239c45b51c98abe158c710844508d313d423451a5887e19cc2b18454a31b07bc0278371042d13c61068e07054e463226fc4f109be17da8cfc7a710420cc25d2c503041a381c0f78ba522ce388421f91c904260844015804b009e36f46e882a7056a38047128e17234a1b441b98e0d1c521bbc3398563233d47265d291671c4210fc281820d1c0e198c34286891c4a38a415a82a91b7a380470b804b238a02c41b883651ba2383406a8563007a467e26291c708a9237647288208f771eec3f047b58f6a23725d2cba51c2d45e603685a8a2c31114234515d80e216a25f1c6950d79236e46788da974b4584714820d1c0e07bc68e8be306e23744708915d0096084c8b3867f1c42388c2b1826122fe2e928aecbe306ca38341b88dd122c238a42818dbd006a459c710843f0ce6158c8e38455098a45742678e250d0a45e28aecdbd22ce38848b08e290ce62f8c1b88dd10ac6140c1b28e0d0e3a38048ae919f17c60d9470681ed041a381c40887d522fa387a8e3c71d0f63217c3d888db0e652f8e28191bf1c42470c3428e25238a36f427e84cf17c547160f7804b041d470e0f78210a38301ac11b51af91ce207a38bce271b8e02dc38b515d9c02083470382bd058245740358dc6a2bb38041068e0703de0aec15e82c3046e1a7c7134503a2ba140c1e5834903de38448d78e0d22b638a41ad91c0a2b707bc8ad51c19ba2013c09282170c920d128a8c1ef22a1468e4728806a2bb07b470681eb1c020d240f7915d1ba2013c09282170c92457c1a245038a06468a8dfc1ef00a61a2c10a51a3a37e38a41a481ef041e013c8d18dd0a37f0d248ddc1ef0d1208428dac7af101522ce40c86430f7222ca281c5031c1a38448d7c34903de0d341a78dd11c52)) (q (ReplayFast.packedGroup 6 0x174054822323420a5a3d7c6bf0c7e237c71387ff0f5d237e35f86c10f5f3894281c6810dd1083617282ed22aa3802103ce1f0012383410385031c3e0aec0048e0d000e37bc0f3820d1c4e0ba417682ef1c0237e46e383cd00ba02a414b881511c2202c5d2821a841b190470f82bb001238340038def03ce1a4c6fc82e505d638046e383cd01520a5c40a88e1104a08341974207840e38943ff87af1c4d1ffe70f82bb001238340038def03ce0ba417682ef1c0237e46e387ff071e017440a91b504451ebe1038e251c3e0aec0048e0d000e37bc0f387af11ce204c3ff8e0105ce0b946e38df900ba0e3c37882229023002470680071bde0d2c12080d68fff079c1e682ad236d1f5670f82bb001238341c291cd085638041e684208f5f387c15d87ae840f387c15d80091c1a001c6f781e70d02462c70083cd040e37e417682eb1c4e371c05482971026239c3d7c8cb08d31e3437e42079c3e00247068681040e388c234918b1c020f3415d80071bde079c1c78245043a201c40488e511ce1fec409820523360a5c1a88dbd0146374438bc04901991bc6405878d11c2233437e42078d0211a470f82bb001238340038def03ce1ba43688e01079a137c6de82ab2336205447087ff041a081a26fc6810dd21b34368865b0c9e1bb40048d1d1a3e13d427b910509be37e4137875d0ebe1af425385a500e20e8c11c44df9c3e00247068e01079a0aec0038def03ce0e3c06680491ba20d448ce8827119e203440b80058446001414b4315800e237c6f742bd801238340038def01ae0d4c71483511ba2079c101802b007e11a47108e252276131437241ff841a035e0038def03ce07fc100802b007e00ec01b86710cea38846e88dbd1c4a38a427a913a8013387c15e82bb062a37e406b91df0e2e2a6c3fd88e51022201c70880071bde0024703825303ce0e2c378821d0436380431f87ae857b001c004831504f61c5c7088def1c0e094c26f82bd1739137e26f8e1e862b0c5470f47178012381c8bb8e16862b38440048e070852035c8ef80071bde094c0fa81e7173e0aec3ea8e0105e2371c18a8dbd1746389433882b3062e1c5c100431581ae477c70880071bde0024703825306292e8e3688ba181620a823eacb9f057638440048e070852035c8ef80071bde094c15287d4973f38440048e070852035c8ef80071bde094c26f8e01054a0afc3ea44df9c220024703842901ae477c0038def04a6137c5cf8dc7174202c46de83158562040454d871706292e8606b81f505352e7e06b81f5016e0a6a3ead17d15351c5e8d787fc89bf035c0048e0703ea0b34165871681af46e470b8e1f0012381c15f80071bde0a941e581e71a3a347c1ee83db09be2a6c3fd88e510221f548db80d71b79137e0048e07000e37bc1528e1104a6079c68e8d1f06920d5c1ac8dd11c52454426f82030ff6239440887d5236e0a446de8e250d7e465459dc6810ddd137e0038def1a3a347c26f4a9b9c2e38440038def0012381c12991e517b115b61b487628013478c00491ad1b7a001c6f78d1d1a3e385c1ec83dd07b6380415680d79c4a4654069c0d3001e035a004c00923ce385a1d8c84b119e205a1cec64f0dd10a3e2e385a8801315b41ce8009051e0d9c70b428f800e37bc70f856d073a0ec4714867500120d248f183cb1c22079c6e8838100760f641038e010ff62394408828f17462e8420183b316762a6c0af8b438b96064a147ce1103ea001c6f781e70482096c6fc8e230d36476c11a8dc7057602a414743b180120da470b40099c2207d40038def00122f845ef83b1173d0e768f18e1f1c220cd41ce842b17c10e768f183350ada387c70881f5000e37bc68f835706b237447148e1722c60f74700842b1746090412d8df91c460e748ed87951b8e2fec16b878d17b60bb4713456da3c60f2c70f8e1103ea001c6f781e71a3a347c11e915f1c0215b46fc838b232e30f447287fb16860cd45ec835706b237447148e1722a20f741ed820309bf19dc3388e211c4a014426f913a97b3001c6f781e7040207fc33a91511c512d0e708842b17d515b611e915f1c02478c1e58e1103ea001c6f781e704de388c335856d057608941768e270d8e0a4440a88e10ffe08041a4800986ae0d646e880091c5115b60038def1c4619ac8af8e0123c6387c70881e71a3a347c5a1838306760cd41cd839d08562f845ed835706b20b5c16c8dd11c52371c71391510ada080c3fe88e7106e0f1c0b7814896870f2c70f8e1103ea001c6f781e7168608ec34f8e270d8e0b641488bdb17b220541d588e10ffe08025a1ce1f1a3e01ac0378dc705ae2f6c5ec84031c2e2d0c1ed81d2a2bf457c8f1516b8d3e1b5c8b5823aa3cf10cc6f0518383ea1c941ce91830471478e70b91e31bc147960038def03ce0da41b38e291ba219d401d8204a3c710cc1f951858c9246128f0c1e7106a20ec47288cf100e200410e821b0c72000410251df9c22001c6f7835706b23744714836f83ea0dba8eec6c705b602a414951db85d61a6c13791c086df04941b78294a3b3079c33582010782475e3fe88e7106d475634986fca3a7183c2bc51d18ea2473e2e386bb0ecd47360038def05ca37e470f82410de146ae05b91aaa37b18fc11151b3887e133c22a4861914221828d6c0071bde0aac8dc51ab85ce0a7a8cfd1a30ff5) (ReplayFast.packedGroup 6 0x187c0eb919aa3e7177c2e881b4a3e31f7442945758aae15d28f7c0c70a5a0452148c557052147b62008430a093165c2d387649c0b38148248243201945fe2d8917e873308641cc51eb826606d22bcc5570af147a6306813122be479e6e38178a3cb050c09e8028a3c718940b481a903a5477e0d0915ea3a716942d183a2a39b031c0d943a1897617da1cfc39f0b4e0e828dec1630b7e06428dcc5e90bd60f9a8dbc61f233546d60d191aca35f17240c851ad872e0f4c419c833108323b442051a18aa211342b2483191ee20c28cdc5c50c65465e3838752912b11b43abc8f7112a16323a9c7530eae1982440c8d31101465603e817ca317168c255517f826605e28bec0c71cbd45de19391168af305042bc488b834e0f9c1f4833d111545d634d86bca2c71d443b2515f826206d28aac58902ed454e03e8176842319fc108510f8c4a443a8a8c5b30a7618a289dc59f0b4e443a88dc55723a51fe642b87f89c4f229c3eec8e30fb938963a7874b0cc12cee2c687d911ee225246cc8e111b11e5631181cd0bea1e5254dc617034618a445188f702a6104c54d47ef96761fba711c7770eea198206ac049028a007c06a4e218aae45fa70fc2db21551e6e31187790f3538462ab86130af138362ab85788aeb115c2ba4e078cf21ba2700c5570ae922a645588a89bf306840da4dd1836a371e31c87da9b7b066c0a983e50381347e88d81788143054c410409f813e00340504d1d8cf21af261ec2ed074d2fee352876897d71c1c385866097c301f42454bdf8e721cf43304bdb82661ebe2a887ae97b31da45ebc67b0e812e9619a83e297470c9c85d4ba1866a0f9a5cfc5cb03212e761d78396967723dc4514a9b8fde070247ac62502d20732351c5cb0d45212630f884891d722ac3f581b4901716c42a8880a90ab22ac42a48df91ee23d246ac0ff036523063a88169111b0cd41d1488b85321982424c5bd0c1e18ca413c1a30ee218740ad8327081e0f4c42088ed0fe20702412c4710959208e47688ea904318741fe81a30381207e2478813911623b443447a78b961e9a408c8e31119202e2b48179100f222c47687da8fff1de43f2c74d0fab188c3ca47af8ad21ea644688e30fce06d23d3c1d502be0642351c163032118f62ab873b2272198231dc8ab0fed18e647687e489bf058c260c75907450fbe0cd911107cb06d4194c7ef11ee1f8a18cc15f221d0c5e3a683158e7e0bfe2de8764858b11b424542bd8b6a18a2101c03f04050a4630984570aed08362609124840f02c4179915283fb1a8c35085a881af1b5c38840378ef200d63ac8794801307c43518034800b002470680071bde079c68e8d1f000a381c01b80d7054a0acc1588e011c4a36f470b81f30da22e8c05883e507c246541008dd100760d4408e81fd040e08143fd88e510420ccc38e8b3b1c51081e68f8d1d000a381c0038def01ae0acc71282a51c02385c0f986d107ca0ac46de8ba307c2465433186ee83fb001470380071bde035c1598e2504ae388c68f8d1d054a380470b81f30da20f941588dbd17460f848ca81fc8403012406a40d783fe00147038e1f0576001c6f78e1104a610a48be80d683ff00241628e0c814b23743fd4037800a381c0038def11aa001470380091c1a02946de80071bde0ac40ff80051c0e387c0048e0d079a380401b82f11b8e02946de8101000e37bc15882bb0ffa239c40f831883fb19e437540a59c3e002470683cd1c0207cc70b83cb000a381c15d80071bde2e8c71282b3014a1ff4473881f062a19cc18b40a5800a381c0038def11aa001470380071bde387c0048e0d079a38040f983cb1746389415986711c2e081c35f82bb03ce0af410088c30692239c40f8317084e0fba01bce1f001238341e68e0103e60f2c0028e070576001c6f781e71bf20e3c11f80371b8e0bd47138693043a201c47288c10ff602946de8ba3040e389435f867105660af2052c0071bde0ac44088e10806f001470380071bde37e411f80091c1a387c1c783cd1c020f2c15d81e701b2017417f821b0dae201c40488e511ce1fec3d481fd01ae0ca41038dbd006e0294101863d0015081e0f98ba083fb07cc0038def05622f5c0588dbc800b387c15d80091c1a001c6f781e703fa38a41a986750e3a00141e68e0105ce0b941748dc71bf2389c02e838f0d26088c403880911ca239c3fd88230662000c5d28204800b002470681fd1c521c740038def06a6387c15d81e7040e38040028df905d608346e380a9052e205447088250f4d00161038e01001238340fe8e290e3a001c6f783531c3e0aec0f3838f065e209c467880d102e0a446e382ef1c4e1b1c3498004852302a402e91bd052d081e0048e0d03fa38a438e80071bde0d4c70f82bb03ce0b9c17282e91b8e37e4713838f00ba1a4c1979175044507f60038def0f5e081c33186711c4a462c3d782071c3e0aec0048e0d000e37bc70083cd0faa371c1758df905220e3c40a88e103f90a4670f80091c1a0f340038def0f5e081c3358e230ce2389431c82bb03ce0a4415584df1b7907f631d863903ce202c412821d03fa0cba3eace1f0012383470083cd0ffe389c0038def0f5e0aec0f380a9052e205440988e111ce384440588490f1a1f523ffc7af040e18e470f82bb001238340038def03ce0ba417682ef1c0237e46e383cd071e))) (q (q (ReplayFast.packedGroup 6 0x1d52946c46b2519207e2268603103e159a952c41724414a8e0a980df02ee4a863ee88e6a53f02b4068529d8b4e073294dc46d01be4a6c4735249a49215a294dc85509194a6609a9249252d4556247848d0ac6455294bc605026a1cbc2b4529582d21302949c5f30a014a462dd873b08b23802947c7590f254a3603984aaa5171354944c8790fd14a1e030809aa50b026c941c01902894a063bc87d4a4ff22043fa51f78e5647da403d16b09551d56305863910ea06cc2ee84d08abb201c0ba43398eaa0ce42ae445b812a116c253527d8b1a21b4246527b967605da26bc5dd09ad49e60d481d2a4ef010c04d5275803e0512409c48f10261592473c7f310fe239a939c589091549c602080d1002e026a937c4710a3d49b6236850ea4d7219445b5269808e118a933cdbd013549963408766a4c712f42fb52618b8618ba92fc153033606fa92ec329037d496e43c888ea4b31a943b352578d0e119292ac6dd0f09494e25d851ca4a3170c31b524f8bba143a926c7590fa9492e33e8464a493201c0bb5247844a0e9a8d3c229234d48fe30785b90c5d4806029868b042d4766259850ca38f180490b51b3866a0e7a8cece011c1a050c23251938d761d8a8b5c5a30ed1457e112839ea2a3171c35d84ab0b461d9a8a3c6110c5d44ce35d84a8a25f19f423051138ea21d9a713c471094937c61da8e269b7b010c023857697b705ac033c0670b512a6e22e8e0091ef168c25248ed809e15ea31ec7370c79239e30c923e91cb181c90048e38c3a36f2470c60717b5235e1a791c691a7096c8ec41a58c4a0692468c5512265233e30b912e87331d241cc48c98b6a2a6a461c60d22bd11a63478468917f185c8a842038cee080a458c66f236522be0f9916a91571b3437448a1849237c20f6c1ed2339227e1289146838718740e1421b83d2086a42bc1f122250cc60f68330865f07b4197433383da0cca196c1ed0659087e0f4821e844707a4111421d83d20872149c1eb05250a5e0f5829688a310fc2284453887e114a227c43f089d115621f84548a1f186428745698aa215a22b2c5510ac915ae2a8856a838f18740e341bf8c3a06fa0e2c61d03891e3e30d878e8a271864289450d8c321432288c6190a2108160f38204905f215c41747eb91561faa3d6c8e10f5920e6470883890cb239c432489d91ce464a44dc8e711ad216e473885a8ffb239c3fe489991ce230a02fc8d300bd21e646988789037234c40d47cb91a61f2a3dbc8e30f6d20ae471882a8f7b23b43de487591da21d23e7c8f70f9d047e47b811e907f23dc41f484d909a234244bc84d117d218e426886288df228423748879142221a3e0c8a10f81212e467884a9077233c41d47d3919e1f4a321c8e50c851e9647287a490e32394464484791ca211a321c8af0c85219645886428bc3227c2f047cf913617823dec89d0bc1163644c858c8f6f225c2c644b990e212e2237c86508dd047e3e7811e80bf1ef402f400b8f6e002a3d6c7ad00154916348822183d20882921c15b038318740e052178b6a18a630b86288aeb16ec3098574a3bb057c0e6510b8c3a442a8e0c5cb242d460e3509182a34b00f48d251ab83d647728adc1f3235545660f891c0840f07cc103429583ea0a5289ec36d22b544861b69158a23b07cc89e4def8c464482394c1f52239085e0f78216842b07bc10a4461888a1182233c44508cd15762ad872882531574094421383de084a107c1ef041d08e60f88238847707c411d429b83e60a6a31ac61f0c6918ce30f86328c63187c318462f8c3e18ba11bc1f1046d08d60f88234846707c4119457d8aae15f22bbc5570aed15ee2ab857a898711242614463888a118a232c44508c9147e310851e8c6f187c31b447b888e11ea151c1f305450a760f9829c854307cc150429f83e60a7a290c6210a411476310851c8a4b188429247938c461e4a3cbc6230f2d001e0038dee868b07d41a2434783ea0d1a1a1c1f506850cfe0fa833e868307d41a0510183ea4402920c1632231074631281d0839718940e541cd8c4a07320e7c625039d1e663118798a45f170491751db83e2476a88fc5c1223d074e31281d288e711cc2d4523f837e17742874e2782ae0af62da861702fa389c15e523d8082026291dc62108e216a291ccdb91cee0944756523786b60d74811523590821fc2919c4950b5148c60b483a2a45f187c30885470c6148b63a68768a44f18346fc48f18e5e489a43dc8f1115621ea915c67f0d7948a60b18192a44f183490052259ba205d2911c6110a8613e218cc61f03ae0c62910c61d02a6070290fc607026637e2435cab10266301a108c1ef04212156471886a8fef1fdc42a8430a43b482c21847e18fc2122c42b886e8fdb215c3f6521b8c0e04cc0ba8dc71bf148663f387dd02e9485e3a88768a42b1dcc2089176806b189401a5213822a097c08945678aa2159a908c0c7036d483e30381331015483603f8118a41718e4428520988da1232903c17f0f89473630591cc8f5f181c3d752058b961d92901c7690d3216a2900c1370f5d47fe3a68764a3fb04dc0da47b3801622843d951fb82a605e28fcc12b0369442630e841d221100de3118036a3ef15440958568a3eb18e43e34891915622423e6c8570f9921f60ba87c98fba1f220bfc8f710f905d60bf858302e90e6620d8398a337) (ReplayFast.packedGroup 6 0x48c05a8028a78b3a4480582b721514f0e3a8816327831d9c0c991e7808e19f424e84649beb0ba414f4deb802600840664de99bd6095c12582631bd137ae6f5825d048a37d26f5d1e71bd54efe36b931ca77b147c38953bba0660aac75553a7a7764e9c74282ad1cd94e9e15793a6a7773abc81b82ab21112fce150800f003e051a584c1c9016a03ca51fca3f1612031c5f953b9a1c242041578ea6a76f061c04c53b5a14240bc15990e0a7671a1410953b193f2277429a89e4a57716b495d53af8f9a22b29d6c1d503991fbe2d687eea757031c08c53a98a8618ba58ccb190196031452c4b199446032458c53a7856e3ff2992d3250fe14e9615a908ca747441438b53a18fb618e40d8539fa25a06da95cc639257140fe73a903f056a40529cec2e927353e0e7c183871f854e6e36b829c8127024c0468028a7330ab478451e784a23fb285cc1b723ea045283bcfc306963daa7fcc273041d3a067408ff9055a0aac74d4ff9a03e0abc7344e81a0ee3fe415b8e80a0cf055c2da91e6905b0d7c475882ca02f405c8339093054a407a833c2a9055a401a810c01f0295405e83b906705663fe27a2d10526f60332788d0171e8a40841ad8f109e8b0d641ab8f44a02f42e479d835d202d4e5e9cb8e69054a3a329cbc2ab054e401a9cace8120ce0ac47fc53938d0a470a42bc0490295174e30580cb037106ee34f8856836306c42e981baa723286c29c8ae8a71f14442e78628a71b013494f538b917a1aaa9c4c04f00a615da9c3c6530cb21c4a2ebc7f511021fcc30e80df08da1edc2eb850ea55b4ab43f8537f9c024dfc70653859b8e489a9c1c1a903bd4e067068e01024a4dfe0288144a6fb17a42f583e8852316ec148537b809201342bb53798ea61e629bbc04b26814dd605680f6a6e7388c8cbc7d5232e1e5a15ec53b05794dc698986aaa6df1a1c330536d8b2e1694255536b85663ffa0b2c165221d4da635580850f8222f28f3c1310c02479c8ef480b826a202a9b3c5f30f2d4d9603e8174a6c7031c7194d1f826616c40cd8d1ea53b4a7431993618b2a165c3ca529d8bd617a494e87d4912b186444a527d8c3211b493e535f833648829aec0f1039d224609a88908acb180c2268564901718144054d1f82b6347c92152a388da4a8a9adc29b05420bd43bb87929d2f3a5c1559070a6b317a43ea4833906644329a5c5970c6532d69a58cb4a6a74d4c9ad935920d54d6e15282b11d094d661558e90a6a7402c9a98ffca6af0a941599088a6ab0ab48545353854e39b29a8c2a505623a2a9a7c04f269b1a2410b534b881e2e529a4c1531a3e488215ec07d05794a8e03e92a2a68f180c2b44493893e124c2d453458d321a5c2d453438bf615a2571c5ad0b6216bc57153418d0a085a99fc15702f14c3e2268566912318149874833912220b21cbc157064e10443a4921510660e5a99ec1a10c1a06da556caad180d4cee1d791e8a63f04c498f4aad955a2ac28dcc3ed066a46e2992c639036d2ab65fc8aad264a2c3299ccdd102ed4c960ec8a411692235439581330c0e170c99a91ff17e2303420e88e297b31fac42247ef8fde4c320a6c07b02e905260a680110291233e29c80c7119d2ab65ec8aaca61f055c397932497b34c3c6044aad95622c3499c8133155a1d44303897f130230246058c0d17b21ffc5fe8bf70faa1e640d092270bd217cc3d787e70c721cac40888a50ec6159c31486950896113429392a517fe19e427c5339961a2ab409986071812302c6068bf10ffe055c5fb81a1244e1ebc3f386390e561f7440888a502ee159c31491ff0906171c5fe433d867a0cd43a05337801e026a99ac5c322c523560a9819b0b6204cc30392490ad22224449914b0fda23540df53338f9e1f8a92ec0df24b94cc639591fea65f18e40da532da6121f8a995c04b01994ca605b8028a4d749ac356532787da1d4497f83350ece0e7c1be837b009e19fc1358212a64b0ebc40553238bce18ba990c7dd02ed4c7e1d78178a63b02c414f531b90621f6298cc06524794c5e22485f6a62b038c0df5313912e002a988c07f022d4c3e3ce8c0a97b31d343ea87750b8e25fc4c08bd8a61b17ec3144bd98eb24c1c5ec91fea6171c343cc5309a2964ad2983c751260b47fc3b487d50f321cf434a8e22a60708948d3839f067600a2980c7d50f3247fc3b487770eea1a5433d8660a5ff165c2ca888ca5fb104c0e152fb8096085a97cc31b086d4bde3ac870925494ace06f92b30a214bd635d8768a5e7037c08952f181be06fa952ce230fa930160d192a4955b4bc455685b518094bc62d885ad155d4bbe43188049be301ec2ff8df0a5db1c243828660a5d7113409b88d0a5d3066c88452e782fe143a972c19b0381496e23d85a88acb159492d84d8a5c71f8c8a5817f256f4adc0df52e18d0e118296fc16101394b7605680cca5b7058c0ca52d988e2147296bc19b03694b56046816116854b4e25987cea5a3169c0c852cf81be070a966c1d301d70394075802890af01ac42b52cb8fde18a2964c5930b4a064a963c6b90cc14b160a781bea587025c89b52c18b4e065295fc15f03294aee95d8568a57b159c95dc6b12573229431452b78b12143a95ac40f0346490a959c5dd037d4ac6238854a8dd71b2c37552af80ca09f2956c63903654aae3089142a553168c29252a7818e)) (q (ReplayFast.packedGroup 6 0x37d636b8df49ff301147fc52978b8647fa458c5b1252d080e0f38202807300e445848af85e622ba95ec5ad0bf64af29a7c15f27d130a62dc8c28a53b076494e529f86ee4d3a114c163253d082619a820b041208a29fbc1db10914fa60ea910e947b155c51e53cf8eb222329ddc4b327914db62ac84470b961d342d4530da19e43e41ac9036a59f16541d252c7940627943708980a447111422492229e9f16e43078e009e3f032c4844e098c2218ca6fdc74d0b1537a63bf85f69b4b1dcc3b789c69b273c447a7834b1e3d363e38885249b1700543258d6784e6084a450cde91ace22847fa82551bf536169b691349af74eec8424d799aee41f415990689aef0a94156909c9ae7188c2ac84471a5f1d646974d71882e4b3a6b6ce8f1d4a0aa47414d679bd2382480882432099354e2fd939f1471353613a940c9a7b068c3f74d3783422382699c5bd0aed34c62e58559088e1d44697c1630b5134b60af8b9e9a2f471c89691de8fdf1fbc0e04d0382d20e9a65ac5c725e932ae09b860707dd323e2e591fe84530e7c114822b103a0f9e0d383e699031bac37386cd0f2530a6307857697d303140638b4487a315cc23343cf87a2177c1e74bb78d6a4b1a470c5b111c12ec634a86d30cc12e562e1874d26012d8605b86d7279d2d766408d6f1b0a0b6c6984b3d883a105c5f44a819aa617bc21b4a558d121d922f7cd931a9a17bc52a862319b5295659e8c29150217bc6a6862516f217bc6a6859f0b420e9c20e8c6c8bdf2cf461485ef14aa2a049fd8b5d082e10746324b5d95024fec5ae82e917292d769fd86251ace35c41c58b6495030bb4172878d1af529562f78a8118522cf452a82e51ae5295631193fb16ba2d8452a853317620c6c31182e71aee35c46b3838b176e09341278d1718be35e252aca5f081e29525b0c6210c462d8465545ef8c4618946478b99191e30a42f785ed07d20b941738ba11763188c6498bb11a59323e61485ef0bda0fa417282e705d22e845ca841d0c421e3469e8c7d01be29425cac62516ca1e346474a8198522cf42f785ed0c3e189465a8ba107d20b9c1728a81172a2e42647cd6d0716363a5cac61f083a322a540c6210c46187c3128b951502340c64780df1a5b34b41c58d32996b1884311861f0c4a34dc5ca8a81196a340c64780df27f60bac1728d2e9a6f187c3128b910c3e105c6584b3da7d234dc6c58b3d16ba2ec63118bb101be2a125d8c6210c46341a5aec6230c4a2e6259ecc290bde17b414383e916ba2cf4176878d1b492cf631293fb1ad60e2c9868b3d17614fa661485ef0bda0a1c1f48b5d05d64fec6b58d8b07162ecc986c24d0482093c68d8d61280e36625aec59f0b420c6c9238b5c98531884311930d27ee4fa438a919f185234da07ec6210c4a003400780fca7ef4fdc310862501f234e29fbd30d27ee4f749fe8da4a7ef4fdc61a4da785b6369a9e1c27504254c362cf86230b22364c9f48d3727861da49868da528371e3461b53c385c60b746d293c31ad5506611d8280a82f35cc1568da0913f07a444f541580ca0262a09c1f30542196401454119b42360c1598d60a767012c9d9540f81620a6aa06c67f2817012c10954099afe0ad46c64d558d3608d2199c71d0665029605282049a9b35546a6522183464882a03c67f04ee0114109540584e250129f8c8711169355621393f09a9b35342158d549a5734543d08d0e993b142453a4c718d3e08e262fc6210c3e12842a64b7d894202725b5c69b04712da606f8d2a96bb188c3128b6916ba2dac64e8b7c96bb2da4311862516ba31c420b8c5ea80b1a6c0328238a8071b0c14954018df234129ffc69f04694ff616d8d74a7f7167c2d083a6a7f301ac11953f78c46187c9fb8c36985318843128a4716a2037c61453f78f3a30c288ac50922292e862f785ed17414f960328236990332049f253f58d3608da9f9c8f90f1d467e8cf8d2f05c635ea8cfc2d905ae34f25bad19f17152da63128b69081610141ff8b5a96d3188c3128b7518d20ff45b44b758c4618941fc840316e94fc630f862503c54fbe11b801d0cc12dae20e841116d54fb602c93de993b103c64e53eb8d3e08da9f4c6210c4a03e2197c3cd070a0cba9f3c05904414f966bd82c11a79354e30f862503c6354a9f1c68f0d553206310862505760b0c16482cf1ace34bc03580ad01f92e2e02e82e127bd2d8631086230c4a32045c5841116c132063108623082e103c6404b3d882e2cf29f0ccdb19b21e7466a53df8d26087a9eec6210c461c529e1c6210c461b5c34f8718a61b188431186d70d2a1c6251dc73f278528e62d6930c946b28ec51a879d14714f6e35593d9912e203a9ebc69f22b1162e2e58768872b0d5c81d4393872a162c1c953d5816e0bc414f53d3806243fa9e8c07100d6147a8b2c6d122b51b968b286e4a79f0bd414f53cd90c61f0a1cbc3af072d4f2e3b8840f0c1a066c92187f10c72210441181b707aa0abc3c253c988da14bc28749df93c2277c014529f8b8a076c0c850b581e2478a7a5c72306853c6678c8f4b204e0d4485a501d80824a7a7a0c357069a401a78ccf191e820d5c80e4f1986960d3478c50b7a16e0d5c1a6901ea16f40ac1a890b6808f127433e804708cd4f0e2e581411c224f0c2bd52f38a5a4bca9e3c569226247322b2c5af0ac9048e33c9264816b) (q (ReplayFast.packedGroup 6 0x53cc10b552d8ea2491a980c7590b7a4c02a95cd330e810b1e02e82c7043d40a6804902904963fbaa94cf1306aa40b29e2d529278a0ac47575529856e0acc74854f5a06e53d49e255279eee3bdc2b18f6caa4b07f492d523b8db20a72903c13111c5389e2a08e26a3df12cc29680e10a22481c8f7455b8aae156a51ed23b147a156e2ad8740a98714eca61552382be075c0e855218022003c1ec82a10cae0d12a8fc02d0cca133ca8ec48708a1546e0d088e48db71b6c14f4435832a10d4032826d046d546639487d4aa2f034c8be551582d60e8aa89c13311c550ce0d183fd03854e2e0a785a5286503be077938a933b2674a88c1630ea24e92a87c0470a0154363ac930aaa170eac21855098d6e1acc71154c982fe452ca64531186264c42959c0df229605fc3cc86f32565541e00d802101e52a6e39d85bd15354d0e2d69342a61f16bc98751558b6e4552104c1ef04114f1e30393c69e8b155c7a245d78a62175a99dc1572675204e2d78812a5d716bc97555058eb24a92924c5b12491540e29d8ce0a5534aa43cc550186da53fe3918740a2d7164c8b554fd94c61e8454254fb8a4e15523fcc0df0ff21442a7cc07f241153a6a748afea4cf001423c9266a9ef17643ab41ff8a7601f40ff54f5856a39b2a79c0150cc153c63408740a91f4d34a4782168ef71dec3be8bb7034e1d3c3b354ef8892111428054ed99b61e7466c54eb98b61e7462c54e98f3a2bea1ccc3b50731539e57d879d15f9539689382ef2989538e683879d1a094e2e25d938aa97352e466054e198da0ed45de54dd80f65372a6fc5bd1c210f8e19a83e3073e0b9421b54dd876a05f2927c01d0046111c079851e838b05fc8a580df038a070c2c4924ea9b70c34528546b81ba51aaa6cc30d18394c5e2ac9316a9af058c1d154d5811a48a289bc08f226d534e25d85208fa71f4c42f547d897651f429254d186222fc2a67c53318f90e8631083a088bf117c2bb54cd89de138c28e54cb90b622daa64c0df25674acc2c48512a98f01f400252fd83464bf2a62c4bb0a824b62a61c07d022d53060399228a56f12cc06f92b6a71f037c0df87f522962204451938ea5fb037497e48f991f2071a960c595258152fe0998568a97b004c0128144a97704ac0d954b98a5e332aa5bc2ad1f2552d6018867104090f4602883d0a9670adc7d7549188065242a58c68b08cd52be426880ea95b14bc3f751f9a3f23832a55c24927d910a62148fa69043452c41054a981b2449aa53c1f503e60f8aa52c70d25b1528e4369208910701ac11c47f991061fe40df54a189f613fc34186e8a93f338c2978cfea93b1b746b682af056a41a2a4dd23507a9482e90581b6a933031c22688d094f700c41024a6b94f629ac2268a70a92f30d41868a82a92b182c06581b6a9270c3408b5491880e3042a47c45d0af952362a28c7ca9171b845f854898dc2032c72f4d71834635c2a43c0c5036d521603580f2a9070894a40c759074d4a26259928909a151fe46e81eca8fb16642fb46318a8618c2a3dc45d1e9d51e65728aef0a62286a971c0df09664b8c0db48a191422c12945c0c725164842a3bc40318c951d6259850ea8e734043868c3088e71d6c239547186262f3aa37c7590f354b0e0b192c2a8b31704a2c44c38db6130aa36c52d225551ae18681148b0f037c25986090c3a068c1fe87710386516c3f885870f794a36225928c8a1f14b4287511b8b72446aa34c5c108e2151425354678a6e0462a32c7c5022d518e11291b297c314dc5f054618b724dec24c545f889a301aa2ec22504f5516e30e84b301be14b4a1081bf0b0a1ef43f854598a8a18ba8ecc4b302fe1f3c2c291d8a8af408c85883511e8d51560fe82389bd3197432c84491bd1363e32984470cb211246c747c98f92045a92bc12506891366119823500de07f224cc5b92236495c6144465893236f423244d389a6173c26c524b892e492aa29c6e1181911d62ca85970745024623a80910955514606f850ea89f018404c544ba8963f22a26c6892815512e78481731bc9059e1cf83a702ce0d12a24c15325e1511e3b8876f197151161a58f42a8871d643cc54418b2217daa1fc82b06c550f63448214a71711e42924a3d8c4211c451e444188824e2a69ec40f1a794abe9578284a877104c910543998ea01f452952afa55e026aa1bc6e101921352a1ac9a9135a00a2958c4ab256212a2a19c1bf01b21492a18c065013950be290852508e2153aa16ca3700fa2f0aa15c22f1c4550a629a8a68a84f03740e1542585120f52a11c00d001e03ca412c5c10a8a2092a10c4b301be06fc93f850ea83f1b8465b541da1c242241e690bea7fb111c2ac85a8a7f70bb43c952d18b2a4b429d2c1f503e20e92967c163259e06528b0c2a72749250e25684a70cfa4582045c5510c061ef2044c943128a00a2000c0890002022a9f7c75927d3058c92353b787020de43918346a6b725b44b78028a697073c0e885eb26954d563708b48a61f180c9874b1983e24fba51fcb19147d202e397880aa423182c908531f816e4d6a94cc5b125314b5e0ab931e903f16bc40f52bb80864eda2aac5fb25750e561ad839489730a949aa445b8b76116a237c60125ad047e2aa811e8887110c25c4441888211ba9b6c62326d90f4634383d0a63309b498c53a98c224ea29d6c15f2759) (ReplayFast.packedGroup 6 0xa4e14995e719150a4e02f815982be075c8db85eb0399017e5288b650ffe31942668c8b0b8a2c5c02f85270c5e179c3088c9118ee031c29685372bd631f463994a51829017e58b957b18da1ffc5b29477099a322c2e2819b00be056460a914718ee182c06381b725c61f8c63e914b0e1a070c06c93230a41056658b819b229a031caf7405f962e55ec6368b650336017c8a68077818a2fc202fcb172af631b43ff8c6516ca51dc2668c8b03361e1c4d589a72172030c06280c7018231dc2a3854318e631f423680df038a50cc3f187f10fea2104440851328a21b142ed85cf07aa0f4c6fc8293023a205440c87ad109a01dc0ac91d500bd42e658b957b18da1ffc5b284cd191617140cd8c9107e6183485c80df18fa4ea463b80d30dda522c757514da84e4534a3550b9962e2fc4a6880c521714b8e0cd80c70a5a4b8aaf7c62f0c2231daaf6d11f18ed55ee2668c8b16ca076c64891b72af617a43088c772bda1ffc63255ed8a4e294458b80c7267a57ac3f18c15256e31f43868796abd74bf4194933c899b2d943a695eb182a2c5c0cd8623135226b4af687930bd21db42f987790eea1ddc6488c65082637ec6478bb72a121cac63985b3099a56b435e92e5029e17c42e59344899b2c5c30087f1229618e441188a3036e1e1431480bf0dba133429384ff18ed57b64d489ad1bf656b4952c695254957ae4d489ad2bd3172caca55e78f463242af2cc910f4631b2af1c7370e762faaa13c407284d57863d18c8aa46b48d4ac855df8b8e1da2aeec67d0ec1576e3ce8c92abb31e7464855d798ca1ffc64955d58c72574e9138c90aba3443c63244ad8b8e12b205ac15f0169573e3a69359228557360fa81f1073d5476334951cab9716742c985a50b324d1413c84950d795726843905f05a63bba8b7d16f043d571e309845709f1571607887930be617d429285a503a546461a79190a9ff1d442e591c10eca19eca7f55c3812e44d2ae0d2d1258204ac039881eab7f03fc0bb54db8a9615d42a6549184f206320e3c5d7038d3046a6d8c1496b72d5c5b8832716c92d3e188890e817302e407b4b4d98222d3c5ad83fb16992d3e1fc8401169d51de1fe94769a5f188c697406782c2019a608c3fd292129ee1578ff6873b19141ce46758cea29ea1c7c3cd05a20e3c60854c182565302adec7510629496623686190b6e15440998607249205dc39587d90fbe1d5c436874324b248222e6c15725ae04c43ec87db0eae18e42ec85cd03694d5e01b923b27361e4a147c6bd0ea20a3a25cd5bd26ae12e483555bda01640dc1548ffcab77031441c417b876a01ec0bd55b984b209347f85237a0ba090481950d39e8e48dc86955b7ab6e0d3c1ac9018ab6f408c1a990b0ab6b09d410855b384ea1af2ad8c5c70d7954663ac951909bd56be31187590b5217c43ea48138a6e113440955ad8b1619ec64748218b0620843f151fd8c0e47f2ad5c5cb0e9a057c31281d7236e17942f485eb0b521e5c88181caab53075cabd55a78b964bd28c8c3c5232255a2ad2c02f0cce121c2b184532b47532c35655a185921bfaacfc1d9039d56763a883a2ab371b8460352f987da4be2318c6110c610f9e446816323661d4419a92ff07da458c21c87690e7a4e0c34d83e6a4831a8c920804302950cf63a881630746172c8b191c10cf60cf2accc6e11d5d565e209943b246a564a43dc87b0f09550eaa181d08453172c0b187510c3e4cd40ed82292ab255ec2c5924106de1794249867b268a0e9413886bcab2b1e648ff87d50ed21c2c33d8e22ab270684a1255918ee25092ac7c771222d56369318660ab17150ca6940b583ae171405a9522911b1d44446558980e208daac3c5c3245902d605a81cc811f05840479134a487170c3a687608fef0eac3fb9242ab0b183c6de8498ab071cf4ac0c6790ec510a67e684291f8155fe3a68798aafb13242418450aaf7171431b47b18ac61ec48c455799d8e3dac16b8f60aaef142429f4829823a1c74ab4866d10521dacabac7830e6155ce3d18c08aae3002411c806f0b512dd65ba8204aadf38cc39a8e50a187005c007809ca077430c78a903b06aa4062861d0c31e7a0d4c7ab50c386ba0d44861556d802e003c04c556b823a04e2ab4c71d0661559e3358204aacb0e1caa2556384820812ab0d38d203a129aaafc5f503a5557620588e2a67f0ecc99f51958b6e4652aadc5fd0a72485a41ccbd90371110e41c8442aab3076c8db455d8aba4c3a96fc1350aba22c295bc17f2296066c95b52898c16446c7a7812b08964a240d847b583224b7c0c64735823a158c38e81390f6a1cd23e9c1390fa6115202dc05b010d555eaaa92b10a9d55562e385c30a9d554e00c801f01ed554617b81bb0d3e03e49c387150e2600d43238e22aa9f24f449d840f126d5536305860d19ed552e05b82a2aa934ebc08a5547850a09f4032823aaa8b468c46e93e70c820cc27e1cfc31f220f347d9479583aa057c3a68794aa87172c05ac1950322018402180b4aa830114a9fc67f042954f605b829aaa771c8c1a052b98c12031c95c933caa73199434884890d5554de228953590b62022a99c10b1bbd54c644987ed036153d6030809b001e03da9e2d3c529e905c62db858902e212322bcc5bf0af11b6636c82a0aa5f430c81d834b21a541d61449074aa0714cca8154f383de))))) (q (q (q (ReplayFast.packedGroup 6 0x66c02f8acd02a63d3c88d844b02564a9c8e687f10fd20b140df887918fa036426884b1224900162568b1700162d940cd805f159a054c3958a510bb632140028c770c16031c23c8f4f2236112c09592a7239a1fc443487db0fd20b140df817710f231f406c85b709a21e0463984b1224511e65288b17000a31dc063860b095a002c5b2819b00be2b34645939f238d0016528800b16ca12b42ed8c8500be2b340a9872b0aea31cc2db800502ee04ac8a8400594a2002c5b284ad0bb632143958575162e066c02f8acd02a61f643ee914b114e4bc40df91c718fa036406e8c8b2282150c60a911b08f249dc00245db962e066c02f8acd02a6181c09985b102ee1f643ed87dd229618e435888a725e206cc8e68567238e31f405f8c770896322c25d84bd8c22150c27d44ad962e002c5b2819b00be2b340a9872b14a212b425e8c85026616c40bb87d90fb6452c31c81bf020606ca25eca510e56149c060923f191512b658b819b00be2b340a9807d021a041c63981bf0fe218e40d98c85018215d46458c770bb6446a0d9c607026606ca149c6bb0959002e0058a51052631b464885270e5612dc645853b0f3a31cc64985c723fd12de2e181d90c6d0a4e3958c910cce57820b8c74d239d002e5288293001632140b88c8b096e12f4636872b1922199e94b94a4897b03640ec84bd18e62c5c02f8acd02661cac8a187630c221a9440f8c76897b076458b805f159a04cc395922f18ee324406381130f8e18e482492272ba112de3958a5100be2b3403e807b0ef631ca0b8c00b190a1eb40a8cc6519221ffcaed400b852603643958a51097a322c25b80f1182a002c060c53b0a7252ea005c05f159a16d458b91c7114e22b442a87dd0f9a002c63b80c7022a0c1c5f8400b8abe1cac58b805f159a26ac4d384c50aea4544639812b00fa044c0ba8177018603042c4815102aa05c4005848b0cce218c22a44b780be2b3464585b50e562c5c52889ab134e31f4a6794db238e228c45388ad02fe21543ee87cd232604ac90d8c770aea31cc03e93c908da4824a61811302ea05dc25b851304c2199c34786a9018605440aa9312a437017c5668b17238e22b43e688a510ea228c0bf80c70966179c28793bb0226112c2358c7300e616ec253519380be2b3458b94cf238e229443a88a302fe31f4395915118ee179c9dd844b18e616ec2bd51518e56537a608c0ed23c912f63958f4f223604ac225860f0b720a4c06c8b1714a212f40d887e9058a1f2c63e80f110de31b460881150a4e18ba25eca5100ee2c5a149c72b05260e8425e47e18fc205d2437c1d910910e8652883a118ca3d3c88d80510896183c2dc886f058a31f49d4862f17c3492c3b1486f962e570488d43a1a23604ac7a7844b0c1e2c5c02f8acd14a226a44d681a917c206c40638c770aea0e846398c7d0b6e01f4298846d091621a443787bb29a249e25f0c1a92b3e31b47a7844b0c1e155c3128a51135226b43f48879058a31f41d08c7717c2149c91f4be1962e031c30584d1096217dc3bc946a8f03017c566846b08e231cc2db8be08743183c2ab947b2b160e848a0869d034d0b163f488790fce215402f8acd162e179c63b857518e616dc03e85310589179e30580c728d912f6149872b162e017c5668a51190a1544303813322a231b425e85e70c22324463b80c703621f8c3f387e9102221e49878c73224a31f430c852d096613543c087cf034231943088c77162e017c5668133018e06c43f38811261e31ccae983bd0ef7464c5d944bd852632148a88c6d0e5612f4528455d8d4a528a25ec5c300be2b342d88b17026618944d489ad0c5e149c2ae83bd0eca1d8c5d9859b0e961a9435d86b9176e31cc03e881f18ee150c25e8c7d241221a431c921f18ca06a43bd85f68abb170c3178527162e017c5668133257a324c9998c7300fa486c2ae8c6518ee150c63e957b24b14cce2e1862f162e017c5668133223e151463b8c7d018e12cc9998c650362574e02f8acd162e1f9c3ee917f2af7053c93c53338c36181c2a881a1243e1dcc99952bd80be2b3458b874d25021d84632921b00fa01ec63986bb176545460ec914303b21cac2f5904903950a4e5288c8b0526206464287ad18ca2c5c02f8acd02664af422586010b6a18a445387dd0e5649e40a7817700e601f403d8c7322a22eca3d6cb1700be2b3409986010b6a18a43d688a48527322c5288819162e017c56686010b6a18a445286390e560a4c632957b18ee537cae0c12b2ba555ee58b805f159a16d495c8c908527322c93c85a7052553460a78597162e017c5668e011c1a112c0958177254e01f4a5dcc770aea31ca149d28105251b168a592e480bf1b1402f946ba8d6324aa52c79f1925206640c853b18e551ae3cf8c908d8b294402f8c9318da13346458c910ede2c5c30681db0b8a1b1430d8849190a556431b85510c2231dc063946b18e6151463e84b30bc21fb4a5d9477831a4b44250858aa8d7294458b84cd191631b4aac861118ee031c0ed85c50c6e149c4248c8519225144395948b0ac951463b192050d4a5702906d33d19214756187920ca29b057c0ea81d0a173037440a45798e7e15e240cc539299e449c63b4815883e070a3d6d5d5162d1b1658b819b03422d949a78c648bb704ac8e644cd80be0a4eaec8c9280bf017c149879518d9) (ReplayFast.packedGroup 6 0x209406480cb141d209650c80c51511207eada802d009e083c11e826710320abc7f28fdf100e3e2434880590d5a22dc45e885b0f821144064808490333e747cd8f971ef2547c24386912b45201e7f284871fbd1f867ea82af1f251f1e376871e8f5b532c357471f8b76034c0d246358e4e0d122edc373269916ee2dd82b5055e3e322ddcf9d054e3eba0d2ce4f1cbe0aa472640eb81d606922c4d1670af5144e8f884308a1f17042a2932325b114362e3880689ff171c3a892f4840719dc22992ef040512ee21d91db0ec512b647a85f5006912ae0af927888b7100c1d98d1e8743181c09983fd11c50b163a885cb23821ee43b241c782b61d2420e81c6839311b42988512827b17c43cb40c1896650da02fc1330acd002e20a9592800b26a44d68a510016149c002923f1916206429d8539299e03046398c77097611c4a6284570b760a4430995c71c4e129c27d86810d961a546de8061015a1984a1a91e50e3e048451e4005800a2c5c02f8acd190a181c09985b10ad2224c3f6813d191632443ce81c8827b324402f8acd0b62001458b8607026615a440888ef11261fb4005852714a247cc0d88785017e031c36e8c770c22447c27f8c73097614c463e40e78c0e52fa005c0e718da002c58b805f159a294409e8c77018e170c1628c3f02620ee40d887e30fce1fa431c817f0fba21e4428817500e601f403d8c7317661aec4128c7d0966179c22584ab08d6143c28681050de610c43c6957f19250b165288b17027a31dc063800b000a017c56682c5074232142d89531268d0e8600585c3027a183c91f873f1c1a38040a18be0858b170c02f8acd162e04ac0998c850c1e1cfc706420d826248640d8413d8016447c63982c5190a16e49d48c7d08da294402f8acd00fa18440738c6d162e04f40a88c3f026205d43ed863919221e7c0e4d2272bad05462db873f0cce3804095844b0fc104f61628c850016184454d85b9275231f42ab820d14a2017c566911f18e601f40a880e718da187c00289a9135a0ee461f83150e7e199c3a5874d0e9e0e840a1813d192619840e480eb22723054a7a86f91c550b16528805f159a002c88f8c7300fa16dc0738c6d000a2c5c3038133297e4924447858910da123435285c30ed232443a694a4841b4aac005415181ce002c0028a5100be2b3458b8b6503ba23544248c8481cf002c58b805f159a29440738c650342054430887c7058a31f488f820d18e601f422d81d90c5a2d940a992f10bae4a6c3a18bfa88b72c5c0d0800500be2b3442488e119090b163088543041b0014528805f159a2c5c91f8635190a076446a8b6482a32c5c0738c650342002c002805f159a294463b80c708b632140a8820d0fc61fa48a587cb022621bc06c8b65058a50ec6028c7d182a324c38693672551083658b80c72419054658b805f159a294400280e718ca068463b845b190a031c005807d18e605440958c290896324499e87e910f2179ca46923e82a3002c528805f159a01f46398b17000a039c63281a118ee116c642886f16ca0544106445b826616c49e340e788b6002c58b8a5100be2b3400280e716ca235464281530f8e1eb42ed87f30fba05dc0958131095a446a3d6ca5100be2b3403e87ac8f8f017c56685b70f5b447c63945db80162c5c528805f159a001446a8c850c1e16e40cd815325e206fc63e80d901ba150c893914124ce305222dcb1714a2017c566800501ce2d9446a8c850336054c0058c7708b631cc2db807d0bb61e06063860f0b7248443f387dd02ee04acac294611b71176e58b805f159a0fb49088c3f0fce04c4990445b94a22c5c63b80c70c16039c5b2800b25c6324406986ed291631f42a28ebc858b031c95b87c525e5083602f8acd14a201ec5d9807318ee2c5c00288d5190a002c16280c7033647343f192b718fa1514106946908e2116c06785731c8105465288b1718ee031c305805f159a001446a8c850336054c00580d9037e1fc43fa863910ea1f2c8e68113025605cc614844b271a44aca468ea281cf002c0028b1700be2b3452881d9221e053c648860d01ce321409985b10ad24924449807d0fda31cc9178c77018e06c2073c86f00172c5c02f8acd191618040058c3f1a2e054203bc7a510b21152005c5db00ee001402f8acd162e322c30085b5238e229435894bf190a002c63b8613114e1f7431c8a51135226b43c08c6507da1eb439f94d121e249e4a6d80e718211eb6645805f159a2c5c8e388a5000a18042da86b1297e3214005866718ed1e0658b8601034206d43bdc12b0ccf1cfca6f45dbabca322a03bc05f159a2c5c64591c7114a18e43008a5116ca066c03b81b680172c5c02f8acd14a2031c64591c7114a18e40d8800b000a017c5668b17191618042da91c7114a1ac4a5f8c85026212b639f8c3e8017294458b80c7098a322c002805f159a002c639854f00fa3afc9388e2888f3005c067400b800a017c5668b170c0216d48e388a50d6252fc64285bb14a2031c43a863900161774883844b0af604ac0d8400ba4222c5a002cb1700be2b34528800b16ca054c0cd84ad000a11e46458601238e228c452914b0c7206fc07f81b688f3294402f8acd000a01f46398073095a002c5b2872b2bda2c5c0cd805f159a031c1628c85026616c446881b308961f8ca3492b718f90b1658b80c70c16)) (q (ReplayFast.packedGroup 6 0x3e5c8c394b109e6157ca47834906ca3e3c7c8811d0e3a05cc09c87d70ed61cca01dc02f047a000c7b086dd0b7606940258f930bb63e8433685630076218c3e18f9102e6235c6088f8f090e0d947cd867f25f500ee01780031ec21b742dd81a500963e4c2ed8fa10cda46248d284870dc23e6c33f82171f220d241b281730e6a3e3a01cc0031ec21b7402294071f36199401c85bb1f1a06947c9803b047a09a47bc86910d5222d48d182c716c900ee02285db1f42459c1078f9706ca0dc47c78efb1f22158c46b91a5098a1c7a01cc0031ec2501c7cd8665008a1b747fc886f04e61a243458fa11f2e1ed43f08e4d06ca0dc401c400385660ab47c682b71c9a020c6eb80411a961b7450c89a903ee23440238349040a000c01f803b03f6283c77d837506ce034c0668a511f1e005c00f871d078626ac29e847d0aea126c3578147116a05bc0c18097234623748c884af070651547bc453d802e430c04d826d02de3de424ec38723210f0e13c849d21850816023834903ee234415982ad1f1a0adc72680831bae01046a586710dba28641e18efb01a6033496e84c5002e3b2c1028f9b04f2430cab6847d0946128424a8635224e060c9a28f9910c2217440188852ac63de4a0282371a5e0bb47cf850929c614f2102c6dd1352011c15683c31df60dd452883671f1e1c7415b8e4d0106375c02082b31f1a03341a481f711a219c412d82050ff620148d188dd112e12bc7bc826d0d5e20a623e90c28787011c1a481f711a20ab40418dd7056e39341598f8d0ce21b740958b170ff620148d18897078626ac12d8a8908fa20a43554a89951226b260ac01701992a261368f79008203340568ecb00ba49141c58f94935b01043dad0c301990f0e33882ad05663e3415b8e4d0106375c0fb88d1008e0d2458b880310c2010436e8279078618d42e587b48c6b0ab40418dd70ce207dc36e847d093a12845448f99099211421e1c041013e55b423e849d01a22a24052c4c508a1011e0fb88d105660ab47c682b71c9a020c6eb80410ce21b7450c89a9078626b401d8357014a3e6431a80471512132458b880310c2114423e84811f361d7c13c87b5013d2c5e02082052ac608f412d8f791f365014032931902c602742518190808f0d5c01d8b17040a558c12d8f791f36501498c91bd008d2c5e1ab80411a961fec46e80d3019a0fd4279910507960f747ca8f8f070a07b231ac6dd03ee234431a8a5090531a34348868f1ef23e7c032826d0e430bb411b46358dba19c415682b71c9a020c6eb83c3014a26b41ab80411a9628644d480d3019a18d4279910507ea0f747ca8f8f070a20a231ac2ad056e39340418dd701a6010406684bf0dba07dc54484f90ac6184c3c18c50814b26b40208d4b143226a40fb80a514a2034c06684c509d213b400f91051512158c8d288d71f1e0f7431a40a5808226b41ab803b1a9628644d480d3019a13a427691050e420fd4a9583cb07ba19ec7ca8f8f13560e1412d80a503d90f0e15682b71c9a020c6eb80411a9619c436e8a19135207dc06980cd098a007c0a581450abe184c0b79105162e13a4544803f08aa0fdc1fa885f084e0f7441d8f951f1e0e141a583c2962f0ab415b8e4d0106375c02082b31f1a1b7406680d325ba3b2c25f86712b8e430c11e827904da26ac7bc869100ba45bc16e8f9481070ab415b8e4d0ce21b740fb80730062020c54488d104b2305458b8efb009231947cc957d10c2200c06980cd040a007c25f8359029613e42b88fa098cb012406980cd098a13b400f814b028a157c2df8455032a3804430816310063d2c102834b1f1d30560fb88d104b21b740418a89006201cc15682b71c9a0acc7c6867113520d24a5a87fb10062184400845108aa547423e855f1f36305477d804906ea033400f8c3f828e4b049024c15869246947d0867b06d23e3c08e95651ef22ece13791749003131406940838dba0ab46328083100226b40b98f908667047419948018dba26a415682b71c9a3194041804d006201cc33881f718ee08143fd880111b623445d98fa106ea31ca5d9c8dd02de30541b38f8f1766157c0a3811b2ad20e147ca4c1582de05240a2855f024a3e3c5d9c71d0e65020e15682b71c9a013401880730ce21b7461f8efb182a31dc10288030f822ecc0414c77869231cc52883591f2131ce026857307a2052c0a4815d226930fe15682b71c9a19c461f8349162d30fe0268031187e0812632c2591f2130fe40187c11766020c60ac04d01a64b742748ecb020e3e6258bc1f7162d30460438bb380aa2d9696e8eca962f23440b98357025601cc0c68ac29513283c7b648d19ece0ab47c84807a3764a7c344934d25f608f40158053008a2a242dd88d12b6a099c58b8f9d1e123f7c4038fe528963e240f580a7087e1a4402c80870f7e468c3d293e7023a0e0c8908fbc962f0abc77d8f971f363e447bc84872a3e05cc02c8acd90c61f0c0434a89847a38cc0d28e5f1cb236c4ada82670cde39747258e53090e1a4402c8173010e1f0c44b86aa8fc31f8472a4a519f420ab47f44a199a920ab46ab4a0f9fbe0ab47cb49ada7323bea4d5cf9b055a3f924d4d4b71fa9269e348916e80733bec7c78f910ac6235c01c48d19bca0abc6eb486f808a359a265c02d0996547240fca6f019628a2331d18d06e2198c342881e904b) (q (ReplayFast.packedGroup 6 0x334a2a801f02960d9cace411f8d86047c42c4205aaf20f2c14b412d80ae0c7208fc87108d10346175831c814b00e415786c3055207ac0018691014a03446e98251095e0b1c8a7828b05aa047a068c00300723d9c1578e4900821a4412784af229e4b7476340a58d22000c01c82af1c9219bc01592dd1d8e2344127805a80af19bc01c82af000608f402b802b00660294288869101a2392496e805b1d8d034605285110d2208f433782af04e6016c19540a5847a19bc15782a91ec6376413484671ef61a4402dd3db229d015e0418039055e0aa400180570c821a4402d8f631c9e3dec02582690bb63e946ec8fb100760d241ad834f25f63bf47d18649024a44041cd814b028a16fc0ca405b80ae1a44320808300720abc00184c70a22016c1338f7f1c96012c2ed8f8b00760d241ad834f25f63be47be8649024a44040a581450b7e4b6a02dc00300720aa4157808300ae016c348851100aa02a4320823d0cde07ac72488d1014a200422840a5887e216443187a50f86046c043816f02e63bdc024814506920dd401d8f7680b71a3c348823d0cde016c28880a51c923b1c7af8f7500d60bac9ba85171ede1eb4abe40a58d22099c725812d1d91016e34886411ec6393c76684671ef607bc02580ad00d60cac2ed8fa51f6200ec1a4835b069e4bec77e8fa30c9604940144057847a020c3378039055e0aa400183d100ae3d8c727846700960cac2ed8fb12b4a1ab477e88b706e2081202bc3d1088208f43378039055e015c1338e4b1d921ab402580ad116e034442d80a480af000c1e884410a2208f43378039055e1b0c15481eb1c923b1c7af806b05d623449ba80572b46114202bc5051c923b1c0568d411a8a19bc21f84c5099208047b786ab1dee145c45a88b7117a05cc7ba88710c86216c3e0800100b61bec2298087022a1d142b080570eae1f121e8c23d095e19bc01c82af0006453c1e888b710b6114426287c70a7a099c0698e488a7b034c72543d1847a0f42288c4c71baa099c6e944c784da09cc7af44af8cde4f6a220c23d08820b1c01c82af0552000c195846704e63924763849b80824b72233cf631c9e3b3402292dc888308f43378039055e1b0c15481eb00060a2c16982d5023e0cac35588b710b6114426287c704e6392480e8ec68657374c6d88dc3025b012c96e411f8cde10fc02c83d1116a22dc45e91a30c861e9442d87c127ce154cabe951d08a6021c042815706561d1c26385b1025a04543e287cb02fe047c28885d5088216321e8c66f0d55020e33780390552000c36e8f690fc23e9c0258083047a09cc13a82671bbe3f4c7c08033090e1a4416382d31d9e02b406884c52b465472163c691090e19bc9ed889e81071b740018f690fc2012c01c820f281a51347e980831e063f641a482c706db00f433781fb0f62218432088bd0d4d020ea268fd90096084c322940d1fa6083c1a4836b1f823ed404182c788fa121c3da8dde81071c741548fa70cde00ec6ef80830d5e1a9c127868f1f023f5c032872081071c743378047916e226caba403b8cde00cc13287ad08a21b8439891cb0d5d00e67c8803b1f2e19bc01c847d00063d8436e8047058e3e847c98083041e470c02780450cfe3bec6eb8d851f360d6c1328173153d0b1e40386890106084c02587e0808f3e4c11e803b1f2e19bc01c847d00063d8436e8083008e201cada8ff904ce3e847cd8dd71ef21a4440c86ad2b4a393445b8efb00960812023c0031ec200ec7cb866f007211f4041823d0dba16ec0d2804b0bb63e8497d867f1f361abc45b885b03f63bec0238dd7012e1c7c2ba814883f700f48c4408381060dc401e8efa807700e423e80031ec21a2c0299167042e08f41a48f910076375ca0382691f363de433286910d563e4c45a85db06ca468c46e8fa11f1e1c74257403b9f22000c7b080530d16459c11e803908fa1b7401d8f7904ce09ac2dd8f9b034a3e4c357918d117a3bec3e0802f02e6304201dc0031ec2014c34582170692459c11e803908fa016401d8efb005e05cc04387bf03ee3e3c1b28f9283ef0474ab2403b80063d84345836c8073000c7b080391bae00ec0fb823d04ce3de47c881fb1f2e1a2c163836da31a3e4a163c0530d16085c163846729be461a163c34900a61a2c233855f07a20db477d8f8f005e05cc08e956b2aca1f420fdc03b00063d840fb82751f36099c7bc86910072199411e86dd1f26375c24380330896020c4038fa103f6013c33186ad1c9a22dc102c85b008d020e1b883731df63e84041918883ef00ec0018f610dba459c7cb866f03ee3e6c33f95b5281a084c3f08e4d009e0dcc2678efb1f42020c8d241f780063d840fb804f041e0dc47c941f78072375c0018f6122ce3e5c24380330cde1b7477d81f70fc23934a8f808323763e840fdcefb1bae3e440c6817306b62af2041c3731f42158c04141f7a2ce3e5c337804b289a083c7d0856323123e4c041c3651f1e235c7c8403b8072375c0018f610dba16ec7c681a500963e4c01d940d22ce083c7cd8f9706e2121c1318efb1f2206340b98aa08077000c7b086dd0b7606940258f930bb63e8433680391bae08f401d918d06e219fc3458f9b1f2e121c3d680478066121c229951d0abe13140a5801f040100ee0018f610dba16ec0d2804b1f26176c7d0866d0072375c77d802f0076) (ReplayFast.packedGroup 6 0xaa436e87e11f9e3e9c7e0868b22ce21bc97d823d04ea099c6ef8fd31f021a4402c80571fa21224a9c88b5117a468c3e08221070e3ed41b58f0300b705cc017808680af13a4069403d8d22094402d403b807a01cc01d808300720aa400180571ec623447b880631dee06340b980a51ebe09bc18e82ed1ed63dd43c6957f15f902960528ef702e60abc72482a91ec600cc337844b087e016412680d11ede120c566957c81a33bdc0b980d11eca046c7bb952705160d6c560411b8cf6034c39184ed2a5503461268173023a0d3406888350235029677b8173055e39241548f63006619bc21f8349014a0da433d8f65023a034441a885901a61314228847d17663d7c126811b83d601641c383bf084e0c7c15d821b101245cc44e828d065903460688ec723b63d7c1269564814b112ca938f771dee05cc1578e4905161e0c57a40638006015c4688039055e392401e8083014a0d9c1ba8f7706920abc724804900c600cc039866f1eca034c262811b08aa157c61f411b8e3a216446e832f1ed5029602492dd00c61b0c0a5855f014a21648bd80d59d8e02a410283f4814b00cc33780a481a307ac05480550f49018e00f80cc80af00f401980730076020c3378039055e0aa402b8fad1cba3f1c02585db1fce018c8c683710c92471411e82671f0e03447dd834f070e04b40a480d5028a157c262811b08aa551442c412d9f0e3f1c7dd83871fce0d3c039844b1b0a4b3c61d84831fc2034c06684ed003e04b40a540d1824a44040a292c12351018e02585db1fce3f1c019807308963c1c0c6817306b6158c0318fbb06ca088a031c5630cde018a02bc03d0066020c3378039055e0aa436e867f231a03440d28e531c6656d40b9834906e60d947318e510ac655bc08e805681a319fc8c680330cde012ca0692fb0bb609d41a483651f4a3bf47d88fa302e6158c031c11d0e6a015e37087d2807b00ec0418039055e0aa401e80571bb236c46a68de280af501c0228fad1cba3f1c2ed8ff91fce0dc41b28f0701a23eea01ec00300720abc7248dd300824b74001803b1ee200e4361866f01060aa47b182af1c92015c2508f6f099211f413c8041087e07ac76380a90312018c04c818302c6057477b9405007a3d7c228805d05a621648bd87a5052e04741e58f65067e0da41a383491eee1c6c3d84189800600ec7b8803901060aa47b182af1c92015c25084a304f2010436e83231ed606240c880d3019a007c05995c702960d9c1ba83ed1eca3ddc1e68783196d0626020956d0199015e13c89ac8077020c337844b087e00e415786c30552000c01d847d090e120402b81eb043a3d8c7248dd31ede012406980cd25ba13b400b801f0146430c763809b047a1444169805d03121a4410f88092332219414b83cb058e0dd41fa42c79eee380438e814b06ce3d9210ec04f253e0dc410e8e4f1bb23eac06980cd09da005c00f809b02960624700421d86e24a7c0278ff91b62378406980cd09da007c0a58145025b16fc70040578076121c23e80390552000c02b8ef71b923bf41398045025907b646e91a3047a14443488387043a0a240f64057800600e402b803b055e39242438dd308fa1a9402080cd002e026c968858a80af1b7402b880707a10a2e2be861301a5088e7108ac080af00ec243847d010600e415782a906e6015c7d88de70446398a02bc03b090e11f401c82af0552015c6ee8fa51ca6088e13980450f69015e2b1808306ca0d2401e803b090e11f43378039055e015c1118db11ca209cc46b809f08aa05bc370956e8447012c0688ddb04e604b604e809f02c22e7a068c563007a19bc46b80a59002115202bc563007a19bc01c82a90dba3e8c46b871f098a115201dc08300720abc154800300ae00ec7b18e4f009647142ed834906e23ec41b68efc8077015c04180390d8607ac052812d0576110402591c5289a084c1a4837106ca191401d849b051607ec195869100ba03447df8fcb070e093c257822281a319bc21f836d1dfe3c0438e80d083f7019498c8239013a058c8d740d18d22093c935403b814a020c02b8441238a0d941b88349289a03446ee803b1bcd0346052808300ae11048e283710692513401c812d05760344163832a81a3015c0528441289a020c8e2834906e20d9422780d103f63f747df83851f9507ee02b80a50882513404191c506920dc41b2844f0cde00ec0fd8fc31f66216446e8332889f3c2c01d8f0081a3015c0528441289a020c8e2834906e203441458055007202a409682ed00660d94337843f03d6113c7df8fcb1fd60474132868f26e1113e052808300ae11048e2836506e20d24337803b03f63f0c7d9947f10b1110601c808300ae029409682bb0cde0abc36186dd089e201c1078ff91cc6013c6d88e3303f621648d18871113e392c1768e5708d23982096c2af025a1104227820f1ff2470c0068db10c8a08dc72582c784a20b1a227c34906e20dcc719836d1cc51106a2683d18d4a1d8a096c6a5055e04b4a26876280770db46e48eff0e3a00ea195cef906da3e2a145ced306da3b0a096ce5705a20b6416b8e4b1cc24f5c71640a580720abc0018e49014a034a08fc00d08f10296001808300ae00e41578e49014a3d7c6a38d430cde131409682bb05da3dac7ba811f08a2113c0158033007a157c6e98ef700ca4c6404e81830b92)))) (q (q (ReplayFast.packedGroup 6 0x2cf2232c0d50c1e18d209cc0d302de03542e181391c66390431587211852446c34384651b5e01ec0828ba7063638da09cc0d50b8604c409c911b0e7e2f9a09cc13302de0354390813917ea2fb48dc86328e47182c0cd861b096614b4a1092f10ff216143f887890f7919b6336872301aa15146018c0b0d4e2c32391c5cd01aa48fc928872103b61c7a390c1dd084e2ab2336cbfd098a034c58680c7098a0354558872103b64fdc336945f1cb11c862e6871f97f21e7c605471d860610da356c5b722a51aae06f853108da054c95091948d4f1824971468d8fe219ce31c92108cdb0a34934818c8cc71844aac4643818e38b2320d389269918ee2db807d253518d606a8bfd28b2300a2fec60723d5175630580c703364c9488540a581c202922e6c511181916ee8ae95248a23035494b85c30e9a14443b4458d83b6573a2bec19b11c1158e00994bd09311586173953c8a7f04dc2aa41c1833611bc19481c08a7b485409b884310224c3a0cbc19707d50f4630283d08a270dcc8dd44af895e426482a823f204d12be257900f048e3fca257c24104a6412a06ac0d51812302c3ce8c0c893b371c0bb439982ae0e6223cc3af20cd119e021928481ab0354605433fa43e371c8bf432d8066547206ac33f01aa1d3460487a3093a0cb423387d50eee1dd44bf8981176e0c72233c74d0ed216f4556936116910cb6604833f01aa0cb455885ff2b9a1ffc5ee8bf71302104c9808467180d0cb60de8c090bfe1d3419f80d5095e0cb417f8478895f2f7420c8bf0865b1ffc19f8ab1065a48845fb432d867e3024558872b037a1ffc19687f10d6216d460380e71619127660487a317f21d3419f84af0ed216f424e44af895e14464c0897f0cf60cc2270c57709b31cfc0a2432d8e7e0cb2263c01d004e05b49fe44af98121e8c5fc874d067e0bfc24ecaad087511e65588c071692119ea898b0c88c71cbc09a88b1075e20ca22ec5bd0ed1113e289919488831d342e395090ed10f7682b825720890f462d7856886db56e46fb42c7870608641d68327058e413a19fc98112fe0cce6fd874d2b5a0cc63a692a52afd035606a874d0b9625fc4c09594865f1d34af440d5865e03545fc95cd28861d644c093012b2a2ab42cb8c3d08750cbe60487a315622fc44bf89810e9a1ffc0ab959526162fdc2e385bd18062ff45568c070a5e4d8469e8b48865b2f9c5f88bf7104e2d22195d10303a50b1e31193ff027a1362146c05108c50a2e20e821c844716d496b422182ae537210ec60d240d081645991aa83f718ec95a41cf83a2073c2d385f50fa907de0118027035e4c5a0f6c19b11e107ae90a81a1108a1fac8fe41a58c06204a0c8c07b244904e609881388313037ca6494648307181ca89415d8c164b8a09cc13317c904b61fc8ba2823b1d240ad84030ee60c9c8da411b8336054c8f440d5aae6302a068c19b2691029603e87c92329021e2c091ac810b17f43144063861a1be48f7403b8b6e11b42e6402f80aa121c017808480731b2c2814007984a30c4001c7a318690006001803905520abc01d80071ed23d8c4688f6d0002018a041c4e92495018e724804d1a8e350c36192dd00ae0fd41fb80d50796109c40b8f6b2af2212c06980cd09e6138488283dd0ef21df47b2838508421e347ba8005073e474c176869f0a3e1c62023c3cb07e500be3e188970d5d0006003800300720aa47b182af1c92234401d8f6d00ae3dbc0178f710cca01346a38d4325ba034c0668ec709e6005c00f8021015e44140008dd300a6144402390c31eea11f434782db0d4e4fc488a40538d22093c8b840478a223d7c01ec2ed27d500062628665088a351c6a1848904ca041c01e86af1ebe22f43e08887000255dc29f816f02e63dd42828ef705da1a7c89c81470e321174711402f800600e40038f6905523d8c1578e4911a200ec7b6802f00ae3dbc02692dd019a3b1c1e18dd3020e0abc72480d3098a3d941a486c3008e0dd47bb866d0e3a1e0c39888db118e1b8a023cdd31dee06340b98a1a805f015c1b38369005e3dc47bb8ef71ede013496e8783019a3b1c1e18dd3031a05cc0838a1c805f015c7b783691eee19b41b38349009a1b0c3c180d3019a131437188c5117223640178731047a09943208dd310521a9a017c6af0d52122434686911ba614440fd8f5e800f00ec01c82af0552018c0038fa91cb2012c2ed8d4d0ec5001e0318039055e0aa4001868b00a6459c8c682170bb608f41a48365000e393c7d28fb11dfa3e8c08e80471f56020c7d6827704d637647bd8173005e07dc02c87bf0fa2021c09c847d0abe52c2041c11d0e3a19b411e80831bb209a47bd8691070e1aa41989173116d020e24481730d5e22d445d88dd10760ccc1e483cb0ce5011e27487c6800f014c345821706ca459c11e85db231a0abc4378267008e001c02b8db11ca6398c7198e510106392a003cfc51f723f8c0038f0501063e12023d16704ce09d4345886f00a6085c1b2823d0bb646340238f071fce3eec6f18fc71f0e020e0b9811d0939011e8b382670d1621bc029821706ca0d2411e85db231a199404185111f163df424486af0e3a011a041c665047a1a440418ddd1b92376c0f6915681071a4424480592a7222d445e91a311ba1f0444f82210512020c1c38f0106663f2a041cfb300b63bfa031c03b0072) (ReplayFast.packedGroup 6 0xdd45cf92d1031a16842c58279013a4c5ca3b86150dd213f22f1c5e308660f2c00a865900460a8406685db016a1f863f0900d1ffe0a9c7374559810a323c8248763068a007401180f507960e0c2e586590ca615642198195280a09e438782a106020c7246dc997132a1e744c745598ab2323c1e592050b3e008c01381af1bd21d8c044844507ea15ec30a8015004603341e5865905420d142f1801d01ea0e0c04484450ca6192c38786e905fa13f411d854d11b61aec25082131c0a25d246dc64b0cb21ba41e58023054226048b0890f129a25ac50195eb131523662cf87648e3356dca9745e3881e10444b84085810a27521a2c5cb011202144f48023003a0d14482899f1a6220144af80f503c62da21a2c089068a178c26689a48bc7172c4f48445002a112432c8559088e008c329864b003a058c6978d310ea220141d385e301ea089438c80cd0dd214042a592c71b5634ec2848da8868b02244fc83cb099a172c32c865d0ab2009c22380230ca6192c00e81631a5e34c43a8880507460e9c38780f5068a2c6415082fd150210cc1b386a291af4b2c97248d193661e744d848bd881e070244fc89f12a522ee3ce8a02913f1e744a847f993f2022604289d50c3e022469889e9004600740ed95590bd618449d687f913422584207890901ea037c76847f9811255642f593ad0c3e34c44f4861909661fe42c6889f129a068404587f112d622ce95a80048c87037c32147f9a7ee27c2044c08513d200540138023003a1fe44ea84d9117622f44b18089253a07640d0889f116629e245ec8bb0c0615444f487f90966186400a80270046007445e893726b606843b885e10fda484447f48bd93d202144ea88bb125e253494e889f0c0615442598619034217843f681330342174c05a48bb810a1fe44ea84d911a222ec49388bd122d23464b189e1117b076495548bb8ff202144ea84d9002a009c0a383cb0046007445d86112286076407a88bc9177005401189611282242406781d9026638cc062897c8ff327a445d84d90ff224a447d89331226181497147f98966187c46b815309b2068c0de85c30c3e1d3446884c70bd24cd4a21862f0e561bcc29387f914f2238447e48d78046009c0de83cb035e068c2ac889f1bd217e4462890e91a3170c30f874d249a131a463c4d9139923160a9945a917706f404283cb13d2008c00e80f51176275445ec6110b86187c32c8559004e008c329864b223e06bc6f4874d098e510c3b493870d7a0c6c11282a105f122ee45d81a3002a009c011801d124e279c0a992f109b225043f889df0c1a04cc99748bb921218440de85c30c3e0f2c2ac8027004606bc26c88fd11f629e46f493310af902165018085125e226c30f8d31000a226c45d896b13d222f41e58027004606bc0ad87710c3e068c1e5844508921564487894d13ca4bc430686110fe237a431c8823267a4a5c05f872b24aa140245ec7710346186425988bd01161fc488548bd8c12161c4f88445185204ac1f788fc91770214497886b141622e63cf8a029167186426284b30c16484406380cf0fc6348c3e7489f8ee61dc4506486b82be4db2042c08510d6226e4fc87a3140521ae0b785c3100a136444d89f1129a21ac002489b8b862014442c157000902164b580850f4622144fc44e1888a005401385bd0c2613847004887a23e2772442c16f09b227c41d0894c810b05bc4b7808509b225441d089f4810b02848a588a307fa054c4f489fd0b6a02144f38951074218040e089f5240e04ac3338994810b14ac042487590862382435c3b3067d210e395929689b3111400a8027185213647a74835833637448fd4833861a0ecc218457b8e7e16fc2bd48299e22364c1a683512059206630f85c327f9205e0b4959c902709dcaa048078cba192c3a08c8e900b1d44312816927f920062d788f08bdb17c42f685a88fc31f8415882ab20d91f8674982a51d0d1f5e5428b9901be341a3e9ce6b1d060ab47524703aa9218a2380d3af298518fe380863f0e051f463008d168f934e24a9f463b82a618ea3e3c0cb018a29ca3e0c0c90c1228e46a988a50bba21d4a1b43b188420ec414b47bf85d645623dad1b11c0d19d61ac86748f631a24a8047578eae30c226ac61909661f3c26a47a58e5651423c4ce8f1cd60a94741477d81960324510476b8ed62a7403e8ba88ed701ec03f8ab48eaf30d43ce8c368e8f42dc7a6474597b636f404c4735863610ea399c24121351cc619291168e431d6422087d48e3f055c1938b9c8af705042bd433ba4820cecace43e387da0f8a339c1410ccd18d683b8fb689ab21cc26a45cd85de10ea09cc0d31cb102d609c85cd016a1c7a06ac1692a5902d606a85c3161a076442486330c221bb46058bff016a21ac52080c701a638cc72f81490f06398c1ba8e54816b03544c0897f016904e609c8b48838f037c0e34139827218d42e6861b01aa170c5588bff02a6184488f93a90c5e2ff460185270b6e11b4520866d80fa037c94d88e70d4a1da43a185d70f6e176497846358b9a302c06a879f17f2198c5ff413982722902232c3b9026a47ea09ccb0d0cda05bc06a81390a4e48fc39092508273173433681530e46031c0cd84c50ce61fc43ed8c0525d206fc85c92e517ba17342058bf902a605bc06a813902561ab42328721029210e41f68375266a)) (q (ReplayFast.packedGroup 6 0x109c1f88bf717ff04b40024bf78ef232da5fac779084e0fc42fa88f517ea319c1d58fc097eb1de43ba85f511ea0d0421383f11f6a0c9c0024bf1907e213a0fdc1fb10892fb63ba87770be2188c0b185cb238211045db934505892f9e17082d51dd2552c8404be59c0609448534bdd84ba3fc25edc5cb22c516ee2dd83a697672f641e94baf864e42c25d6c2f12a792ea63cf8b3897470e140024b9d84d24f925b4c4c523492d963c687d6967b0b24a554b19962604cc6274b1785d60c7a566c38b0009163e2c794408dff1a4c5c594af0dfd2b068548e91055e41aa55ed49d1ada0a9c83e4ab5a93a4272550caa105620ad4153900095432a8473982a51d112a8615482b31cc92a7e15882b51ac5156e340855a953b19143238710953714ec66e4a89803a008c0794a818b5e4682528c3ab0009146631085990a3217da1cad0d3072a3c541ac8f56943b006400f80f294330b549f64a0f8c221baa01ec26d007928367589039056e43da4f4c125028d279e53e830d18611e263c489e720120a9c7fd49e785620aac834446188c24b84aee4453890e114a4f0cc5503f22f3a4efc1f12aa1277629c92b88183182406046a78b6e1a9a08ec3ab0239080e01f820293b7058ca40405f8b62017a4e4c5b92b0926ee3ac9356937319bcabe49b78e9a56b233ac2590ce926d63658e0681cf16c407349b386ca54824d6c6012a99263e224898e8987363c04240bd817a130a36dc0bd0db526ae3098a9a9353488c04249a185e2456432793d484635734118499f8c3247624cbd2f728852656310947c931f493c04249818c1e5182328c74f0d36162a22ec6450ca21d3c35a845d0e81235e30088d692ff104c91a497d8336521a4bdc15b038125c69e280b492c3010489f45898a26162201ec0650079257e17b93d6852b19c487f412786d20f6c0938294923b2244002490985660ad4724445f8c26117a399c5491c1215321eec3dd0e6640a4123824f20210f7648483dd04a6096c82649099fde3fb41308ff48e6708fc1228732920f3c3c71a8f1b056a02d2295c52b14e9240e9c88af6917738ec723834f1c7122e633893d2818314b406048878ce22dd240ccbab175a1e745d743bfa3c20efa3c3cf5f1efa0d2c7bf438f9fb63ef47ce838f1f11174638695c481a3172c0ea92be810f0c9c20781a302b60ebc90380d10ba2021a353c5312545190e0628f1e8a534eb42f59558813338041bb857681174fdc26c408592be25ac04589610109022e45d89e90cb2194c3c3808b0c221a9c29480990c561c3c32586590dce4b1c87d878d21f9026645d808b0c2202642a49250813322ec04586110d4e257c4f480150046007407a80cf013225344f28643121d02662e18445002a111c00e81db0c560262294c5c3088a0054223801d0a4e49440ed85290133129404c84a68a5314a4484853113b514a62968529120d022e04586a791722752045c8bb2ab213644f8894d121e066c45d95590b8618bc29389e90116206495b80c70fc606cc35389329033181c0cd892702a604cc0fbc3e525e1022e4f488bb125e16c409992a3110d021645c88bb0b86187c4af808513d226d449e819b10322724045891d09b226ec2d88607026625c40fb862f12061db429388c5254626e488f89b692e324f404584d91376181c2a8819b0c3218446d289b9096617843f6949512f5022e49e819b0c3e1864698955927ee36944cd8611137626e4259808b0fe24ba240cc8bb010a22e44da895f0b1a1d3440c893d004e00740b6891d09b24cd44dd872b11aa240a0e1c19b0385258e20e874927e64ba24afc95f117302144e188b912c31ffc505495f9176243c00a802313aa07648a18611019e21240428027138627944a689f1269e031c4978147026638ca45dc8bb13f125560648e3081331aec04c48bb810a22ec4e1481581c620524a0c6131a6522ee3ff88ba925304cc99f491782a6066c98a49138352567a482c60123d523fe1448219060a410246ec60b25151fe6614929f1e9d022601a81692abd02160448085121e23743fc88ff0e9a1e644978015003a026c4f485330cb2194c2a689dd298e1c4a47fc8dd0e9a1e6446e874d0c46171c9fe890f010a32d44f487f90de624bc0a788ff12d616d429981a3271d23fe2998805140625d46f8800491fb068430091c7018a4e7a47dc73f0ae9239e09982891e55156600a80270ab20c5c0a24829875e0c9c79d45598e9a11142de8558835f20a4788834f06a654a2042c085035e02244fc8795117506be0d788dd811227e445dc8bb14151f0644f89488bc7111432e864b06f254aa0d7c015004603341e58659054202140d783450bc61dfe9d380b48bc737ec00a864b042609d421b43458cb2192c37441af8bc6005401180cd035e1d340428dfb0796009c32e834507060d1c04489e9088a112432c86532afe10ec3ea8e0707ea17a438983170a020bb4963877f218a43541c390648eff0e0c1e58015004e008c00e840f2a9e259c47f935b12c625544b085330f81178e00a8023019a06bc9b6874d1bf60f2c013865d068a0e0c1a385cb011211142248659088e06143ea8e0707ea17a418b85010a964b1c4a193b1218e43ec1c290d88ab31f542f48576835f15640448085068a178c32e83cb0cb2008c01381af0efe111400a864b003a10ec06683f50af6) (q (ReplayFast.packedGroup 6 0x734098877512b625dc5f5801b03e200840f994bd12da244407a80df05f210cc7624977826226345a99301010e305a4adc77705761c4c499c65517291f260968cd88e6317a48a185e918b21cc4930812d0f92275c4ec8b948f9318b40d087910f9227d44f98b948f934a740b786230b6247f447087e70e5621543ee933524864b5c26389af0d4a542463a943922a91cc61118d0f0a4e17a4930422398b2088c3988779196e02143e88d05140214bc2208cea8e631c3430085f50be62fdc8ef87d10fc6149c8a5851f0b4a074c5cb943b1869088e111814f01b21de465b84790e6205a400247318c02477c0d087e3229606fc5cb4223950603643c887790446146c2f687310fa232da398c53b0b8e33aa111c6f3044614cc6824223810a1de48e387d11146229c4e28ca902fe1f740e4822319421c8463347018e02061a115c3f50871061e30088be825b04b462c812d030e04b44c889931729061e3d18c54825b1de421383f1025a061c3e4822b0e6207d4394802721922e541dc87a315ed1cc63bc842707e21f24115874d12661cc4918895a8e6325dc4998779084e0fc43e4822b0e9a1cc40a494bd0b7a1d9a398c74d0eea1ddc2f487312076515c3a083b7077216f43b4892d0eea1ddc5db8aa48e6307bc330897908ba1cc24bcc76320921a6c1d249778ef2109c1f8812d0f9208ac3ba85e90c96009c00a8445028a54ac94b87a313f125be3a685c3252e257633d876892b71d340f08a7f0cf64a5a499c779084e0fc40c38a5121911d9e198876884571d343ba87790be2188c2e58767068208ac0c092050b164db49a2867b1c462ffc4e0422b8ef21dd43b383410e9a1ddc2f48c8f0b1619eca958445126607bc115493394a2515a409d22717b2563a3e4c1870ef2109c1f88fcc8ecf188ca8885e39a622fb21cacbdd20bd061e0968779084e0fc42fa85e9030e0e542f188f522861d9c3d18b908ecf17a48a1877907fa1d9c3d18ad28ecf0ee47e045e3872a061c3ac84270bc605a49d283a30e52009c5ca81e48d071a0c27d86ec8bc7109c1ca81dc89831cec88d43958ef21dd40c387590982058c9d2842707e21ddc2f886230b9634c40b384df032607f433083950e7653fa1cac76710260e522bbc75902c64e943118d31172a078a260c16324ae0e8a184c7750ef21a8c92b84de84572edc8df41878ef2109c1f8877506822ffc0c341cd804e005422281451a65061e0c387750ef217a40e6822b228655fc94b873b0612075c5a6895d12b62faa184c1cd04564a5c00284010ef213644e0957f0ef2578c60e422b825a1de42bb41cd830e07343bc8b70839b00142fa85e9061207340af9143025a1de411584c0861304b43bc83090aef1e8c65844c18f4632b2184c3ab0ef2109c1f881d7029208ac58d8ad102623d1a115c12d0ef2224456a418788061de41fe812d0f46318c201877907fa26644cd8b94825b04b41158779084e0fc40c384271f9a43240f083b9126624c45ca4187825a08ac3bc842707e215dc1fe89c7138a2b5c5ca83b903c23f02096c22b084e1de40c3812d0aee0ff420184df18cd061e3ba87790c4607d41a092571a622e540f186a2825b1de421383f11f9a1de459b822b0982172c3a68309084e0fc43b485cb0e9a1dd42f4818703de19fc09687c90e824812096c7750eee1de49f78bb7138e04b44d841878b9605bc3a687750eee17a4311897727de25bc0cd85e3030e06049fe8bb703e226bc13d83030fed178e38c94570bc60eac4d78bb692ef1c6433d85cb0be2188c4bc89771c462fb49a28bb503020eaca2b44c18ef2109c1f884c08e6346fc344952a8aef08ac5cb4309986a1de411589fd084e0fc42bb842f07560c243ba877721421cc47e687910eea1ddc3bc8a7f04de1ae435a81670e2626bc4d892ec94ff1da42c585c303c125be4b6896f152e2edc2c549fd880e0fec5b94731a142438c5f3905904ce40bc1ab834b1ea2495c85d45778aee101c86445778ef22dcc1fd90c8861308ac59b8779084e0fc41848b7316a62d041fd84c08613066c61a857706122f4a2bbc57707fa1fdc39883b7077225e44bb8bb517da2a9a398c3fd219115de3bc8c1f1776101c260c3b7219111de16982db20c508ae2138bf508ee189c11581e485ef4d4c05a422b8ef21ddc60185f502d2074c17b954b0eb24e9421383f10eea15dc1d383a304561ca492b80270cc213045a18b9d04da12e22bbc7590be2188c1d3806b046e172c0fe42f78ef2300c0b485f50eea074c3ac82f702cd12e625c80b489831a14340839488ef17d43bc842707e22cdc5fa8c0308ee13040b481d30eb20bdc1d344c182d21dd43bc8c3303ae2aec1dc81310aee130223bc477180605a43ac8bf5166e1de421383f10eea0fec65981d715ae0ee409883a30aef495c7a34477980617d40b481d30eb24e945fa8b370ef2109c1f887750eee17a439889fd14fe1ca492b80271ea204c409b8af915ea16e48a285771c1a554c23b936e94ff4a5460149fd82d2075c4fe8759274a2fb2398cc030bea05a40e9875917ea2cdc3bc842707e21db460381d727de32cc53f8bd1076e0c4c21890a1109e0bac41f87310751301e2fa8c0302d2074c59b8779084e0fc43ba8c0724ae3d440988afa980f1d641d482f785ee510a38fc3b92191160696b85810e3d300e3bc87750682) (ReplayFast.packedGroup 6 0x440138709132e145c11b954b04ce2ab40668683274d1a1e163814903fe14fc0b387790eea0d0494e87770bea17cc2f4957f0d0e47fc82487630b8e074c34a80d913620c0c38c8a49158631543808c448d0f0d040d0872b12ee1d0434381d30c8a1a0434487130a2e13e44818ac311c2313a481d4571e32240c4e2c3af000926c633f94f2933b0b1c2f486230e9a55fc0e68730931b1de41fa49778b4e24443a0493b83e207cc17d4933881a204a490c40d22ed247e57188f0918f4b7400693748d8b1f8c2c186c48f93068409888290d332d8c2f1c72f11c115660fd8ac88a17103c0c144cd8bae4bc2197c00d2505064609883bb03210c260d083e525f90b1e2f185f503fe4eb429f82230eea1ddc184896912d637ec2e584cd176e0cbc2ac8005167e0b1c5a84309904e142c18480048bc726444c987c88a1717a42fa93ad0eea323c4db87410d3a1f24a888991000a209c4b441ff83fe04b4285899d099a31b2285c93b03fe1de41f8853f0a16057c3bc877507060d0419385f52afe42ec0e981bb20a20e2c858450b844614fc49d812d104e2de2266c6230bc50e561ca8df683ff24ec09681ff15b90ea62d688f083ff1d340b382230a7e068409685e9118607fc3f388111162158c66841ff825a059c29f82230ef20fc40ff84cd0262231c2f481a1123e1d3434c8c6b03ca068446187e322961dd43bb8661026218343bc85f50be61db46a78d511e0623d43e7925716ee054c0df943b18462fac1178fd70752142c9c58cc88d33088c0b3853f0342230c3f38811116204b43bc83f1099a04c446387750eee17a448f86610e9a17cc31187d10a4e33442de876908821cc434c851d2971247e4e881cd0b6a23c44e648c783ea07cca5e8f291e7a0f347a844cd8ef20fc40b382230a7e068409687750eee133409888c30fce2044458891f12de231c499866103de52f479e8f4706963c5248fc1f50e52009c5ca44cd825a2b720ffc77907e2059c111853f025a1dd41c1834112760c9c0ff8945099a052456c81371e7913362f485c30e9a1dd4266891f124255fc85d8beb081a2aca4a2c1a102620ebc46187e7105625dc94b41ff8a7e24ec3bc877507060d041f88167025a25140ff8ada92ef1cac886494588f22b7249dc12d18851d8600792748a7f04b43bc8c9902ce088c3bc85f50c4614fc4e189c10ec232c449d8b71275a2b54098874d2afe11043988c9f195e1cbc2aa853b14b524ee3bc89c1138624ec3e48ad492771de43a6819b1382270c31185b511e232bc49cc7312afd1d863bc89c113862e522b1c5bd099914fe3bc8c40899b1e4439d876082cf1de458e856312ee088c3ba87790bea2c4c0b38341128a4eb429f8b331296133229fc93b104e24da266c5cb1bf61dd43bb832f176e2c4458282c70999059e0b38a8b12ee24e429f944292732c4c4a28223131a209c3ba85e9191e37ec33d87410d3a1f24a888938931b17d44bb8945275a2c024a2c1671515158e0b389770bd2556454545598eea1de45f6834082cf04b40b38b2483ff0ebc5d74167aafe1564589816703fe1d3411186230ac6194c32a8b951289158eabf8559162626340b381ff0e9a05bc11187750eee17a43118945253a170c94b896f0c5e131c3a085630e2525164a48947162a1cc42318b2e8ab3059c599808bab9a1dd499a8b9512de022c3a041ff8ef22c720b3c779163a2634589874d02de088c3ba87790bea17cc4a294432b9a059c34f8b110ab22c0494a816912ba1ca40e9851727a22534514801108822ca404d81fe8ab3068cae6874d02de1db4209943b0fe2210435883d311620c942ac959d1222388a4a2cb13131a1de43ba8341000a0ebc19390b3081a2c422acc559128926664138004931b252c0b7874d261655fc090898d1626088c59885ff11621ac44528b2d145214cc90b498d931a1de458e957f0e9a4c2c589816f04461dd43bc8b011296209c0a98121000a2cc40b3880b044a18f61dd8b04824316f438580850e9a1dd42fa85e90c462fac31e81211c19263694e8b3292f31c342874977825a2c924aec7590bea05a491881d32aa61ca24adc95d22c524462cb895d20911f263ba957f1bf626dc5d8422384462cda3c8c67d0cf63802111c2232afd07ee20781fb22ed1cc62fa85e90b7a0bfc3b486950c79088e11187308aef44b40c3422384461f2462c87750ef217d42f48623275a323c6fd89b70d2a1d042bb869d0c7a27144fd896d03de1e44a8889ae8f230e0c1a08327081e056c85981c106ae406a34ec44526da060469945778ef208aa29fc9db2a32137c21d8125007a063228dd51b196d088e3e4822318b204b42fa8cd715be15dc5bd815f03a629944ec89d70f221dd43bb85f10bd2188c2e585a90d3a440c28d86612a124a44666876119a614cc395853e8aef3164096877904462b7c1f88775037a24442bb83088f93088c62c812d0eea1de42f487c907e22b7c8cd91b716f615dc488cc9b068231bc193840f21751f262f495590e632bec111c779044632da22cc3af064e103485942238e62088c68741218c8a17c42f4937f1c020064090845924b51cc6398923f18b205bc3ba85e9039a4a5c39d87c9253a158c488895a8ac7151497685430ac52446282891092b704c45c489eb010e4c0463f49118e6221240b78c590f924a742f492970e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd54839435b86b63cbc1a6907886b70d6c1a78f2493af41c474582b5211d271e4e382a7055e3cda4e3ce370552390a4d8cabd156919063208e00933b105c0c149998ea241241d345118a22266415b8a7a9333399c1568e7e92bb257480649919af226424cbce75054e40124c8cffb055240aa4c6c98d1322349a3a3c2b3216e51143a3499385663a6c1a58ea4932326441598d87069636324c8cd7f069635f24c6d409131a359415a8d5c931b0d2c15b8d869307025c35d828492ef172c3959162923704c448d435192ee260c79983512121260e1ab834b1e6125de8048f411e1d007e00f80110199206640c8e9292bb42bc156906c92b3003c8104201816208024abc3571a4d2516062830f1ccd24e60b1959c86bb0d7479982a51e4d24ce86b8f4906ba4092490c1a329364ad248fc67f2319246e1dd8f12922b245481e82a521192456154936a92071a2497d490184d6084247ccd7720d120a641482b3056a36ca414cdf3056236fa40cceb9056639ba3e4cfc91ece02d400082b705d24efc729475b8e9a577a398c44d178510d697f816323660cd421a875b07451c96392839e8e5346cca3783350e4b1a7c11a82370eb25452324cf6f1f8a0d2c7dc4215809e495c32482148e4350b45524589979e16245e947198e9a00643ea46998c8a193c9bc468d82c244da343c68d25d1178e0ea815f2a8647720fdcb3f000a07ec5dc437d8d62039a0fdcb0503f60df45e785898f3a2f521becc8f0e564f2c5d341fb83f6178c5d341fb881e1dc40ad8bcf256a07ec0e0879d0fe220640958aa91082060cac78bcd064a16f439f837d0b120dfa2f1c40f0bc62a8c10e818317560c5c5e445e3881e066c0ad92b503824f2c3f8812b0e5618e4a4a8aa5178a060ca6f8bca8acf147428f86f301b223e43c74341868254ec3929204831b03148ea4093812606322accb43031a057c0f1453f8b864ea2288caa1202641bc1558e94894f482c218446388c6129c7ff82af1cdd129e15b82ad1d0d118e75c903d0556423222cc7d3055e0adc7fd435386a6116484a834b202911661ac834f200d0d4e84f900906a642421d4c16925990b1e2cd91391c490afe5db8762853b075c696422ba2624c3a07bc0b701ed088e28b854883ff02d40e6c0011cbe3e741558f7282db19fcad941678b8e129a001c003184904b6042871326e61c3a090c6852319021e1929295000900663bc85f503fe00643a6957f261604840438085011624440e982ef07ea10da090c019010e1d34985808501160b1cabf8121029204b40b68167044614fc0d081cd0e42256c48885ab2906247c579822b171a2f241dd811a8457527c3e841cd8eea1de43b68341039a068430681b50fce2044115829d11621a0c641429d95920ea4565422b8c1a06840da87e322964ad43e48a9107522a4a0e6c131026e1564548412d810e07fc163812c82db021c0ff82c7025a315416380190e9a4c2cabf808702421444524408b8eea1ddc5f59378810f264416381670a7e573404582230a7e07fc16395cd039a059c098853f03fe0b1ca5e80192b9a021c0fa85e90e9a16f4699930b0ed205b441489a282db009432a801b0be217a4311929d0c5e05b424b925a810f07bc32681f50eea08aa00cc0192b9a00644c882c7003252f40ff8167044614fc045808684571d040d740878c1a021c0e6c91b12564a744138914810f07d409880871052268c94e895906122402043c13113062614043929d12ad022e341892c80330b1c29f816704461db414e81cd0032022c3418af30d061cbc09b934311122ae4002883f1241022e00c81cd053a0b1c0b382230a7e06841d48af3034218348ef83a90c7227c4452872119c622fc53c4019858e073414e81ff0a7e059c111801913321834115821d0826477c3f388111162022c615422b81162bda00cc2c703fe006457b929d152900660ff80190116059c14e81cd044614fc0d085e31a11006616381cd02920a7400c81ff02ce088c29f822b057e07fc0b382230a7e068494e89450d310afe09887790eea0d040d0876d057e0c9c2f18c82857f3cfc79884591906304c45882bf111220fc1eb4459881a118c615422b8ef21dd41a0812d156e2b2c5788327081a04dc79f412da53a04b20e6c45904560a7416381670a7e1db40e68a9503f600120e6c2c70bd2073222cc29d058e14fc0b385e908b21a0c0e6c1cd2601116622c822b053a14fc0b382230ace0874209898b2601159e0ff808b172111660b3829d026208ac29f8223000a0c9c043893316a108ae14e81ff02ce14fc3ba8779253a08ac2b383410d0630c422c80048d0711e40024567a52a1ca4013930084570b1c311892f04550a760ff829d253a188c524899318aa1d34abf87310a2314fc1638ac30b6a088c0b389dd188e264c0d0860d189e2c6448287e70c7220444528567238e061c2258533188a31342e395091c4d0a761638167044614fc30686231586303c5ab89930826238c58c822b8e9a24e200cc77907ea0062096c5c30c461d345ca808b098d00660ff8779045604b400c851103fe0b1c0ef87770e561de414e853f02ce088c3ba808b068200149e58b5b20ea2d42096c019058e04b494b81de825b10e40ff4019858e04b43bb87790bea17cc2f4898d133a1a1c3ac929511ea510c0b4872912ba0e9c0e98019003e) (ReplayFast.packedGroup 6 0x1e5a3d7c71910d6172c3a687a30eca1ebc3b448dd87f22372550c7a3150515662ac833e806b00d400245598ab21c6253fd57f13ee27e43a6870b0e0e29fa1afc1370e5e0d7a53fcbdf240924463d18cab18b123762008c1c9043172c3a687a30eca1da450187af940224822acc9f713f2172c53f44298336181c0da88210f5d0e860fd8b40867f0e8419f892f125a2e5219fc427067e0774ae7433f826616c43ff84290ab200140ab83b3267e0cfc3ee8c1d14b6214c20094d90861201609985b102ae0ecc99f833f0fba307c42991ec8ab3170c22dc74d02d220149d28b9488531ffc09985b10b861d342f685d10f321f54042870b0e0e17a42f9862f000a055c1d9933f241e0cfc3ed872b138218e4921812d036219f4a848679017e14042a443a191ba10a422d80370ab20e840c18407183915664888aa10ab1116e55087ff08b5244655087ff155110a65508133084e07943a687ff08b61c643ea87990bd217cc3bb870b0e1a5734042812d08822f7cac189110a9a26643b183a305da19f421484f906ce4524782445b800a116c0ab83b3067e2dc2554cb91074232c20fbc19b02a607da550c42703ca1d3494084ad000a055c1d9833f086a32c24f6c5591721237643a8af6915b0ee490e91de90eb1e8c57d462d834221d22f6c74d0f321c3404295cd172915663d18b968a5300dc00244358f4632da0e4c07d0a62045a070c0e103910cf60789126865712b40b487590a8e18b401a94430bea0cac2f64205840a2cc219dc43506750cce0648eb8840b081419987ff067a4d3c2ac8cf3171e3434002819b0d0e29e219ec205067a0cca0b0c16103290cce10283330a520ccc1028d090f2a22b2199c55919e60814560833314f22e3c685879d0d0e342411480048667343410289f113de0cca102cb31040a2bca31bc5450c6d0816685855919e629e406382050dda034c554959b07da052462781311c851bde2a4862e8dbf566c68545538fea1f2c089453583b203c49a542059a1614d42a9855919e62bcc6578a790ee206840ec929d228617ac47a84b70a4e48443f187e9107e237c3e5820519fe15149ae8d0d000a338c61684110e9201f41ea878f05864eaa102c1a124221fa443c85e7087e34344f682048aa7154c68545858e9a4c2a2a9c55919e62b645504205a4221fa443c87e302fe20fc3b7861b0c1612cc2968adf01821bd437b88dd0f9e1e3436f85850aa60f54102947495b32b046578af3171e2b646024aa1995e2b0453c8af30ee2156467992110fc6452c5788aa10ea22b8c6864af18c1623145c74ae399fe4c2c55d4adf8a5a267a56cc7f10c72525405a4ad78e9a048e0918c809583066c0d08b6e955315646798a79018e1bb4069959b1d5d05361dd814c8a6b14d45548d08957b50bc2a54535966232bc5798d090a6a2b5c38c8abd158114d6456855919e602d45688639114a14d256bcad3115914d68e3853519c627bc4f885c714fd0e665ec95928443088498d839895a700649264ad183425252336c60d034256ecac845598cda198c2ac4ab5a90e02d2336c66d25561562336c66d0ab2447c671466d8cda14fc2ac466d8ab207645c785590c22498429385c314f233fc3368af28acf068c3b984170acd19b60a985b70c3a11b43364a7f8e9a4c12490c73d0661156626285591a1110d61f184348cab04c4356443587da10d204dc40f0512248200dc5c3172a1d344b7801b0caa07c400981ef0ed21af404d827a823306c48fa81188fd748ec3cb455996621fac5404097812e15623f5c7eb156a29fa55dcb8f25fa30b255ac8ad0c021e5455a8aa10fe218e453c88a901692ad62e595111ae62aea4f5c28913d52a8600292b5171d22a60d094868fd71fac53f88ad15e655fc3868a79156a23f405a47eb8fd629fc4568c2d15e61d643ea85f50eda510c0d088a902d24a540e983a714f20c9406c895f196a02d414480c515420f5c5ec933c91532bcc05a9597171d1fae53f8cf3000a30b44568af30e9a068420680b51a16564442288a90fd61f548e3933d0bd217cc3bb8527017e5282564c40d2b252b06644879d190d2af623c8c530f3a314219dc16306752aee2e593070e312ad62998cfe956737d40e640efa9fe0e8a074c525010900a607782fd01d200a2554c7ff11592a9e06280b4954704c41dc8f48954330bc67283070e0122b64568d0c94f71d34abf87d50e161c1c3ba8a7a952f07e448d4a91818a06c2540cd0b0f46334253fc8ad1a1a1ffc65748ad8f3a342a3e6c53b11f9063645687cd031929ee5ef82be90fb03147194519a1e640d415b8eac817b02f42fb418f8b8a075c0af818e817301f41dc887d023101b603685990bee146405c47d39c7a3d4c1578f2888b3116483e87d3055640aa532c34b069e40fa528ce69200e0ad480f49fda72e4e521a9c78906a60d2c1a7899693eb01643489368859f422c1678ede805f00cc017488384d61a6c441451d888e112428e808485530aa405a46038c062a024f9c619096606843b987ce85532b0415489f3054e3aba4f9d08905530ad41548e849323144405a495da262174a47cc99111f2402248ac91512b90a9600089eb054a3eba4f5c0011f390a961528f72921327ac4848f730562397a4f5cf632966393a288caa10a2127660229407269a1d8a1add43f0fcd0d561ad8f2720fe)) (q (ReplayFast.packedGroup 6 0x33b21c9c7ff150908663ff8d0c82833b9c17090d080db06a4312806c812f1cfc5a6403595e2278c56f80350e9a0e4c21389e5000a10d418b87a3121a21d201ac09704321d340af8141003200d21c9c15f02821c6210cc42713ca001204bc74d0b7a155c3128427094e057c2d4814107e2158c4f3857b196630cc62b83f9064e0eaca85884f10a220c441f8639072645dc1e7821923e60b541698bd10256025c86891031dcd15ee3a6814119621dc41fc8c552a162fc48bb41418b7a1cfc0a086730af5158e53f8718894f29f42b189e7094e32cc57c81a107f20ecc0ab8431109e214442988310c721f749088581232a33dc62b88fb19d1129e3068cb115ee23740d087710766129c21880c7109e214467a883f0c7245dc6fc877b18a9158e3a685d1010a1f544fb85e90ac6022a339c6732781278e03a89e280db1d440364b4d8ce605042bd8b4323ce1d8a5a0c1fd165f155c4d586131637069cac64b158e9e38940d3926295e31ffc56f440988122bc257ac5eb033247e223dc5bd0aae1d442d484ff240611ea571c84f10a2237c31c91f30f1d2ad655a8ade8b030fe42c04ab580ea24a44f14aa399ea1e8c67c49e3884e2a0468448ad87f622b24bbc51f010923b690088ec92530c5c38c490d88f2316217cc1f103e60be2075c1690ea203aa477c5750d7923968d886e8905f564c5ec8ad08f53181c3d44823818e4baa402c44b1009186630c92d2900b12c427c47d7905e0dea36ec42f21911b16099822a8c3b16bca7c45d7818e08aa1dec3bd18d20fec60c440181fe3a721dec40107f23082115c22b03610e6690e8df886bf1374069406da3c601b42d4433f873222a219bc13702662b0a18cc0d50009072e202950a81d70e8c1d38337045a03aa03ac33f0c0e2b8c2e18075077a32dc68a8a8303420ffc1af9497186a175c57d81cb172e4bf448687f1275218e49088cf88397057c0eb919b2b5217ac29381cb01b20c622ebccb70342238440284298e5625da1afc3bd150601d465b833f1a2a1dcc1ff8ae30b86187457d831102b22e5c2eb80050ea2058c8e08bdb0d4a1cac36284290256064c039835f047a0e943f894331ae203646829129275233ac0d28cf8874b058c3a881a10c72210490883d319f20c9488f83a5045e0b121afcc5915f600140b182bb17a609e411283a304ee0da4805909706be411a2ebc7492222056c2ea8cf92752447c68285d719d50c4618880b48c3b068449443bd867e01d457189e30f3e23bc0d094470b862a14551815917321874472800502c647045ed86a50e5610a4095819300e60ef43f8943301b21f5c89493a919da069467d43bd8c0e154431c88230f7a48443c284b119f61b741de48e587fa44440ad85d50fe2452c67d8841109e4ea488f958f0862341c4728cec8baf16bc2eb4aa3862230324f1c33f00ea2b8c2e188ef0f3e068457e8929a43e23843f3872b0fba24a44bbd163000923be3cf8cb8878b05dc08681b286bf47841e241178a4e045a18cd119173e01cc095811723ea06d203acae3067e01d41af8d1511de316418c8b97081632ac4bb86c491df2a0c68a831911de2e5a486ca83172e30d406e8d151a0a1c5407c86f91de923be0cd860702aa001448692e8911b1d449f4482fa3ee0de22efc54324a50d7e19f8ae300ea1e7c2ef8c5b0e5e0c645cc819b19561b148fe8005080e1f9c3a88163186e20ac1d193e9064a2f541db835e8bbf1194303831902aa2e6400291110fe218e44be8c0c88cb1e7c54243bd8c22278a0aac163111901e62d481fd2b1101d657185c3067e157c0aa80751a2a2bec541813300f2052462c83b908ca2e5c8f1816901b20ef45e9807b062605d43ed87df0c721f2c0d88117018e149c8a38cf8877b1d449238aa3081230d203cc1330c0e2304aae8b9680eb1e7c3038afd150a282450281330b620ef462d872f11620ee4478889310224b7c2ef882f0fda01d4477807b00f20d8c0d888030f0a031414a43bd8b6204cc30388c1066a2e640cd8ab5036a30dc3f3915f0fba0ef20aac15515f60014541813312521eee3ed87b38c722a4405a4155867e00143cf8a8515fa04cc49487db0c7206c40628c0c80eb1eec3f681b50362067c0ce80c30f66055403a817695e30ffc60f497792ee00123dcc7650f721da2232c19b0b6211923d4c7a9261d0ef68fd83bd17a903ee3a4861b25d2056c07d49298b6224a2571c33f15bd03be3a8816301dd2b7e69587a30f3e34421b2c3650a212b662d7949888cb11946e391fc956b101c0c149ed82d24f3a4f2c1e509592446137890f8eb2340a410cee31c3e41aa3d7c7990f2e169caaf44df83ea004c01281ef028e0dfa19fc33f09be1c643d785cb252e25bc39c88210336243cabf89e52752244490887e32296509c4c5898725d927963a685cb0ed2243cabf869512de0214389865b0661278e303855f036a06dc09580bf2a1e2d0a488c9e513c64bb2487c82103361ebc30385ed000a4444486c7f10c722ad2472c5af0712175a410c74d0b961da44b7849312d225ac19847af8b961d344b78769121a243c19846c5833647f436288e48ab31c340428bea8927172c3a6862302be56acad4919b0bca16a4249916a89bf0cfc2ac8821084e1ebc0f1855f122200143519241024a137a488c91113d9208619f88210ab12b065f58aa99c46) (q (ReplayFast.packedGroup 6 0x8b634995a0844b1d444ad42198cd2114a10acadf27c1080e1b5821480bf181c02f41fd806626e2041c04d0105072e2628780833f1314a8b419d8e9a56520cbc2db222905d6298863a82a318344be411da0a23b9417090c0822f53dc3ec40eb837609f2070c50905c21bfa061c7e70361028690087f8812f08949818dbd271209ea045c7590ba101d637c80e080db111c22480e88077022c8cb4035956a170c30f80350076155c050875100da01d40b1809701d604743cf8c350ea2058c0cd8a83284e1fc431c921119f2469c06140eb81d601b42e18c371a2a183408b411d80f20e9a08bc19b150a509c06e87f10fea48fc31c87cb0a4e06d4a609492812f2ad401d80a100ea045c39b872b147600d4036819b02ea102c3cf8c59012e32dc3b9815117a60edc541831308620e944284097947631643a88163228a187c69895110b864fa41d383a317a608bc1168325076e025c08e8cf90256182c416417581d61cac51d806d03361d442e18d1518b618340b1914527d20e9c1d18bd5045a0c941db811d025620b208ec60f185204740c9415182c61d442e194d706de48a4a6a92c30186272208ecdbd0922027204bc5c30c3e025a08bc0a117b601d2036cb9700da03ac3cf8b9881d7187c69895111729030e2e1861f275211ea04bcb2f012e207205cc1a7032e1982050cab50076183c01a80750af202e400291112296213c0508a03018603ac62c81cb1a2903ae54183131402183c2bc8a83247e149c88887f51102066c2e1861f18b234545e9811d0d0e32dc67c93a9223e341467580df24da173c1f7812b22364b5422f873701d5030e00284030336183c2bc874d00324a5c3c98c591402578ca4b87f681430014201819b0c1e15e42e1861f01861e7c0958c292236111439b80a1140e316c41387f719722a142ea831319f62f5422f92d501d7117440e8b2e817302e4050c60f0af21c6203ac03b156a00d4036c42703ba212201dcab50b8600d403a80eb0142058c5c7806d0bda00dc6578a791a1600ec3068c2d15760374af583090fea031c09587cb19e6064c8a38073022d02865c7819b15e601b42f68037195e054405087f11082342c3b88c2d284a02d20a8c3fd080e306a075cab5006a01d4075806d171e1d3453c858b12de00142e185d519e64ea404289ef066103ae03a80eb02a201b60368d0a82a300143ff8151084e2bcc1d983f3219105461fe84030ffe3182075c03500ea2e3a061c60d07dd018e39f806281732e643cf8b96812f04fc22f4077a51e57342ac4063a092025a01dc30d185900d601a80750076075c4248d0b092601b201dc075006a00ec0318077125202e40619497150603ac57d8409196e56f462c813107720e64218860b10a633e488f87dd26ca33aa075c427125232ec61c8aff07f656f41f8871f18b9030ea4b8a8315f634542048cb701d61cfc7a7844b223604ac002923f0766149c061843119f24a9c4284143907e485206dc19f233902e649484d90c1e170c3128a8301b61d4406a80b91a2a050c57d842707e232dc1ff8e1300f62f4a0a1c5570e89036e4948a831a2a32dc57d80db01d700141cb8c5881b71cfc88d8f4f0286001491f83b317c2030e91f85270e7e183c2e18575275233ac682807d08da054203bc03500c601d40618929007601dc06d879f1252183407595bd186e2bf462d830d115903ae4948cb881b71e7c1de8cb915fa036c39f911b0256489c31c8851000a20cc61b40c3806a018c03a80771252136401d80c301aa02e4075879f0c1a32e40d08c5b03222f52061c929018603ae3cf8afc818724a401d879f018632e406dcc5b000a04c419383f91025030e39f911b025632e4913863910a200141d983f9062210c205cc75102d24e9439f80eb0286446a03bc92908c9018e03a80631a1501b63cf8d0c80c71e7c03a89f100ea00d468689ef172900ee06d860f2336036c03b80c30076080c26c860f0aae170c31280630ea205a49d2806d2b3a4e0439d81a703fa0e9a031c60f0b862a0c57d806328b2525c91f93a918b233e467585270262031c05c406395f62a0ca4b8175223e018c3a4840518b204c40e58ae3280230d20bad497000a48fc6758c351a0a0ecc0ab8527014900ee31281a9040600ec85a875102d24e9426c860f0aae170c2138175033a4a4423983f7111505d6312803b216a1d440b485570b86447c2dd403b84062a0c57d860f0076001420283b302ae316467c8131018e06c43f187e70c7205fc3ee885125ae05d48ca84310afe0414675947528b2341201dc5c3000a186c3a4911f27523164675803b1a09018e63c8c1700c631fa101c73f1e9e446c0a184d90352189491f8be11402183c2ab89ab162a0c520cfc7910ec5067630785c30ded036e68580c38f3e01de3ff807703ae212468640778ffe2bf410c83930ffe345426c860d247e149c30781a90ffe189403b8cfb018e030c62d8131077206c43f387e910561f7443c817500f601f467694591a0e4a2406085e70e56080c1b140c3818e149c3ff88c10e7e001488d8f4f2512055c095844b1a0e1d542a287db075501de5038a09140a48fc293860f0aae170c26289ab223e2c549d48ced1a0e01f42db846d062a316c09883b902ea48943ec87db0fbe17740cf819d02fe18e4436926d0362122c24680db018619a403b43ab8d5a) (ReplayFast.packedGroup 6 0x410a074c4e9056603a4379842d0c22170c8a393a90c66149c1038b37165a09fc514911f0cc607642b881891601081e274842d1352081c164867f06620acc10380e909d210b434a86110b864ea46c08d830e1e1b5c36982a900964414066427f964a1e7c9168b38840f13a416480e9097225c4058842d135209fc10380cc84ff1b5c34a85c327522e5438742078082081c13f88a08dbb1b7c67946d9885e4bb235fcaa3198510d665884351931069e0d384ff05810d8e1b18e908d27429c12790968bbf041c771418b831606142d442c983de07cc25c42b3856610dc16442b38bbe1a4c59b86fd0e9a1e8c1598b328d271d5407485df0e1a021435c8693097207bc19846938e1a02140f983308bcf2cdc59287a31665177e21b8581964a2ea459b45638d2a035a280c73705fd083ea06820f04261cf43b144a3808a07bc251876317be50f2251c04503de54fc2c084a317be47fa185c563000610fc185843194fa2a84531434783de1d8c1a38768884311743b143478d120b1a0d3c1a723820b02087c9bb115d04260878e1702123712160c27d0d3e551a142c727068d069e218828481d32cdc0d3842d09d21084596911f0c2203a42e1863314520b04592866303b215c45808e0301be01149438ee2858313a421680e9034e42a43c190ad0d1226a488f861103de0b043cf875d16721e4c55485f300321ad418a9181281a1402274cb3308461bf226ec44d15c912d64ba8bc517961104398448595ba1e7c57d447f808a505221fcbbd179e1e8c5e9442f91362752216c1a7091a42a210fc693043d108e3d18b368843177c2c993a880d303d40349178872337bc36c879686272a14541879d14f90bc65318a850f3e2a0a167cb4f13a90b265828a2906262c92161c135040904160828b3882172ce459981058f3a2cda080c1051b7204046e24105820a042c7174067813a027c2e5806685831e7c3d18b392b0e2cca159c5c30ed1098e131824920bd01a603480f48543091c707425f84be414a116c22d1c32097c866422d84c6098470741e7859e0b0c1608ef281d3079c116900b01d2380c12c9096845b079c1164257848e408a12ac2551bda098c81a425584ae095470c422d81d208b46f6825f204508b6074825504a6383a074c0e9034e380c0f3c97112c212e20d3c437164a10b436e40e98e3e03a40f384c5201642a485590a50d820a844b881a7045a4b74463804d298a428c2418b28845b42a436084b905e21bc482341a7a15642947718107034d079e37f80b5056610bc86741a78dee534c64e40e98e3e13144b884e9045a402c85490ab214619c407490a7090e179a074c22d12e21c7c26e84ed2156131480590a90d820a841648ee309d2428c21f86710062079c07490470d262e2c5ba88090692216c43284550e361cb42af8bd7215903a625c89710e3e1374276822d098a402c85490ab0d820a8434d82c901d213a485180b10e2e3cd41c8880310c24694856867b034e4ed43cb83e98f1a2ce21c8d4b506ae425a074c44701d10b2685486c11b02360c25c897101621d1482386f1223a503c2fb83e90352508a150c6710dca22e2116c71f12e213b426e84e9098a08b437f80b50dee041405a93b5086e10b4512422d816a1be4a088527097225c405882a11abe40dc3a286c11fe21bc41168505118d0a8605a86f9282212e44b880b100620acc6ce8d9f1b36439c33b874520c22cf411688090a0a216c228847f090a231c59e880d10960b2406c80b512e202c437893b50d7e12d437a842d054249b41e5887f084610840ad83910f6d1d165d693d50e8a06a48e44755886e0c323a2c2f129091c7e06989708dff408c217c42f0dfb10dc592410f821e041477646f9a1ee0acc81c46f18d260aec9f686f12769069e0f981a70db108b605a822d21ee2cf4164880f109a18fc3c693b4845b0acc81c86c104590c365148b11061a2c9237bcee305663bc2339c2e9277d19a6ad1832c8c7719dc01f824300b2120ca9b93de8c6f456c32c86570c9e191c173953d03e602c4276831f163610e4066800d1611178603282710bc1179e19694cb27c517860208b7c8aff15fc2eac539153514ae2958a6e845b2cf4a57822c8b9f1a1443745818d2a09dc915457fa85229ba2bdc0c9165515c65148b2900fa2a2a2b1ca7d28e23352249c07b092515662e08636894f29140408a32892701f45e044918922289c0718a208923037406f8b0e82471d34aaa8122891b2c3459586e1166d102e2058d0e891719944d3440b8816302223dc6e119f50e3e000838e88e703140658a7088cf00d4305860d19890e6603e85b710aa1f741cc44658aa2017c40285e088bf00047ea44539d3a408c155907a88630104957440b8dc233d2204c0cb1d5d101e3b08716858b194416243e9819a02c405783e8880b07e46a3440395f61b8457443ff86963a321fec15d198d0fee66c86e119850fce660844d19850fbe01a80c5019629821f2d0391d620aac84543cf8ea244021dec6e10ac90ee61f2925e876f1a6c3dc43abaa6639521d2c12b0266537c10240b98ae202e21ccd2730d590e4e2ab8b4086d704cc2eb411782ae1d2496b811726750d8e70180ff1dc5087e10f94af0df90c46303860b19e50a3619287d6831f49a4146818e861304cc3d4427b88ce2722067c5b90c1e4dec06787611301)))) (q (q (ReplayFast.packedGroup 6 0xe2c0b98357077d07f610f8f51205e0d5c44340f780b2061413a823d048a087c402403f9bda383c3c08e151b8a19c433980b1007e387438b8b7506ae373a070c18504f209d411e80e100b2081c96e80d3001a013402481fd05ce158407b831f28464d3c21c867300b2494ca6285a50b460e9c002824d07163d4486d817315ca120c86e424da192087c86841fd86da1d1415982ad090607f49e6805a840f061411e827504f2038410386730e8a1bf4083824b06361d545234207830a08f413a827901c2093c058824d0636212c36d913f06261d5c290804d0d76081c3fc95030906339a126c059047a0934877821f21b9093602c823d049a3bcc10f8ee8849b041c8b4824c849f1d1437e842d020e0936125831b148d092e514803514c5038670b87810ce6387436080e11b8a0b9c2b08def0eae091e16f8e12833b37b415b8db880a719940294185833a061421b843e847f55fc2c4421f8d821e3416f821e833b06140ce9047047e417c1309052847f067411f8185208e414c12994071fe106760c2819d0d26092c12390cc833b08fca03819c80cf1d743af923300cd08fe0c2823f049909265f2824b04923862126d04704be37da11fc185047e0924150423f9c06093484b419d830a067412b900a833b090411f9096830b093c0c2819d081222043bf419d897e0a34127818512ea07bc05a9167063a10243f2819d0e4e1afc2de84b4897f21340c2880d049e02d420482af097d10263ff939d2afd0a360c2877f050e07cc121824f08122f3c5828bd30ffe2ee43b881a10fca0a3400c87631bf60c5c3958aa511c20812146c243160a1ffc5dc81a10c0225d451b87e50032542418b8bc3040a061c2d988a3114a20fc358828d07ad220643794070d131a243b1424f821616240c280b511020c4c0628e771d3a093c1208ead280e39b2440c0b5021616240c2880d018a0c4a426d0611c36093486748318216032c426480d9cee3a741268db88fb714942a645098a12538c68047679ed23e041208fc08c770b7c16e8a0d16c21c7a204c63b08121a2c10a81ef088a1d343b3870f8b7a171c8c04409881208540c287e50d7f17a49494409830a1afc2f383fb816a00d41fd84088cd300d4545463b864208540c2877f05d255fa2a0c035198512fe821907b049a37fa0c2c1850162212c2c48185227e0104058932b048512565de80351609101e66a803516650f0eabf8214830b0614107c04b041d061605a80d3064606141e180410936033437e80af218655b444093ad0a8208d441843c3816a1e0437f831d05760c8c2138243048a0db4180c0590716086c406883b07820f1c1a4816f02e6101c1564185816a034c18e83230c76010424d80cd0dfa430cab694e5229a06143ed8830830b0c7431d849b06460104066956d01a6430ca7284bf016a0f0c27c85e50602091434a8495030a191c38789db0dfe2b341b64185848a1a5436a86ff06da10e41c58185051e001231dc0b50e8a1bfc06984c5063a0aec3c080590cd2041c37e92dd05de09141b68243009a0e2c159821b0c7654d40fe4669848628da128c0d3098a126c96e82510f020134334406f80de0a3a440c4a121851fae38d8b610fd521fe1908875842a2196176957e90a71da42e3809e90a319fc5f1484f8dca1d5a3f5c7eb0e3d213667a8cf90f3a33ea425c67307212106a738af6906753ac62a4831978e28dc06f8b3e8dab505c6b046d38d720cc211bc6d50d3e257c9ff82370eb201c43ea85f30da64ef2416c7310b11209e0209430902748dc86546d58d2a1c543888a9d0daa49bc5f142ad9e523c541568f5286db41ec86782ad2045090e121836d20a5090e40982432b72408a409cded0482383a3d1ca0113ee1e8c4e9480f80d603da149d16b05251eb63eb82b30de3121c3d6832c8cd31f5c37f82b30fb21a442438668846b1bc411a90cd048240d2402d039055a422a3fcd0e920b60b8477546458c8a08da081ce171b72040c6e2476ba1ee418416f90e0840f081c82e44a78ed6129c50947f79bee386c70e8dc51c261b043c6805d043d1fd603593748c7743dc81b863b1c350ace15990e68f2343cc84382af1d59120624090e5091238523aac7910ea9120624084831c311fae16e86de8fb708d43eb47d98cca19ac81b47d78dea43ca3c9d0eb2066097470b47918f223b741688ede8f230b7416b90428f0337b470d82ad1bfd1d56774905905a6420211ac2350de11d1613f90ec8e631cc481a8ded04ca408a398c73104b2096c70c4731a19a0974707472da1ea421c16d8eee848b420481782ad21c108d61278245204508ce11a82330c8a00341094727a1ce3aa41579082872b43d416f90de84a309441ca471f9de238bc15b8ed68dbf40bc87082b71d4d13a627486df056e43dc1708ef08e3737bc3f546998dae418211cd4430d3208e237fc18920c11bd681a82ad210d094637a824504a237b237ecef10df33b5c1568ede8def37fc70e82db1b891bd681a8e190486417a372c6f50dca418c168908a8deb420487182d520b11bc682f8ff104b6414a372c2df05b2410a36fd03905c23b5a36bce77056e3fc2274ceb105c238ba23bd05d1bee041c76e442d885a418c82182db1db910b6216847705aa3bca216d08b05c23b7a159d031055a420a13fd085055a40ca103d0ef05c23bb20c4cff1055a) (ReplayFast.packedGroup 6 0xa0c01a89d50d720cc410a405d830a00ac017c0e9080e00d4125802f0ec61cac10a875b0e9a33043b4858b030e16f456e88a506fa3342017c24b017e03a42038601006a1aec6608187114a18e40db81a119321ffc10a402d8bbe4292015c185005600b483080b5005e39dc36b82af04e6410c6fb805d018a03fc76e80b716c241641c883e920c501768298df70ec64a7c7918173143601665a185a70b1500be0c28059016a0c6c015802d20be418411e80b301a60624262827300964cac6fb92dd004602bc017847700ae1bc482d402f9dba417c6b58a47005e10b482d870f09e60d1a02cc02b005a3e04029c1e50b161d3410a402d830a00ac029805d016602d418d802d16c215846f780a300b23abc3b5812e80b309cc5b080b5063608f405d83950d2219940568059049a1aa445a91a3248a0e0c1c5838703fa42ea05dc12f1d5a19940a040a396c202d418d8a0d04ae30dc3c686de805b0614015805300ba02cc05a831b005a3abc778812f05ba4382016c1850056014c02e80b3016a0c6c0f9823d03d209cc05186910cca04746fa939d004602ec0a080fd00b2086c01680ff1dce3ba41c586a927b24912016c02d06364f7405a823d145227d4065847d0912121c537821f048e0b747738eeb071648041048004848f10e486d92010d1613948c082c70629087e77682dd21b9086e71782dd1d4d050609789a700b236e208ec6650d220a3402c89a702821aa445a91a3248a0e0c1c3811d03fb44843b140a3816a3bbc75680a3025d07a613080b4816702c489f932b00820a0202ec05304a60172056c2471c39017602e831e81470b7486f405d8146101c12580b500ba3abc0628423164901760c2805305d20aec051802b047a017433280ad04e6097a056c185047a1fdc02c89a680bb3bbc02e80ac8147014c0158185047a19cc058913f063e4cac02082bb05ce1fdc02c80a321e602b687a821f21bd014e0c280530efe09cc015823d015a0c6c05a80b321123abc0fe812f9622031452340b38f221a4410380f70cca1aa445a91a327ce0e2c9dc40ad830a02b484490cf1faa078c87082d107160c6407040ad830a014c3bf8273005608f405a80ad00b2081a056c0b5063e1e4415d848a80a700ac02980ad2656094405a40538056061411e805321e64224778869105a6453c404885b01660c6c06984c5025e09cc70d832d21ce015c8768107148d04be87987d9052a3bc2059c23d211243cc348914f1012216c05982731c36034c262832d21ce015c8768107049502ce84490f305a60174051c7d905420382029c02b030a08f416f827300a6016405186650509028e015818501660b7c13980532656028c18d823d210e3bbcae490cd0d86016406984c503d226245888c31148e041c875805721be43941c5866f0066086c404889910b6227437184550f0604bc2aa42df816a08f43eb86f90cca0a5602e82858eaa269a059c02b030a0a54139831f00a601640598665054102ce139805301a60c7c02580cd015e02cc011801f03de43347778d991b2e092c0838fd321d607940f184ed09560ea42fb8005070e0a1485e429580560a540c242a1847a0aec4d34295852a0c7c332823d057602d437c805d134d0a563eb80b4851b38646e28e1d0cca017417089a684c308f428c825f816a1c7c02e87d9134e095e31d86de81ef03dc74e42079b720abc6ff40f7855e41ea029ce191bfe37140298e0e8057081c07b802b04a70b9c18f402b830a00ac13a9061031202d2103c1850056414c13a8ff104f237dc830823d084e02d434c86ff01621c5c791817306ae0f248eb94b481ef02d40c2802b01ee414c13a86990ce6418c82c842b0f1a336c7c087af03c503de13c8df71dba09d47f8803120c208f40c49043052a02a43fd917b0eaa500a015c0b5030a09d407b877f00563abc86782791c36081c5b085611bde3abc127c313018a042a103c2750efe1c7c07f82070636291c27487eb0ac5081e13a877f063e0ba450686df08560e2c3c68a4d2886299a07bc0f7016907f616890e081ef061413c802b1c3609d481b8031219e36746d0823d01ee4b74069804d009213148738f530cee0d5cab187fb1006468c4308451090643b431b824f2112286487b40f780563bc40c290cf04f2386c13a823d01ee0c6c0fe8673281e43dc6f782e10ead07f6213908905a607f207bc02b030a433c13c8e1b04ea08f407b90f71faa43840f1842b0f1a1ebc66d402b805602d20cece5501fe3b3a086c10d1d5603fc776410d821a041c71740fd9b8a0b7470940e1962200d4612402b830a00ac13a80fd0efe0384174869501ae26ec002838b0dbd03f681182b71d39038613a8279033a016411e8a0d043e1b7a01fc7810ce63872015c18504f209d411e80e101a600ac96e8049007e0164127820705ce03f431b8da3043e3642103c275040e0db2127c2ef0a2e231a103c2ad02e608f4103831f2846117c0ea86e51571081e02c82bb048a087c103403f9a32346c31b878080570384041818504f209d411e803f005619cc1b680f7084e1d540fec301048903de339836d063e0aec122842b060100ae0c2823d04ea09e40708083007e034c276835f01ee02c489f8717005607f418f940f223a1aec2a68525132a4b249c1843883fb016415d824d040e087c0fe8ee8840f40e48718f550856)) (q (ReplayFast.packedGroup 6 0x1c3409640b18eea1f52057c70d010a07cc01d403f803e00fc056c9b500721d8a054cdff055637b2051c447089225da01fc03f003e012e36880710dd1005e00b9336807f00fc00f804b0b9e02ba025d57f015a012c05182830b11012e054804b0636213a025c0ad009602d42c4824f2471012e01f801f01524ecc025831b0eae4b7421640ad815a02be21b80a8815b00fc6a682750b12203412780b4814709240519046815300fc00f82150d0a188c09e87970bd217d447240a38492098c6fb403f814600fc00f80a90f2e1b343ba82fb04fa01c437286b51316261c33040a9909e0bec051c01f01461e5c03888aa8147213cabf80a2814f53f453e40a3807e0c6c10a408389de048a038c6812b0100fe01f823e80a740d475682ab210d013e817908105563a9a01fc3c3086e08d400f824300e2013c3b3803f2afe014c409878d1a222a1429d85330dda33b4a6294e2807f19e4ae584a118be00fc68e8697031501c66b48d5f04823622029d0c920b20904817404fa0c640e412090d0807f128404f402f8cfe014c6aa402b972e15f457d401f803e10dc038874d003e00bc4b880e9006a00ac531804f04d609a42c581e507563e9a017c01f086e007c017803e80e3007c037c4370429019e34f82f301ad016e0f38820807f00fc027c02b009e257c00f805b27fe085404481e306163e9a02dc04f003e00ac17984b90d3e03a401a81f1177a275410a87070076128c33f8057845a429c84b82651c05013e01f83c2809b09548058e0304ba429a01fc01f086d00b6084802d1c0500c633f826b04260034027922916d5007e015801f05ca00c434f810f01ad00f60ce8dde806300ac01e826f04da08f400f916d05ca015c05a804d141a14643ec868f007e40dc8678e1b1d5e00c435488b70ffa216cab3867506924c341ab834b1ea642fc09287ab21ce1c6c87084cb04321e342aa8d10807f00ac00f916d007a015c05a826f009a283428c868f0fb208f417286c10d5222d4438805b0e3600fa02dc0b5101e141436f878d0df500fe015801f007a09bc02680b522da0b9401f871e809b0b940f880b1263a503c056913f01a61c5c323864f0cae1964026823b07ce1d8c4a0874080af00ac00f82e5063d0156086810280a71a6c9fa807100dd00fe36f82e3283500f6015801f05ca0c7200fc02b003e1dfc1338053016a007c015877f04ce00fc84490f7007a08cca21875705b24ee201ec03f211243dc363803d016a007c015877f04ce459c39390f31d5e029c15d93b908d22334465885d23320a5c1e5941d230644f4101879921f21f4c5b4883080830994020403f8056007c3bf8267007e014e176831c80831004773403f807a00ac00f877f04ce02d43c8803f040e0c74175806d0d1202d401581f10076162413280f6807f1a24437403d803e1dfc33f802b0d36099c1089407042600340278b6b064605b421c85c72b7a48a4019d1630f62205c0ef401f806600ac06984c5007e00f41768e1b063a020c11e90f3003e3bc496e804d0de2439a00fc033005600fc176831f010643cc18e8267016a02b434f823b06da08f42138383007a386c06984c5003e0154020805721ce0cb4243885f10c620ec3e183c1078e016c1a4816f231e0ab2020d0f321da122408384ff14d100fe06984c5016a00cc844802b21ee00fc11e826f04ce09b48798e1b0d1e1f643d686a900ae013445a90ed25ba21c40cb8ef0807f083c01581f1015a0c74175806d047200cc87b90e10f1a40dc01f90f317aa096c867403f806640dc844802b063a0bac77880a903e202b4036823921ee43843c682bb007e109c36380b51b3a36845b58383076250741cd836d0b12096470d93190082019c5ed403f81a6131405a831f0646092c175823d04de099c1368ef11c36041c3d6805721d900ce015805305da00cc13380a2806700ac02982ed007a1bcc01980b501a60c7401f86f5098a08f437882b300ae013405792dd0df102be37a827f020e12241498a6880a700ac0298267041d014e015803300a607c405a80d3100a02bc3c0931900ca09b4413849b298a01b437c914d047202ca057c0d3098a02d437a80bb063a08f43d68057009a4b7405740bb816a201436080d3098a0aec1758245015e11a402b88cd0566217419640a3a656502c00b864480a700ac051803d0066092c02982150bce00d43ad874d1982162c03e8adc80a7014c6ef40a380562c5c05140b7a382194411d40a3816a117c0f187af042900ce01581f123b609bc6a680a3010601b4019931900ca209c2f0914d0472148c05a86f9100a02ce5b282448107353413791db0d3607c417693ff27ea05ac006801d00e208dc08f80830eb254143ea95af0cf6006424f8475070256f416289e881072a7438a912717c500ce05a80a31a9a00ac1378781047e353440286c10daa476c37c842704de034c18e84c5015e0aec041824505661e3433780b306da00cc34d82591abe3ff4054807f08a221648bd884710e20a5c31f83cb079a141406f90190a9a10948c1849f070655c2059d57f150902be40286f904fe534c0838c9c815b003460a40a3805609bc191405d82020d8a015c02b086e00ac0748035030a01744b880a304ee1d8c203872b015a08543a687690b161c3c2de8add09fa334409994fa815b00d41fd8cc2814700ac07482c9030a) (q (ReplayFast.packedGroup 6 0x2cba07ec0a50c22170c31981d927520fb403e85b7000a055c07e819b0176081439f83a50d4e4ce43068d0481fb2e5c5b8860d0342015c99c82050e7e0e9205ec06b0c22170c319911f27520214219801b00aa029403e81d90c5e149c8b187510ed21a9405e80d780fa16dc06b8c4d1a0a2e1c098860d0336054c99c40d780fa16dc0ba920916ae21a409887b2817b1cac3a895bd06d208141d186070266053c92440a58c22170c31981d92752447c05e8b7f19d633b400280a5083a18341d288e2817b170c8b180a58e562dfc6758ce1033615f406f925f040a1fc439f86391186311202ac6110b8618cc035911f27520214219801b03b22ca402a80a5165a2c045898005075e1aaa052c0a51651015688f85c32752184431981d9165216dc1f680a5165a2ce45808b1d00aa0012052c7510ed21a945968175160101ae30885c30c66077405e80a515ba1ffc1f8831701ae29e4512862d00d5035e3ff83f10c22170c317832b223e035c03e8b2519b23264002860d02ae015c07f40d787e2170c5908c95034247fc18b872b11c232f2052c0351516029401a8a28814b02f430885c30c5e18cc0ee832b0a4e4ea488f87ff07e200d45968b290ae200142db83b302ae02948ca873d0fbe157492140bd817a035c1f886110b8618cc0ee862f0a4e4ea488f8581006a336c6608ccb19b2310c30d85b708da03f408b800481fb00d46218ccb1982170c30f875102d2478c06c80fd19a2155c2dd40fd88da22c440088890bba4b9a06bc0d7017b02f401a848515c102f605e8a8c81af18442e1863303ba160406b824b0c1a170c9d4911f01fa03fe01a86110b8618bc29393a9223e33446608ccb0cce1cfcade85b700fa04ac18a8763000a1d0c352815724fa176499c40fd826616c42a8803519b63304665861b00fa11b4074800502ae1d2493d40e9806a1d444608765017e326206bc03519b102fe3958d36817b2ea459240bb8336054c04140a5810a252c59680050076055c18680a501c102de1d9815707f2113a059d4430112277c48740b1806a2cda01fc61f0aae028401f8510815b1b845c040a98ee60f52053ca1b15d2030457740998b6204cc0bb40838b6217f4099849c80df07cc288406b94ae00d451140658f8e397a02ec1a31189016ea15839e80af16c4099849d244d01560d181c680a71ed493288e4809f054c0cd8607026637448bf404d82664e148bf404b82664e848bf403d807a47aa020c367074500fe1f080bc803f075c00f403d8fce1fb44088464806720a47054031851237f2016c1a11935007e2e292be800f00fc00380bf003e0bac018401f805a0f0c00f802d007e02fc0388007042a1d3417581f10d961a7c38980b10db100b6016803f000e02fc17591db0066257c9fc9443105900ce213802d007e001c05f801f047a461437680b522ca0bac8ed806b0ec601c48b585030072193c11d83830ea21da42de8741069200cc26280a900a60f94229868f07821bc441e88970d5e1aa4244866b1af6139c8184033a99a1fd2016c03f000e02fc00f82670f7e193c27840098b4e2d0a003c02d007e0024003803184da005a003c03f005a00240038017a7ca1a8403293f5016e214a003c01f007e0024016803104e2019405b8437042a001c3a687970eb6016c3cd86cd002e0a8a018c26904e21b2c34f82c10e2200dc16091c109fe069c00b82a305ed00b6018802d00120c72016c0ad2afe02b401f803104de08f4004801f0eae0c4c376804b0dee1cb407484c500aa139c06b86f68013002401f88750059002601f802d0012007c18d8033007a4c6441385c90dda13d427788f70b1500f601f802d05da07c418d806d0066019411c801f0b9e02d4172800900a6013c1f2878d17aa114c12d824f1cd900ce016803f05da002400f86ed0066138c2778521003e1bb427784f509520c6c9d9803f10ca00f42c487932a0603f2019c02d003e1bb405a831b007e0b94176800910ca0c4c019805522ce136c8b5850d0fb500f69d98731146900ce0548053009e0f943c68bd500822a12016c03f001200cc016806f2afe01941798c71238248f423f82f6805b00cc004801f007a00b402e403d801200cc02b8a36805b4ecc026801f0b1228dc041802c806700fc00f822703e210dc019806d01760852019c071016500c621b801f042a10c4016808300b90026053803f020221fc00f80a7007e1a6c080886505da19e435e85c70dda4614a62800900ca173c25095cb280a458c21c92bb05221d042f7837907360a3c69a8da30a123652004c01f0202381c36686ed014e00fc34d8865062619e435e85c70062015427a84f702ce16942cc859d001244143da916303321cac38b8f450326081408588e1108100c600f81010dda029c01f869b10ca0c4c2c480b505ca19e435e85c7092e13bc275803d01fe4e4c1098031013200340198b6a81ff114c05482591cda03fc76b41038a5629f2080c01f007e1a6c33c81f1086e04240368aa90429029e081810d00da00fc138826f003e19e434d81f10d762aa4053810100b90436081803f003e042633c80b38d9602ca081c03f04de10da080c02d09de153a07ec48119cd03de66d8035167102ce059821481d3131427a80d78de243a477582db210502a60548db8817f02b4abf806e817701c455440ad815a007a059c69f03e2) (ReplayFast.packedGroup 6 0x12c074801901da516489485f90c1e0364102811d02662e0c0c1c19b077103b60f8804b003203b408e923f034e149c5c08a6f19de311c0cd80bd0fc6230a08ec1f101d2012c00c82050b6204740a1cb81025f07b4623411d81d208140f8816f0096109c2e1801907da2ab408bc117145a267452c4117826603140d887e71022039c39591631702060c00240ed803233e2032c7710411012e0f480e9009603b468a81d90032034c376945300ca02d2076c04b0211029e2018ab0809703a40ec91430bd623d4424820503d2012c05380ed022e0474524800514d214f452d411d81d2029c08e934f143504760f480ed014e012c07481d91092081425b8527003229bc08e8a4902e629a208ec0e903b22124076816f029208140f48133014e012c8a185eb11ea170c00c8a53149629ac1cb8a5d2276034c05a846108e638fa076c0a7009607a407481d91092081425b852700320fb4076811714d2286ca2883750f4d045e00c80a714dd03b60ec9143109208142fc813301da29bc534844d261e223c44988790fda059c52040ed94e229ac0978a5c814f012c0f480e903b2450c2f588f50bf217944248205096e149c2e180190c3e029c3998535032e050c06381eb000a083c9a7952302be063c3d3811d06821454076812b0b521d3c11d8117089a3a8474c83871cf1045e6228117193d083e5728ac302e71cbc0b941eb832e083a0a1ccf9000a311c66e8ae9026e1cbc9a783d11946050c444419783d2029c07481d91092081400c816f029204cc069887d0169029e02581e901d2076442482050032062406980a70dda07ac063819702b2031c37680b50806137475d41eb81d2076400c86ed014e07a4424820503d6056457441eb81a62a9c0cb40a781d20764424804b07da07a48a185eb11ea17e410284b70b861ccc29a80a703d6083e0ac8afa83d704cc2eb8cea814f02d400c8c79194a309c3b98411067d012e02580e903b207a400c80d30dda02d4053948914dd029e541804b81d207640f491430bd623d442482050032029c0ac81490096001419b81eb188e2244574404b81d2076442480a702b205240f491430bd623d4102801900962bec103c13303d7034c9b1417583d632da025c01918f22bac6248157075e2a9c02540a781d212dc2a281d903d2186c8a18849040a15442fc801907da05d406986ed016a0314103876f032e2ba457780a715aa12cc439820983421f3a0cbc1330362397c3f38783032d081e67c8afb024703142a8813322fa06c4a0f81230fc5080e59b8a8b123a2c4a0fecb371516202c58941f180322caa0f4c01901d2034c0ec80b50dda123459581e79cbe032451441e58c0644c490841c786524ba20d3c73f038e036a074c581006a03a466d419d87fa29e2074c0e907ed065e40880e681d31604074819702b200642338541034e06740e4c19b036e1f8c8a592e90009067601a8b7881b71cfc06d4183883a060a0cbc4850032160401a81c9033a065c66880db8b86006430780da832f00642c081c9033a04cc0cb81a7006a08ac66041c9806a1cac39f819319a106762c08035033a33440e3d23f1e9e125c3b1419d81d216040cb81a7006a06743b186bb29c107165df83b518dd069e06382f0833b221402541978b0200d400c8cc28327039c44987ed026600d40d883ef17f103a608684850b0203a43a885c30eca1cacade803519a200d42be8b7881d3170c2c084852b7a00d40748cd082eb56a400f817505390626970912f0ec5061605e8873018105d61ba84a10ec505ce05a816b81960ef20b3c0cb0dc2135c2e9412f816a06840974141889a04be099895d00bd048e4f98d04823f12c42b3411d83b6171400c952302be40740ca411ba4be03648944117834220e490a410f83da316a084c01919f503fe0cd868680ab01f4a33401980aa198c12580ff021200d402a85c527520214308862f0a4e466c331911f16f2274c6608ccb0fca1d3495987750eee006443395870af21a945db8cd10c3a2ef2086cbdb0ea2058c1b483a281ff0154331824b00aa17149d48663021200d466580ff0212066c01a80550cc6447c66d8cc1021a03840808005038e16bc668806307ed043603a927f102903fe07f810980aa198c59280550212198c125410980aa17149d48b2d0212037c08680550b8a4ea404286110c5e149c88f894b16521d3495987d50f8a1dd43bb93112b0e2edc582410d80aa198c2c041098c2201548cd8b0082031d440b1888d058a0e9a07fc03500aa18448cd866316f102c60588cd880d7037c05e87c503910156308911f0b8618bc9d4863300d6076421980551436149c042801b15162bf45778afb152a02f43f18151156102f6a64878d0389015630885c30c6601ac88f93a9010a10cc00d81d900aa28a405e80fd94d216dc5428a83149228bc3068131043a046c0cd81532672107420f83bb100201cc3908005148e0814050945c817b18442e1863303b228a41f680bc81af458cade872b0afa081205eca851506296c517860d133a105c102877b11c502963a88769073e457c1db40558c22170c319806b223e4ea404284330036015405e86110b8618cc07e80a50b6e07649d480850c5e149c30f800501ae055c35287690e861d3c3a580ff033613346838c4d0516341207fcb99172e2d5c4b48891072e4cec1028b710332))))) (q (q (q (ReplayFast.packedGroup 6 0x194019804b16fe02945cb80b502d61e9454a40a5889a182c099805f111e224c43c87ed172e059c5a4409781d2069c1028019007e06241f6806500aa00cc02584270b86076c0698aad0196025c0cd94950fc6452c97480a5089a050475a84171429029650b80d7149d025e51586c51421019602a801914dd015601980e901da01940638537012e066c90887e70fd2204443c80a500aa2124102836b0c061e9406740558066029404b819b00ca48443f688f301da031c305803f01d2170c00c81db00aa2bec3b781c922c61cac0538784819f1134975860309a61e0c5624055833648443f487cb0fce1f7442a87e322961a1c29b80c70c16109c2e1807d0b6e054c1b5935f00aa05f499c82050f1a04ac098860f04f6033c6e08499098230a49c486eb089620a46d988d3091d02960198065012e066c90887e910f203b429b80c7007e03a42138019034e0814226836b0142134c0ed84031559025e07680650066031c01f80e9012e2124102844d009600640c486ed01a63aec9aa8b96812f01940768033007e012c074801903b610cc06d8a95018e170c03e836b040a48fc30784d904f6033c6dd8db51b6e1e346e082231b5a0b2c4b48b5716a204c41d783bb1b5e001459f876122c61d44052809706dd036e07481db0096069c102836b15290196076803301d200640328849040a16bc03080db022e04bc0cd8aeb189203bc07a91fc822f00cc06d80ed01d20194424820500c2006418883ed0dda034c08b8ae9045202d40628ca3000a397c3c193ca822f2bac65280b5045222a407ac1c718f1036e0258019170101960768033007e012c074801903b6019410280db15d22e040cd807d0b6e054c07a860d267204c462340f582a6312409887bb0d5903b6019803f01d2170c08b8849040a03b4063812301ea458c39588d515ca1a8c1ba80ee824700fc0258b7e822f00cc01f804b01d2170c0ed80ed0c16031c5bf819b24221f8c3f6914b11e603d48b1872b15ca4d7c3c58ceb0f0a1b845fe40f58c160722076c03f00323372060c0e91092081401980b501571e940b540a1909200640c48138811f0ca40a8406581d210cc0ed80330c36012c21380190aa2157c30385af00c22bac54781ed03362afc1f68acf01a62ab420b882502a23a7c74987e3061e452c41f80650792070c6b880a90d9202ac2214061809603a42e1801900fa04cc05d8b8300c22db41f68be916aa06c489888b080c302ec0d0805711c2055c395916316bd00ce51481f1028603a40ed8a8b166e03a421981db007e012c00c8b010ae2054c0308b132532081413d80cf0dda123458680a10065018607480191656076c0d380d3022d00fe01f8061011e030407a876f01d22124102855100320c442ac92510096170c5178a6f14ea286c0cd94770c3203b409587e3111223a452481b90e5e1e14267856a81eb018454140c180c200fc07481db1435023e514806180c2048c06380f50ab22124047876f0c1a00fc07480c102ba0724577833b045103060748849040a1564928860d0096170c5c38a9501da2d5c39780b526aa21ec060412381ea4944293855900c2023c306803f009600645c08ae919de066ca3b812b036a047605e87e281eb0184047803f009603a40ed80f5018e183454a819b02ba07249088aef0ea213fc3f191290a1e257c8a580d9258a0e9a07ac0e903b600fc00c8ae8811f01840258019011e15640c28cf8811f00fc07481db15f5018601f81f100c221242ac92510096170c5458b01165a023ca3b80df01da256407a80190dda034c2468955016903b6a3b83750ec61d9425092c080c300fc07481db151500fe09180ed01d2018442482050b6200fc0258a2f023a066c4788a4882472a0c076c03f01d20184424820502661564076860b0c36012c2e180c703621f9c40880e70e56458c09181c9170e12cc0c7412381d200fc0308849040a03b40b7801902460524103412381d2018442482050ab203b401f860b00320fb406986ed024602d2030c0ed007e182c074804b00c2065ca2c91290c1e03641028133030628ba0cbc06101d203b401f860b009628bc53a8a8303361dbc08e8a49240e230c3c687e30c32267c2a88527247e081208ec04b01d228bc01f83ed034e296c4ce820480c303a401f80ed0b860064063819728b244a428784710a8a183c06c811d2ac2081409981b10fce1fa440887cb00be112ca3484a500e6018435d811325761324721419781da00fc06380e90c16170c0cb819b02ba072427f80d7178e06446264197809603b401f80e9030a031c305861b170e12cc0c78205034e2d5c09881b10fd221e40608b48831f154409981b10fc61f9c032881116e222c41f68b56830b34140ae8b96807f03b401f814380321bb4069848d03ce02d201fc03f145104760388a0e807f03a401f94590c1e08142e18471225200642a2956101da05bc0258b0102a6045c589820303fa13fc31e411781d2012c580842700320fb458e86ed091a2ab420b8332807f28a459b876f01da18240748433022e069c307804b00322c04596805d118a1bb40cc80d3007e2c3208bcb3701da03a40b7804b084e045a02ecb01165a017458e4117955a2c04596852d030903b6074804b003207c40768849040a16c467c81430032012c07481f101da212410285c307da045c05a40ed83e2) (ReplayFast.packedGroup 6 0x25a44a59597130d03b60ef873481b700ac05a80a101b603a657d80e18ee2001455c809b1529036e05086b90e9a02d43ea83310eda035e4c5896b2b2e2532015c74d016a1f543bb957f00561d8c3b4873d06e6140c9b080b708660b02015c74d0faa17d42f885e9062e081431186b50d721ed4015872b0182033e497892d0661030669b894d12960cc205bd57f0636028405780b39bd61442015d57f0e9a1f543bb87750bea0c5c10280b507da47fc26f9049057e4d84050812d03a600544c5892f25ba48ec002894d0056103447340ab81561d349408c9881572b7418b801901561cac2f381a111c22a02055c5b5062e00640b88c6d1502179c0ab85fb0266022c0d093390fce18e440888a500be28e42418cc0806700cc59940a780322d1c2858b0a814b06843b881330aa216dc0ab804d244e1f8c41f889507120e341e940a18e9a4c2c0428a7a811706844824087a2fe371c482406f91f20e1480b4061a65a054202ec4132b2101560d1897f287500fe14481a11592021c1eb40339722565c618402b884e2ab4219837100561444382871a8057109c556843307da0dc45f9851080370fb4a2180b301164a549cd8364803300cc38c8033007e163401f85c3006647fc395801b062e081494e802b003200fc00d85c300662b5c06991ff06ea0c5c102874d253a187c0308055098e01bcae740558032170c0198ad700aa4b1c02e406f807e170c01991ff06e60c5c00d803508662ab40378b9480bb006400d80d30b8600cc8ff83690e560c5cac387ff006a510c2f6839f2736573c03f826f00ba2ab2030c5c323fe1cac3ff929d014a01840508925124e4c1a052c0d3145a2a3c5a280ad17d204cc72140a180c22b1c56793cb15550156ae6930680972b9c2858c74807f00cc38c80550b8a006c01a80330032187c05081bd03361d3418b929712de1ce42a0804b014a29e401f89cd1396484497687e3027a1e5c554914b0be64e2c90140a5a52e1cac0cd80350496079466040a180aa006c01a8033252e0dd414e8b78812f0c5c6684061908615f202ac01b006a00cc00c8add062e33444218192809717140cd8035049605749088ccb0fc65164287912908e2452c2f2870d01b234bc07081c30832001201fcb8f006a067200dc01b0e3200ca00dc0550066006401f804b084e0fb40ed843301a61bb42e1831723fe006cabf8aad06e60214386806080ff1c94a214065a7361c6a02ec51106e63b044eb8a3f05121df2025c03f009606f40f8803303ba1d34ac38317240a1cac39c87d50eee1a944a5894d16622ca45148bb7034a01fc582403f809606f40198019007e109c1f681db0866034c376805d0b825164894850f08e2151438687050bd2183ca1195072a7a2a244a187d5155a513c3a9820b0a2101760f88b3703b60fb402581bd0c122a2c58e8a290ee2017201fc5c1009606f40f880330032187c0ee874d2b0e0c5cad386b7240a1ce41b983750d1a025c01f8065061a0c849fa80a128b244a423885450bca508c0c58942814306f407c84911dc23b6c76a82411609019635b86b312f20214032893f1581025e0199587129e25441984065963a2cb42c38a2880c34e6c288404b80960156ae78032809700cc02a804b126e24d45ca4055807e2c0421380332b0e006402a824b0e9a4d640eb80051516170c31784270e9a2c7403085491652174418680b680c325344a5874d2a121f5202ac5c308b600ca025c033253a2c9201fc7ff006700fc00c80e9009600cc032805500c2025c4248205014202942d7810e814b066c543882318b9028600c80e9009600cc01f806500aa018404b8849040a49442938b9b16b21cbc0b58b4a812f212410285af170a33f40f68c4a80c303a402a8065109208149288527007e00cc0258061012e029c0508a87148602ac50f40a1807e01940748849040a0154030844d08fa031c050409794622e6c5a5836b02d61e9454c406181d20fb402a8019007e01944248311040a00cc0258b8514e601846538c0115da22a411487e3261231ea02ac055003200fc032884901d20814019804b012e2e64542815d1a0e15646764097970a33f45398cdf1896066c2ac81ed23fa33c42c1925c80ab019407480b507da21241028551003200fc18892510a4e00cc02587c700aa025c5188a8714da297c0cd86e10ab21dc426a8a76812f019405a8055007e006401986ed033e11ec68a4065807e00cc02580e90032076c219809708fa019405280fd143d02960ed80a517322bf4063860b033606dc3f387dd02a61ab40988c5a814b2e1467e8aed14e6312c0cd860d02a601f42db81312671025e07481db007e00cc025805517322a140cd815d24221f8c8a58afd19da046c683406580aa03a40ed803f0066012c21385c307da069c5568b99033652543f1914b15fa32e406b88b280ab00cc084403f967200ce01980970182019407480a51092081401f92510a4e01540b98a48818300cc03280e9014a212410280c1007e066c04b8055149604dc3d4403f80aa00fc53440c181d20294424820524a2149c019809700ca00fc0258b7f172e05cc5ab40a580aa03a40ed8a1b0066025c074843303b6015401f804b01f9025e019806501d2069c10280a5007e015404b8a69014e49442938a830182286a053c19b0611029604b92510a4e03a40d38205007e)) (q (ReplayFast.packedGroup 6 0x6e000802b062e1d341f680030faa1ddcabf8077007e01942198aad010e1c24023873d06d20dcc2819017122a144447c8deb070a266c71140018006006401680330036510c01889b50d2a00e44dd807f06ce0da44cc93e5016a00ec00089eb28962ada01dc01903bd00e601580332b9a000c018803a806700b401580030072012c18b8205009a00640198af915962adc5498771013500ce18b8205003200cc6468bd1166a013c5c9403380960c5c102804d00321dc4019404b80322bdc3a6930b010a55fc3858707062e081400c804b00a6323459a850b1725014e8ff85c72afe0aec00c8ce7000a2ccc052947280970064025404d80322abc0538bee807300ac18b874d07da000c3ea87770072019401f8433155a021c023836906e6140c80b8915174623e2023c4332afe1d343ea85f50be617a48ff87632092171c4da8be310a2074c288867d0a2e011a01cc02b2afe1d343ea87770bea00b418b820507da000c00c930b0072020c385808508662ab402987b90b2e074c98f805b00971cac5ef8d37128d00b60158317040a000c016801b2886493401886950be61ddc01e807f0e260da48ff89990b26257c28f85270bf616b431488a3107e02d40258afb152a017455c404b8bf616b431488a50c72022c58888c9160100f6ae6803b803200ec39e899910ca077c21d402d805a02040158003007a2bec07080b4807b0c5c10283ed007a025c050804b0b8e47fc395857d166d00f600c81fb016a00140ab83b5009a0152016c08100560c5c3a683ed00061f5491d957f27fe00fc2198aad005a2a9400288ff157100b60158081062e000c01f8aad010e55fc3a687d50bea1db42f48205005a2cdc69b872b23fe41242e381d30a2e55fc2fd8617034234dc045872b0c721d8c45289b5238e00f42bf403f863a10ea016c02b07da02043a687d524761db418b8205000602d418e802d0b8e1d6c8ff86b70e560302016c09f007e2c442b8802d160900fe04580050fc6055c41f8057007e129a043d57f07da1d343ea923b0eee17d43898695073a1d8c3b483730b2e4d840e98433118e1442040c02b062e0204041874d261608143a687d5010a2a544968441034600145778ae5081e056ca56408380561d343ea85f52afe1c1c385930b010a0c5c1f68003003200e42198aad00a61ee4a3c854d0b2e074c0dd931f00b60dcc5ef84af12310206015874d0faa4c2c0428317040a0fb400180770112025c0a981a30142012c22089af129e0ed4043404b966e068c0a9804b0102020a050cb070a162ed204bc01916ce0e845818157076a06840434089803207ec0428005076a02240ab804d12961102044c0050112054c0d1840f009a1fbc596852f165102260028b7f160202945c3407780561d343ea957f2616021418b8003007210cc556807700a717d42f885e90e9a188c2e3844100a607bc0f980b280ef55fc01c84330e9a1f542fa87070e164c2c04283ed0f72165c0e981bb263e016c1b98bdf0ebe0f744b9405b80321d34985854d08661f542f985e9010a55fc18b876309be0cc44da88510cfa1444023c4f901a500e62e681ce8057006403b802b008e325a015c02b003201dc4e88759000627b419a877928de46cc39481e108ea2fe401c93fb05e6016c8898a550cf20a9202dd5cd0e7a0da402d803880ef00ac03b8037003210d203bcadd0056000c00c80892b7a01dc2e385e7150202fc8ff40778032179c21f8a8116f2330404080ba807300e403b40898056000c018c031121d01e62ab85bd00f100c6a21895f011100ae00c802b19a900b6182803080572b743a68003005607146378b2702ae0c5c6698087250200b2027c3b5009d00ae00c85e70006006421f8c6d076a055c3a692811932013404b40038056000c00dc7590ec61da41b48474800700ac3ac80030faa1ddc3ba876d2b9a0284ade957f07da1ad435c89b5176e005400d80b501b6035c067401b922212b404492dd00362ab2001c02b0eb2006405580b70006333c66b860501d203aa02ec1a300b903ae00c8b7715b602dc6678383047a0d2459181e1026615f402780bb033606d439583c10fce444c8e888371022165c65f885b00be4c3c020832d1e0d000e01580ab016e006407487a3150200dc3b184350e7a000a074c0ab005615b494a40b78e7e16f488940ab80321ae405540038076000c56e80190bce022c3f1914b28762de201dc03b2a1a0212055c7a3085e0cc201cc739067100ae00c802b01560c5c10280b70ec61cac1b980eb007225944a3857d125500e605080b70ec60dcc1b4873d07da1d343b180b5003255fc9cd82c1086600e43ea80e90d3e0e3a05bc3ed00321ae435a8317040a1d3405a86230faa17a42f885f50f6a02dc0748985128e26f448589a3125627ec20681330cd903a64fc8e228157006401580ab0e9a1d8c3958317199e4a0400c8c9715b634dc59140ab805600644e889cf0da500ae0558317040a0fb401580e90ec61cac1b980eb15aa2dc42be8b1c81d71d343b485970faa4d842fa957f03a610cc07540e980560fb435c86b50e9a1f544e080db9386388a05bc0a103de02da015c317040a02d401580ed0142036c3b1872b01d203d469b8b3681eb34dc02acb0100aa2c42076c02b062e081405a801909be1cac07680f501c224c207ac0f512da15f44a740f58ee2) (q (ReplayFast.packedGroup 6 0x2cdc026c04d0c4e01a2026c627005a0132054c0c51c9101363ce80b50bfe189c02694eb062600fc00b8751011203145cc819b02a21f9c3f486391056206c452818719da32d42c4830f03f2064415c94e708f624e4148832502560d82053d2010c8101b617482e700d9029631285bd03520e4a050c9ab11dd0226395872f0111026e0cd92ad26bd023e047857f14f9025e4a9803f13fd023e2ea8ce70a6e33d2046c15702f5022e046816081130bfc10240878ffe1622034c02d15a5018e0008718809b2ce43ce8b328097006421e40479512130a017c335073e012c00094a70aae1cfc05b804d005e011a02bc1530ca900fe03482050b5a015c09b8063007e066c467808b06921ffc04394e901de00140ad81c1083a3452043c19b0b5a18040a98087117e471c299808919f233aca7194a924bd01a610280570116023c395803f026e0d2438c806917b600140ad8175117a32ea034c0170c4e077c034408f8b5a146a01fc03f0117015c10285ad002e1cbc0f6951b16e21ffc03f408982661fc43f986390fba0f12043c8a70fba229431c88a32296066c099815324be56fc0d9406381021ffc031405780ae020e04080678ffe53aa026c7ff2366518c026822f00ce4c9c4d0829900da2f7a040c62700c101fe5cc879d172d00fe5cb8017802e1ffc02d4017807e005c01a8c9880cb194c32c87110a39016e00b805a807f189c00b83cb007d005e00b879500c901e61d6800480ef180429d818d117d01a6020843880cb005c06880730f4e04ac03181d502be18049d681d10332036421d8303036a1fa43e58aa70221018e3138312802f015c38c801680c30104003401780d2018c03085b500ae18043138313002e345403280050eae055c96b83af0fba0af44538ceb242e556c2998cf9067a538a032c627026216d4300800502ae4b5c1d7841b04421f7415e8589114e33ac90b85c70d763d24293916b0ec605242b984a4802f189c189806100ca16d400b91e301b2189c30090b501aa538c2c480b50a6603141878702802f189c03281690ea20e9c8f180d906260184034813100c6015c3128c35002e13fc6758701060e02d200bc3130b1201e400b83bb00f605246e6406380c21e7403480b5026216d4313831315221f9c31c87dd114a4b5c0a6818700c60012032c06100ca01dc03486010c4e0c4c65b81a108f200140c880d50b1101de032806100d2189c3ab8d1500ee32dc1928327102e001203bc601196e06848ef8773082a2eca034c05729d50196030805729d61e743008627062632e40d087d10d06064429d80638ea2162465a8cec80c3539c02b8718807f00fc003405d806a310c96b800480b700d4a7640578c4e00b2017c26b005d015635a842080a700049db404f8e961402026c0011749012e0008ba0808f00041bd404180020fd201fc00107e100f6000855a807700640e540398b362c52014c93b005100ce1ac835c80634d444cb402d8002001a015c6bb0525002e4a4803513a1000e04792e8800300640018d0f0016000400c80031a21002e0008019042a0064001800b00562bdc1f68cb117222ccc604810d000a018453e402b80322ccc30683ed19622e440d18417181226749af88e3040a1fc409586390cce525467a400b80060064005879f19a9002e00c8003001627dc4fc85e28017000400c82150ede006400183ed19623024599860d03422bdc53e94870fc620fc0058c3111be00ac3b18031000a1d24208878f07a602a43798325050e00b421982fb05fa039444187e10e2e0dfa016d049005a3e0a018d0490006006453e8af7181200043a895bd0062458c06a80411a1210cc2e385890926027c099830f1b9500c60b48751074e56741b4802c8007000400c82150006000468a803100c608142fd85ad0aa2043401983ed0006185c59b8cb7172e00140d08773082e1d24884815b12c603ec3f888d70a0e11ac3de8527023e3412019c0310006280c50085e28063000c05a83ed00022cdc68a8cb715f618040188b97082e301447187f100560e9431c8ad119f100c600080031a2a0fb465b8773166e180457d80b5005600c40028411006630d454188fd0a7614cc29c8ceb1a0a0cf467c4033834220bc5648cf9108a0e944754031a2c6171c67587cd150500b625d81d080071e74001401b8cd22b72001c0030002006c0868afc8037000c0008b390ea200d466d83ed197206842ff80190056458c17f85c71a1a33b44828639114a22fc18940038002006c00183ed0f3a32e200dc0030f3a000400c80b50216001400d8b9900c20c4a00dc0011416281c00d80010032042c05a87710bfe16d454289dd115223f429d853319f61f8c67694e3107e0cf4564875680571cac39f8d370409006e2f18afc8007000400c82148003000401a84270032179a000c001000637ec647837507da0dcc00d802d005655fc0328deb136a2642016c43329220c72015c00100060fb46478373003626dc6fd957f066201944da8023002a03344c8401b936e1e546fd874d0b96188c985957f010a0cc43ea80af136a00842f8806905f210cc6f581fe800700643d189d50e9a00042c5874d000224849024001800600ac0008031007a00ec01f4001800200ac1f6800300362b5418b820507da00b45dd8b1f18ce013c5b9402d862e08141f6801903f62c74002804f16e1) (ReplayFast.packedGroup 6 0xac1618f5d1e860d3c7a6402b816a001403483af0055014e2de88ec805722ec15a8f32801b0034011c041000200640338c54802b000400c8832801b01043ff80b5002a07e40068019021602d406989450625005600680410dda006405a8063021616244d6802300da00ac815840b0806005c00a807e80570064020800d00c616243768023005601b41ef83d9000201540698009002602d4029898d14a20d3453289070292013c39d80b880db042c05a898301a60c4c2a7808f012d00ae00686ed005602d2032c1311081008e05a80230057034c288402387b2019200ac1310b6a20d2006c041003200340438433003202d40fc8015081600bc03c8f66802b02d40fc84330dda3dca006c00d002a0064021809500d900360008019002a0154006831b0046153c27f86bb2831008e00c80410dda10cc0698015001e021405a802300560144036c06d0101021605a8ab31bdd008e189810b226603140478e5a802b10cc0008015004604940a2814b0b7e02140279100810b4b6c13c91c0804700540208433003202140118091011e192204bc0c51ce1024665a85a72b85008e00a804101a60c6c21986ed0002006405a8761028a059450e81cd0c921b6c6fa852100450216069831b08661bb40008019016a152c2a78471196a169c89d95c30ec20cbc0e68df501e61b6c29240158082034c18d84330dda006405a806d035e020465a85950b4e166c2cf85a30eba18d40e686db07c20f7c2fb86150ade4ac404884a504da0e7c3c380850252005455e4085959a1f22040c54f011e3c62036c04101a610cc37680b507b20732034c0b5080604d436e406580ca0804034806d056e0ffc747406da1260d2c84e40698562264a032c74706a1014e6ad8a9f1a49012e3b180712b62458a023cf2105aa3ce201dc35313f900c667a8027805e0012012c81f018a15ea011c023020614b42998cf480473404295853919dd00860188e972029004e004865f0cb6009400980210c9a08c4002864d0cb61ba405a81f303de008c6f58458804702d46f581f303de07d4740838508c5007600e802316ae020c62a81d91092020c62a802316ae07640138ac30106315400c814916323c0a013c02316ae020c0ac8c548047007438c8c5b0106315458980231586054c52480270c1e00ec6229459223e31343918c468077009c0418c55162648fc29385b9016a066c0118ac3149203140a9847d0b6e01f40238c4d275200ec623404781be154ca244027962602d40118ac31492031438c8c5b010631546278b190c0e235404d872b083a4cd40024023816a020c62a81db0cc631643768c470dc2067c524401d988600d45894015801207cc994400b898a032437086ed01a63aba004c00b0012111400a86590046192c06680a3003a0a7c032802709b21384373854f00d20c7435d95571b16012a013c64b002a014c1098009004e051c10280a3003a019429380470cb2008c14f80cd016a0214374806904ea21bc036853f03b215643b192c70e56512c4938923104a1592036c0530c961964011801d053e0054066806910de084c13a82170002028c032898b016a111404b955729de4df40368415277101b649e803f137d014e32c801d00460a7c32586e90097005401180cd016a02ac034401d80960214078801d004e008c00a80532826244c040894c80a7196432586e9002a008c06680b50c9601a418d80ae8097028c00a8023019a02d43258053068a01a402580ae80a702d400486590c9601b404e86e900a5027600e802700460054a09864b0139014e00a8023019a014c00c81df121102be10980ab80a610cc0e640a380461ffc04285850536005406686590c961ba4034804100a61d3418e82750ed2170c003409d842e4be41094069816a005432582a90a22000410b404b8636011a004c0690012002c04e85cb010a1964329864b003218c402586ef0ab2014c440816d2582162a04ec0b5129a002403480150cb2192c3748081000e000402082170ffe0734484806d008d020600b89f88017275401a894c8013002443581d703aa002a004c069002a196401380230c9600740409413001201046fd8e0700a64f0c15440818ffe002600481db00d202143108d31002a196432e80270c9600b41a1821701021ba4a77861302961d040d788da8103192c32c86ef016a005410b805308661f0432188190102259c4d2841d13fd02064688a0b002a009c011801d0f3a10749ad40098012078a029c0b50cb2008c3bf93c500da0a7a004c069010a188469884490cb2111c01186530c96007400c8081001203cc4c78525224a18ac388936d0e9a1a740c0858b100e1b9c029816d053e0aa2029c0272502014a004c0690102196432586e7010a01a405185450032194c055806d0efe05b404e80150c961d8c2c5821706ee002204ec015003a09cc04e40ab80d2006404080b5258e0b3c85440a38102006432c864b0146147417a82ef0dce0aa2040c085088a112425e4069802a008c066400b8016005c44f404d93a600d44a5402f80d2020401b8601002e00fc05a804d0c4e01fc01787510b7a08948b1819b00ce0c4ca4387e30c72452c45288bf015653a40b180af037e160c314853329c628f467540af82c6189c01b875101ba037c3ab94e3147a0402055c19b0c0216d40a9813124be471c083933880d3)))) (q (q (ReplayFast.packedGroup 6 0x60c471802901c6107420b801d148e00141f18a5a8053286c0a98a690b6e1f8c3f3914b0fba245c21b91fb02ee291c18d83bb0e41009e30892610a4e4aac0ec853f223e198c0048019004e2bec00c80090cc6447c29f92ab03b218449308527004e00846758b970d4e3412013c0b50c1a00a4010802716fe07dc670402995fa2a54577811d02a1009e05a80c500fa008438e8118804304c4013801c8013006459c8a290b860084955853f223e198c8a381d9165a2ca4545852700122c02010cb37145202d400c800b1655002638e806a800700b420380291a120074003800d0082000c002802115ee2ccc098804f0ea202d44fb8a7d15221f9c3ee814d179e32d467386ad00ae053c5c88009074d00a605a8d0f003a008457b88b1026a224c3f68b33152229f2010c061000600140aa80070042101c9a78b9114fa000c0028d0f016a0034599819b02a21f8c8a580291a2242e461880ef05220402014c0030a5100860018005006e101c05a8a7d1a1e4d3c5c88b3302a21f9c41587e32296066c095801d000600140b18d11217230c4a9687512b3a2784044832506c1000e5998d0f080e02d44fb80610ffe344453e802915ee00840018b90805329f40038001003a101c0068d0f02ae0ebc4488d09026202d454880c50fce08343ee807300fa01ec0bc8ce7179e16ac22b8cb50d76462a013c12b0266199c102400980120292011c009165d008600485e2802f00245ca401580121982008d185001a02d4000801900e2005c37480150d961b343688011007a53c42de8613014e00840118049004e10cc96e802b00521d5c18d84050b1100ae30993a28053467c6ba8da71a71009e0118021230a000400894f1007a01c437486d10d9a1b2c00b8049001a184c00c92dd05fa1d5c5ae93a2804700448c2800129e200842b9812b003201c400b8041021616f40068613014e1ba436886cf0d9600541ce80b509f6149c0118789004e036418980c515221fa43e59213022604542c483070eae00a4039945d138a2102014c009027e04ec4c180290a99009e00487e1002a004c00c82fd0eae467c597812713fa0d2c01382d9059a3fda013d00305ae3b62011c00d230a000400894f10c2601c43748019002e042c2de80a70da21b2c00a80b50866008c2c481f901520c4a011c433016a006418d8757062603147308e4d05b2395a010c009003201c400b804102164614000801129e216f40068613014e1ba43688015073a02d4009952b052213d4010843300462cbc0d681ab0056024c0328026805716243dc81f912364b4442040278866006408580b510fa0c4a011c10b0b422e7c42081311a7d008600480130f1200840938b2f004e008c15582a71ab9008e4ab8d20804327f41a8878906960d340114011808201c437486d10d9a005c00a839d230a0004008802b079e010a008c00100e21ba436586d10ec6005c00c80110eae0114085803320921b3c3668015001a02d400994df040a00fc09b81af07b600c427b802108660c6c5cf8589152e2102018c009006200e2010c03b00421f84397878d1a250116ada890105f5004601990490ec601c437486cb002e005400680b5000200640088045035e27649bb95b512022d0c420810b074a22ec1538046808b01c437486d10d9a005c00a839d008200ae004812120921d8c00680b50002004c021859507d606ac0154011801200c41ce9185001a0004009804107b60044597910101de0522008c009001a537c019803100e21ba436786cd0d96005c00a9185016a0004009801907b6042c10281370022011427b80398072163c3b240118ec64d04480801113320d0a022c03b05b23c5c49983591eb500ee72282ab1e3900ce00480310ec601c437486d10d9a005c00a839d230a003405a800100260064020810b00762cbc102813707d60114a7f804b13320524480826f1e5e00cc7864045a2020d0c7938f2f00220d649a08f0c807700248248763001a02d4000801307b606ac1aa812100861654015c02b09ea014401d881d028a052c219808b0141010e17f9205029100c62c888d8805702d400083eb035e17ac0d58e010296215c0a48043007610cc0ca40279a5235641588d6e80473c341538e34802f00241ce86e90cb61b2c554400f815a2e5a006c00d004e10ea006c00d000200ac0048027001a4a7c2ed800f0a2600040098011012602d4018840300460064205802f000a0ebc38c801680630024013800d0dda000400980190062144c94f85db001e004402280930e32512c4204031804e0004006843b005756d43b14027803200c420580270032018c01588410062102c01183af002f042c2da89ad0262005c41a807e80570064018840b001a00ac94f80011206144c03189d9016a0164085802f0626240435d8005018a023c2a78eb71cf60e2c7514031801a00ac94f80011206006403189d90dda02d4018884116860164085831302c624040628e7d1d722b3475240318062006403180230262042a018c00d0056176c000929f1206006403184330dda02d44e38f591e9a390c79689b31e86042c1c280cb006100ae00680010032018c4ec843300461bb405a8763209219fc480891f042e4bec4cc8b43108200ac4d989c5136100ae000800d0032018c3b1867f042e014c82489d9123e2d0c420890113324bec21980230dda) (ReplayFast.packedGroup 4 0x1edc04c928d00bd008e06380c2803b2c9406381330c0e125406185b10fba204404684290ad1006e09985c30c0e11f400d8ccb2752330c1f980c715b214dc1cc85dd10ee134200dc07d026616c42a8853108da006c00287510eca1cac073888f10da2fec904401b8c361d240ab8b3b0d59003e07b800f004e183c8cd801b247e151c6608b25009a02c430685270b72187c00e8f4f1c22112c09583990eca1f9c3a5874f244e2bd40118c98803b183c8cd801b247e151c660807d0a86332c02680b1164a006430f873f0e6e00740988029244e230c64c81990046117424a809f0776383a014cb25003a04c42db87e30fce05fc3ee8075029a017461280d50929009e05880190017330c00580b4804b002412540218f3e02c2007cb31006a3342004c0030042034c0048029004e00ac00c80b5004a39540ec86ed1d5e003c0cd8153005a054437087830fc61f9c759857d22961f7410292f10c1e1cfc6779459003a015c66e402d8336345467c80ff02ba48440028d050fc61f9c8a587dd24be301485c80d9196e30d489483e319d6015c00e402b81a602d4012801914de1bb4acc8a828053034c05a802503b6006472a4027804202d400c8ae91436002c57d4021a23e198c0048019255614fc0ec8027150a286c53a8a2f0042066c541860d036a)) (q (ReplayFast.packedGroup 3 0xbc00280b5001644243f88639290e0c4a005c0030012189c0038001002600fc027800d1356015400a80110c2602d42de80a700b601fc020802f000a3454005812b220225ec20c8c3706360a64037400b8006002401f80b5052233b4542857702a1000e00194ed001d000e07b80030f420092001c0f70f42002c001400f80060094005c0f700320084058800b0b8602c400780f700422c949d491471996149c05e87e302a202d2007c0f700422de45928019001e2b748cd952303ae184466180c7003e407472a400f8b862c94007855101ee186c2d881330036330488f8cc3003a1aec27f80050e92055c01187dd1022) (q (ReplayFast.packedGroup 2 0x5a000c0010e32000e0028003020a0022002c0030012016c01f802f000a189c05a800700020034041807f001616241d681f9001e15d4148872b02560d6c237400f80060024313800b0b1202d40078ced00ee2a12007c0030012189c0058589016a1e7467580770625002e00180090c4e016c03f819b0c02) (ReplayFast.packedGroup 0 0x400280028003000400340058026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34504 : (runProg 6 (evenMask 217) (s34504,get4 s34504 0) p34504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h30 h56 h64 h72 h78 h86 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z7419,(R u1 Z3 1)⟩,⟨Z905,(R (R (R Z4714 u56 56) u120 120) u126 126),Z905,Z905⟩,⟨Z1577,(R Z5487 u86 86),Z1577,Z1577⟩,⟨(R u45 Z2333 45),Z6812,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z161,Z3684,(R (R Z7597 u30 30) u95 95),Z161⟩,⟨(R Z1039 u92 92),(R Z4897 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1849,Z5692,Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z6960,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z356,(R Z4002 u72 72),Z356,Z356⟩,⟨(R Z1200 u95 95),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1994,(R (R Z5843 u56 56) u120 120),Z1994,Z1994⟩,⟨(R Z2811 u56 56),(R (R Z7178 u16 16) u92 92),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z592,(R (R (R Z4356 u56 56) u86 86) u120 120),Z592,Z592⟩,⟨(R Z1359 u92 92),(R (R Z5288 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2213 43),(R Z6458 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3163,(R (R Z7311 u16 16) u30 30),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,Z7442,(R u65 Z29 65)⟩,⟨Z960,(R (R Z4754 u72 72) u78 78),Z960,Z960⟩,⟨Z1594,Z5541,Z1594,Z1594⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6863,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3756,(R (R Z7652 u30 30) u95 95),(R Z193 u72 72)⟩,⟨(R Z1093 u86 86),Z4943,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1882,(R Z5723 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R Z6994 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5148 u78 78),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2046,Z6036,Z2046,Z2046⟩,⟨(R u113 Z2924 113),Z7203,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z628 45),Z4484,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5315 u86 86),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u107 Z2237 107),(R Z6588 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3274 64),(R Z7330 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7489,(R u65 Z62 65)⟩,⟨Z991,(R (R (R (R Z4809 u56 56) u72 72) u86 86) u120 120),Z991,Z991⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5604 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2496 49),Z6911,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z249,Z3810,(R Z7702 u30 30),Z249⟩,⟨Z1151,Z4985,Z1151,Z1151⟩,⟨(R u109 Z1931 109),(R (R Z5757 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z7032,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z501,(R Z4160 u78 78),Z501,Z501⟩,⟨Z1302,(R Z5206 u126 126),Z1302,Z1302⟩,⟨Z2076,(R Z6233 u16 16),Z2076,Z2076⟩,⟨(R Z2997 u126 126),Z7242,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4538 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1435 u60 60),Z5385,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2273 107),Z6728,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R Z7535 u30 30),(R u65 Z115 65)⟩,⟨Z1007,(R Z4860 u72 72),Z1007,Z1007⟩,⟨Z1778,Z5657,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z6929 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z310,Z3854,(R (R Z7772 u30 30) u95 95),Z310⟩,⟨Z1167,Z5020,Z1167,Z1167⟩,⟨Z1976,(R (R Z5798 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2754,(R Z7108 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z547 107),Z4224,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1332 u30 30),Z5251,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2170,(R Z6316 u30 30),Z2170,Z2170⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7294 u16 16),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z826 u78 78),Z4628,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1501,(R Z5433 u86 86),Z1501,Z1501⟩,⟨(R u45 Z2312 45),(R Z6773 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3439,(R Z7383 u16 16),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R Z7424 u92 92),(R u1 Z14 1)⟩,⟨Z923,(R (R Z4719 u56 56) u120 120),Z923,Z923⟩,⟨Z1581,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1581,Z1581⟩,⟨(R u45 Z2337 45),Z6824,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z166,Z3707,(R Z7601 u30 30),Z166⟩,⟨Z1044,(R Z4913 u78 78),Z1044,Z1044⟩,⟨Z1856,Z5697,Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6967,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z363,(R Z4020 u72 72),Z363,Z363⟩,⟨Z1206,(R (R Z5091 u78 78) u86 86),Z1206,Z1206⟩,⟨Z2006,(R (R Z5853 u56 56) u120 120),Z2006,Z2006⟩,⟨Z2830,(R Z7184 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z606,(R (R Z4407 u56 56) u120 120),Z606,Z606⟩,⟨Z1364,(R Z5296 u126 126),Z1364,Z1364⟩,⟨(R u43 Z2223 43),(R (R Z6534 u30 30) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3213 64),(R Z7316 u16 16),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R Z7448 u92 92),(R u65 Z34 65)⟩,⟨Z970,(R (R (R (R Z4764 u56 56) u72 72) u78 78) u120 120),Z970,Z970⟩,⟨Z1630,(R (R Z5568 u56 56) u120 120),Z1630,Z1630⟩,⟨(R Z2457 u16 16),Z6872,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R Z7656 u30 30),(R u1 Z206 1)⟩,⟨Z1099,Z4951,Z1099,Z1099⟩,⟨Z1886,(R Z5736 u126 126),Z1886,Z1886⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7002 u30 30),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z455,Z4100,Z455,Z455⟩,⟨Z1260,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1260,Z1260⟩,⟨Z2050,Z6052,Z2050,Z2050⟩,⟨Z2942,(R Z7218 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4498 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1412 u95 95),Z5331,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2241 107),Z6660,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3319,(R Z7336 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3608,(R Z7504 u95 95),(R u65 Z66 65)⟩,⟨Z995,(R (R (R Z4834 u56 56) u72 72) u120 120),Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5630 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6917 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3818,(R (R (R Z7733 u30 30) u92 92) u95 95),Z263⟩,⟨Z1155,Z4996,Z1155,Z1155⟩,⟨Z1955,Z5769,Z1955,Z1955⟩,⟨(R u49 Z2700 49),(R Z7054 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4172 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1307,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1307,Z1307⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z6242 u16 16),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u43 Z3018 43),(R (R Z7249 u92 92) u95 95),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z752,Z4552,Z752,Z752⟩,⟨(R Z1439 u60 60),Z5403,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2277 107),(R Z6748 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3394,(R (R Z7358 u16 16) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,(R Z7568 u92 92),(R u65 Z125 65)⟩,⟨Z1018,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1018,Z1018⟩,⟨Z1782,Z5662,Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z6935,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z342,Z3873,(R Z7779 u30 30),Z342⟩,⟨Z1178,(R (R Z5032 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1982,(R Z5809 u126 126),Z1982,Z1982⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z7137 u30 30) u95 95),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4238 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1340,Z5257,Z1340,Z1340⟩,⟨Z2178,(R Z6366 u30 30),Z2178,Z2178⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R Z7298 u16 16) u30 30),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4660 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1516 u95 95),(R Z5443 u86 86),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u109 Z2316 109),Z6779,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3455,(R Z7393 u16 16),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,Z7429,(R u65 Z21 65)⟩,⟨(R Z931 u86 86),(R Z4734 u72 72),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1585,Z5521,Z1585,Z1585⟩,⟨(R u109 Z2357 109),(R Z6842 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z177,Z3713,(R Z7633 u92 92),Z177⟩,⟨Z1064,Z4931,Z1064,Z1064⟩,⟨Z1867,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R Z6973 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4042 u72 72) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1215,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1215,Z1215⟩,⟨Z2020,(R (R Z5865 u56 56) u120 120),Z2020,Z2020⟩,⟨(R Z2835 u120 120),Z7191,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4454 u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1378,(R (R Z5303 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u107 Z2227 107),(R (R Z6570 u30 30) u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3248,(R (R Z7322 u16 16) u92 92),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R Z7454 u30 30),(R u1 Z38 1)⟩,⟨Z982,(R Z4783 u72 72),Z982,Z982⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5577 u56 56) u120 120),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2483,Z6897,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R (R Z7688 u30 30) u92 92),(R u65 Z226 65)⟩,⟨Z1107,(R (R (R Z4962 u56 56) u86 86) u120 120),Z1107,Z1107⟩,⟨Z1890,(R (R Z5743 u56 56) u120 120),Z1890,Z1890⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7006 u30 30),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z471,(R Z4114 u126 126),Z471,Z471⟩,⟨Z1278,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1278,Z1278⟩,⟨Z2056,Z6124,Z2056,Z2056⟩,⟨(R Z2968 u60 60),Z7227,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4508 u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1418,Z5352,Z1418,Z1418⟩,⟨(R u43 Z2246 43),(R Z6715 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3324,(R Z7341 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R Z7513 u30 30),(R u65 Z70 65)⟩,⟨Z999,(R (R (R Z4845 u56 56) u72 72) u120 120),Z999,Z999⟩,⟨Z1754,(R Z5641 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R Z6921 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3825,(R (R Z7738 u30 30) u92 92),(R (R Z296 u72 72) u86 86)⟩,⟨Z1159,Z5006,Z1159,Z1159⟩,⟨Z1965,(R (R Z5775 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R (R Z7060 u16 16) u95 95),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4184 u78 78) u126 126),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1315,(R (R Z5231 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6259 u16 16) u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7257 u30 30) u95 95),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z775 u95 95),Z4572,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R Z1488 u30 30),(R Z5410 u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2300 45),Z6758,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3412,(R (R Z7364 u16 16) u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,Z7576,(R u65 Z130 65)⟩,⟨Z1025,(R (R Z4881 u72 72) u126 126),Z1025,Z1025⟩,⟨(R u107 Z1815 107),Z5671,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z6940,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z346,Z3878,(R Z7785 u30 30),Z346⟩,⟨Z1186,Z5042,Z1186,Z1186⟩,⟨Z1986,Z5822,Z1986,Z1986⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z7141 u30 30),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z573,Z4252,Z573,Z573⟩,⟨Z1350,(R (R Z5264 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2200,(R Z6412 u92 92),Z2200,Z2200⟩,⟨(R u45 Z3115 45),(R Z7302 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4680 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (R Z5450 u56 56) u86 86) u120 120),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u109 Z2323 109),Z6788,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,(R Z7402 u30 30),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R Z7435 u30 30),(R u65 Z25 65)⟩,⟨Z941,(R Z4743 u72 72),Z941,Z941⟩,⟨Z1589,Z5531,Z1589,Z1589⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6851 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3721,(R Z7646 u92 92),(R Z188 u72 72)⟩,⟨Z1083,Z4936,Z1083,Z1083⟩,⟨Z1876,(R (R Z5713 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2604 113),Z6985,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4058,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1224 u56 56),(R Z5140 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2035,(R Z5994 u30 30),Z2035,Z2035⟩,⟨Z2839,Z7196,Z2839,Z2839⟩⟩,⟨⟨Z618,Z4470,Z618,Z618⟩,⟨Z1385,(R (R Z5309 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u107 Z2232 107),(R Z6584 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3262 u95 95) u128 128),(R Z7326 u16 16),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3583,(R Z7458 u30 30),(R u1 Z42 1)⟩,⟨Z986,(R (R Z4797 u72 72) u126 126),Z986,Z986⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(R Z5586 u126 126),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R u49 Z2490 49),Z6906,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R Z7695 u92 92),(R u65 Z233 65)⟩,⟨(R Z1121 u30 30),(R (R Z4975 u56 56) u120 120),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1913,(R (R Z5749 u56 56) u120 120),Z1913,Z1913⟩,⟨(R u124 Z2669 124),(R Z7012 u95 95),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z483,(R Z4142 u78 78),Z483,Z483⟩,⟨Z1284,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1284,Z1284⟩,⟨Z2064,(R Z6140 u95 95),Z2064,Z2064⟩,⟨(R u124 Z2976 124),Z7235,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z696 u30 30),Z4524,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1425,(R (R Z5369 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u107 Z2269 107),(R Z6722 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,(R Z7347 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R (R Z7531 u30 30) u95 95),(R u1 Z91 1)⟩,⟨Z1003,(R Z4851 u72 72),Z1003,Z1003⟩,⟨Z1771,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2516 113),(R Z6925 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3845,(R Z7755 u92 92),Z300⟩,⟨Z1163,Z5015,Z1163,Z1163⟩,⟨Z1969,(R (R (R Z5784 u56 56) u120 120) u126 126),Z1969,Z1969⟩,⟨(R u113 Z2725 113),Z7079,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4206,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1322,Z5246,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6300,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7268 u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z813,(R Z4584 u126 126),Z813,Z813⟩,⟨Z1497,(R Z5419 u86 86),Z1497,Z1497⟩,⟨(R u45 Z2308 45),(R Z6767 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3432,(R (R Z7368 u16 16) u30 30),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z152,Z3675,Z7586,Z152⟩,⟨Z1034,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1034,Z1034⟩,⟨(R u107 Z1828 107),(R Z5685 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),Z6952,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3885,(R Z7792 u30 30),(R Z350 u72 72)⟩,⟨(R Z1195 u95 95),(R Z5049 u126 126),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1990,(R (R (R Z5833 u56 56) u120 120) u126 126),Z1990,Z1990⟩,⟨Z2807,(R Z7174 u16 16),Z2807,Z2807⟩⟩,⟨⟨(R Z588 u16 16),(R Z4308 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1354 u92 92),(R (R Z5273 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2204,Z6432,Z2204,Z2204⟩,⟨(R u109 Z3147 109),(R Z7307 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z894,(R (R Z4696 u56 56) u120 120),Z894,Z894⟩,⟨Z1573,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1573,Z1573⟩,⟨Z2329,Z6800,Z2329,Z2329⟩,⟨Z3467,Z7412,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7420,(R u1 Z5 1)⟩,⟨Z906,(R (R (R Z4716 u56 56) u120 120) u126 126),Z906,Z906⟩,⟨Z1578,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1578,Z1578⟩,⟨(R u45 Z2334 45),(R Z6820 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z162,Z3688,(R Z7598 u30 30),Z162⟩,⟨(R Z1040 u92 92),(R (R (R (R Z4899 u56 56) u72 72) u120 120) u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1850,Z5693,Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z6961 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z357,(R Z4008 u72 72),Z357,Z357⟩,⟨Z1201,(R (R Z5071 u78 78) u126 126),Z1201,Z1201⟩,⟨Z1995,Z5846,Z1995,Z1995⟩,⟨(R Z2812 u56 56),(R (R Z7179 u16 16) u30 30),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z593,Z4374,Z593,Z593⟩,⟨Z1360,(R Z5290 u126 126),Z1360,Z1360⟩,⟨(R u43 Z2214 43),(R Z6460 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3169 64),(R (R Z7312 u16 16) u95 95),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,(R (R Z7444 u30 30) u92 92),(R u65 Z30 65)⟩,⟨Z962,(R (R Z4757 u72 72) u78 78),Z962,Z962⟩,⟨Z1596,Z5546,Z1596,Z1596⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6869,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z194,Z3758,(R Z7653 u30 30),Z194⟩,⟨Z1094,Z4947,Z1094,Z1094⟩,⟨Z1883,(R (R Z5728 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R Z6995 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R Z5152 u78 78),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2047,(R Z6037 u16 16),Z2047,Z2047⟩,⟨(R u113 Z2928 113),(R Z7206 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4494,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z5317 u86 86),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u107 Z2238 107),(R Z6590 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3280 64),(R Z7332 u16 16),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R Z7492 u30 30),(R u65 Z63 65)⟩,⟨Z992,(R (R Z4812 u72 72) u86 86),Z992,Z992⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5613 u56 56) u120 120),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),Z6913,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z258,Z3811,(R Z7703 u30 30),Z258⟩,⟨Z1152,(R (R Z4987 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1939,(R (R Z5764 u56 56) u120 120),Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z7037 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z505,(R Z4166 u78 78),Z505,Z505⟩,⟨Z1304,(R Z5208 u86 86),Z1304,Z1304⟩,⟨Z2077,(R Z6234 u16 16),Z2077,Z2077⟩,⟨Z2999,Z7244,Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4540 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1436 u60 60),(R (R Z5386 u56 56) u120 120),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6732 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3359,(R (R (R Z7354 u16 16) u92 92) u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R Z7536 u30 30),(R u65 Z116 65)⟩,⟨Z1008,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1008,Z1008⟩,⟨Z1779,Z5658,Z1779,Z1779⟩,⟨Z2522,(R Z6930 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z320,Z3861,(R (R Z7773 u30 30) u95 95),Z320⟩,⟨Z1168,Z5024,Z1168,Z1168⟩,⟨Z1979,(R (R Z5803 u56 56) u120 120),Z1979,Z1979⟩,⟨(R Z2755 u56 56),(R Z7109 u30 30),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4232,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1333 u30 30),Z5252,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2175,Z6334,Z2175,Z2175⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7295 u16 16),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4634 u56 56) u120 120),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1513 u95 95),(R Z5435 u86 86),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u109 Z2313 109),(R Z6774 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,(R Z7386 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7425 u30 30),(R u1 Z18 1)⟩,⟨Z924,(R (R Z4720 u56 56) u120 120),Z924,Z924⟩,⟨Z1582,(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126),Z1582,Z1582⟩,⟨(R u45 Z2338 45),Z6825,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z167,Z3708,(R Z7602 u30 30),Z167⟩,⟨Z1045,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1045,Z1045⟩,⟨Z1859,(R (R Z5698 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6969,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z365,(R Z4030 u72 72),Z365,Z365⟩,⟨Z1207,(R (R Z5097 u78 78) u86 86),Z1207,Z1207⟩,⟨Z2012,(R (R (R Z5858 u56 56) u120 120) u126 126),Z2012,Z2012⟩,⟨Z2831,(R Z7186 u16 16),Z2831,Z2831⟩⟩,⟨⟨Z609,(R (R Z4408 u56 56) u120 120),Z609,Z609⟩,⟨Z1365,Z5297,Z1365,Z1365⟩,⟨(R u43 Z2224 43),(R (R Z6536 u30 30) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3215 64),(R Z7318 u16 16),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7449 u92 92),Z35⟩,⟨Z971,(R Z4775 u72 72),Z971,Z971⟩,⟨(R u64 Z1632 64),Z5572,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2476,Z6881,Z2476,Z2476⟩⟩,⟨⟨(R u1 Z207 1),Z3763,(R Z7657 u30 30),(R u1 Z207 1)⟩,⟨Z1101,(R Z4958 u86 86),Z1101,Z1101⟩,⟨Z1887,Z5737,Z1887,Z1887⟩,⟨(R Z2651 u56 56),(R Z7003 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,⟨Z1270,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1270,Z1270⟩,⟨Z2051,(R Z6108 u16 16),Z2051,Z2051⟩,⟨Z2946,(R Z7219 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4499 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1414,Z5347,Z1414,Z1414⟩,⟨Z2242,Z6692,Z2242,Z2242⟩,⟨Z3320,(R Z7337 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3610,Z7506,(R u65 Z67 65)⟩,⟨Z996,(R (R Z4836 u72 72) u126 126),Z996,Z996⟩,⟨Z1731,Z5631,Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z6918 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3820,(R (R Z7735 u30 30) u92 92),Z267⟩,⟨Z1156,Z4997,Z1156,Z1156⟩,⟨Z1956,(R (R Z5770 u56 56) u120 120),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R Z7055 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1309,(R Z5221 u86 86),Z1309,Z1309⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6244 u16 16),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7251 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z772,Z4566,Z772,Z772⟩,⟨Z1466,(R (R Z5404 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6752,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3395,(R (R Z7360 u16 16) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R Z7569 u30 30),(R u65 Z126 65)⟩,⟨Z1019,(R (R Z4874 u72 72) u126 126),Z1019,Z1019⟩,⟨Z1784,Z5667,Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z6936 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3874,(R Z7782 u30 30),Z343⟩,⟨Z1180,(R Z5034 u126 126),Z1180,Z1180⟩,⟨Z1983,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1983,Z1983⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7138 u30 30),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4240 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨Z2180,(R Z6368 u30 30),Z2180,Z2180⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R Z7299 u16 16) u95 95),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4666 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1518 u95 95),(R Z5444 u86 86),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2317 109),Z6781,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,(R Z7395 u16 16),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,Z7430,(R u65 Z22 65)⟩,⟨(R Z932 u86 86),(R Z4737 u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1586,Z5527,Z1586,Z1586⟩,⟨(R u109 Z2360 109),(R (R Z6848 u30 30) u95 95),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z181,Z3715,Z7639,Z181⟩,⟨Z1065,Z4932,Z1065,Z1065⟩,⟨Z1869,(R (R Z5704 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R Z6974 u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4052 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1218,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1218,Z1218⟩,⟨Z2021,(R Z5868 u126 126),Z2021,Z2021⟩,⟨(R Z2836 u120 120),(R Z7192 u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4456 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1381,(R Z5305 u126 126),Z1381,Z1381⟩,⟨(R u107 Z2228 107),(R (R Z6572 u30 30) u95 95),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3258 u128 128),(R (R Z7323 u16 16) u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z7455 u30 30),(R u1 Z39 1)⟩,⟨Z983,(R Z4785 u72 72),Z983,Z983⟩,⟨Z1665,(R Z5579 u126 126),Z1665,Z1665⟩,⟨(R Z2484 u128 128),(R Z6901 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R (R Z7689 u92 92) u95 95),(R u65 Z227 65)⟩,⟨Z1108,Z4969,Z1108,Z1108⟩,⟨(R u45 Z1892 45),(R Z5745 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),(R Z7007 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z472,(R Z4116 u126 126),Z472,Z472⟩,⟨Z1279,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1279,Z1279⟩,⟨Z2058,(R Z6132 u92 92),Z2058,Z2058⟩,⟨(R Z2970 u60 60),(R Z7228 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4512,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1419,(R (R Z5359 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u43 Z2247 43),Z6716,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3325,(R (R Z7343 u16 16) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R (R Z7522 u30 30) u92 92),(R u65 Z71 65)⟩,⟨Z1000,(R (R Z4847 u72 72) u126 126),Z1000,Z1000⟩,⟨Z1755,Z5642,Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3830,(R (R Z7739 u30 30) u92 92),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1160,Z5007,Z1160,Z1160⟩,⟨Z1966,(R Z5777 u126 126),Z1966,Z1966⟩,⟨(R u113 Z2718 113),(R Z7066 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4188 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1316,(R Z5233 u126 126),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6260 u16 16) u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3037 107),(R Z7261 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z4574 u56 56) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R Z1489 u30 30),(R (R (R Z5413 u56 56) u120 120) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2301 45),(R Z6764 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3417,(R (R Z7365 u16 16) u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3671,(R Z7578 u92 92),Z141⟩,⟨Z1027,(R Z4882 u72 72),Z1027,Z1027⟩,⟨(R u107 Z1818 107),(R (R Z5676 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z6942,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3879,(R Z7787 u30 30),(R Z347 u72 72)⟩,⟨Z1187,(R (R Z5043 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1987,(R (R Z5824 u56 56) u120 120),Z1987,Z1987⟩,⟨Z2787,(R Z7142 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z579,(R (R Z4298 u56 56) u120 120),Z579,Z579⟩,⟨Z1351,(R Z5266 u126 126),Z1351,Z1351⟩,⟨Z2201,(R Z6416 u30 30),Z2201,Z2201⟩,⟨(R u45 Z3121 45),(R Z7303 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4686 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u126 126),(R Z5456 u86 86),(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2325 109),Z6789,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,Z7405,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R Z7436 u95 95),(R u65 Z26 65)⟩,⟨Z957,(R (R (R Z4747 u56 56) u72 72) u120 120),Z957,Z957⟩,⟨Z1590,Z5536,Z1590,Z1590⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6852 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3733,(R Z7647 u92 92),(R Z189 u72 72)⟩,⟨(R Z1089 u86 86),(R Z4937 u86 86),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1878,(R Z5715 u126 126),Z1878,Z1878⟩,⟨(R u113 Z2605 113),Z6988,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,⟨Z1232,(R Z5142 u78 78),Z1232,Z1232⟩,⟨Z2041,(R Z5996 u30 30),Z2041,Z2041⟩,⟨Z2893,Z7198,Z2893,Z2893⟩⟩,⟨⟨(R u45 Z622 45),Z4472,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1400,(R Z5312 u126 126),Z1400,Z1400⟩,⟨(R u107 Z2233 107),(R Z6585 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3263 u95 95),(R Z7327 u16 16),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,(R Z7459 u30 30),(R u1 Z43 1)⟩,⟨Z988,(R Z4798 u72 72),Z988,Z988⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),Z5589,(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u49 Z2492 49),(R Z6907 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3797,(R (R Z7697 u30 30) u95 95),(R u65 Z237 65)⟩,⟨Z1148,(R Z4977 u126 126),Z1148,Z1148⟩,⟨(R u109 Z1918 109),(R Z5752 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2674 124),Z7018,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z489,(R Z4144 u78 78),Z489,Z489⟩,⟨Z1292,(R Z5193 u86 86),Z1292,Z1292⟩,⟨Z2067,Z6156,Z2067,Z2067⟩,⟨(R u124 Z2986 124),(R Z7238 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4532,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1427,(R Z5371 u126 126),Z1427,Z1427⟩,⟨(R u107 Z2270 107),(R Z6723 u95 95),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3339,(R Z7348 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R Z7532 u30 30),(R u1 Z92 1)⟩,⟨Z1004,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1004,Z1004⟩,⟨Z1772,(R (R Z5649 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R Z6926 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z307,Z3847,(R (R Z7769 u30 30) u95 95),Z307⟩,⟨Z1164,Z5016,Z1164,Z1164⟩,⟨Z1972,(R (R Z5785 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z7083,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4210,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1323,Z5247,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6302,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7270 u95 95),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z822,Z4592,Z822,Z822⟩,⟨Z1498,(R Z5421 u86 86),Z1498,Z1498⟩,⟨(R u45 Z2309 45),(R Z6768 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3433,(R (R Z7373 u16 16) u95 95),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3677,(R (R Z7588 u30 30) u92 92),Z158⟩,⟨(R Z1036 u92 92),(R (R Z4892 u72 72) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1833,Z5686,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6953,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z351 u72 72),(R Z3976 u72 72),(R Z7804 u95 95),(R Z351 u72 72)⟩,⟨(R Z1196 u95 95),(R (R (R Z5052 u56 56) u120 120) u126 126),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1991,(R (R Z5834 u56 56) u120 120),Z1991,Z1991⟩,⟨(R Z2808 u56 56),(R Z7175 u16 16),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z589,(R Z4328 u86 86),Z589,Z589⟩,⟨(R Z1355 u92 92),(R Z5275 u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2205,Z6440,Z2205,Z2205⟩,⟨(R u109 Z3150 109),(R Z7308 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z895,(R Z4702 u126 126),Z895,Z895⟩,⟨Z1574,(R Z5472 u86 86),Z1574,Z1574⟩,⟨(R u45 Z2330 45),Z6801,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3488,(R Z7413 u92 92),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7421,(R u1 Z8 1)⟩,⟨Z907,(R (R Z4717 u56 56) u120 120),Z907,Z907⟩,⟨Z1579,(R Z5494 u86 86),Z1579,Z1579⟩,⟨(R u45 Z2335 45),(R Z6821 u95 95),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z164,Z3691,(R Z7599 u30 30),Z164⟩,⟨(R Z1041 u92 92),(R (R (R Z4900 u56 56) u72 72) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1852,(R (R Z5694 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u113 Z2555 113),(R Z6962 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z359,(R Z4012 u72 72),Z359,Z359⟩,⟨Z1202,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1202,Z1202⟩,⟨Z1996,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1996,Z1996⟩,⟨Z2827,(R Z7182 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z596,Z4402,Z596,Z596⟩,⟨Z1361,Z5291,Z1361,Z1361⟩,⟨(R u43 Z2216 43),Z6484,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3183 u30 30),(R Z7314 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R (R Z7445 u92 92) u95 95),(R u65 Z31 65)⟩,⟨Z967,(R (R Z4758 u72 72) u78 78),Z967,Z967⟩,⟨Z1597,(R (R Z5547 u56 56) u120 120),Z1597,Z1597⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6870,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R Z7654 u30 30),(R u1 Z195 1)⟩,⟨Z1096,(R (R Z4948 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1884,(R Z5730 u126 126),Z1884,Z1884⟩,⟨Z2628,(R Z6997 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z4090,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1254,Z1254⟩,⟨Z2048,Z6042,Z2048,Z2048⟩,⟨(R u113 Z2934 113),Z7216,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4496,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1410 u92 92),(R Z5321 u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2239 107),(R Z6592 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3317,(R (R Z7333 u16 16) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R Z7502 u92 92),(R u65 Z64 65)⟩,⟨Z993,(R Z4817 u72 72),Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5621 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z6914,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3813,(R Z7708 u95 95),Z261⟩,⟨Z1153,(R Z4989 u126 126),Z1153,Z1153⟩,⟨Z1943,(R Z5766 u126 126),Z1943,Z1943⟩,⟨(R u49 Z2693 49),(R Z7044 u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4168 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1305,(R Z5214 u86 86),Z1305,Z1305⟩,⟨Z2080,(R Z6235 u16 16),Z2080,Z2080⟩,⟨(R u43 Z3011 43),Z7246,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4546 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1437 u60 60),(R (R Z5393 u56 56) u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2275 107),(R Z6739 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3392,(R (R Z7356 u16 16) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R Z7542 u95 95),(R u65 Z117 65)⟩,⟨Z1009,(R (R Z4866 u72 72) u126 126),Z1009,Z1009⟩,⟨Z1780,(R (R Z5659 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6933,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z340,Z3866,(R Z7777 u30 30),Z340⟩,⟨Z1175,(R (R Z5025 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1980,(R Z5805 u126 126),Z1980,Z1980⟩,⟨(R Z2757 u56 56),(R Z7119 u30 30),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4234,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1338,(R (R Z5254 u56 56) u120 120),Z1338,Z1338⟩,⟨Z2176,Z6336,Z2176,Z2176⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z7296 u16 16),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4636 u56 56) u120 120),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1514 u95 95),(R Z5437 u86 86),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u109 Z2314 109),(R Z6775 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R Z7388 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z7426 u95 95),(R u65 Z19 65)⟩,⟨Z929,(R Z4732 u126 126),Z929,Z929⟩,⟨Z1583,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1583,Z1583⟩,⟨(R u45 Z2339 45),Z6833,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z175,Z3710,(R Z7608 u95 95),Z175⟩,⟨Z1050,(R (R Z4919 u78 78) u126 126),Z1050,Z1050⟩,⟨Z1862,(R Z5700 u126 126),Z1862,Z1862⟩,⟨Z2575,Z6971,Z2575,Z2575⟩⟩,⟨⟨Z366,(R (R (R Z4034 u56 56) u72 72) u120 120),Z366,Z366⟩,⟨Z1209,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z1209,Z1209⟩,⟨Z2017,(R (R Z5859 u56 56) u120 120),Z2017,Z2017⟩,⟨Z2833,Z7189,Z2833,Z2833⟩⟩,⟨⟨(R Z612 u92 92),(R Z4414 u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1367,Z5298,Z1367,Z1367⟩,⟨(R u43 Z2225 43),(R Z6556 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3220 64),(R Z7320 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R Z7451 u92 92),(R u1 Z36 1)⟩,⟨Z979,(R Z4776 u72 72),Z979,Z979⟩,⟨(R u64 Z1634 64),(R (R Z5573 u56 56) u120 120),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2479,(R Z6885 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R Z7658 u30 30),(R u65 Z221 65)⟩,⟨Z1102,(R Z4960 u86 86),Z1102,Z1102⟩,⟨Z1888,Z5738,Z1888,Z1888⟩,⟨(R Z2652 u60 60),(R Z7004 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z463,(R (R Z4106 u56 56) u120 120),Z463,Z463⟩,⟨Z1275,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1275,Z1275⟩,⟨Z2053,Z6116,Z2053,Z2053⟩,⟨Z2956,Z7223,Z2956,Z2956⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4500 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1415,(R Z5350 u126 126),Z1415,Z1415⟩,⟨(R u43 Z2243 43),Z6713,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3321,(R Z7338 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7507,(R u65 Z68 65)⟩,⟨Z997,(R Z4839 u72 72),Z997,Z997⟩,⟨Z1742,(R (R Z5634 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R Z6919 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3821,(R (R Z7736 u30 30) u92 92),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1157,(R (R Z4998 u56 56) u120 120),Z1157,Z1157⟩,⟨Z1959,(R Z5772 u126 126),Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R Z7056 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1310,Z5223,Z1310,Z1310⟩,⟨(R (R Z2100 u72 72) u120 120),(R (R Z6256 u16 16) u92 92),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7253 u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z773 u95 95),Z4568,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1477,Z5407,Z1477,Z1477⟩,⟨(R u45 Z2298 45),(R Z6754 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3399,(R (R (R Z7362 u16 16) u30 30) u95 95),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R Z7570 u95 95),(R u65 Z127 65)⟩,⟨Z1021,(R Z4875 u72 72),Z1021,Z1021⟩,⟨(R u43 Z1789 43),(R (R Z5668 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z6937 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z344,Z3875,(R Z7783 u30 30),Z344⟩,⟨Z1181,Z5035,Z1181,Z1181⟩,⟨Z1984,(R (R Z5813 u56 56) u120 120),Z1984,Z1984⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z7139 u30 30),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z559,(R Z4246 u126 126),Z559,Z559⟩,⟨Z1342,Z5260,Z1342,Z1342⟩,⟨Z2197,Z6392,Z2197,Z2197⟩,⟨Z3105,(R Z7300 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4677 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1546,(R Z5448 u86 86),Z1546,Z1546⟩,⟨(R u109 Z2320 109),(R Z6784 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,Z7399,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,Z7432,(R u65 Z23 65)⟩,⟨Z933,(R Z4740 u72 72),Z933,Z933⟩,⟨Z1587,(R (R Z5528 u56 56) u120 120),Z1587,Z1587⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6849 u30 30),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z183,Z3716,Z7641,Z183⟩,⟨Z1067,(R (R Z4933 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1873,Z5708,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z6978,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4054,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1222,(R Z5133 u78 78),Z1222,Z1222⟩,⟨Z2029,(R (R (R Z5871 u56 56) u120 120) u126 126),Z2029,Z2029⟩,⟨(R Z2837 u120 120),(R Z7193 u30 30),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4464 u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1382,Z5306,Z1382,Z1382⟩,⟨(R u107 Z2229 107),(R Z6578 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7324 u16 16) u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R Z7456 u30 30),(R u1 Z40 1)⟩,⟨Z984,(R Z4794 u72 72),Z984,Z984⟩,⟨(R (R Z1672 u92 92) u95 95),(R (R (R Z5582 u56 56) u120 120) u126 126),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,⟨(R Z2485 u128 128),Z6902,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z231 65),Z3793,(R Z7691 u92 92),(R u65 Z231 65)⟩,⟨Z1111,Z4970,Z1111,Z1111⟩,⟨(R u45 Z1904 45),Z5746,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2663 124),(R Z7009 u95 95),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z475,(R Z4122 u78 78),Z475,Z475⟩,⟨Z1281,(R (R Z5185 u78 78) u126 126),Z1281,Z1281⟩,⟨Z2060,(R Z6134 u30 30),Z2060,Z2060⟩,⟨Z2971,(R Z7229 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4516,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1421,(R Z5361 u126 126),Z1421,Z1421⟩,⟨(R u43 Z2249 43),Z6719,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3326,(R (R Z7344 u16 16) u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R Z7525 u92 92),(R u1 Z89 1)⟩,⟨Z1001,(R Z4848 u72 72),Z1001,Z1001⟩,⟨Z1756,(R (R Z5643 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3842,(R (R Z7744 u92 92) u95 95),(R (R Z298 u78 78) u86 86)⟩,⟨Z1161,(R (R Z5008 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1967,(R (R Z5779 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2719 113),Z7070,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4196 u86 86),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1317,Z5239,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6264 u16 16) u95 95),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3041 107),(R Z7262 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z809,(R (R Z4576 u56 56) u120 120),Z809,Z809⟩,⟨(R Z1490 u30 30),(R (R Z5414 u56 56) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2305 45),(R Z6765 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3418,(R (R Z7366 u16 16) u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3672,(R Z7579 u30 30),Z146⟩,⟨Z1028,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1028,Z1028⟩,⟨(R u107 Z1819 107),(R Z5678 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),Z6944,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3880,(R Z7788 u30 30),(R Z348 u72 72)⟩,⟨Z1190,(R Z5045 u126 126),Z1190,Z1190⟩,⟨Z1988,(R (R Z5828 u56 56) u120 120),Z1988,Z1988⟩,⟨Z2801,(R Z7149 u95 95),Z2801,Z2801⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4300 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1352,Z5267,Z1352,Z1352⟩,⟨Z2202,(R Z6420 u95 95),Z2202,Z2202⟩,⟨(R u109 Z3143 109),(R Z7304 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4688 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R Z5458 u86 86),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2327 109),Z6794,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3464,Z7406,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,Z7438,(R u65 Z27 65)⟩,⟨Z958,(R (R Z4749 u72 72) u126 126),Z958,Z958⟩,⟨Z1591,(R (R Z5538 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6853 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3735,(R Z7648 u92 92),(R Z190 u72 72)⟩,⟨(R Z1090 u86 86),Z4938,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1879,Z5716,Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4080,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z5144 u56 56) u78 78) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z2043,Z6006,Z2043,Z2043⟩,⟨(R u49 Z2902 49),Z7199,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z625 45),Z4474,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1401,(R Z5313 u86 86),Z1401,Z1401⟩,⟨(R u107 Z2235 107),(R Z6586 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3267 64),(R Z7328 u16 16),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3587,(R Z7464 u95 95),(R u1 Z44 1)⟩,⟨Z989,(R (R Z4800 u72 72) u86 86),Z989,Z989⟩,⟨(R (R Z1677 u92 92) u128 128),Z5590,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2493 49),(R Z6908 u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R Z7700 u30 30),(R u65 Z239 65)⟩,⟨Z1149,Z4982,Z1149,Z1149⟩,⟨(R u109 Z1924 109),Z5755,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u120 120),Z7023,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z495,(R Z4148 u78 78),Z495,Z495⟩,⟨Z1293,Z5196,Z1293,Z1293⟩,⟨(R Z2070 u56 56),Z6160,(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R u124 Z2987 124),(R Z7239 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z724,Z4534,Z724,Z724⟩,⟨Z1430,(R (R Z5378 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6725,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3345,(R Z7349 u16 16),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R Z7533 u30 30),(R u1 Z100 1)⟩,⟨Z1005,(R (R Z4857 u72 72) u126 126),Z1005,Z1005⟩,⟨Z1774,(R Z5652 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R Z6927 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3848,(R (R Z7770 u30 30) u95 95),Z308⟩,⟨Z1165,(R (R Z5017 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1973,(R (R Z5792 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2734,(R Z7086 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z542 107),Z4212,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1327,Z5248,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6304,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3080 124),Z7288,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4608 u56 56) u120 120),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1499,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1499,Z1499⟩,⟨(R u45 Z2310 45),(R (R Z6769 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3434,(R (R Z7375 u16 16) u95 95),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3680,(R Z7593 u92 92),Z159⟩,⟨(R Z1037 u92 92),(R (R (R Z4894 u56 56) u72 72) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1837,(R (R Z5689 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z6955,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z352,(R (R Z3980 u72 72) u78 78),Z7837,Z352⟩,⟨(R Z1198 u95 95),(R (R Z5053 u56 56) u120 120),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z1992,(R Z5837 u126 126),Z1992,Z1992⟩,⟨(R Z2809 u56 56),(R Z7176 u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4340 u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1356 u92 92),Z5276,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2206,Z6452,Z2206,Z2206⟩,⟨(R u109 Z3151 109),(R Z7309 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z898,(R Z4704 u126 126),Z898,Z898⟩,⟨Z1575,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z6806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R Z7414 u30 30),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7423,(R u1 Z9 1)⟩,⟨Z908,(R (R Z4718 u56 56) u120 120),Z908,Z908⟩,⟨Z1580,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1580,Z1580⟩,⟨(R u45 Z2336 45),Z6823,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z165,Z3694,(R Z7600 u30 30),Z165⟩,⟨Z1042,(R (R Z4903 u72 72) u126 126),Z1042,Z1042⟩,⟨Z1853,(R Z5696 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z6963 u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,(R Z4016 u72 72),Z360,Z360⟩,⟨Z1204,(R (R Z5086 u78 78) u126 126),Z1204,Z1204⟩,⟨Z2002,(R (R Z5849 u56 56) u120 120),Z2002,Z2002⟩,⟨Z2828,(R Z7183 u16 16),Z2828,Z2828⟩⟩,⟨⟨Z602,(R (R Z4406 u56 56) u120 120),Z602,Z602⟩,⟨Z1362,(R (R Z5294 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u43 Z2218 43),Z6520,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3211,(R Z7315 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R Z7447 u92 92),(R u65 Z32 65)⟩,⟨Z969,(R (R Z4761 u72 72) u78 78),Z969,Z969⟩,⟨Z1625,(R Z5564 u126 126),Z1625,Z1625⟩,⟨Z2435,Z6871,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R Z7655 u30 30),(R u1 Z200 1)⟩,⟨Z1098,(R Z4950 u126 126),Z1098,Z1098⟩,⟨Z1885,Z5731,Z1885,Z1885⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7001 u30 30) u95 95),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4092,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1255,(R (R Z5155 u78 78) u126 126),Z1255,Z1255⟩,⟨Z2049,Z6044,Z2049,Z2049⟩,⟨(R u113 Z2937 113),(R Z7217 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4497 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (R Z5323 u56 56) u86 86) u120 120),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u107 Z2240 107),(R Z6620 u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3318,(R (R Z7334 u16 16) u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3606,(R Z7503 u30 30),(R u65 Z65 65)⟩,⟨Z994,(R (R (R Z4822 u56 56) u72 72) u120 120),Z994,Z994⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5628 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6915,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3814,Z7719,Z262⟩,⟨Z1154,Z4994,Z1154,Z1154⟩,⟨Z1949,Z5768,Z1949,Z1949⟩,⟨(R u49 Z2694 49),(R Z7053 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4170 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1306,(R Z5217 u86 86),Z1306,Z1306⟩,⟨Z2086,(R Z6236 u16 16),Z2086,Z2086⟩,⟨(R u43 Z3015 43),(R (R Z7248 u30 30) u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z750,(R Z4548 u126 126),Z750,Z750⟩,⟨(R Z1438 u60 60),(R (R Z5399 u56 56) u120 120),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6742,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3393,(R (R Z7357 u16 16) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,Z7567,(R u65 Z118 65)⟩,⟨Z1016,(R Z4867 u72 72),Z1016,Z1016⟩,⟨Z1781,(R Z5661 u126 126),Z1781,Z1781⟩,⟨(R u49 Z2524 49),Z6934,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z341,Z3868,(R Z7778 u30 30),Z341⟩,⟨Z1177,(R Z5027 u126 126),Z1177,Z1177⟩,⟨Z1981,(R (R Z5807 u56 56) u120 120),Z1981,Z1981⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7128 u30 30) u92 92),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4236,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1339,(R Z5256 u126 126),Z1339,Z1339⟩,⟨Z2177,Z6352,Z2177,Z2177⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7297 u16 16) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4644 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1515 u95 95),(R (R (R Z5439 u56 56) u86 86) u120 120),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u109 Z2315 109),(R Z6777 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3454,(R Z7390 u16 16),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7428,(R u65 Z20 65)⟩,⟨(R Z930 u86 86),(R (R Z4733 u72 72) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1584,(R (R Z5517 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u109 Z2356 109),(R (R Z6839 u30 30) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z176,Z3712,Z7628,Z176⟩,⟨Z1063,Z4929,Z1063,Z1063⟩,⟨Z1863,Z5701,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z6972 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z372,(R (R (R Z4036 u56 56) u72 72) u120 120),Z372,Z372⟩,⟨Z1213,(R Z5108 u78 78),Z1213,Z1213⟩,⟨Z2018,(R (R (R Z5864 u56 56) u120 120) u126 126),Z2018,Z2018⟩,⟨(R Z2834 u120 120),Z7190,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z613,Z4452,Z613,Z613⟩,⟨Z1371,(R (R Z5299 u56 56) u120 120),Z1371,Z1371⟩,⟨(R u107 Z2226 107),(R Z6560 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3237,(R Z7321 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R (R Z7453 u30 30) u95 95),(R u1 Z37 1)⟩,⟨Z980,(R (R (R Z4780 u56 56) u72 72) u120 120),Z980,Z980⟩,⟨(R u64 Z1643 64),(R Z5575 u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2482 u128 128),(R Z6892 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R Z7663 u95 95),(R u65 Z225 65)⟩,⟨Z1105,(R Z4961 u86 86),Z1105,Z1105⟩,⟨Z1889,(R (R Z5739 u56 56) u120 120),Z1889,Z1889⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7005 u30 30),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z466,(R (R Z4108 u56 56) u120 120),Z466,Z466⟩,⟨Z1276,(R Z5178 u78 78),Z1276,Z1276⟩,⟨Z2054,Z6120,Z2054,Z2054⟩,⟨Z2965,Z7225,Z2965,Z2965⟩⟩,⟨⟨(R Z665 u78 78),(R Z4506 u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1416,Z5351,Z1416,Z1416⟩,⟨(R u43 Z2244 43),Z6714,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3322,(R Z7339 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R Z7512 u92 92),(R u65 Z69 65)⟩,⟨Z998,(R Z4840 u72 72),Z998,Z998⟩,⟨Z1752,(R (R Z5639 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2511 113),(R Z6920 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3823,(R (R Z7737 u30 30) u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨Z1158,Z5004,Z1158,Z1158⟩,⟨Z1962,Z5774,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,(R (R Z4182 u78 78) u126 126),Z512,Z512⟩,⟨Z1311,Z5224,Z1311,Z1311⟩,⟨(R (R Z2101 u72 72) u120 120),(R (R Z6257 u16 16) u30 30),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7255 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z774 u95 95),Z4570,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R Z1487 u30 30),(R (R Z5408 u56 56) u120 120),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2299 45),(R Z6755 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3401,(R (R Z7363 u16 16) u30 30),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3660,Z7574,(R u65 Z128 65)⟩,⟨Z1022,(R (R (R Z4879 u56 56) u72 72) u120 120),Z1022,Z1022⟩,⟨Z1807,(R Z5670 u126 126),Z1807,Z1807⟩,⟨(R u49 Z2528 49),(R Z6938 u95 95),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z345,Z3876,(R Z7784 u30 30),Z345⟩,⟨Z1184,(R (R Z5038 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1985,(R (R Z5819 u56 56) u120 120),Z1985,Z1985⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7140 u30 30),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z565,(R Z4248 u126 126),Z565,Z565⟩,⟨Z1343,Z5262,Z1343,Z1343⟩,⟨Z2198,Z6404,Z2198,Z2198⟩,⟨(R u45 Z3108 45),(R Z7301 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4678 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1566 u78 78) u86 86),(R Z5449 u86 86),(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u109 Z2321 109),Z6787,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R Z7401 u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,(R Z7434 u92 92),(R u65 Z24 65)⟩,⟨(R Z934 u86 86),(R Z4742 u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1588,(R Z5530 u126 126),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6850 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z187,Z3719,(R (R Z7643 u30 30) u92 92),Z187⟩,⟨Z1068,(R Z4935 u126 126),Z1068,Z1068⟩,⟨Z1875,Z5712,Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z6980,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4056,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1223 u56 56),(R (R (R Z5134 u56 56) u78 78) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2032,Z5980,Z2032,Z2032⟩,⟨(R Z2838 u120 120),(R Z7194 u95 95),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z617 u92 92),Z4468,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1383,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1383,Z1383⟩,⟨(R u107 Z2230 107),(R Z6582 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7325 u16 16),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3582,(R Z7457 u30 30),(R u1 Z41 1)⟩,⟨Z985,(R (R (R Z4795 u56 56) u72 72) u120 120),Z985,Z985⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R Z5583 u56 56) u120 120),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,⟨(R Z2486 u128 128),Z6905,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z7693 u92 92),(R u65 Z232 65)⟩,⟨Z1114,Z4974,Z1114,Z1114⟩,⟨(R u45 Z1905 45),(R (R (R Z5748 u56 56) u120 120) u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2668 124),(R Z7010 u95 95),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z478,(R Z4124 u78 78),Z478,Z478⟩,⟨Z1283,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z1283,Z1283⟩,⟨Z2062,(R Z6136 u30 30),Z2062,Z2062⟩,⟨(R u124 Z2975 124),Z7234,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4520,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1424,Z5362,Z1424,Z1424⟩,⟨(R u43 Z2251 43),(R Z6721 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3327,(R (R Z7345 u16 16) u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z7526 u92 92),(R u1 Z90 1)⟩,⟨Z1002,(R Z4849 u72 72),Z1002,Z1002⟩,⟨Z1768,(R Z5645 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2515 113),(R (R Z6924 u16 16) u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3843,(R (R Z7746 u92 92) u95 95),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1162,(R Z5010 u126 126),Z1162,Z1162⟩,⟨Z1968,(R Z5781 u126 126),Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R Z7073 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4198,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1321,(R (R Z5243 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7263 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z810,(R Z4582 u126 126),Z810,Z810⟩,⟨(R Z1491 u30 30),(R Z5418 u86 86),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2306 45),(R Z6766 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3420,(R (R Z7367 u16 16) u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z148,Z3674,Z7584,Z148⟩,⟨Z1031,(R Z4888 u72 72),Z1031,Z1031⟩,⟨(R u107 Z1827 107),(R (R Z5683 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R Z6950 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3881,(R Z7791 u30 30),(R Z349 u72 72)⟩,⟨Z1193,(R (R Z5047 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1989,(R Z5830 u126 126),Z1989,Z1989⟩,⟨Z2804,(R Z7173 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z587 u16 16),(R Z4306 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1353,Z5272,Z1353,Z1353⟩,⟨Z2203,Z6428,Z2203,Z2203⟩,⟨(R u109 Z3145 109),(R Z7305 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z883,(R (R Z4694 u56 56) u120 120),Z883,Z883⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z5460 u56 56) u86 86) u120 120),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2328 109),(R Z6797 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,Z7411,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,Z7440,(R u65 Z28 65)⟩,⟨Z959,(R Z4750 u72 72),Z959,Z959⟩,⟨Z1592,(R Z5540 u126 126),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6857 u95 95),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3741,(R Z7650 u92 92),(R Z192 u72 72)⟩,⟨(R Z1091 u86 86),Z4939,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1880,(R (R Z5721 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R (R Z6993 u92 92) u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z429,Z4082,Z429,Z429⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z5146 u78 78) u126 126),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨(R u113 Z2921 113),Z7200,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z627 45),Z4476,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z5314 u86 86),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u107 Z2236 107),(R Z6587 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3268 64),(R Z7329 u16 16),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7484,(R u1 Z45 1)⟩,⟨Z990,(R (R Z4802 u72 72) u86 86),Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5594 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z6910,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z247,Z3800,(R Z7701 u30 30),Z247⟩,⟨Z1150,Z4983,Z1150,Z1150⟩,⟨(R u109 Z1925 109),Z5756,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z7025,Z2681,Z2681⟩⟩,⟨⟨Z500,(R Z4150 u78 78),Z500,Z500⟩,⟨Z1301,(R (R Z5204 u56 56) u120 120),Z1301,Z1301⟩,⟨(R Z2072 u56 56),(R Z6172 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u124 Z2988 124),(R Z7240 u95 95),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4536,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1434,(R Z5380 u126 126),Z1434,Z1434⟩,⟨(R u107 Z2272 107),Z6727,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3351,(R Z7351 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z113,Z3637,(R Z7534 u30 30),Z113⟩,⟨Z1006,(R Z4858 u72 72),Z1006,Z1006⟩,⟨Z1775,Z5653,Z1775,Z1775⟩,⟨(R u113 Z2519 113),(R Z6928 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z309,Z3849,(R (R Z7771 u30 30) u95 95),Z309⟩,⟨Z1166,(R Z5019 u126 126),Z1166,Z1166⟩,⟨Z1975,Z5795,Z1975,Z1975⟩,⟨Z2751,(R Z7098 u30 30),Z2751,Z2751⟩⟩,⟨⟨(R u107 Z545 107),Z4216,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1330 u30 30),Z5250,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2155,(R Z6314 u30 30),Z2155,Z2155⟩,⟨(R u124 Z3092 124),(R Z7293 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4626,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1500,(R Z5431 u86 86),Z1500,Z1500⟩,⟨(R u45 Z2311 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3436,(R Z7379 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z160,Z3683,(R Z7595 u92 92),Z160⟩,⟨Z1038,(R (R Z4896 u72 72) u126 126),Z1038,Z1038⟩,⟨Z1841,(R Z5691 u126 126),Z1841,Z1841⟩,⟨(R u113 Z2552 113),Z6959,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,(R Z3984 u72 72),Z354,Z354⟩,⟨(R Z1199 u95 95),(R Z5056 u126 126),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z1993,(R (R Z5839 u56 56) u120 120),Z1993,Z1993⟩,⟨(R Z2810 u56 56),(R Z7177 u16 16),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4354 u56 56) u86 86) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1357 u92 92),(R (R Z5281 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2212 43),(R Z6456 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3153 u126 126),(R (R Z7310 u16 16) u92 92),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z904,Z4708,Z904,Z904⟩,⟨Z1576,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1576,Z1576⟩,⟨(R u45 Z2332 45),(R Z6809 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3491,(R Z7415 u95 95),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34504 ok34504)
