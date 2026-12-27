import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s15380 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123155906297886) (lf 90117) (lf 90117)) (node (lf 1071961176328683662) (lf 130857722298476) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 974919) (lf 3260675)) (node (node (lf 13624270987) (lf 116562057658446) (lf 13624270987) (lf 13624270987)) (node (lf 35737953443865) (lf 1153055660864077932) (lf 35737953443865) (lf 35737953443865)) (lf 140752589668568) (lf 3514795)) (node (node (lf 101165338640520) (lf 96766150443016) (lf 101165338640520) (lf 101165338640520)) (lf 12953575609) (lf 16040943787) (lf 954870334661230632)) (node (node (lf 57728186064937) (lf 91270471270436) (lf 57728186064937) (lf 57728186064937)) (lf 15906513101) (lf 134706416615636) (lf 927828394321231902))) (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (node (lf 132504104607889) (lf 9002812838871671652388) (lf 132504104607889) (lf 132504104607889)) (lf 9076798002143725928598) (lf 3473695)) (node (node (lf 1216014781350232070) (lf 122607894986772) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 12819325107) (lf 8929278100447367282850) (lf 3506545)) (node (node (lf 122058542669974) (lf 8707655911099364409352) (lf 122058542669974) (lf 122058542669974)) (lf 97926681115941660810297348) (lf 13503584177088541573222) (lf 12215148598)) (node (node (lf 128105521225897) (lf 101166210285606) (lf 128105521225897) (lf 128105521225897)) (lf 8781650092566125297806) (lf 17249001657) (lf 1080976070419546188))) (node (node (node (lf 10134560903) (lf 9371783759039157452854) (lf 10134560903) (lf 10134560903)) (node (lf 3825508373) (lf 9002839863767970807850) (lf 3825508373) (lf 3825508373)) (lf 14564270233) (lf 3359035)) (node (node (lf 14026940553) (lf 14966784056) (lf 14026940553) (lf 14026940553)) (lf 69823350956087) (lf 16443547813) (lf 107212988088350)) (node (node (lf 1026915284316102818) (lf 13959299092) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1646665) (lf 62129856946225) (lf 918844288233209928)) (node (node (lf 59926403964965) (lf 127555160834096) (lf 59926403964965) (lf 59926403964965)) (lf 132505178595533) (lf 8523833459) (lf 7084369463003828371480))) (node (node (node (lf 84122371432581) (lf 123157785346106) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015642841255) (lf 7010591508201761865778) (lf 105015642841255) (lf 105015642841255)) (lf 6241820749) (lf 3539273)) (node (node (lf 10268893331) (lf 1099000915631702052) (lf 10268893331) (lf 10268893331)) (lf 140200551866551) (lf 15638257833) (lf 10939990040)) (node (node (lf 1384489) (lf 1098971775351734292) (lf 1384489) (lf 1384489)) (lf 8560262142083443769480) (lf 132506789224625) (lf 15033172003)) (node (node (lf 11879669927) (lf 127555697705016) (lf 11879669927) (lf 11879669927)) (lf 696403) (lf 140204578889919) (lf 9371702681051725103134)))) (node (node (node (node (lf 1138821) (lf 100066832859176) (lf 1138821) (lf 1138821)) (node (lf 62126769446957) (lf 6494001601647080685604) (lf 62126769446957) (lf 62126769446957)) (lf 1827033) (lf 3350935)) (node (node (lf 1679499) (lf 131955623329876) (lf 1679499) (lf 1679499)) (lf 12416639145) (lf 1925349) (lf 3309923)) (node (node (lf 972878684850667656) (lf 114358336749576) (lf 972878684850667656) (lf 972878684850667656)) (lf 17248559289) (lf 62129722466349) (lf 1144021519011135528)) (node (node (lf 101716168335525) (lf 101166076067876) (lf 101716168335525) (lf 101716168335525)) (lf 61028197556239) (lf 8523800631) (lf 11275468840))) (node (node (node (lf 4630585349) (lf 105564659515436) (lf 4630585349) (lf 4630585349)) (node (lf 133603213631667) (lf 9002839860469435924516) (lf 133603213631667) (lf 133603213631667)) (lf 5973385241) (lf 3162407)) (node (node (lf 10671497359) (lf 11006533668) (lf 10671497359) (lf 10671497359)) (lf 16845856947) (lf 7852630117) (lf 3187075)) (node (node (lf 319523) (lf 90169483231246) (lf 319523) (lf 319523)) (lf 125908377247941) (lf 140203907735783) (lf 918841538850160698)) (node (node (lf 8560118009301034123400) (lf 17181229094) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535523156041) (lf 16443449529) (lf 13825605710))) (node (node (node (lf 13356032135) (lf 112162400469046) (lf 13356032135) (lf 13356032135)) (node (lf 1387172460663029796) (lf 6789203556619568693296) (lf 1387172460663029796) (lf 1387172460663029796)) (lf 761883) (lf 3350935)) (node (node (lf 1204243) (lf 15839518828) (lf 1204243) (lf 1204243)) (lf 69823216705567) (lf 7047274535) (lf 123158389719136)) (node (node (lf 1368103) (lf 16375513108) (lf 1368103) (lf 1368103)) (lf 57729796874249) (lf 13577312605488510795824) (lf 1080973874818842696)) (node (node (lf 11611234469) (lf 17181311024) (lf 11611234469) (lf 11611234469)) (lf 123709085573265) (lf 17114816699) (lf 105563317338136))) (node (node (node (lf 110511187435657) (lf 112163071557696) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076626847213796245654) (lf 9003074055346641010738) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 778271) (lf 3490127)) (node (node (lf 10671546515) (lf 1004403883784994864) (lf 10671546515) (lf 10671546515)) (lf 12819292319) (lf 16175145129) (lf 878301993499017246)) (node (node (lf 26940786663433) (lf 1062946276330831892) (lf 26940786663433) (lf 26940786663433)) (lf 8634004080183119200394) (lf 8892402629997261095088) (lf 16107044899)) (node (node (lf 12819243175) (lf 127556100358206) (lf 12819243175) (lf 12819243175)) (lf 1728659) (lf 9445881518900173848766) (lf 100066161770526)))) (node (node (node (node (lf 1138823) (lf 7822284270745919422504) (lf 1138823) (lf 1138823)) (node (lf 12953460905) (lf 9002776810074652622884) (lf 12953460905) (lf 12953460905)) (lf 1728711) (lf 3293449)) (node (node (lf 13758734481) (lf 139654083887216) (lf 13758734481) (lf 13758734481)) (lf 12416524441) (lf 1925351) (lf 3309929)) (node (node (lf 3959676955) (lf 17180983304) (lf 3959676955) (lf 3959676955)) (lf 565315) (lf 8855504637150434525356) (lf 11544059948)) (node (node (lf 128104984289447) (lf 127554355527716) (lf 128104984289447) (lf 128104984289447)) (lf 100949364644900102929465358) (lf 2023607) (lf 12483428410))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (node (lf 1089973376418857106) (lf 1153055656032239652) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15101272277) (lf 3162411)) (node (node (lf 10671480967) (lf 14161330214) (lf 10671480967) (lf 10671480967)) (lf 1532077) (lf 15906709733) (lf 3383707)) (node (node (lf 1368227) (lf 129751902421006) (lf 1368227) (lf 1368227)) (lf 8412670172895966150788) (lf 17114734831) (lf 1144021520219095098)) (node (node (lf 10994736881380117200906) (lf 107763548586026) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 62127843434569) (lf 15638143161) (lf 16107307120))) (node (node (node (lf 40133852209157) (lf 131953610063926) (lf 40133852209157) (lf 40133852209157)) (node (lf 93694038668630720082395158) (lf 8707691961886615994416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1007643) (lf 3473729)) (node (node (lf 1677893651) (lf 1004399484933111844) (lf 1677893651) (lf 1677893651)) (lf 140200686117051) (lf 9076870068535266164902) (lf 878294296514854936)) (node (node (lf 10847144912192639614982) (lf 801730896981164052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 110514274869385) (lf 141303419363537) (lf 1080976073842098252)) (node (node (lf 15906218155) (lf 127555295051826) (lf 15906218155) (lf 15906218155)) (lf 123709085524113) (lf 2089087) (lf 116558433779736))) (node (node (node (lf 7379454313395251101828) (lf 131954281152576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362543159) (lf 8707908139066776682552) (lf 4362543159) (lf 4362543159)) (lf 1826975) (lf 3359063)) (node (node (lf 12282159239) (lf 1004407182856798264) (lf 12282159239) (lf 12282159239)) (lf 9371810785588751548574) (lf 7315742763) (lf 1008913529518686238)) (node (node (lf 57727112241161) (lf 1098976173398310932) (lf 57727112241161) (lf 57727112241161)) (lf 59929625468997) (lf 111830139851395719213236274) (lf 17046986878)) (node (node (lf 16040583345) (lf 129755526299716) (lf 16040583345) (lf 16040583345)) (lf 1098997070630109380) (lf 17249067201) (lf 9371783745845017919518)))) (node (node (node (node (lf 1204363) (lf 112161460944936) (lf 1204363) (lf 1204363)) (node (lf 16174817457) (lf 8707655926492527198244) (lf 16174817457) (lf 16174817457)) (lf 1826967) (lf 3375385)) (node (node (lf 918828891648376964) (lf 1728532) (lf 918828891648376964) (lf 918828891648376964)) (lf 34638576050203) (lf 1925283) (lf 3342703)) (node (node (lf 10551960982613777399822) (lf 8560027915313891016712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1613893) (lf 1957999) (lf 878307492667850806)) (node (node (lf 101716168319113) (lf 17181212708) (lf 101716168319113) (lf 101716168319113)) (lf 113813078204559) (lf 17114783927) (lf 13422952520))) (node (node (node (lf 1006706695) (lf 7084387493895012302902) (lf 1006706695) (lf 1006706695)) (node (lf 7852204083) (lf 6789194546121779052586) (lf 7852204083) (lf 7852204083)) (lf 15101272265) (lf 3277107)) (node (node (lf 11879456911) (lf 14966718512) (lf 11879456911) (lf 11879456911)) (lf 35738356244535) (lf 16443613413) (lf 3506559)) (node (node (lf 3020234789) (lf 11811553300) (lf 3020234789) (lf 3020234789)) (lf 15503794375) (lf 17114718415) (lf 1080971125838446656)) (node (node (lf 8633913990596238000266) (lf 17181261866) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 62128917192781) (lf 1108019664322756792) (lf 7084306412609045069848))) (node (node (node (lf 79791760605869319544422404) (lf 109963645616186) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107957927) (lf 1153025970023153712) (lf 101717107957927) (lf 101717107957927)) (lf 2056395) (lf 3178821)) (node (node (lf 1237015) (lf 1004403882979688484) (lf 1237015) (lf 1237015)) (lf 12953575583) (lf 13282160193960349040680) (lf 878307490654584856)) (node (node (lf 12282290311) (lf 140748494503956) (lf 12282290311) (lf 12282290311)) (lf 128106595131529) (lf 141303419347153) (lf 13826023502)) (node (node (lf 15906250925) (lf 17181327410) (lf 15906250925) (lf 15906250925)) (lf 8265082710607389065360) (lf 14093884496544365527102) (lf 6862945487022662680606))) (node (node (node (lf 2885804043) (lf 139651399532616) (lf 2885804043) (lf 2885804043)) (node (lf 35737953558553) (lf 8707800055974254477374) (lf 35737953558553) (lf 35737953558553)) (lf 1585320401457348688) (lf 3408225)) (node (node (lf 10330573028832560988180) (lf 9126969352) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 175926223028280) (lf 15906726091) (lf 1144021518340046878)) (node (node (lf 31338833158153) (lf 140749836845076) (lf 31338833158153) (lf 31338833158153)) (lf 130305886871749) (lf 9224480056519836713138) (lf 10201727000)) (node (node (lf 1071961176731369638) (lf 129757942218856) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 729159) (lf 1157564758318907584) (lf 109961766567966))))) (node (node (node (node (node (lf 90119) (lf 131951999451166) (lf 90119) (lf 90119)) (node (lf 1450033) (lf 134156257230956) (lf 1450033) (lf 1450033)) (lf 974871) (lf 3285391)) (node (node (lf 13624500363) (lf 123159127523406) (lf 13624500363) (lf 13624500363)) (lf 106115288719513) (lf 1153045214564909264) (lf 3539297)) (node (node (lf 118757524684936) (lf 97865662087176) (lf 118757524684936) (lf 118757524684936)) (lf 12953575601) (lf 16846250155) (lf 1080971124227833896)) (node (node (lf 57727649128457) (lf 93469494558756) (lf 57727649128457) (lf 57727649128457)) (lf 15906480325) (lf 2023543) (lf 1008893187614048286))) (node (node (node (lf 7158066364012550996100) (lf 139649252048936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8855301943827363070096) (lf 1153019372147982372) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1777753) (lf 3490079)) (node (node (lf 9731956875) (lf 116011227922452) (lf 9731956875) (lf 9731956875)) (lf 12819325099) (lf 7315726437) (lf 3424627)) (node (node (lf 122058542669966) (lf 8560145008904202862600) (lf 122058542669966) (lf 122058542669966)) (lf 97926681115943859833552900) (lf 13503521126143666995278) (lf 13087719478)) (node (node (lf 128104984289417) (lf 104464745218086) (lf 128104984289417) (lf 128104984289417)) (lf 8781650092566125265038) (lf 17248985321) (lf 13691387980))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (node (lf 7852204069) (lf 1153022671085568042) (lf 7852204069) (lf 7852204069)) (lf 1777817) (lf 3391803)) (node (node (lf 14027202705) (lf 14161526846) (lf 14027202705) (lf 14027202705)) (lf 69823350956063) (lf 15369543845) (lf 107214598701110)) (node (node (lf 8412490009117514285188) (lf 15570108436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 57729796874309) (lf 62129856913457) (lf 927851487487967304)) (node (node (lf 59926672416805) (lf 129754184122416) (lf 59926672416805) (lf 59926672416805)) (lf 123709085573321) (lf 8523833403) (lf 100065759117336))) (node (node (node (lf 92919001325701) (lf 131953878499386) (lf 92919001325701) (lf 92919001325701)) (node (lf 7010591510958326464662) (lf 8707691962986127622194) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 794719) (lf 3391821)) (node (node (lf 10671562903) (lf 140752454975524) (lf 10671562903) (lf 10671562903)) (lf 12819325087) (lf 16175145189) (lf 13087473688)) (node (node (lf 26940786663461) (lf 140748897206292) (lf 26940786663461) (lf 26940786663461)) (lf 5302231115) (lf 141303419117745) (lf 15033720928)) (node (node (lf 12819243179) (lf 129754720993336) (lf 12819243179) (lf 12819243179)) (lf 1745107) (lf 9445881521099734106334) (lf 94568603549726)))) (node (node (node (node (lf 1204357) (lf 7084387486198430908456) (lf 1204357) (lf 1204357)) (node (lf 62126769446953) (lf 8560036937906308562980) (lf 62126769446953) (lf 62126769446953)) (lf 1777863) (lf 3514795)) (node (node (lf 1187973) (lf 139652204838996) (lf 1187973) (lf 1187973)) (lf 12416639129) (lf 1990885) (lf 3342691)) (node (node (lf 118759605084296) (lf 127552476479496) (lf 118759605084296) (lf 118759605084296)) (lf 17248559281) (lf 132507057627309) (lf 900827139401121836)) (node (node (lf 92919941079177) (lf 104464611000356) (lf 92919941079177) (lf 92919941079177)) (lf 61028197523471) (lf 2023667) (lf 1144006673993547816))) (node (node (node (lf 4630683653) (lf 109962706092076) (lf 4630683653) (lf 4630683653)) (node (lf 837769598262853778) (lf 1153022670682914852) (lf 837769598262853778) (lf 837769598262853778)) (lf 6510288969) (lf 3211559)) (node (node (lf 113810124972175) (lf 14161313828) (lf 113810124972175) (lf 113810124972175)) (lf 16845856939) (lf 7315693637) (lf 3219847)) (node (node (lf 352291) (lf 91268994875406) (lf 352291) (lf 352291)) (lf 7822338331541218279556) (lf 132507192058063) (lf 1080971125435793466)) (node (node (lf 8560118009301034107016) (lf 96768432144426) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 53331750412365) (lf 17248887001) (lf 14228258900))) (node (node (node (lf 7305658333200028598407) (lf 113261912113206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 8707664940288851722288) (lf 1499191) (lf 1499191)) (lf 679963) (lf 3375425)) (node (node (lf 3422724115) (lf 2097363) (lf 3422724115) (lf 3422724115)) (lf 69823216672799) (lf 7449927719) (lf 1335440)) (node (node (lf 10846928731713944436742) (lf 2097172) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 99135754527527676485877828) (lf 132507192107241) (lf 13423370312)) (node (node (lf 130303739125925) (lf 101167015591986) (lf 130303739125925) (lf 130303739125925)) (lf 132505178595473) (lf 16846315707) (lf 109961363914776))) (node (node (node (lf 110512261243017) (lf 113262583201856) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076653869361651826838) (lf 1153051258925187122) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843423) (lf 3539279)) (node (node (lf 12282159251) (lf 1044957720908464176) (lf 12282159251) (lf 12282159251)) (lf 17114325175) (lf 15638012073) (lf 878307491057238046)) (node (node (lf 57727649128487) (lf 1098975073886666772) (lf 57727649128487) (lf 57727649128487)) (lf 1679437) (lf 9445818464106941382832) (lf 16107044931)) (node (node (lf 11879637135) (lf 129755123646526) (lf 11879637135) (lf 11879637135)) (lf 64327135043605) (lf 9408965512754617893054) (lf 9371765731446508404766)))) (node (node (node (node (lf 1204359) (lf 8265006128515753967656) (lf 1204359) (lf 1204359)) (node (lf 11879653521) (lf 6567833613938326896676) (lf 11879653521) (lf 11879653521)) (lf 2023635) (lf 3211535)) (node (node (lf 1417349) (lf 1004392885984198664) (lf 1417349) (lf 1417349)) (lf 864792845495894168) (lf 1892547) (lf 3342697)) (node (node (lf 1302559) (lf 6125057697579801018376) (lf 1302559) (lf 1302559)) (lf 1614019) (lf 1080994218401956012) (lf 11543273516)) (node (node (lf 101716705222821) (lf 129753378816036) (lf 101716705222821) (lf 101716705222821)) (lf 100949364644900102929432590) (lf 17114783987) (lf 927847086018904128))) (node (node (node (lf 1351813) (lf 123156845821996) (lf 1351813) (lf 1351813)) (node (lf 8929061901273685835922) (lf 8560081975002093977638) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 14564368585) (lf 3244331)) (node (node (lf 13892837519) (lf 14161362986) (lf 13892837519) (lf 13892837519)) (lf 1581229) (lf 16443580645) (lf 3408255)) (node (node (lf 1400995) (lf 11006148628) (lf 1400995) (lf 1400995)) (lf 1630279) (lf 16175194319) (lf 900827140743299136)) (node (node (lf 12550774955) (lf 127554758180906) (lf 12550774955) (lf 12550774955)) (lf 62128917192783) (lf 1153056760913527000) (lf 17046831230))) (node (node (node (lf 40134926082057) (lf 139650191573046) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123407855654) (lf 1153022671488221232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 104576584825608356753915930) (lf 3506497)) (node (node (lf 46730922074131) (lf 950357388916310052) (lf 46730922074131) (lf 46730922074131)) (lf 12953575607) (lf 1908841) (lf 878296495538143256)) (node (node (lf 12282306727) (lf 828752495148040212) (lf 12282306727) (lf 12282306727)) (lf 114912455614601) (lf 141303419363505) (lf 13691805772)) (node (node (lf 11879686309) (lf 129754318340146) (lf 11879686309) (lf 11879686309)) (lf 132505178546321) (lf 69826975227967) (lf 123155503644696))) (node (node (node (lf 7379454317793297612932) (lf 139650862661696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825655849) (lf 9003074058645175894072) (lf 3825655849) (lf 3825655849)) (lf 12986944728738600517712) (lf 3440987)) (node (node (lf 6715326495144419672198) (lf 1044957721445335096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1581121) (lf 7449960491) (lf 1080971123556745246)) (node (node (lf 31339370061861) (lf 140749434142740) (lf 31339370061861) (lf 31339370061861)) (lf 100344827939109294114947140) (lf 16846332147) (lf 17047249022)) (node (node (lf 16040468623) (lf 134153572876356) (lf 16040468623) (lf 16040468623)) (lf 118761551708356) (lf 17248952545) (lf 8855301933377975222302)))) (node (node (node (node (lf 1335435) (lf 7822347321140702724136) (lf 1335435) (lf 1335435)) (node (lf 16174686353) (lf 9002803831672416895012) (lf 16174686353) (lf 16174686353)) (lf 2023623) (lf 3424537)) (node (node (lf 1171471) (lf 1826836) (lf 1171471) (lf 1171471)) (lf 11584834533905444192282) (lf 1990851) (lf 3375473)) (node (node (lf 10551960982613777367054) (lf 6494001586253917896712) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 46734412161093) (lf 69826572574799) (lf 900827140072210486)) (node (node (lf 128105521160357) (lf 93469628776486) (lf 128105521160357) (lf 128105521160357)) (lf 131405532717199) (lf 16577781943) (lf 1144024266179592264))) (node (node (node (lf 2617319431) (lf 7822257256844736544822) (lf 2617319431) (lf 2617319431)) (node (lf 3422855189) (lf 9002803834970951778346) (lf 3422855189) (lf 3422855189)) (lf 1843417) (lf 3391797)) (node (node (lf 14026940559) (lf 14161428530) (lf 14026940559) (lf 14026940559)) (lf 35738356244511) (lf 15906676933) (lf 3539327)) (node (node (lf 6778363941) (lf 11945787412) (lf 6778363941) (lf 6778363941)) (lf 15503843527) (lf 9372026984762366017742) (lf 12886237248)) (node (node (lf 1417261) (lf 97868346441776) (lf 1417261) (lf 1417261)) (lf 62128917192777) (lf 1153056760108089528) (lf 92369177608216))) (node (node (node (lf 84122371432583) (lf 112162668904506) (lf 84122371432583) (lf 84122371432583)) (node (lf 135802102669491) (lf 8707908134668730171440) (lf 135802102669491) (lf 135802102669491)) (lf 137453853360330) (lf 3195205)) (node (node (lf 2080579607) (lf 1044951123033391140) (lf 2080579607) (lf 2080579607)) (lf 17114341567) (lf 108807456308923179341512744) (lf 900827138058944536)) (node (node (lf 15503646887) (lf 792726996127137812) (lf 15503646887) (lf 15503646887)) (lf 119311039013001) (lf 141303419347121) (lf 1080980471888609364)) (node (node (lf 1417381) (lf 104465953177656) (lf 1417381) (lf 1417381)) (lf 8855378520966094717072) (lf 14093884494345342271550) (lf 7084306415907579953182))) (node (node (node (lf 1171595) (lf 113263388508236) (lf 1171595) (lf 1171595)) (node (lf 4362543145) (lf 8707908142365311565886) (lf 4362543145) (lf 4362543145)) (lf 1585320401457315920) (lf 3440993)) (node (node (lf 10330573028832560988168) (lf 90169080578056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 175926223028272) (lf 15906726059) (lf 878307491728326696)) (node (node (lf 57728185999397) (lf 1062963868517138452) (lf 57728185999397) (lf 57728185999397)) (lf 13758980293) (lf 2007157) (lf 1143997877900525592)) (node (node (lf 1071953479747289230) (lf 130857453863016) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 974937) (lf 3162371) (lf 112160789856286))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139648580960286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416605737) (lf 17181802604) (lf 35737416605737) (lf 35737416605737)) (lf 103367511432038938879508502) (lf 3293443)) (node (node (lf 1187979) (lf 139651802185806) (lf 1187979) (lf 1187979)) (lf 12953526455) (lf 106994141370981130044981282) (lf 3162467)) (node (node (lf 118759605084310) (lf 101164197019656) (lf 118759605084310) (lf 118759605084310)) (lf 17248559295) (lf 15772246187) (lf 11275624488)) (node (node (lf 57728185999369) (lf 96768029491236) (lf 57728185999369) (lf 57728185999369)) (lf 1695823) (lf 8523800691) (lf 10604380190))) (node (node (node (lf 1409359877) (lf 100067101294636) (lf 1409359877) (lf 1409359877)) (node (lf 3959873587) (lf 7010591500505180471332) (lf 3959873587) (lf 3959873587)) (lf 6510288981) (lf 3522847)) (node (node (lf 87420906365063) (lf 134155384815636) (lf 87420906365063) (lf 87420906365063)) (lf 16845889723) (lf 7852597349) (lf 3252619)) (node (node (lf 999903581552427150) (lf 8707718961494147710984) (lf 999903581552427150) (lf 999903581552427150)) (lf 117111747322053) (lf 140203907735787) (lf 878307492936286266)) (node (node (lf 8560118009301034123428) (lf 129753513033766) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8781650092016033906830) (lf 17248985273) (lf 1008919575893114958))) (node (node (node (lf 13355786375) (lf 9371810780636921724982) (lf 13355786375) (lf 13355786375)) (node (lf 7852204053) (lf 9003074050948594499626) (lf 7852204053) (lf 7852204053)) (lf 761931) (lf 3506491)) (node (node (lf 114910844559497) (lf 14966833214) (lf 114910844559497) (lf 114910844559497)) (lf 34638576148511) (lf 9003074085041038983332) (lf 102265521307706)) (node (node (lf 1026913085091496068) (lf 15838576660) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 44535120437257) (lf 62129722695761) (lf 954873085252239432)) (node (node (lf 1351106279510458404) (lf 130853695766576) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 132505178595529) (lf 17114816755) (lf 7084387477402337886232))) (node (node (node (lf 110511187370117) (lf 139650460008506) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653869361651925158) (lf 9002839868166017318962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 778319) (lf 3359055)) (node (node (lf 10268893319) (lf 1004399485067329574) (lf 10268893319) (lf 10268893319)) (lf 17114325179) (lf 15638241449) (lf 1144021517937393688)) (node (node (lf 22542605918217) (lf 801737494051029012) (lf 22542605918217) (lf 22542605918217)) (lf 13893214411) (lf 9445818464107210014928) (lf 15033172035)) (node (node (lf 11879669903) (lf 134152767569976) (lf 11879669903) (lf 11879669903)) (lf 1728707) (lf 9445881521099733975230) (lf 6863008537417445982238)))) (node (node (node (node (lf 1335429) (lf 102265856147496) (lf 1335429) (lf 1335429)) (node (lf 11879686289) (lf 6567806592340562624548) (lf 11879686289) (lf 11879686289)) (lf 2023641) (lf 3547567)) (node (node (lf 1417361) (lf 131956428636256) (lf 1417361) (lf 1417361)) (lf 12953526441) (lf 1876163) (lf 3178857)) (node (node (lf 2080595987) (lf 129751499767816) (lf 2080595987) (lf 2080595987)) (lf 1153027620231119024) (lf 1080994218402152652) (lf 1080971124496269356)) (node (node (lf 101716705222823) (lf 107763145932836) (lf 101716705222823) (lf 101716705222823)) (lf 100949364644900102929465414) (lf 2089207) (lf 11543904300))) (node (node (node (lf 1122437) (lf 112161729380396) (lf 1122437) (lf 1122437)) (node (lf 1089973376620322978) (lf 8560145024297365651492) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 6510288921) (lf 3260711)) (node (node (lf 13892722831) (lf 11006631972) (lf 13892722831) (lf 13892722831)) (lf 1126004372998078634) (lf 7315693605) (lf 3416479)) (node (node (lf 417827) (lf 93468018163726) (lf 417827) (lf 417827)) (lf 8412634141899923931268) (lf 16175194343) (lf 12483584058)) (node (node (lf 1400875) (lf 97867943788586) (lf 1400875) (lf 1400875)) (lf 62127843434573) (lf 17248886969) (lf 1080987065535823968))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 9002812845468741419056) (lf 31339772796967) (lf 31339772796967)) (lf 1007691) (lf 3408193)) (node (node (lf 12013723795) (lf 2097375) (lf 12013723795) (lf 12013723795)) (lf 11732417495893935570974) (lf 16577781927) (lf 1597584)) (node (node (lf 10847144904496058220550) (lf 765702099425329172) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 99135164195684672269221896) (lf 141303419363565) (lf 1144024269602144328)) (node (node (lf 1417387) (lf 107764085456946) (lf 1417387) (lf 1417387)) (lf 123709085556881) (lf 16846250171) (lf 112160387203096))) (node (node (node (lf 6198790635083801870468) (lf 116561118134336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 9076653868811560468630) (lf 1153055656971763762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827023) (lf 3375445)) (node (node (lf 10671546503) (lf 950363986925699122) (lf 10671546503) (lf 10671546503)) (lf 140200551833759) (lf 8855486620552901755048) (lf 900827138461597726)) (node (node (lf 31338833174537) (lf 828760191729549332) (lf 31338833174537) (lf 31338833174537)) (lf 59928551710789) (lf 9445818463007429755056) (lf 16107724912)) (node (node (lf 16040468647) (lf 130854635290686) (lf 16040468647) (lf 16040468647)) (lf 102762974726248130400632900) (lf 17249067249) (lf 7084387480700872769566)))) (node (node (node (node (lf 1335431) (lf 105564391079976) (lf 1335431) (lf 1335431)) (node (lf 16174686377) (lf 6789194542823244169252) (lf 16174686377) (lf 16174686377)) (lf 1728663) (lf 3293455)) (node (node (lf 1679493) (lf 1004399483054063624) (lf 1679493) (lf 1679493)) (lf 1531963) (lf 1990891) (lf 3162479)) (node (node (lf 10551960965571011592206) (lf 6493992579054663139336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1630403) (lf 1067481769849749676) (lf 13087637548)) (node (node (lf 97318121808009) (lf 130852890460196) (lf 97318121808009) (lf 97318121808009)) (lf 114912858267791) (lf 16577880247) (lf 1008911879311720512))) (node (node (node (lf 1613957) (lf 131952938975276) (lf 1613957) (lf 1613957)) (node (lf 3825623077) (lf 8707718977986822127654) (lf 3825623077) (lf 3825623077)) (lf 1777877) (lf 3309867)) (node (node (lf 7600770206283894702214) (lf 14966669354) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12886425772) (lf 15638241477) (lf 3441023)) (node (node (lf 1466531) (lf 11140382740) (lf 1466531) (lf 1466531)) (lf 5302198343) (lf 17114718443) (lf 918841539252813888)) (node (node (lf 12550758539) (lf 129753781469226) (lf 12550758539) (lf 12550758539)) (lf 53331750395977) (lf 1153056760913526968) (lf 6198817661073102192664))) (node (node (node (lf 9740061028098481635332) (lf 105565599039546) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 93696104730989123407855638) (lf 7674701315354766327856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827019) (lf 3522881)) (node (node (lf 1677893637) (lf 1004400584444756004) (lf 1677893637) (lf 1677893637)) (lf 106115691372703) (lf 62129453998121) (lf 878301993096364056)) (node (node (lf 11342766215) (lf 1062939679260966932) (lf 11342766215) (lf 11342766215)) (lf 114912455598217) (lf 132507191877809) (lf 1144026468625399884)) (node (node (lf 11879686309) (lf 130853829984306) (lf 11879686309) (lf 11879686309)) (lf 132506252353681) (lf 14093884496544902529118) (lf 131951596797976))) (node (node (node (lf 7379454317793767399558) (lf 112163608428616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825655833) (lf 1153051259327840312) (lf 3825655833) (lf 3825655833)) (lf 12986944728738600517712) (lf 3318163)) (node (node (lf 1253401) (lf 1099000916973879352) (lf 1253401) (lf 1253401)) (lf 1441187619047669808) (lf 16040960235) (lf 10940039198)) (node (node (lf 26940786647049) (lf 1062950674377408532) (lf 26940786647049) (lf 26940786647049)) (lf 12249052440094493458500) (lf 16443662515) (lf 837753103238774808)) (node (node (lf 16040583311) (lf 129756331606096) (lf 16040583311) (lf 16040583311)) (lf 134154915848402) (lf 17248952513) (lf 105563719991326)))) (node (node (node (node (lf 1597579) (lf 8855392010868080934952) (lf 1597579) (lf 1597579)) (node (lf 132503030833321) (lf 6789203550022498926628) (lf 132503030833321) (lf 132503030833321)) (lf 1630359) (lf 3522841)) (node (node (lf 43432789794827) (lf 116009482878996) (lf 43432789794827) (lf 43432789794827)) (lf 11585104751532957909034) (lf 1990819) (lf 3457393)) (node (node (lf 86441664369572064459407374) (lf 8560036922513145774088) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 55530505183301) (lf 69826438324303) (lf 918841538581725238)) (node (node (lf 128104447385737) (lf 96768163708966) (lf 128104447385737) (lf 128104447385737)) (lf 8781650092566125297862) (lf 16577896633) (lf 927853683088670796))) (node (node (node (lf 2617368583) (lf 8264979114614571089974) (lf 2617368583) (lf 2617368583)) (node (lf 7852154917) (lf 8707664936990316838954) (lf 7852154917) (lf 7852154917)) (lf 15101272217) (lf 3359031)) (node (node (lf 114908697059465) (lf 14966734898) (lf 114908697059465) (lf 114908697059465)) (lf 69823350956091) (lf 15906676901) (lf 107213658325027)) (node (node (lf 88255274378863047984037892) (lf 12348489748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13893165191) (lf 1974385) (lf 13087801408)) (node (node (lf 26941055131685) (lf 101166881374256) (lf 26941055131685) (lf 26941055131685)) (lf 114912858317001) (lf 1153055660596461752) (lf 94568200896536))) (node (node (node (lf 92918464454791) (lf 113262180548666) (lf 92918464454791) (lf 92918464454791)) (node (lf 135802505339063) (lf 9003074054247129382960) (lf 135802505339063) (lf 135802505339063)) (lf 6510321749) (lf 3293509)) (node (node (lf 3691192343) (lf 1044957720103157796) (lf 3691192343) (lf 3691192343)) (lf 12819325111) (lf 13282128667113555558440) (lf 1008913529116033048)) (node (node (lf 127005875298439) (lf 828755793682972692) (lf 127005875298439) (lf 127005875298439)) (lf 128107132035209) (lf 141303419314385) (lf 14228676692)) (node (node (lf 15906218149) (lf 107764488110136) (lf 15906218149) (lf 15906218149)) (lf 8855446076609906966672) (lf 141304358985967) (lf 8264898036627138740254))) (node (node (node (lf 1400971) (lf 123158993305676) (lf 1400971) (lf 1400971)) (node (lf 4362543129) (lf 8707800059272789360708) (lf 4362543129) (lf 4362543129)) (lf 141302345441489) (lf 3473761)) (node (node (lf 101715094462601) (lf 91268592222216) (lf 101715094462601) (lf 101715094462601)) (lf 1441187619047669808) (lf 16846282987) (lf 900827139132686376)) (node (node (lf 57727112224777) (lf 1099008059235991572) (lf 57727112224777) (lf 57727112224777)) (lf 15906480331) (lf 16443662549) (lf 756691608480841758)) (node (node (lf 1071961176731369614) (lf 134155988795496) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 729111) (lf 3187075) (lf 113260301500446))))) (node (node (node (node (node (lf 1106053) (lf 94569274638376) (lf 1106053) (lf 1106053)) (node (lf 62125695672361) (lf 17181868148) (lf 62125695672361) (lf 62125695672361)) (lf 1777875) (lf 3326211)) (node (node (lf 1417355) (lf 123159530176596) (lf 1417355) (lf 1417355)) (lf 101717107875993) (lf 1892581) (lf 3195235)) (node (node (lf 972878684850667656) (lf 104462731952136) (lf 972878684850667656) (lf 972878684850667656)) (lf 12953526449) (lf 1941613) (lf 13087604776)) (node (node (lf 97318121824421) (lf 97867541135396) (lf 97318121824421) (lf 97318121824421)) (lf 61028331806735) (lf 8523800679) (lf 864783497096069160))) (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (node (lf 92487031319406406267060242) (lf 8707691955289546227748) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 5973385289) (lf 3178789)) (node (node (lf 9731956871) (lf 17181696020) (lf 9731956871) (lf 9731956871)) (lf 12550824107) (lf 7047258181) (lf 3449251)) (node (node (lf 303139) (lf 9529622542) (lf 303139) (lf 303139)) (lf 125908377215173) (lf 16175194347) (lf 900827140340645946)) (node (node (lf 8560081976655523119240) (lf 134151559610406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1712209) (lf 16443580601) (lf 1080977169931173966))) (node (node (node (lf 11208417415) (lf 109963377180726) (lf 11208417415) (lf 11208417415)) (node (lf 7852040213) (lf 1153055656434892842) (lf 7852040213) (lf 7852040213)) (lf 1007709) (lf 3277119)) (node (node (lf 936845489248256136) (lf 15839420524) (lf 936845489248256136) (lf 936845489248256136)) (lf 69823216705591) (lf 7449944167) (lf 107215269789760)) (node (node (lf 1026915284114751620) (lf 15972810772) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 57729259970569) (lf 62129722695729) (lf 1008916280780783688)) (node (node (lf 1351139265060642852) (lf 134152230699056) (lf 1351139265060642852) (lf 1351139265060642852)) (lf 114912858284177) (lf 17114816747) (lf 102264782405656))) (node (node (node (lf 92919001391241) (lf 109964048269376) (lf 92919001391241) (lf 92919001391241)) (node (lf 9076653869361651925142) (lf 1153022671622438962) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1040479) (lf 3457359)) (node (node (lf 12282175639) (lf 1044957720237375526) (lf 12282175639) (lf 12282175639)) (lf 140200551866527) (lf 16175145161) (lf 819744752982736926)) (node (node (lf 57727112241189) (lf 828759092217905172) (lf 57727112241189) (lf 57727112241189)) (lf 15772278987) (lf 9445818464107210014896) (lf 15033983072)) (node (node (lf 16040468651) (lf 17181376568) (lf 16040468651) (lf 16040468651)) (lf 1990867) (lf 9445881521099197104318) (lf 7084369466302363254814)))) (node (node (node (node (lf 1597573) (lf 9371783751342576058408) (lf 1597573) (lf 1597573)) (node (lf 16174686381) (lf 6789167521225479897124) (lf 16174686381) (lf 16174686381)) (lf 1777815) (lf 3227913)) (node (node (lf 1679505) (lf 139653010145376) (lf 1679505) (lf 1679505)) (lf 12953526425) (lf 1876131) (lf 3211625)) (node (node (lf 2080595979) (lf 134149546344456) (lf 2080595979) (lf 2080595979)) (lf 1597507) (lf 1080994218402152620) (lf 11543085091)) (node (node (lf 97318121824393) (lf 114360215797796) (lf 97318121824393) (lf 97318121824393)) (lf 100948774286038799349235726) (lf 2023655) (lf 12214992950))) (node (node (node (lf 11074084997) (lf 113261241024556) (lf 11074084997) (lf 11074084997)) (node (lf 1089971177395601554) (lf 9003074047650059616292) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 5973286937) (lf 3326247)) (node (node (lf 10671480971) (lf 14966620196) (lf 10671480971) (lf 10671480971)) (lf 1581243) (lf 7852564549) (lf 3359103)) (node (node (lf 1351843) (lf 97866064740366) (lf 1351843) (lf 1351843)) (lf 8412670170696942895236) (lf 140203907735759) (lf 13087752250)) (node (node (lf 10994736873683535806474) (lf 101166478721066) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 53331750412361) (lf 17248755897) (lf 15033565280))) (node (node (node (lf 22541666164743) (lf 123157516910646) (lf 22541666164743) (lf 22541666164743)) (node (lf 34638307680295) (lf 1153019372953288752) (lf 34638307680295) (lf 34638307680295)) (lf 614427) (lf 3440961)) (node (node (lf 115460667523219) (lf 1004393987374891044) (lf 115460667523219) (lf 115460667523219)) (lf 12953575611) (lf 15503777959) (lf 878288798956634136)) (node (node (lf 88859811120682653817520134) (lf 792723697592205332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 99135754527527676485877768) (lf 132507192107185) (lf 927853686511222860)) (node (node (lf 15906218155) (lf 114361155321906) (lf 15906218155) (lf 15906218155)) (lf 132506252353737) (lf 1144052310303654074) (lf 113259898847256))) (node (node (node (lf 7379382255801213173892) (lf 123158187999296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1515577) (lf 8707718987882426777656) (lf 1515577) (lf 1515577)) (lf 2089183) (lf 3391829)) (node (node (lf 12282224791) (lf 140752455090226) (lf 12282224791) (lf 12282224791)) (lf 17114325151) (lf 7449976939) (lf 918841536971112478)) (node (node (lf 57728185999399) (lf 1062947375842476052) (lf 57728185999399) (lf 57728185999399)) (lf 59928820162629) (lf 1990771) (lf 1144046259834699888)) (node (node (lf 12819243151) (lf 17181425726) (lf 12819243151) (lf 12819243151)) (lf 102762089264516544363790356) (lf 17249067233) (lf 102265185058846)))) (node (node (node (node (lf 1597575) (lf 9371810772940340330536) (lf 1597575) (lf 1597575)) (node (lf 12953460881) (lf 8560081973902582349860) (lf 12953460881) (lf 12953460881)) (lf 2023647) (lf 3326223)) (node (node (lf 1679533) (lf 1004403881100640264) (lf 1679533) (lf 1679533)) (lf 34638576115755) (lf 1925315) (lf 3285391)) (node (node (lf 10551960982613777399830) (lf 7010501413119470108680) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1663171) (lf 1080994217999302828) (lf 878304194132918326)) (node (node (lf 128104984289445) (lf 134151425392676) (lf 128104984289445) (lf 128104984289445)) (lf 131405532717255) (lf 17114783975) (lf 12886081600))) (node (node (node (lf 13221798021) (lf 139649520484396) (lf 13221798021) (lf 13221798021)) (node (lf 3825623061) (lf 6567833617236861780010) (lf 3825623061) (lf 3825623061)) (lf 14564368537) (lf 3391789)) (node (node (lf 9731956873) (lf 14161412144) (lf 9731956873) (lf 9731956873)) (lf 1564735) (lf 15638241445) (lf 3473791)) (node (node (lf 1351717) (lf 11408850964) (lf 1351717) (lf 1351717)) (lf 13893181639) (lf 17114718439) (lf 954870336271843392)) (node (node (lf 15772115115) (lf 134151828045866) (lf 15772115115) (lf 15772115115)) (lf 62127843418185) (lf 1153056760913395896) (lf 86871619387416))) (node (node (node (lf 9740205152082650513412) (lf 9371810782835944980538) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015777091763) (lf 8707718983484380266544) (lf 105015777091763) (lf 105015777091763)) (lf 1728715) (lf 3547567)) (node (node (lf 5704458261) (lf 950360687451242532) (lf 5704458261) (lf 5704458261)) (lf 140200686117047) (lf 13282160193960349040712) (lf 878304192119652376)) (node (node (lf 15503532199) (lf 1098968476816801812) (lf 15503532199) (lf 15503532199)) (lf 119310502109321) (lf 141303419347177) (lf 1008919579315667022)) (node (node (lf 1450157) (lf 134152364916786) (lf 1450157) (lf 1450157)) (lf 8855446076609906966728) (lf 14093884496544902398014) (lf 139648178307096))) (node (node (node (lf 7379454317793767399556) (lf 113263120072776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737953558569) (lf 1153055657374416952) (lf 35737953558569) (lf 35737953558569)) (lf 1585320401457348696) (lf 3375457)) (node (node (lf 31337759285257) (lf 1098994320306765886) (lf 31337759285257) (lf 31337759285257)) (lf 1441187619047669808) (lf 16846266603) (lf 13087522846)) (node (node (lf 57727649128485) (lf 1098979471933243412) (lf 57727649128485) (lf 57727649128485)) (lf 14027432139) (lf 16846315699) (lf 864774701003046936)) (node (node (lf 855780697633505422) (lf 134154378182736) (lf 855780697633505422) (lf 855780697633505422)) (lf 134154714497220) (lf 17248821441) (lf 9371810767442782191646)))) (node (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (node (lf 106114751733905) (lf 8707664933691781955620) (lf 106114751733905) (lf 106114751733905)) (lf 2023575) (lf 3359007)) (node (node (lf 43432789794823) (lf 122606552645652) (lf 43432789794823) (lf 43432789794823)) (lf 11585104751532957909018) (lf 1597603) (lf 3482023)) (node (node (lf 122056462221454) (lf 8560081958509419560968) (lf 122056462221454) (lf 122056462221454)) (lf 97926681079912863791333380) (lf 69826438291535) (lf 954870335600754742)) (node (node (lf 101716705222793) (lf 97867675353126) (lf 101716705222793) (lf 101716705222793)) (lf 8191291231262545068174) (lf 17249001705) (lf 1008918476381487180))) (node (node (node (lf 9597689991) (lf 102266795671606) (lf 9597689991) (lf 9597689991)) (node (lf 7852154901) (lf 8707691958588081111082) (lf 7852154901) (lf 7852154901)) (lf 1777865) (lf 3424567)) (node (node (lf 11879456905) (lf 14161477688) (lf 11879456905) (lf 11879456905)) (lf 35738356211743) (lf 16443547845) (lf 107214597963811)) (node (node (lf 774711505958748292) (lf 13153894420) (lf 774711505958748292) (lf 774711505958748292)) (lf 8486430125394151096454) (lf 62129856946281) (lf 1144021520621748288)) (node (node (lf 59926672416811) (lf 107763951239216) (lf 59926672416811) (lf 59926672416811)) (lf 123709085573325) (lf 2056315) (lf 6863008534118911098904))) (node (node (node (lf 92919001325703) (lf 116560715481146) (lf 92919001325703) (lf 92919001325703)) (node (lf 135802102669479) (lf 1153055656837546032) (lf 135802102669479) (lf 135802102669479)) (lf 6510321741) (lf 3424585)) (node (node (lf 3691241495) (lf 1098994318561935396) (lf 3691241495) (lf 3691241495)) (lf 105015911309471) (lf 16175145191) (lf 1080971123154092056)) (node (node (lf 8486322021408760414342) (lf 1062942977795899412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8560262142083443769540) (lf 141303419314353) (lf 1080987068958376032)) (node (node (lf 1941677) (lf 114361557975096) (lf 1941677) (lf 1941677)) (lf 8855446076609772716176) (lf 141304358887615) (lf 92369580261406))) (node (node (node (lf 1663115) (lf 139651667968076) (lf 1663115) (lf 1663115)) (node (lf 3825541145) (lf 9003074071839315427408) (lf 3825541145) (lf 3825541145)) (lf 123709958062288) (lf 3490145)) (node (node (lf 119309428007049) (lf 93467615510536) (lf 119309428007049) (lf 119309428007049)) (lf 175926222979120) (lf 16040943819) (lf 918841537642201128)) (node (node (lf 31339370061833) (lf 140753863868436) (lf 31339370061833) (lf 31339370061833)) (lf 14027432133) (lf 16443547861) (lf 837756401773658142)) (node (node (lf 1071961176731336846) (lf 17181769832) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 778263) (lf 3195139) (lf 116558836432926))))))
set_option maxRecDepth 524288 in
private def p15380 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15c2242c685090919ce34484848c0f1a1c24244538ce6114a002c607000918063008004829f04a40a7447388c611ca5adc0df022f11a408b447588c611d25acc01904612cde07181208bb7119c2ed4b1d88d62c72548c443166d0f161e28a9095970a2c565432380560c8a052c47101492a8e09a8aa28bcf11bc2f3432f86260cba2bcc3e70af1033e1f480ce828704bc0a1415f8262057a23fc46b08fd0fde1f183f687e70f8c1f94369862e0da2195c31306550cb6189832c873f11b41cf448388d6120a19fc315067d06e609981b8874311b41d0439d88da0e721d2c46d074917ae23785ea8bc711bc2f14231826a08c2119c135046508be09a822e845704d4115422d826a08b2546c0e71519047e238811e824311c409045e588de17922f4c46f0bd1074609981d0953f04cc54f4b5780460384081412588e2049203bc46f056e01da33fc4710cfd2d5606d80d701f12d4e23880a5010a02dc01180e9023d045608a844f071d0f1e19b83c706c12a0e216846301f62c6c5414b518c1a1a0a5a7c0a9169b0b8c091c47102452b9623782ed15c92d2e016806c969302140114ad188de16345684b478b1a17b45a2c46f15a31724568447788c611da5a1c3d300d2040c20e8360968311a406d8116967f0ebc1a74b3d8c960bea32fc6a70cbd2a462998a908d5f1ac423386af0bad2c0e2378b029677170c23382c70b12175a57dcafb16730ff41fd8a8a966f164414585ba952311c40598a9087df0f841f74b358d3e0bfa592c46916490d3e19a834e84ef09dc10582fc966716342db4605800a19d43024ae188d22b82598c0db01f12a1623482cb15092afe2378abe8ccb1ac433244cf88d6133a34fc0f90c36193a192c3e306491a7634f869c965f103c596c41f0b6d2cae31e8676958b11a45624adf8576036c561c2f915862b5a545c467151509962338ade84c7098c20f826495172a2c08b4b2981ce10dc08242df88e20b7a593c0a7018d2afe1708abe964b045c574cac305f90186030805b00452a961f18aa48ce3110408246438d5a190a31ec6b10c79101635886710809164e2c985970941195e2288ae88cab195c32a4b238d6e199e34f8666964311c41738120963f11ac33f447388560eec2394b0984fa0be2340c13d004519fe07782e902410e8e1e583a28c3f192c32986b10d02187c33f8b09022d2b8657080db0d06045c312c6570c492c761e6847e8c7f1a9c31f4b1b8cf6186e353861a8b1f163c2c584a0962710ec1fa4ad38d622b4a544c5c316262a245744ac5958a045a58cc64b0ca61ac4340861f0cfe045c224847695bb0b0456e8aec95832b043574b1788e2133e17184ce95fb2bf430f4af38b8e171425046238c462bcc17d4b1588de172417385ea87eb0f8c1fa4b1381be2b5a588c4b10a1d0fc61f183f0961f1a0433f4a8f951e03e2586c46f05de01de29885e880eb01d400380769617172415a4acd89c62b32584c3fd08ed2c1e2be857f160b14d429b84a0960714c42f14b018886041257fc27504a92bee2338afa95fb1ac433b4ad388ce2b4a16ac47105aa2b9257dc4770cee1ac4569c61f0d5e2b4a565c4431595029607680a495f32a1c57bc2f915eb19fc579c6810ca52bc621f84e70b752b56235843b15a92bbe35886ae95db119c2c482c10bad2bae33b8a8695d3119c2c482cb0bad2b9e0db84a085bf0b7c572c0ef02412b8e0ad826c95c310b423b4adf8bae2b7635786b115b7192c17c4ad985c60ad2240c46b09012b5e23482bb0222045a56ac5f709012b4e08b84030bad2b4617285e485a317242c6846f0be20b442f24acf81c60412566c58d08de137c25085c70a4a178a565c0e702092b261f1857f09fa1282563c6810c452b1617c8ac38c3e2b06358864a899f038c0904325864a0fca266c4cf099a108255fc5c90b321792024c131099e012255ec13300fa07340dc41d189f601f40e881b8957712e428a4ab9892a143a55bc1350aea08ba32ec6750cb92ad6314862695670df422d4ab186f6116a2dec31107d60c82024c04902bd16d62da840d0b7918762a6850e8bff12dc0a345fb8bf60012257c5ff00090c8e18884af07d60c8a1bcc37908b5183607d860d0c390516097814486630c4c198413f825e00cc0ed813e955f13040a0c12f028118a635486288c7304bc0dd86388d1704bc01b84c3028917f62fe86288c131214304868a82bb13dc27c845a81e31284011815d0942008c2cd80f104d517f62fe868d09b118e6019813e8c07180c31c4aad89822aae0978aaa828f04bc0a34aab8066051a554c313006e130c1964aa7825e12dc0a046318d5218c2552c43307e92a8e2ba8230954304bc09f4a9f8a0a020c0dc451783be144e28984890a2d2a76095803d02992a6e358861e953300ec264814c87a311ac21c83d108fd0296052811e923305ac0b18918952f11ac21d85f3090117362e685cb094113fe09784c3028d13f627f84fd08b52a5633c866f8d5a19ba549c36306e919a64c68193137d178623784210bc2116a305c60b0cd10ffe20183ff0bad2a4619b83a28bcf17242f34a8f8c3e1ac430c4a8d8516110c0844a8b8bae2a2631186810d71042e282845a8203042c207810089e7131c27985228a23023c0468510950f118c212845d08ed2a1606f8116950710b4239413d80fe116a093c1270279) (q (ReplayFast.packedGroup 6 0xc542d4859d08412e460888a518592292e2338a3f8806045a519ca17147e070c51c4a17837a0704528474f8b32292a3a1c74f07560ed43a1474f8e9e0ebc3a0491f886e0fca0b2c749123e285c0b28a3296db0c4c18a8b96954f065c5534ae1886a0fca55ac44307ca0c542c88a4b81ce1082475c28f160123a649d823d1265239e2f68b6e91cb292c28684f70bc523760a9829d85ba09aa14dc29d08a20a6a270c4e116d92346223845115c114b600380110131149e296852709410fb609483ec912f02fc5c84895915e22e40de88b4912722bc46481c31171052e55a814a90af04445a04845896e067401781428fcf0a9c0fe417f8fce23120bcc84502fe23440bc889482ff05fc0b98892908b23a446c8175112d20e6021803f03f51f9e237847117721f9c3f688570fed1f9e5dc846f08e21f9c42282c9107106be27881ae919f0e1c279416782ce2374467817711cd23760b5816311b9059e46888eb02ce239202bc03900ad1aa62c486a8977311c45dc87e585860b0415e87e4977311bc2388bb910820aec3f54bb988de11c415c82bf0fe1203e2378471101e11bc2388bb90fb6205e1648816977311bc23882bb0fc30af43f047ed85960b1c3f64857858a215a2b8c03d1771114e2b88452901f202c3ec82c3101d2eee01e814c9773132c0a64b89884a2e22516c4db122f19d431748f3922e23cc474817711b1248e21e8480922f245c475817b11a1245e0b9818111b90986130817b02f2248a130ca2d030a245a129c2a104c208b2128c253080609425dbc43f088601ca013c1bd004e049a5dac2d917492bde21e8b1c94d70cd41d7838e94cb090411b8a12949f293c1208237143d293e513823b14c5292e27a850c947b252c4cc824113cd28de25884b90b65282621583af08e927ee2158226938b0ecc28d89c50baa0fec200847516d20e324e2c6b70d72199c587838d07f211d248dc51b076e16245b24913886e0fcc1fa84bf0116023c042832d00d22d5c081475f95ee11da3abc4e50b711d4650089c50a8e27ea0e5c1cb17651d263a4817702d6060c48947498e9205f40b3891a8e93282448a4747930e267c0b389d087630ec43a3874907721d023a3c3bb076a1d421d8c75f0e8e0ec43ab45018a022af2508ca11145e06fc50d4a21847a25fa50ec1c1128928260b88a08941b06545504971949e288c0e18a6a92db25b44b88a4b037a287a4b8c1bf0382284a4b6ca3d146e070c506495192da25c4510824512a125c6121824112e125b6532896d048e28725d9c4bd02812ec62228474975f117c23a4bad826204bc0d34037806e0fca5c9cb9308ed2eae226838c8867055c268432588660c9227cc4f906d12ea601a83f28147028c0538022973b00cc5ce4ba7885a11da5a9c08b16a52bf657e8b5a9693022c5a440e981d20482356c7c3044a1f1a34ac363072103b607686ac876f0edc1b183350d292e96054812297470da422d4ba18982051a547c0db151e2d025cfc44708ed1abe3578474973b12f40ee814687df0c6c1f74b9b857e037c5ccc46305f11abe3578676972f10fc273835e972b00240374b938cae19da1e0c3c107412e460218b4a971f00640058098971b0c5c22d4b8b8a6217a2578c5f515e12e2622e847495fb2bf454341b5836a05640114b8795e6178a57dc1110592170c57d4b8582a606925c1c4b909ea1282339c6730cba0c7a5c0c33f08411aa606f86a896ff2c3c23b4b7d8b9217aa1cec33707392dae148880680bf017c0728b6a8b1701a408045798b1615e25bdc03506552de620f81048cdf0cd434c40b188ba10941da831b0cdd02be05780b100452dde2f6858d0b752dd629983a296e70a445b8c06702012dbe2c685e2845308a42bc4b6d89ca12825b5c4430522041a5b4c6670cf92d9e1d5869896af03945ab437b87c6116c1f9803506f62a125b2c6670d6e176a5b1c03506592d86299839c96bf01ec04c43cf879e10e423f4b5d852a0ad2193c4330afe0c9c1f846a982221aa25a1c5c90bc91a9617486a4963311342ea4acd88a2119a542c13d0131195e54d8aef0cae2a12564c02d01320044037439b89fa0e6c1b440898112008a303c4d90c0e1a3a54cc4b90b712a5625c850e8d6310ec58e4483887617cc24143e1815a0e8205dca9507c1029605280bb010a022c358466f87de19bc33c84749233182c35046b1823e1ab607480228d5712fc19646a98b860b1454546a78c0a19ca352c15304d51a8e54d8677044d1a661b1838c8d2f054c13146958a360e32349c33706bd1a2601883f28d0f0114210461f8afa2b2208ac4650229118e2318b188baf118c30f44ff88822d0a23dc5ed159911a601984fe874711b41d1416982d224621f6c171153104662348118829704a40a5422788c611ea096c12d044d0536094814c82a304a40a841af825606ba0d8c12b03610c7e188831e86430c44190438f88ca0e3a1f0c3e107d911e6231847888cf119c2eb411d88d2047208dc4690235176623385d88bab119c2ea439388ca0e4a1c6c46507190e4623283908c1f1a9430746078d56181a257c6ab095d196e355865a8ae31a9c2b846638d5a198a31dc6ad0c7518de35686368c831ac432046498c921a6233ac6490d25185633a86148c2319d430846478d2e191a242c6a9090917ee35485fa8d0b1aa434a45718d46) (ReplayFast.packedGroup 6 0x94252834707d60c84310c62109b9074e0e98a0c8bab0a9c11844018cca2bbc34c84010ba90e6e2e1811105920e6a321c5c3058e08943218b3a985f2dfc17d4c2d857a0be2615c58d0bde2d12614c5ef1245309e1778b36984b10f423f4b9f8c962e7c2eb8aef159b0fec5664b3d81de048216cc2d9166d2b7613c8adc95832b0459d47e58fca294433b4af584fa10b457a82f895d30b0c2ed8b3c941709c45748b5a8d131a245054673862219ca1a2c36f068a0c7a611c23b047e265a610c8c511861082024cc191331011e024815f008e108260fc011001201c231acbcb007e2cdc05a46158142185431a4c1d8596246a594c6631651306e1748b3692e725cc120823b14cd25ce4bc823512e530664a5823b13b12d961d68b6497ab08ac06681028d43146c1c8417382e61a825e9c57504592ca618d8374823b044406f82c502392c6625383ed063e196c31545038a0606e2535c471171923762c8828911b90e463328aef07210a0e1418b2892a72b842c046a1930a26240c089908d37254c11f8a2882e71a6c0bb817313c11a6e4e0817b13791a4e4cb893307d62632222c20f0a4e159a1fcc57317a616021dec3bd0d250e3634d86a10cca2c3c23c8227088a0fe41c6497f92fe29dc1208a3087270f8c1f3858087230e4c1c88401163102ae0558a6a8bc717242f144838016002415381c90372125411843d587aa120a59cc43b0bde120242bc2c3023109a6073859104d10bd613882f484d30a2c13447eb95e62f523f2c1110b862ce4113411995de2a6c08c45b7952216dc2598c168d471a8c42b459584fa2b7a213c7eb0fc908a62ca822887df109c1f746e9816e1ba223ac58d0be211d260bc5750b0129460888aef1536170c5284c158586146c2ed4c1384f6201a602c539147d2b4e32b8c0487ff0b0c56941198232046c22883fe9823195c3c74c0f840a09ec17f4c0d84e229fa1c7c677071e199408a4b9b84e22e6a605c519147f0b945be48e78a62239a2edca9b15de17642ed8451147d30262ba84c10b012e7e161864b0ca6118c5778b0f173e0ffa603c27115b9301633b8478980712e42c04c018f320eec3d8432997420ca40a34bff87d20f9c1174b338bda163459985b309d20a4a5fec4e917092fee21682791735186630c861b153619ec5fd4ac7961e2b1c5fdcba708922d02545c42d01b60b2c2c48b9311a211245454bf98b4606aa5fbc0db02352fd61d98af595ea089a5f9c09d0a3e1a9a5c6c3e517190f0614388dc86cb0d941e04bb182b607fa310c65b0d1d0e761b283bd07390e3e3108a9b0cce19dc5d8838e87470cec1d14b2784262c9a340c41501ca1a025f8c20d03652d9628d8b650d312b8e16e8ae291df054c4774be995362b5c06c8be897df194c58789fa97db0eec113432f89860cba547ca8f166211243f84beb8c9218ba522ca4507e52d9e19a89fb0cee19945b341b385ba06ca5bfcb7f0ca52f8657a8a8696eb04d4098826c8fd70b0c3f54361815a2dd2199c33307a60d82592c55b0a2520865928821040a20d2194c32907ed19be2e48be08c47188c08b43a9875219ba5eacb0517a92fa60a9859905d609aa5f3c3bf08fd2f960cc813e97c7025c15a4be18a622f525efc9c9122205d44cc460b8c16194a5eec20b05fd2f6e16e8153042a07fa170c59905c22df25ecc91f0626244a282c20916ad0da6282836897af082417f4ba988622ea45054bd58b320bac2f54b8b8b320bac5c548ef85ba07fa266c4cd02bd1d2624d8497062e1d22471c6e900e2010c0fb48a791c6229c11d88ee97a7122424585ce941710c41fa86ab14152f461598512979f293c4ba4bcd8566144c5014bcb807e01b25e4c9e3128a03dc4864bc784c609ac0758230978b293c4ba8955178708d44b745e98b3217a25e0c4b909760fda5d7c3ab175d1c1e03e8098836b04cc38381b4977f13040a241b3836607f21f0c3cb0a660f8223ac2db17150e86021807081770ed418d80bb08e90cde1d083a5066e0f7a5dec45b09fa14e41b44b1b886e0fd2233c8d108cd210622f8ba68fe32c6c5d3440d881a103c46e47eb857e0aec42047e58fca1fac3f84b25841608244034a7f85862b14228826494fb044415d8b2492f729fc4bd83eb14f92ee60dc8489028d2eae18a83e508412e8e00c83e917452d5e284854894bb07b40f485ea948b1aac1fa4a3b881e2d5a508ca111476070c0de8a44947729740e08a3a96f303840674407880e10540824b71881a2de2134c135026209a23f5c2bb0fd51e9621b8b708dd300fc01680708d670ee41d687a48c871acc321829e80cf039c033828702111b9e37386e900452e4637a86f700452dc648f83f5097e2ea41964439887a030423f43c388720f0c23f4b2d8a360eb42a44a6b879211fc207811e87df11841f747eb85720af43f547ed85821fb2013c175004d162e237858a912f063c44b4a0d805e2832505c43107e5191628d8bab0bb10e6e14f86450c862b1c3598b90810302041cd491d86c629aa2c5c3e5062a110c2c6842089db0c4c48f849b092612342c084430b162dc448e810509da107c2dc49778e2a1d4c284876c923b110c2fa891c92af08944a8439f862e0c541e480ad073d24765968b008e93173c22d451192a225dc11a895682d3125c246851082cb1d240b28169141605d448e4b9787ca))) (q (q (ReplayFast.packedGroup 6 0x307c03886e91876155407f80990086011408f8201177a0ddc2f0825d0316116a0cac43707e101be02b8347029e06fc09b806f126623e4095c1d3127101be09b814f0256015c1a388fb068606fc4c280b51702263c45788ab068206ec0c28237130e15d4016819506ee116c1548231045a004c565806e832b00b404c8ac900322b2c55b4185848a265a095c057068e053c0df8aa5025630e409581d3048a2412095c9c703a6243a05ac0bf0186242202bc14f037e04dc02b80b5027e261205ac057027e02d2069c0bf0086225c0af807101ce19c205ac057029e04dc0dd80b51302066c06981eb125201e425584f103d207b44c589950a7e131c0ca836f06e20db44c78123025619643188685036214844cc82bd05920c2c2b187f28257030c4998995098e262c45488ad062204ac2548297030a1a343428485045e1704290418591f6265426384db030a262414cc3070446158c4cc4297898e22a445688af115600b454285bf045e1a3426b422f825618c434284850362148414b82990ba6114a0cac4ab032a0c7a0cdc137016a2604255836b03da26540ca80d3063d0656263853f0cba066a0c3c30b133102d609b80b511f603260b8832e816b061c2648137029e015c26981bb017e02d44c480bf060e05bc4948223005a30ec0a488af115612ac278811f126603241b5836f01322a144c7807f183e15541ad83530402108412e85e103170a9417840c9807a01e40a48311025619cc18f856f0cb218a42fd8a9d02a203240658747049608ba0b7c02d017e01ec37481f30c6a0e7404c40b5805a13242698319037609bc0b78621153a24a403d86e9007e2f2c04c8441159e0ef405a4187826e034e015893280af053c09b8057005200ac49980d3037e06542de40d3837e23fc4804057829e06fc09b81bb00ae13240698985133a00cc0c488c881a7015c26481bb01a6064c0c389a100662e844d382451269034e09b80570992131c496405782c2053c0df81370376015c4c288ff006616f45d089c707d624e202bc0570bfe058425581bb01a6061c49584dd006601ec05c868f0132196c19840d3826e015c2ff892900b307ac4c0405782c218842558311029e04ac09b8079153a260c346868f0d22196c308832100ae23f401c80590bf6034c49a81871265015e0b0814f037e04dc4c2899d0316015c480498382c212ac26e492d930207b44ca48fd925a23f40c388fa925b063c0ca89808c4312ac3158a1d0c5d17fe0b0832f0956053c0df8137037616f447f85ff06d6188418f48ff83762614017819911932e844de89c7048a24e22ffc195125200b405f8b5e8b7b06ec47d8901032600cc4828ba1121e091447c432f89920d1c01484ab16320fb42848a2c8647158c111419b8d22135a0a7c5bd135e0cbc4d88323026e260c0dd8aa5029e06640c988ff033624da0a7c9b709560d045508141001600bc24584b7126e23fc4d984a90cb218a40a745bd826e260c55289b7048a24da254c02b0b790cbe09b8983065306ec2344323826e260c191832f03262a9419489b6865f04dc31c8982829f08fc4d6822f049609644cd803b099205c40a74329919224da191c137130606ec0198aa1037604dc4c18033064623fc49b819b13622aa4194832e833706ec09b8983006626ac5d089b7095217fc32e86910336232245ac4b71555066e0b081890336266c4d984c9068e151c26d45ff804a06ec09b898300662e844db84a90b7a0d1c2ff89b2864704dc4c18507037600bc42289b3094628344d58547174226dc61e81610316266c26484d90d1a1a3c314865b177624b405b803f116a01bc58d836b065e24dc19189b0987b06ec0178aa0941b04dc4c181bb141930ee02080fd00d918d60f7863486630dac18f413783820cc409b89368663070419889b70b4a26e2198c507048e0cc25e0c2a9056904de09b8241170326240e089ae954b06ec5564a1d8cb619d418f850909b50cc650e8936865b00d41968aa506610536264814c8837106c2d949bb8c520fb2464c245135d22e60c985b49167125428a4693916a06ec45c889511662324349815d0a29232645b81bd11551a4e3498939037a24ca349c4b90d26271c12389848d272f0425d84b9037a1a4c3d548b3917222540dd88b51166260c49b815d0a2a12e412389b691732e7445ac1bb117222d446488c7136a06f44c98033128a2a1404c8ba10032280c5c0823f13a522d60dd81c3037e260c45a88b300660264542801917422e044dd89ac97030aa42bb8230937724dc11f89b6917306ec4d589c3117222dc0e08985006602645428019127200cc4dd8aab1742122c4e38231170130e612289bc937724e401982a9174226ec11f89c696a7038c5a981028783039c1e04c378586176a336c02d00dd0fbe33683ee985b038c054811e97df2fbc17e466d8cda19941d44b438bde16345a14be197c230b261ac29100c130ce15b8ba482130a3c030c443010a022c0848061147703845804109947604222fec1350262098a0a6c5fd0299116617780b30bd611641d2841d024916de2c8828b088616da5ffc46f0b92116c17285c908262ffc5be81e705590f9e1f38230986307ec2ef81f68e9f11bc3a74bbd81ca1a1a5c0c23f1375145e1a98045067d0e061c085168d03038434045dd88de17745de469980b601a407e8b8087d7) (ReplayFast.packedGroup 6 0x1bda12fc25f15ca1c8a133c58d0bda2c3212fc2b904f22ce412f8af90ecd097e100875c84bb0a045ee4231844a0ae45304201886a0c4c1f941eb84fa2f820c5c9510a2208dc11d8a28829f0a3c276411b88562cfa08bc48d092e1432084c15d162103e625283470951037659d86b50c7e0b1c2c480dc80ef116c1bb8a84809f164427482890b7500960f580f9105204243de811b100e0a04012882500ee045c410818b0fc6036c53e804f104d046e08d882701f220a4012882502121ef4144814f0b2a1f8a08dc0f9105204243de8025104a09f408b8289029e013c3f140f981f20abc41340f981f220dc3c68025104a0b5c10b82850be20c3207cc025104a0b543f18afb08be046a012c23101f220cc10087e302121ef413a8024846308043f181090f7a03e44198a8b106e0b1415f882705a220a2100c18b03d703e4419418b831620a45da878c8317062c15b8ba50f19062e08487bd00ee20d457a83b90235037606e822515fd061e2c68b7c821304243c6405780ae0a445674109830e20a438a87110211061e0f58201030e20dc07c88330e2a1c44489883108ba10945c98acb1049061e0c58186845f30dc5754187906a03e441987150e2207ac489883108ba10941798b4f0fc62a1c3418655030e20dc2fc82c3172627bc16e8824830f110c07c88330b920b942c685eb0a6e14e441783b3045e20941458187151a22fc4ef85170e9d08be15f827104ee2dac4ed4201969e1f8a0f5c0f910661c4438a81eb0fc6110c5a941eb904e1c5438882bb03d62094489883115f2019c60941eb904e044415d871115fa2f6441840678886019a0c5c58d0bda062c5a2882683170bcc5ae407781f220cc13e818b0b1a17b403b8025161a1f8a0d8c5ed1715062e41b80f9106609f408b882515161f8c1608af5031620bc1e28533016620ac1b283b51059062e1d5811b8f1a023c4164117906e045c33f87e2822f03e441982c3004903e63c6816d08760f5458e8835105a2b5423f882916720f2441b882f01f2146c1db833512362d943358667104a100c31286b70bb211442e1882705be045c3f140f981f20af441340f9856e2d0c41b80d10bee20a416182c10fc60b7c41240d188761202050c2850619013e06d842d0e2a1c442c68a3f0a6214e441a882f0766089c33d861b01f2035c0d88b07106100962168a8f01ae20c406d861901f6013406881b1086a2b8401b831903d60094403818b10521e3410f8bf91479009621680db0c3203ec54780250e261c3c029804f10560c94416845f108219dc33c8a9b0cc6045c08d844f021e12bc3098375075602820f5c42d151e035c418843501b6186407d804d08c6169c0f5880700a61e344158325078e20b4417845f10820eac33c8663152507ae14682f9105106c606b8831031b10d41fa418b81b610b45cc4187830e039c13e87bc830f2374609416f81c6047a0b6c82b07a21e320a7c0ef0b221a9209bc27d16a900de01b8ba08217042c15640f78ada2e0c2b540b595ce07f203cc23104cd01be00b802101e62eaa02cc2eb05b60a4a02bc0e3023e1ba408140558962152c287403589ea153c54a4029826e015c0dd80b5056a0a540a78035037e26145c08029131a24cc45788ab09e205b415481a3017e02e406188fb1252263c01c80f7004a01e402c81b1132a18cc037860f00a905b609b8057006a2e044998237130d02d609b8057029e06fc0c3898480df05b4117405980f20e1c30a81b080af00d4014832913ba06ec0198ba113e6091449f40358052053c0df8137037600d4555813f098619a201ac057094626144c68035031601644c7837f013201fc03d806f053205840c6898109920fb43178675016a0d0426e40b586561aac5898a4507be0f642058555074901be4c788fb06aa02d202cc18b006a22bc455805911f6067c61d806f1302010c44b807101fe0d44210825f099901be0cf830702de088c01a8c3b0a8a0e9c45788ab0946134c278850700de1a340f5834100ea01c407f8bbd040216842b241eb8992135a037c929007a132403c86290c621a140a881b100de233c4ca406f852a14c40f8898b024a1fb416282b90fed01662a284a3069201bc494805903d6260412e81f31329097626384db13761a3202cc17100b101be026809b00f200e4037418b894602fc05c80c311f624a44c7807900721514037c06f132a0e1c279818b014101be47d8929069201bc117c1ed130108062a9899880df13240b884db122e2a7202bc057132201bc4c6418b8c92185a037c985060e06840c5806f0445068e01a8ab11509062e25a85a7011e0cb202bc20108d226fa014c14f037e04dc0dd80570316068c0148201116a2702100c193027d00a601484ab09e226144c88307034208044c783450cb218c40378223017224a403c8b5d036108062b080c30445068e02b813703462e044c88319126608dc4c38185096607a62ba89528347015c0cd81bb00662e844fe89e1048a250a0cdc1bb1169062e02b814f037e06ec0c5819b12022a9c485419b837621140e989c0831704dc47d813700ae26440dd814f037e26140d180bf0316061c111418b80ae04dc4c8814f037e2614037c55f1331015e0a781bf026e06ec02b8341068e0d0c03780b5816a04fc0c98199120102d645588af130a23ec4c78307016a067c016822300ea)) (q (ReplayFast.packedGroup 6 0xda2078c5fd01e1050e2158bec824f10b4598405d80ba2c9a08dc59b15c504660ad826a8007172c1144001800600040a58126822f08ec11f8a3081eb11c422d8415024103661d587a6813f12542448580801305045508489001206e203cc75100f215042a189f880f3270c29f89c080e708ec18c406f9642107c58a401d8a721162007c00f00de00740398b390e6101ce00e80730ee50076007801d152e1db200ec6cd092e1744249853d0a761d6428d800f087605a458e808d003901ce615800e80a30cd4119401d92ee2802007c76700de1cbc3668b4f052e1d4c037872f052e1b3400e876d001e1d642c68a3f0a320b441d5873d071a1414010c2b10049003e3ac86f700de125c249853b001e1cac3b78021055e1ce2010c3ab08be0b0c23c8b9f0cee215c32b809b10a2008436f80510e06084c477405185020bf4101820503661c32010c2dd0b222ad414583c111e209ec381400f892e124c29d87590dee01bc0078021022e0eac22f84790cee014460a877280a30eac22f84790cee199434a809b0e4a1cfc32b8719140214245f888288043097c3ac400f892e124c29d86f70ee61d641d5845f00de146c23c838d0cee085c1c8865701361c8c397800f00420b3c0fe81ff036623bc0da89770e2a081c2a4401d8dee1d6403782970d9a0a643a180790402119400e872f061a01cc02887330e6a1cfc38c83350856037c1658589175e19dc54d840508962d6a028c773052e1b3414c87430a7a1d64028809f0e821c6c22f8ad2813f0a643a189fb0cee195c38e86d508be27ec33c86630eb20c4c48f871f06362a4a028c2c30a3a147c187842d01b62a2c4688ac70c32089c38e86bf0e361ae433b86790cf60d8c22f833508ce215c1ff86630cbe161404f810d0236014c0284073861a0a6429e80d9085a036c03980f50286089c33b811910ad014616b805106960c745f941438eaa1d345d783350cee2a6c33281150233026c5ed40f581b603d43aa874d0e12117c0298281150503d606d842d061e147c28e82c311a2089c2318ac70c3219dc33c867b0d72215c1ff86630cbe119c04d809f013a0e2c1c48449021a161407a86ff0dfa1af416b811b00a21a9c18e834a81eb0a0407d82fd00a6080c10281b30e1501ce06d842d01ea003c24680170e661cd419a845f175e19dc33d8a9b0cca197c10d811501362f6c0d986fb00e6050c029834f150606040bd891481b30a64007848d01b21ccc39a86d908562ad4073828b175e237433d821b0df6197c0a2817911e60134269834e81b30c3414c800f091a005c06c86db0dca27ec16186770232086c16e809b11de06cc36880730da6050c1028bef14b229542ae826081b30c3414c8ab5051603643aa874d13f619dc332891d01362f6c384827b1181036616180e70886164418a82dd1841007623a8299003a0abc393401d88ca0cd421582af0e521cc45d786771536199448e809b029e1b5c06d801d056e0b4c5a0871708961624202401d8442125c00e80d903f9080614c832b061a0cbc157822f0e821d34399845f040211e2117cb6705b608bc39a432f85320cba03cc2990e8601bc3ac8519065601e4197c6ef16ce1bb203cc29900f21d0428c874300de0b6c11782af0e6908be4fd8201986e19da03cc2990e861d6415782010a320a6429e832f045e199433b8baf171210ac03c422f8a320a6429e83a900f214c4117874c865f1ccc39b83a916d22e22195c7290e4e10ac1d4866506550c362c685ed0bc50b6e3948b470ea90b5e30384a709460dca14bc08f0d99097e28d877284670b04322418b89aa0d3a0b2c23b1311036615981b8817b02f40fd40bb884a02ea03cc75b05321d12037c6cd01b208cc3b9807904be01ba079c18b12a208e411e869a80df023c2c685f108de0c4c00780210926123400b847505b6085c5da88e5061a0acc142828d12ee051c079806f02be2edc5cb8435087e16c41d883d702ca25ec38040d981b21cf2119c0d9052a08cc16b86eb0ba20a5a196c3e50e910cae33b8bae8467003c010801d002e0b5c119832b176a2e42195c6c305aa1b02119c0dd04650b5e119825f0ece0b24088842d16822a6c31286770d761d6413a82d7044d08ce371807986560a3c14a8021093601e412582330626003c246891f0566051c2c0895686570cac06c86c680f30cac06c86c706560a5419686c3051e126c01080e70b2201e2196c2d30d850cae06c814f0e790c6612089ca83e307c42f2425f81b22b5439e40d984be1b8c18c80d908d62ad4391431981b20cac18c825f065a30a43548772865b092c21d846b00de163435486e481b303643b3432b81b2097c196832b01c6047c05486c886570a54195432d852a1b74195c43b08e20f9424085ef0e910c663ac80d90de2097c36783190de6005c00e800f004211ac55a86e705720bcc14a8497092630a437c853b05e2146c4f643198be6248a06cc31901b21bda190c27115f10c7e15e827481b30c7c19087730b16036456b8a9b0cee2a1c189891f0eb90c8615d87590fca0ecc16bc2d70ed90c7e12f86e28633097c18f83190dc50c7e14a8297892e126c14b431981c6162a16bc759075e0e9c5b6874a85330f4c5b6425f84be0a5424b849b0b2a1bdc14bc5cf14d5046e19a83af023603ec1a684a70502181a13ac5c30a36176212fc25f0b2a) (ReplayFast.packedGroup 6 0x309457b83d1079203d454483dc81eb20fc425884904ea211a074c7ef0fd203a411882910fbd02ae17c864b14a2195c41f40539852200c44883ff10a1001607a85f3000a014c05285ef0155014632586510cca2bbc34e850510f621d40288848815709f45a782b1004a082417f87b30c960b5c1d38b4d013602cc05542e785ae0e9c1e183d70c9602ae35087a8814b2d3c3d84053800a03d402985ef08d60cb416b82e707a202ac3588c33063e1dc4052431f869e0c7c3258b08863f1994577831f10b20edc42d43c783ae00921dfc1bb05690d3e42e85c315ba2c7c42542e78f6604ee3c885c315ba10fa029c00501ea17cc43185ef1122170c56e8b1f10a100162f780f5000a17cc21d813b0562009410482e7100a036c13e87b307a22c7423f83c910f221fc28983a7110a10bc02985091046084c4e142e7856200942f9843b05ce0f4458e847f0792144c1a787f90ff61ff413e8bd70c160eda1a7c20901b60b0c57486230a36114443d8add0a12212c16e89ea85cf0b5c119c2b1004a08243c28ae90882146c3d587a9077e0f0c5d4413b81ea0f1c21d80f5000a0b5c1d3813b163a0f2413e823315be0af42e187fb0ffa0be428d84010c9508ce3f7885d0586305456d413b87de1e12002c5f308d61da43b5880301b617bc44882c30b2a218c158802504fa0e2c22082f914fe1144086810f1112192c326864f07f616142c48587069e0f8c54d8c370c76186c07d80d517ee2c4c11980390af6168c2d282d10c02181400286030d2204b4124813b0272182426c84ef14e103d62f985ef0fae020415887d5004a082421d80f50f9a0f9c3bc83d108fe0f243e587cf076e246459640818fae10ec3ea87c701020b9c3e6844b0d6e199c3bc83d101561f2c1db87ce88972cec33f87c285cf10ec07acb1d0ef102063db877907a22c7423f87cb0f9a0f2413a87ce80df1724173806f01ea02040914441858609f406b838b08a20d3a21fcb1f0f1d103e090840f08fd10c6014890c8763121c1d840d981b21eb21d8c4910a290d7e066822a808b01d45a5843f008a0d7a1c8c41d09a100460088b94839713a40e543178b260e42020c0410d0d00be0178bbe83e316340f88b6e862b126c18b83b10629106e0d98580881703b408f439189a22e1a18ac315072101560dd805481b303643d044058376144a09bc429026d100e17c8c370c950ffe06f8589181902660dd809887e700b45e542238376088a1f8c2bd0efd0fbe2ca879087db0b241618854873f22341cf887c8637151c251814c8633122c55c41c186360c640de81c087d700a44a24195891622ca01bc43708d200dc0ca41198b3604621f3c7d50a121f321f2c8710a1221a21efc23f048a095213ac3b7164609d21eec85b10b2307442e404f8bea013a1c6c20f07190f5e04d8b4c8103115404043d58a521494297800f09410f4e2308b2881a700b406943cb88321a0205ac345176202d21e3c3c710090e1e1c381d88783000c1e043c78b2a2192189c48709120c4a05ac34501690f1613887e88717036c1c543c1876228fa1a7c26505f2100c1fd869e85df04c409981f685a3057428742798a360fba051c00f0145049613c82d081d32b0413b401d85de0074074800f069d0076177801d0166107c09243bd86ee116a1dac2710f850ec629c800f16090ea63f782b90fd10e9615f8a0a87470ee42a4418b81b629fa029c18b00a61834330439f8a1200921cec33707b9089e25b822687230e94007438d8a16159a168c2c1085a0be456e844716fd01a603482d0871709f45624275859209d20c5c42f00a6062a167c43d059d0e2624c848f0c390dfe29583a286eb0ed44fd4373801e11b45c64371936e265c0de89c681ff03fc34c42998532299c511824314d90dbe1238a4c86db2274469823f11bd0dae46a889f047e23821b4ca07048e252a14cc299145608f453b4365862a0c5c00783cb16c10d1e205841a868b14cc007852686370d144a742d3868e0c6a050c2d301410d6e01489e2869f02bc091431b86362852135cb7104d50d36014834f069a270a1a7c02913690d360de8992837300bc4228ba10b69051e0dc8483028d0d2e01b83f086931644597826a868f28cc50781bf144d0d1618c81bf12a90a060e18a4f17862f3a0d5c97305022562035c06b09d606aa1a1c575178d0cc6281845a865f0cbc198896704762922198c241046a2592197ca1514ca253a195c24712ce06f44ae431d92fe0c74121824512b10c764bc8247145506e6244848b16b206e2116c22d0456125400c81b8838307044b4431b942e28e218cc95f12b6070c4a643138a7601e2187c5370b2e28fa186cafb08ba1eaa17ec48f093a160216dc98f13be08d44e742d7887611fa168c441078d0b3e0718102855b1724156423184e208c214cc235047228c2127c9811316093c4c3429782220aec2eb82f880af110c02b4281945608dc5114269886a09a42bf85b284d312d425983f084c309a43904071801601c212fcb070b4a17a2119c57f162508be15d82bf107d08a61f483e682c7058c0b588da844f13042dc4201819e008a0ecc4cb0ae22fac29141b589720e4a0d9c3e308b5060615080f282f70a24116417985862e7a0b4c4310d1102ee22f80ba80ab13d402a414f83b22c920a5c39f001d020622b8080828b075455340838106)))) (q (q (ReplayFast.packedGroup 6 0x7c39680d30dea02ac3b8805305860be413e827101e102ae09981350155034e1718ba50d95004600f812f00221b8461686ca802310b413e81750e42034c07782e90ee22dd42e182bd002104be37a859505761b840bc826081e3098437040d38b3204c409a82ed01de09b2006c00d0e75007e0028762801b0034182830b056604cc098801f071207e200fc00d06120c2c1598025026604bc09a801b85a625b411b81c0801b034c14680d3003e006c157812f026206941598025093a04cc006848f026a03cc4a984eb0d560e0c047896d044a1b12069c0d3003e1c1409882b3004a04e409a812f049d007e00f80d3860204bc09a81aa803f1c8414285fc8037003c24e8499003e003400d848f06060c1c0788721060e04c409a80d2810f021c01241ef8c9e186c3258aef15362d045668b3083af003c61a41a994a6290c0df8a74811b0234012414b841a0092076c2c10641003e366808f0352125c246850d0d9a023400786cd011e052c0d4849f01da25dc2fc8a04801f1b34007846d093e03b4157832c8297052c36641a986ca1b320c7ca13143608fc4a741758572089417c864b0ca61904587817508ed000e14480028153014c16182f88007000c20680a88307109422e84770cf6186c09b417d857605e606f8271158505de2e18c0682eb1124223829e82db0cd41d7842b01b60e3c4fd416986a20d5c21040e981d224f2051c0a303f905964de818312090556234834a8277039c13540a3815a028a093c84910b6037443f410b82ca042c47d8183132104663f88126821705940bb81751215042621680db16a22e9a076c00f015a03b2038caa300e2041a07ec987046e262207ac1190fd501c6009807081db123418a40e9848624ca069c9e713b209344d4406b852201aa068c0b707e502d617780b4819b0bac12f40c384860caa060c1b502b902be0c780d2815313842dc40a58166003c05740538586014a044c0a9011602142054081865a022203bc1ef03ea15a2029c64b02f22a6c5778449088e292a028c0b30f5100fe1dc87cc802f00a45024005800a0342008c58304c9001e13e82c30805001600285f7000e005c00884390f91005e2f980170bee001c008803f07a22ea201fc87107a217bc16b83c90185005e3588011800e17dc3cb4007802217bc3d980070023001406082d6800f001c008803f08d600142fb85d1087a005c1e18acb17ce05a417882b50ba20cb401681d7039a076c0438051080e04145b88bbd01c20d7c011848f093a16040794051805a0a444714017802e001c61280050be601441ed8355123e0d4c1ae8065001e17dc2e88011087a11ac565842705e2014c0828b710b720fe417e83ca80a703f42d085a5084223dc11488a3047e23b200bc5f3000e309402883db05620d040b68011002d014601f85f717c500fe15880070be600440128017959603d4029805101d20f1200ac0e7050e0412008c0110f22170c603867f0f1d004626780078ba217cc0038011010209d43c8878502220e2a003c005000e17441e7801102760202008c5f300221de416b82330f6100460028007079e0b7c15880a5002209f41da4011868205b4104801105ce0bda008c2c10f1d001e00380170cd9001e3368011000e005401f840a800b2b5400285f310e20b3c1e88ad500ee09bc00280cd0bde0b5c1e481010f922ea4061c86d01ae030a066c6b1059d030e439886d10ce21ac13c886880ef17bc03b8ad5000a17cc438407b9846275c123898680ef2b5400280ed0be6001456a82d71052042403b83810b5a1e5c06180cd027e01ea066c00515aa01dc2f985ad05ae0e0441482b50f2e0f2406180cd06262aaa066c07715aa17cc2d682d7000a169458987970186069c04783d116f60e042628bad0296168421d80cd05460d32066c08f079211ac0ab81550b9a2d240be83e917461084066810a82fb0f441e4833e821304241f2407b80f6081c40a4165920227040be898482431f6c40b880a80f7205452d892102fa286203bc07700f62b540028ad901db02343cb407795aa17cc0768005056201ec16b812100ed033e1138aaa80ef10ec1588829054a0a8c150846b00ee030c3cb407786e60b4c0978aad155600cc09f84e50eae06a420f841302aa033c5a4807682430b5c2898109879a1e5a076cad5000a21cc56a8005056a21543fa81db127a05941cd407b95aa00142f9846b055a2cdc2078121024611f420a841f05a20ac4084882900f61cf439d87c901da2f2404a83e485a30ab456a800510e62cf459b89db05a2215406e884285a31f1416387c0859f2b5400287968213042454c82d0855b0ab456a80050be610ec15888290f2e2c7428983e513c50ab656a800510e6276c1f687f484eb0b0c1f84231811a0ad2055c2e50559001600282cf000a17cc5468c25074e30a402980ab0ee21dcc4028853057e09c411882b1004a082417b864d0f662bdc1e883c9122621fc43c888511160d8c1e9423198522a344298271100a037c15f8ac310c902ae54680ab05620094028826f020103a6104878f05f6195c325405181ea082461283a701d20bdc57b83d107921e9402840f585820b0c3f440518c9619340288aef0a36212c43d887711022bb422683d281d31e1410482c305ee304432540ab951a30a421e82f3084e0bc45ea80e901ea02ac138878e81eb) (q (ReplayFast.packedGroup 6 0x9ec10184350f861eec010820902aa2ff43ea40bd82ba12ec07a4047804217b433781f0807f011c01f80bd018a1f1c01b800d04fa01ac05482b710ca218c41f885b10821a0c32a825d086a033440683f501d60a245518696818b00fc3e3818310bd02f60478790808f00fc02380bd0586219205ec06b0f8d011e17983bf0362011a035c42d01b609f45cc40478bda00dc1798005107a1efc02381831075011e006858d160617140fe85c7000a10d41348b7703ea0f541498157049a0a9410e822706720cec2b581cf03ba01ac1ec403782fa011c01b802104e2037c15f824b17f62e6c57c82f907f6192c31e8255001a1ab442f8bd90f2101ae05e81a6808f09c406f82bf158600dc010803f800a218201bc037007e00340358bd903f616342378443018a09c406f82bf04962d1c56882e5061e075c60289db118603fc0238ac505f22be42d689071346112432989e9161e05c423c881d0766206a0fdc037007e00345ec8271018a02a415f8af9111500fe0628bfb018a09c415f81fb15f200fa0fdc271018a02a43eb403f83f61f44179824b007e17b40f8403f806e031413880df057e1f5456282f90892194c587808f007e11e20fdcbfb018907c621a800d08de0a045b78b330a520832035c2f3077d00de179806b0502031401b83a5089209c423782bf185e2be4211826b0f5501ae0628037057e0bd402987b2806f0314104803700d609c406f82bf17f62b0c3ba8b470fa901ae1388bfb01521dea01bc1f1040a080c0628271057e2e6c0548af908561e2c3d5879b006e01aa0f8c2090f620bcc0fd41ed886a08341fa40c587fe09c415f82f3000a223c1df828105ca088444682090f5e061c159853910fa10141568883075a29bc52b8a7903e216b410981ed018a29ec40f8a3502e22492159c005011e1eba110c2f307fe001444781fb8502239a0bcc1fb054607fa093c42d0d45039625e80e4811300340444067811e1fec43f800510fa019c4348179055e08843e681270bea0282033c05305860be413e827b04e21f3440c8067109106ee0dd832281b306ec06c41478376051a0cac1bb032903060dd80c0812f06ec04b415583760552012c2b300490ac60dd83b0819f06ec06742ad83760e7a01bc1bb006d0a961c68024837306ec0dc422d837608b214fc1bb17810a660dd8aba806b06ec01a41a38376068a147c1bb154d0a360dd8aae850f06ec555428183762c2a13cc1bb0a05089e113802484eb06ec5dc426d83762eca135c1bb06f509960dd8a9e83bb077401241df83be00920edc1db004907360e6802483ab07540124093812600920e7c1cf004907260e48024828306ec0a0421d843a0092107c20f004903d60dd851481cb06ec287409181220092066c2eb086a2b841fa84bf019a15f407a408190e217c4157800d11d603940708419051e0404016808100350986401825f800a309c2fc400f93761962001c00f000503d600780f48113003c044424d801e0c5a05ac00f016908d6007858e8403003c10040cd801e033207bc00f01ed08ce0078b06844f003c222421f801e2d2210bc00f09c10836007861e83fb003c23d41f5801e2bca0e8c00f0b99069600784a08047003c0114185912a05720bcc28f00c3003c006806081fb00142fc40e981d203f4120818481fb2794123898880e705e403980fc82f324ec49e8235126503a6074894882eb12e460b413b872e07f2061c0c3026b0abc0e840c3973a04ec1598135152a0acc0128175130a26f4061824112d505d6159802502ea06f40bc80c3148105e60de8241018625820bac2b3004a2624499824506e104d627b8489173a006c1c1837d02760acc18c8025055e254c44a813501e504ee159813b04222eca09dc2b3063204ec601830b063904ee00d838315c104d6114845a82630c24149401b82620acc012802900360acc09a8489155504d61578abc826708fc4f2400985660022098cbd1140a0acc00d8aad026103be24a895281a7034c0778a63047e29ca098c30917a2278c5e88bcd025f09144a240ef81a6091411b8a6881a725f44b7823912e902be15982af01b1006e157801b025e0c1c18580af17a60c72057c12f00360acc057821f171e0c2c1838132815f04bc183830305660094077813901a602bc098413395460c72098c2b3026204cc05f852c815f040409d815b015d04ce09880bf169504c61838bd1056600940148bc90f7504be159802501a62f441a640ef97a203bc4c940f1848a2842077c2b301a600a401240d3803608a45e882b3004a2af424a85d500161c1c06c82171125006e5e880d301de006c18581aa80370acc00d802481df0acc01283070699034e07780d305660c1c5e8802511262af424482b307260362069c2b3004a2f4409780f103ce079454f800501a504be159812f026204cc11b88d701b104ce46980d882630acc44e80d8825f236446a8237113d03c6140832e81df0acc07780f0822f200c28487fa81e30dac1b680d881df0acc0128bd101de03cc1848971022e2882077c30706160a62069c217066e0e7406982da8013084400440d9953e01f419840d381b21acc06983b30f3d034e359879c8183030455d4011805227d2006c011001902ae216827d0ebd025e1f181a280af038c23883e3086e2c6c48f8acf0206015c2ce8168803f025c01240118022) (ReplayFast.packedGroup 6 0x116c154807a8147003403f808509f2022c0ef8b9d032a102420c84170402028c2a68a370689028e154808b05420a9c028800d01460fa444a845a80ff01440ef800d0a660f841b080ad011601fc20e833d02f2065410082530fcd0376028822280df024c03783be815720e403640a9800a21ba028c0a9041e014409c802b1326156c4cc40a9842a04fa028c0510436085402782670f15014610d8219042a02a2027c0ab009e0b7c02887848157013c157878f0f2e03d405581250ef102ae0278051162e1e12028c04f055e001c3cb404f809e1e4402881110c861e3a028c04f0f1e1e143c8805101ba1de416c83be80a31e4459d86b9161e1ad431f8643089e112416382250b12170c07a81df0156038c59b816f160209bc12a83fd0d5e0e9c02889c514121ec43cc84e700ed02ae012879101ba05dc3bb404f8f2203ac003878501d60af407a804f0f5607ac60d8778809f013c07a83bf00ae1de4055845f003e1e8a075c797009f03d43c882d50f0a0c3414280f505aa1e141648025050610d43bc815515f603ac093845f0f121e8c0278325180103d600287ae81d709fc09c8a25060a28aa043caa503a900ee01d80f48047021c011401b8036009410c8404803704d4012801b173a06d40c280d48037006c5ce8309007d006e00d80ff036a035425c80eb02ba2d8c20b8af081ff2e7407440fd8bea030a020c04100d9012e20a841107d2012a04cc02913f1006600c800b013103ee25c838303d103d60b5831a81df08bc1d440d981b20732075c48901dd030606081de8197032c0dc40db828e072206ac29903bd0336071811f016e040a025c04b0045032e0cc8c3c818b0aac13c40b994762ada054c0a90ef902d60c780b512ca08f44b540b584760dba03dc07b11d22522054c0070f0d02962218ace813b10841f480a4812f096412b81f88123091c4a0408388ba0462033c7df000e205201fc369133100de0028037000e025c1d98780807300143ee8007102500de3ca83b30f2500ae01580b9007e0c1c1e3802903c6023c091821b006d00ae1e38029006600fc18381e103ca088c29e81e303ce04fc101806701520a5415582a7012202d40d180831302262c49989950072261c4c6824f125204a406584ef099618dc188802b007a19340a8862b0c5a18bc25786470c92148c04e82cd181e1df2041c033027e0f1c01481e3007e0c1c05482a701220aac05a845b03c20794111853d03ce04e4062823b126a251c49384ef070e07644a0838506ee020a062c139005207840f282230a7a24bc4ea899f09de0e1c4e781bb183102a609f80a901b208a405ac8ab113208ec45d40a9915e231409c880e807f0f1c0148033027e00fa019c2110065025e0028783000e1e52019c3c70052079c0f1803303260a2402983bf042a061c0354091915e226c11d88bc80d700142fc804880a70a9c1164033878e00a40298033007f078401f403383c601f40f383c7000a2a9401982750b6a08540c385f880cf07940f1812280a706840c88145007f0f1c01480e900e615d4153822d0452078c5e3841701b100de1f28117000f00fc0038295006e0bcc1df808d0f1d00fe0038acb0b2a00fa026c24507d500fe3bc8067007e1f5c0d887d500a60134003845f07720a5c23c826f04f619dc5f487ba80cf00fc026800715f6117c029c0910f9901360038595000a1f4c5658066808f155c07e403f800e0bcc14a83be8073071c0e281ad0051001e01c8acb000d00e601b8053006e1e3c01c8021000e00dc0068bd9109a00dc0068a870d0619540eb8c0f101100e63c882f30461001e01b803f000e011c4268039009a09f4054842d008e00844458abf0b3217b4602888911022fd45eb404d8fa2011e01c803703061f0c01c8021150e1a0c32a8c0f008e060c16e800d0fae1eec1708abf0b32054c29a828904c6000c2d18c090ef2084c5c24047950e19dc0c1845d084a00dc16185db10ae30bc28c87c30f76026c10188ee807300144438021000a1f4c033800501b609f409b80d70852186c59a864f04120be444682c30071001e01f8007058601ac026804700730014337888e800f00fc035804d008e001c00280470fa5001e13e82f90c962a6c5fb809b0c9e186c326863b0716043408780db006e001421a866f0eca1d844478021000e062c0f7851907f6161406a80fb07ea00e42bd86010c0604b4124813917b6207a035c04700cf00dc029c005109d01360238037000a213c00280470fa6011c13e82f3004210d40aa8005001a063402685f904660b82026c00513ce26641448139103d011e023806b056e09f40548053004201344488bd70f66194c5878841011e21fa026c04704fa02a401b806b056e014c4298591086a00340628ae107ea013425f82a903a2056c08d84df07210136023827d015201ac15b8053086a00840068ae107ea12fc2be804d110a11b40d9809706ce02b41bf81a4809b09f4054803710a601ac15b87b301b6044c10d8067016a117c42083ab0136042433b816d009a2a6c3328879022a139c19940c5886a003457083f5097e15f41a2405388de00340c3830f03d9011e02987d7006e1f0c179800d008e1f540628653161e050c3e583270b320b8411983c0818b00841f1846f006e1f0c17084fd0b32003460787bb0466000a029c037058602a402982fb04de))) (q (q (ReplayFast.packedGroup 6 0x3c006800309f612f413680e503960d1c009400f80420a9c1558579036e04fc00180cb001a085c00785b503120042009c345046a10cc0d2400f832e22e2005c591000607840f1826306860d22002c01d0006002c2db80e705162a442c8800f000a110c0068a8d17b2247c1ac803100e20e8414e400b801e001400e844300262f4c157802101ba2adc0058bbf054e006407d834c80272f4c55b80e100260a84153800d17b2305c081848702be02fc00a401d800a04fc00dc0030091005605b81f68023000c01d400f800a04fc003c003007d00162218003052200142da8b2f020e067418e400585220404001800501960a442218015017206aa002c05f001a018c0028b7900450016010829108860152001c003061203f400183090616009400280e900e60d3444985750baa0fa40574005954a003c05680290021000e0018005000e2a9400780ad00522e74008c04d06b5003e063800f129208dc4eb400f8472091449d40058006076c0018005033206240238329154a003c056801b173a004200dc01b128624d447c80c9127d006e067801b047e269c061890e8037240c4cf80c9139900464e98945047e280a007caa50652011c0148b9d07d6026421889a5140627c400780f8800f076c001c007039a001c01080110452077c0028003003e006c2d085af051205ec115835f092a15dc0178003003a011c17885df005500be0bf842108b62e8c1cc813a8037001c001800500420044023801a805717b403c8032803703a45c28bd2802300ac0394007800600bc0158003005e001c45588af077e0a9c02182a91566101406086930ab2006c008402f806e0efa003c0070057169403d4007800e06f41df82a70b4a00aa003c003130a24e41208247137a16944e34005827e00740338057000a000c023817302161694098805901a201ec12c81f703fe0a9c28040058006001c01e80570262169400380050bf2000c017813f069a153404b807a805f001c2d283bf054e04fc03d40078006007402b8047011a00bc3458035007204c42d08007021601d4018806d187605640b381691162058c45b4007831a001a01cc68b01d100d6017868b00ae001400e81df0bf2000c00680470b4a12fc0b98039004201fc003857d068a15a41d3805d102900be02b801d0006011c01a85a5008a27840258173005e0592022c04500972b84003404584f609fc3e44035839a015c1fb801d000e015c002808d0bf2000c023809303b6042c05585510089001e3ef80070f7220440308034807b0efc31c803781d201cc1538043112a03ec060403581ae001c04180a8806721c40038802805726dc1238936802327dc048898e80070f1c02880050bf20efc01981870a6a07cc2c68c0503ce172452e800d009603740158161002200d40a7800306fa2ffa008c01d077e172423780470132231c49889a5027a068c2ee803d13e20ef42538011006e0532025c1f3010a023c04580bf00961772019c3bf0542013c019802b178a169405340338c722a940c9803301a5013e1df80050ab6028a00ec01d009e02243d9404f8112013a030c7c904fe205202dc379017900762f680050bf2003400e809500dd015e0408007008e001402b805b00c217e4130858d100211740328b7315961f7c03b8b8908e60ecc3fc80690ff901de10580070fd2001440086830cfa195434e8277056e03bc0108b7d011e14643fd811707450196003878480c3015c02d85ed1596001c4028007000a200407687e880b7097c22180cd162e016a02bc00700ae1ffc58d85a500c21e1202bc443019a015c3d5405b82de038c59b8471088600340238005077e077c03b80b3014a040c5f185a107b2016c032809c81031e5c0408873000a17e406d87f510de003402384ff17b22b2c433886d10860b2c06f8589011e21a405d80b106ea2cac1ef4081800a21bc02385ed01021e5c04d83b3077621ac034886681371e5c565884316e62054139800d17b221b406d87f5000a21bc5c48677153618f432080eb077e21541628225023a0a6c128809b035a05240a58c3081d700343cb8bd910da00144378b890cfa1a745b988150bda02042c68021040e023c4348c0b16ad036e22180cd0f2d033e4fe823f13a1031e4e581331279030e06489f2815b0a9c06d40a7814e02b4534823b12f902b6123823d12dd029e5178955047e287a026c04d140501fe09080070fc21f62023c5a30b5a01fc02381db01e501fe2d1819b008e16b407940478b46011c18482af045201fc06d80c701b101fe02380a706160c2401285a3033602b2023c5ad008e168c0744055820a039c1af404783b6011c2d6859f0b56168c1df82a70542061c02a807f019e02b203fc047077e0a3c150818700aa0a9c2d685a300fd011e00280c3008d01fe1ad802900fd011e02385a3000a03ac15380210bf216b427184e9028202b2075c5a30b5a03a41df81da818f031c47a88e104822292063c0c70486091c45040c7913e091446c40c38abe17e2056c2d301e20702053c3090aae030a051c2e50bf101fe5018243132501760038af50f69016e1ca835307b1010e1df82a7069900ee4e48a0513fe26a401d89108037077c0ca82b1074e006c5ce807f00a2003402e80a7018e20e4021805b0a9615340fb80f705ba0a4c0c0407f80fe021427c8b9d001a087c1f480a30182) (ReplayFast.packedGroup 4 0x18c400081ae802300341df800303b628f2007c3bf001b00440108aa5001e004404f8003001a05d460181b501aa229c2b98ab28023000c0068b9d007d003e0108003001e0fdc194803e801f003c1578021053e2b841f18003001a233402d400d801a0082007c00300422a94024400d8006002400b400b804a00240018017173a002c51e4005800600340028a3c801b0014004800303b6074c5ce81a903b62e740e98aa5001a0914008800f025500460ed8b9d03a62a94097800c801f076c5ce81d3154a00341228009000606fc4b1400d8012000c5238a81037e297a002cbe5000a0094005c3070015001600280bf17ca0234005c009000626e40078998800b000c002800b001a232c466802d0022096c14485a9008100460018be5000a002c0068999001226e41498bd3033e0084007c1bd139100360018be50091002e0018be5007d00260e68009001a003c028800b0006002415181e70bce0044153806a8023021c007400b8012003c18382a704220a340394009877e003c00483070016014c039400f801e004400683be80232a940078011077d003e09a800e80230a9c00d400f800601f406282af04ca2af4244849501420a1c029800f114e106a007cabd09120a1c05a80a703860dac1b680d8801b0034153807a801b0a9c15585790042)) (q (ReplayFast.packedGroup 1 0x76c00783c7000626640028009000600044dc400580062722000c011001e001c0ef800d000a000c488804917be2f4c12582591352281425680270c4e) (ReplayFast.packedGroup 0 0xb001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15380 : (runProg 6 (evenMask 217) (s15380,get4 s15380 0) p15380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h87 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15380 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5305 u62 62) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1200 87),(R (R Z7392 u16 16) u80 80),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2222 43),Z3323⟩,⟨⟨(R u65 Z233 65),(R (R Z5841 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1430,(R Z7851 u64 64),Z1430,Z1430⟩,(R (R Z2484 u80 80) u110 110),Z3763⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z6767 u16 16) u80 80),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,(R u94 Z1652 94),(R u113 Z2720 113),Z4292⟩,⟨⟨Z1007,(R (R Z7293 u16 16) u80 80),Z1007,Z1007⟩,(R u70 Z1985 70),(R (R Z2997 u90 90) u126 126),(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5413 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1247,Z7442,Z1247,Z1247⟩,(R u107 Z2241 107),Z3464⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z6196 u74 74),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,(R u94 Z1493 94),(R u113 Z2521 113),Z3831⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z6825,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1755,(R Z2809 u23 23),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z1033,(R (R Z7310 u16 16) u80 80),Z1033,Z1033⟩,Z2046,(R u124 Z3085 124),(R Z4879 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5662,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1321 26),Z7595,(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u107 Z2277 107),Z3589⟩,⟨⟨(R u70 Z392 70),(R (R Z6256 u16 16) u80 80),(R u70 Z392 70),(R u70 Z392 70)⟩,Z1579,(R u113 Z2557 113),(R Z3984 u8 8)⟩,⟨⟨(R Z931 u90 90),(R (R (R Z7182 u16 16) u74 74) u80 80),(R Z931 u90 90),(R Z931 u90 90)⟩,Z1837,Z2844,Z4592⟩,⟨⟨Z1102,(R (R Z7338 u16 16) u80 80),Z1102,Z1102⟩,Z2078,(R u45 Z3117 45),Z4992⟩⟩,⟨⟨⟨Z178,(R (R Z5745 u62 62) u126 126),Z178,Z178⟩,⟨Z1397,Z7689,Z1397,Z1397⟩,(R u45 Z2334 45),Z3660⟩,⟨⟨(R u107 Z542 107),Z6344,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1611,(R u124 Z2663 124),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z989,(R Z7225 u74 74),Z989,Z989⟩,Z1888,Z2885,(R (R Z4701 u62 62) u126 126)⟩,⟨⟨(R u87 Z1175 87),(R (R Z7357 u16 16) u80 80),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u45 (R u43 Z2103 43) 45),Z3250,Z5207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5361 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1216,Z7399,Z1216,Z1216⟩,(R u107 Z2227 107),Z3328⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5858 u62 62) u126 126),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,(R u124 Z1448 124),(R u113 Z2507 113),Z3773⟩,⟨⟨(R Z616 u80 80),(R (R Z6773 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u94 Z1664 94),Z2750,Z4312⟩,⟨⟨Z1017,(R (R Z7297 u16 16) u80 80),Z1017,Z1017⟩,Z2012,(R u43 Z3018 43),(R (R (R Z4797 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5471 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1293,Z7451,Z1293,Z1293⟩,(R u43 Z2246 43),Z3498⟩,⟨⟨(R u87 Z334 87),(R (R Z6233 u16 16) u80 80),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u94 Z1499 94),(R u49 Z2527 49),Z3866⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7053 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1774,Z2818,Z4524⟩,⟨⟨Z1040,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1040,Z1040⟩,Z2050,(R u124 Z3094 124),(R (R (R Z4887 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5685 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u26 Z1329 26) u30 30),Z7633,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,(R u45 Z2301 45),Z3613⟩,⟨⟨Z406,(R (R Z6280 u16 16) u80 80),Z406,Z406⟩,Z1588,(R u49 Z2579 49),(R Z4032 u8 8)⟩,⟨⟨Z936,(R (R (R Z7186 u16 16) u74 74) u80 80),Z936,Z936⟩,Z1856,(R Z2864 u64 64),Z4608⟩,⟨⟨(R u94 Z1126 94),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z2084,(R u109 Z3147 109),(R (R Z5019 u62 62) u126 126)⟩⟩,⟨⟨⟨Z185,(R (R Z5766 u62 62) u126 126),Z185,Z185⟩,⟨Z1410,Z7728,Z1410,Z1410⟩,(R u45 (R u43 Z2395 43) 45),Z3686⟩,⟨⟨(R u107 Z551 107),Z6456,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u87 Z1615 87),(R u124 Z2672 124),Z4208⟩,⟨⟨Z995,(R Z7234 u74 74),Z995,Z995⟩,Z1939,Z2889,(R (R Z4713 u62 62) u126 126)⟩,⟨⟨(R u87 Z1179 87),(R (R Z7372 u16 16) u80 80),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u109 (R u107 Z2141 107) 109),Z3262,(R (R Z5256 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5376,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1232 87),Z7421,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2232 107),Z3357⟩,⟨⟨(R u70 Z289 70),(R (R Z5871 u62 62) u126 126),(R u70 Z289 70),(R u70 Z289 70)⟩,(R u124 Z1459 124),(R u113 Z2511 113),Z3799⟩,⟨⟨(R u45 Z634 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u49 (R u1 Z1688 1) 49),Z2783,(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z1022,(R (R Z7302 u16 16) u80 80),Z1022,Z1022⟩,Z2020,(R u124 (R u107 Z3035 107) 124),(R (R (R Z4857 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5497 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1305 u90 90),(R Z7488 u64 64),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u107 Z2269 107),Z3517⟩,⟨⟨(R u87 Z343 87),(R (R Z6238 u16 16) u80 80),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u94 (R u78 Z1553 78) 94),(R u113 Z2549 113),Z3881⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7064 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1782,(R u87 Z2822 87),Z4552⟩,⟨⟨(R Z1068 u23 23),(R (R Z7325 u16 16) u80 80),(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z2055,(R u124 Z3098 124),(R (R (R Z4899 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨Z156,(R (R Z5703 u62 62) u126 126),Z156,Z156⟩,⟨Z1381,Z7648,Z1381,Z1381⟩,(R u45 Z2311 45),Z3617⟩,⟨⟨(R u26 Z462 26),Z6304,(R u26 Z462 26),(R u26 Z462 26)⟩,Z1602,Z2626,Z4060⟩,⟨⟨(R Z962 u23 23),(R Z7191 u74 74),(R Z962 u23 23),(R Z962 u23 23)⟩,Z1867,Z2874,Z4636⟩,⟨⟨(R u70 Z1131 70),(R (R Z7348 u16 16) u80 80),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2093,Z3211,(R (R Z5045 u62 62) u126 126)⟩⟩,⟨⟨⟨Z190,(R (R Z5784 u62 62) u126 126),Z190,Z190⟩,⟨(R u26 Z1414 26),Z7759,(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u109 (R u107 Z2421 107) 109),Z3716⟩,⟨⟨(R u107 Z558 107),Z6540,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1621,(R u49 Z2688 49),Z4236⟩,⟨⟨Z999,(R Z7246 u74 74),Z999,Z999⟩,Z1960,Z2916,(R (R Z4730 u62 62) u126 126)⟩,⟨⟨(R u87 Z1183 87),(R (R Z7379 u16 16) u80 80),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R Z2202 u110 110),(R u124 Z3297 124),Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5395 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1236 87),Z7430,(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u107 Z2237 107),Z3432⟩,⟨⟨(R u70 Z296 70),(R (R (R Z6170 u16 16) u74 74) u80 80),(R u70 Z296 70),(R u70 Z296 70)⟩,Z1480,(R u113 Z2517 113),Z3825⟩,⟨⟨(R Z748 u16 16),Z6788,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1731,Z2787,Z4476⟩,⟨⟨Z1029,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1029,Z1029⟩,Z2035,(R u107 Z3044 107),(R (R (R Z4874 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5653,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1311 26),Z7568,(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u107 Z2273 107),Z3559⟩,⟨⟨(R u70 Z382 70),(R (R Z6248 u16 16) u80 80),(R u70 Z382 70),(R u70 Z382 70)⟩,Z1573,(R u113 Z2553 113),Z3885⟩,⟨⟨(R u26 Z894 26),(R (R (R Z7176 u16 16) u74 74) u80 80),(R u26 Z894 26),(R u26 Z894 26)⟩,(R u107 Z1818 107),(R u87 Z2833 87),Z4576⟩,⟨⟨Z1093,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1093,Z1093⟩,Z2063,(R u124 Z3102 124),Z4942⟩⟩,⟨⟨⟨Z165,(R (R Z5723 u62 62) u126 126),Z165,Z165⟩,⟨Z1388,(R Z7666 u64 64),Z1388,Z1388⟩,(R u109 Z2325 109),Z3632⟩,⟨⟨Z512,Z6312,Z512,Z512⟩,(R u87 Z1606 87),(R Z2650 u60 60),Z4084⟩,⟨⟨(R u87 Z979 87),(R (R Z7201 u64 64) u74 74),(R u87 Z979 87),(R u87 Z979 87)⟩,Z1879,Z2880,(R (R Z4668 u62 62) u126 126)⟩,⟨⟨(R u94 Z1136 94),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z2097,(R Z3235 u64 64),Z5197⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5816 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1419,Z7804,Z1419,Z1419⟩,(R (R Z2459 u16 16) u64 64),Z3759⟩,⟨⟨(R Z588 u16 16),(R (R (R Z6748 u16 16) u74 74) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2713 113),Z4252⟩,⟨⟨Z1003,(R (R Z7256 u64 64) u74 74),Z1003,Z1003⟩,Z1975,Z2942,(R (R (R Z4749 u8 8) u62 62) u126 126)⟩,⟨⟨(R u87 Z1196 87),(R (R Z7388 u16 16) u80 80),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u43 Z2212 43),(R Z3314 u126 126),(R (R Z5283 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5308 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1201,(R (R Z7393 u16 16) u80 80),Z1201,Z1201⟩,(R u43 Z2224 43),Z3324⟩,⟨⟨(R u65 Z239 65),(R (R Z5845 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1445,(R Z2486 u80 80),Z3764⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R Z6768 u16 16) u80 80),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,(R u94 Z1653 94),(R u113 Z2725 113),Z4300⟩,⟨⟨Z1008,(R (R Z7294 u16 16) u80 80),Z1008,Z1008⟩,(R u70 Z1988 70),Z2999,(R Z4779 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5417 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1253,(R Z7443 u64 64),Z1253,Z1253⟩,Z2242,Z3465⟩,⟨⟨(R u87 Z329 87),(R Z6202 u74 74),(R u87 Z329 87),(R u87 Z329 87)⟩,(R u94 Z1494 94),(R u49 Z2523 49),Z3837⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z6858,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1756,(R Z2810 u23 23),(R (R Z4508 u62 62) u126 126)⟩,⟨⟨Z1034,(R (R Z7312 u16 16) u80 80),Z1034,Z1034⟩,Z2047,(R u124 Z3089 124),(R (R (R Z4881 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5670 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1322 26),(R Z7596 u64 64),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u124 (R u107 Z2278 107) 124),Z3591⟩,⟨⟨(R u70 Z395 70),(R (R Z6262 u16 16) u80 80),(R u70 Z395 70),(R u70 Z395 70)⟩,Z1582,(R u113 Z2558 113),(R Z4004 u8 8)⟩,⟨⟨Z932,(R (R (R Z7183 u16 16) u74 74) u80 80),Z932,Z932⟩,Z1849,Z2847,Z4596⟩,⟨⟨Z1108,(R (R Z7339 u16 16) u80 80),Z1108,Z1108⟩,Z2080,(R u45 Z3121 45),(R (R Z5000 u62 62) u126 126)⟩⟩,⟨⟨⟨Z181,(R (R Z5748 u62 62) u126 126),Z181,Z181⟩,⟨Z1407,Z7693,Z1407,Z1407⟩,(R u45 (R u43 Z2383 43) 45),Z3672⟩,⟨⟨(R u107 Z545 107),(R Z6348 u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u87 Z1612 87),(R u124 Z2665 124),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z990,(R (R Z7226 u64 64) u74 74),Z990,Z990⟩,(R u45 Z1892 45),Z2886,(R (R Z4702 u62 62) u126 126)⟩,⟨⟨(R u87 Z1176 87),(R (R Z7358 u16 16) u80 80),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u109 (R u107 Z2129 107) 109),Z3258,(R (R Z5220 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5363,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1219,Z7406,Z1219,Z1219⟩,(R u107 Z2228 107),Z3337⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z5862 u62 62) u126 126),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,(R u124 Z1449 124),(R u113 Z2508 113),Z3774⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R Z6774 u16 16) u80 80),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,(R u94 Z1666 94),Z2776,Z4336⟩,⟨⟨Z1018,(R (R Z7299 u16 16) u80 80),Z1018,Z1018⟩,Z2015,(R u124 (R u107 Z3028 107) 124),(R Z4798 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5479 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1301 u90 90),(R Z7452 u64 64),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u43 Z2247 43),Z3500⟩,⟨⟨Z335,(R (R Z6234 u16 16) u80 80),Z335,Z335⟩,(R u94 Z1501 94),(R u49 Z2528 49),Z3868⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7054 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1779,Z2819,Z4540⟩,⟨⟨Z1041,(R (R Z7320 u16 16) u80 80),Z1041,Z1041⟩,Z2051,(R u124 Z3095 124),(R (R (R Z4892 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨Z139,(R (R Z5691 u62 62) u126 126),Z139,Z139⟩,⟨Z1360,Z7639,Z1360,Z1360⟩,(R u45 Z2308 45),Z3614⟩,⟨⟨(R u1 Z414 1),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1591,(R u49 Z2588 49),(R (R (R Z4042 u8 8) u62 62) u126 126)⟩,⟨⟨(R Z957 u23 23),(R (R (R (R Z7187 u16 16) u64 64) u74 74) u80 80),(R Z957 u23 23),(R Z957 u23 23)⟩,Z1858,Z2867,(R (R Z4616 u62 62) u126 126)⟩,⟨⟨Z1128,(R (R Z7343 u16 16) u80 80),Z1128,Z1128⟩,Z2085,(R u109 Z3150 109),(R (R Z5027 u62 62) u126 126)⟩⟩,⟨⟨⟨Z187,(R (R Z5772 u62 62) u126 126),Z187,Z187⟩,⟨Z1411,(R Z7729 u64 64),Z1411,Z1411⟩,(R u109 (R u107 Z2409 107) 109),Z3688⟩,⟨⟨(R u107 Z554 107),Z6476,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u87 Z1616 87),(R u124 Z2674 124),Z4216⟩,⟨⟨Z996,(R Z7236 u74 74),Z996,Z996⟩,Z1943,Z2891,(R (R Z4715 u62 62) u126 126)⟩,⟨⟨(R u87 Z1180 87),(R (R Z7373 u16 16) u80 80),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2175,Z3263,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5377,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1233 87),Z7423,(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u107 Z2233 107),Z3384⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z5972,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,(R Z1460 u90 90),(R u113 Z2513 113),Z3800⟩,⟨⟨Z724,Z6779,Z724,Z724⟩,(R u113 (R u65 Z1714 65) 113),(R Z2784 u126 126),(R (R Z4363 u62 62) u126 126)⟩,⟨⟨Z1026,(R (R Z7303 u16 16) u80 80),Z1026,Z1026⟩,Z2021,(R u107 Z3037 107),(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z5501 u62 62) u126 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1306,Z7507,Z1306,Z1306⟩,(R u107 Z2270 107),Z3521⟩,⟨⟨(R u87 Z346 87),(R (R Z6242 u16 16) u80 80),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u94 (R u78 Z1559 78) 94),(R u113 Z2550 113),Z3882⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z7173 u16 16) u74 74) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1784,(R u87 Z2823 87),Z4556⟩,⟨⟨(R u87 Z1070 87),(R (R Z7327 u16 16) u80 80),(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2057,(R u124 Z3099 124),(R (R (R Z4903 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨Z161,(R (R Z5707 u62 62) u126 126),Z161,Z161⟩,⟨Z1382,(R Z7651 u64 64),Z1382,Z1382⟩,(R u45 Z2312 45),Z3618⟩,⟨⟨Z463,Z6306,Z463,Z463⟩,(R u87 Z1603 87),Z2628,Z4064⟩,⟨⟨(R u87 Z967 87),(R Z7192 u74 74),(R u87 Z967 87),(R u87 Z967 87)⟩,Z1870,Z2875,(R (R Z4644 u62 62) u126 126)⟩,⟨⟨(R u94 Z1132 94),(R (R Z7349 u16 16) u80 80),(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z2094,Z3229,(R (R Z5049 u62 62) u126 126)⟩⟩,⟨⟨⟨Z191,(R (R Z5788 u62 62) u126 126),Z191,Z191⟩,⟨(R u26 Z1415 26),Z7764,(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R Z2456 u64 64),Z3737⟩,⟨⟨Z559,Z6552,Z559,Z559⟩,Z1625,(R u49 Z2694 49),Z4240⟩,⟨⟨Z1000,(R (R Z7247 u64 64) u74 74),Z1000,Z1000⟩,Z1964,(R u113 Z2924 113),(R (R Z4732 u62 62) u126 126)⟩,⟨⟨(R u87 Z1184 87),(R (R Z7381 u16 16) u80 80),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R (R Z2203 u74 74) u110 110),(R u124 Z3307 124),Z5273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5397,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1237 87),Z7432,(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u107 Z2238 107),Z3434⟩,⟨⟨Z300,(R (R (R Z6172 u16 16) u74 74) u80 80),Z300,Z300⟩,(R Z1487 u30 30),(R u113 Z2518 113),Z3826⟩,⟨⟨(R Z749 u16 16),Z6794,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1742,Z2795,Z4480⟩,⟨⟨Z1030,(R (R Z7307 u16 16) u80 80),Z1030,Z1030⟩,Z2038,(R u107 Z3045 107),(R Z4875 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5657,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1315 26),Z7576,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u124 (R u107 Z2274 107) 124),Z3564⟩,⟨⟨(R u70 Z383 70),(R (R Z6250 u16 16) u80 80),(R u70 Z383 70),(R u70 Z383 70)⟩,Z1575,(R u113 Z2554 113),Z3886⟩,⟨⟨(R u26 Z901 26),(R (R (R Z7177 u16 16) u74 74) u80 80),(R u26 Z901 26),(R u26 Z901 26)⟩,(R u107 Z1827 107),Z2834,(R (R Z4582 u62 62) u126 126)⟩,⟨⟨Z1095,(R (R Z7332 u16 16) u80 80),Z1095,Z1095⟩,Z2066,(R u124 Z3103 124),(R (R Z4950 u62 62) u126 126)⟩⟩,⟨⟨⟨Z172,(R (R Z5730 u62 62) u126 126),Z172,Z172⟩,⟨Z1390,Z7678,Z1390,Z1390⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3633⟩,⟨⟨(R u43 Z519 43),Z6330,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u87 Z1607 87),Z2651,Z4088⟩,⟨⟨(R u87 Z980 87),(R Z7215 u74 74),(R u87 Z980 87),(R u87 Z980 87)⟩,Z1881,Z2881,Z4680⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(R (R Z7354 u16 16) u80 80),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,Z2098,(R Z3236 u64 64),Z5198⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5821 u62 62) u126 126),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1424 26),Z7808,(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R (R Z2460 u16 16) u64 64),Z3760⟩,⟨⟨(R Z590 u16 16),(R (R Z6764 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2714 113),Z4276⟩,⟨⟨Z1004,(R Z7279 u74 74),Z1004,Z1004⟩,(R u70 Z1976 70),Z2946,(R Z4750 u8 8)⟩,⟨⟨(R u87 Z1197 87),(R (R Z7389 u16 16) u80 80),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u43 Z2213 43),Z3317,(R (R Z5290 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5312 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1212,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1212,Z1212⟩,(R u43 Z2225 43),Z3325⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z5852 u62 62) u126 126),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,(R u124 Z1446 124),(R u49 Z2505 49),Z3765⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z6769 u16 16) u80 80),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,(R u94 Z1655 94),(R u113 Z2726 113),(R (R Z4306 u62 62) u126 126)⟩,⟨⟨Z1009,(R (R Z7295 u16 16) u80 80),Z1009,Z1009⟩,Z1996,(R u43 Z3011 43),(R (R (R Z4782 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5452 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1255 26),Z7445,(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u43 Z2243 43),Z3467⟩,⟨⟨Z331,(R Z6228 u74 74),Z331,Z331⟩,(R u94 Z1496 94),(R u49 Z2524 49),Z3854⟩,⟨⟨(R Z776 u77 77),Z6859,(R Z776 u77 77),(R Z776 u77 77)⟩,Z1768,Z2815,Z4516⟩,⟨⟨Z1037,(R (R Z7316 u16 16) u80 80),Z1037,Z1037⟩,Z2048,(R u124 Z3091 124),(R Z4884 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5671,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1323 26),Z7628,(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u45 Z2299 45),Z3595⟩,⟨⟨Z398,(R (R Z6264 u16 16) u80 80),Z398,Z398⟩,Z1584,Z2574,(R Z4006 u8 8)⟩,⟨⟨(R Z933 u90 90),(R (R (R Z7184 u16 16) u74 74) u80 80),(R Z933 u90 90),(R Z933 u90 90)⟩,Z1850,Z2852,Z4600⟩,⟨⟨(R (R Z1116 u6 6) u30 30),(R (R Z7340 u16 16) u80 80),(R (R Z1116 u6 6) u30 30),(R (R Z1116 u6 6) u30 30)⟩,Z2081,(R u109 Z3143 109),Z5002⟩⟩,⟨⟨⟨Z182,(R (R Z5752 u62 62) u126 126),Z182,Z182⟩,⟨Z1408,Z7695,Z1408,Z1408⟩,(R u45 (R u43 Z2393 43) 45),Z3680⟩,⟨⟨(R u107 Z547 107),Z6356,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u87 Z1613 87),(R u124 Z2669 124),Z4120⟩,⟨⟨Z992,(R Z7227 u74 74),Z992,Z992⟩,(R u109 Z1918 109),Z2887,(R (R Z4703 u62 62) u126 126)⟩,⟨⟨(R u87 Z1177 87),(R (R Z7360 u16 16) u80 80),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 (R u107 Z2139 107) 109),Z3260,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5371 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1230 87),Z7412,(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u107 Z2229 107),Z3339⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z5864 u62 62) u126 126),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,(R u124 Z1457 124),(R u113 Z2509 113),Z3793⟩,⟨⟨(R u45 Z631 45),(R (R Z6775 u16 16) u80 80),(R u45 Z631 45),(R u45 Z631 45)⟩,(R Z1676 u80 80),(R Z2781 u126 126),Z4356⟩,⟨⟨Z1020,(R (R Z7300 u16 16) u80 80),Z1020,Z1020⟩,Z2017,(R u124 (R u107 Z3031 107) 124),(R (R (R Z4811 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5486 u62 62) u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1302 u90 90),Z7463,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u43 Z2249 43),Z3503⟩,⟨⟨(R u87 Z336 87),(R (R Z6235 u16 16) u80 80),(R u87 Z336 87),(R u87 Z336 87)⟩,(R Z1518 u77 77),(R u49 Z2529 49),Z3875⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7055 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1780,(R u87 Z2820 87),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z1042,(R (R Z7321 u16 16) u80 80),Z1042,Z1042⟩,Z2052,(R u124 Z3096 124),(R Z4894 u8 8)⟩⟩,⟨⟨⟨Z141,(R (R Z5696 u62 62) u126 126),Z141,Z141⟩,⟨Z1362,Z7641,Z1362,Z1362⟩,(R u45 Z2309 45),Z3615⟩,⟨⟨(R u65 Z446 65),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1593 u23 23),(R u113 Z2616 113),(R (R (R Z4044 u8 8) u62 62) u126 126)⟩,⟨⟨(R Z959 u23 23),(R Z7189 u74 74),(R Z959 u23 23),(R Z959 u23 23)⟩,Z1859,Z2868,Z4620⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),(R (R Z7346 u16 16) u80 80),(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,Z2090,(R u109 Z3151 109),(R (R Z5034 u62 62) u126 126)⟩⟩,⟨⟨⟨Z188,(R (R Z5777 u62 62) u126 126),Z188,Z188⟩,⟨Z1412,(R Z7732 u64 64),Z1412,Z1412⟩,(R u109 (R u107 Z2419 107) 109),Z3707⟩,⟨⟨(R u107 Z556 107),Z6502,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1617,Z2677,Z4220⟩,⟨⟨Z997,(R Z7238 u74 74),Z997,Z997⟩,Z1949,Z2892,(R (R Z4716 u62 62) u126 126)⟩,⟨⟨(R u87 Z1181 87),(R (R Z7374 u16 16) u80 80),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2176,(R u124 Z3295 124),Z5258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5380 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1234 87),Z7424,(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u107 Z2234 107),Z3388⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z5984,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,Z1466,(R u113 Z2515 113),Z3818⟩,⟨⟨(R Z746 u16 16),Z6781,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u113 (R u65 Z1720 65) 113),(R Z2785 u126 126),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z1027,(R (R Z7304 u16 16) u80 80),Z1027,Z1027⟩,Z2029,(R u107 Z3041 107),(R Z4863 u8 8)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5504 u62 62) u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u26 Z1309 26),Z7542,(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u124 (R u107 Z2271 107) 124),Z3524⟩,⟨⟨Z348,(R (R Z6244 u16 16) u80 80),Z348,Z348⟩,(R (R u94 (R Z1567 u90 90) 94) u126 126),(R u113 Z2551 113),Z3883⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z7174 u16 16) u74 74) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z1789 43),(R u87 Z2828 87),Z4560⟩,⟨⟨(R u87 Z1082 87),(R (R Z7328 u16 16) u80 80),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2060,(R u124 Z3100 124),Z4921⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5715 u62 62) u126 126),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1383,Z7661,Z1383,Z1383⟩,(R u109 Z2319 109),Z3619⟩,⟨⟨(R u26 Z473 26),Z6308,(R u26 Z473 26),(R u26 Z473 26)⟩,Z1604,Z2647,Z4076⟩,⟨⟨(R u87 Z968 87),(R Z7198 u74 74),(R u87 Z968 87),(R u87 Z968 87)⟩,Z1876,Z2876,Z4648⟩,⟨⟨(R u70 Z1133 70),(R (R Z7350 u16 16) u80 80),(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2095,(R Z3232 u64 64),(R (R Z5052 u62 62) u126 126)⟩⟩,⟨⟨⟨Z192,(R (R Z5794 u62 62) u126 126),Z192,Z192⟩,⟨(R u26 Z1416 26),(R Z7765 u64 64),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R Z2457 u16 16),Z3756⟩,⟨⟨Z565,Z6564,Z565,Z565⟩,(R (R Z1646 u16 16) u30 30),(R u113 Z2708 113),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z1001,(R Z7253 u74 74),Z1001,Z1001⟩,(R Z1965 u6 6),(R u113 Z2928 113),(R Z4740 u8 8)⟩,⟨⟨(R u87 Z1194 87),(R (R Z7384 u16 16) u80 80),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R (R Z2204 u74 74) u110 110),(R u124 Z3308 124),(R (R Z5275 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5404,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1240,Z7434,Z1240,Z1240⟩,(R u107 Z2239 107),Z3439⟩,⟨⟨Z315,(R Z6174 u74 74),Z315,Z315⟩,(R Z1488 u30 30),(R u113 Z2519 113),Z3829⟩,⟨⟨Z750,Z6801,Z750,Z750⟩,Z1743,Z2801,Z4484⟩,⟨⟨Z1031,(R (R Z7308 u16 16) u80 80),Z1031,Z1031⟩,Z2043,(R u124 Z3082 124),(R Z4876 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5658,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1316 26),Z7584,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u107 Z2275 107),Z3572⟩,⟨⟨Z386,(R (R Z6252 u16 16) u80 80),Z386,Z386⟩,Z1576,(R u113 Z2555 113),Z3910⟩,⟨⟨Z906,(R (R (R Z7178 u16 16) u74 74) u80 80),Z906,Z906⟩,(R u107 Z1828 107),Z2840,(R (R Z4584 u62 62) u126 126)⟩,⟨⟨Z1096,(R (R Z7333 u16 16) u80 80),Z1096,Z1096⟩,Z2076,(R u124 Z3104 124),(R (R Z4964 u62 62) u126 126)⟩⟩,⟨⟨⟨Z173,(R (R Z5736 u62 62) u126 126),Z173,Z173⟩,⟨Z1393,Z7683,Z1393,Z1393⟩,(R u45 Z2330 45),Z3639⟩,⟨⟨(R u43 Z522 43),Z6332,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u87 Z1609 87),(R Z2652 u60 60),Z4104⟩,⟨⟨Z982,(R Z7217 u74 74),Z982,Z982⟩,Z1882,Z2883,(R (R Z4688 u62 62) u126 126)⟩,⟨⟨(R u70 Z1140 70),(R (R Z7355 u16 16) u80 80),(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2099,Z3239,Z5203⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5830 u62 62) u126 126),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1425 26),Z7819,(R u26 Z1425 26),(R u26 Z1425 26)⟩,Z2478,Z3761⟩,⟨⟨Z599,(R (R Z6765 u16 16) u80 80),Z599,Z599⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2718 113),Z4280⟩,⟨⟨Z1005,(R Z7288 u74 74),Z1005,Z1005⟩,(R u70 Z1979 70),(R u124 Z2975 124),(R Z4768 u8 8)⟩,⟨⟨(R u87 Z1198 87),(R (R Z7390 u16 16) u80 80),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u43 Z2214 43),Z3318,(R (R Z5296 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5325 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1214,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1214,Z1214⟩,(R u107 Z2226 107),Z3327⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z5855 u62 62) u126 126),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,Z1447,(R u113 Z2506 113),Z3767⟩,⟨⟨(R Z615 u74 74),(R (R Z6771 u16 16) u80 80),(R Z615 u74 74),(R Z615 u74 74)⟩,(R u94 Z1662 94),Z2734,(R (R Z4308 u62 62) u126 126)⟩,⟨⟨Z1016,(R (R Z7296 u16 16) u80 80),Z1016,Z1016⟩,Z2006,(R u43 Z3016 43),(R Z4789 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5462 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1280,Z7449,Z1280,Z1280⟩,(R u43 Z2244 43),Z3488⟩,⟨⟨(R u87 Z332 87),(R (R Z6232 u64 64) u74 74),(R u87 Z332 87),(R u87 Z332 87)⟩,(R u94 Z1497 94),(R u49 Z2525 49),Z3861⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7037 u16 16) u74 74) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1771,(R u87 Z2817 87),Z4520⟩,⟨⟨Z1038,(R (R Z7318 u16 16) u80 80),Z1038,Z1038⟩,Z2049,(R u124 Z3093 124),(R Z4885 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5678 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1327 26),(R Z7632 u64 64),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u45 Z2300 45),Z3610⟩,⟨⟨(R Z404 u80 80),(R (R Z6278 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1585,(R u49 Z2576 49),(R Z4012 u8 8)⟩,⟨⟨(R Z934 u90 90),(R (R (R Z7185 u16 16) u74 74) u80 80),(R Z934 u90 90),(R Z934 u90 90)⟩,Z1853,Z2853,Z4604⟩,⟨⟨(R (R Z1121 u6 6) u30 30),(R (R Z7341 u16 16) u80 80),(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,Z2082,(R u109 Z3145 109),(R (R Z5010 u62 62) u126 126)⟩⟩,⟨⟨⟨Z184,(R (R Z5759 u62 62) u126 126),Z184,Z184⟩,⟨Z1409,(R Z7696 u64 64),Z1409,Z1409⟩,(R u45 (R u43 Z2394 43) 45),Z3684⟩,⟨⟨(R u107 Z548 107),Z6384,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1614,(R u124 Z2671 124),Z4206⟩,⟨⟨Z993,(R Z7228 u74 74),Z993,Z993⟩,(R u109 Z1930 109),Z2888,(R (R Z4704 u62 62) u126 126)⟩,⟨⟨(R u87 Z1178 87),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3261,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1231 87),Z7413,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u107 Z2230 107),Z3353⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z5868 u62 62) u126 126),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,(R u124 Z1458 124),(R u113 Z2510 113),Z3794⟩,⟨⟨(R u45 Z633 45),(R (R Z6777 u16 16) u80 80),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1678,(R Z2782 u126 126),(R (R Z4361 u62 62) u126 126)⟩,⟨⟨Z1021,(R (R Z7301 u16 16) u80 80),Z1021,Z1021⟩,Z2018,(R u124 (R u107 Z3033 107) 124),(R (R (R Z4847 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5492 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1304 u90 90),Z7484,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u43 Z2251 43),Z3506⟩,⟨⟨(R u87 Z340 87),(R (R Z6236 u16 16) u80 80),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u94 (R u78 Z1548 78) 94),(R u49 Z2530 49),Z3880⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7057 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1781,Z2821,(R (R Z4548 u62 62) u126 126)⟩,⟨⟨(R Z1065 u23 23),(R (R Z7322 u16 16) u80 80),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2054,(R u124 Z3097 124),(R (R (R Z4896 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨Z149,(R (R Z5700 u62 62) u126 126),Z149,Z149⟩,⟨Z1371,(R Z7642 u64 64),Z1371,Z1371⟩,(R u45 Z2310 45),Z3616⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z6296,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,(R u87 Z1600 87),(R u113 Z2617 113),Z4056⟩,⟨⟨Z960,(R Z7190 u74 74),Z960,Z960⟩,Z1862,Z2870,Z4624⟩,⟨⟨(R u94 Z1130 94),(R (R Z7347 u16 16) u80 80),(R u94 Z1130 94),(R u94 Z1130 94)⟩,Z2092,(R Z3153 u126 126),(R (R Z5040 u62 62) u126 126)⟩⟩,⟨⟨⟨Z189,(R (R Z5781 u62 62) u126 126),Z189,Z189⟩,⟨Z1413,Z7744,Z1413,Z1413⟩,(R u109 (R u107 Z2420 107) 109),Z3708⟩,⟨⟨(R u107 Z557 107),(R Z6532 u64 64),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u87 Z1618 87),(R u49 Z2682 49),Z4224⟩,⟨⟨Z998,(R Z7244 u74 74),Z998,Z998⟩,Z1955,Z2893,Z4720⟩,⟨⟨(R u87 Z1182 87),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u87 Z1182 87),(R u87 Z1182 87)⟩,Z2177,(R u124 Z3296 124),(R (R Z5266 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5381,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1235 87),Z7429,(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u107 Z2236 107),Z3390⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z5992,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,Z1477,(R u113 Z2516 113),Z3823⟩,⟨⟨(R Z747 u16 16),Z6785,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u113 (R u65 Z1723 65) 113),(R Z2786 u126 126),Z4472⟩,⟨⟨Z1028,(R (R Z7305 u16 16) u80 80),Z1028,Z1028⟩,Z2034,(R u107 Z3042 107),(R (R (R Z4866 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5508 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1310 26),Z7567,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u107 Z2272 107),Z3528⟩,⟨⟨(R u70 Z380 70),(R (R Z6246 u16 16) u80 80),(R u70 Z380 70),(R u70 Z380 70)⟩,Z1572,(R u113 Z2552 113),Z3884⟩,⟨⟨Z883,(R (R (R Z7175 u16 16) u74 74) u80 80),Z883,Z883⟩,(R u107 Z1815 107),(R u87 Z2831 87),Z4568⟩,⟨⟨(R u87 Z1083 87),(R (R Z7330 u16 16) u80 80),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2061,(R u124 Z3101 124),(R (R Z4935 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5716,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1387,Z7663,Z1387,Z1387⟩,(R u109 Z2322 109),Z3620⟩,⟨⟨(R u26 Z475 26),Z6310,(R u26 Z475 26),(R u26 Z475 26)⟩,Z1605,(R Z2649 u60 60),Z4080⟩,⟨⟨(R u87 Z969 87),(R Z7200 u74 74),(R u87 Z969 87),(R u87 Z969 87)⟩,Z1878,Z2877,Z4656⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),(R (R Z7351 u16 16) u80 80),(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,Z2096,(R Z3234 u64 64),(R (R Z5056 u62 62) u126 126)⟩⟩,⟨⟨⟨Z193,(R (R Z5800 u62 62) u126 126),Z193,Z193⟩,⟨Z1418,(R Z7768 u64 64),Z1418,Z1418⟩,(R (R Z2458 u16 16) u64 64),Z3758⟩,⟨⟨Z579,Z6622,Z579,Z579⟩,(R (R Z1647 u30 30) u64 64),(R u113 Z2712 113),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z1002,(R Z7255 u74 74),Z1002,Z1002⟩,(R u70 Z1973 70),(R u113 Z2937 113),(R Z4741 u8 8)⟩,⟨⟨(R u87 Z1195 87),(R (R Z7386 u16 16) u80 80),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R (R Z2206 u74 74) u110 110),(R u124 Z3309 124),Z5276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5410 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1244,Z7440,Z1244,Z1244⟩,(R u107 Z2240 107),Z3460⟩,⟨⟨Z318,(R Z6176 u74 74),Z318,Z318⟩,(R Z1489 u30 30),(R u113 Z2520 113),Z3830⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z6824,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1754,Z2804,Z4492⟩,⟨⟨Z1032,(R (R Z7309 u16 16) u80 80),Z1032,Z1032⟩,Z2044,(R u124 Z3083 124),(R Z4878 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5661 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1317 26),Z7593,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u124 (R u107 Z2276 107) 124),Z3575⟩,⟨⟨(R u70 Z391 70),(R (R Z6254 u16 16) u80 80),(R u70 Z391 70),(R u70 Z391 70)⟩,Z1578,(R u113 Z2556 113),Z3926⟩,⟨⟨(R Z930 u90 90),(R (R (R Z7181 u16 16) u74 74) u80 80),(R Z930 u90 90),(R Z930 u90 90)⟩,Z1833,Z2841,Z4588⟩,⟨⟨Z1099,(R (R Z7336 u16 16) u80 80),Z1099,Z1099⟩,Z2077,Z3105,Z4991⟩⟩,⟨⟨⟨Z175,(R (R Z5741 u62 62) u126 126),Z175,Z175⟩,⟨Z1395,(R Z7687 u64 64),Z1395,Z1395⟩,(R u45 Z2331 45),Z3654⟩,⟨⟨(R u43 Z531 43),Z6342,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1610,(R u124 Z2659 124),Z4108⟩,⟨⟨Z986,(R Z7223 u74 74),Z986,Z986⟩,Z1884,Z2884,Z4696⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R (R Z7356 u16 16) u80 80),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,Z2101,Z3246,(R (R Z5206 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5837 u62 62) u126 126),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1427 26),Z7838,(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R (R Z2483 u80 80) u110 110),Z3762⟩,⟨⟨Z611,(R (R Z6766 u16 16) u80 80),Z611,Z611⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2719 113),Z4284⟩,⟨⟨Z1006,(R (R Z7292 u64 64) u74 74),Z1006,Z1006⟩,(R u70 Z1982 70),(R u124 Z2986 124),(R Z4773 u8 8)⟩,⟨⟨(R u87 Z1199 87),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2221 43),Z3319,(R (R Z5301 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15380 ok15380)
