import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s12770 : Store4 := (node (node (node (node (node (lf 1597575) (lf 16711885013) (lf 13423108168) (lf 1597575)) (node (lf 15302172834) (lf 136905372803303) (lf 475180) (lf 15302172834)) (node (lf 9076653868811560468630) (lf 70926621122665) (lf 16644014200) (lf 9076653868811560468630)) (node (lf 1071971074416656526) (lf 3440973) (lf 9003074054247129382960) (lf 1071971074416656526))) (node (node (lf 13892706439) (lf 16778936522) (lf 1335420) (lf 13892706439)) (node (lf 57727649128487) (lf 62129722466349) (lf 131953073193006) (lf 57727649128487)) (node (lf 34638576082975) (lf 9445854496202495295672) (lf 8560036922513145774088) (lf 34638576082975)) (node (lf 14027448521) (lf 3391835) (lf 14027448521) (lf 14027448521))) (node (node (lf 10268893331) (lf 17181712592) (lf 7822320290746845429784) (lf 10268893331)) (node (lf 59926672416805) (lf 62129856913457) (lf 14227767354) (lf 59926672416805)) (node (lf 1630279) (lf 137455464202430) (lf 8560036937906308562980) (lf 1630279)) (node (lf 102762974726248130400632852) (lf 3506545) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 118759605084310) (lf 16443580645) (lf 12214255656) (lf 118759605084310)) (node (lf 16107577518) (lf 16712114419) (lf 16643981388) (lf 16107577518)) (node (lf 1663051) (lf 3326247) (lf 9445525690541763067942) (lf 1663051)) (node (lf 1630359) (lf 10939990040) (lf 1630359) (lf 1630359)))) (node (node (node (lf 11208417415) (lf 15101272217) (lf 13825761358) (lf 11208417415)) (node (lf 127005875364007) (lf 136905372803273) (lf 14227767340) (lf 127005875364007)) (node (lf 66524279136281) (lf 113643749955258445145505848) (lf 950356289538883622) (lf 66524279136281)) (node (lf 44535523156041) (lf 3408207) (lf 8707908145663846449220) (lf 44535523156041))) (node (node (lf 1171593) (lf 6241820749) (lf 10200907800) (lf 1171593)) (node (lf 57727112224777) (lf 1957999) (lf 109963377180726) (lf 57727112224777)) (node (lf 12819226783) (lf 70926889558125) (lf 8707655911099364409352) (lf 12819226783)) (node (lf 15101206729) (lf 3440993) (lf 15101206729) (lf 15101206729))) (node (node (lf 10671546515) (lf 1925349) (lf 100066161770526) (lf 10671546515)) (node (lf 61026049810447) (lf 111225898279994892218925104) (lf 1015866) (lf 61026049810447)) (node (lf 99135754527527676485877828) (lf 70926889525345) (lf 9002803831672416895012) (lf 99135754527527676485877828)) (node (lf 134154714497220) (lf 3449251) (lf 134154714497220) (lf 134154714497220))) (node (node (lf 2080563215) (lf 7047274535) (lf 13825065000) (lf 2080563215)) (node (lf 1089971177395601554) (lf 16443547861) (lf 131955220676686) (lf 1089971177395601554)) (node (lf 59928820162629) (lf 3440955) (lf 9445669805729839185958) (lf 59928820162629)) (node (lf 6510288981) (lf 327715) (lf 6510288981) (lf 6510288981)))) (node (node (node (lf 10268778631) (lf 9150593986187708924056) (lf 15033172003) (lf 10268778631)) (node (lf 1035923583015338118) (lf 1117024664621465800) (lf 1015852) (lf 1035923583015338118)) (node (lf 136901614297241) (lf 136905641238713) (lf 765686706262409224) (lf 136901614297241)) (node (lf 62127843434569) (lf 3391829) (lf 9003074085033454960744) (lf 62127843434569))) (node (node (lf 1712265) (lf 778319) (lf 109961363914776) (lf 1712265)) (node (lf 58827831877675) (lf 16175194343) (lf 123157516910646) (lf 58827831877675)) (node (lf 1663171) (lf 14020102025499227553884) (lf 8707745983091911983112) (lf 1663171)) (node (lf 1745107) (lf 3195235) (lf 1745107) (lf 1745107))) (node (node (lf 12282159239) (lf 1990887) (lf 113260301500446) (lf 12282159239)) (node (lf 131403384938639) (lf 132507057660081) (lf 123158724870216) (lf 131403384938639)) (node (lf 99135754527527676485861384) (lf 17248952545) (lf 7010528451209908797478) (lf 99135754527527676485861384)) (node (lf 581655) (lf 3375485) (lf 581655) (lf 581655))) (node (node (lf 12751986830) (lf 15503777959) (lf 16643981352) (lf 12751986830)) (node (lf 2007225) (lf 2040055) (lf 131955623329876) (lf 2007225)) (node (lf 12249124504285601153092) (lf 3547567) (lf 9445525692740786323498) (lf 12249124504285601153092)) (node (lf 6510288969) (lf 1335340) (lf 6510288969) (lf 6510288969)))) (node (node (node (lf 109961364447366) (lf 614427) (lf 16107462768) (lf 109961364447366)) (node (lf 31338833174565) (lf 16846250155) (lf 11677564974) (lf 31338833174565)) (node (lf 11585104751532957843482) (lf 9445854497302812360888) (lf 8560027915313891016712) (lf 11585104751532957843482)) (node (lf 62128917192781) (lf 3359063) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 115460667523219) (lf 106390194929471084095537232) (lf 123155503644696) (lf 115460667523219)) (node (lf 128654538793122) (lf 16040943791) (lf 1080963974449463350) (lf 128654538793122)) (node (lf 116561655931074) (lf 140754267586798) (lf 828755793682972692) (lf 116561655931074)) (node (lf 1744981) (lf 3408241) (lf 1744981) (lf 1744981))) (node (node (lf 3825410057) (lf 1990851) (lf 136350046027806) (lf 3825410057)) (node (lf 62125695688749) (lf 68727597867123) (lf 13825065036) (lf 62125695688749)) (node (lf 8560226109437932765320) (lf 3424537) (lf 9445498668943998795814) (lf 8560226109437932765320)) (node (lf 2023641) (lf 3473789) (lf 2023641) (lf 2023641))) (node (node (lf 1351843) (lf 66528037642281) (lf 1117024657037197352) (lf 1351843)) (node (lf 7010591510958326464662) (lf 16577880247) (lf 136354475212896) (lf 7010591510958326464662)) (node (lf 100949364644900102929465414) (lf 3457353) (lf 8707691961886615994416) (lf 100949364644900102929465414)) (node (lf 5973286937) (lf 12215148598) (lf 5973286937) (lf 5973286937))))) (node (node (node (node (lf 106663500726406) (lf 14564368537) (lf 13423370312) (lf 106663500726406)) (node (lf 1368103) (lf 136904835915977) (lf 13422362668) (lf 1368103)) (node (lf 1515577) (lf 113643749955258445950943320) (lf 8265096218100487585864) (lf 1515577)) (node (lf 1071971074416623758) (lf 3457357) (lf 8707800052675719594040) (lf 1071971074416623758))) (node (node (lf 11745353871) (lf 6510321749) (lf 1597564) (lf 11745353871)) (node (lf 57727112241161) (lf 68726792233005) (lf 136351119769646) (lf 57727112241161)) (node (lf 34638307647519) (lf 8389615675) (lf 9445480638052814864392) (lf 34638307647519)) (node (lf 132506252353743) (lf 3490139) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 10671562903) (lf 140752589619408) (lf 10603528222) (lf 10671562903)) (node (lf 1351139265060642858) (lf 111225898279995991999184976) (lf 15033172026) (lf 1351139265060642858)) (node (lf 5302198343) (lf 2105473) (lf 6494019616045590200356) (lf 5302198343)) (node (lf 118761551708356) (lf 3375481) (lf 118761551708356) (lf 118761551708356))) (node (node (lf 118759605084296) (lf 15638241477) (lf 475176) (lf 118759605084296)) (node (lf 1466419) (lf 136905641205973) (lf 1015884) (lf 1466419)) (node (lf 5302231115) (lf 3457325) (lf 7674674288259443916838) (lf 5302231115)) (node (lf 2023575) (lf 13087473688) (lf 2023575) (lf 2023575)))) (node (node (node (lf 13356032135) (lf 16711885001) (lf 13826023502) (lf 13356032135)) (node (lf 127005875298439) (lf 1117024664621465828) (lf 15033172012) (lf 127005875298439)) (node (lf 66524279021593) (lf 113643749955257345633878072) (lf 1062965522885083192) (lf 66524279021593)) (node (lf 53331750412365) (lf 3440975) (lf 9445777908613570691140) (lf 53331750412365))) (node (node (lf 1450127) (lf 8389369941) (lf 95667712540696) (lf 1450127)) (node (lf 57727649128457) (lf 62129856700463) (lf 12214435894) (lf 57727649128457)) (node (lf 105015575691422) (lf 114852675792889672658419804) (lf 8707691939896383438856) (lf 105015575691422)) (node (lf 16174948553) (lf 3473761) (lf 16174948553) (lf 16174948553))) (node (node (lf 12282159251) (lf 1990885) (lf 10603675678) (lf 12282159251)) (node (lf 61026049777679) (lf 141303419363565) (lf 13422395464) (lf 61026049777679)) (node (lf 99135164195684672269221896) (lf 70926621089889) (lf 9003074047650059616292) (lf 99135164195684672269221896)) (node (lf 974937) (lf 3473785) (lf 974937) (lf 974937))) (node (node (lf 86441664369572064459407374) (lf 16040927463) (lf 14227767336) (lf 86441664369572064459407374)) (node (lf 1515699) (lf 2023543) (lf 136353267253326) (lf 1515699)) (node (lf 100344827939109294114947140) (lf 3473723) (lf 6789194546121779052586) (lf 100344827939109294114947140)) (node (lf 5973385289) (lf 1335336) (lf 5973385289) (lf 5973385289)))) (node (node (node (lf 13490004103) (lf 1007709) (lf 15033720928) (lf 13490004103)) (node (lf 1035927981061849222) (lf 1117024664621449416) (lf 100067235512366) (lf 1035927981061849222)) (node (lf 16711622809) (lf 141303956185305) (lf 1062924286098046984) (lf 16711622809)) (node (lf 62128917192783) (lf 3424597) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 1712305) (lf 778271) (lf 10201169944) (lf 1712305)) (node (lf 11678343330) (lf 16175194319) (lf 131953610063926) (lf 11678343330)) (node (lf 1613893) (lf 14020088513050675347548) (lf 8707800026287440527368) (lf 1613893)) (node (lf 1728707) (lf 3342691) (lf 1728707) (lf 1728707))) (node (node (lf 1253401) (lf 1892547) (lf 116558836432926) (lf 1253401)) (node (lf 8781442908838841073806) (lf 141303419314385) (lf 131954818023496) (lf 8781442908838841073806)) (node (lf 114912455598217) (lf 141303889133792) (lf 7231889380094826070054) (lf 114912455598217)) (node (lf 103367511432038938879508502) (lf 3391869) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 104464276177038) (lf 9076870068535266164902) (lf 1015848) (lf 104464276177038)) (node (lf 2007205) (lf 16712130791) (lf 136353669906516) (lf 2007205)) (node (lf 12249124504285802504260) (lf 3375433) (lf 8781505956480817807402) (lf 12249124504285802504260)) (node (lf 8120967257) (lf 1597484) (lf 8120967257) (lf 8120967257)))) (node (node (node (lf 1171471) (lf 104576584825608356753915930) (lf 16107724912) (lf 1171471)) (node (lf 22542605918217) (lf 15772246187) (lf 113261375242286) (lf 22542605918217)) (node (lf 1564735) (lf 9445854497302812229816) (lf 6272640657369000624136) (lf 1564735)) (node (lf 62128917192777) (lf 3408215) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 2080579607) (lf 141302345441489) (lf 131951596797976) (lf 2080579607)) (node (lf 26941055131685) (lf 16040911023) (lf 13422362682) (lf 26941055131685)) (node (lf 125357748953282) (lf 140754267586750) (lf 1062950674377408532) (lf 125357748953282)) (node (lf 64327135043605) (lf 3441009) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 84628054252196339615170568) (lf 1597603) (lf 10604216350) (lf 84628054252196339615170568)) (node (lf 62125695688745) (lf 68727329415253) (lf 14227767372) (lf 62125695688745)) (node (lf 8560262138234951729288) (lf 3359007) (lf 8560081975002093977638) (lf 8560262138234951729288)) (node (lf 1777815) (lf 3506557) (lf 1777815) (lf 1777815))) (node (node (lf 1368227) (lf 62129453998121) (lf 131949717749800) (lf 1368227)) (node (lf 9076653869361651925158) (lf 2023655) (lf 15033401440) (lf 9076653869361651925158)) (node (lf 100948774286038799349235726) (lf 3490121) (lf 9445561724836340236336) (lf 100948774286038799349235726)) (node (lf 8120901657) (lf 13087719478) (lf 8120901657) (lf 8120901657))))) (node (node (node (node (lf 2617368583) (lf 15101272265) (lf 1335372) (lf 2617368583)) (node (lf 30239724216359) (lf 136905372803301) (lf 622636) (lf 30239724216359)) (node (lf 31339772715033) (lf 113643749955258445950943288) (lf 1080973870054113352) (lf 31339772715033)) (node (lf 1071970524325265550) (lf 3490125) (lf 8560226106682844512324) (lf 1071970524325265550))) (node (node (lf 13892837519) (lf 6510321741) (lf 86871619387416) (lf 13892837519)) (node (lf 26940786647049) (lf 16108069098) (lf 11677958190) (lf 26940786647049)) (node (lf 12819292335) (lf 2056435) (lf 6789167505832317108232) (lf 12819292335)) (node (lf 15101206735) (lf 3375457) (lf 15101206735) (lf 15101206735))) (node (node (lf 10268893319) (lf 106994141370981130044981282) (lf 10603560990) (lf 10268893319)) (node (lf 61026184060967) (lf 111225344864161882050265136) (lf 16107044922) (lf 61026184060967)) (node (lf 13893181639) (lf 70926889590897) (lf 9002776810074652622884) (lf 13893181639)) (node (lf 134154915848402) (lf 3408249) (lf 134154915848402) (lf 134154915848402))) (node (node (lf 3959676955) (lf 15638241445) (lf 13422362664) (lf 3959676955)) (node (lf 12282388627) (lf 16712114405) (lf 116562057658446) (lf 12282388627)) (node (lf 44535388921925) (lf 3359031) (lf 8707691956389057855526) (lf 44535388921925)) (node (lf 1108004269683425430) (lf 10940039198) (lf 1108004269683425430) (lf 1108004269683425430)))) (node (node (node (lf 1122313) (lf 14564270233) (lf 14228414548) (lf 1122313)) (node (lf 819750800901554310) (lf 1080992019110461640) (lf 16107044908) (lf 819750800901554310)) (node (lf 12416639129) (lf 141303956300009) (lf 1062953972912513086) (lf 12416639129)) (node (lf 62127843434573) (lf 3490127) (lf 9445795929609149972560) (lf 62127843434573))) (node (node (lf 1712271) (lf 8389369933) (lf 100065759117336) (lf 1712271)) (node (lf 1400875) (lf 61030076637231) (lf 113261912113206) (lf 1400875)) (node (lf 1614019) (lf 14020102025499227619436) (lf 9445561702846107680776) (lf 1614019)) (node (lf 16175079633) (lf 3490145) (lf 16175079633) (lf 16175079633))) (node (node (lf 10671546503) (lf 1876163) (lf 109961766567966) (lf 10671546503)) (node (lf 105015240155279) (lf 132507192074417) (lf 113263120072776) (lf 105015240155279)) (node (lf 99135754527523827993837576) (lf 17249018097) (lf 6494019617145101828134) (lf 99135754527523827993837576)) (node (lf 974931) (lf 3506553) (lf 974931) (lf 974931))) (node (node (lf 10671538318) (lf 15638257831) (lf 15033172008) (lf 10671538318)) (node (lf 2007219) (lf 8121147447) (lf 13825441870) (lf 2007219)) (node (lf 12249052440094493458500) (lf 3506491) (lf 7010555475006696325162) (lf 12249052440094493458500)) (node (lf 8120901717) (lf 548904) (lf 8120901717) (lf 8120901717)))) (node (node (node (lf 110511187370119) (lf 680011) (lf 15033172035) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 15906726059) (lf 11677417518) (lf 8486322024707295297670)) (node (lf 136351858475160) (lf 141303956185273) (lf 6125057697579801018376) (lf 136351858475160)) (node (lf 53331750395977) (lf 3473749) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 14027202697) (lf 1843297) (lf 113259898847256) (lf 14027202697)) (node (lf 128654538793122) (lf 16175194287) (lf 136351656640566) (lf 128654538793122)) (node (lf 46734412161093) (lf 14020102025498824900700) (lf 9445669789237164769288) (lf 46734412161093)) (node (lf 1990867) (lf 3211625) (lf 1990867) (lf 1990867))) (node (node (lf 1677893641) (lf 1892515) (lf 123155906297886) (lf 1677893641)) (node (lf 8781505959783715651726) (lf 9224480056519836713138) (lf 136352864600136) (lf 8781505959783715651726)) (node (lf 8560262142083443769540) (lf 3350935) (lf 7674611237864660615206) (lf 8560262142083443769540)) (node (lf 1777875) (lf 3416479) (lf 1777875) (lf 1777875))) (node (node (lf 6509813785) (lf 1908841) (lf 123151745384488) (lf 6509813785)) (node (lf 134152768077988) (lf 16712130743) (lf 14228095060) (lf 134152768077988)) (node (lf 44535523139599) (lf 3408201) (lf 9003074050948594499626) (lf 44535523139599)) (node (lf 6510288921) (lf 11678277678) (lf 6510288921) (lf 6510288921)))) (node (node (node (lf 43433863667727) (lf 2056403) (lf 16644333688) (lf 43433863667727)) (node (lf 57727112241189) (lf 68727060930637) (lf 116559910174766) (lf 57727112241189)) (node (lf 34638576148527) (lf 9187586568371679461560) (lf 6494001586253917896712) (lf 34638576148527)) (node (lf 123709085573321) (lf 3490135) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 3691192343) (lf 15101264080) (lf 136349643374616) (lf 3691192343)) (node (lf 59926672416811) (lf 16040714415) (lf 622650) (lf 59926672416811)) (node (lf 1026937276696404162) (lf 140754267521214) (lf 1153051255569743892) (lf 1026937276696404162)) (node (lf 102762974726248130400632900) (lf 3457393) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 101165338640520) (lf 8929278100447367282850) (lf 360488) (lf 101165338640520)) (node (lf 62125695672361) (lf 68727597867109) (lf 15033172044) (lf 62125695672361)) (node (lf 8560262142083443769480) (lf 3408159) (lf 8707655927592038826022) (lf 8560262142083443769480)) (node (lf 1728663) (lf 3539325) (lf 1728663) (lf 1728663))) (node (node (lf 1400995) (lf 66527500509225) (lf 11677319212) (lf 1400995)) (node (lf 9076626847213796245654) (lf 2023607) (lf 136355548954736) (lf 9076626847213796245654)) (node (lf 100949364644900102929465358) (lf 3375437) (lf 8707718983484380266544) (lf 100949364644900102929465358)) (node (lf 15101272277) (lf 1335354) (lf 15101272277) (lf 15101272277))))) (node (node (node (node (lf 11208351879) (lf 16711950553) (lf 1597516) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 136904835899593) (lf 13825065004) (lf 88859811084653856798556166)) (node (lf 66524279136297) (lf 113643749955258445950812216) (lf 1080977168588996686) (lf 66524279136297)) (node (lf 1712209) (lf 3359055) (lf 8707800059272789360708) (lf 1712209))) (node (node (lf 13892968591) (lf 8389402717) (lf 10200875032) (lf 13892968591)) (node (lf 57727649128485) (lf 16108069092) (lf 12214288438) (lf 57727649128485)) (node (lf 12819292319) (lf 2056427) (lf 8560081958509419560968) (lf 12819292319)) (node (lf 16174948559) (lf 3408225) (lf 16174948559) (lf 16174948559))) (node (node (lf 12282175639) (lf 1892581) (lf 95668115193886) (lf 12282175639)) (node (lf 25841409253391) (lf 111225898279995991998988336) (lf 16643981370) (lf 25841409253391)) (node (lf 13490512007) (lf 70926889590881) (lf 8560081973902582349860) (lf 13490512007)) (node (lf 1098997070630109380) (lf 3424633) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 1302559) (lf 16443547845) (lf 622632) (lf 1302559)) (node (lf 16308953267) (lf 16712114389) (lf 123159127523406) (lf 16308953267)) (node (lf 59928551710789) (lf 3359035) (lf 9445561719338782097446) (lf 59928551710789)) (node (lf 1777753) (lf 13087522846) (lf 1777753) (lf 1777753)))) (node (node (node (lf 40134926082057) (lf 16711884953) (lf 14228676692) (lf 40134926082057)) (node (lf 1035927981531652258) (lf 1117020816129425608) (lf 16643981356) (lf 1035927981531652258)) (node (lf 16711622839) (lf 141303956283625) (lf 1153025966802100286) (lf 16711622839)) (node (lf 53331750412361) (lf 3375445) (lf 9445831958406169002064) (lf 53331750412361))) (node (node (lf 14026924169) (lf 794719) (lf 10201022488) (lf 14026924169)) (node (lf 32438747504683) (lf 16175194347) (lf 116560447045686) (lf 32438747504683)) (node (lf 1630403) (lf 14020102025499227619420) (lf 8560172030501967134728) (lf 1630403)) (node (lf 696403) (lf 3514795) (lf 696403) (lf 696403))) (node (node (lf 12282224791) (lf 1876131) (lf 10603823134) (lf 12282224791)) (node (lf 131404458762415) (lf 141303419347121) (lf 116561655005256) (lf 131404458762415)) (node (lf 99135754527527676485877768) (lf 17249018081) (lf 6789167522324991524902) (lf 99135754527527676485877768)) (node (lf 974919) (lf 3219847) (lf 974919) (lf 974919))) (node (node (lf 12751986838) (lf 16040911015) (lf 16107044904) (lf 12751986838)) (node (lf 1515685) (lf 7986798647) (lf 123159530176596) (lf 1515685)) (node (lf 12249124504285802504266) (lf 3522875) (lf 9002803834970951778346) (lf 12249124504285802504266)) (node (lf 5973385241) (lf 1597480) (lf 5973385241) (lf 5973385241)))) (node (node (node (lf 13490135177) (lf 1007691) (lf 15033983072) (lf 13490135177)) (node (lf 26940786663461) (lf 16040943787) (lf 109962840309806) (lf 26940786663461)) (node (lf 11585104751532957909018) (lf 9445854497302812360920) (lf 6493992579054663139336) (lf 11585104751532957909018)) (node (lf 62127843418185) (lf 3490133) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 114361021612168) (lf 8657838161) (lf 116558433779736) (lf 114361021612168)) (node (lf 15704875170) (lf 132507191861423) (lf 12214829110) (lf 15704875170)) (node (lf 1026937276696404162) (lf 17248936127) (lf 9445795890026731372552) (lf 1026937276696404162)) (node (lf 1728659) (lf 3375473) (lf 1728659) (lf 1728659))) (node (node (lf 3825410069) (lf 1925315) (lf 131951999451166) (lf 3825410069)) (node (lf 26941189365801) (lf 2007157) (lf 13422788680) (lf 26941189365801)) (node (lf 7969930299079227113608) (lf 3514795) (lf 8707628905994274553894) (lf 7969930299079227113608)) (node (lf 1777863) (lf 3441021) (lf 1777863) (lf 1777863))) (node (node (lf 352291) (lf 66528037642313) (lf 1080980466318344232) (lf 352291)) (node (lf 93696104730989123407757334) (lf 2023667) (lf 131956428636256) (lf 93696104730989123407757334)) (node (lf 61028197556239) (lf 3424585) (lf 9445795908718429044778) (lf 61028197556239)) (node (lf 8120901705) (lf 13087653934) (lf 8120901705) (lf 8120901705)))) (node (node (node (lf 10671480967) (lf 2056395) (lf 16644595832) (lf 10671480967)) (node (lf 26940786663433) (lf 68727060930605) (lf 123156980039726) (lf 26940786663433)) (node (lf 34638576148511) (lf 9445854497302006923448) (lf 6789149491433807593480) (lf 34638576148511)) (node (lf 132505178595529) (lf 3359067) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 3691241495) (lf 17181712600) (lf 10201563160) (lf 3691241495)) (node (lf 59926403964965) (lf 1974385) (lf 13825065018) (lf 59926403964965)) (node (lf 125358554259650) (lf 140753999085758) (lf 6494001601647080685604) (lf 125358554259650)) (node (lf 102762089264516544363790356) (lf 3482023) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 118757524684936) (lf 7852597349) (lf 11677319208) (lf 118757524684936)) (node (lf 16174686383) (lf 68727597867093) (lf 16107044940) (lf 16174686383)) (node (lf 8560262142083443753096) (lf 3490079) (lf 8781442903887011250214) (lf 8560262142083443753096)) (node (lf 2023623) (lf 3383707) (lf 2023623) (lf 2023623))) (node (node (lf 1466531) (lf 108807751488355205487820840) (lf 12214255660) (lf 1466531)) (node (lf 9076653869361651826838) (lf 2039929) (lf 16107143280) (lf 9076653869361651826838)) (node (lf 1071971074416656582) (lf 3391821) (lf 8707746005082144538672) (lf 1071971074416656582)) (node (lf 14564368585) (lf 1597498) (lf 14564368585) (lf 14564368585))))))
set_option maxRecDepth 524288 in
private def p12770 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3c06741c5809a11741f881e305ea0bcc036847f0126008c2b3808508f9007e245848d038a10a42458075088a117400f81d1820a183200fc42908ba007c241800f03a1033e00c852c803f033c22e801f03a3122c03a84450922122c24685d9090a01dc14e85830a5600d4017857900e2036c094847c803f122c03a8445091a17640fa822f090a089411c83a7075a0f541d7837f07821244245800d090a0894105848d0bb211741f8829d00ee142c2df801f03c2185c13a828704da12342428077053a0b2404f8564838b0d2424841bf8686082c14481bb85e20c7a0acc2010389033e246820b08ba0fc41f982f106360c7c13082830b3a16a419c833b019e0ae42f4857a80b717fc24583f107e6124430a805b06860d2424682f102b20c4415380eb04c90566178814f81e20c5a02dc48b0bfe18542148075088a071424481590906178c22e8429020612441138615038a122418a848d001e07d4117823907520f241bb83590a6a06fc1a68275062205440a7858f03a206ec02d4535834e121c2428143026a052a18ac00f03ea08bc0cd827b0b620ea41e483770c0a05420e2c1b103890566245842900ea111430a83f107e60c5414481ab02b206fc1e984850c32184a1e9c04d00520e46001804900d906fe30a8491044e10a40fa822f04720e9c1ea834d0a6a0f4c16b8029062e078c0364159835e10a4248822703ea08bc00680550c3205642438133037e0e441ea83a70472062c24243158852122c30a848d0bb20c5429e8537091a12442428077053a00c42c64537891a12442428077053a14da29ec48b00ea111402683f107e6184400f4315891607d41178491044e01d4222848d0bb208e41d383d506fe003402a8315091a12442428077053a14f218ac48b0922089c18a461b83320a742c646178c32121c0ad81330c2e121230cc1450342057218ac48d062a007c0f0815d02b6061c0d08133090a121c30bc29d02c605aa0e2c2e70389185621483f107e601d422281db009a075407586148c1f0a2418b45ff891610a42ff860f0229185601c80028c1f01d42df84448c130b7c24481b10c1117fe22e8429091e042c24585ff03b6183c241800f00ea1114037804d003211741f88127025211fc046847d010a147a307c1ff0912123c245842908ba183c24845ff88ba10a4247810b09161244113860f091206c430480750bfe1112308c0490005183e08586108bff17fc30785cc8c27062c243461185be01d42228347044e07d41e983d5078a0c1c307c2ed0c1b16fc23f43d387a6182e2ff832e8c130b5c0e24607807a03da302c1350909180e0a281e48c03018402e81e3001a0c7413a81508bff0c8c24045dd8bba0dda2fec3db070b0ebc1c245fb832e12122fcc39707b517de0a5831986320dfa2fac2f10226164618d831f05c20a9a09bc4850912123c22e848d04f20fcc241815f026a164409b85888be706ac00b805f03c205722e6c1f3068e17322f8c10705da0c1a2e6c5cd065d17be1e283028b9304342e445ed87920dda2f5c043002e017a0efc2b306720cf40ef82fd0256009c2d745e981b611f22afc107066f0bb4184401f891a0fc422e806f00da049c0948337003e009423f847d01c2023424380db055602142af45e78566009419c81df0b5d17960b1818b03e608bc13e8135028605240bd838706e5178e0ca84848bc306bc0df40cf819e03822efc143029d17761e483ba8bb70bc418d45d9833212122ebc017035600da2eac1450b55174e0f0805e872f0ebc1cb438787be0e1a14ac07d05290ef61df83bc8ba3076c0f1831a8b9f021407b40b9833e02e22e6c30701f703ec1e945cb8b820c1a2dbc1b10b6d03ee1ea83c481f303e40f180fa8b5b16b418145c9808e171e10180608b8b08242e1c047021a01822c5c1350272162a2e0c5970789004600880028b7f013c093806e8b7b01b4017805e849306c412445bb835e04d40de436587be0d921ccc3df0732074a2dcc2f705f609722dbc203038916d60d682408b6707dc13b83088b6307c40cd8238840f081c11f45af834e060a2d6c1cf029d16ae159817e8b530c9c192825c84cb06d413245a7836207122d2c3af0759168e09485a1856a0cfa153c285054d167e15c82bb04b9167617082e504b911ee15782b104b90e4e10780608527083c1c9404d809a0a4a1d9c20b05120c7a1c9c06100820114001438d840e0d3c11f435f87aa0f4a1aac15106430e4418cc3d506e90c4e1e48392861b0e341e942a785e20a0412e8327055e0ce2152c3af06bd09c61d683af0799002e03d827100150a5614a80b485370bc40f2400b8016024a110c31903b20c8205bc0c7016e0a64110426d84da024c145800900160c4c18681e4827f04b409f4265864a0b52048c007012102061228355076501e603c8265010109260ff81c4818f0a6c05b408783fa08f203bc2a504920a9a002c077000a031c043435b87be0d6a09bc267026d11e6083810b085911de23d847905be11da2cdc1b1038a070c16b81330616054428cc3cb06f30efc1bc42d3840a06a411e4293803e01b2148c2d302bf0a4c1238290812f028404b851882b3057c0eb81588b330e9c2cbc3d507210e361ea83a686af058c0b6429786ae0e3205cc1450305018e14b80b880bb018c0ed805c8b2b07ec08483068b27116427c80750879) (ReplayFast.packedGroup 6 0x4b42a4409d85be070204dc1ab0a8d025e04e809b012e1504052852082b704b4097820d02b5152610181be8a8f04b40978017041a055a293c1a7026204bc2d5409b813a149c2a3809b0ab50fc6096812f07e1147612e851d0692108a2a2c20f036604bc17a804703c9150e03a83e681ff013c07f451d882e09721dac407026a103a19ac1910bbe1774164432d83d208e20e0c22b076a0702109c32d04260cd2163c29f058d145e13783e68a2b11c423582df08e50f2627d845b00ea10fa050c1f7014109be03a83e284cf114c09a844c842b09bc04741a388da11a40c58466812309bc04840ab8416083c00c40a98692186a053c1f1044e08e2003c0070429028e10181bf0b4e099c1e4813a814306540d1409d813a029c05080ab0a29027605180a9013a1472051c0a30a2d14fe0578542817b15142a580bd0a91028e051853e8a87035c2a1453d83fa08fa29bc225047114d61918362842b025417d826f068105e610a81788a5b16e419f435786460cba01bc02507a600da0d1c1350286088c0d18357070209842f683a702920c0411c449183b607840ad417d860e03ec19a407182c605f2011c02300e1123e0d28240888307b40fb844083a30744184448d86460a74198448984360f6a243c2a30661121609a85e08907169411c4271860e09c411c4481826a068a23fc13502e5067e0a2819f02b9111616f830687e3082c1448154872307ac1c8426b84d616a21b3c5a90671067608582790615007e1b3819d0686007c1eec209047d06760ce8367003e0f1e10481bf0b4e0f0613382d30275067600f8367041208fc00f819d088a0d9c10483c104790b561e8832a833b067424841a384520d5c16a81bc833b12242428367033a07b41a7848e833b007c1b38209047a08a41e38487033a068c241848d026a0fc40e783dd091e0b7c13b83f3837a170418143f1803e0d9c104823d078e121c0d1848d053a171423f803f046608a40d783dd07e2123c10b82df05da0cac1af81c8878f058c1198229035e0d9c1e3834f091e0b7c305848107a2078e19181e287e30d9c00f85c508fe00fc104823d030e08cc11481af07ba123c1a882ed091a0e6414e837d02dd0f761a7836683a307441e643c780ca120218ac31507b90d9e1e38367003e0e8e10183a2878f007c00b8367003e080c1f883f3078d147e13285ed0735142e006805c8917005c02e43cf82c6078a1b8c26702790d9e1e7834306e2122c00f83f107e612441a38367091d0e0e0a1838288fb09f42af43cf86e20f3c241848b0912088c0f48491090a065409a8239074e165c0de801f07e20fcc16f848f08bb083c089836e83770d340dd436f85e20dba1bfc2f106710dc624583cf090612340cd8489044607a400f84910692071c1d4826506e2123c13b82df06fe0c2c006810300b90dc6246848b0912088c1e7848309220d240e383a90bda0e9c2cb819b03d2181400f81bd05ae044c1b8437f8bda09941bf4429808601b21efc15702ba098c09f43d584ea0c0a1e7c01f041a0fc41f983c9802e0f1e02f8045005d0f0602185bc877f044c02e4355826a08a41aa85e0876b17e4195417384c205ca17cc3a90bda05420dac16f042e0caa073c2f901ce06d2190c15101cb0c840de404b8096039219bc109066d09fe0a1817a847709fc11d83b486ff0b7c13b85ac80a301441bf43b18b3206f21c8c1350bc205ac16ac2d507290b0e0268390852f05e4161829707810ebe13083568633052418c816a872300b41c843ad83b601b2072c0e500710e8e0df85a70743099c09d439f8b8206f2024c04900710e6e1cd8302873b0d1c16f81c48737073c0a4438382c605e21bfc04b00050dee0c6829d06ef05ac0bc838706f90dc6107860086df0d342c84367841e17d21b1c2270b99077e2f381de86b308342f942a7869a0a9a04fc19f0ba9025e04f809682f708c40bd41c1835e07020dec1af037908e6117823880d708cc0354179846205e20bec23102f90c561b8836e84370ebc10d41d1875e0742188c3af06f508ee1e7823a85ab0efc1c1426d877e0d8a132c3c9078d074e1ea81d284c30f541bf41e387be078a122c3df06cd08ee1d8824484370e8c10d41e3873e086a0e9c3a1043507461ce81d283930e6c0e941c7845e16c2037c04300dd07161768594836f08342f5409180f60242031c07d00c504f6096813c836b06d416a4039836e00e2049c07b0125025603d8094816701f4059408f80f6023a046c07b0119070e0d881c8837f06c40e1415f8362071a09cc12d027104ee096813a816b01f405a40e980fe03a2067c2f704c9031e03e80c6805f000c020805e803f007c01783430b6a033c247802f091a0d142484137840a08fa067c02f0686081a017c02f00b706b41a88240805f0e34017848f08ba123413c83f3047e0b4c0fe848302be12242c58484805f0e34247845d091a09e4169815f005e07f411d82d3090617ec244848307e6121409a81390b0900be214845d05a6120c007838d091e123413c81fb021617ec242849100ee0a74304859b026d007e214845d091617fc02d8075088a007c06782370b7e11fc082845d037e120c007804d07e211fc0e281db00da008c23e808d010a158c017851e838b0d0c1f883f305e21642067c01f0852122c03a844508ba0744026842908ba0d340e283b30906)) (q (ReplayFast.packedGroup 6 0xf1c0348005029a1304104823d09ea08b416984cf035a13c414e81a509ca007c0b780b080d306e4002814d041208f41ee82ff06a2171403481a9003e01dc148813904d20a8407b813504ee162207bc4a9020e1192034c005029a17141ee835103da06bc104823d030e06a40d2801f051603dc16f84b709ae13b4176813504ee01a207bc2a103da067407b84d685170a2c269820308dd0a2e16f81ed037206bc17f823309721414176803f034a141c23b814304fa0742134c4b3020e11ba0cec229026a09dc0ce421b86b600fc032811f03c601ac0b0856e833b07dc0ce41d58a9204b405141cf85da05f20a6c0050826105c27d846d07be08b426883a30a0609f427782df026a06f40ea80bf072a073c08183790a160532008c10d009600420eac1ed07e500160388004833b06f41ca859706f20f141cd40d582860c62038c0d5087e08b4169843100b610ec14e80710856152c21a851f086e05bc21783230ab60caa0b7c163032e0f6c1c2816e80e30354169843100b610ec0cb8277087e0a74116801f01b20b241db83b9070e01c421a81a5010e11fc21b415185fa04941a0411b85fa04942d040d581aa07ec16984d7078213d4114813500b613fc0cb835504ee05440e7814906ea17b413083bb003e0a84164816b01b2058c252854b09d903561e080d505a6016c00f805900ae07ec151811b013a0c8c26283550975046e15184c1099e13c4058819704ee0f6c1ec8311077a177c16484e501b2152c24e40d587820b4c02d811b03f6007c05883d704ca035426784d305be067423240d5823602c41ec83bd07ae09941e882a3045a035416f84f1032e09dc2d982c9039a03640f1849d02c6152c27240d5854603dc0e5854b04ee035208dc4c1098a075425d40f7845a05f410981cd07ae099418580f702c60b542628277097503de27482770999035626284a100ca048409f4005800a10e2058c22d02d1020616f832e800b0014085846c800b13ec06a84b109860bb41168415082200ec0fd80650646047c00f82a302d205f41e883d705ae0b7c16e82d906b60d94122826509de01ac07b8119066e09a40588249010213441b0827d0009035627d828b003e13ec261848706ba0c8c032822d007607ec11982ff054605a41e883db048a046c0358119003602b417e81250ac6086c287850d06a60b2c16780d4823713ec2618487078a0c8c032822d04660bfc08d82fd0ac6086c0d781cd09de0c1c18482d70492134413e846c8ac705840b184e7057a009c19f83cd06a50a2e26180650516127c00f813f864608b409f4487864608b41af8487003d01c60c6801d00e10f3615983cc8517130c090849e84ab0934129828a849f093c12a828a82cf08cc032832302cd0d5602b805906a915060a9813a874307f42d383a1040914ae295805700b2144a29dc2fd067d0b5619181e305a914ae29d80550a550f062a383c10409078e11981e28a0707b40fb85028a6b062c29b40c181820c1a1e6c1a703010c5615b80270301080e13e8229026a02fa0b2c165072e06f209fc169015e04fa0b4c323090d04fe18a811880df04fc0b484f700de08941e68127096607cc11c83a904ca13fc1018564879b06540db84d282d304fc27b816909a6065420d841905fe007c1a984ff00ee0a8c161858c82d313dc21d85790966042417684ff02d213c412482d70a6a13120b4c10905da07cc112839d0a820f342d2853702d2158a2bcc5bf027d15d6012806c827f04fc27f456f803606122b2c5f108dd04fe2b2820309ee04fc2ba420385be15bc10184f08aeb07cc11284d307620e8c278456f85ae0b7c2d384f0827f1594106813f0b4e03c4245413f85fe04fa2b2c4f708ae01d421d41d3841a170a0b3c35f0b2e08b40f682df037a059c0e943b1832a04d41d8823889230a8c1094089811216a20b3c16706550f7e00b820d002b005401740118022017209fc20d002e005409f805e828f051c1ef439f815e04620eec0fb0395075616f856480e30aac03840c181f60caa05fc1ed073d02f60ea81dd00bd02ee05e80bf018202ec2ba40bf8b0202fc2b7413f82b6083400b802f049e095409f828b0921159e03f807b01f914860eb85d282b7005c290815a83a706bc11481d2860b07dc116813505be0396072814883970c140e5830a86ab065c13b83548acb08a40f685648ac70b7c2b1456584ee04d41cfc39f0615078e03281e2813b07b404e4015808a005402f4373841200c411e41b5845a07cc11c83a706be098416f81b480d308cc0b1814302920dcc1c3839900d205ea0a8c1fb0b6609dc1e283cb0b2e0de42f0805502a1147e0c68163053a09dc28f4297853a09dc0cb816302860a5a2b1c1ed02f9156e16b85468a3f07dc11682df026a147c1c0816a8a9706940c181d70479060e01382bd030514662d3820505ae04cc18585190291151e0fe85a6891b06941d6c3ad047912161148484888308b4246419d83f606721aac1eb06a902de03e80b6866f07ec19b432d84460cb21d5c1fb08810bee0e3819b07560ef416442f785f60bdc2d4847b0679150616f85cb03790dde0b1837686f7058c116837a837f04b40df429b88460d1c20f41b3836604bc107829a8a43094c126828f01360a2a241c48307b506d611681b4840b07f40df41c1825a04bc129824d040a06a41458154814b) (q (ReplayFast.packedGroup 6 0x17ba039c127009e01ca04dc34d023502561c6841701360f8c2a1838d082e101c112840b0196100c178809b07c6095c12980010b7e05b41a685a307ee02d404a8407025a056405d840e82db108c203840b0806026c1f1841b031a056420740cb81360f8c1c6841703ea102c12b825904b6094c126824f083614740c98423044e08e41d3835f02ce007a04dc38d0816108c2038163082e062c096825704b2096c129824d0a92103c065851d0366106c021809b07ce032420140cb825a152420781e9035e0c8c0da8065042e0f9a064c22d035e04d40f581e306fa0e3c0b58329037902ee0b18143031204d4043816d071205ec06480cb0aa5021e09a81ef017606e402a8086849f06ac1f8423d85e20d342d1418d83de0a741168163031a050c09a839102d60e042f68055029508ce0a1813506f507b61a2829680d30d1403441c9846206240a181af045204d41d781c88253122422040238252008a0e7c1ed05be073a104c1270a7503960f581350312050c072414585e60a0418f40ef85e2082c0b4831e817b0bc40f2826b067502ee0b2838f070e06e204bc1f705be120203fc263062d01ee03f807b01f10106020821080bf05141a3834b09fd00ce02f80330465024e00284fc80bf0dcc104805f008a171404b807b0126094c0174097847a08241ee837300ba03c42db80bd016e0d4403b80ef003e02ec28a805f008a025c12a824f005d034e09a84d480fb01ec03e80d285071254223811f092509d60e680630671055e09a815684e317f419941f183e206540588269861a14da121c323073d08f61a783dc8467082411e4217808608460898392836b062c29b81b507490796178833e8017082412140098016024c00481e4840b0a6c20b41fd82860c120cec347033905b6130813502d9074e032803f023e01aa0e8c20f0635073614c80b4836b08c411283ce8363009424641a983c201b20cfc4a5069212820b9c4b3069212da088c04705ea04442b34169850e0a0c2d44167844e0d2404e40c183d203020b2c1eb09090576114817282af07ac190414d84f60bea0a2c501069213f200ac1a10029050609084a681ef124425e40c1844606f204ec323053e0cc2043c38b0bda0302030c2f70675016e0cd8199099501460ca8496802b05140c14013802611cc009809d00a213fc00a84d704ee021c25b82ed007e018427a81ed035e08cc0568107078607441b281410286016c27684a5034a060a04ec01300a213fc00a84d7010e12dc03084f509f6088c0e383a904ca02b423940518026021c25b806109ea07b40d7801509ae11cc176803f046602b4083827d078607441b281410286016c27684a5004e0adc2d7401580a2004c21f820d002e10842118014810f004c028843f0b8a0144009843f00c213d427d81d309ae088c0f6810d00ba11cc271800d04fa065409a82f9047101860288013087e10840ea401380a208cc0098087013a10cc26d8209035e0b7c0f682d3099603dc26f827700c212ac01f82ed06060f0c1cc814309b2069411e406189be09dc1048047047a08240c381a500c2136207bc20901ed03060a181890295021e0098051013a10cc04381a90996069426c814303ee06b426f8277030e07f42e484670956041c28c409d802608d4002407184ee058c06a405b807e048c2e7405180a201d427d805300e2138a028c0530026014403a805b029a004c1698005099609dc0ae80c105be07ec1918165078a0c2c02b81570139059619182df04560d7c197415d8026021c0d281a9030e07f403a805b029a07ec00284cb09b209dc0a1851900ea004c043805b029a015c02c8547040a055c174854100ee144a0abc29f003d053600284de821707ec08482ed03a1016e02d80128183001426d40bf86760ce415a812a80a301c425e40138026053426e40138026030411381f302160b7c0288405080e12f42338323065e0f5c13285f1002212aa028c2df003e089c0f982a3076201440da84bb030e083400b848b0a42055c0ae8103017d042e00f822703e6130426d846b02d20f6c1eb85a504ca08e40cc819500de133c1ac820d04ea170c2af84ae818316dc16b81d5074617241fe848b07f20c8c08182688027042c219810b018205342178051086e004c23c842680a307cc11681af05be059c1d3832d003e0a8c0b482d502ca0f6a009c42f07c60f840f9822d0362012c00f821702d209240ff83db07ae0b5c2d28265047206640c5806f086a0144001860300260bac1ea819e82170304085828b00ea11d2060c271086609c4108814d03e608b4060843705220b7c1d88430818310bc191814d03e608b42d382d7003e085c151816901820f441ed81cd0b4a078c11c816102c6066421a809f00dd09a61768362842309c4219827105fe09a41088291829a08b42178437035e0b7c0b383a7065a06640c5801f00de10d4151809f02c20b52138c271051701d40a64217845a085a134c1ff03ce09a4219827180ea1372134c22d029a01d410bc431032a08e41d3835f003e02c4217411983da1112034c2df00d102b60fb847c8107046400d8083015a034a0e5c3cd043e077a05fc13304ea02fa0dcc1890705018616f81b90396040c03041b983ee0f2c1bc85df001a017a0cec22703e609c20b7c22d0662085c0b540f7835a0d441214069832e0672002c005029a) (ReplayFast.packedGroup 6 0x169c0d381d70305020e08f806506b60d9412281d30106095a05ac4e702c60b5c18081c3049204cc268824f01a902661168065064600140d782df00d20f440f1817b02c204b427340718266070a034c2a3045a0cca016c2d705be16dc2774019815e035c29f856b01321532005c1210485001605a801f0032123c2da8137040e14f4016800509e6135422c84eb0a02131c27e80810015001600c802d0482061c11f81e7091e16d409b82070a7a08d4080807100d2115c26284e909e2134c040800480e313d406884d709da13fc114807080d301a41a2800481ff10bc21a8081086d021e09a8229010d03ee042855c81f3018c0e640b5803209041c680b500ce06b427184e104b60d1426f40b5803200b4227409782c6050c0c4839906fa05aa049c22d04e205aa043c14306ed02060b18189019100a616f822b023203ec1ab4019803200a41b9834f05a610c42198343046a07b421e81b1086a0d44011843b087e04bc2154079810e113a014c343069e00a4033825b046a0d4404982d3002613540cb807901fe0f0403b81cf027213cc0058135010100a61a7835105a601e41a183c10052096c034845681130d5c109829f0989021e053845300b21132040c1a50b0d01e6271835109fe0b4c26b819703f200641e0801f00ee13d409c8101045204d42c38035034a15fc27681630286021c1608318805300640188028806703cc03c831c805300a41d6401986860d4400c8089069e00cc27e8013010216fc22b4089869e0d441a180190066025c0444069889a11640348452801708b4009806509e6002c275408985a608d40f6843d0b7e0e840444097803e040c12c4089875610fc218842f037210b421b832304ee0bb405a4081887604242594055811203e2029c05308f2041425a401986a20d0c1a782d3003213fc27e801308ae16fc25982ed04ba0e84278401985a60e841a7835106860b4c019801f00aa008c0d885bf00ee04040408501087e12dc26b84a509da0aac00c4081800201340ee80810a5603ac02480030812103420280970801020627984d5094613ac11984e080ab007c16980330382073c14f8323037e020422c84f309aa01940d7822b013a0f441ed839704b601dc0cb817b02ca13ac0d2805481030b4c009844d0102114a0dfc1bf0879097611582df02320f141af83570989077621e8437036610b2040c27703ba020212dc4e10026113a12cc077020214aa005c1af0015095e176860684670aac119405580aa14ca0b7c26106be05ba0f6c1ed084902d611580b4810308ac04040d381a60932127c24f032a062c26640518932014424f425588720424258414f85e2053a127c4d10312139a0fec1e500bf017c0fe424d89c613741a384e0846308c420c422588de11b41a4847280bf017c11284f88463104c1a48420839b073419e4225868a13ea110c46d08e60d1c23841ff824a14ea0ecc1d703b209cc1b341fd80be13da0f5c4b1093e021423641c983d6072206dc46d09ee036c24f41f789ba13bc09a84d080db012c001402d847e076c036802d048106ae0bd83d1016100be0d5802e8127024c26f41ed8866001421e41dd85be07720e7c4c70026112a0e0c5010026116a0dfc013084906f6133844e837310dc16f843c824f130426382df09910406080829f0542138a080c4ff0546137a07fc4fd053a1382027c04f024e0bf408080fe836b0ac415782b3000209720d9c22b039d025e0c48096835316dc07885c6831b058c0c6419984020b8c1428316831b062413f4151824a054403d815a819f033c0ad4171826605c20bfc2f5021e0c720bdc231079d02e615980b882f309b4061410181d6040207fc2fd024e03fa088c1110a8a11720b6c10f069a08841408285054e16a4073415b857a00042cf41538b520dfa0a7c20b062d02960c880a4828f061c0c0401984620bb40848277032216cc0a183c300320e1c0bc412d834e0c52030c12d00c105060e6837e802f005c146413185ae0742052c1f9001e0292097c2ab03d900961598025035216ba017c017041a00bc0ea814680fb00a403e40e5825e04c40bf800080b308a4072405780b2015402b852480b3144402c853882470a0c0a0811d0246112a0a0c1410891052610582f1069a183a09ec3b30416053a094c349025104b6192832708f614b2094c19904d21102085c153027100e601c800281cb07ac2dd40d189ae04d427a407f827a0dc403f40cb8452039205dc2fd04e902b629380008123034404840a788b6114c16f8458800300041ff40a584f6177a050c0af012b021406b854c803300f4085400b864608c40b181288003025420f840b0142105c00083e700320d0c00583e30196106c1a284228033004c20f400187de107c205800106860d4420d81c10b7e09e420183fb03ee050c0c880ad07960de42ef8149001e0f8c05283b480030fbc20f812d04a60934000800b026e14f41f18403051e00641da827d001e14ba050c0950816107c05380bb0806145c09684070a92028420740bb814e0f9c0ad826e814f029c201815b07c6100c20f829b0176103c0ff81be817716fc20383fb031602ea053c3ef083e063c211829b014e0ea413280ad0b7e0fea005c407001604dc29e8187035a100c2078423083609dc0fe40cb868601d42da841681770cb41d48265073a108a05ac32f06be)))) (q (q (ReplayFast.packedGroup 6 0x40148013095e12a40078227003e009425684ab007b063c01e4013800208bc015815903ea00441a682f1007608f401b82270052004c00f8005009a0094046803f0996125c151824f010a02bc04a80438aae0b442aa403f844e07d4007803f010a02bc04a851b006a08dc2aa403f893a014424d8499007b050c0b18135054617dc0b54029864611ac2308465007a00a201bc34d00c60502014c1af08be0fa41f682bf003e001401281a308d2119c0a18163026a0a8c18c8093012e021c12f82db05de0ab411d40138056004411e82f1069a00ec00f801308e612dc26484a50166013404680288027007c00984a7095207c42554013803e004c23184bb092a003c04280d7009a009404684bf0a4615840c780350ad1004e009801f009a02340598029093207c424b4029810a02bc2ac4013803e11940f884668023007c002801302e608940148011069200da008c029044a05cc033801f002201340cf80e1016602340504013803e004c23984b7099200de27f80dd0046013425280e1011a02140578509016e0252009c1f5002612cc25381290955004e009801f098a118c14f80dd0046013424a80e1011a01dc07d4013844e07d400f8013007e04a4058841908360f6c2d28023047214d40708187006e13a201fc1f5003e101c20284df0132008c26c80e1034200da01dc289027900e61a682f105ce08040cc81490276057a005c065001500be010842e805b0b84073402b800e007a014c4c906921312010c0750895004e00f80130037134c0f884de802707d4113816707b6169402d82388023008c22b400185fe000400f4007800e1404000c007000a13ec2108423000200440218429036e028c2ba801b08e6138c26b84f50bca13b2008c0070992000401184a50b7e12dc08e800509f607cc21f81090022004c01284ed09c614d41d2836504ae02142394013800e132425280af000a13fc05980d90025004600380010b7e12dc21f84c900461294057804d000a00aa000c0070992108c210800508b607041a1805f004211cc00084a5015e04840088029096d00462118421002100062118421000212dc271802f05da00fc26b83a309ea072400e84ec804300141e4401386a603842b840078042001c00284f9098e00b402181b7085215d426a84e1003613ac151801303e100b60108007098e001427c843d03ea00b401c83db0b4a00ec27e802509d614d4270403b8252138201cc4c701621382016c005000e10f401085bf096a131c01184a3015e0134015c0b30055004e002824d02c613e40c584c70646089c26a818d071209841af816b00260cca015c221022a023402980850a9d00860158007000a116426380650042164c01684a3024204fc270402d883e107401684fd09c200bc0f884d4805b1074113816707b616940e384d503aa005427984eb03260cb2010c007098e1164032802b000a164c11b8221005a128c05781210486035c1b5826d00421382016c05f083e1074126802f09aa0e8c01684f309d603240b0812c805b13541d1808109e500ae003800509f100a6095808501f201842a88247011d00760ef821f0259004e09980d305ae070c2794007803a001c0148013008606a42df81b70aea00b416f81270056133a016c227000a00b41ab80f6805b07cc1ed83d70b4a099411c81a3049e17c4255402b83e2136a000c10d00ba170c0eb804705fa159c00880010062060a009c02903e6001c00e8013088600ac1ed83d7072e099401684490be20b5c2db80a6805b170c2e4820d00f100ae22580b1089d00a6003801d005216fc0028413082e00b425881b7014611b426884dd09de041c1014029803a001402440218546030a003c0070b7e020c03481f3003a00840568025005212fc21784a7097a14d40c582ed02120a8c1d3819d02de0b5c0388126805307cc113800500520a8c05883db07ae169413282390a6a093c21a84ad021206cc0e2806b09c900a6191804d0866101424c84ab015e0bb4084802906c6136c16b85a703b602cc1e9803b00710086003808300d207cc00e800506a601dc08080b30aee00841ff83fd097a131416180a8804302bc24c81290941001e0418069003a073c0f9800500260f941f38447089e02bc09481f1016201bc22683db0b4a14d422882b3013e02e410f80c70042000c02581230256001c015856d0ae603142a8408380d200740118083039d026611381670326120a041c02303e6004c22781f1016211341ed80150b4a14d4228406b85ae0922034c01d000a10e40fd84c300d2127c00984550b7e12c412a82ed023a00a426e84ef054602c4116813f02fa0f6c10c82d7070a05c40e14069800a007401180498026115200ec0050686017c1a3820508260074016822100d2127c0248455004a06dc05184e709ba1344277827d01950126002802d09860c8c0328121048609141e8804880d3001426183230046046c06f84550962019408f803f00d201ac00d85d709ba0e8c04c84ee80d30014016835d06be012603484dc803b00141a384c3082610e400e84550046013424f80af07a6000c0598049007703ac02b401d868e001421c84c30686019401d8083093e0484121836d054a01ac00d801d0396139a041c347000a10e40fd84c306460d0c08d82b501be12c412a84dd054608b404c84ef01060f4403482d7016a) (ReplayFast.packedGroup 5 0x10ca010c01f000e0044009834d002a0084008801f000e004c1a68015013602ec04d80ad00520b94170834d021e01d41f2844706de0a9c0da80af02a6076402b808b015500a61a6810f05fa05b42e88566802700442df802f003e001c0ac8029086e07a40094029802216fc01440278416009c0bf4023821e049403d82e501da01540114027821e049403d828702d2008a00ac04f002a0822011c10f005a054200ec5bf0021005604880728023001401582f1002212c427d8439004611540ac801f0986047c00a834d00760074095849f03d600dc01f81e4803b13441a684ef045606bc0328323003a139c26e80810355005600284b108aa130c08f801f08da13ec27b829f01ba0054095849f01c215f405782950ad9005600f800509ee03740ac84ef098613ec11581af082e104c013820b002a139c01a834300720dfc15d82b90b3a053c2ed828701d6033a01cc16901de03c40a74035813a0f441ec835b03c60ef40e9817502ee0b1a013c01f09ee037427d829f09de07bc11581af05e21344007827b004a0d0c01e81fd06fe009c10f80cd0072139c0c2818100ee07dc0eb803500fe14c201ec27b05520af427380a5032217b41dd82c4804f13ec00f84ef035e08ac0f784f701ba1344007827b004a0d0c14f837f043e00e4273802700ee07dc0c0857f021614a201cc08109b9009614f809d066a0f441ec84e703c60ef415e802702c2051c1644023800a0044261801100560bc4011834d007200ec002823d03d6127c026801f006e02340fb80af0272154a011c005002213ec27b801f053e13dc236801f01ba12c4011804d01c2127c0f5808d0aba02bc14a8094802300ac1788159003e004421f842f086e07a4012842500260d3401d803d069a10b42178425023e109c00f812b085600dc0f28085007f02bc10a8550807b10c41a6842f003a10cc07f81f0804b00ac0ac8011086e07a4217843f05e2004c1a6803b047a10c401b801f085e10ac057842701ae10b4042804d004a023421a84330a9a063c1518042802710fc21d8129086500460088005079200ac1788159002200f41a6803b003e004c024812b03ca0acc01f4049869a007401fc03f00ea113201fc1f5001e00fc0ca82a300ea114c22881bd0286052c0ae8374807f01d4227403d804200a600283c903ea01d422b8129089d004e03a84428023007c01582f100220d3401d823d006e004c23984b70992135c252800f010a02bc0268025011a13b404a851b031e00d42aa401380560044178834d007607d400f8159044e004c26084630976003c01284bf007a12f2009c2270056004411e82f1069a00ec0fa8159045e)) (q (ReplayFast.packedGroup 4 0x56400f84c309de0c8c032811f035e08ac00983d1048a078c0058117093e038c00e821101ea078417082e502b6086c273816309b9000e007802b02260bc40ac801f000611cc27f84f501ba088c00b83bf001a122c26b810109c609ec0a6801102ad005e0cd848b09ad000e007802b05e2044c00a8005008200741088045002e08c41a4841b0005005e00f8113002e1314245801a802f044c0ac801f0422078411382f1041e005c18e82d701120f6c2d28397038e008419680c1030e04cc0aa805a8043122c2674017803e044c1df8041044e008416b82e105ca0c3c04483db0b4a071c0128023025602f41298016804b122c200402382b600c40728292804303d4074824b04a2005a009c323053e004c04e401d841e00ca00ac00f042e00aa009c33300230d0c098400f8002001400882fd002613e42098417021e130c007834d02da0dbc17082e501da076c0da80fd02a6022c036400f800a004c27b84fb003a1154007849f01b6007c14f800b015e05e41b5400f800a004c00e84550872105c27d800109f20044011815909de06bc11581ef004e13dc236801f01ba13ec14f843909a2003c13d803d004a0d0c0ff401380220bf400f8007021e0564009834d01360ecc00a80ad00520b5c010843f085e10dc212842b0862002c1b4831300b2) (q (ReplayFast.packedGroup 2 0x400181110055000e000800f003e001c107811305e2085c1a681bb028a02fc0e8821d01e600240028003015a00dc095845d03ca0fac1fa82cd003100161fe83ff08b9000e15a80ad01be117403e83be8003003c0008047003e08440034001802a003c0008005000613e427d841309ee12c422a811305e2) (ReplayFast.packedGroup 0 0x1e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12770 : (runProg 5 (evenMask 217) (s12770,get4 s12770 0) p12770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h32 h70 h72 h78 h84 h90 h94 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12770 := ⟨⟨⟨⟨⟨(R u65 Z27 65),(R u107 Z2271 107),(R (R Z4554 u32 32) u96 96),(R u65 Z27 65)⟩,⟨(R (R (R Z932 u66 66) u84 84) u86 86),Z2659,(R (R (R (R Z5454 u32 32) u86 86) u93 93) u96 96),(R (R (R Z932 u66 66) u84 84) u86 86)⟩,⟨Z1412,Z3063,(R (R (R Z5786 u32 32) u96 96) u126 126),Z1412⟩,⟨(R Z2046 u111 111),Z3674,Z7683,(R Z2046 u111 111)⟩⟩,⟨⟨(R u72 Z333 72),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R Z4582 u32 32) u96 96) u126 126),(R u72 Z333 72)⟩,⟨Z996,Z2750,(R (R Z5547 u32 32) u96 96),Z996⟩,⟨Z1586,Z3104,Z6801,Z1586⟩,⟨(R u72 Z2082 72),Z3735,(R u72 Z2082 72),(R u72 Z2082 72)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z2485 u80 80) u110 110) u111 111),Z5023,(R u107 Z542 107)⟩,⟨Z1108,Z2847,(R (R (R Z5711 u32 32) u93 93) u96 96),Z1108⟩,⟨Z1784,(R u127 (R Z3263 u111 111) 127),Z7406,Z1784⟩,⟨Z2178,Z3831,Z2178,Z2178⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R u113 Z2550 113),(R (R (R Z5353 u32 32) u84 84) u96 96),(R (R Z614 u74 74) u80 80)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u96 96),(R u90 Z2976 90),(R (R (R Z5765 u32 32) u96 96) u102 102),(R (R (R Z1249 u84 84) u86 86) u96 96)⟩,⟨Z1890,Z3506,Z7511,Z1890⟩,⟨(R u107 Z2239 107),(R (R Z4082 u32 32) u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u107 Z2275 107),(R (R Z4562 u32 32) u96 96),(R u65 Z128 65)⟩,⟨Z980,Z2671,(R (R (R Z5467 u32 32) u86 86) u96 96),Z980⟩,⟨Z1423,Z3077,Z6354,Z1423⟩,⟨Z2050,Z3682,Z7823,Z2050⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(R u45 Z2334 45),(R (R (R Z4956 u32 32) u86 86) u96 96),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1005,Z2787,(R (R Z5663 u32 32) u96 96),Z1005⟩,⟨(R u127 Z1618 127),Z3169,Z6825,(R u127 Z1618 127)⟩,⟨(R u72 Z2093 72),Z3760,(R u72 Z2093 72),(R u72 Z2093 72)⟩⟩,⟨⟨(R u107 Z551 107),(R u113 Z2507 113),(R (R Z5248 u32 32) u96 96),(R u107 Z551 107)⟩,⟨Z1164,Z2866,(R (R (R (R Z5715 u32 32) u93 93) u96 96) u126 126),Z1164⟩,⟨Z1858,Z3278,Z7432,Z1858⟩,⟨(R (R Z2206 u74 74) u110 110),Z3861,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩⟩,⟨⟨(R u16 Z729 16),(R u49 Z2579 49),(R (R (R Z5375 u32 32) u84 84) u96 96),(R u16 Z729 16)⟩,⟨(R Z1306 u93 93),(R u90 Z2992 90),(R (R Z5770 u32 32) u96 96),(R Z1306 u93 93)⟩,⟨Z1955,Z3593,Z7556,Z1955⟩,⟨(R u43 Z2243 43),(R (R (R Z4273 u32 32) u84 84) u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z2294,(R (R Z4569 u32 32) u96 96),(R u72 Z172 72)⟩,⟨(R Z985 u84 84),(R Z2679 u84 84),(R (R (R (R Z5471 u32 32) u86 86) u96 96) u126 126),(R Z985 u84 84)⟩,⟨Z1449,Z3093,(R Z6751 u74 74),Z1449⟩,⟨Z2055,Z3708,Z7844,Z2055⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(R u45 (R u43 Z2393 43) 45),(R (R Z5012 u32 32) u96 96),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1051,(R u127 Z2818 127),(R (R Z5667 u32 32) u96 96),Z1051⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z3182 u30 30),Z6865,(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z3767,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u107 Z558 107),(R u113 Z2512 113),(R (R Z5270 u32 32) u96 96),(R u107 Z558 107)⟩,⟨Z1193,Z2882,(R (R Z5756 u32 32) u96 96),Z1193⟩,⟨Z1863,(R u127 Z3298 127),Z7493,Z1863⟩,⟨(R u43 Z2223 43),Z3873,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R u113 Z2617 113),(R (R (R Z5379 u32 32) u84 84) u96 96),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R u127 (R u107 Z3031 107) 127),(R (R Z5775 u32 32) u96 96),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R Z1968 u6 6),Z3620,Z7577,(R Z1968 u6 6)⟩,⟨(R u43 Z2247 43),(R (R (R Z4330 u32 32) u86 86) u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R u45 Z2310 45),(R (R Z4574 u32 32) u96 96),(R (R Z191 u66 66) u84 84)⟩,⟨Z991,(R u113 Z2725 113),(R (R (R Z5543 u32 32) u96 96) u102 102),Z991⟩,⟨(R Z1490 u30 30),Z3100,Z6788,(R Z1490 u30 30)⟩,⟨Z2063,Z3716,Z2063,Z2063⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z2456,(R (R Z5016 u32 32) u96 96),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R Z1094 u69 69) u93 93),(R u127 Z2828 127),(R Z5703 u126 126),(R (R Z1094 u69 69) u93 93)⟩,⟨(R (R Z1779 u66 66) u102 102),(R u127 (R Z3258 u111 111) 127),(R Z7217 u74 74),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2155,Z3827,Z2155,Z2155⟩⟩,⟨⟨(R u16 Z582 16),(R u113 Z2518 113),(R (R Z5274 u32 32) u96 96),(R u16 Z582 16)⟩,⟨Z1205,Z2947,(R (R (R Z5761 u32 32) u96 96) u102 102),Z1205⟩,⟨Z1886,Z3434,Z7500,Z1886⟩,⟨(R u107 Z2229 107),Z3877,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z2646,(R Z5412 u84 84),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1407,(R u107 Z3041 107),(R (R Z5780 u32 32) u96 96),Z1407⟩,⟨Z2017,Z3656,Z7648,Z2017⟩,⟨(R u43 Z2251 43),(R (R Z4474 u32 32) u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u107 Z2272 107),(R (R Z4556 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z936,Z2662,(R (R (R Z5464 u32 32) u86 86) u96 96),Z936⟩,⟨Z1413,Z3073,Z5802,Z1413⟩,⟨(R Z2047 u111 111),Z3675,Z7755,(R Z2047 u111 111)⟩⟩,⟨⟨(R u72 Z334 72),(R u45 Z2330 45),(R (R (R Z4584 u32 32) u96 96) u126 126),(R u72 Z334 72)⟩,⟨Z999,Z2754,(R (R Z5548 u32 32) u96 96),Z999⟩,⟨Z1589,(R u45 Z3115 45),Z6805,Z1589⟩,⟨Z2083,Z3739,Z2083,Z2083⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z2486 u80 80) u111 111),(R (R (R Z5198 u32 32) u84 84) u96 96),(R u107 Z545 107)⟩,⟨(R (R Z1119 u6 6) u30 30),Z2861,(R (R (R Z5712 u32 32) u93 93) u96 96),(R (R Z1119 u6 6) u30 30)⟩,⟨(R u43 Z1789 43),Z3264,Z7411,(R u43 Z1789 43)⟩,⟨(R (R Z2203 u74 74) u110 110),Z3858,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R u113 Z2551 113),(R (R (R (R Z5363 u32 32) u84 84) u93 93) u96 96),(R (R Z617 u74 74) u80 80)⟩,⟨Z1254,Z2986,(R (R (R (R Z5766 u32 32) u96 96) u102 102) u126 126),Z1254⟩,⟨(R u45 Z1892 45),Z3531,Z7525,(R u45 Z1892 45)⟩,⟨(R u107 Z2240 107),(R (R Z4084 u32 32) u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u107 Z2276 107),(R (R Z4564 u32 32) u96 96),(R u65 Z130 65)⟩,⟨Z982,(R Z2676 u84 84),(R (R (R Z5468 u32 32) u86 86) u96 96),Z982⟩,⟨Z1433,Z3078,Z6554,Z1433⟩,⟨Z2051,Z3683,Z7826,Z2051⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(R u45 Z2335 45),(R (R Z4969 u32 32) u96 96),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1008,Z2797,(R (R (R Z5664 u32 32) u96 96) u102 102),Z1008⟩,⟨(R (R Z1619 u93 93) u96 96),Z3179,Z6844,(R (R Z1619 u93 93) u96 96)⟩,⟨(R u72 Z2094 72),Z3761,(R u72 Z2094 72),(R u72 Z2094 72)⟩⟩,⟨⟨(R u107 Z554 107),(R u113 Z2508 113),(R (R (R Z5258 u32 32) u93 93) u96 96),(R u107 Z554 107)⟩,⟨Z1167,Z2868,(R (R (R Z5753 u32 32) u96 96) u102 102),Z1167⟩,⟨Z1859,Z3281,Z7484,Z1859⟩,⟨(R u43 Z2213 43),Z3862,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z750,(R u113 Z2602 113),(R (R (R Z5376 u32 32) u84 84) u96 96),Z750⟩,⟨(R u94 (R u90 Z1334 90) 94),Z2999,(R (R Z5771 u32 32) u96 96),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z1964,Z3594,Z7568,Z1964⟩,⟨(R u43 Z2244 43),(R (R (R Z4274 u32 32) u84 84) u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R u45 Z2300 45),(R (R Z4570 u32 32) u96 96),(R u72 Z174 72)⟩,⟨(R Z986 u84 84),(R Z2680 u84 84),(R (R Z5522 u32 32) u96 96),(R Z986 u84 84)⟩,⟨(R u90 Z1455 90),Z3095,(R Z6760 u74 74),(R u90 Z1455 90)⟩,⟨Z2057,Z3710,Z2057,Z2057⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(R u45 (R u43 Z2395 43) 45),(R (R (R Z5013 u32 32) u96 96) u102 102),(R u72 (R u70 Z395 70) 72)⟩,⟨(R (R (R Z1089 u69 69) u86 86) u93 93),(R u127 Z2821 127),(R (R Z5668 u32 32) u96 96),(R (R (R Z1089 u69 69) u86 86) u93 93)⟩,⟨Z1731,(R Z3183 u30 30),Z6870,Z1731⟩,⟨(R u109 (R u107 Z2139 107) 109),Z3774,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z565,(R u113 Z2513 113),(R (R Z5271 u32 32) u96 96),Z565⟩,⟨Z1197,Z2883,(R (R Z5757 u32 32) u96 96),Z1197⟩,⟨Z1876,(R (R Z3316 u96 96) u126 126),Z7494,Z1876⟩,⟨(R u43 Z2225 43),Z3874,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z2626,(R (R (R (R Z5380 u32 32) u84 84) u96 96) u126 126),(R (R Z776 u77 77) u111 111)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R u107 Z3033 107),(R (R Z5776 u32 32) u96 96),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R Z1969 u6 6),Z3652,Z7609,(R Z1969 u6 6)⟩,⟨(R u43 Z2248 43),(R (R (R Z4332 u32 32) u86 86) u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩⟩,⟨⟨⟨Z300,(R u45 Z2312 45),(R (R Z4576 u32 32) u96 96),Z300⟩,⟨Z992,(R u113 Z2726 113),(R (R Z5544 u32 32) u96 96),Z992⟩,⟨Z1572,Z3101,Z6793,Z1572⟩,⟨Z2066,Z3718,Z2066,Z2066⟩⟩,⟨⟨(R u43 Z519 43),Z2478,(R (R Z5017 u32 32) u96 96),(R u43 Z519 43)⟩,⟨Z1096,(R u127 Z2831 127),(R (R (R Z5708 u32 32) u93 93) u96 96),Z1096⟩,⟨(R (R Z1780 u66 66) u102 102),(R u127 (R Z3260 u111 111) 127),(R Z7253 u74 74),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2175,Z3828,Z2175,Z2175⟩⟩,⟨⟨Z589,(R u113 Z2520 113),(R (R (R Z5275 u32 32) u96 96) u126 126),Z589⟩,⟨Z1208,Z2952,(R (R (R Z5762 u32 32) u96 96) u102 102),Z1208⟩,⟨Z1887,Z3460,Z7507,Z1887⟩,⟨(R u107 Z2230 107),Z3878,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z2647,(R (R Z5413 u84 84) u126 126),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1408,(R u127 (R u107 Z3042 107) 127),(R (R (R Z5781 u32 32) u96 96) u126 126),Z1408⟩,⟨Z2018,Z3658,Z7651,Z2018⟩,⟨(R u43 Z2252 43),(R (R Z4476 u32 32) u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u107 Z2273 107),(R (R (R Z4558 u32 32) u96 96) u102 102),(R u1 Z100 1)⟩,⟨Z941,Z2665,(R (R (R (R Z5465 u32 32) u86 86) u96 96) u102 102),Z941⟩,⟨Z1421,Z3074,(R Z5812 u126 126),Z1421⟩,⟨(R Z2048 u111 111),Z3677,Z7818,(R Z2048 u111 111)⟩⟩,⟨⟨(R u72 Z335 72),(R u45 Z2331 45),(R (R Z4927 u32 32) u96 96),(R u72 Z335 72)⟩,⟨Z1001,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z5549 u32 32) u96 96) u126 126),Z1001⟩,⟨(R u127 Z1616 127),(R u127 (R u109 Z3143 109) 127),Z6808,(R u127 Z1616 127)⟩,⟨(R u72 Z2084 72),Z3758,(R u72 Z2084 72),(R u72 Z2084 72)⟩⟩,⟨⟨(R u107 Z547 107),(R u49 Z2505 49),(R (R (R Z5212 u32 32) u86 86) u96 96),(R u107 Z547 107)⟩,⟨Z1155,Z2863,(R (R (R Z5713 u32 32) u93 93) u96 96),Z1155⟩,⟨(R u107 Z1815 107),Z3275,Z7421,(R u107 Z1815 107)⟩,⟨(R (R Z2204 u74 74) u110 110),Z3859,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩⟩,⟨⟨(R u45 Z634 45),(R u113 Z2552 113),(R (R (R Z5373 u32 32) u84 84) u96 96),(R u45 Z634 45)⟩,⟨(R u90 Z1283 90),(R u90 Z2987 90),(R (R Z5768 u32 32) u96 96),(R u90 Z1283 90)⟩,⟨Z1944,Z3572,Z7527,Z1944⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z4214 u32 32) u96 96),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩⟩,⟨⟨⟨Z141,(R u107 Z2277 107),(R (R Z4566 u32 32) u96 96),Z141⟩,⟨(R Z983 u84 84),(R Z2677 u84 84),(R (R (R Z5469 u32 32) u86 86) u96 96),(R Z983 u84 84)⟩,⟨(R u90 Z1442 90),Z3083,Z6613,(R u90 Z1442 90)⟩,⟨Z2052,Z3686,Z7839,Z2052⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(R u45 Z2337 45),(R (R Z4992 u32 32) u96 96),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1042,Z2803,(R (R Z5665 u32 32) u96 96),Z1042⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z3180 u30 30),Z6847,(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u72 Z2095 72),Z3762,(R u72 Z2095 72),(R u72 Z2095 72)⟩⟩,⟨⟨(R u107 Z556 107),(R u113 Z2509 113),(R (R Z5268 u32 32) u96 96),(R u107 Z556 107)⟩,⟨Z1182,Z2873,(R (R Z5754 u32 32) u96 96),Z1182⟩,⟨Z1861,(R u127 Z3295 127),Z7489,Z1861⟩,⟨(R u43 Z2217 43),Z3863,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R u113 Z2605 113),(R (R (R Z5377 u32 32) u84 84) u96 96),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R u43 Z3009 43),(R (R (R Z5772 u32 32) u96 96) u126 126),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R Z1965 u6 6),Z3595,Z7570,(R Z1965 u6 6)⟩,⟨(R u43 Z2245 43),(R (R (R Z4275 u32 32) u84 84) u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩⟩,⟨⟨⟨Z176,(R u45 Z2306 45),(R (R Z4571 u32 32) u96 96),Z176⟩,⟨Z988,(R u113 Z2714 113),(R (R (R Z5532 u32 32) u93 93) u96 96),Z988⟩,⟨(R (R Z1464 u84 84) u96 96),Z3096,Z6779,(R (R Z1464 u84 84) u96 96)⟩,⟨Z2060,Z3712,Z2060,Z2060⟩⟩,⟨⟨(R u72 Z398 72),Z2435,(R (R Z5014 u32 32) u96 96),(R u72 Z398 72)⟩,⟨(R (R Z1091 u69 69) u86 86),(R u127 Z2822 127),(R (R Z5669 u32 32) u96 96),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1742,(R Z3184 u30 30),Z6873,Z1742⟩,⟨(R u109 (R u107 Z2140 107) 109),Z3794,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u16 Z576 16),(R u113 Z2514 113),(R (R Z5272 u32 32) u96 96),(R u16 Z576 16)⟩,⟨Z1198,Z2942,(R (R Z5758 u32 32) u96 96),Z1198⟩,⟨Z1884,Z3328,Z7495,Z1884⟩,⟨(R u107 Z2226 107),Z3875,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u16 Z784 16),Z2628,(R (R Z5392 u84 84) u102 102),(R u16 Z784 16)⟩,⟨(R u90 (R Z1357 u74 74) 90),(R u107 Z3035 107),(R (R (R Z5777 u32 32) u96 96) u126 126),(R u90 (R Z1357 u74 74) 90)⟩,⟨Z2000,Z3653,Z7628,Z2000⟩,⟨(R u43 Z2249 43),(R (R Z4382 u32 32) u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩⟩,⟨⟨⟨Z320,(R u109 Z2323 109),(R (R Z4578 u32 32) u96 96),Z320⟩,⟨Z993,Z2748,(R (R Z5545 u32 32) u96 96),Z993⟩,⟨Z1583,Z3102,Z6794,Z1583⟩,⟨Z2080,Z3722,Z2080,Z2080⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R Z5018 u32 32) u96 96),(R u43 Z522 43)⟩,⟨Z1099,(R u127 Z2833 127),(R (R (R (R Z5709 u32 32) u93 93) u96 96) u102 102),Z1099⟩,⟨(R Z1781 u66 66),(R u127 (R Z3261 u111 111) 127),(R Z7289 u74 74),(R Z1781 u66 66)⟩,⟨Z2176,Z3829,Z2176,Z2176⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R u113 Z2521 113),(R (R (R (R Z5317 u32 32) u84 84) u86 86) u96 96),(R (R Z612 u74 74) u80 80)⟩,⟨Z1214,Z2957,(R (R (R Z5763 u32 32) u96 96) u102 102),Z1214⟩,⟨Z1888,Z3462,Z7508,Z1888⟩,⟨(R u107 Z2234 107),Z3879,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z2648,(R (R (R Z5421 u32 32) u86 86) u96 96),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1410,(R u127 (R u107 Z3044 107) 127),(R (R Z5783 u32 32) u96 96),Z1410⟩,⟨Z2020,Z3671,Z7663,Z2020⟩,⟨(R u107 Z2269 107),(R (R (R Z4514 u32 32) u93 93) u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R u107 Z2274 107),(R (R (R Z4560 u32 32) u96 96) u102 102),(R u65 Z126 65)⟩,⟨Z959,Z2668,(R (R (R Z5466 u32 32) u86 86) u96 96),Z959⟩,⟨Z1422,Z3075,(R Z5848 u126 126),Z1422⟩,⟨Z2049,Z3680,Z7819,Z2049⟩⟩,⟨⟨(R u72 Z336 72),(R u45 Z2332 45),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u72 Z336 72)⟩,⟨Z1002,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z5653 u32 32) u93 93) u96 96),Z1002⟩,⟨(R u127 Z1617 127),(R u127 (R u109 Z3145 109) 127),Z6824,(R u127 Z1617 127)⟩,⟨(R u72 Z2085 72),Z3759,(R u72 Z2085 72),(R u72 Z2085 72)⟩⟩,⟨⟨(R u107 Z548 107),(R u113 Z2506 113),(R (R Z5225 u32 32) u96 96),(R u107 Z548 107)⟩,⟨Z1160,Z2864,(R (R (R Z5714 u32 32) u93 93) u96 96),Z1160⟩,⟨(R u107 Z1819 107),Z3276,Z7429,(R u107 Z1819 107)⟩,⟨(R Z2205 u74 74),Z3860,(R Z2205 u74 74),(R Z2205 u74 74)⟩⟩,⟨⟨Z724,(R u113 Z2556 113),(R (R (R (R Z5374 u32 32) u84 84) u96 96) u102 102),Z724⟩,⟨(R u90 Z1284 90),(R u90 Z2988 90),(R (R Z5769 u32 32) u96 96),(R u90 Z1284 90)⟩,⟨Z1949,Z3589,Z7530,Z1949⟩,⟨Z2242,(R (R Z4216 u32 32) u96 96),Z2242,Z2242⟩⟩⟩,⟨⟨⟨Z161,(R u107 Z2278 107),(R (R Z4568 u32 32) u96 96),Z161⟩,⟨(R Z984 u84 84),(R Z2678 u84 84),(R (R (R Z5470 u32 32) u86 86) u96 96),(R Z984 u84 84)⟩,⟨(R u90 Z1443 90),Z3089,Z6625,(R u90 Z1443 90)⟩,⟨Z2054,Z3707,Z7842,Z2054⟩⟩,⟨⟨(R u72 Z386 72),(R u45 (R u43 Z2383 43) 45),(R (R (R Z5002 u32 32) u93 93) u96 96),(R u72 Z386 72)⟩,⟨Z1044,(R u127 Z2815 127),(R (R Z5666 u32 32) u96 96),Z1044⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z3181 u30 30),Z6864,(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z3763,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R u107 Z557 107),(R u113 Z2510 113),(R (R (R Z5269 u32 32) u96 96) u102 102),(R u107 Z557 107)⟩,⟨Z1183,Z2881,(R (R Z5755 u32 32) u96 96),Z1183⟩,⟨Z1862,(R u127 Z3296 127),Z7491,Z1862⟩,⟨(R u43 Z2222 43),Z3868,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R u113 Z2614 113),(R (R (R Z5378 u32 32) u84 84) u96 96),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R u43 Z3019 43),(R (R Z5774 u32 32) u96 96),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R Z1967 u6 6),Z3596,Z7576,(R Z1967 u6 6)⟩,⟨(R u43 Z2246 43),(R (R (R Z4276 u32 32) u84 84) u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R u45 Z2309 45),(R (R Z4572 u32 32) u96 96),(R u72 Z185 72)⟩,⟨Z990,(R u113 Z2720 113),(R (R Z5542 u32 32) u96 96),Z990⟩,⟨(R Z1489 u30 30),Z3099,Z6781,(R Z1489 u30 30)⟩,⟨Z2061,Z3713,Z2061,Z2061⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R u16 Z2455 16),(R (R Z5015 u32 32) u96 96),(R (R u72 Z404 72) u80 80)⟩,⟨(R (R (R Z1093 u69 69) u86 86) u93 93),Z2823,(R (R (R Z5670 u32 32) u96 96) u126 126),(R (R (R Z1093 u69 69) u86 86) u93 93)⟩,⟨(R Z1778 u102 102),(R u127 Z3246 127),Z6880,(R Z1778 u102 102)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z3826,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u16 Z577 16),(R u113 Z2516 113),(R (R Z5273 u32 32) u96 96),(R u16 Z577 16)⟩,⟨Z1202,Z2946,(R (R (R Z5759 u32 32) u96 96) u126 126),Z1202⟩,⟨Z1885,Z3337,Z7497,Z1885⟩,⟨(R u107 Z2228 107),Z3876,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z2645,(R Z5404 u84 84),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1385,(R u127 (R u107 Z3037 107) 127),(R (R Z5779 u32 32) u96 96),Z1385⟩,⟨Z2012,Z3654,Z7629,Z2012⟩,⟨(R u43 Z2250 43),(R (R Z4384 u32 32) u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),(R u109 Z2325 109),(R (R Z4580 u32 32) u96 96),(R u72 Z331 72)⟩,⟨Z995,Z2749,(R (R Z5546 u32 32) u96 96),Z995⟩,⟨Z1584,Z3103,Z6796,Z1584⟩,⟨Z2081,Z3733,Z2081,Z2081⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z5019 u32 32) u96 96) u126 126),(R u43 Z531 43)⟩,⟨Z1102,Z2840,(R (R (R Z5710 u32 32) u93 93) u96 96),Z1102⟩,⟨(R (R Z1782 u66 66) u102 102),(R u127 (R Z3262 u111 111) 127),Z7399,(R (R Z1782 u66 66) u102 102)⟩,⟨Z2177,Z3830,Z2177,Z2177⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R u49 Z2524 49),(R (R (R Z5330 u32 32) u84 84) u96 96),(R (R Z613 u74 74) u80 80)⟩,⟨(R u72 Z1237 72),Z2958,(R (R (R Z5764 u32 32) u96 96) u102 102),(R u72 Z1237 72)⟩,⟨Z1889,Z3465,Z7509,Z1889⟩,⟨(R u107 Z2238 107),Z3881,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z2650,(R (R (R Z5444 u32 32) u86 86) u96 96),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1411,Z3052,(R (R (R Z5784 u32 32) u96 96) u126 126),Z1411⟩,⟨(R Z2043 u111 111),Z3672,Z7669,(R Z2043 u111 111)⟩,⟨(R u107 Z2270 107),(R (R (R Z4516 u32 32) u93 93) u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12770 ok12770)
