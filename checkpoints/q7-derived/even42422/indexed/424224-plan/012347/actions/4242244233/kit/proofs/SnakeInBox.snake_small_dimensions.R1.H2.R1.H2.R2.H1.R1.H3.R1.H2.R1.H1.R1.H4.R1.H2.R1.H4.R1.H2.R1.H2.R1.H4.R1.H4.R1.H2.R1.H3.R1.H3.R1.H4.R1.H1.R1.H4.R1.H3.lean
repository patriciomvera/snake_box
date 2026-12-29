import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s32361 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34023004861) (lf 8385997494050854) (lf 3589)) (node (lf 31052357287) (lf 17339227109406) (lf 31052357287) (lf 31052357287)) (node (lf 34006723245) (lf 16515789248540) (lf 34006723245) (lf 34006723245)) (node (lf 6381115388755739682) (lf 8954172816291898) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 27017941639) (lf 204069) (lf 9020279611227184) (lf 27017941639)) (node (lf 6589011495) (lf 12801165244432) (lf 6589011495) (lf 6589011495)) (node (lf 8036082504795268) (lf 14589757509662) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29153899) (lf 13081955302460) (lf 29153899) (lf 29153899))) (node (node (lf 21242383) (lf 212309) (lf 8389849006002238) (lf 21242383)) (node (lf 29647377) (lf 8950593766330384) (lf 29647377) (lf 29647377)) (node (lf 58038981) (lf 17341768297512) (lf 58038981) (lf 58038981)) (node (lf 34288291503) (lf 6697968228399112) (lf 34288291503) (lf 34288291503))) (node (node (lf 20574972553) (lf 13424763366416) (lf 20574972553) (lf 20574972553)) (node (lf 50163379) (lf 8456776676568088) (lf 50163379) (lf 50163379)) (node (lf 16796195850388) (lf 8880503926069294) (lf 16796195850388) (lf 16796195850388)) (node (lf 16807938645) (lf 8388194101403668) (lf 16807938645) (lf 16807938645)))) (node (node (node (lf 75403) (lf 6886012574026480702) (lf 8319477040074790) (lf 75403)) (node (lf 14105727497) (lf 16517144830006) (lf 14105727497) (lf 14105727497)) (node (lf 33324575) (lf 14042952394780) (lf 33324575) (lf 33324575)) (node (lf 28627557) (lf 8951426721556558) (lf 28627557) (lf 28627557))) (node (node (lf 44899979) (lf 216367) (lf 8390122004863024) (lf 44899979)) (node (lf 14914706983) (lf 8455126335372304) (lf 14914706983) (lf 14914706983)) (node (lf 10890807817) (lf 8456640042919966) (lf 10890807817) (lf 10890807817)) (node (lf 16806894125) (lf 16795926849616) (lf 16806894125) (lf 16806894125))) (node (node (lf 14317311564936) (lf 199017) (lf 8601232533936208) (lf 14317311564936)) (node (lf 5516420955310679586) (lf 11840162641944) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32132402831) (lf 17486992433192) (lf 32132402831) (lf 32132402831)) (node (lf 17343766097) (lf 8599298724896776) (lf 17343766097) (lf 17343766097))) (node (node (lf 16005653) (lf 11979106311192) (lf 16005653) (lf 16005653)) (node (lf 47802520) (lf 7262019845134360) (lf 47802520) (lf 47802520)) (node (lf 23374409) (lf 7262023603230772) (lf 23374409) (lf 23374409)) (node (lf 34021419701) (lf 6626778608066596) (lf 34021419701) (lf 34021419701)))) (node (node (node (lf 51712645) (lf 67501821) (lf 8315766725174314) (lf 51712645)) (node (lf 8245123388097674) (lf 17482178690124) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34275683999) (lf 14181197181980) (lf 34275683999) (lf 34275683999)) (node (lf 64342693) (lf 14523739169812) (lf 64342693) (lf 64342693))) (node (node (lf 73231) (lf 215355) (lf 8175856285416508) (lf 73231)) (node (lf 25681548967) (lf 8456088408053776) (lf 25681548967) (lf 25681548967)) (node (lf 28104297097) (lf 8950595645378590) (lf 28104297097) (lf 28104297097)) (node (lf 34020383405) (lf 7329637663262728) (lf 34020383405) (lf 34020383405))) (node (node (lf 4973805503337735172) (lf 218023) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8201201189) (lf 6555171302161432) (lf 8201201189) (lf 8201201189)) (node (lf 15187874321) (lf 6556823253969964) (lf 15187874321) (lf 15187874321)) (node (lf 6633810030940430384) (lf 9019312975142926) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 14865) (lf 23128201244) (lf 14865) (lf 14865)) (node (lf 25684698779) (lf 11840967949340) (lf 25684698779) (lf 25684698779)) (node (lf 128715) (lf 8457055581008950) (lf 128715) (lf 128715)) (node (lf 126697) (lf 8316453114640420) (lf 126697) (lf 126697)))) (node (node (node (lf 52240007) (lf 198921) (lf 8601364872617002) (lf 52240007)) (node (lf 31856089771) (lf 6343651677450256) (lf 31856089771) (lf 31856089771)) (node (lf 35395) (lf 14596199980060) (lf 35395) (lf 35395)) (node (lf 8671741968485542) (lf 14525355555882) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27829019279) (lf 211273) (lf 8389848737566780) (lf 27829019279)) (node (lf 12869165) (lf 8456638163871760) (lf 12869165) (lf 12869165)) (node (lf 105037) (lf 12392604915752) (lf 105037) (lf 105037)) (node (lf 17074802255) (lf 7330049980126216) (lf 17074802255) (lf 17074802255))) (node (node (lf 14433815) (lf 221565) (lf 14433815) (lf 14433815)) (node (lf 64318131) (lf 7189452077160472) (lf 64318131) (lf 64318131)) (node (lf 109267) (lf 8951009841290284) (lf 109267) (lf 109267)) (node (lf 34557252273) (lf 8596276678510612) (lf 34557252273) (lf 34557252273))) (node (node (lf 5263726380768838660) (lf 32241632796) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 32799291) (lf 24979722268) (lf 32799291) (lf 32799291)) (node (lf 66435789) (lf 8458842287417398) (lf 66435789) (lf 66435789)) (node (lf 66975419) (lf 9023164218658852) (lf 66975419) (lf 66975419))))) (node (node (node (node (lf 5639) (lf 34021431997) (lf 8175715893671974) (lf 5639)) (node (lf 15828877395078) (lf 24201947176) (lf 15828877395078) (lf 15828877395078)) (node (lf 33872508076) (lf 12530312829980) (lf 33872508076) (lf 33872508076)) (node (lf 117443) (lf 8953350061613128) (lf 117443) (lf 117443))) (node (node (lf 7047339141565572) (lf 200999) (lf 8387373225773104) (lf 7047339141565572)) (node (lf 8468586023) (lf 14587878455312) (lf 8468586023) (lf 8468586023)) (node (lf 20746823) (lf 6133921711937566) (lf 20746823) (lf 20746823)) (node (lf 65919723) (lf 16243057796668) (lf 65919723) (lf 65919723))) (node (node (lf 10884489737) (lf 210263) (lf 8601367556971582) (lf 10884489737)) (node (lf 32392961681) (lf 7473262444452880) (lf 32392961681) (lf 32392961681)) (node (lf 106063) (lf 17479744648232) (lf 106063) (lf 106063)) (node (lf 8460704723606702) (lf 8316449356544008) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 20574709896) (lf 17343518406672) (lf 20574709896) (lf 20574709896)) (node (lf 50163367) (lf 7190414149841944) (lf 50163367) (lf 50163367)) (node (lf 45591) (lf 8458841213675566) (lf 45591) (lf 45591)) (node (lf 6705727163172169780) (lf 6626091413294116) (lf 6705727163172169780) (lf 6705727163172169780)))) (node (node (node (lf 99987) (lf 17626477227246) (lf 8390120662685734) (lf 99987)) (node (lf 5372024291182269986) (lf 13770116599866) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17062196783) (lf 17341499861020) (lf 17062196783) (lf 17062196783)) (node (lf 28625445) (lf 8882982927523924) (lf 28625445) (lf 28625445))) (node (node (lf 45425291) (lf 203057) (lf 9023578146135088) (lf 45425291)) (node (lf 5444222897855681550) (lf 11976528384016) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 5912387943877872708) (lf 7049402587835422) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6561611630829422636) (lf 16799283079276) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 40708755) (lf 199021) (lf 8390129521055848) (lf 40708755)) (node (lf 24609384083) (lf 12802238986264) (lf 24609384083) (lf 24609384083)) (node (lf 16383207115918) (lf 6556273498151980) (lf 16383207115918) (lf 16383207115918)) (node (lf 15195230801) (lf 8600947992350728) (lf 15195230801) (lf 15195230801))) (node (node (lf 25677346447) (lf 13765812719640) (lf 25677346447) (lf 25677346447)) (node (lf 8202774059) (lf 8950869717981208) (lf 8202774059) (lf 8202774059)) (node (lf 63069) (lf 8950873476077620) (lf 63069) (lf 63069)) (node (lf 126707) (lf 8174890991509540) (lf 126707) (lf 126707)))) (node (node (node (lf 43330181) (lf 67500785) (lf 8175716430542890) (lf 43330181)) (node (lf 6588487205) (lf 16521179750484) (lf 6588487205) (lf 6588487205)) (node (lf 17480431529118) (lf 17479744648220) (lf 17480431529118) (lf 17480431529118)) (node (lf 29151847) (lf 14522669618212) (lf 29151847) (lf 29151847))) (node (node (lf 10615528967) (lf 209815) (lf 7331843665856572) (lf 10615528967)) (node (lf 32128196267) (lf 6415532250651664) (lf 32128196267) (lf 32128196267)) (node (lf 14320680929416) (lf 8950870523287582) (lf 14320680929416) (lf 14320680929416)) (node (lf 31869737645) (lf 9018487536109576) (lf 31869737645) (lf 31869737645))) (node (node (lf 28635900563) (lf 205173) (lf 28635900563) (lf 28635900563)) (node (lf 15717393957) (lf 7469964983286808) (lf 15717393957) (lf 15717393957)) (node (lf 28105872017) (lf 8878991829134380) (lf 28105872017) (lf 28105872017)) (node (lf 32409246385) (lf 8386818906552334) (lf 32409246385) (lf 32409246385))) (node (node (lf 22051) (lf 24470383644) (lf 22051) (lf 22051)) (node (lf 25145726619) (lf 12803044293660) (lf 25145726619) (lf 25145726619)) (node (lf 113245) (lf 8458017653690422) (lf 113245) (lf 113245)) (node (lf 131817) (lf 8175853064191012) (lf 131817) (lf 131817)))) (node (node (node (lf 9802355207) (lf 200975) (lf 6909079831214128) (lf 9802355207)) (node (lf 62216875) (lf 7188076613873680) (lf 62216875) (lf 62216875)) (node (lf 100933) (lf 16521157978140) (lf 100933) (lf 100933)) (node (lf 12674084653025320) (lf 16246161070122) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 27829026447) (lf 211277) (lf 8601229849581628) (lf 27829026447)) (node (lf 15179472425) (lf 7190138198191120) (lf 15179472425) (lf 15179472425)) (node (lf 11688645606021706) (lf 16515789248552) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 6597710796860988462) (lf 6697143594672136) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 40185479) (lf 215423) (lf 40185479) (lf 40185479)) (node (lf 47532693) (lf 8948670694709272) (lf 47532693) (lf 47532693)) (node (lf 109141) (lf 8954170937243692) (lf 109141) (lf 109141)) (node (lf 8495820645179568) (lf 8174888844025876) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 15692245060258) (lf 33865660444) (lf 15692245060258) (lf 15692245060258)) (node (lf 16793237037) (lf 28476198940) (lf 16793237037) (lf 16793237037)) (node (lf 67484369) (lf 8953347645694006) (lf 67484369) (lf 67484369)) (node (lf 129661) (lf 9023576535522340) (lf 129661) (lf 129661))))) (node (node (node (node (lf 71301) (lf 9024618900863164) (lf 9020140830095398) (lf 71301)) (node (lf 5513169417) (lf 34142485544) (lf 5513169417) (lf 5513169417)) (node (lf 16545327) (lf 14179586563100) (lf 16545327) (lf 16545327)) (node (lf 118467) (lf 8458845240207436) (lf 118467) (lf 118467))) (node (node (lf 13764334260868) (lf 208167) (lf 8317829114798128) (lf 13764334260868)) (node (lf 14911036943) (lf 10877015178256) (lf 14911036943) (lf 14911036943)) (node (lf 60658375) (lf 7048715393062942) (lf 60658375) (lf 60658375)) (node (lf 65918635) (lf 17617452574268) (lf 65918635) (lf 65918635))) (node (node (lf 54862479) (lf 212315) (lf 8390124689217604) (lf 54862479)) (node (lf 32258743440) (lf 8458837187143696) (lf 32258743440) (lf 32258743440)) (node (lf 6020685853485732878) (lf 16520084232232) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 123505) (lf 6909211901459464) (lf 123505) (lf 123505))) (node (node (lf 15480339) (lf 21917349912) (lf 15480339) (lf 15480339)) (node (lf 64843431) (lf 8879264022688792) (lf 64843431) (lf 64843431)) (node (lf 6165082517612825622) (lf 8954171205679150) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34021435093) (lf 8385310030842916) (lf 34021435093) (lf 34021435093)))) (node (node (node (lf 9703941) (lf 17626476174526) (lf 9023989120821286) (lf 9703941)) (node (lf 25144679083) (lf 17343529416762) (lf 25144679083) (lf 25144679083)) (node (lf 25684700847) (lf 14043220831260) (lf 25684700847) (lf 25684700847)) (node (lf 62247653) (lf 14521856968712) (lf 62247653) (lf 62247653))) (node (node (lf 53828241) (lf 205107) (lf 8316454993688626) (lf 53828241)) (node (lf 23802500751) (lf 14175560028176) (lf 23802500751) (lf 23802500751)) (node (lf 5912387943877871624) (lf 8456777481874462) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32408721101) (lf 6624438387743752) (lf 32408721101) (lf 32408721101))) (node (node (lf 7400970914441363) (lf 201071) (lf 9023585662327912) (lf 7400970914441363)) (node (lf 32664022707) (lf 14588952197144) (lf 32664022707) (lf 32664022707)) (node (lf 15187877453) (lf 7471067179277356) (lf 15187877453) (lf 15187877453)) (node (lf 17343763025) (lf 9023435338471432) (lf 17343763025) (lf 17343763025))) (node (node (lf 25543128206) (lf 14178129583128) (lf 25543128206) (lf 25543128206)) (node (lf 25685227187) (lf 8951007156935704) (lf 25685227187) (lf 25685227187)) (node (lf 6237280849675981850) (lf 8458842018981940) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66973427) (lf 9019315927932964) (lf 66973427) (lf 66973427)))) (node (node (node (lf 3936775) (lf 199555) (lf 8316591358901290) (lf 3936775)) (node (lf 14641550885) (lf 17487010528368) (lf 14641550885) (lf 14641550885)) (node (lf 33848893) (lf 16519547359260) (lf 33848893) (lf 33848893)) (node (lf 64869095) (lf 15971281588260) (lf 64869095) (lf 64869095))) (node (node (lf 4866635143709728266) (lf 217409) (lf 8598481070491708) (lf 4866635143709728266)) (node (lf 32123997839) (lf 8878438315219984) (lf 32123997839) (lf 32123997839)) (node (lf 104011) (lf 8951007962242078) (lf 104011) (lf 104011)) (node (lf 8882986311850156) (lf 6626087655197704) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 12389946041476) (lf 199555) (lf 12389946041476) (lf 12389946041476)) (node (lf 15719492117) (lf 11840162648088) (lf 15719492117) (lf 15719492117)) (node (lf 54893257) (lf 7191378906877996) (lf 54893257) (lf 54893257)) (node (lf 34557255345) (lf 9020687364687886) (lf 34557255345) (lf 34557255345))) (node (node (lf 87715) (lf 26886311964) (lf 87715) (lf 87715)) (node (lf 8809175004832922) (lf 14589757504540) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 32815693) (lf 7473130105772086) (lf 32815693) (lf 32815693)) (node (lf 32831035) (lf 8177090014781476) (lf 32831035) (lf 32831035)))) (node (node (node (lf 9808654857) (lf 205077) (lf 8386823469955120) (lf 9808654857)) (node (lf 49636013) (lf 8876926486720528) (lf 49636013) (lf 49636013)) (node (lf 5840188786643076100) (lf 17486992433180) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 12674084652486696) (lf 14525088692272) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 7259959083474570) (lf 218445) (lf 9023992073611324) (lf 7259959083474570)) (node (lf 12868137) (lf 8878988071037968) (lf 12868137) (lf 12868137)) (node (lf 31863445189) (lf 12805997094952) (lf 31863445189) (lf 31863445189)) (node (lf 34288819943) (lf 8315624722817032) (lf 34288819943) (lf 34288819943))) (node (node (lf 41758343) (lf 11221713563664) (lf 41758343) (lf 41758343)) (node (lf 32930876053) (lf 8456226920750104) (lf 32930876053) (lf 32930876053)) (node (lf 6128983214411523092) (lf 8878992097569838) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 124531) (lf 8597238751192084) (lf 124531) (lf 124531))) (node (node (lf 85543) (lf 13424498599966) (lf 85543) (lf 85543)) (node (lf 32799285) (lf 11980286482460) (lf 32799285) (lf 32799285)) (node (lf 67221712) (lf 8950874281383994) (lf 67221712) (lf 67221712)) (node (lf 17346910781) (lf 8174478943081510) (lf 17346910781) (lf 17346910781))))) (node (node (node (node (lf 71303) (lf 130687) (lf 8317827772620838) (lf 71303)) (node (lf 14103629321) (lf 14182431890484) (lf 14103629321) (lf 14103629321)) (node (lf 16543263) (lf 17478134029340) (lf 16543263) (lf 16543263)) (node (lf 124611) (lf 8953350598484044) (lf 124611) (lf 124611))) (node (node (lf 73355) (lf 204075) (lf 8319478382252080) (lf 73355)) (node (lf 8468059663) (lf 6414432739015696) (lf 8468059663) (lf 8468059663)) (node (lf 8106588688450694) (lf 8878302755313694) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16806894187) (lf 16383605267518) (lf 16806894187) (lf 16806894187))) (node (node (lf 46473865) (lf 200035) (lf 8389851421921360) (lf 46473865)) (node (lf 15449483827) (lf 8953342545420304) (lf 15449483827) (lf 15449483827)) (node (lf 32132931271) (lf 17344989535272) (lf 32132931271) (lf 32132931271)) (node (lf 15195757105) (lf 8598474091169800) (lf 15195757105) (lf 15195757105))) (node (node (lf 49102491) (lf 13421544225816) (lf 49102491) (lf 49102491)) (node (lf 48065177) (lf 7472851201331224) (lf 48065177) (lf 48065177)) (node (lf 126663) (lf 8878992902876212) (lf 126663) (lf 126663)) (node (lf 64342741) (lf 7330053738222628) (lf 64342741) (lf 64342741)))) (node (node (node (lf 18106885) (lf 33881725) (lf 8315629286219818) (lf 18106885)) (node (lf 31590275755) (lf 14595960645708) (lf 31590275755) (lf 31590275755)) (node (lf 34275686063) (lf 17341768297500) (lf 34275686063) (lf 34275686063)) (node (lf 64346853) (lf 17620541702152) (lf 64346853) (lf 64346853))) (node (node (lf 14041896522884) (lf 214327) (lf 9020279879662642) (lf 14041896522884)) (node (lf 32124526247) (lf 6345026066995216) (lf 32124526247) (lf 32124526247)) (node (lf 31327621831) (lf 8949633572697118) (lf 31327621831) (lf 31327621831)) (node (lf 31871310509) (lf 5992631513925640) (lf 31871310509) (lf 31871310509))) (node (node (lf 11415071237) (lf 211313) (lf 9023998516062316) (lf 11415071237)) (node (lf 8527149196461202) (lf 6062590089247768) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 15187877393) (lf 6556685815015468) (lf 15187877393) (lf 15187877393)) (node (lf 6633810031209926704) (lf 6696457205206030) (lf 6633810031209926704) (lf 6633810031209926704))) (node (node (lf 15901) (lf 17339225536536) (lf 15901) (lf 15901)) (node (lf 25416263339) (lf 8882974874460184) (lf 25416263339) (lf 25416263339)) (node (lf 113307) (lf 8953347377258548) (lf 113307) (lf 113307)) (node (lf 67497717) (lf 6697971986495524) (lf 67497717) (lf 67497717)))) (node (node (node (lf 39654023) (lf 206083) (lf 8177090820087850) (lf 39654023)) (node (lf 14645748269) (lf 5569595485728784) (lf 14645748269) (lf 14645748269)) (node (lf 31281) (lf 14595931543580) (lf 31281) (lf 31281)) (node (lf 62770887) (lf 17620549566502) (lf 62770887) (lf 62770887))) (node (node (lf 21378702983) (lf 200005) (lf 8388199470112828) (lf 21378702983)) (node (lf 8385998717799566) (lf 7049263269832720) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 54368971) (lf 8882975679766558) (lf 54368971) (lf 54368971)) (node (lf 17075330639) (lf 8385306272746504) (lf 17075330639) (lf 17075330639))) (node (node (lf 14592727393412) (lf 213919) (lf 14592727393412) (lf 14592727393412)) (node (lf 10844766129637396) (lf 6133920906631192) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 54891153) (lf 8950597524426796) (lf 54891153) (lf 54891153)) (node (lf 32408720049) (lf 6203739358644244) (lf 32408720049) (lf 32408720049))) (node (node (lf 13567808037) (lf 27691621404) (lf 13567808037) (lf 13567808037)) (node (lf 96829) (lf 23097004060) (lf 96829) (lf 96829)) (node (lf 113357) (lf 7473267544726582) (lf 113357) (lf 113357)) (node (lf 66451179) (lf 9021514951204900) (lf 66451179) (lf 66451179)))) (node (node (node (lf 4758337233298133510) (lf 212253) (lf 8175854674803760) (lf 4758337233298133510)) (node (lf 62216869) (lf 11839088900112) (lf 62216869) (lf 62216869)) (node (lf 30791799493) (lf 12390725865502) (lf 30791799493) (lf 30791799493)) (node (lf 61197001) (lf 16795918460976) (lf 61197001) (lf 61197001))) (node (node (lf 4464137) (lf 216399) (lf 8317830993846334) (lf 4464137)) (node (lf 15179471377) (lf 8879262948946960) (lf 15179471377) (lf 15179471377)) (node (lf 54893253) (lf 17478939338792) (lf 54893253) (lf 54893253)) (node (lf 32409231023) (lf 6626912288924680) (lf 32409231023) (lf 32409231023))) (node (node (lf 78361) (lf 26210220048) (lf 78361) (lf 78361)) (node (lf 10911423350197270) (lf 7260370577680408) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 32939281045) (lf 8879266975478830) (lf 32939281045) (lf 32939281045)) (node (lf 65922739) (lf 8316450967156756) (lf 65922739) (lf 65922739))) (node (node (lf 5299825684777029154) (lf 14044987168798) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 16793233949) (lf 13766999693340) (lf 16793233949) (lf 16793233949)) (node (lf 54887) (lf 8881055292500026) (lf 54887) (lf 54887)) (node (lf 6849983639570135100) (lf 6697147621204006) (lf 6849983639570135100) (lf 6849983639570135100)))))) (node (node (node (node (node (lf 5637) (lf 34560404157) (lf 8597103728156710) (lf 5637)) (node (lf 31050256007) (lf 17343522076702) (lf 31050256007) (lf 31050256007)) (node (lf 25416001708) (lf 17340426115100) (lf 25416001708) (lf 25416001708)) (node (lf 118501) (lf 7473132521691208) (lf 118501) (lf 118501))) (node (node (lf 20573393541) (lf 207141) (lf 7331842055243824) (lf 20573393541)) (node (lf 8468586027) (lf 13763241588752) (lf 8468586027) (lf 8468586027)) (node (lf 8036632260609156) (lf 16513910198302) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28628523) (lf 14527776202812) (lf 28628523) (lf 28628523))) (node (node (lf 10884489743) (lf 214357) (lf 9023167708319806) (lf 10884489743)) (node (lf 5480321169996402704) (lf 7473125005498384) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 62233285) (lf 17479207775272) (lf 62233285) (lf 62233285)) (node (lf 34288279215) (lf 6909074462504968) (lf 34288279215) (lf 34288279215))) (node (node (lf 40185493) (lf 13425300239376) (lf 40185493) (lf 40185493)) (node (lf 48064167) (lf 8878989144779800) (lf 48064167) (lf 48064167)) (node (lf 8600133718083732) (lf 8950872670771246) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16807930421) (lf 8600949602963476) (lf 16807930421) (lf 16807930421)))) (node (node (node (lf 83595) (lf 6886012573489609790) (lf 8389845784776742) (lf 83595)) (node (lf 87595) (lf 16518894641206) (lf 87595) (lf 87595)) (node (lf 8471211567) (lf 14180391872540) (lf 8471211567) (lf 8471211567)) (node (lf 30724709) (lf 8882982122217550) (lf 30724709) (lf 30724709))) (node (node (lf 53288587) (lf 220463) (lf 8601228238968880) (lf 53288587)) (node (lf 14910508559) (lf 8877338803584016) (lf 14910508559) (lf 14910508559)) (node (lf 14112033289) (lf 8878852511131678) (lf 14112033289) (lf 14112033289)) (node (lf 15195216429) (lf 16248990390376) (lf 15195216429) (lf 15195216429))) (node (node (lf 75283) (lf 201065) (lf 9023445002147920) (lf 75283)) (node (lf 5516420680164066322) (lf 11977602119704) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 16383207118022) (lf 17488603052072) (lf 16383207118022) (lf 16383207118022)) (node (lf 17343766065) (lf 9021511193108488) (lf 17343766065) (lf 17343766065))) (node (node (lf 9998691925767188) (lf 12528862129176) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 95803) (lf 7473126079240216) (lf 95803) (lf 95803)) (node (lf 23374361) (lf 7473129837336628) (lf 23374361) (lf 23374361)) (node (lf 8883330578753716) (lf 6697147352768548) (lf 8883330578753716) (lf 8883330578753716)))) (node (node (node (lf 76421) (lf 67501809) (lf 9019454172193834) (lf 76421)) (node (lf 8245948021818506) (lf 14596229081166) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 34275679903) (lf 14593515615260) (lf 34275679903) (lf 34275679903)) (node (lf 60132005) (lf 14525081352212) (lf 60132005) (lf 60132005))) (node (node (lf 6316368399) (lf 219451) (lf 8316593774820412) (lf 6316368399)) (node (lf 23533014671) (lf 8878300876265488) (lf 23533014671) (lf 23533014671)) (node (lf 31325522569) (lf 7473126884546590) (lf 31325522569) (lf 31325522569)) (node (lf 32408705709) (lf 8174062599686152) (lf 32408705709) (lf 32408705709))) (node (node (lf 4974933053048890372) (lf 219505) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8201201173) (lf 7047752515075096) (lf 8201201173) (lf 8201201173)) (node (lf 54894285) (lf 7190141956287532) (lf 54894285) (lf 54894285)) (node (lf 32409246441) (lf 6909075267811342) (lf 32409246441) (lf 32409246441))) (node (node (lf 12817) (lf 26217568284) (lf 12817) (lf 12817)) (node (lf 33738815155) (lf 11978407427100) (lf 33738815155) (lf 33738815155)) (node (lf 104091) (lf 8879268049220662) (lf 104091) (lf 104091)) (node (lf 67496681) (lf 8386821859342372) (lf 67496681) (lf 67496681)))) (node (node (node (lf 43855495) (lf 201993) (lf 6626917657633840) (lf 43855495)) (node (lf 45438629) (lf 6414020422152208) (lf 45438629) (lf 45438629)) (node (lf 101059) (lf 16520352668700) (lf 101059) (lf 101059)) (node (lf 119401) (lf 14526160865322) (lf 119401) (lf 119401))) (node (node (lf 23529856651) (lf 213321) (lf 8600954971672636) (lf 23529856651)) (node (lf 15179472429) (lf 8878850632083472) (lf 15179472429) (lf 15179472429)) (node (lf 5984586550283113540) (lf 12530044393512) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17074789935) (lf 8174474916549640) (lf 17074789935) (lf 17074789935))) (node (node (lf 14429703) (lf 210303) (lf 14429703) (lf 14429703)) (node (lf 49638053) (lf 7259820821862424) (lf 49638053) (lf 49638053)) (node (lf 108227) (lf 8951422158153772) (lf 108227) (lf 108227)) (node (lf 32407659185) (lf 9018489146722324) (lf 32407659185) (lf 32407659185))) (node (node (lf 5263726381305709572) (lf 32255041564) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8202775069) (lf 26862440476) (lf 8202775069) (lf 8202775069)) (node (lf 48719) (lf 8881054755629110) (lf 48719) (lf 48719)) (node (lf 65922747) (lf 8390120394250276) (lf 65922747) (lf 65922747))))) (node (node (node (node (lf 34323) (lf 34019326653) (lf 8316453383075878) (lf 34323)) (node (lf 15829951136902) (lf 26221245480) (lf 15829951136902) (lf 15829951136902)) (node (lf 33872505004) (lf 12805191785500) (lf 33872505004) (lf 33872505004)) (node (lf 117411) (lf 8954174695340104) (lf 117411) (lf 117411))) (node (node (lf 13763258682500) (lf 202023) (lf 8598479459878960) (lf 13763258682500)) (node (lf 6589009423) (lf 16512031143952) (lf 6589009423) (lf 6589009423)) (node (lf 27041351) (lf 6345027946043422) (lf 27041351) (lf 27041351)) (node (lf 62248651) (lf 16246165788732) (lf 62248651) (lf 62248651))) (node (node (lf 21258769) (lf 214359) (lf 9023580025183294) (lf 21258769)) (node (lf 23802239120) (lf 8458424870280208) (lf 23802239120) (lf 23802239120)) (node (lf 14919441935) (lf 16519547359272) (lf 14919441935) (lf 14919441935)) (node (lf 8953355324464302) (lf 8386818101245960) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 79387) (lf 17474107491856) (lf 79387) (lf 79387)) (node (lf 50163351) (lf 7260782894543896) (lf 50163351) (lf 50163351)) (node (lf 42567) (lf 8951422426589230) (lf 42567) (lf 42567)) (node (lf 66448115) (lf 6696460157996068) (lf 66448115) (lf 66448115)))) (node (node (node (lf 6836920372497540) (lf 9024756340350142) (lf 8601226896791590) (lf 6836920372497540)) (node (lf 5372023466279846922) (lf 14044994508858) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17062196767) (lf 17478939338780) (lf 17062196767) (lf 17062196767)) (node (lf 30722629) (lf 8953351672225876) (lf 30722629) (lf 30722629))) (node (node (lf 53813899) (lf 197939) (lf 9023990462998576) (lf 53813899)) (node (lf 5444222897855679502) (lf 12388846817296) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 5911824443228325896) (lf 7190140077239326) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 6561189211801688108) (lf 17623895038035) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 47000211) (lf 203117) (lf 8601235755161704) (lf 47000211)) (node (lf 25146254995) (lf 13764315330584) (lf 25146254995) (lf 25146254995)) (node (lf 16383071587470) (lf 7048854711065644) (lf 16383071587470) (lf 16383071587470)) (node (lf 15195230769) (lf 9023160460562440) (lf 15195230769) (lf 15195230769))) (node (node (lf 25677344399) (lf 14039194289688) (lf 25677344399) (lf 25677344399)) (node (lf 8471209515) (lf 7473263518194712) (lf 8471209515) (lf 8471209515)) (node (lf 47643) (lf 8458429702118452) (lf 47643) (lf 47643)) (node (lf 130807) (lf 8315628480913444) (lf 130807) (lf 130807)))) (node (node (node (lf 51718789) (lf 131837) (lf 8316453919946794) (lf 51718789)) (node (lf 8200149547) (lf 17483252431956) (lf 8200149547) (lf 8200149547)) (node (lf 17480430476446) (lf 14045636759580) (lf 17480430476446) (lf 17480430476446)) (node (lf 27577895) (lf 14523474927652) (lf 27577895) (lf 27577895))) (node (node (lf 10615537167) (lf 211265) (lf 8176268602279996) (lf 10615537167)) (node (lf 32123999887) (lf 6556269740055568) (lf 32123999887) (lf 32123999887)) (node (lf 15969948371080) (lf 7473264323501086) (lf 15969948371080) (lf 15969948371080)) (node (lf 8882986311862476) (lf 5992768952880136) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 28628560517) (lf 207221) (lf 28628560517) (lf 28628560517)) (node (lf 15717393941) (lf 8455127409114136) (lf 15717393941) (lf 15717393941)) (node (lf 63283919) (lf 8457054238831660) (lf 63283919) (lf 63283919)) (node (lf 32409244369) (lf 9020137608869902) (lf 32409244369) (lf 32409244369))) (node (node (lf 26147) (lf 26220194844) (lf 26147) (lf 26147)) (node (lf 33737762475) (lf 13765120637980) (lf 33737762475) (lf 33737762475)) (node (lf 24422989) (lf 8880230121902134) (lf 24422989) (lf 24422989)) (node (lf 34424350952) (lf 8316590553594916) (lf 34424350952) (lf 34424350952)))) (node (node (node (lf 5509489161) (lf 203023) (lf 7331292299425840) (lf 5509489161)) (node (lf 25413638821) (lf 7258445358575632) (lf 25413638821) (lf 25413638821)) (node (lf 11428729413) (lf 17345794844700) (lf 11428729413) (lf 11428729413)) (node (lf 6489131342348980264) (lf 16383600024618) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 6132957785691270) (lf 212301) (lf 9023442317793340) (lf 6132957785691270)) (node (lf 12869137) (lf 7260506942893072) (lf 12869137) (lf 12869137)) (node (lf 11688645605233732) (lf 17340426115112) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 6597710796859939886) (lf 6908249828777992) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 48050839) (lf 217471) (lf 48050839) (lf 48050839)) (node (lf 64318117) (lf 6415533324393496) (lf 64318117) (lf 64318117)) (node (lf 15725791765) (lf 7471479764576302) (lf 15725791765) (lf 15725791765)) (node (lf 9023792654426288) (lf 8315626333429780) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 15691169481860) (lf 33874049052) (lf 15691169481860) (lf 15691169481860)) (node (lf 16793237021) (lf 32241635356) (lf 16793237021) (lf 16793237021)) (node (lf 67221712) (lf 8954172279420982) (lf 67221712) (lf 67221712)) (node (lf 16809519677) (lf 9023988852385828) (lf 16809519677) (lf 16809519677))))) (node (node (node (node (lf 75397) (lf 9024618898766012) (lf 8175853332626470) (lf 75397)) (node (lf 14103629349) (lf 16518892544046) (lf 14103629349) (lf 14103629349)) (node (lf 16545311) (lf 14591904996380) (lf 16545311) (lf 16545311)) (node (lf 124651) (lf 8881057708419148) (lf 124651) (lf 124651))) (node (node (lf 71179) (lf 197931) (lf 8388197859500080) (lf 71179)) (node (lf 8468059687) (lf 6062589015505936) (lf 8468059687) (lf 8468059687)) (node (lf 52792967) (lf 7189452882466846) (lf 52792967) (lf 52792967)) (node (lf 61707947) (lf 17620555333692) (lf 61707947) (lf 61707947))) (node (node (lf 23794622089) (lf 218459) (lf 9023443391535172) (lf 23794622089)) (node (lf 32258742416) (lf 8881049655355408) (lf 32258742416) (lf 32258742416)) (node (lf 6020685853485730830) (lf 17344721098792) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195757161) (lf 7331424369671176) (lf 15195757161) (lf 15195757161))) (node (node (lf 15480331) (lf 20418672664) (lf 15480331) (lf 15480331)) (node (lf 25683650215) (lf 8949632767390744) (lf 25683650215) (lf 25683650215)) (node (lf 108231) (lf 7190143030029364) (lf 108231) (lf 108231)) (node (lf 66448101) (lf 9018628733160484) (lf 66448101) (lf 66448101)))) (node (node (node (lf 18092549) (lf 17557085609150) (lf 6626779413372970) (lf 18092549)) (node (lf 23533541003) (lf 17479744648227) (lf 23533541003) (lf 23533541003)) (node (lf 25684700831) (lf 14180660309020) (lf 25684700831) (lf 25684700831)) (node (lf 64344805) (lf 14522662278152) (lf 64344805) (lf 64344805))) (node (node (lf 53828229) (lf 212277) (lf 8597929972496434) (lf 53828229)) (node (lf 32124526251) (lf 16512031150096) (lf 32124526251) (lf 32124526251)) (node (lf 28104298181) (lf 8878989950086174) (lf 28104298181) (lf 28104298181)) (node (lf 32408721069) (lf 7328125834763272) (lf 32408721069) (lf 32408721069))) (node (node (lf 76309) (lf 203119) (lf 9023997979191400) (lf 76309)) (node (lf 32664020627) (lf 16513104885784) (lf 32664020627) (lf 32664020627)) (node (lf 10892384785) (lf 8456229605104684) (lf 10892384785) (lf 10892384785)) (node (lf 17343762993) (lf 9023985094289416) (lf 17343762993) (lf 17343762993))) (node (node (lf 25543126158) (lf 14182424550424) (lf 25543126158) (lf 25543126158)) (node (lf 25685227179) (lf 8458838260885528) (lf 25685227179) (lf 25685227179)) (node (lf 113363) (lf 8881054487193652) (lf 113363) (lf 113363)) (node (lf 64874167) (lf 6626916047021092) (lf 64874167) (lf 64874167)))) (node (node (node (lf 10228231) (lf 199939) (lf 8598066337709098) (lf 10228231)) (node (lf 14645746219) (lf 17488612752508) (lf 14645746219) (lf 14645746219)) (node (lf 32305) (lf 17344184225820) (lf 32305) (lf 32305)) (node (lf 61198023) (lf 16246159497252) (lf 61198023) (lf 61198023))) (node (node (lf 4866635143709728262) (lf 219457) (lf 9020693538703420) (lf 4866635143709728262)) (node (lf 32128196239) (lf 8948807059921936) (lf 32128196239) (lf 32128196239)) (node (lf 20748875) (lf 8458839066191902) (lf 20748875) (lf 20748875)) (node (lf 8882779749193900) (lf 6696456399899656) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 14588969297028) (lf 201607) (lf 14588969297028) (lf 14588969297028)) (node (lf 15717386773) (lf 14039194292248) (lf 15717386773) (lf 15717386773)) (node (lf 63283917) (lf 7261747651579948) (lf 63283917) (lf 63283917)) (node (lf 32409232049) (lf 8177087061991438) (lf 32409232049) (lf 32409232049))) (node (node (lf 91811) (lf 26894700572) (lf 91811) (lf 91811)) (node (lf 8809175004828826) (lf 16513910193180) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 24418845) (lf 8458292531599414) (lf 24418845) (lf 24418845)) (node (lf 33355323) (lf 8317827504185380) (lf 33355323) (lf 33355323)))) (node (node (node (lf 4757210232804084740) (lf 206101) (lf 8597929704060976) (lf 4757210232804084740)) (node (lf 31859237549) (lf 8947295231422480) (lf 31859237549) (lf 31859237549)) (node (lf 5840189336398889988) (lf 17488603052060) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 63296231) (lf 14527773057072) (lf 63296231) (lf 63296231))) (node (node (lf 7259959083474566) (lf 210255) (lf 7331843934292030) (lf 7259959083474566)) (node (lf 15179471401) (lf 8949356815739920) (lf 15179471401) (lf 15179471401)) (node (lf 53843653) (lf 14042952394792) (lf 53843653) (lf 53843653)) (node (lf 32409243311) (lf 8385993467518984) (lf 32409243311) (lf 32409243311))) (node (node (lf 48053911) (lf 13420736819216) (lf 48053911) (lf 48053911)) (node (lf 8597930391455892) (lf 8878439388961816) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 6128983214008076308) (lf 8949360842271790) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 30729779) (lf 9019451219403796) (lf 30729779) (lf 30729779))) (node (node (lf 7394316839) (lf 12528863702046) (lf 7394316839) (lf 7394316839)) (node (lf 16013853) (lf 12392604915740) (lf 16013853) (lf 16013853)) (node (lf 131280) (lf 7473268081597498) (lf 131280) (lf 131280)) (node (lf 16807942717) (lf 8596691411293222) (lf 16807942717) (lf 16807942717))))) (node (node (node (node (lf 75399) (lf 17347436095) (lf 8388196517322790) (lf 75399)) (node (lf 6587435529) (lf 17343527843892) (lf 6587435529) (lf 6587435529)) (node (lf 33324599) (lf 12531118139420) (lf 33324599) (lf 33324599)) (node (lf 124579) (lf 8954175232211020) (lf 124579) (lf 124579))) (node (node (lf 79499) (lf 207147) (lf 8389847126954032) (lf 79499)) (node (lf 14914706987) (lf 7047751441333264) (lf 14914706987) (lf 14914706987)) (node (lf 102985) (lf 8948671500015646) (lf 102985) (lf 102985)) (node (lf 16805844557) (lf 16246167885892) (lf 16805844557) (lf 16805844557))) (node (node (lf 54862473) (lf 202083) (lf 8600957656027216) (lf 54862473)) (node (lf 7933290003) (lf 8954167179147280) (lf 7933290003) (lf 7933290003)) (node (lf 28105870991) (lf 17482429013032) (lf 28105870991) (lf 28105870991)) (node (lf 17343766121) (lf 8177086256685064) (lf 17343766121) (lf 17343766121))) (node (node (lf 49100435) (lf 21917356056) (lf 49100435) (lf 49100435)) (node (lf 93877) (lf 8458013627158552) (lf 93877) (lf 93877)) (node (lf 102039) (lf 8457055312573492) (lf 102039) (lf 102039)) (node (lf 64342709) (lf 8174478674646052) (lf 64342709) (lf 64342709)))) (node (node (node (lf 70277) (lf 33881713) (lf 8385998030921770) (lf 70277)) (node (lf 31590276779) (lf 16520106008652) (lf 31590276779) (lf 31590276779)) (node (lf 34275686047) (lf 17479207775260) (lf 34275686047) (lf 34275686047)) (node (lf 62245573) (lf 14522663851022) (lf 62245573) (lf 62245573))) (node (node (lf 27425579146) (lf 220471) (lf 9023440975616050) (lf 27425579146)) (node (lf 25682075279) (lf 6415394811697168) (lf 25682075279) (lf 25682075279)) (node (lf 28104298121) (lf 7472852006637598) (lf 28104298121) (lf 28104298121)) (node (lf 34020383461) (lf 6203737748031496) (lf 34020383461) (lf 34020383461))) (node (node (lf 11422413333) (lf 213361) (lf 9023998784497774) (lf 11422413333)) (node (lf 8527424074368146) (lf 6132958833949720) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 15187876425) (lf 8456641921968172) (lf 15187876425) (lf 15187876425)) (node (lf 6633282059200667696) (lf 6204150870201358) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 15897) (lf 17343520503832) (lf 15897) (lf 15897)) (node (lf 25416263323) (lf 8953343619162136) (lf 25416263323) (lf 25416263323)) (node (lf 108235) (lf 8954172010985524) (lf 108235) (lf 108235)) (node (lf 126709) (lf 6909078220601380) (lf 126709) (lf 126709)))) (node (node (node (lf 43848327) (lf 207763) (lf 8317828309491754) (lf 43848327)) (node (lf 14645746213) (lf 10464698314768) (lf 14645746213) (lf 14645746213)) (node (lf 66109) (lf 16520084232220) (lf 66109) (lf 66109)) (node (lf 62770855) (lf 14523476500522) (lf 62770855) (lf 62770855))) (node (node (lf 23526186631) (lf 204101) (lf 8599305704218684) (lf 23526186631)) (node (lf 8386960926004366) (lf 7190000759236624) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 61709003) (lf 8953344424468510) (lf 61709003) (lf 61709003)) (node (lf 17075330607) (lf 9018624975064072) (lf 17075330607) (lf 17075330607))) (node (node (lf 14592728181380) (lf 215421) (lf 14592728181380) (lf 14592728181380)) (node (lf 49638067) (lf 6415395885439000) (lf 49638067) (lf 49638067)) (node (lf 63283857) (lf 8880503657633836) (lf 63283857) (lf 63283857)) (node (lf 34557254353) (lf 6274108103346196) (lf 34557254353) (lf 34557254353))) (node (node (lf 5262036981152760836) (lf 27700010012) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 16021045) (lf 23365963804) (lf 16021045) (lf 16021045)) (node (lf 129757) (lf 8458429970553910) (lf 129757) (lf 129757)) (node (lf 66451131) (lf 8319476771639332) (lf 66451131) (lf 66451131)))) (node (node (node (lf 4758337233298133508) (lf 198949) (lf 8316592164207664) (lf 4758337233298133508)) (node (lf 62225069) (lf 11976528377872) (lf 62225069) (lf 62225069)) (node (lf 30791801541) (lf 13765120643102) (lf 30791801541) (lf 30791801541)) (node (lf 63296201) (lf 17620552187952) (lf 63296201) (lf 63296201))) (node (node (lf 6581132809) (lf 218447) (lf 8388199738548286) (lf 6581132809)) (node (lf 12866065) (lf 8949631693648912) (lf 12866065) (lf 12866065)) (node (lf 58041037) (lf 14043220831272) (lf 58041037) (lf 58041037)) (node (lf 34288293583) (lf 7330599735944200) (lf 34288293583) (lf 34288293583))) (node (node (lf 6565385) (lf 13421542128656) (lf 6565385) (lf 6565385)) (node (lf 10915272581735462) (lf 8878851705825304) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 16797136168132) (lf 8949635720180782) (lf 16797136168132) (lf 16797136168132)) (node (lf 8813030826419378) (lf 8597925945964564) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 5299825134215644166) (lf 14182426123294) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5696916990821685276) (lf 14041878648860) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 58983) (lf 8951424037201978) (lf 58983) (lf 58983)) (node (lf 6849983639568037948) (lf 7330466323521574) (lf 6849983639568037948) (lf 6849983639568037948)))))) (node (node (node (node (node (lf 9733) (lf 34560400093) (lf 9019316196368422) (lf 9733)) (node (lf 12530342511750) (lf 17480961031198) (lf 12530342511750) (lf 12530342511750)) (node (lf 17342724139180) (lf 17477865592860) (lf 17342724139180) (lf 17342724139180)) (node (lf 120549) (lf 8951425916250184) (lf 120549) (lf 120549))) (node (node (lf 27017945737) (lf 208165) (lf 8176266991667248) (lf 27017945737)) (node (lf 6589011471) (lf 14038120544272) (lf 6589011471) (lf 6589011471)) (node (lf 8036632797480068) (lf 17338547064862) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29152811) (lf 15968178841148) (lf 29152811) (lf 29152811))) (node (node (lf 12853769) (lf 217429) (lf 8390123883911230) (lf 12853769)) (node (lf 23802501777) (lf 8880499899537424) (lf 23802501777) (lf 23802501777)) (node (lf 62241485) (lf 14043757704232) (lf 62241485) (lf 62241485)) (node (lf 8953355324476622) (lf 7331286930716680) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 40185481) (lf 14044983498768) (lf 40185481) (lf 40185481)) (node (lf 48064151) (lf 8949357889481752) (lf 48064151) (lf 48064151)) (node (lf 45639) (lf 7473266470984750) (lf 45639) (lf 45639)) (node (lf 13097123365570612) (lf 5992772710976548) (lf 13097123365570612) (lf 13097123365570612)))) (node (node (node (lf 99979) (lf 6885977045520137278) (lf 8600952018882598) (lf 99979)) (node (lf 7931189803) (lf 17343528368182) (lf 7931189803) (lf 7931189803)) (node (lf 8471211551) (lf 14592710305820) (lf 8471211551) (lf 8471211551)) (node (lf 27576901) (lf 8953350866919502) (lf 27576901) (lf 27576901))) (node (node (lf 44906123) (lf 198961) (lf 9023440707180592) (lf 44906123)) (node (lf 14914706959) (lf 8947707548285968) (lf 14914706959) (lf 14914706959)) (node (lf 14114132489) (lf 8949221255833630) (lf 14114132489) (lf 14114132489)) (node (lf 16805841485) (lf 16798746208360) (lf 16805841485) (lf 16805841485))) (node (node (lf 13380115) (lf 207209) (lf 9023582441102416) (lf 13380115)) (node (lf 5516420955041973266) (lf 12389920552984) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 14321487285390) (lf 6345167264046124) (lf 14321487285390) (lf 14321487285390)) (node (lf 15195742769) (lf 8319473013542920) (lf 15195742769) (lf 15195742769))) (node (node (lf 81439) (lf 13424765463576) (lf 81439) (lf 81439)) (node (lf 8471737907) (lf 8458288505067544) (lf 8471737907) (lf 8471737907)) (node (lf 23368217) (lf 8458292263163956) (lf 23368217) (lf 23368217)) (node (lf 126583) (lf 6908253586874404) (lf 126583) (lf 126583)))) (node (node (node (lf 84613) (lf 131839) (lf 6909079025907754) (lf 84613)) (node (lf 8245948290253962) (lf 17345008171086) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 13150432353438) (lf 16517668303900) (lf 13150432353438) (lf 13150432353438)) (node (lf 8601235784829092) (lf 16246155302932) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 10611335695) (lf 220475) (lf 8386962519522364) (lf 10611335695)) (node (lf 32123999911) (lf 8948669620967440) (lf 32123999911) (lf 32123999911)) (node (lf 31327621769) (lf 8458289310373918) (lf 31327621769) (lf 31327621769)) (node (lf 34019330765) (lf 8314800089090056) (lf 34019330765) (lf 34019330765))) (node (node (lf 24333593235) (lf 199029) (lf 24333593235) (lf 24333593235)) (node (lf 15719492147) (lf 7188490004479000) (lf 15719492147) (lf 15719492147)) (node (lf 28105874065) (lf 7260510700989484) (lf 28105874065) (lf 28105874065)) (node (lf 34557255405) (lf 8175712672446478) (lf 34557255405) (lf 34557255405))) (node (node (lf 18979) (lf 26218093596) (lf 18979) (lf 18979)) (node (lf 25684694683) (lf 12390725860380) (lf 25684694683) (lf 25684694683)) (node (lf 128667) (lf 8949636793922614) (lf 128667) (lf 128667)) (node (lf 131829) (lf 8597928093448228) (lf 131829) (lf 131829)))) (node (node (node (lf 52252295) (lf 206089) (lf 8315767530480688) (lf 52252295)) (node (lf 49633963) (lf 6554757911556112) (lf 49633963) (lf 49633963)) (node (lf 102083) (lf 17344989535260) (lf 102083) (lf 102083)) (node (lf 15194181193) (lf 14527771484202) (lf 15194181193) (lf 15194181193))) (node (node (lf 27824823947) (lf 214345) (lf 9023167439884348) (lf 27824823947)) (node (lf 12869161) (lf 8949219376785424) (lf 12869161) (lf 12869161)) (node (lf 11687544482993220) (lf 12804923349032) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 6597710796861000750) (lf 8315212405953544) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 40185491) (lf 211867) (lf 40185491) (lf 40185491)) (node (lf 49638037) (lf 8456089481795608) (lf 49638037) (lf 49638037)) (node (lf 124627) (lf 8882977558814764) (lf 124627) (lf 124627)) (node (lf 34557239985) (lf 8314939138657300) (lf 34557239985) (lf 34557239985))) (node (node (lf 30783396517) (lf 32241649180) (lf 30783396517) (lf 30783396517)) (node (lf 16793237045) (lf 27400359964) (lf 16793237045) (lf 16793237045)) (node (lf 65119) (lf 8951423500331062) (lf 65119) (lf 65119)) (node (lf 65918651) (lf 8601226628356132) (lf 65918651) (lf 65918651))))) (node (node (node (node (lf 4650039322884967428) (lf 9024618900871388) (lf 8386822127777830) (lf 4650039322884967428)) (node (lf 8104935922943110) (lf 27431573544) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 97855) (lf 13767268129820) (lf 97855) (lf 97855)) (node (lf 120551) (lf 7473270497516620) (lf 120551) (lf 120551))) (node (node (lf 13764332424324) (lf 204071) (lf 9020691928090672) (lf 13764332424324)) (node (lf 14911036967) (lf 17336668010512) (lf 14911036967) (lf 14911036967)) (node (lf 20745735) (lf 6415396690745374) (lf 20745735) (lf 20745735)) (node (lf 62248619) (lf 16243057802812) (lf 62248619) (lf 62248619))) (node (node (lf 38084233) (lf 218455) (lf 8317831799152708) (lf 38084233)) (node (lf 32258743468) (lf 8880637338491920) (lf 32258743468) (lf 32258743468)) (node (lf 6020685853485732934) (lf 17481623703592) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 8953355323415726) (lf 8597924335351816) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 15481371) (lf 17480957361168) (lf 15481371) (lf 15481371)) (node (lf 64847543) (lf 7471889128649752) (lf 64847543) (lf 64847543)) (node (lf 60999) (lf 8882977827250222) (lf 60999) (lf 60999)) (node (lf 64349909) (lf 7329778860313636) (lf 64349909) (lf 64349909)))) (node (node (node (lf 68101) (lf 17626477227198) (lf 9023439365003302) (lf 68101)) (node (lf 5372024290913567754) (lf 14594750326842) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17062194735) (lf 12806265531420) (lf 17062194735) (lf 17062194735)) (node (lf 30722597) (lf 8954176305952852) (lf 30722597) (lf 30722597))) (node (node (lf 53828235) (lf 199987) (lf 7331292567861298) (lf 53828235)) (node (lf 23802500775) (lf 12801165250576) (lf 23802500775) (lf 23802500775)) (node (lf 5912387393181747208) (lf 7260508821941278) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 6561611424266754092) (lf 17623916806252) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 47001235) (lf 209261) (lf 9023448223373416) (lf 47001235)) (node (lf 32664021683) (lf 14039194286104) (lf 32664021683) (lf 32664021683)) (node (lf 107089) (lf 7189592200469548) (lf 107089) (lf 107089)) (node (lf 17343765041) (lf 8390116636153864) (lf 17343765041) (lf 17343765041))) (node (node (lf 21381065870) (lf 14039194306072) (lf 21381065870) (lf 21381065870)) (node (lf 5660817894048293914) (lf 8458425944022040) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 42571) (lf 8880642170330164) (lf 42571) (lf 42571)) (node (lf 126695) (lf 8385997225615396) (lf 126695) (lf 126695)))) (node (node (node (lf 51726981) (lf 67500785) (lf 8386822664648746) (lf 51726981)) (node (lf 14642600491) (lf 17349571573872) (lf 14642600491) (lf 14642600491)) (node (lf 16546353) (lf 14183076237340) (lf 16546353) (lf 16546353)) (node (lf 29150759) (lf 14523743364132) (lf 29150759) (lf 29150759))) (node (node (lf 4865508142411944966) (lf 213313) (lf 8317006091683900) (lf 4865508142411944966)) (node (lf 25681546895) (lf 7471063421180944) (lf 25681546895) (lf 25681546895)) (node (lf 15970888682632) (lf 8458426749328414) (lf 15970888682632) (lf 15970888682632)) (node (lf 8882986311862444) (lf 6203875186985992) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 28635902613) (lf 203659) (lf 28635902613) (lf 28635902613)) (node (lf 8201194005) (lf 8877339877325848) (lf 8201194005) (lf 8201194005)) (node (lf 54894225) (lf 8879266707043372) (lf 54894225) (lf 54894225)) (node (lf 32409244337) (lf 8386956345506830) (lf 32409244337) (lf 32409244337))) (node (node (lf 84643) (lf 25007256604) (lf 84643) (lf 84643)) (node (lf 6697975103968410) (lf 14039999593500) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 32815701) (lf 8950598866604086) (lf 32815701) (lf 32815701)) (node (lf 128635) (lf 7331840444631076) (lf 128635) (lf 128635)))) (node (node (node (lf 9804456457) (lf 206095) (lf 8175717235849264) (lf 9804456457)) (node (lf 46488229) (lf 7469551592681488) (lf 46488229) (lf 46488229)) (node (lf 13578310213) (lf 17483234322460) (lf 13578310213) (lf 13578310213)) (node (lf 12673603213496360) (lf 16795916888106) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 7258857692533894) (lf 215373) (lf 8601367288536124) (lf 7258857692533894)) (node (lf 29647407) (lf 7471613176998928) (lf 29647407) (lf 29647407)) (node (lf 11688645606021700) (lf 17477865592872) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 34288819947) (lf 7330462296989704) (lf 34288819947) (lf 34288819947))) (node (node (lf 41758355) (lf 219519) (lf 41758355) (lf 41758355)) (node (lf 64318101) (lf 7189589516114968) (lf 64318101) (lf 64318101)) (node (lf 6128983214411523140) (lf 8456642190403630) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 9023792653377712) (lf 9019313780449300) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 15692243223684) (lf 34134096924) (lf 15692243223684) (lf 15692243223684)) (node (lf 16017965) (lf 33855393820) (lf 16017965) (lf 16017965)) (node (lf 112848) (lf 8950599403475002) (lf 112848) (lf 112848)) (node (lf 17346914925) (lf 6204154091426854) (lf 17346914925) (lf 17346914925))))) (node (node (node (node (lf 83589) (lf 8918858818762940) (lf 8317003138893862) (lf 83589)) (node (lf 6587436553) (lf 17343526271022) (lf 6587436553) (lf 6587436553)) (node (lf 33324603) (lf 16516057685020) (lf 33324603) (lf 33324603)) (node (lf 120515) (lf 8951426453121100) (lf 120515) (lf 120515))) (node (node (lf 11279883) (lf 199979) (lf 8599304093605936) (lf 11279883)) (node (lf 6319525391) (lf 6132957760207888) (lf 6319525391) (lf 6319525391)) (node (lf 60661447) (lf 7259821627168798) (lf 60661447) (lf 60661447)) (node (lf 8812479994762410) (lf 15971288404030) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28089589385) (lf 207763) (lf 9023580830489668) (lf 28089589385)) (node (lf 91699) (lf 8951418400057360) (lf 91699) (lf 91699)) (node (lf 6020685853350202382) (lf 17482160576552) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17343766125) (lf 8175849306094600) (lf 17343766125) (lf 17343766125))) (node (node (lf 41760403) (lf 26212317208) (lf 41760403) (lf 41760403)) (node (lf 24608853655) (lf 7191376222523416) (lf 24608853655) (lf 24608853655)) (node (lf 126675) (lf 7260511774731316) (lf 126675) (lf 126675)) (node (lf 66448085) (lf 6204153822991396) (lf 66448085) (lf 66448085)))) (node (node (node (lf 9710085) (lf 131713) (lf 7330466860392490) (lf 9710085)) (node (lf 31587130027) (lf 17480968371258) (lf 31587130027) (lf 31587130027)) (node (lf 34275686071) (lf 14592978742300) (lf 34275686071) (lf 34275686071)) (node (lf 61196997) (lf 14527762571272) (lf 61196997) (lf 61196997))) (node (node (lf 23123268740) (lf 210231) (lf 9020142440708146) (lf 23123268740)) (node (lf 25682075303) (lf 17474107494416) (lf 25682075303) (lf 25682075303)) (node (lf 31325523653) (lf 8949358694788126) (lf 31325523653) (lf 31325523653)) (node (lf 34019333837) (lf 7328538151626760) (lf 34019333837) (lf 34019333837))) (node (node (lf 11416119827) (lf 205711) (lf 8601373730987116) (lf 11416119827)) (node (lf 6556824359486610) (lf 17337741752344) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 15187877449) (lf 8878442073316396) (lf 15187877449) (lf 15187877449)) (node (lf 15194169905) (lf 6625951021549582) (lf 15194169905) (lf 15194169905))) (node (node (lf 13078081645710) (lf 14594741413912) (lf 13078081645710) (lf 13078081645710)) (node (lf 25685227163) (lf 8881050729097240) (lf 25685227163) (lf 25685227163)) (node (lf 113355) (lf 8951423231895604) (lf 113355) (lf 113355)) (node (lf 66973415) (lf 8597240898675748) (lf 66973415) (lf 66973415)))) (node (node (node (lf 10231303) (lf 201987) (lf 9020278805920810) (lf 10231303)) (node (lf 8200149541) (lf 17488621141116) (lf 8200149541) (lf 8200149541)) (node (lf 33848881) (lf 17481623703580) (lf 33848881) (lf 33848881)) (node (lf 61197991) (lf 17620549042212) (lf 61197991) (lf 61197991))) (node (node (lf 21378702987) (lf 220481) (lf 8177093236006972) (lf 21378702987)) (node (lf 6697148857535630) (lf 6415944567515152) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 28089931) (lf 8881051534403614) (lf 28089931) (lf 28089931)) (node (lf 8882986310277292) (lf 7329775102217224) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 14592728181394) (lf 211325) (lf 14592728181394) (lf 14592728181394)) (node (lf 10840916898629652) (lf 16513104891928) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 54893201) (lf 8458016311513132) (lf 54893201) (lf 54893201)) (node (lf 34557254377) (lf 8317824551395342) (lf 34557254377) (lf 34557254377))) (node (node (lf 84517) (lf 27423184924) (lf 84517) (lf 84517)) (node (lf 8809037429298330) (lf 17338547059740) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 32815645) (lf 8880504999811126) (lf 32815645) (lf 32815645)) (node (lf 66976507) (lf 8388196248887332) (lf 66976507) (lf 66976507)))) (node (node (node (lf 4758337232222555140) (lf 214297) (lf 9020142172272688) (lf 4758337232222555140)) (node (lf 62218925) (lf 10877012555792) (lf 62218925) (lf 62218925)) (node (lf 5840189336935760900) (lf 11840967954462) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61198025) (lf 15971284734000) (lf 61198025) (lf 61198025))) (node (node (lf 7259959083209862) (lf 213327) (lf 8176268870715454) (lf 7259959083209862)) (node (lf 12868113) (lf 7471888054907920) (lf 12868113) (lf 12868113)) (node (lf 62233291) (lf 16516862994472) (lf 62233291) (lf 62233291)) (node (lf 34288819919) (lf 8597099701624840) (lf 34288819919) (lf 34288819919))) (node (node (lf 48049799) (lf 21915252752) (lf 48049799) (lf 48049799)) (node (lf 93751) (lf 8948808133663768) (lf 93751) (lf 93751)) (node (lf 29718055573) (lf 7049679613228078) (lf 29718055573) (lf 29718055573)) (node (lf 64349875) (lf 7331288541329428) (lf 64349875) (lf 64349875))) (node (node (lf 13838868007) (lf 13424767036446) (lf 13838868007) (lf 13838868007)) (node (lf 32799277) (lf 12530044393500) (lf 32799277) (lf 32799277)) (node (lf 52837) (lf 8880642975636538) (lf 52837) (lf 52837)) (node (lf 6849983639570143324) (lf 6274935152992294) (lf 6849983639570143324) (lf 6849983639570143324))))) (node (node (node (node (lf 83591) (lf 6886012574028586078) (lf 8599302751428646) (lf 83591)) (node (lf 14105727525) (lf 14044993460278) (lf 14105727525) (lf 14105727525)) (node (lf 16539167) (lf 12805997094940) (lf 16539167) (lf 16539167)) (node (lf 8530729332999330) (lf 8458845508642894) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 87691) (lf 208171) (lf 8600953361059888) (lf 87691)) (node (lf 14910510607) (lf 7188488930737168) (lf 14910510607) (lf 14910510607)) (node (lf 14112034313) (lf 8878440194268190) (lf 14112034313) (lf 14112034313)) (node (lf 16806894181) (lf 17620557430852) (lf 16806894181) (lf 16806894181))) (node (node (lf 54878865) (lf 207203) (lf 9023170124238928) (lf 54878865)) (node (lf 15450533427) (lf 10878086297624) (lf 15450533427) (lf 15450533427)) (node (lf 32132931215) (lf 16521157978152) (lf 32132931215) (lf 32132931215)) (node (lf 15195755089) (lf 8317823746088968) (lf 15195755089) (lf 15195755089))) (node (node (lf 49100427) (lf 11841667356696) (lf 49100427) (lf 49100427)) (node (lf 93849) (lf 8880226095370264) (lf 93849) (lf 93849)) (node (lf 126615) (lf 8879267780785204) (lf 126615) (lf 126615)) (node (lf 64334517) (lf 8315216164049956) (lf 64334517) (lf 64334517)))) (node (node (node (lf 39129733) (lf 33880689) (lf 8597104265027626) (lf 39129733)) (node (lf 6556273527833738) (lf 17344739735628) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 25683648159) (lf 13768878748700) (lf 25683648159) (lf 25683648159)) (node (lf 62245541) (lf 14521860114452) (lf 62245541) (lf 62245541))) (node (node (lf 27425576068) (lf 210235) (lf 9023990731434034) (lf 27425576068)) (node (lf 32128197295) (lf 6556132301101072) (lf 32128197295) (lf 32128197295)) (node (lf 31325523593) (lf 8458014432464926) (lf 31325523593) (lf 31325523593)) (node (lf 32408718029) (lf 6625950216243208) (lf 32408718029) (lf 32408718029))) (node (node (lf 11416119813) (lf 215409) (lf 11416119813) (lf 11416119813)) (node (lf 8527424342803602) (lf 6344065068055576) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 10891858449) (lf 8878854390179884) (lf 10891858449) (lf 10891858449)) (node (lf 6633810031209914416) (lf 6626775655276558) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 15889) (lf 21918923804) (lf 15889) (lf 15889)) (node (lf 33738290867) (lf 8954168252889112) (lf 33738290867) (lf 33738290867)) (node (lf 128723) (lf 7190418176373814) (lf 128723) (lf 128723)) (node (lf 67497705) (lf 7331290688813092) (lf 67497705) (lf 67497705)))) (node (node (node (lf 52236935) (lf 208131) (lf 8388197054193706) (lf 52236935)) (node (lf 25413638827) (lf 6062176698642448) (lf 25413638827) (lf 25413638827)) (node (lf 66097) (lf 17344721098780) (lf 66097) (lf 66097)) (node (lf 64868007) (lf 14523744937002) (lf 64868007) (lf 64868007))) (node (node (lf 23529857679) (lf 206149) (lf 9021518172430396) (lf 23529857679)) (node (lf 8386960790473870) (lf 7260369503938576) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 54367883) (lf 8954169058195486) (lf 54367883) (lf 54367883)) (node (lf 15195741743) (lf 6204150064894984) (lf 15195741743) (lf 15195741743))) (node (node (lf 77335) (lf 217469) (lf 77335) (lf 77335)) (node (lf 47539877) (lf 6556133374842904) (lf 47539877) (lf 47539877)) (node (lf 8458639374389392) (lf 8950872402335788) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 34557254321) (lf 6625951826855956) (lf 34557254321) (lf 34557254321))) (node (node (lf 5263726381306497570) (lf 28496930844) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 16021037) (lf 24172843036) (lf 16021037) (lf 16021037)) (node (lf 58043085) (lf 8880642438765622) (lf 58043085) (lf 58043085)) (node (lf 66975475) (lf 8389845516341284) (lf 66975475) (lf 66975475)))) (node (node (node (lf 20573393543) (lf 199973) (lf 8386960908909616) (lf 20573393543)) (node (lf 8316454742348964) (lf 12388846811152) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 8036632798268098) (lf 14039999598622) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 16524007557320) (lf 12943174170674) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 10876100105) (lf 221519) (lf 9021518440865854) (lf 10876100105)) (node (lf 29647401) (lf 7472850127589392) (lf 29647401) (lf 29647401)) (node (lf 62235341) (lf 14180660309032) (lf 62235341) (lf 62235341)) (node (lf 34288293551) (lf 8175024672367624) (lf 34288293551) (lf 34288293551))) (node (node (lf 6564361) (lf 13424494929936) (lf 6564361) (lf 6564361)) (node (lf 10915272581735446) (lf 7190139271932952) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 15146928408724) (lf 8950597792862254) (lf 15146928408724) (lf 15146928408724)) (node (lf 125557) (lf 9020138414176276) (lf 125557) (lf 125557))) (node (node (lf 5299825683971458054) (lf 14594742986782) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25416264365) (lf 14179318126620) (lf 25416264365) (lf 25416264365)) (node (lf 58987) (lf 8882979437862970) (lf 58987) (lf 58987)) (node (lf 6849983638762731580) (lf 8174891259944998) (lf 6849983638762731580) (lf 6849983638762731580)))))) (node (node (node (node (node (lf 34309) (lf 34560400061) (lf 8175028698899494) (lf 34309)) (node (lf 15829952974498) (lf 26217568296) (lf 15829952974498) (lf 15829952974498)) (node (lf 33872508084) (lf 12392873352220) (lf 33872508084) (lf 33872508084)) (node (lf 124645) (lf 8882981316911176) (lf 124645) (lf 124645))) (node (node (lf 10464723799172) (lf 197927) (lf 8317004481071152) (lf 10464723799172)) (node (lf 14911036971) (lf 14175560022032) (lf 14911036971) (lf 14911036971)) (node (lf 101959) (lf 17475986542622) (lf 101959) (lf 101959)) (node (lf 62773995) (lf 15971287879740) (lf 62773995) (lf 62773995))) (node (node (lf 21242377) (lf 218453) (lf 9023442586228798) (lf 21242377)) (node (lf 32392961709) (lf 8950868644239376) (lf 32392961709) (lf 32392961709)) (node (lf 8318658068976836) (lf 17342305170472) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8953355324476590) (lf 8175711867140104) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 40184457) (lf 16518884679696) (lf 40184457) (lf 40184457)) (node (lf 64843443) (lf 7049676660438040) (lf 64843443) (lf 64843443)) (node (lf 61017) (lf 8880641365023790) (lf 61017) (lf 61017)) (node (lf 13096641922902068) (lf 6203878945082404) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 83603) (lf 34560925375) (lf 9023164487094310) (lf 83603)) (node (lf 5370334616419582986) (lf 17480967322678) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17062196791) (lf 16516862994460) (lf 17062196791) (lf 17062196791)) (node (lf 27576869) (lf 8954175500646478) (lf 27576869) (lf 27576869))) (node (node (lf 53302923) (lf 201009) (lf 8601365677923376) (lf 53302923)) (node (lf 5444222897855681574) (lf 11839088906256) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 14116229641) (lf 6556821374921758) (lf 14116229641) (lf 14116229641)) (node (lf 16805829165) (lf 17623379935336) (lf 16805829165) (lf 16805829165))) (node (node (lf 39660179) (lf 209257) (lf 9023994757965904) (lf 39660179)) (node (lf 25146780339) (lf 12527360030744) (lf 25146780339) (lf 25146780339)) (node (lf 16383207117966) (lf 6415536008748076) (lf 16383207117966) (lf 16383207117966)) (node (lf 17343765097) (lf 8389841758244872) (lf 17343765097) (lf 17343765097))) (node (node (lf 16530959) (lf 13425302336536) (lf 16530959) (lf 16530959)) (node (lf 8471737899) (lf 8880500973279256) (lf 8471737899) (lf 8471737899)) (node (lf 47691) (lf 8880504731375668) (lf 47691) (lf 47691)) (node (lf 33353271) (lf 7330466055086116) (lf 33353271) (lf 33353271)))) (node (node (node (lf 100997) (lf 67501809) (lf 7331291494119466) (lf 100997)) (node (lf 88621) (lf 17482447125582) (lf 88621) (lf 88621)) (node (lf 17480431529134) (lf 17342305170460) (lf 17480431529134) (lf 17480431529134)) (node (lf 118375) (lf 17620544847892) (lf 118375) (lf 118375))) (node (node (lf 10615529999) (lf 203069) (lf 9020281221839932) (lf 10615529999)) (node (lf 25681548943) (lf 6345163505949712) (lf 25681548943) (lf 25681548943)) (node (lf 15970888682692) (lf 8880501778585630) (lf 15970888682692) (lf 15970888682692)) (node (lf 34019330733) (lf 8385168833792008) (lf 34019330733) (lf 34019330733))) (node (node (lf 28628560531) (lf 202101) (lf 28628560531) (lf 28628560531)) (node (lf 7126927893) (lf 7258858749180952) (lf 7126927893) (lf 7126927893)) (node (lf 54894281) (lf 8456779360922668) (lf 54894281) (lf 54894281)) (node (lf 32409246417) (lf 8316450161850382) (lf 32409246417) (lf 32409246417))) (node (node (lf 20003) (lf 24201947164) (lf 20003) (lf 20003)) (node (lf 33738815147) (lf 12528165338140) (lf 33738815147) (lf 33738815147)) (node (lf 17209452237978) (lf 7191380249055286) (lf 17209452237978) (lf 17209452237978)) (node (lf 125673) (lf 9020140561659940) (lf 125673) (lf 125673)))) (node (node (node (lf 70153) (lf 208137) (lf 6697973597108272) (lf 70153)) (node (lf 31859235499) (lf 7047339124469776) (lf 31859235499) (lf 31859235499)) (node (lf 104131) (lf 17482429013020) (lf 104131) (lf 104131)) (node (lf 15194165801) (lf 15971283161130) (lf 15194165801) (lf 15194165801))) (node (node (lf 23529856647) (lf 218441) (lf 8390123615475772) (lf 23529856647)) (node (lf 6589010449) (lf 6556819495873552) (lf 6589010449) (lf 6589010449)) (node (lf 11688643994620996) (lf 14591636559912) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 6597218146260130862) (lf 6626774849970184) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 41759383) (lf 213375) (lf 41759383) (lf 41759383)) (node (lf 64322229) (lf 8878301950007320) (lf 64322229) (lf 64322229)) (node (lf 108179) (lf 8953346303516716) (lf 108179) (lf 108179)) (node (lf 9023792654438576) (lf 6626776460582932) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 12392634598532) (lf 32263430172) (lf 12392634598532) (lf 12392634598532)) (node (lf 8202770973) (lf 27669319708) (lf 8202770973) (lf 8202770973)) (node (lf 48671) (lf 8882978900992054) (lf 48671) (lf 48671)) (node (lf 8954181570909370) (lf 9023439096567844) (lf 8954181570909370) (lf 8954181570909370))))) (node (node (node (node (lf 69253) (lf 9024618900871356) (lf 8597928361883686) (lf 69253)) (node (lf 6587436581) (lf 32263430184) (lf 6587436581) (lf 6587436581)) (node (lf 16545335) (lf 14042147085340) (lf 16545335) (lf 16545335)) (node (lf 124647) (lf 8951014136257612) (lf 124647) (lf 124647))) (node (node (lf 13764334260870) (lf 207143) (lf 8177091625394224) (lf 13764334260870)) (node (lf 14914708015) (lf 17474107488272) (lf 14914708015) (lf 14914708015)) (node (lf 54366919) (lf 6556134180149278) (lf 54366919) (lf 54366919)) (node (lf 62772907) (lf 16795921606716) (lf 62772907) (lf 62772907))) (node (node (lf 46473871) (lf 210267) (lf 8600956045414468) (lf 46473871)) (node (lf 16516476655760) (lf 8951006083193872) (lf 16516476655760) (lf 16516476655760)) (node (lf 6020121941324106766) (lf 14595931543592) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8953285932850350) (lf 9020136803563528) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 15482395) (lf 20410284056) (lf 15482395) (lf 15482395)) (node (lf 48058007) (lf 8457051554477080) (lf 48058007) (lf 48058007)) (node (lf 60951) (lf 8953346571952174) (lf 60951) (lf 60951)) (node (lf 64349877) (lf 8174203796737060) (lf 64349877) (lf 64349877)))) (node (node (node (lf 5509637) (lf 17626477223102) (lf 8601364335746086) (lf 5509637)) (node (lf 5372024291182003210) (lf 16518895689786) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17062194719) (lf 13768341875740) (lf 17062194719) (lf 17062194719)) (node (lf 26511909) (lf 8954180064049264) (lf 26511909) (lf 26511909))) (node (node (lf 45425285) (lf 202035) (lf 8175717504284722) (lf 45425285)) (node (lf 25682075307) (lf 13763241594896) (lf 25682075307) (lf 25682075307)) (node (lf 5912387943877872648) (lf 7471615056047134) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 34020383467) (lf 5850382196022280) (lf 34020383467) (lf 34020383467))) (node (node (lf 47003283) (lf 197999) (lf 8601373194116200) (lf 47003283)) (node (lf 25146779283) (lf 14176633763864) (lf 25146779283) (lf 25146779283)) (node (lf 10892384841) (lf 7259960945171500) (lf 10892384841) (lf 10892384841)) (node (lf 15195218481) (lf 8601222870259720) (lf 15195218481) (lf 15195218481))) (node (node (lf 25543128214) (lf 14044985595928) (lf 25543128214) (lf 25543128214)) (node (lf 5660817894048289818) (lf 8880638412233752) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 63051) (lf 8951010915032116) (lf 63051) (lf 63051)) (node (lf 126647) (lf 8597103459721252) (lf 126647) (lf 126647)))) (node (node (node (lf 69127) (lf 131825) (lf 9020141366966314) (lf 69127)) (node (lf 8199099941) (lf 17487002139760) (lf 8199099941) (lf 8199099941)) (node (lf 32317) (lf 14595394670620) (lf 32317) (lf 32317)) (node (lf 62771943) (lf 14525085546532) (lf 62771943) (lf 62771943))) (node (node (lf 4866635141830415366) (lf 215361) (lf 8387374836385852) (lf 4866635141830415366)) (node (lf 32128196263) (lf 8456225847008272) (lf 32128196263) (lf 32128196263)) (node (lf 15970888681608) (lf 8880639217540126) (lf 15970888681608) (lf 15970888681608)) (node (lf 8460567284127916) (lf 6274243931687944) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 28635900549) (lf 215971) (lf 28635900549) (lf 28635900549)) (node (lf 15719492133) (lf 8947708622027800) (lf 15719492133) (lf 15719492133)) (node (lf 32401366673) (lf 8949635451745324) (lf 32401366673) (lf 32401366673)) (node (lf 34557255377) (lf 7331837491841038) (lf 34557255377) (lf 34557255377))) (node (node (lf 85667) (lf 26221245468) (lf 85667) (lf 85667)) (node (lf 8809175004832938) (lf 14177439071260) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 24422941) (lf 7262023871666230) (lf 24422941) (lf 24422941)) (node (lf 33356411) (lf 8317002870458404) (lf 33356411) (lf 33356411)))) (node (node (node (lf 9808650761) (lf 202005) (lf 8316454725253168) (lf 9808650761)) (node (lf 31856089765) (lf 8454714018508816) (lf 31856089765) (lf 31856089765)) (node (lf 11428727301) (lf 17349552955420) (lf 11428727301) (lf 11428727301)) (node (lf 12674084653010984) (lf 17620550615082) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 7259957204161670) (lf 216397) (lf 9023579756747836) (lf 7259957204161670)) (node (lf 15179472401) (lf 8456775602826256) (lf 15179472401) (lf 15179472401)) (node (lf 54893259) (lf 12392873352232) (lf 54893259) (lf 54893259)) (node (lf 32409245359) (lf 8174887233413128) (lf 32409245359) (lf 32409245359))) (node (node (lf 48049811) (lf 221567) (lf 48049811) (lf 48049811)) (node (lf 32932981397) (lf 7259958260816920) (lf 32932981397) (lf 32932981397)) (node (lf 6128138514200037396) (lf 8949223403317294) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 9023792384942256) (lf 6626913899537428) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 8034429470852228) (lf 34142485532) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 16017949) (lf 34124353564) (lf 16017949) (lf 16017949)) (node (lf 131292) (lf 7473130642643002) (lf 131292) (lf 131292)) (node (lf 17346914877) (lf 6626366559638566) (lf 17346914877) (lf 17346914877))))) (node (node (node (node (lf 99973) (lf 9024618093459644) (lf 8177090283216934) (lf 99973)) (node (lf 14105727527) (lf 17480965225518) (lf 14105727527) (lf 14105727527)) (node (lf 16543279) (lf 17340694551580) (lf 16543279) (lf 16543279)) (node (lf 120483) (lf 8882981853782092) (lf 120483) (lf 120483))) (node (node (lf 19682827) (lf 203051) (lf 9021516561817648) (lf 19682827)) (node (lf 14910510631) (lf 6344063994313744) (lf 14910510631) (lf 14910510631)) (node (lf 54365831) (lf 8456090287101982) (lf 54365831) (lf 54365831)) (node (lf 121453) (lf 16246166313022) (lf 121453) (lf 121453))) (node (node (lf 28097979023) (lf 220075) (lf 8319482677219408) (lf 28097979023)) (node (lf 7933291059) (lf 8882973800718352) (lf 7933291059) (lf 7933291059)) (node (lf 28105873039) (lf 16520352668712) (lf 28105873039) (lf 28105873039)) (node (lf 15195757137) (lf 7331836686534664) (lf 15195757137) (lf 15195757137))) (node (node (lf 41760395) (lf 11222520970264) (lf 41760395) (lf 41760395)) (node (lf 33199842983) (lf 7261744967225368) (lf 33199842983) (lf 33199842983)) (node (lf 108183) (lf 8456780434664500) (lf 108183) (lf 108183)) (node (lf 66448053) (lf 6626366291203108) (lf 66448053) (lf 66448053)))) (node (node (node (lf 18098693) (lf 17347443313) (lf 8174891796815914) (lf 18098693)) (node (lf 25144153739) (lf 14595952257100) (lf 25144153739) (lf 25144153739)) (node (lf 25684696735) (lf 16517131430940) (lf 25684696735) (lf 25684696735)) (node (lf 61196965) (lf 15971274248200) (lf 61196965) (lf 61196965))) (node (node (lf 27418236036) (lf 213303) (lf 8316592432643122) (lf 27418236036)) (node (lf 23802498703) (lf 6133919832889360) (lf 23802498703) (lf 23802498703)) (node (lf 27030030985) (lf 8879264827995166) (lf 27030030985) (lf 27030030985)) (node (lf 34019333805) (lf 5851894024521736) (lf 34019333805) (lf 34019333805))) (node (node (lf 11416121877) (lf 209263) (lf 9023586199198828) (lf 11416121877)) (node (lf 8527424343074466) (lf 17475181230104) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 10892382737) (lf 8948810818018348) (lf 10892382737) (lf 10892382737)) (node (lf 6633810031209926736) (lf 6203875992292366) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 8141329) (lf 16518886776856) (lf 8141329) (lf 8141329)) (node (lf 33738816187) (lf 8951419473799192) (lf 33738816187) (lf 33738816187)) (node (lf 128733) (lf 8882978632556596) (lf 128733) (lf 128733)) (node (lf 66973367) (lf 9019453366887460) (lf 66973367) (lf 66973367)))) (node (node (node (lf 37556871) (lf 203659) (lf 7331841249937450) (lf 37556871)) (node (lf 14642600485) (lf 10464695169040) (lf 14642600485) (lf 14642600485)) (node (lf 66111) (lf 14183613110300) (lf 66111) (lf 66111)) (node (lf 64872167) (lf 14522670142502) (lf 64872167) (lf 64872167))) (node (node (lf 23526186635) (lf 222127) (lf 8317830725410876) (lf 23526186635)) (node (lf 8386960926004390) (lf 6556682056919056) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 20747787) (lf 8951420279105566) (lf 20747787) (lf 20747787)) (node (lf 122479) (lf 8174200038640648) (lf 122479) (lf 122479))) (node (node (lf 7471476828873860) (lf 212349) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 10844766129644564) (lf 17475181236248) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 63283913) (lf 8880228779724844) (lf 63283913) (lf 63283913)) (node (lf 32408720081) (lf 8388193296097294) (lf 32408720081) (lf 32408720081))) (node (node (lf 6050564613) (lf 27431573532) (lf 6050564613) (lf 6050564613)) (node (lf 8809174868251802) (lf 17475986537500) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 113365) (lf 8950873744513078) (lf 113365) (lf 113365)) (node (lf 66451187) (lf 8599302482993188) (lf 66451187) (lf 66451187)))) (node (node (node (lf 4758337233296296964) (lf 211229) (lf 6909217270168624) (lf 4758337233296296964)) (node (lf 49633957) (lf 19337852944) (lf 49633957) (lf 49633957)) (node (lf 28642218693) (lf 11978407432222) (lf 28642218693) (lf 28642218693)) (node (lf 63296229) (lf 16246162642992) (lf 63296229) (lf 63296229))) (node (node (lf 74257) (lf 215375) (lf 8177093504442430) (lf 74257)) (node (lf 29647405) (lf 8457050480735248) (lf 29647405) (lf 29647405)) (node (lf 31864494789) (lf 17341499861032) (lf 31864494789) (lf 31864494789)) (node (lf 34288819887) (lf 9019312169836552) (lf 34288819887) (lf 34288819887))) (node (node (lf 6414433838244998) (lf 19344930832) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8470160935) (lf 7190001832978456) (lf 8470160935) (lf 8470160935)) (node (lf 32941386389) (lf 7471892081439790) (lf 32941386389) (lf 32941386389)) (node (lf 64874163) (lf 8175713477752852) (lf 64874163) (lf 64874163))) (node (node (lf 5298136284355380230) (lf 13425303909406) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 32799261) (lf 12804923349020) (lf 32799261) (lf 32799261)) (node (lf 54885) (lf 8458842824288314) (lf 54885) (lf 54885)) (node (lf 6849983639570143292) (lf 6626778876502054) (lf 6849983639570143292) (lf 6849983639570143292))))) (node (node (node (node (lf 99975) (lf 6886012574028577854) (lf 9021515219640358) (lf 99975)) (node (lf 14103628297) (lf 14182432414774) (lf 14103628297) (lf 14103628297)) (node (lf 33324591) (lf 13768073439260) (lf 33324591) (lf 33324591)) (node (lf 117349) (lf 8881057976854606) (lf 117349) (lf 117349))) (node (node (lf 104075) (lf 210223) (lf 9023165829271600) (lf 104075)) (node (lf 8468057615) (lf 7469963909544976) (lf 8468057615) (lf 8468057615)) (node (lf 14114132549) (lf 8948808938970142) (lf 14114132549) (lf 14114132549)) (node (lf 16806894157) (lf 16246171031632) (lf 16806894157) (lf 16806894157))) (node (node (lf 28097979017) (lf 209251) (lf 8390126299830352) (lf 28097979017)) (node (lf 5514450355327091730) (lf 20411594776) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 27836386959) (lf 17349552955432) (lf 27836386959) (lf 27836386959)) (node (lf 15195755057) (lf 8388192490790920) (lf 15195755057) (lf 15195755057))) (node (node (lf 12803069781130) (lf 13423423281176) (lf 12803069781130) (lf 12803069781130)) (node (lf 92825) (lf 8950594840072216) (lf 92825) (lf 92825)) (node (lf 33072712854) (lf 8949636525487156) (lf 33072712854) (lf 33072712854)) (node (lf 34021427925) (lf 8385584908751908) (lf 34021427925) (lf 34021427925)))) (node (node (node (lf 43324037) (lf 67501821) (lf 9019316733239338) (lf 43324037)) (node (lf 8245948290520738) (lf 17482170301516) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34275684015) (lf 14043757704220) (lf 34275684015) (lf 34275684015)) (node (lf 64342725) (lf 14522665423892) (lf 64342725) (lf 64342725))) (node (node (lf 27425579140) (lf 212283) (lf 6909218880781372) (lf 27425579140)) (node (lf 32124526223) (lf 7048713514014736) (lf 32124526223) (lf 32124526223)) (node (lf 31327621829) (lf 8880226900676638) (lf 31327621829) (lf 31327621829)) (node (lf 32408717997) (lf 6696318960945160) (lf 32408717997) (lf 32408717997))) (node (node (lf 11422415381) (lf 216433) (lf 11422415381) (lf 11422415381)) (node (lf 92725) (lf 6414433812757528) (lf 92725) (lf 92725)) (node (lf 15187876369) (lf 8949223134881836) (lf 15187876369) (lf 15187876369)) (node (lf 6633810031208865840) (lf 8315625528123406) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 14873) (lf 26213891100) (lf 14873) (lf 14873)) (node (lf 25684698795) (lf 21216902172) (lf 25684698795) (lf 25684698795)) (node (lf 108187) (lf 7260786921075766) (lf 108187) (lf 108187)) (node (lf 131831) (lf 8175715625236516) (lf 131831) (lf 131831)))) (node (node (node (lf 43851399) (lf 220075) (lf 8390121199556650) (lf 43851399)) (node (lf 46488235) (lf 6132545443344400) (lf 46488235) (lf 46488235)) (node (lf 22007428708400) (lf 17482160576540) (lf 22007428708400) (lf 22007428708400)) (node (lf 60657319) (lf 14525087119402) (lf 60657319) (lf 60657319))) (node (node (lf 27824824975) (lf 209221) (lf 8319479992864828) (lf 27824824975)) (node (lf 90673) (lf 7471475738044432) (lf 90673) (lf 90673)) (node (lf 8247326714725514) (lf 11980286482472) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074804303) (lf 6626362533106696) (lf 17074804303) (lf 17074804303))) (node (node (lf 14430743) (lf 219517) (lf 14430743) (lf 14430743)) (node (lf 47539861) (lf 7048714587756568) (lf 47539861) (lf 47539861)) (node (lf 43603) (lf 8880641096588332) (lf 43603) (lf 43603)) (node (lf 32408707761) (lf 8174064210298900) (lf 32408707761) (lf 32408707761))) (node (node (lf 5263725831013024772) (lf 28505319452) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 16021021) (lf 24441802780) (lf 16021021) (lf 16021021)) (node (lf 66435797) (lf 8951011183467574) (lf 66435797) (lf 66435797)) (node (lf 66975467) (lf 8600951750447140) (lf 66975467) (lf 66975467)))) (node (node (node (lf 27015844487) (lf 202021) (lf 8598067143015472) (lf 27015844487)) (node (lf 89647) (lf 12526286288912) (lf 89647) (lf 89647)) (node (lf 7473132551373956) (lf 14177439076382) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120427) (lf 14525089216562) (lf 120427) (lf 120427))) (node (node (lf 12853775) (lf 211285) (lf 8319480261300286) (lf 12853775)) (node (lf 15179469329) (lf 8880225021628432) (lf 15179469329) (lf 15179469329)) (node (lf 31867640517) (lf 16517131430952) (lf 31867640517) (lf 31867640517)) (node (lf 34288291535) (lf 9019449608791048) (lf 34288291535) (lf 34288291535))) (node (node (lf 9857674860046344) (lf 12528860032016) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10915272581729302) (lf 7260508016634904) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 16797136168084) (lf 7473129032030254) (lf 16797136168084) (lf 16797136168084)) (node (lf 16807945813) (lf 9020688169994260) (lf 16807945813) (lf 16807945813))) (node (node (lf 5299825684776764422) (lf 16518888349726) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 34006726325) (lf 14591636559900) (lf 34006726325) (lf 34006726325)) (node (lf 54851) (lf 8953348182564922) (lf 54851) (lf 54851)) (node (lf 34560407277) (lf 8315628749348902) (lf 34560407277) (lf 34560407277)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4289d820e2806a0ed910249a92923168bf61158bfa3c24bf74289d82316838a00483f62fd8c963c49e362b58c6278b808e8dc638b4289d823169dda12a838a78e8fe6341a29e8fb8456396812a791a3fa75963674289d820e29dda78284aa01a83b643f929a4958c5a8d98d1e346a38a8fb636778290a2760838a77684aa01a83b643f929a4958c5a04e848612284d278e8fe68fb85928d963ef78e9e3e8a38d533408d518f8d0a2760838a77684aa76a87468faa36277063d3449910e0e990a2760838a1baa3d21c083ee2fc8c9a789801202a9e3e759a3e21159dc23478596050848a1dca3dd8f8c3a64289d8212384aa1249e0a770813a1dc859611e484b76a9dda0e990a2760884a19aa3ee4289d821d1838a8f8a3eb449910e114844e2fc80120fd63631dfa365677c7464289d820e2a3268f8484b4499daa77683a64289d820e280420098052091825e096825675a806a677a3ea19b8c0e3098ee23bb8eea7908c5a1a983c243f91024a6926a49592928fc884a121a36278284ce78ea3fe3c48fd220363ff4289d823169c6a2b48ad678b8906242896a2709e363958d558d8d0a276086a631684d278e8fe68d88d598fdde2e27f8909212d0a2760806a0e286a631683c2440926a4a490e2449910e7769dc28e584521158c96326801204a9e3678f83ee759884a8fd9e0a13ea3723c487d60a163f74289d8201a838a1a98c5a0f090fe4a6925613d9e3a8fda29e2078fda7899e468fec5a64a563f739699173e49e45212da4a1699e26212835e64563f34289d8212384921219dc18fad0a2760a3ea8fbc4aa124a2f18fac7464289d820e284528f859df4289d82449910e76a9dda0e28bf20fc83f600480aa75999de1d199e28f8ddc21dfa3d71dca3de78959e30e2849211359df33f90a2760825675a825a097804277683a619b8eea79086a68f59e3a67799e28f89dc23429e3e1699e26212835e63c63d733f8d068f5a3e71229dc18f8c58e1219e26133a3df2269e098f6ce2236563d73418d02770859678f63d34289d820e286ea1c19daa10783f18f3cc5a313a33e79063cb1b0870a09686718f1cc4e8cf63c3109a33d8efceee2cf63bb3a18cf98edcf8e79063a78e99e2d8ecc0ca10563af1c1839e3ba8f7619c803609684168eaccbe2cf63a74289d821a3869275a9e428e8c0966be639f19f839e4289d82782a26a1a0869e77d9e421c18eea8a0639b0ce833601563970e4910e44983f600484558e4d12e42b81e58e3cd0a78f638b3f99e398e1c58602f848230684198e0ceea790637f0e384fe0fc83f61bb80aa789858e759637b3248e3e33463773488b8d400d016400a2898dccad22b59e2e8dbc8c68daca0624248eb2308c562b588e927fc9fe2788b8d8d9c89a78951574a891554a5d04e22350b73c4828642d92958d8cf12270a36140bc59e789501f4078b6e40b50a313b9e0a42888b277663632b48ad62429e2d8d7c8c6242635b0328b3d8d5cc9e33e51b746da35349a929113bc6c60e6808a13b83cd8d3c0be104634b320839a1b583d18d1cf8a79163434a8910d8cdc39a123a3358cfcf8e78d633b0e6809a32183d98cdc08a0f363330e68c8202283d98bbe2ee44350af42b91158cbc8ca0308a428caccb224c62f38bc9dc18c9cd061146323365a31f3448d162e3631b44392a2452630f1dca30d8c5d14a18150a313690a18bad2a644a463f092863d150d012366453f1499dc213f854214fa2e98c4c8c60268c86240630f346848542dd0b6439630b4a891254a2d1124a99159428c08a8c19e2e0e683ce0f5867e1b486ba1b586c63028c3e31e9d6a77d9e427829e3a0928ad60e58ee63f98f124a290a2455864a1d187521d29dc2789855e11f63070e6809a32183d58c0c08a05a62ff4a690fd8becc5201a83c58bdcd2605384858bcc77278262ef428924233462eb7599e3e050a2e734784818b8cbae2f64da33688c0a36a41e70e480aa14a83f5078c1e200c81e589add82782869a75a5eef7bba26a8958e2a8995eef89aa25d7afdeee7af86a27df5eef1a786a67bb62770298c960fd5e33230807223a88e278c893e2b59d6978cde4224f9e3189ae26a3938e2689d626b89a8e3689c62df76a9dda1409dc18b6cab22f662d73b286218b4c60217596e18b3cac22cf5d8710b841e76162cb4278bdd8b1c58a8b0496b25a8b3d8b0cd1e38462bf34884818aec7aa8adcfca3f18c396f6c32e01543fb32583f96bec8c62bc8c7e2424ce34ac9201337cce22fa8cdd47dc9a627250bf42f91f56badafa6ba88866f65afb21b88766be62b36fd88866bb62af2478a518aac91e2a38a498a9cfc241762a32a88e1b2ec8bd5385cd1e12247c73868c1a385479f0c687c61d6479b1e78b8a1e6629f3418d51362cc923428dcd35acd6a3628c39363cd6e3638c398a6c3320d76297207862e1be629338e8e2e86f628f78f9e3a38c9dd98a2c13604f8b8d8a1c39214d874e1146283095867189fc38a0ef627b021816d) (ReplayFast.packedGroup 6 0x7609c6a12784b67709e3a1e5866705e828727a8a0a2e342474289d820959d6a01a84ba1998656097824601480261d1838a71aa2f6782a26a8c39e3a0d0a36a7908c724398fd23ed87f6463929a43f90de0f182863178ad28fd50e74289d8201a838a3d18f8e2b49e360a18c4e43983c648a91058dad0a2760806a0e28c5a0f1910249a90e20a0a3630bc87418c3c256428a2f689a9e0a75a84ba1d19d820e2a2fa43f929a463a30e7908fe60d087f58c3c256428a2f689a9d820e29d6a8be90fe4a6925678290a27608c5212e8f8e3e29e367918e4e3f8a29e2289dc21df9e258bdd0a2760825675a806a12e865600d874611d83a60e29c6a2fd87721d89dc2789853e20186a6790929278ea32644b929a43f83be3e39e368eb99e31099da94a4c4e6354d01220548074289d820e283c643d92a2449a326114844e78e8d0a04a84e678f9d6615f9a4914fc4fe14985131029da912ec4760e990a2760838a14f8d52678866e19a8c0e30c8ee23ba80260959e4275a8c5a01a86a60f190fe440929a49a92564a48512782880620384ba1398fd27709e3a3c48d062b48ad6356a30e78b451311d90a2760853e0e999e219b8eea790866a0959d6a1a98d5214459e314f847667884e220159e31c099df789889e7824d5314f84760e990a2760848e1949dc21278d51194c48e1948d532019e09194d0a276084b6194453f11d83a64289d821ad9e0a14f849e12d9dc2194de3a04e8d1a677453f4289d821b09e4231686be75a806a1ad9e0a19f84760e9838a0f190f64a8910e44999e2194867a1ba87021c19e2676a8d5277084be04e99de11e853e347856278f9d66326929702a83fd354c5261d384521138bf200483fd194d0a2760838a316867e01a83c6440926a43883a6091825e1948d520d08285354c052009804271a8ad22b59e2e4a59dc20d08d514a5c4be677a2f63028d222428a022e34d532b59e2e4289d820e28c5a01a83c643f929a46392568d88c6a31d9e3678e8fe68a787f63548e4e1d39e3e7919e2615e92958d8cad678b8ad201480264289d82316890a8dc89c278e8fe63418d598c3c9c224259e31b09e4219f86be75a86b6782851211d59df12f8485354ce2635445133b88c2630390a2760838a316806a0f1910249a92923c28f0e3f48fde3f98ad67919e3a78b8eba2818d9511dc3a64289d8271a9dda144841e10e9daa78d870632a841600d80ca03184768ef867925ac8c22b588e511dddda4289d82144841e76a87060e9843a78d8caa10580be75980c6032803e00d840e13f838a71a87468ef867219f86be1ad86c275a9e0a790806a316867612a9dc20f1847643d8c3a4a88c6244999de78e46770e2849204a844e44b929a43f83c5144ddda0e985121c186761d1a30e770896a10590a27608c1e32d8caa78f9e3631399e125adc6a03280c68ef89698c3ddda14486768c385828f5630f1c183a68c3896a10259e30e990a2760838a124850e342845244b929a43f83ba0ef867e01aa28275a496b1d187060e990a2760803602f867275986b6782896a43d92a2449a362770850a04a99e18c3c7060e99c6a3078eee106a2df032902f0318b3d19dc5121c183a619d902e307840d40bc3a61c1867a00d84092bcc3a63068c26106889b00d867919dddda144870619d83a6226a30e00d80be19a9d661ad9e0a25a90f64a891262bca2de770489b776851240b870619d83a64289d820e28c1a3078caa8fc866e78da2de19f86b63139dc20ee9e0a22690f678992a216691267598af304a8af18c3c5121c183a61056287342a2858b7ddda144902e1c18582789a3de0e986b619b8c26132848540bc70619d83a600c8042049866a19e86b63079e0a106896a43d92a24498af204e9dc12bcd0a276084aa0e284566788d0a1d3902e78f46770e984fe19d884b00c80421068c1e19e467713f83a619d841a00d80be19e9d66309850a8f9467713f8c1a32d848a78f850e770451377683a676a867613f85168b7851a1449d6678f9e260508d1e1df848919dddaa77683a64289d820e29c6a21292a243d896a78286b62bc8bf60ef805a000800601c806a78b9d6a23182560a882b20c18aea19d8c0e3bc8eee8a28b3e015892603089022798b8e1dd833e19a87020d9467709583a64289d820e2a28219d86ea1d187720fb9dc2444a2ea1134bf7428a3ce7604af30e990a2760848e12484ae7709e3a04ea30d25ac3a64289d820e287b212a8bf679086c23ba896a78e8c520ee83be89a805a01ca2820959e2e2bc873a0ab496b0e98eea8f286c24289d820e29c6a31ca3660ed83be89a8c5e313a28278b9e361c388c60258af225a89058d9cc724289d82016807201a9e2e75a88c62bca3692fdc38a316869e0ee484b76a9dda0e990a2760838a44391268f4884a19f86be1ad86c275a9e0a790806a12a83b643f929a495a3e28d99dc28fa874e789a38a2fd8fde791a3fa78f8c9a342a3958fed04e22385a63e49d6678d8c960794bf7)) (q (ReplayFast.packedGroup 6 0x3428c9a8e4845d1dac766782853e1db876a1d184ce77084fe0919df64289d820e2833a8fa868e1a492a275a9e4243d87828d983bd1d9c4ce770824677d90a27608682127833914fc24677d90a276087660ce867e1a49e42404880d0cec4ce77090a276083b60ce90f675992a2169853e78f47671339dc20919df64289d820e2848e1249dda15d857a7599e3e3428c9a079910e44492a24a990f648c87661fd9e423168ee60f0800f0038c011fdd01220447670919df64289d8219f8692202901279044cf0919df64289d820e8855e1649dda78f8c9a8df910e4a8925243d84ce12a84ae7829e3a1d987f5133de3e0919df64289d820e283b619f86921a09e4278287660ee9e3a8a38c523408d560ef89c201ca3a50eec4ce40488090edd0a2760838a0ed83ba016807201a8c523169e2e75a9e3a7908a066be47f7346813a13484851e0d0a27609c6a1e0414b0528b8d05fc57a8e3817d1e4c3a6212417f4289d820e284fe15d845604a9d6505dc176008817d1e1c4fe156845a77047833178c5278b9e3a02589fe6be472f0e98eee1cb889a105453f342853d1dede3e7598777342853a04a84551dcc56e32aa34d0cec0aa14a838a1dc83f62fa8bf20ee833a19747730e2910e44492a24a990f644a83ba2fb865f04a852a115453f14b8c9a8e545272eb8afd144c0ca10444bb1cb8b3d116d0a2760849e0e2a2861139e3e04a857e7594247091870211699dd11dcbf20ff445b091870676a870278984ba197864e1d184764289d820e29c6a2fd87721de87767708526116851278e8d068c9912e44e929a46490fe49684e214f8782021881605e82b22efa2891e0d0a2760838a75a806a8be86a60efa3c2790453f13889c23568fd2205451371a84e6144828609745134289d8275a929201a9e421a98805116c2461c09e2612e8772770864e4289d8212384a278e881640388ae791425f021817a4008815091c4ba4289d820979e3a09184b6128a2f1091c25e78e90a276082461e59e4231684ba1d184760e2853e13884be7829dc227a8fe634185120f190f643f92a24a69126495918e1168d5a1fd812604a89c2759821e05b80860d09d69144c25e78e847614f84be7708d06091879679084e27828fe627a90a27608c5a12e87460e9838a001806a1169d6a44b86be8a0929a3b8851114fc25e78e82461e59e4212e83a64289d8271a853e016807201a9e2e75a88c61afa2823038ef21e09e0a27a8fe669e902a2f08bbe24247831af877620582b22ef8b8e8a2878514fc2461e59e420e990a27609c6a1e0853e19f89ea1a986727829d6a3bc80860ac88162ef8b8e8a28af61e1c9e605e453f4289d8209187967908c5a12e838a0f1853e77087721df99dd14fd0fe4a6925643d92a2449825e78e90a276082461e59e4231684ba1d184760e9838a341a32611684fe14f812a7899d661d8821e782861e3f98e228a747830979e3a4289d8209187967908c5a12e87460e9838a1dd87921e09e0a7709e2627a8d0614f83c6114833b8c290f5097d0a276082461e59e4231684ba1d184760e9838a1e1825e0ce87761e483321e09e0a7709e2627a849e14f8c3e0f190f64a891268a1844e78f812a75984ea087857e05a801e0754c3f4289d82016807278b8a0613a81791e5c3a61b08eea19c453f14c852614f9d6602f9da91e1c24612e84760e990a2760838a3448ef21de87963ed878619c9e0a7709e2619f86be1b0849e75a9e4201a8c5a0f190f644192a248a912646ea28678f8e9213a90a27609e423168d9a3688c7631889c278b9e3278d425f71a82860974b0748a91b9097c47613a825d27ac3a64289d8219f869e8e08671144d28e3c2425f0e9825e346851204e8481144c4ba1dc9e0a346877e09184760e990a2760838a13f855a159856276a9e3e7598c9a02a85123678c0e30f8c76318867278b9e3619f807210983c20fd86678d090f5144de263ae88a2791425f09184ba11d83a64289d8271a9dc2199801e008825e1279e0a1ad8762023808619c9e2678b9d6a3038c263ba853e3698d9e79090161a98ad605d8b061849ad5097c666016801e77084ba1d184760e989ea1e9851209790f64a8912618690a2760838a13f857a8e38451097c2460e990a2760838a0979e363188d9e30986723e3867e7908c5a0f1505715a8619144d0a2760838a3ac8e9278d9e3e0978d0a43d92a2449845213f852e14449eb09184ba11d83a64289d821ad876219c9e263038c1e3098eee1058da63679daa4038eb23a49e464159e3678f903610999d9199c2460e99c6a05e86661ad86723038c264008da5199c17a0499dc212e874611d83a64289d820e29e0a12786663688eb23a49e3678f8c4e3428c92116912e4a690fe48d825e003806a3009d6a3b886be8a0425f4289d82313838a0974667782817a71aa28a40288b6791425f0f183be8e799e1091c4ba4289d8271a8042009825e091848e27a9e0a1dc877a77084a21999e3927ac48e12e90a2) (ReplayFast.packedGroup 6 0x2f797b23d58b6e4148b722d98be650389e663a837e0e096a255382ce2ac8a9a0d68b3e06ca329311cfa21f08ff130fd0522ffcdda3788c392fdc2e60d749ff0df96a127ac32e06a8359279c3725ec490b46b9175113c7e211348af4b292c5226c7ee113484b2f28f4e20d903d201cbca3d3885e40f47f73d38836150478724789991e0d2b24ab477b4ad86de2b8476b4818ff24a792b51d9d2021bbd2b247146df4a79205194c8660b9a299190c45a67545432f28f9e41c844e40f853f4ab85134ac92cd13dcc9e41444cf3d58ce630e8fbe3769051130cf163c98c3911dd2b243c445b2ed90962f744534b29195113d0720ffcf9e3fc43fb0b3a2990efc0720ef43f326ea2a90eec13a162a2e50edc0ea0ecd10e4a890c10ebcd1e383425f3f082473db905905fcc4633441270e78cbe8ec405b0e7805a1c88b3e32f8511016c39e10380173d6a3a9003c08605e400b04e8169001c00a77680062299e25002c00678984fe0919df64289d820e2805a79086923168ee600387461d5874a7709e0a0e8856215685667599daa78f80aa1bb8c9a0ff910e44492a24a990f64568646002824a0f19d6a1b28651003c24677d805a7908ee64289d82316869213f838a71a8126770800e76a839e15c856e05f9e3e759812a117912e4a6915e48d864219286ea0058c023238c921059e3603280c63e08b3d003c126770824677d805a7908ee64289d821a4800678984fe0e286ee190916249a911a44c825e759857e78f8d0a326800d097c12a02a847611741270919df60169e423b990a276086920019e2613f838a158855a1599d6676a9e3e1bb80aa32686424a283fd016d0a276081268f18059049c00678984fe0919df64289d820e28cfe2fc817e76a86ee0499e3e159857e0979dc27599e3a1d580aa04a8c723a483fe44492a644a844e116848e1509e09049c24677d8006789817e76a86ee2fc8bfe33f84fe4289d820e28d0a3409dc278e83a215884c28d99d6602a83fe44492a642983ae1d1874a1219e0a049801a0929d6a1b783b90ebc4fe4289d820e2817e76a8bf20919df60019e261bb8d0a770856275980aa0ff91124a9915a3409e3a1308bfa190867e1a08d52782417f15685728e39dc1016c05a05f9e3e15c876676a417f324a33d016c05a78e825e05f9e3d097c00678984fe0919df64289d820e2856615c857e7709daa75983ae1bb80aa44b90ae0ff417f0169e3a0019e2613f824677d90a2760838a09792a644a83ae77085621569d6676a80aa1bb83fe445929a499817d0ebc38a1d584a28c9425f0169e3a0019e2613f926205fcf8a791903638a8dc9016c00678984fe0919df64289d820e2a36631c8f8e78d805a78284e6404817e77087560979daa15c856e78f9d6604a845e44a92a6498a3460ced03638d8dc9097c006789824677d8c723e39e368d9805a78284e6404817e770875613f90a2760838a1bb84260fc910e44492a24a990f644a83c2117868e049812a75a9d66021821e05a417f0019e2613f824677d90a2760838a158855a1598d1a7599daa78f8d9a02a86ee1098e223ae83fa791911640d929a4998dc9016c006789824677d90a2760838a1a0805a1279dc2158855a7599daa02a86ee10983fa19983c1016c24677d90a276086820019e261d284fe0e283c643d92a2443912611487867709daa15886ee4a59d65003c3fe004845d001c4fe4289d820e2800605f9dc2003848e12484a212783b27769e3a782856a15d857a76a9d6678f842604a8d0a3269e363ac805a117912e4a692363e3824677d90a2760838a790825e3b98c01016d0a2760817e770800e1289e3a1249dda001856a76a842678d8eb215e9e3e3268d0a15d9d6604a80aa1279e0a0ec83ae12384fe0919df60e287460169e423b9825e300923e464912242e83fe18d8019097cc6271a88c278b8a060238daa400817905fc0064289d821578582776841e76a400f00190a2760838a003929a44b817e776841e76a859e1668779003c0060919df64289d8243f92362fd825e15a857a76a9e3e1098d0a3269e368ed838a1a48ee600383c5097cbf645790fe00190a2760838a776841e10e9daa78d859e1669e3e759877644e9192496825e78ea3ee8ed8fda645425f0919df64289d820e29c6a3e39e421a48ee60f1800a01c806a1929e2e75a87522819e0a1b284f6097405b40484e61b38809001c24677d90a2760838a0019daa15a8582167859a7769dc278f9d661248d0a1dd912e44e929a46490fe49683b61a49e428f1824677d90a276083b61a49e421a39d6a0e283be01680728d99e2e78ea28e6be89c2355400713f824677d90a2760838a1339dc214f9e3a3148d06128833a1a49e421da862e1e0929a44b845600180120ef86660fb47830e290fe44583be00083ed1dad0a276084a2314838a8c9a3ea44b92a24a690f644583be00083f61d9cc968cf453f1d99e0a1339dc213f90a2760838a14f87461da8492776857615e9d6678f812a))) (q (q (ReplayFast.packedGroup 6 0x2bd89c68c9d1de482630f289913241047672e588d61d98af58beca1a39ba2f742f92858bcc2da015503f3e7903d8b9c35a0cc888d8b1cd3e39e62bf31f89018a7c912289628f36e8a2589dc9a62875d87313a27d645c2da09852cb32d84194acc18228750b342c8c014a9cc6a24052a33898a194a7c13a05e529b2698a190a7ce023a4829e240528f02589014a0cdb6216904549bcdb2286526b01e80822be525f02e8b3d23dc8f6380524f3df8b3d48ecbae2f542df0b7805548cca6234f922f2718a1a47991d123ccac223c4677142867548acf4e4a344cf42184cd0cecc920ce522717899150efcc5e0ef489b2ea8899488c3a28e1465f0e3865d18fc42a76143970e5863d46bc43289d43ef0e383ed191c396191464b0e586490fdc38e0fd44570e48455117c39211748e323088e1239c8c223943c70e283c5287cbc62874ae32af8ae12b6cabe2b64ae72af8ae540fcbca40f50432f2904140ecbca40e504b2f2904928acbc628a4a272f18a25286cbc62864a232f18a210f0c38a0f0518b46b91892d8d22e2d8470b48b8709473d22e473401b4a68019431d29a43152174a9921546cd2a646c50fb4a990f9477d2824774b234a78b213bad2b23ba51d74ac91d5459d2b245950ab4b290a945ed2ca45e513f4b2913d464d19249b521f464924d46fd19246f50db48a90d9432d22a43250e349a90e1486d2a24974c0348e8c01485d2323004b634898b6142ad21e2d84eeb4888b612c8d2162c8470b4868b21006d0aa00646c31b08eea096870a19c48ef2ee88ed8a1c2ce0d750472f29045449d09a4494dcb0e98dc91cbccba1cb48eb01b88e91ddc3921dd62830e7a34d0eec3a20ee626b32da2c5760c3a28af4e170e88e150f7c39a0f743db0e683d923ec8c623e490723189053bdcaca3bd42632b382610f4c39a0f443d70e683d50f3c39a0f344170e78415106c39e106447b0e88479104c39e104440f0e7840d102c39e1024afb2b08af926fc8ce26f48ff23188fd496c13689e4903231890124cc8ca24c448b0e8848911fc3a211f44870e88485120c3a212050a34289d8119ec3a619e46730e9867119ac3a619a466f0e9866d3d8c8664964f273d88f251dcc39e1dc5e470b9887a0da5e432478a922665e3f33d8f9578ec1ba78cc33221b836178bc0760434f6b220810513dcf6a13d5df72478b3d49ec97a2cf477b3c18779481d09e76a51e339f91cb49e91c92b7cb422af8baa34f88d64788ade476d2064a791da27651e32ea83423fd89da1fcd2be48b91e11decabe2ea87f21de5dc348392bd1bbc91247d89561bb91d576ccc6e33e477b3fc827e1de47671d9895176acaae2f941ab06a81b20155d8f2ec8aa22f65d6b1b28741759c37e5b25c6b0f99fed6bec45222f54bb3ec8fae30e4d774a791c9357cd7635752c70e0837e52e51272ed9125357cd5e30e49ff4b185ca27f5ad72ed909a2f7517f3e98bca2138f4e40f4513144917d677cfa6213879d676c73a22342472208245675d1e64704af72af8add23ccaf623b88f236759d349c8e7d673c912257527b4a79279672c8d625450b3006922a42c59c7042824204c817a02380862648b360c459c3070a2a9483d22e48359bf7939d8e1099db1479d2ca47947ff3ed87fe3cb9021645c5fa17d958163ac07605a528f216928d5ecc8ae49c56a33e58f2613350eb2b090e9553cb122c386fd23bcac223b527f4a0927d503cf5a3398f954abcb3e3e58cf624c52973d590594a4c8760fe50eb3ca90e9451d1ae451528f0f986fd4a2c556499d2d6450d2824504aff2b08afd498c78246642930a78292015525b0b992570cc8369494cbbe40a523f26c8b8d48dc7061b952131f28ff1480cb6e2dc87a1097c86a09751f328e81e1041cb722fd40fb04180fa01551c70c786fa45bc75a45b91bb4ac917d46acabe2358ad9463cf9e201517701d817145ad2ca45a4dfb37e916145cd2ca4848b21458cf623da8c39457caae2f5515b46b91a944cd2d644ad28247c51272ad8be11e7c62e1e7511b21da299445d082443cbb62f74aff0a68afd43fca9e29450f32ec8aa62f550eb2ef8afd439d2ca4b18849149cac214950df2ec8aaa2f650bb1a79f6d429c6fa405d29e45c4d034a790e9279cf5a3d48c39190c64227998e927fd2ca429464334099da11699d63e7901642799d241a97b21fb864227f445311492c5190cd02676873a19099c6672883621283fa21b92c666f92ca17690a746588bd190cd02676882a3e98bca1cf873a67099c618b8f4e1e7917e4ac92ce40f907219050175ec89fe34099da1cf873a67099c61f7845a2f799d62e48bae1fd8f0667350033ef8fba30e4f272b28fba3bd4f0b3188cf92c0cac22c04ee33f088764194eb32b08bba2bf4e932b08afd23bc8ee2bd4e032b08af5372c25619a41232218dee418411f047801e0484dab2ed9021133ccee1334d5b3278c628ee4d5737e8e0230e4d533c78f3630e4c3f4218f563c58f263ea8c3d340d08a) (ReplayFast.packedGroup 6 0x2e29025793cdc65095daf36e8db250b5d6f793a0461089fb918fdd6e7fe863e7c7843676b66033dd8b3d97fe4f28f9478b1e28b8d97ee53613e5ffb75b9dde7d484227fe646f23188ca91b65f72b188ca3d782d62cf65f30bb8b3d472ca6a67391ca3a052a3421a3e51d9e54a3658d12414426f2448ba62d288d609b8af61d991fe47992a18b1ca7e8b165ef2eb8af997ad0722124ffb21ca39d3fbc5f29794b533fb8b523fe65e73508e79954c142347a551978c03205a636f0238c768db65df0e983a21ea65db3bd8c398c6c37659551af02aa3190e3c38e46b645308ca451975c23605a4cd39318cd1974c45241165cf00a817994ac08a94a65cb31b83d702283d5971c73e58e65c31c4a5bf32a840d192cee619265bb01f83d596dc0ea4329105367cc1a367657b0dd9781101c46a119840695e841516ac5aa32d8e0996cc98a0454407308840601565af32a841596ac41616c65a702d80ae16c65a332aa59f02d8415341cd06115659b36c9b0d965ccb6103659302f8409362ca16362658f02d8411962c0b6102467701a8675961c0b6960ccaa104657f210883620a994d95ec03e30e6577029a21195cccb6104656f2528cd595ace3e959cc92335656307b816d151c0aa151a211957cc92334621332683f50adc12a0ad60ff388a549829cd7230e4b1f04c81d91bdc142385453702b81d9147ccb68a04507141a0fe81e85368534507141a212143a0a5141c506147a0c11bcc6f62c786f10c0c302878655b05085861206557018a27d0adcd0a14386060ad8455954c596120631b14586068c683f5953cdc641064ff01d821a93f654b3438d95951cbbe3ca8e01950c98631a808224151db2d091d994fcc6231c8f95214cfa6214653b36c926e3d3a3c194dc13a12265170208c6a2618901766cc7631f901d75bdd9a10e842e1109d6d766e51610f842676665179459d7581bc02605b600f803a0927df8492836600f803849612a9f35803df52127a06d77ecd1e9155d9f77e843e1099d9d77ee00e1089df994cc30e0aa652f00780360a95f97109842e7d05f730f986417d1df4694b9f9612c9f7194bc4aa12ba1857d1df4683d84b6833652b31e83d5949c42610b9f45948ca862f543d332083d1947c02a05a651b347847d945c4327c3651301082b1943e28a9348169942c0860ac65072eb8bdd940c08e93fc13205b64fb04e816d93dc0920268af993ccc2230a8e1193bcc0a38464eb2d78a19939d2d644a926d938ce023a480960a864df2db8b721e964db2e18369935c85a8cf64d3021808e2be633f3718912269a33e41241ab92e81aa6f6e4ba0d983620b89bd9458d16241841af06b81b601543df02283dd933c1320774dfb4168dfa41764cb335a4c74879109930cb8228364bf0cc836192ec32a0b6835d92dcf4e1be64b31a286f97b6deda23859170ca991592bccd603a99df4329249144d9de144917d92ac32a2e364a701d816d928c9a6288649f36090258cac4621e64ef33bc86718bcc2e28bc526f29d89a6244926d4a8ca7626992a28ca4be32ec8be12b7ca762b7649b7108dba6c564972ac8be52f8caaa2f864933e88d3e3fd51db2e588d6476648f2d892bd922cd4e3fd648712484ae12aa095128c49e128a0dd878c24e0bb617b36084f97f5c1c20904ca72e589a61d98e4e8ca497325c8b3d328cca63288b3d42edfd685e90ba85a617b1a286927e35fd77f5a17a87843df31e84f20f764832358af591fddc20ff647b2a58be185ec68285e647711887a591cc47230e490b24292dd429d17e21382be18b8f4e42992d10ade2ea45342ab0ad80260aa646f33d898d91acdb641152230509221919cf9e1de64633af8bd5917ca9637c8ed9916cb6a2f5645704e8481914c0b678b644f020a35d912c8ce2e3644737ba2a5910cf06484643f3279001214c8528e2643b3438c39484cfa24844c033008b0623864370f19edb46f910937fe11a2b59ed937dcdfe37d8c3990ccc76240642f09f8765072c0560cb81ca0d6642b0608359909cdb23e788ae8f49042060881a0d9642324c8b3d907cdba39e51db4768ad9906cb9647da3262b664173e890a9463c2c2463a4133d38b224b4640f31f88f9462c75a46292c1902c13205a64072478a458eacd3e8ea89c5900c5968b063ff3d48ef58fecb3a0c463f702388fd8fcc08e31f89058fbc9124a641cf07181ce01563eb41f8faa8f9cf5641446631988ef58f8cf4e40f63df0608a25886c8d688663d7321a35d8f4c8ae4798f9e36c903a2c68a258f3c91e07663cb220835d8f1c8d227263c344a92d641163bf02389018eecbca0af8f4e1c292da40e63b7286913240e63b304c81718ebc9d28eacb5e3fa411302b81118e9c8768e7cfc241663974b482be2c8638f2b488d68d9a2258e2cdb6410638702181698e0cb5e40e637f3388ad98dcc0420a8636b2448a1d485ccd248592458d9c08223f42eb4278be50b7c2ea0b7634f4278bd58d1d0962f5633f44c8a198cac8d6)) (q (ReplayFast.packedGroup 6 0xb39a5240c87e241c867e3f4880a676a29999ed09e99e629b2708fd2863909e6998da234fa185694c81a20aa29a694667b9419daa6989a562d08779995c3725f8661b2c38541985ce223f4908a2f78bb26968da25f88d3e41e87ee87583720df881264492925ac4f6f4008f6d95fccf233a900123dcf3223d6483298a679811e61a95f4f6741ea045198cf6619849e3278a6d5349cb429204af3086a655276c32a985479334989d91c9c726160877e1e48af212252af50392ad101c39e101650f2b0a50d329ca6a329642741ba4258e3c9368e3633f297a33d935cf4e935642f2d0a42d463cbca46346ef29786ed09bca6209b60472e8a045a05ccea3e5681326d8d2977acfe677a61f787da1f2389a1eda03c90e28a680b37b92a1a01c0de3339e55a00cc723d167ff3e78ff5332ccca42c64eb4118b1a93a67fb421825d9fdcf9e410644b2b1a4499c1ceb69c167f326c8a4d1f4cfa235087d117ac5ea17d86419fbe1ba3f9a2459fac5fe0379ddd257c0de2575e3778d9fa2108a02d24ac92a2cf63c336ca3c24a667e747b8d7625567e33318e6d9a5c90e9a567df8a281799f6cc768d767d72d38a198afcafa8af8e919aac8629aa67d320c884261d661b210a6199e5c64e9e5525310aa5753d0cf4249467cf2db9059255c91229789559f2c5ae16da7c702f84159f0d0529848bfd9efcc7631c8e019eec0860a967b7416905237b88898f1c9a68f1628f244a28d1f4c7d23fd476b2e687699ecc0ae01563ab2e8a3a99ebd8d662988d662e67ab9ea85d6176962d9ead5a21809b199e9c9f28fd51872aaa2e12d8cb6246167a30dd96659e7d8d217e97d199dcbb22a98bd9489d22699da16e559679b9a28e819e5c8629e349bf8a289bd9e4c83a20c9811075c0be075678f1fea3299e2e4d205b6787271a72a3fa647b17297d52cce47a37a8a962da8b6e2918b3241463ef297a3ed3dbcd563db62d38b494be17694dd9e0c3765964c472e68c459dfc5da17595c19deca862f667772aca2e19dcc7de623676f39fa2f6289676b9da8a722a0972d9dad4ce29a94d59d9d7365d68a6e53765e717ba5e52d7cba23fd8b5e271676349f92b9469d7b617d94f542fd0be469675f29898c99d6cab64238be59d5c376598675331d88f99d3c8b2869674b49888bd98dc45298d648b2e887ea92259cb29d99c99d1c4fa34b89d19cee3129ce89019d0cd2626f673f29991f5927d2763a0644721c908e91149d73fa8b5e275509b426a49d9cecc7613e63af47587828eb6737934a6e53dbcf6e21f906591ed08e91e67332ff908e414672f423915d9cac8d23be9f219c9ca9a8b8476b09d87699c8c9a64ef62af2a4a2ad9c7ca62065a6799c6d12a4824b1726991e642a8b164a6521346292119c5c01610566d3301a6d105cc01e05c671304ca70f02b81d59c2c8ae41163d7026a3d59c1ce8e41467034ef92cd9bfdd9a23e66fb1b4a6f702483d99bcc13207566ef102840e03180159bae1d285184aa7f266e7149a2be97b49db0538489273c9ce2d389d9983e60e4ae52a725f92a59b8c2569b7c6be19c66db28b8b8d9b5cc763458d959b4cc1a36566cf3f9a2599b2c0ae04366c713c8da19b0c4be9ac66bf3e88f9e6ff66bb13a8da14facc0e3098d952f3cbce4fa66b7371818e92866b304e81719abcc820f6492f24b8a559aac46216d66a70708a4d9a8cd6630e669f35389d19a6c79a1c185ad9a5ccc62666693112875d49ad26a0c4668f22f8e7e9a2d27e468661b20c88266e2657f95fa61a65c668722f92622d4668336ea67a8bd8e7999fca7e36ea67a8bda2c599ecdba92847872a3878599dd22617a864185bc5fa17b8641828c7b61f087ba69e60737d584a281c6083820a0a285b8752861608399da0961d2a08199dc7561d3a161232c8ca2b18b3d99ccd4639e666f054815e015666b15c856a41966672cb8311098c2ca0985f4b8349f4a12da10d998e0d28398ad67b3661b209a619997c99a264a65b31aa35d995c0ae01d8115994d2ce46e87594efcabe2e58ee94eed3ba4ef8055993d3964e4805503de2f639f40f303c800203d664b36ca417411913292853eb0c7a4154f9d3e64fa8055500d4025018055991d7b239e664321ba29998fc36298ecb722f766371ee85ee22f66332a38bd998bcd3e353992d98ac82a2079875989c2e621e8365988cdb22988e79987ca9a2f664832e5a481986c81e20a9969924cba292463d341ba3d14a0cf4e4a066170b68359128c49212865eb3e7a5e9948cbb2948430302c83018f2c07e0f343bf0b9a3c90e2c38a0ef63472eda345984c65a3c964eb36ca4ea410660f49f8e8124cc0ba25b893148bc9a648b52332698ba248c660b0cc8fb62f08b8d981c3320d662332b188ca3d58b3d811c7c292451cb03891c97eecf2e407476b3c1876a2b85f232eb8e01233c8ce30a88ca3088a9a7ee8a4975bc8c62338bb22aa8a0d66fdd6e66f843210f9f217fee22e8478e3288c5fbb0708e0e2915f1f) (ReplayFast.packedGroup 6 0xa4c2923a454432ef8b8d150c5426f08ac261b873e5109446941a2e20dc838265895de0b39ba63e28f7e3e49f222cf99fe8ce812608e863d150db926f4845a6f38f9e41c986e2ea873e6cb87de1de8f062c383721509962206882a0fe9b816edcdae4104aff3ce8afd6e9c2ce27aa86a03e5b9361b9b920e095dd6e4d86e93582ce4469b820c691166f38fa24228be629690de6e9a61e6ed89a62f182ce2f7a5069258b726f09b920d693be244818247a8a1d935d86e0dc996190dd08a3fe63ff31a8f958f7cc063278f463e5638b27ca5018bbca3a1f16293320a6f5899cf569f399d9694cc4a69461db0cc8fc221d87a583ecc9a342852ea244e7734f8e75197e3428c281e62fc865d83de0f67c6843278d60f70ea843e78d5ff38bb83f569bcc62365506722181d24198b822e28a562cd8369173c5cea0c5a6b00e80460775a67874a1da389a1c5698c2ce0d65a5f3c19211696d0be22f414705181dd695e0f283e8e2683d5a4f9499ff1644c2d249749bf26f8b8d5acc4160c2801558ac39e0e885b1589c3529b6556f55b962a5ac90dea0e556f589909e5899a5a58a96b29419daa6989a562d18b962359a4a0ba956e2a580da1bb9a5d58ad62a4379a4a589562b1ce9a4e1169a6a55b962a763a6762ec9a566998bda6768a822a19a6e1f19a5e187883636c8912180a5ea83e92d6223889644aa3de56f562b1169a6a6968ba258982ea42792062a5a5066959a5e69888d62d086ee0378641589c45a69a9a669859912696447f097847e9469051588cf5e2cf44a3128a29286a8e2686b44a386ca1c2394a1cd126c49a92184a2819449b7d09f821269f2d3a6ce9aa2856139b3a265581c07290d88e1290ca4207855fb3d582ce4228bde2d98b6e2dc8b3e8f9a32e0d655eb3a5a8a1576cc3a8ad8f1e196a3fd089c30e01e82269b2405b9bb871e01655bf0b3a60530fcbb630f559b36c8a723e7a2c649c929b47988ae4a68b1a40e553f2eca779544c07a0ac54db36da645462c53e924509318ba65245f48033e7a3890efcd824248801091c2462e283bd3dacf6a54f83725444c3f30fa3453dad18a57a8f6a19495d93dacf6a58a845a5898f9e46295ea56f962242790f258195120df94da0b3a6422f99daa5668a5a2a595fa935961156fc45a58995be1fb951156fd5123da962a20d845a58990728f892d644a92ce1e0918a57a8baaa238d3e5818bb20df94da0b38bda99095be981518b462845a58968a7032841156fdd8e0608a5a2a1959a57e961236da29d462cf6a58a9072462873a56f4c3f3ea8f569c18c3e4064f6b4228f5611699da5898b662db8b723daa3e6416951221d837e57a94da46282ce41e835a2cf962276aa32da28c4ce3ee92a1462d18a56fd4da0df9511462d5da207918a58aa3e24b391ba54495da2078fa21e7873e56f518b3d5908a544918a47a837254f837e6768be65368b662db8b7229682ce2cfa3e60d6890e2908dae0608a26584518b57695122078fa246e879e56f873e0df94d93fccfa24628ff1484cfa218b87ca484670b1f888bd98dce7e9c292718e4e63645f62e7114917d859c782a234d7b35e8c39300cf9e41b9039230c8c23005f6b8e4865d418cf564185ef71618caa8a051b725f88f93c3cad625a91b63c35ee31c7902d7b7cc1a33e5ec34648dcd40bc12640b84157aee2e62255eb704d83591a8c03200881151a2c68a8599ede1a786827b8468b1a286a27e286967d946a31a186a27da468b7ad9eba1a29ec17b7e1667b786927bd61671a9869a1a3a165a27c7be1fb9a99a26c19e4369135a25d12244ea8930fd80121154993940a4fe264688f41ca7fda22d06e8b16887349a8839c68a1d28aca2aa1fd132953687b217a5398e0c8ae4798db28e0834e93a68772449231a1ccd3e176a681a1bc0ae933686b08a832a0d6686734f89a62ea926e47aa64b47589d1987ca9a9875f6f298a6497b9c70219a5ec7a199ee67b186867db5ee71a686827b968677e39efa1a3a169a18de1e251a1a5a17c03601081dda16ce3e395a26d8f0ca628f0685719a8dca0968311641d90a6418d3e63e68530508489a13c0b6106684b01f83db31b83d911ec14211e68472b38ac20ac6843a10a13e38ea12da10ce4a38fa23949ac29649a66f71b8a6f5239cc5e43e91b223983c1a0fc022077683b0e1956d9c3c21a04c810e015a70e0ca8261a0dcd22121638347988ae8e068330f98555a0bc6d69ab682b02a85160fd682702d81197eec01690850833ea8bb642090211bfcf4e1bf447f348847d200c8027ee682309482a1a07cac22b28f4591ac83e91a681b0b3a2e699563832898a222c6a3819b5cf568b282ea2db8ea6414661f06fa61e2da8b72292a67b2cd8359995c2ce0d9629b3f09051239c2762395a5325188e1385c77e3855a4b2ad82e9644da6e1169a6a5f8837e5ac99121cf9a49676d08a2f75913995991241c87e23e78ba26768652693884a4b387825f88ff634fa67a69959db9959912)))) (q (q (q (ReplayFast.packedGroup 6 0x22b91e636c8a7293a556f206986e6b4884220d99321949a914b1d5860e098053d8c1823d84b8b55f92c65ad8b8a0e0837a5e092920fe95be1949bce602881a06097ea55b85d67078f4e76397f60f4928236d9f6e4b597fa49fa6328b18bb66014b8b76383d256083725fd94f28b6a4962e48bb64819806600908a1ce8d3e60297ea3e788064b38782a23873e2e2558364892920fe95be1949bce206818255b958264a85da0f4958a55d8f4e36da46a4b591427dc8555560d58264adbce7638ab2671920618659235499922481992d648e2da2ed8b6a2ac9d8e671a4966498e22648992a6708619648d9325e087ee2e983d25b4908a64d56d32988d3e3e7a88e36c929a4aa56c73e78ba234f8a7e2698db24a691d227456bf923a4915add57e4b196b67638175560d20656056b75ad9c1e8b68bb62049d8e2dc8372a27a32e48196bd5ade2da2ed88122dc8ab2763a49638896b60dca89e42296bf1ce96be0b396c30d7835a06e888d5afcda264c992698ba046224a1855adce2236883d25fd97ee60187c29248fa2422873a4aa980a75997ea22b88065e0557f5fc845a6ab87ee2ea92c60dc8382648957e0b395fa4379a4a9879ab26a89aaa6a98d3e298a88e90992a94b1d2c65af837e5fc56730749e314b1dbae71a964259c8bb68b692c559cdd8e5b096422e996ce1fb8d3e819a32e5b4a88e4aa88ae97a96b60dc967298782e65b18a62909632f422a495819d2c65905c6b71aa2da7eec37e9b35c6b6eb837e95e8e227638bb636897f671a8bd20e194f24229d67602980634f8e2298797fa2988db288f87c678e97ee20487c286b5c6b925a6cd6ebdbae707d2066005baf4819d656e4cf4e216a33d6a3ca9a2f95a7b0e19641694cbb267656cb31fa44d4a9e35a7ee4aa748e85267c88c6a02592a625f8aa633e50632e6906148ac2be48a533b04ca27943cc06669450632d08ae137acf56418a43e41643d343c906a0f48dea21f96ca1169bae41e93395b2cf563fe93839ed933f2db99d94ced8020dc992d21fc87e8994deb43c906a0f4847f221a2650f4c45a0f4873e11fa69e5b3447f0f4873e11f845a43c906a41e93821fb9a7a5b2837e4cf933a37a56cb9a496c969ec64255b85ca9c38f568e9881269e861a71a9a8d69ec64255b85ca9c3a6d67fb83e60df96b54e0c64255b85ca9c38f564e097ea4e198020f98dea8e988125fb87c29b59fed37acf562f78b6e8f9a7b63788dda3548f9633ba7c10f4d06a43c847e9c3956e116864217288160f4861a37a9a9269e98060f987de7fb4deb41a90f2116847e0f4861a1d08816190956e172a70e41e8b8a71a9b910f4e2ca1d09a4a18586429c38f562d98b6e8f98de237a8a420f48e962f94b8b1f887ee5f943d33e583d218f4a430c29912481a42111fd0f241a873a11f8246707967111fd06a43c825e1168736202956e3d5a69e41e9a7211f881a20e8822418905a6a5991e2db8b7a2e282e69cb8b3e8cb836911fc64255b85ca3d5847e091a77a1c587129f3956e7fba066738852a14b8b3e79ea0e28cba49629067cf9b586199decf56418905a8338b6e1868ea68d346ef23586ed9c3e5969bb8b7a8f960a310e9f157fadfda7fb87527fa5ac31c4a59569fc09623f50f343c907241d9a7e1169aca1169a4a0e0958569fd0f241c845a60150f3116906a8289ad241e9ace43c9aba6b49ab2602a5066b18b42235837e5b4873e2f99a7e2968a963c1a41a6b060a341aa496828906a41c90761169daa6b2516f45b86f10c1c3062cf66f740586f19b6c04a014833e91260a356283826025a731f8a0a269c51c73d382c220c87b63e9862e47166cf0e194f19a7c37e60166930df9801857cb6e2f75c1f0dc96416ebd8060dc993119bc7621ad866d079c52a02a81e606690da4475b5327c92a56c1cc6a8ef445f04a853a285a89a1175a2b15ca57151fcb3e1c8a715492cec608e862525ac06e25a51bf02c830a043464b092864903bd1be43380ed239d24649288e643280ed460cc263d150b72b5806e0928ee61a590b519ad8be388845a70d907a19a873a9a7466b1169c361fba61e6eba6ce9b69b066eb948251f845a70d87ee0dc99929b381ba78e9be23e8837e5d482ce1cf89ea0d69b522038b720ca879e18b8bde03e866a4608f9277c90168579a2a10c86f16c1dc1e70c845a6c1888e1f18dba862a69220366db9b3a61e7079a4a70c9e3a6c185da36e88be465913e0df975256f818215583e668a66cf20b881e6c19e3a6f8669f0df97519a4c73e5d4837e62f66531eea6916e0db82349662706ea625991e2f22cf66172448a6e289652747a91ee3389016946d54e2b8630f371a30d940c9a69a756a33d596a1935cf56421a8a23e5639f7388fe673c5bd302b80769c35bcf21b83f96f0c912269a8856e0d1fe479a3ed61bd08a3d5a39d0a7cbae3ce9f228ff829d5c0c5425c0837e61b47ff2ed87fd6cbcf568e959ff21b9255658c03205b504b3719049577cf56422a3a5) (ReplayFast.packedGroup 6 0xfc03e308841a012826e07a8832150889a0658e1e2229e720f99415387c89a0658c2a30883723878f56422a29a3849a4a3f34e1f00f8c22012826e07a889a30a8e1e22593e24f748c71f888c509bc26e4b985424c183824e753074b993ba0e093194b9c5424c193ba4b9837e4bc48cb41b96c509bc5422268c2a308826e40c934e6928e0a8cb845a69290324dd9e3a4f588ca511944a4ca93954f5cdb2793537740c945e518932a4e748cb1169a4a40c88ca509942a4e2932b4f98ba24fe48cb1169a4a232932a0df93d64f390723e78a621768d3e4a6936f49ca6214cad32a2e990324db93764f993fb1fb96d1232c03e308a32e10688363d3845a6929032a0682ce06088ca4fe941e4f99f6d4fec5ca0f9a0023df822e2f9534f40c9a4a11690de8cb947651e943a4f996be20d92de45693ae1fb94024fe426f09b934e43794814d3c5425139a52515426f150889a50ba232513934e692908a4d9945e925939e516826e514542f27085422268c2a3088c1200f946a5219a4a1ba94a2382845a78e841a29893e652a8d9650b9dae34f85da20ba26e88fa682814a20a2f4852a8cf878e82f544f78e944d7b8cb3a7b85e9b3d590868a659cf4fc8d3e50156bf520a5ea50e549b36ba6a9525cdb23d39039524ccce6734ffb3d58ff9513cf56508a4f23b8543f1fba88d50dc8ae97a54233d590868e9541b2ad8be54f8cdc62169e994eec04a00f95be6f381dd4edc16236653a7826a07612a9f3d4dae08e81a84aa7cc535f41da42d4d2cfa22f189a65af531b50f93294c4c3764ca530f06e9a614c2c53ea2352fb208a651484cb6e4a84bcf36c9231150c5424848bce11683724f54fcf0de92f12f3c54248493b62f383724ca4bcf15092122f3a5f6014c02e014804a00f83729934bcf15092122268bce0de837230cd3ae43792f12f3cfa20c78bc6269837a2e88c322af93be2f392ce4aa837297a8f663f38be64f38ab64bc4fcf422909e5284c330de87c23f4874630a8c324be930a422909e3f3930e2eba6d94c3cba252596d2524530b00b8052012803e94183724ee52fb41a907a94194926928f694acd1d247f89c63f68ad9150d3b6226934a4be85424d748c73c187f5150e5f688c82ce00b8052012803e11685424f793ce4f5a64e99d930e8b282ea97a93ae4e98b7229692d626989120d6912a4ac454388c845a4daa5f62f187be0c6931a0e0930a2698ba6150909e692a5064c093123daa70297a4543231949a15087f697a8efa4b39f224ef94914c2d30a4379a4a51d531b5289a4a0e093194dacfa63e894a94d7d36e692932a0e092e54d2c82a20794863d5a23288a93494bed3b62268bc64be93664ca936a0c68abe2e7941a4b990de116935e4dd89a63e893e1506c3824ca52fb4be8899500c5fa22f52fb88c845a4f9a5f600b8052012803e4be944e512a64e1f08baa5b4943a43783824c053e741d907a52a52fb11693e64be93d6144873e50d52fb4f9917e4b7915a4b387821f08f664be93ae43792f218088bd4bed17e4b387823d987c24b7915a0e0851222f85fa4fe873e4be53fb43794194f9c45a88c94aa4f787c20e0931a43794825088f664ccc5fa9d25213116889a4ed933290f93fe014802e00f804a97d93e62078bc6500907a3e892124fe8abe2e6937e0c683824bd90de4fc89a64f8e48e3d95213231a5ee7c8937e0a68efa0c68baa48493e190fda4a4bd83824df642f20a948d908c8d62d19b828fb82fa9f9543f0e192f14c3caae91b530b4c2a6764c353b74ed943d904c2be904917d523cfa636c904150fc37650f837e522c45a4f554878cb944d50fc02e014804a00f837e4df93de8cba64e97a92ce0e187824bc9a4a43793ce3d993ad4edd3b60dd837e4df41233d5908604853b7422837e0e199da89992f22db8886692a5fd4d9c8c600b805297b9f223ce82a1226c89a4d9837e4ed54332d187e21da53f73f989c5226d3b64fd82ce232889a3d7943d226c2ce23288c622694867c88f72941489b908948e20d82ce116948a41c88ca3d2903e4b387822268f061cf9431226e422523889a4ed6423908a2330b3a231908d3b64fdc3724fd633f0cca4491b6e5ee1b69f218cbcf5e88ac2e62325f1f58c99b60629c49375cb727c74dd33748bf2375606735fa6a17dccbb62f55d674649139758d08a3e5523324488d648c5c6b27c816d707ddce6ebc1fe7585ad3606981e23598256b2e85e6ad83126afc2b2007a83d6adc0ae1a881dd05cc13205ca4cd255c91223589a625599d62875ab375e842a7c45aaf5fb9e3a5f85aab36c92996a9dafa2145aa34b5912a8fb5a9b9a28e796a4c3825fa59c73ca902164ccdb2674592b0e09781648c91290b580711692c528cca321f156cf2e18a0d2ccd08e2cc56b72ada2e1561c88655bc1ba99552c74b198064379ab66929aca2e289360f483720df99325b3a61e57e9abe6b48db249b956e44aa53a4b59a924108fa61949a99560cdb688a556f55b882a6a6557f)) (q (ReplayFast.packedGroup 6 0x43da3420ea9cc6337817e72b48eb0d79cce32584260348082442921e43da3422b09cb6a0a9c763b1890624d898223a8e6a7324ec7305944905fc35e7338c961098ec671d80aaa0a83f672d84fe1888e2205f4ec703480820d79cce2b080ae045893626088ea7328e528db9cd1337c0d202080b604589822d98bd923acc4e1098c9633543ab192848e01a835e7338c4e1a983c64418b0623a80d10d7c0d2192848e2b0a5427318072317835e0ea9c7e3e39cda1a983c64418b0623ac8ea25a89c224d880b1a8a4a50eac35e0348b660c3811e2628bd90dacac22b3830e01e82a50d7c0d22d982362f641db24d811d034dc660da80d2733900e719836a72d880a01884365149106432944e71d81da088820a55741db0da9cb67198436018945244190ca5139c76034880a2c993d626540d372d880a03483aa7358cde2a38ab2018843651490f68d083aa7358c5272b8caa44190ca5139c7602f84161c48b7e2cb81320d781d9337dcb60828ec50eac436018945244190ca5139c761479cae029820a03a40d372d880a24d83aa02880a60349c7672b8ec61479cd50eac93672d820a72d880a0188436514910643280e63b19cd63278cde19283aa13e82fa3c44ec7018843651490fa45390f68d0864a1238c5272b8caa3379cd238c860613f85228a09c75337cc623ab8cf9314c51a494480b0188436514910a4878b667328bd651d843639a894a337436b719836a0188e222029cd23148ec6733843e514910a48790123a88eca7359cca324a56d404cec6733880a7348c523888b662f58ea69579cd53b1cb663b08ec62f5436b7199012188836a50980622df8b2e51490f6441a342432903671d835a02881f25119521514c64a123a27e3168c4e7368f8e733503713f857e15b9cd695d9cad0dac6221928b7a2d99cde0da84e213a9cbe73490263f89a3e38a88a2735857a730436b1928b7e2de8b762c98b2a2cb843e1089cce72b877299a857215a9c767358a56730836a40d9f1e38a9cd213988a272f542710f9475192c64a509862622a864a2d98eca2f6542719290132d9823a2f6500f2b094513c4dc7e1b2942522acb662f7480b2d98eba918466f1f087ee5fb464b72d945e1929cda1b3901273484ae0f48f8a737464b72d946a12b9cd2192843a10784367339cae719839e32aa5a2963944a516871216d464b192867e1a9942671f464b5158c5a5178aca0f090f644091568d488aa3f48f12509880a71f87461929cba229866e7304f131ad86ca72e946271f48ab2b0a36e73188aa1ad86ca72e9c7e3b98ad63c448ab2b0a36e7318aca5099c7e2b58f126d98ee64039cba737866e22a9cc151adcb651a864151dcf92733546b10e841e10d9cce72b9c6696887122299cc1518c64a1d18811517d45e733843a72f84aa190545f72f84aa0f48f92737545b2b28ac6318a439515cac201ca36e731545324d89462529cc69e99cc9513c0a207d80e9509c086a1150134049425512c0762b18ace04ca7b1511c376039543f285854644790da067543b8c4a292380542f324806210f894a50ae4ca89f542731ca81d507cc063028e0d46acb4246a4a3f2c98a3e2e3541724da431502cbb22eda5491e2c78e1e25407501a136393a141501ce2a38da13123ec8fa903a3fd4ffca960ba508f41b959930fd08e30f53771779375329c912329511b01c9119304cba230450b72ea943d315cc5642d53fb41da4694fcce66a1653ef422a6d51ffd0961ff53e73d59d614f8c59e6b0464b1a5864919bc70219b53df422a2654f5c2228e253bb086a71125acc5625a53b701fa825385c59238548cf233803d4e7c07ea0b5397136a5c94e2c4f294a414f053a74123dcbba23d52af00f92ad2c5cbc62c55387218a6994dfca629a05377063a67d329cb42329534f270a38d4cad07a979531b9daa7654c4cb9a910509b2ed90994c1cbae9cd52f740e913298552f38b784194b9c07690246633f18661460c07604ea5d5446cc5e7b68389419c0b668a4fcf8969fce10f9e610f3c0921b483cd168c08e281899a90c451f168851d37fcdfe8554f0f3c38fce7d3842e7e84fcf109841e8474f0f80b9ff610e9f193b8cc563c34c2b3029181308e0ca7d5868e7b54c13299a5011bdc5961bd49cb5ee83e660d480341e883e200489b38190651b8ce021b88af9150cdc620f904509bcee22ce911907ae3ee47a91d62e989a623589c900fc26e150803e4fb889a30a8c2290f81ea382940a4dfa43e3f393fe41d8db230a8c124b9909650187ee2ea96d24fc93b675b52e74ff8c2a304845a4378d96673a26d3f3c3824bd40531fb87f500fc03e97d83724c4403f00f805107acc2a3088f56422a29a90d8e1100fc54200f83724e7403f00f81ea387c87261b41eb0dc81e930ccdb241d904507ad48a4f7803e97a92ce1e08f9e41c8fd22268c2a3088c120de8c324bc89c22e8a48a6928d964e193ce382860a36c96d234f88b2850403f00f81e9231cb9a23141eb0dc9389) (ReplayFast.packedGroup 6 0x62c5a9f0e098b1304cc121fca4896a5c59a8a041471b881456a4c14e1e246e38c486e1217cf9e3d382c221788064b392d21e090163faa4b23fd4b5b8ed8b5a8ee543b36c8f9e2e88d3e269929a47492aa9e140e32d280e25244a3f28f9c4e36e9b2128fcdb6966414793d943a9ab8e91030c0c22c98b8e28f81456a2c6721a243db02283d92b1c7e22b1466f19b98521ef9b396a1d6f61fb964943fde1e7e3843e87244c3130901d2a7c1be2a78a4e43f8b8699e5a83649841e10899cd64ccb721ea592f2b0a4d29f7536b4da9932127992d64cd9327de5a77007803205e5a730298c9692b59cf773849e76e596f09682ed64dccaa9f14bef2fa8bee37359334da84967d3592f8238492835449b126992e64c849612c9f3964cdf561299f2964bc49a92184b681c58f304e98f1121c13a12150232e591a93c8cbbe3eb8f22408592b7c29f0e1259f11649d9267f784927fb592712a849e7f6445f342845d647c046973591b2f1a72163cc07605e54432b094415ccc43684f56f300a804e0ac56ef00d801e0ac56c70739bd95afca7623589cd566c0420098169562c022944557b01e82a155dcbb22f65573005a58d557c18e9205527010a06d3bcc79a3bc87a50dbd5565ee836e63c54ab98ea2853bdd7b28b1465b1968ef5462c18e8c347d745f87d646254a3a179abd522cf9e97a853e92254873ea907e40954830b3831151ee28a00354773d5908678f546b17288bd4a3df224a38525518cd3e41e8b51517c142077545b28e8ab90ecc0e60eca575515c73e0ac5453313843e89f4d9f3018d9d3c5cf163bd544b087a4cd511cf922f954270e88e1697654131ce8889494cbb698c47171c58b3d458ca9a9a94fbf13e849a0f44fbb3ee8fbe355916145bde1a7878fda7844757863a16a1d5a09d211c8460f9916d337ccde7684b632698b621e74e03008a371319cc663cc8f95319cc6a3198e0146dc37a53e517b5bb934a5bc51579df958e1809ad9441ca9a4a9510302a8c961459ff1337ccde80440fb03e8311438d7ee20897e140dd07a5c05013422a505403c37265b500714a853a8064f130df96993b1d17a4654cdf10f9f11334d7aa315c37a5464ac71eda77119bc7ee1f09839190cac6190866e2e298060f48cd253c90de69297f66008d3e29da16e3338e822c1927231588ae20da3e1334cac619b8b8a24d83d20dc8cd26f395fa337957a56285121cf9571337cac61908b8a24d83d260187ee0dc8cd257e9bce4379a4a55b881a33794026b39a961cf851269d4cdf0f4919646688ae1e0a5ea6a79aba9249acd334cac6190866e2e298060f495264379a4a649992e34f8a7685b8cce3a08b0649c991e22b8e1e97a993519bc37a2e2893619b95fa64a466f0de8ac619b9bce64a466f601866e17a98060f483826028c7b20d9afa8f84c575fb8e1e6024ac72b1873a6a44bfb90999312c1cd3e9838f652b1d8063f483d22b18b064379a4a368873a64697026a1873e6f3a61e34f8ba22059a8269c9a8a5fa9d120c693492c1c73a55d4ac71ce83725fa496b34f97f523aca9a7f547cf16184791ebc82e20d9b1d1b1cc6a46d464b1488605191d072638454b7229d522b59d3513bc4ee10e843671b44ef718844272843cf3f99d490d0c42e0d043970dc81990dacac22c9a7da9d48082266435f74f8fe6750417f1c4859a96440d30349c9213b817d0abce229b1417f05f9cb622c9cbd05fc0d272484da0349c928d29cda05f80d20f39c9105fc0d2724817e9729ccd05fdc7e0349c928c19cc62b5817e2cb83122c9817e33189967199cc62518ac20be973105fc0d2724807e2df8b7a2b08b66a0b9cda05f9c7e0aba5ba8f2a30631e86c61ae9cc6734902a72f9cba1ea8ad63f98c566fc87ce4b142af03484da724417f01f8ac22b386d20c382ad034c17e71f836a03442833ad8d9505fc35e7338c4e034864a2df8ac62b38b2e01a828271d835a05f9cb610e81fe01d945243d910a8d0921e0d09cae0e780b6015a66e1a8952224d834e95a9cc24f89cd505fc0d20e5823205f439701a835e7338c4e388839672b84263258cd25144397192860e034828271d90669629cd61c49cc2152839505fcb7e2cb82820d6817e7368b7a2b38b2a23a9cae18884fe15aa66a73083961e587ae811439773080d24199cd605f9cda01a835e7338c4e192848e2df8b7a1ba870672e87ae092868e0f190f6455921a0e586461d28bfa72f833a1b39cde401880d23ac28271d806a0d79cce1098c9602a945243da3420fd84fe1884343325a8290a0c0d208680ae0d79cce23a828210e84260439cb672b856e1cea5890a0c8ea034821a02b810e0bc944a01a945244090e205f9cda0e99cba092868e50482821b3834272f48eb01d80d10eac0829f6417f05f864a123806a0d79cce31386a60f191062c180d20ea88ea731896a24f823673248eb034864a2b18ace23a9cae0e780b699b43ab05f8232034417f192848e01a835e7338c4e1a983c6442921e))) (q (q (ReplayFast.packedGroup 6 0x3a582e91f9d67a5a1968e32996890efc3720df83be3cd8f1e0e08f566928b3200f92e29cc8b6e8b243bf0df87364218f561f99382048a70e69283be2cc803e2b494762fc901a047884634c93364d893524d19a6a4d083e606380de7574d334f98d323d58ad2421a67651d88fa2cc803e5a8a4d63a686b61ae8dda94da5fa3ef85ea37f484742194c652f94e253292e252d831a3e888465a847e72cc803e4218f567a6a3a63768de22f7932e3548b661f94d333ab8e86484a34d2fcd0861af96a200a804e0a947e79fe90863d5a3a62cc803e4f9a612133803a01382ee4ab43bf1ef87e66b383be5ae484718a8845064c1922fc83822b490024228f561cf933e4148dae34c90de6a3a4960dc9942662999a65e8ca709f9b812fcc38206483721168e723d5908a1cf933e414a2662b49002230880e50484fe16485a6167857a3818bf241e9546651999e437827e663a496329997d2fce0ea8089e9682785ee17e80aa04a81e60668bf2434a2ea1154e730e083724228e1e3d5873e4cf90522b4900239c907a47b845a422906147bcf56422933e4148c063028e126a3845a5514e733878f56422873e4cf90528998ad240091ee39c845a418d5464189a8e468cc1e71f50634228f565518f468f793e69258cf939cd002422a2663d5933e41491ee3878dae2068fd21fb906222f91a239c927e4d58c1e3098e129489a8e54e535736b908a3d193e63318e7e2968be547bd08a0978e1e3018c0a38493e24189a8e54a953218895220f9a009418c5da17e98ed355ce0600f8d55400d08a3d582ce57e9c622f98bde9258a8e2d98b722cf835a25d873e34ed4a25204d330dc9541332d0028f94ae37419d0e3949d15230c7de19b46b32df83591abcb720d6463311d83450facf0620b88be9a191964668d3e34e8d3245a916633886ae1ac8ae24188ae618c807255383ea2304193064837e332917b0e094dd332c37e332827b0e08279332c45a332907a3fcc37e3c4c3825384ccb116837e26ba2d2577908a0e099da2f994e25328b6e2ec8a5a8f994d236b8d3e3d98c479d88e7926bc8864f749ab4228245236c7be1fb95f109ec37252c426b20b8551064cb9e3c495de116908a987a4962f88be64f799da29688862208b6e8f98dae0df826a064907a5d7973a5d3a3ee2448b4223591ee48b8d763938951064d08a2f88be629699da2dba3e636b837e09a93de206819109ad75a5cd81ea5d24193422a3e636b970e1ef831a2e78ad22af81920aa880e7be827e45e96f5064c7be0c6908a8f98dae2e78abe7248efa728826a09e81925cb8b4223591da9068d3e5d741932af974e5b696fa5d0935a4d5972a3e88c463fc85da2f18b4224492aa4af92ba18e91e642a920e49f8a2626a89ae2b68e7e06488da3325ca33d58ad242288fa2af9ca272b88d65cbd73a4d2972d72bd08a7bf86ca8695ca35d3972a3119dc24185c93422a3e64f984f6722e4ee33e570f5c797225c5970e48c971171fcc263845c6f3338e7d038ca6a0384f133c4837e4228be20dc96896b3c7be1fb972161bc7de1fb99453c4cf1261ba3ea36b837e0dca3462ac8a9a5a1901a5a39b8209f967961bc37e0dc969a41e96953c4c45a3c4501b2eda3ea41f8faa3cb93e635690193c4dc6e71f83723c48f561fb837e5a585da422986e8a6881a36b88be39ccd3e46691a21e0927e5189ace39c5c7f71b83720df8e1e59d5c7734f8e7171bcb9e2af83720df96825a696960c687be4d2908a6a3968d6a1c7de6a15c671e091d634f94622b58b5d718c88652a5bf7208883e6fd5c3b3d39f6d70acdba709c18e9855a9b6a688bd708cb6a67059ff0b399fd706c87692f5c07074a4da8aa5bf38d0838d6f7cb164aa537f176937d6e8cdb639e5b6793e84f96d8c1320905b3b11698d5658c01e6585abf6ce9abe70e8db66c25b472a38be56cee49a7155aff298a8656afcdc636c9b116a7ca7a00147673d5a53e1d95a1f060a481661ce3a8364ec720787b618b88be3b1875962ce4ba07383655d1c73e6d854734cf92a135ec1968a34d633588d79114c4524a0546f1f787ee6d94a9f2cd9255215c8560c78fa66d1479f2a7908a1169c2670a879e6e8883697a92de45698b21169c261fb8a9e41a909e70894026874a9f2a79b3a5d14a9f6af99862f78b720b3835a0608be62968a9e708845a709947251b907a6a7a61e9259ba606e822e7069c060c49afe2448dba69f85da9dba11a2519ded417cdee221905d6d1c7ca4245b3b0df98b16b3cefa33193e56aec5fa6be479f6ae879e6bf5abb6a7a6266b359d336ca382674479f1e79aba5d1479f0e183763da879e6615abb2a79c221768db66ae9acf6619abf0dc98b16aedaba6b34a9f6929a9d1e7c79e36b8db63719c222a79c191e7d0723e798b20df97466af90424b391ba6ce9bf26bfa62678e9ba26f7879e1cf9b456fcc5da6929c216ced8b21fb837e5d19acf41c8f9e6af9ac36be90416a7da9e3da5abf206882a0fe9bdd6aec7ee) (ReplayFast.packedGroup 6 0x4a2c382539500f40383ea3fc500f0fa900e45ec37e45e500f0fa900e0e0928a0df94c54a2d07a1fb837e20da5ea4b7915a50094b5403c3ea06483820df94e52d8c82a6bc4adf0cc886e91d49a307499fd153c37255243eb064854e26883ea1ce8ade8118b6240387be0dc99b2642996641d90478b994012d8c37266e4adf4378b9e2afa61e1cf8ade2f290466fe9b6e70b9c465c0831a20a8fa62d8504723090762b9831a3e990466ee9baa42f935d411cfa60c6917e14492ce6d3991a6d64ae741d9bea6839b8636c85fa20d8f4e97488bd2b7c73e0b3a61e0d290de70d9c4e6919c5e1559b7629881ba0d68b728b69c1633399210fac9a215381921ce83ea0dc8ade8118e9a4b193452b7cf9e1fb90de2e7a61e2b9831a20a8e9a1cf90625c09b562b79b492b9cae65c0873e2319b352b9e61e4378ae623188361cf90610fac73a0dc83ea0c687ee4378b9e411999266da0463d9907a4b0915a42ad4026435047437a61e0b3904641a8bde2dc96c1411cabe28f97021cf881e6979b7128fc66a924934a4b09bbe68d915a20794010fac7ee4378b9e5199bfe6f899721cf907a34f9b3e1ce9a1209f8f066e285fa9a183ea206956e6bd49a31538a3e0df83726b389a25dc97225a6831a4d449a343783720df8b9e3e790724d5831a20a89a25a5974a987928a5d697022b7d91a4b3a5e9268c31a41c8f9e43783720df8bca2e78abe411968a5b4a4922b7968e4aa968622b90aa20089a26709675411c82a41c8b9e9878e72411880247bc5da6be4e7341c8e7220a90725bea5ea4b7915a47b53575c78bf65a053533e9a61e5d790de4d790be5d3528b987a6265d690de5b8974a95390bf64692cd411e61e98990de4344e735b487d65bf4bf741ca61e5c590de5b497112b9d072653a61e6df90de5b49b7928fc54e0648b9e2af837e0dc9ace5c9977a5dd969e0c6907a9879762437934a19a49ff21e8bf5153c19239c873a39c83724378ae64a28556138996666c993a225883641d85da36d92824b492d64b79016450915a64283e650086f215387b218a84461e644e3437a61ea0683fa1f18182964881a1cf89fe5c09a3e6c69c466db83e61728dc61f7a01a80084e220549ff41d8a3e27f87de6cc9b4e70e9b5927fd0764d489fe3d39bba6b89a0292090be51a49ff41d9f6e4119b0e27f9a314d4d0766c09baa68989fe4a045576f59c5e66e9c366c8a61ea0685da20b9c4e28f8182691a4820f991fa45185554a2cae639c90de0dc9e3a65999ba66c998e20d8f4e41d928a642873e651986e09f9402465919a22b8ce230c9046349999e36ba2ae65f528b06081c27db999d2b9ce722b9928a0dc92c65c088c64d1c73e65052c73e790721fb90de0dc8b9e4b18d3e5b48adea2392aa22ba5ea65699524d0da8e4cdc10a3e49e414b1d07265598fa97a88366ae528b3e790721fb90de2e7a61e78ea81a0fe8182206873e3a6906267a9b565c09ada0f98dc695385ca4a250633e790724188d3e5b4a88e6ca94364aa50636d099e66c99aba5254e9b41c87ee2e78f06986a4652b9c7ee39c90de0dc90622b9996a66d999264f907a34f85da20ba6863c1873e6524ae71fb90de2e7a61ea0683fa060881a1cf8ae65c09c326909b1e6dc9c4a0f9827e3c189a69498e9a51a906a2f9a496296a36a7044e9b465919a45a8ce29464ae7a06818298787ee4378b9e41e866a34f8e9a09f8f062d492be4b0920e4568d262b988d24b1810a2aca4964cbcf9226752c75009a19418c7ee39c90de0dc8b9e78e99b6664907a34f990e17e90621cf994a09f8f062d492be4ae920e49f8d262b98e8266088d2331810a2ac899d418d9b62968a762988bda6609c226684fbf6be880139cc3720df8b9e39c86525a6969e5a590de1fb90723e7968a2b78d3e5b49686a23968e98c92aa2da88ae670880259d4e730dc837e23390de39c93725a697065de97725d3a61e78e88363d3907628f975e5b993fa7db8a6217692d6060927e981a6720b882da99b92c539cd0de2e787ee3ef907239ca61e78e906248497025aa96e24abc9fe97a521341890721fb90d220092ce4b7878245690b634f91ef50096a5434d0725b696d25b7506320f88365b54e735a5967e39c96893efcad25dd969e5d4907a9879e3a34f97621f196ea2988dba176a87239e923206092765cfa6067198ab20b6a7ba7c04e9b6b7937e6d74e7397a8d3e4c24dff17683e937bc91229791e689d4d93364a0a535ed19a22f489b29a8d790d9c88622681d22ce8365375c88616d436f8e988762ce9255064c1929d6836e99d83bf00a804605b436f064933e3d5836e9c182e90dbc1924fb8ad20ef9002064873e4cf9086375873a4f992a237ba5962cc8dae99da75a3b78aae0dba332202863d0dbc36e09f837263f98fa6e098f5375cb3200f95ea0ba4d33375a5dd329c9de27d8b8d2fcc3da13e47e78cc84f90efc1920dc83be0df933e4a88dae99d8b322fc89aa1f94bf30ef87411f9d2061f94847)) (q (ReplayFast.packedGroup 6 0x8b88a32941906a2b0845a98790de9dd87364a9880e11d97765c797725b8975a5d297363e8854f20a8e9911de61e6b38a5a11d854e5b997222d8975e5d3973a3e98e99153e61e2ea8f9e4348bf6176883e36d88520c6a0e24b3822e46e9e92401875d11dd77a5ba97625d497262ea8dba3d9831a3e89bdd0b8cbae94189fe1cd832a3e2a4e10a4c45a0149ace2eb99da0a497765c0971e5dca5ea3f2831a2ea92ce3be847614982660d142932eb99da0a494ca53194e615394b50a4c45a6b3a50641a8bae67690de9dd82925de970a5d497263d9881e4b0915a50096ad0a4d0de9879ace34190de9878baa39c8bf5014e50641a8bae676845a19480520a496e25dd97021eb94de5dca61e437a7763e7975a5d28e9a5cd429301486528b8a5062b0845a0a48f3a1499f229bb88d20b894b6538a2d253194be8b587ee0f99d6a7fb42e3941906a2eb99da116a61e437a7760b88d062ea92110b8d77a5ba97625d4973e36ea8750a4c0521948bae676845a6a1829253194be11494e50a4c45a6a1a50641a8bae676a61e437a7760a482e2341cf5a5c142e32ea90d220092ce1e090b634f84525be42935c296ea5d897525cf85da20b8dba696a3ed014c6522eb99da4d9845a78e886e9909e324b894e253194e692e82e20718baa01482923bea4e11bcc45a5d996925da8f6a34187ee2eaa61e43797561e78d3e5b4976e577908a676971a2db831a4d2a3e648f9d551aac8be465919a45a91661bc86aa0f884227678f9277f53534569401153c83641d854d4c6d09e941531352e90994c0d33ea0252ff18085da569487f422887d4a2ca9a2ac8aaa4a252db667997e3ba998d4a2d9526569afe655500f4039c5241d9c5948fd08a3d5a53e50251ab11885b145ecf3233b8f95455ca5e8da50bf20c9bd53fcdbf63fc42c70b1962d40dc62e73e500f41c907a7154ff320a9aed2a7c86e0748a9e2924fcb2ea80510a4cf3a0a442973c98d55073c28e0a581cd24ad23e3f2a2b62798929230dace1cf88c12b9c8361ba8f5a1cf8ae6144904667b4f5b5d7974e3ba97393c4db866ee9baa6e5882a939948d2e7d7022e79bc65b49bb13bac83694e4b6320f8b613a6cdc66a8a54d37fcac29efa321341d76641e97692e7d0366f149571f787ee6dd47bf8c78d99153c7be411427b1ab8bd907acb42297895506bc03e06b41931b2948104bc12e07a827a064854e0dc9ad61ce9a4a0e09352551454f1cf8279064c19204b81ea69283821534b133d68f52819427b07a812e0df9a4a09e41eb04b9ad607a4a1f2879b8a2089ae5287c82e2079af509fc83e20d959107ac1ea0b3812e064a676692909e2f98bde76a8a5a2a5873a2dca2860d6881a060873e0e08a1e58295c657f961a09f9bc1287cb9e2c48e9a56d95ba56c95aa24489a697a91322874b13572960e580961e3c191aa24489a6a204a27579882e56941eb04b9ad604b8192289837e37f92066928b1299d83820baa2ca04193fe53494ce5358a5a21e81ea37194bd2c4e67634183824ff94c65388b12535a5ea3e7831a42f4dff6929289289c6520df812e289920699d9a4a3418f122f29a4a2af8f9e0e093fe53194ce535a5ea3d38b426e489124b494be2c882ba9904d070e094d1289c37e04b9a4a06492891f4cb3a3e5412f116812d1dec9de05d445320f907617684511c2d2824b7915a176883e22f43eb14497010e5c83620a95cd04bc3ea04b935604b819237f83ea1c283961de838220a8e9a1cf95c11dec38258c470b04b83ea45e43970e095ed04bc12e37f83ea0648ff20e082c758d95f223682c61ce95e10b1c82a41d917e14492de45694021f4412f0e0877a37f83ea0e5812e0b1873a20a8e9a04b907a1fb93164b7915a1cf91550b1c12e565883e3a6873e56b412f2c4882a3a682c61fb8b1220a907a4c591ee04b43970e5873a0e5877a37f83ea1c2882a3a6907a1fb873e56a904655541cb97a935e4bf930207295d51f4c73e555470b41e87ee573883697a92de4569402556439713f877a37f83ea04b8b1220a8e9a0b1c37e1cd94c104bcf9e2f2907a1fb8b9e2af8b120c6882a0df94c645f8f4e1f592ce4b592da53491ba1e08eea44a953e763875e42d87d204b94d64c694ce3418db22448b4244d870a28990da0b183952c4c37e532477b0e083ea0648dfe57d837e5398fa241e873e57293121de92aa2c48b0e45aa2961ce95e537fc3ea37f900e4d5c38258b500f37f900e0fa81920e096361cf935a19493554d6d5c61f79076578837220d95466f3a7aa568845311488bd4d5c3725515347296a29d37fd00e0fa819237f838258c873e57088c60dc9702194954137fd00e0fa8dfe0e0873e4d1873a0dc935354c88c654b534741e87ee6f383fa194931620692de3a6915a455d15622f531797a88025644dff0e08dfd4b1cb3e005a8a537fcdfe19483ea064854d37fd00e0fa81920e0907a1fb8b9e4c595e61cf95ca09f83725529bce37f95a5403c3ea403837e1948279) (ReplayFast.packedGroup 5 0x54f9d8e587a28e58041cb0df81b2941906a2eb99da1cf83826f3873a0729702570963214495ed072c73e1169bce0e0837e06c88da2eb99da0b1873a0b3926a8b88a5a941906a0b883963e7847657395aa0c695d250e8f6657592aa2a381d222ba2be0d690420a38b8636b892e072431b0c68f9e2ea838254f95d64d7a4264b390ee4aa91ba0ff875a1a5834511dc45a2eb99da6f382c61cfa50641a873a23682e20e5a5ea4b7915a500955a14495550b8d5ca57995f60c68fa23b185fa55a41b32eb82ce49a99da94190de9dd88ce27aa6e61ce828e0b8a81a06c80563058f8a4a342e30b3873a4378bae9dd814649aa6e667688ce941906a1cfa2e21169e3a4c388c22038dca0c582e25c084761389b6e1449bf9138e7762eb82ce49a90de9b982662eaa5ea18c92cd11dd49e7179bfe6909b726e9a6be18b8ec677c84367d942e355b881a4c383161cfa7762eb82ce49a90de9b9873a78e8dca11688c213f82669c9a50641a99da8b882e211d8ae63c444770b3a7769c990de8b88a5a941906a2ea906211d8d3e50e90b64aa92c222b915a97a940267e447711d99f66e79b8e17e8cce2fe44773e7a5ea42492de4d49a090b8c81a1cf880e296866a2e982e25299bd66919b767009ba617e862e1aa42e319a82e26e29b9a68185fa3338b050b8c66a34f881a0b88a3e3d99cfa4b0862e456940267c42e32069a126ba85fa5008cce9e6429304b837e0e08372014845a3da90de1e7829266999aa41e8d3e0b899ae42d92aa22ba5ea1ce995d0b8d9a6437879e11699aa34f908a9258be66a3933e65d8a5a665a3e624489a636ba2fa33399010a4c12e0e08f6a0df8372014845a1ce9002987873e51b82921f19abe0b8880e223a18a3fc8a1d0b8c29204b845a0e08f6a0df8372014873a400873e51b900e0fe881a0b897027149c5668e92ae6c442e31ce9002a068182116873e51b900e98790de1e78ba60b88b9e13896d21149b090b8d00e437879e1559c426c58a62a1c429304b83823da837e0dc8052400845a403873a1cfa61e0b390de1e784fe78e930e55b8b720c58b7e0ca9ee62f78f7e2cf890e0a497465c09bee1449c550a4c81a203946e4038ba60a48b9e3d3a3c26f987d670f42937109bca6da9c5a8ac90364d2405311686f22eba5068b899da41a8a5a01494b25a5969a5a791862a6968a50e968d014e50641a8bae676845a0149ace0a482e211d94de532a2d252f94e620a9aa511dcf5e0b9a2ce2eb99da))))) (q (q (ReplayFast.packedGroup 4 0xdf812e014829206c83720e0827e550828e1ce95310a3cbae676954a11695461cf986e941906a20da5ea4b7915a500952109fc45a0dc81b28b88a5a2eb99da437a7261ce827e5c0999a66c99b6662a5ea3f28baa4b38efa475a3c67c8427f1cea7769c990de11683721cf81b261ba50641aa2e209f828e4b699650a3d28a437883697a92ce4b7878245690b6500990509fe7769c990de11683721cf986e8b88a5a941906a2eb99da66499ba66899822e98d3e269827e466927642a88a63a08cce643427f34f91d61e089c6072e72a51841b3941906a2eb99da1cf83820df81b2072827e57096320a3873a0fa95ed0a3c73e57087de2eb99da58c959e20f845a58ba50641a86525c0a5ea4b7915a51a956509fc1ca0df81b2941906a2eb99da1cfa2e211683820a382c61ce88da223880ea06827e8bba18a36d9592565851256342c70e0837e06c81ca0a3873e11686520b195e257195a21f784510b1d5be19483820df81b2072828e941906a8b887ee2ea93164b387820ff8efa4f59f210a3e50641a8bae676873e8b88ac2116895658d8baa0a3873a0b8428f4bf95a629686520fe95be289818222f919646691e61e0828e5838d3ea1c8ff65878f9a589428f) (ReplayFast.packedGroup 3 0x2e8851101bc06e3b844773e984751d7cfb634c475b2b1866d0face3a0fa46f32cb9ee11b2c062514465b3f186591aacf523c5469708692e519ac08e6d4422f15f822e47c463329791f518bd07aa1c455701a88e5144d0725b444e342196a111dc84e42441e704a81e50fac53a3624397033a0f50e0cb461da437f2eb84fa04ea7890dce28a9e243471b286ce14940f736c80f649b431b0b5887a62c42e33719c250b1ca362cf4293269915503ec2ce27a80f904bcfba37e405304b8382014909e692828f9418f6909fc82e41c92ad06cd0863d5917a3c68bfe51c40530dc8382)) (q (ReplayFast.packedGroup 1 0x213c26652047ef8d99a7e52046af1ab8bdd1f7c5da4fe883e6be47d72a189b22a747af2eba4d205b8e024c1462f298862d1dac08e71a4513) (ReplayFast.packedGroup 0 0x8db05d8bba94348c320d8c31))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,23130349700),(3,27425581706),(5,31059431062),(6,7154040715702963204),(15,105667),(20,29),(22,55139495),(27,4124415236532245),(48,4511353887800238223),(52,55399466),(56,11548249968366105),(59,5857215542374697988),(60,9293627408785417),(61,605636317347709594145328),(62,3500504126088881297),(65,29712019103),(68,7047339143139972),(71,26883465353),(72,34288787103),(73,52260007),(75,4620673727438872226),(81,15146926837925),(82,8811239545853579),(83,27702433451),(92,7262022822600847),(93,53565584),(95,50155151),(100,13012316271240),(106,6838846670840452),(107,3717134510257938052),(108,8988883556861090),(114,6852974309979490876),(115,1968079205579958332047),(117,6133578140294794),(118,20438913609),(120,14179607584911),(121,1838984329988415503),(122,2996110820121608),(137,23795670665),(139,16452052925583),(145,34426678943),(151,34426681015),(152,12252776573075),(154,5444222416819344398),(155,34288006815),(158,27959045262),(159,4477013257379369),(160,4638583196686066380),(161,17211733940890),(163,34397530128),(164,22962928652814),(165,4602273061310914210),(167,9024132887974069),(170,28501422229),(171,17349171300977),(173,1035018993425958576143),(177,8669814729813135),(183,6838365632402564),(184,11760318273576465),(186,123600),(192,12528190827145),(193,16933228982933),(198,3501244098625221252),(206,6597816280586419758),(208,20217631886863),(209,55933621),(215,4403831275886256189),(217,34279874207),(218,8354667478227141),(219,17626460667534),(220,8811239950620816),(223,2180560058135082256528),(224,2310249450925222425),(226,20075359784997),(227,20217631100425),(229,4186670233060135433),(234,16315023723145),(235,8953355323399339),(236,524607676662008246438916),(237,5316783586016496644),(238,32123213479),(239,53560976),(240,10280715587439108),(241,10280715588487684),(243,4403690527253647421),(244,45154860),(245,59857061),(246,61171877),(247,62220453),(250,12885122160547343),(251,10347922430381574),(252,27835833483),(253,10351220965264902),(254,25550470809),(255,6849983777411741756),(257,1144918902468562336425092),(258,24473325190),(259,30917876903),(260,30915776134),(261,30917873286),(262,15829952974470),(275,13378805574973493),(276,8742555905583),(277,10492233332577802),(278,253),(279,2002452160196910598),(285,2310315555570870810),(286,12805221734031),(287,34426674847),(288,16103756617354),(289,31455795371),(290,16105367754378),(294,8316454741559341),(296,4295746327954907708),(302,7402349203902102),(304,2365749203880813099170),(307,8988677403673762),(312,8988814832395426),(315,8177296181584425),(317,17626477220583),(321,4403900197238269999),(324,4477020377225788),(327,62738063),(329,64072340),(333,7258857692533897),(335,196477),(336,13449243307580975),(337,20218434833935),(338,4403831274281687125),(339,1182883747260702946863),(341,3330936772472681533958),(360,8354667072948872),(362,615269892928667456131388558),(371,2787442124183145030158),(378,45113873),(395,4405822435384846),(396,11687544348774980),(399,8174891275718697),(400,23533269548),(401,8953340531892252),(402,2805926620675386122255),(404,49114783),(406,16937804199605),(407,13689750181400079),(408,32812922551),(409,151333),(410,61186757),(411,17342319852084),(412,16654588274322),(413,923383871759411587599),(414,16655125669522),(418,8597929985124405),(421,45162121),(424,26881365641),(426,34022745778),(427,34401496206),(428,28361698446),(432,64317079),(433,16040147130565),(434,20080191621641),(438,55937205),(439,215893),(440,7755226541025957),(443,1660426739395105288),(444,60378775),(445,32126883471),(447,10915891057019926),(450,4512342183276079),(453,16933229002423),(457,25682597543),(459,33200629415),(469,2364612604068494342203),(470,33871718461),(471,9024617007117987),(473,9024756607212236),(474,28103221386),(476,31319215759),(477,20493313791503),(478,28104808592),(480,213885),(481,31192879752),(482,7755020111804075),(484,27295046827),(485,32931145362),(486,13081982624938),(487,28507678796),(491,7508316918984848),(495,2328621563323487967386),(497,17487022103726),(499,12804953034383),(500,34423820439),(501,14252495429279),(503,4512342868260911),(505,4421844090103093930),(507,7473132551356057),(508,195405),(509,4477020783278135),(511,66418357),(512,26267918590511),(513,13449243308617247),(514,27432919177),(529,63299305),(530,26268053337143),(531,21380796437),(532,13449243306260015),(533,2310320022336858655),(535,1182883854808692582943),(543,66940591),(550,11759356200902175),(554,131283),(555,211839),(560,13449173378833975),(561,8744173071925),(562,4477020377225745),(563,34154317457),(566,33610356880),(568,11406618723912196),(570,14248599954056),(571,32805067465),(572,2254834587440967422636),(573,60140237),(574,9024132753756357),(575,14595962014340),(576,15695473642116),(577,15696547383940),(578,196407),(586,552311035014836609576678550),(588,15833180768905),(599,3027142627265470812689),(602,3680997613063395356),(604,8671395412546198),(612,7332395197472911),(616,14250076356249),(618,66940575),(619,66936479),(623,4511847916963993754),(626,6415932217642524),(627,22829382801988),(629,1797563733255742670543428),(630,41756302),(632,17349582624453),(633,17005177570466),(639,24607800986),(646,11759150178276422),(648,11759150178276366),(650,310085877600426506040401422),(656,4440037300725428873),(681,17624996367573),(694,11970670340647492),(695,8809037428513439),(696,4259575350338576956),(700,52502153),(701,11969020535539732),(702,29583837332),(703,29583829657),(704,32805062804),(705,1182847403522725803568),(708,8707133160381090),(709,3811454284453059009050),(711,14177456430726),(712,7588219999861902358),(716,66970319),(724,13378874294458428),(726,158763969405764287012009438745),(727,1797563733255189152696380),(738,45125676),(755,2292234433945442889),(760,67213969),(763,12885191690591278),(764,4259608950401489578),(768,13449174319686254),(772,2310249450124368401),(776,2179928567371789265456),(778,17350253193396),(780,13449173378833982),(783,17557486929058),(785,6867997211833180208),(788,20218437193225),(789,17336668012060),(793,17625263749333),(798,4512343793888816),(808,31333393558),(809,17208109800090),(818,4620674419475448994),(820,17338552350748),(823,2143214871364120891942),(824,213845),(832,215833),(841,23376050819604),(846,1003044957732716289269384),(852,8636282440346274),(853,8988677133917858),(854,32140284616),(855,4566174034208326818),(856,4367980190407951522),(858,4566173758384342178),(861,215881),(862,28604498475056),(867,4566173758381447842),(868,4367838968524921506),(871,16524544678060),(872,17349582624940),(874,17626208790716),(884,12886153900104750),(885,4602057618635701902),(890,4620674075600714914),(891,28391767314958),(893,4602202692574348450),(895,4548088989790607514),(901,16449637537418),(902,67215565),(903,66942639),(925,3396456692783410879024),(932,32806906516),(934,1182883747260702948399),(940,32805067412),(954,2310319200393269815),(956,1755833985930919228562),(957,3534861738951188963345),(962,16524545215688),(963,4186670920545378345),(968,17626206939836),(969,34289608370),(976,8918857738975413),(984,25146768911),(985,26130208037435),(986,28491950096),(987,2356327461936969899682),(1007,1182883855148264742959),(1011,2365442813545666369577),(1019,3396511158398368111121),(1022,34426681007),(1028,130773),(1029,215863),(1030,34291945653),(1031,17626207213756),(1032,23380213668425),(1035,16935916498087),(1038,13449243308649582),(1039,13449243309435966),(1040,13449243308645438),(1041,1182883429430837669417),(1042,6885977045511994415),(1045,16518356490407),(1047,9024756339007135),(1049,32124522121),(1056,34291968188),(1059,2292234433139597329),(1062,17419645319341),(1064,14311925762056),(1065,4512334934207001),(1067,203559),(1068,276136600307031751799606276),(1070,4620283948412502069),(1071,4584536207063547423),(1073,203529),(1074,207625),(1078,207631),(1079,105105),(1080,6556273499461660),(1081,28398357115959),(1082,66431636),(1084,22279223282185),(1086,201509),(1087,2365369207839256508457),(1088,2021313870666157583),(1089,4438945140729261201),(1091,131325),(1093,130813),(1094,2678969353654309),(1097,66445969),(1098,217935),(1100,196431),(1103,211759),(1104,217903),(1105,221999),(1110,222017),(1111,34423027913),(1112,16383071575697),(1115,2365587071120497211400),(1116,7444104811786046486),(1117,14041896522889),(1119,26268053304887),(1120,28096681609),(1121,55941777),(1122,605636478632801317969425),(1123,1182883853432964804127),(1124,208751),(1128,16731107859630),(1129,11976529173532),(1130,4294018440998767758),(1131,1034856863838970322959),(1132,201541),(1133,12388846812700),(1134,213819),(1135,20304695940),(1137,8735306836511),(1138,310019635234688427328819737),(1139,219977),(1141,213837),(1142,4088820295309897),(1143,217933),(1144,5931248489339068464),(1145,211791),(1147,13484425785931823),(1149,11687544483519044),(1152,15212555105970),(1153,123593),(1155,219989),(1157,539384709942891189391394),(1158,199535),(1159,208745),(1160,12530075127439),(1161,32257417265),(1162,10915890115400217),(1163,1016519721563463126084),(1164,2255783218302982729),(1165,4402140498267818132),(1166,67218128),(1167,17555741596381),(1170,31327609516),(1171,34549107862),(1172,66428617),(1173,13081841052814),(1174,27421125264),(1175,16933216391815),(1176,195393),(1177,196399),(1179,11760322838567497),(1182,8671395410422921),(1183,217969),(1184,13449243306257967),(1187,16798209906888),(1188,34274623129),(1189,34426713278),(1190,3811562971044052508237),(1191,27425592964),(1192,34291180270),(1196,996765215220675970566755396),(1201,16933222698646),(1202,16448428265094),(1212,8671189247024295),(1213,605636479971938971951630),(1214,11056284543244826),(1216,66970287),(1218,13484358689142844),(1219,12047289496209),(1220,2337862703464752175778),(1222,123605),(1226,12956454058762285),(1227,17688875600008),(1228,13414057041754153),(1229,17688741360273),(1230,27419549839),(1231,130811),(1232,27835839121),(1233,11765957433004558),(1234,310076349532959159538972186),(1235,2365439468552647383625),(1239,26267915427387),(1242,3753621669412905005),(1243,3802339598388453743152),(1245,2310248831649078801),(1249,4294054382359633578),(1250,121509),(1253,61170341),(1255,64309897),(1257,2198555455845058501162),(1261,13766353039497),(1262,23395376777),(1263,7516303142908367898),(1269,54889103),(1271,130750),(1272,62750375),(1273,66971880),(1274,17349986081484),(1275,66970289),(1276,9023586195264049),(1277,1568980704744424811825213),(1279,123599),(1280,11267810344335401),(1281,4295746323644473904),(1283,34423825127),(1285,16313948112969),(1286,67232401),(1287,17487022115502),(1288,34288793247),(1289,310080955790626680631388362378),(1290,529875341137308909849092),(1291,1035020967604187580937),(1292,4512205958834713),(1294,1966888563879658430029),(1295,524930602805904386298886),(1296,17419637986458),(1297,119504),(1298,14180014431878),(1299,4758337853920645636),(1301,14589103514756),(1302,4331879097008464015),(1303,7259960828305030),(1304,13378666927266364),(1308,66970350),(1309,34289607369),(1310,8811239546378389),(1311,14457709079686),(1312,21380802696),(1313,17557485631676),(1314,4512343798345261),(1316,3027304756852862243336),(1318,3375143379526818927),(1320,3826312857559310479),(1322,34409627289),(1326,8918925657080994),(1334,3534861809319665492015),(1348,14592727393417),(1353,53552784),(1359,106189),(1367,11759356201950737),(1372,14454487854217),(1373,106701),(1374,12389946041481),(1375,7444458926604319761),(1376,2365477573230177060911),(1377,17546996429457),(1378,28501420683),(1382,45164176),(1391,25140474510),(1398,4223477350927264418),(1399,66942623),(1406,34278031001),(1409,1804118820303951909),(1412,2365587074143080468541),(1416,28237721238),(1418,16378903742094),(1436,27832180383),(1452,7401247537959558),(1453,63285905),(1455,11688991352199753),(1457,3501490389229839492),(1458,16864779537033),(1459,8318658068973723),(1467,28501420679),(1468,28501427861),(1472,32260022326),(1484,2365368783148572494345),(1516,196465),(1537,45152300),(1594,23123268745),(1596,27425592969),(1604,16933217178247),(1605,23932512403),(1606,14680278366460442),(1607,53565603),(1609,3392911073873251365),(1610,1737170469839078444068),(1611,17209453025452),(1612,8811305308611754),(1613,31320526479),(1624,53551239),(1627,6415877752827526),(1633,2143215219699798538288),(1647,4295601049061874729),(1649,9024618894568124),(1650,3027305320353377849926),(1651,1737170467761924885000),(1652,1182883432319745286175),(1653,171849),(1654,130780),(1655,185097),(1656,1921456566119264700936),(1671,11761422350195247),(1674,32124522118),(1682,123537),(1683,1755617073029946302505),(1684,130765),(1685,2199422118674351553584),(1688,21381067406),(1689,2254798523317816975932),(1691,8882986311865036),(1692,529875304121149771747844),(1693,53565575),(1694,11840162641937),(1696,1737170469835320349221),(1698,1154492870975979347059765),(1699,67214993),(1700,3970570573867480747),(1701,30920232591),(1702,1182631125462369728560),(1703,3753161511290544648),(1706,3811562971044455161421),(1707,3104080830913861660),(1708,1736990112672209195556),(1709,7261747937353353),(1711,4584116066933333588),(1712,2310319823025371184),(1714,1003045318232823505166479),(1716,3826243863183645724),(1717,129777),(1726,26336755742768),(1729,31326310597),(1739,34426680991),(1742,28486707228),(1745,67215049),(1752,14317311563400),(1753,2180397364773504753796),(1764,2292126543291641391),(1768,3396511228766843854895),(1769,3771846210603000457),(1771,3391712454533980680),(1773,13456871306097726),(1779,25144671897),(1780,3501068108042411657),(1782,6838846670838916),(1788,26745981390345),(1793,7297003184537238),(1798,34274623118),(1799,3392909145705292296),(1802,11759356200902161),(1819,3396510735975716249641),(1821,3396511158398374418992),(1826,4331880749767168174),(1881,188203),(1888,17271987721866),(1889,10281058111080964),(1891,105161),(1894,17626203261628),(1895,4185614698131509797),(1898,67232457),(1900,16524007542949),(1914,2253678104809418547208),(1917,16933231366806),(1918,32123738283),(1931,20438913670),(1932,25144671886),(1933,2143575159334322085929),(1934,25144671889),(1937,12599194104974),(1958,34288819387),(1965,21380013195),(1966,8949980403936398),(1967,4185966406041653301),(1968,7335808485148892206),(1969,4618312934497517621),(1975,16524276779208),(1979,4620287392188786801),(1981,31317642895),(1992,64072388),(2001,4258096021861596205),(2002,2180253249584195723309),(2010,1913118077396995599),(2011,1182883608859946286094),(2012,67238608),(2021,3392910653373043239),(2030,23123220505),(2042,1737206710017479958566),(2046,2199422119911302156368),(2051,4185967233640484909),(2065,17479759379519),(2073,4367980190405057186),(2080,4258096022131628091),(2088,1755436854615883403814),(2110,5378642594998538279),(2111,8882917590800497),(2135,131323),(2137,14680627340163132),(2139,45146673),(2142,4566135199501735076),(2166,17548748608671),(2168,6414433838246534),(2173,2199422119913181192254),(2180,10351839440555526),(2182,2180469699157761759817),(2201,67239614),(2202,16524806543015),(2206,27419549834),(2209,25543128217),(2210,33612211339),(2212,64309909),(2214,17626476174523),(2215,11759150178275854),(2216,67214025),(2217,17626474052795),(2218,27836125838),(2219,16383071298190),(2221,8847113526539938),(2222,1088250721305268557792410),(2224,8460704180427947),(2226,123612),(2227,33073499286),(2230,57774737),(2232,109264),(2234,201515),(2235,8953355317894287),(2236,6836922120737924),(2237,189263),(2239,203557),(2240,23128776842),(2241,51730597),(2242,199467),(2244,27432946341),(2245,6993530644792889360),(2246,13764315332124),(2247,16318114931866),(2248,2328621563323487983770),(2249,174925),(2250,6697975103970989),(2252,64317605),(2253,47270445),(2254,51734693),(2256,199463),(2257,129744),(2259,63289552),(2261,16524813650120),(2262,16933220854919),(2263,15696548432516),(2264,47802393),(2266,11757088458445326),(2267,62236869),(2269,8283473964521114),(2270,12674015932998184),(2271,14679866991487556),(2273,23124582538),(2276,2310319198106840621),(2277,3534680502528812543513),(2278,6838640511356036),(2279,4402950081741118000),(2280,32936921749),(2281,17626476148383),(2282,1797563733255743338486340),(2283,3848456388410145284173),(2284,14041896525444),(2285,605636479971939107771462),(2287,30655221957),(2288,1182883608859946290238),(2291,3627906667493790854),(2292,7444423604793548302),(2293,28507736741),(2294,8882779749193841),(2295,2365731541876997990580),(2296,13449243309407287),(2297,34426713326),(2298,66976494),(2299,22967089928777),(2300,32939020485),(2301,28507738309),(2302,33191962760),(2304,8460704180426383),(2305,16383207118025),(2306,23123271300),(2308,605635974511324186832409),(2309,605636407630808374082574),(2311,3396510735838278869039),(2312,3876132708717081),(2314,21381065743),(2316,16313948932740),(2321,34288793263),(2324,23800393865),(2325,31452649643),(2326,67215563),(2327,9023791841501359),(2332,2236207379969595496098),(2334,16507719671324),(2335,6147422235541944380),(2336,11759356201950734),(2338,13378874296015405),(2340,6849983638351935547),(2341,67211921),(2343,7498501159395565616),(2344,11759150178277902),(2345,27418236041),(2346,8811239545847443),(2349,10915891057026070),(2350,49888915),(2351,25550470798),(2352,8847524773337796),(2353,185125),(2355,14179603914374),(2356,57780869),(2359,15212555105962),(2363,8460704186473646),(2367,53550729),(2369,131285),(2370,28501420690),(2373,31326309001),(2375,23128252554),(2376,67215053),(2379,28494080647),(2380,28501420681),(2381,31455796395),(2382,1182883430601354148919),(2384,31328406153),(2385,66431684),(2387,6886012574018337839),(2388,32123213455),(2389,10280714513697289),(2390,16103487917711),(2392,27416659985),(2393,6489131755068493864),(2394,6489096157701104168),(2396,32123735686),(2397,10351839440555529),(2398,11840967948313),(2399,8989294796833954),(2400,31318429318),(2401,31318429321),(2403,30915776137),(2404,24473325199),(2405,32125836455),(2407,30917873289),(2409,8385998717784711),(2410,2199312272102498311302),(2411,31320526470),(2412,8212340430670980),(2413,5280754788997532676),(2415,31320530087),(2416,31322889383),(2417,12459439568920),(2418,61167781),(2423,17205151221402),(2424,23123267204),(2426,51304528439),(2427,55937172),(2428,2272739523787130741894),(2432,32938495126),(2434,8916104796272287),(2439,54345361),(2440,3396511228766843607600),(2441,24607800977),(2442,17479191262748),(2444,57777865),(2445,605636407738426430880816),(2447,34409627278),(2448,25144671894),(2449,2272739524612303164548),(2450,14679317233572426),(2451,3283766948358286364),(2453,25543127694),(2454,16040145816196),(2455,3826384879207649412),(2456,2254040225876890908720),(2457,28360124552),(2459,6837678436328070),(2460,3396510735975717298221),(2461,123597),(2465,2310249041695897648),(2467,1182631125187491821616),(2469,14320664629831),(2474,4294018922169850510),(2476,14041903603844),(2477,6021283025603812881),(2478,17349582624945),(2480,14042574692484),(2482,10464725373572),(2483,11839088900121),(2484,17349582638796),(2487,16654587996818),(2488,32528492181),(2490,2254760801819425822765),(2491,28233522343),(2492,11978433175174),(2493,28939235648550),(2494,59853461),(2495,4620602260527876796),(2498,11267811954944560),(2499,17626459364519),(2501,14455561596038),(2502,174927),(2503,11759356201950751),(2505,55942801),(2510,1885177719484501546116),(2511,11687544348772369),(2513,803616175558855319504329290),(2514,26199316789296),(2515,9020693538703409),(2516,16315023724741),(2517,14588952198684),(2518,66970257),(2519,4546884941442751004),(2525,55939729),(2528,14039194287644),(2531,6697905579187885),(2532,12530315181596),(2533,12875151531693),(2535,16521150620188),(2536,16513104887324),(2537,28509049029),(2538,8882977832499249),(2539,4547101556921633308),(2543,31869745365),(2546,4295532332011577002),(2548,17479191248412),(2549,11759151923371590),(2552,6637505421474584656),(2554,2142997639541859570193),(2555,2365441970768929155664),(2556,16383207119502),(2557,13449243309431870),(2559,6849983777409644604),(2560,8883330581113012),(2561,2365367375774905291281),(2562,34291180207),(2563,11765270238237710),(2564,8812479994763946),(2565,17625267687113),(2566,8949360850973326),(2567,17350251357876),(2568,12390349482628),(2571,64309892),(2572,2787442124183280833038),(2573,17273598334602),(2576,4619863110059090543),(2577,28367202948),(2578,31320001161),(2579,15829952974473),(2580,16105367754383),(2581,6556824359481992),(2584,2364720687567690043964),(2587,14179603914377),(2590,1182883430601354145311),(2591,6039335844072684591),(2594,3396493143999857844241),(2595,13378805572876348),(2597,3746602165178009931815),(2601,30922333351)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32361,get4 s32361 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32361 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4880e57187862d795d2483d2ba194920d4aed2ce014a5ea55b520f014838653f4b5f0148dc91e1c05257295ce5788d3e51892be4ae920e49f8b5e5eb978a53a97a2144860229f8f065e78e824088cc61e19795518c05254c94626158f0663655e30148bab62f965a610879e2318ba9573d5ca01495ce57492ce2d797ae58e8f9e21295d71ce978d2d7cb5e55055d30148782072953229f951d2d7cd3e2e880521ce837a53e951e21794fd072cd3e1e081ca2d755cf0148ba72e99799572c0520bc8b59571ca3e3f4880e4228052427906a1ec98e24d5837a5e995ba59986526f39702570cd4e31e55bb42783864d555b77029ac67109abe17ba6728bda3ed2d7d1d61e08b5d065c19618b4fef36c8a723fb553334f8b6140ecdb229c8fee49c927647988ae1e0903aa238b1a9f554c7531837a0e1967d531d4c60dd953156ccd3e4b387822d84a3f4258a3d56ac37a5474a3f56a8052427906a1ec98de42298e656c8a3e315d7aa1949bce61c845260b4a3f56a873e014908a639884242798de56a906a1ec881631590de62e873a61c8f4e114982e18288ea632a87a28f9f6d56cc0521ec880e623882a1cc987241197d9315c05231555af20d884265955ab4258052569909e41a87b2637908a0dd97aa56a805242298e641a8386546870b1949e3a61c870a60b55ab01498de63983765ea87b26238fa620a80520e1951a98790de63298ba36c935e29889a64a692d6465912a22f926e28885be28fd8a60608a3d569d09659a559f0708a9a54a471b56796651c5c71a1c555a30dd97ad567c052565c3765e946ef2e586ed564c912563cbca3d3a39697a556f0e1951d55ac386546555b2e887f5555cba21e755470dd9545553c8425e155430148b5954aca4e539cb6a2f654e3028845d537c06210f894a96d86c9523c0260219a89513d44e52350b71c790b5239cd8e23954d71ce80b65ac54d3086a86d11bc3a26f69eba11b888d523e1aa7828946864517704e9175239c8e635a81754b9d48e4b99fed51ad46a96f43af32d858a0eb52ff4bf9f42773843e83654cf1cd993551ae5820329469532c05254254c315c862152fdd660fa511b10f911952dc01e978531704e84c68c046f7707931607c9e7908bc22e1bd54b3083a1ad529c05253d549f01498294d5c052545525f02c925d49ecf8246f927a4d5416b1238169525cb725b3548f4b9824a7d0505b3d5a3e615e905951fc052599546f01497d551ac0c6588546786f8e2a870545f38d8e4e873545302f945d512c0be512544f513a1962529e05513c93e2509e0d50ec1f20808005337ccde50e842610c9d7950edf7e783842280454375f6982e0f99871092c422773401b09280193f6cfda83952432a69c89469e47a60a4d4f3539241052c14e6a48149172d1a617585ca53b54135469072547446f11ba2f1502c3765ea53fb307a3dd4e0c4c677e537f251944d4dcd78606194f54d9cf963d787414d8d63241c962d075c142075535b8f5897e48e5357045991204753538c2a0f94c5c20a6eb4fcb32a8fc94c1c4ae86f497702d807608d89754bfd2fe75e84427df52ff10e843678352e76ac84361079da12aec9362ae469712386954b8c21686b52db146a2114abd0fa45381fe18152a707f9565160c582970511b25191194a2c7ce95681d60cca37549ac93624050ef25190ed491c94a31386ca931a569075c586075524354585d660a522701d823246f4f5b24d8cf908bc5663a9822e3d6a2ee32ba3a5238c56634788e1484c0a207e819d46cc4da8c148e312fa4550fdc98a42a811e3e09911000d242491a34246c83f600088e147cc48e489500f02b900d455c98a455517b24d811545ac0b642a51671cea5ad455ce9640150ef0198c4a434d44e677a56942dc7222cf497746f811625d947d42ac07608da5b1424c5023258cd6487a895192c1f61925063389a56540dc426197c65e43d8389403c22a04550073279db1400cc768ef4ff753b963e03697c53fcc4268724fcb3e0902d3eec37a5e94f5b28ea4013d4c60e05d4ee78d0a31501bcee601b4f1701da6c93c4c1ba221a63d3b8e62a6248836616462712386253b1c38659b4e7339c882220f989139cd81620a9831380e8628724d4f353860253d4d4f1778d4d37eca7e29d9505372c3865424d8b591838653d4d4f17494ed351cbf636c8db660846af0b386ad348cd22a144d3362f98aa29798cd341c186543819653d4187061818a6084bff5e6979623597a12fec8d661e4bf7638983236e98cd2eed8be23598a9052c14a1224bab1ce98612e9c37a5424b9f0de94ad2d8cba29ff4b5b2cb94ea0e196392cbc37a0dd94ad2b9d51e36d94f525ac96a60098b635398dd25ac96a6018d4662e496b35089691e4c7928dd4ac72a78f691efe7be1ef4a9f3e783810dccac20dc4a3f2ac824128cca6a287cb4a3d38a1d289ca6250e4a1f36c89122d649eb194880d26cc5d2a0c49573718a66063a41524be87e92048e7011a51d) (ReplayFast.packedGroup 6 0x1498be5f798aa072cd3e17e8a7633381ca927444f43780523e788422d38a9a9c98bda2da8b9211395324aa88ae97a88024108dae458873a604444f01498425f2879e17e8f0622f92621134b4f3e780522d3851254c93325f34b4f01498ae5f28db217e9ac1286c73e20387b2286908a01482f241a8cd23158b4e547962e54295b25734c570148c566394b4f18080524af97ae62f83fa2d3881a35e52bf0bc92be180805231e95d55a2c0520bc968a5eb98be6339bce4dd98315a2d5fe4afd2be5738b4e4b355ff014979a144979d334c05241a837a546951e542884254c92c2456903a22f4b4f29f81c9286d08a1cf880e01480c241a87b21ce95fe3348a1a2d3962d57fdd8e54f80c26f39ab656f4b4f01495fe5eb4a1b2ec8bda2969d8e54f80520de961e53e951e54389123e7884236c90424b392d61e0912a2868b4e1138efa3c18f6a0c385255a1d862411987d2bfcbae2bf56830de94f159fc0524ea567b01497a159dc0525e45633014950158bc05253a56270149795587c052541561b36b9161583e3d249c560b2f2a411478ccce47880e1153cfa6153560324286fd14fc53e9ff47bf2b087bd528e55292f4ec792e96c528fc05217b85da5f848eb23a93551f5c60234f8a7e74f84e673947875e6a4925e440c31e190de030476f36c965d030d08a014876e54795ea42280521db951e28f8fd21f5880e1e18bb20cc838654f80c259b476f28f8786014906a1ec8f9e3b1876e52895ca54f946236c90424b7915a57f940253b55ff01486020de95f331e978d572c05221088365e354a31db8b5b014873a2d6476f3b18a3e3f487d620387862ec909e41a87b20cc89ea54f949a030c2ce520a28656f9bce3df94a21db80c28b3549b3e7805252684fe28795ca52b860231e49eb3f489e93b1ca3e3f487d6203805242787b24d58fba4d5805241a86525c08c7a0e18d4e6f396651f5d08a1f580525478ec657ac37a5eb4ec7014951e0648ec5578c05217b860253c47d741a909e28f908a1e187d656ac73e5505463014950e0de979d40ec05217e860253b47d73e7946201487b206495e21fe873652687d640ea5ea4b58a1e49f94ae5908fee597503b3e7805253f97ea350903a619549b56a883e52655e30648f9e51880521ec87363b88a1e5939652411963d287cbb20148386763953e2f694fe541950e2968a1d56ac0523538fbe526c052362546301493563ee9356014819223ac38659947874228a3e3f48052427906a1ec8786132880e205863257d949a61597ae62f837659b873a9f495aa60c860a23a98ce29881ca46695e1072c782072946156acd3e01485da22fa6864658f0647998da9c7a726633549b014949a57a965a1ce95a957ac0520dd9799526c05254c85124aa88ae200a5ea526986657c9811526d5324aa88ae20085123e7805257a873a58e965e5918842070860a526904157ad5324aa88ae200851257a55f7014a61e1949e3a47b98be6338bf661d983234f8a62176882e6a651ef01495966188452607463301498e261398b63e78ba239c97a60dd96661ce970223188061fd98d24b38efa9c9a7764759f2263198a2234863139ccf9e014a61e1949e3a631970260a88c66e498d29dd98a1132c0521328e7247b97ae0dd873e59b51ef01487b23e795f65e688420dd965a1cc986247b880557dcf9e01487b254c85124aa88ae200a5ea1cd978e61998122108a9a0709bb654a55f318288e957ad5ea18280520dd88ea5e755eb01483765e14e731328fd2014a61e39c98be34f8c4657a87fa78e980a3688bf61f185ee186a14157ac0521ec989256ecee23d992c245695e1311e61e01498ce2988d3e194a62662498322fd8f661768c4539cc7b213295960148e7256ad86297a883647bd2de45694025f24e73987805262b87b2194a62661f8e7260791ee4d75597987805254c85124aa88ae200a5ea608a62661944cb01484ca1cf9665132c05256580526388f9e62d8fd21eca61e631920e5c082be97a88364b392d24b592de1e0901644a915a2d886fe22f896a0f885be46981ba132824216c8ab236ba3ee628520f98798c626998e2194a6263d782e639c982a371a54e3a692d6628912a8b68ab22d9827a2cf8182a0347874228a3e014906a1e1920e56e95ea57c95aa5eb55f301487b257c94ae54295324aa88ae97a873253f55f301487b21cd95ee54c8ba557bc0524aa88ae97a837a5e355eb01487b2064966e59695324aa88ae97a95e71cd964d56ed08a014956e48387864228a3e014906a3e7873657187fa0e194f254294fe56ea489571c0520e1950254294fe3d995bb1e092b9483c786014909e4d595ba59981923ee47874228a3e3f4906a1ec880e571878648392be57987825749461579c332014919a4b395ce59ba28620695e350097dd573c052200a5ea19495cb5939bce60452bf01498be54286521808c7a618520f1ec906a28f908a3f4880e57187862d792be518878248352bf1ec906a28f908a)) (q (ReplayFast.packedGroup 6 0xd183fe59b98e218095ea63998e234f86fa0308be62f78a8e2eb98aa63687ee235a22684684e636843ff0d189522b18baa1be80c22fd83fe28d87b23ee95321ce95ed28dcb9e58e43ff2e886fa03087b24638be652a86ae0b38bde2068a360748b662eb8b3e3d28f5e40f888e4b3878254c83fe2d898d23c1896a1fe984d463c7b259995324aa88ae573a5ea579880d2fdd66a07298de2f986ae2f78a8e51681d22eba7ae1fb958260b43472548ac62ea8bf6639966e63898ce4dd983257a9bce0d14bf746380c22ea8ac62548bf61be87b20de8c45463c34a0308baa2b189522fd86fa1ec8dbe2f78bae1cf880e5a286526138dc363488c65c04dbf59785125994bf7637966a6328bf652a86ae20681827db8f4e286c73a61c49532b18baa25494ae5478a1a4ff950d286d51a3e780c22f98aae5878a1a58b828e2448abe2d0918e2e6c73a53f4a1b58780c20d294aa1cf881a2038e9a28649534ff8baa2e68ba22b1895259b98ce29989a657a8bbb1be80c22f986ae2f78aae0608bae62a873e8da98da61591ea2ee8b423c1a37d254cbaa2e68ac603087b2254920636f837a5e5978a2b6a5065e84adb2e88ad936fc37a97149532e68ac60308be62aba506254880e1948dbe1ab82ce6f39ac936fd64a59888c65934d7760f989e231985d254c0c29418baa2b18b9a1ec8be64ae8aae2968f9e2e88e221fe873e1cd96523b893264c7965e5959662593917e26989122d088d63d387f64b492de8ed8f023bf8d764568dc236f895203d92154aec6fa05d4b9b2b18baa639966a4ff81ca03094aa206873a1cf98722038f4e6f38b992b1cac60e1941147bc64663990766374ac755b80c21ec91ee0e1a50653e8ac6546529b1099db5498c2f20358ff547bcbaa1be91ee0e1951a58c92624d587365715263030a5063da8b462af9daa4ff961e1cd950e53f8912582520f3e78fa662351ef1fe87360e19fba546948a53f4bab11686fa0308baa941879d2eac6fa2ea8d7b39c98b92eac6fa35e98ba2b491ee1be8ba947bc7b21be8d7a62e919f62f8a9e61051630de979939cd07262f4d7b1be8d7a372c73e5964d7b1be8dc9352c91248b4adb2358b423c1a47e2b64d031e79842231986131ee7825e64c4757f97a52fdc37a27a4b9b60b89566324b5f01498c9287c05263749eb01497a91e1d36241d907a58d471b1b393e51becbb20308bdd191d07a191463b2d18abe63198a263895925c046372e6955516ac5aa16d42ff02c80ba8b342670e19669030d09e03040f717d88bd030c78601480f641a908a63890966378f9e1c680c209990de19498b65c08e7297a984e4b387fa1e0a48a600426701488e9030c71a03d805242298e242598de3e7878659993c24f280c2033906a1ec988a27aa61e43798c662d8ba248397020afa5ea1fd92ce4b48efa1e08d02a238d4a34d863663485269dd82666288b4a0bf463720a8f4e0afa5ea4b490161be863a18d8d024b38f9e2af8b46646958e0bf8326245891a09c90b127ac0f6014878623a471b03d80521c6878703d80521e1909663747871e18fd201480f64f393c6030906a1ec908a6388afe20389ea5e9873a6f3a2e25c09ba657049eb03d878603080520dea2e208d95151e1c0f6014908a63898d21cf984e231870b1ce97010d1c73e20340f7425908a0d18d7a03d8e2241a87b21c2878620389ea43795f527ac0525eb978a58e8a9e5e890de8b88a9a57f470b014906a63997aa98790de63298ba27a870a62349eb2988db2014882a3e9929a46594025f647873888052030906a1ec878698790de20487fa1949e3a25a8da228f87c647b98ce62f8bf6298a14208fa23d204d0de38880521f598be6248c4656e47d743795961cd805261f882a5a197c91e1c05235e906a1ec97ae1e187fa5e085ee1cd805257c478735e80525eb8f9e41a87b25e4882a43795fe1e18a9a4aa8bda22b8b6a200904258697850d1c34642290961ec906a03d880e1f588121949541204c05255a8052550956e0148e220e194fa53f8a9e4ae8f6a52695d22d747d70148d7a03d906a1ec966a58e94ae59b860231e89ea5934347425908a0d187d601487b220487fa1cd956a014956e01483863da94fe53c8b9a4ae8d4285948131f5805255a906a1f5805255b87363e78a1e57147d70d1805203d966e59a87b25988b9a1f587fa1cd96425938d424c2a5e91f5c0f6014966e59a80c2594881204780f601494ae35e963a1ec91625938f5e0b99d8e59685125978a8e1f59df5458c05297a92ce1e09d8e3d9965935ed08a0dd8d7a01480f641a87b2569966e2108f9e437965a144953259792aa2a688ae20090425918dae070952935ec0f60148b2d2e7c0522e74a1b58b9bce52940f742580f5113dd8e60f41cb0de97a903dc73e20380c203387b2286810a42290de014906a07298e662e8c565f698a621085fa29d8cce22f80f646798ca35da726635a7ae2d08961072d0de0148e2257d8cd2113977e5e581ca5e64cd3) (ReplayFast.packedGroup 6 0x2e9cba63948e3a8504ba72e9a121372dffa3928e5e8944dbf38f8e6a88f4d8b3918e5a8944d6f0e59e3667890a1352c1ae16d400b0028499174c5d271b4d3b2988b2e36c927239b46633c6866106bc1c206b41874dc8186063979d214d80e214983934cc05259345df2148db61778ef5216c85a25547931e48489340ce5283648ef23b9539154c85a36d85511f2cd6e36389e6a0543833e887ca0e0475385c875282a4cd360c83e661d4cbb3f89e5d31ec6d23a4440b103840a0498cba94b80c68b34c5762f98e234f98e5311ceee9b84c43103840a307803619c490b48a885a242a3e12fdcd0e38248df2378af52eec0de5244bab1238175154c5524a04ba7389a1251ace5921aca6ed2e7cf4e21690492d3c87609b94a28764b2f2989aa92c1d06e3fb47df41d87dd1ecd0761ec4a5f014a79118cca5e18c41fb07e94e12b1cbae05145eb12385e928dc44243b4a273109061274d35a8c449b30309235254c05298a4587161945123ac56e512489b0868f15205c0c23d0481303090991b9c0c21b9480f28190011aacfae1aa47fb03090811fbcd1e50947d703093111ecc82a411476310c9a711c6d07a2c1427f1f8827d1bed06e28946ef6499929170c42e440455349989b10d8c3160d8444b1128fa620885c236d88524b392d646e91424be85520c5a4291b3c0525eb44e701498e5138d4f6074950d135c5e25f543577b5a10e2b5a145064cba24d240c3014845a1388356064933e1be80c21ec880e0979a4a3d5a2668f98ffa1d9881a36b84d613986ce36b86ee2f78be66a3a4962eb8a5a23e871a41e8d3e8899ad21769a991c6d8d263198a23c1a3ee9c690211bbd8b6607907a17688be46591e66a3a49662b889a62546cf610984e603907a34fa70e272a059139d8ba2878bde6a3a4962eb86ee6298cce5f644d70d5880e03081921ec86fa138a2661d8881a69287663fe9b2e205979a5ea978a5e9978641e8d3e176a68685da14a1a484d67f344e3116835606486fa030880e0979b2e138950a5468ffa1b393561d98d4e13946cf52994ea53f8b320788d0653ba70e17283e64fb9e6d138c0c21be81920d5880e6cb84e2458837a5ea97a63fe876618084e734f907a188a149138c0c21be81920d5880e6cb8ba60de81922cc803e0d5880e91180c26cb933e4de979e5e1a2668f98a66063876236b84e29288efa06c91ea3389daa13946c70de97891adc3865974357116835518cc8d62e58d490d5c632030a5061b3a4961b181921c68cc62f98a9a6768b6e8f98dae1bb8f561be88fa1d983561f5873e8c6a75634f88d61ad47d71cfa7a11bbd8d663798a66328b42244a3ee67599c91b3c3561cf8b2d1b1c19203099da1c68be62db8e968f9464759588d6598447f628a422631435711680c294186320648f56676871a2f98b6e4148dae3a583569258a9a11f97a25ea97a65e592325e7447f0308be62a6a496064871a3d599da2db90523a584f611f9c890d5c0c21be81922f9871a3d599da2db90523a5876636ba5061b18b9218c83565ea97a653a8d3e1918bfe1add07a889464734f8be62968cc66d1979e5df89a617f8e7699292750d5c0c20648be61c68f566768b6e4148e962968cc618c9b2e11f8d4e0d595fa19186ee1ad96522c196651adc6ce2c1838658c43570308be6064871a3d599da2db90523a5847e35393de2d984f609192f26d1873e25ca2c2188835619186b61bbd07a23a46cf0e195151ade07e8029e8214a8d89191c266546463306486fa03087b24ea93ae1c68cc618c98b6191979a0dd8dc9191d9da2dba3e636b93de206845a62e8be62968886607907a176a68d18cc4ce1b386b63c944cb37b91d10ffd2623fd80de595419301481910d2d06e54c422b1fc89d1064c45a06441cb09d9efd064c0c207286fa1ec819263986ee638864608aa496334422b1cf819259b95a21bb80c2072819263986461be84ca62f98e234f87b2987a4962048d3262aa50678e87fa56d8da24d3419303081ca1be87b20ff941a6a3a50692581921ce95ca08a834a1918d0235d8b4e6138ada634434b62e98de61c97aa63298a641da87908ac73e0ff419307280c22f78b722f9941a1be87b20d294aa1ab930e08a873a064888e1f5864657d86311f5cc5663744e7589902259e43ff1ec80c21be81ca0ff8c7a1bb8be62a684e636f9669139c4e650246ef69281c9139c37631143ff03081ca1eca496692a5060ff84e6194873620344e798784e663298a6637987218ed0763ba44e7987864636f959618e98d10ffc0c2072a5069879a4a92586fa1ec98ba59698ae62598b61e78e723e78a32467986219487d5072c45a07243472d086ed072c34647b83465048ac62ea81ca59b98e657a8ba20308be62968a9663389a62ee41cb0d190720d194122b18baa59a81ca0308be61ab8bde2ab8a960608bae1cf98a663298d620381ea6f380ce34e43472b18baa1ec89520d1951a52b951e4d595324aa88ae97a8b990d1c9522b18baa))) (q (q (ReplayFast.packedGroup 6 0x1168a1e3e780526288b4a1bf8bae6348abe0dd97a698798c63a6891260a958e44046ff01498a22d2845a28787c220a8f9e0308bde0dd97a698798c63a6891260aa6265c082be97a958e4b492de405915a3e486fe22f946e10b9d0903ec45a2878052638873e27280fa941873a37041630588365440e6265c04fef03d910d3a5c0526384b1b01d808678482fa7bc427f20da4b503ec9ca03d906a425908a287805263880fa1ce970223198d20dea72654540fb3fb98e228789ca631870a3e7884247182c2231a5ea62298d20de92ce4b492d64b7a2e25458782405912a4568ab22aa86fe22f98a262d83e216f82923a6a3ee2d8818260a8dae46a896903dc05203d908a63840f701497a601480f654593c641a90de98798b6631827e60a9bce989930e62297020c5832a3e9917e03e92ce64698d20a68e9611d89c909fd09609f8a1d03dc05241a909628780f660a827f51b873e272827e1c2495729989562c6918903dc05240c9bce1ce988a3b897021f0a3e24b7915a03d97d543bdeb601550e303490e2125849272750e3738849e72550a301494ed426e3424d44f2786b9f7a12ba0d500bc02e3c947cb00b87c93dbc02e3db4ec700b8ec5239c02e239446f00b846d420c02e9914ccb00b8cc91f5c02e1f540fb00b80f90c6c02e0c641b300b81b1073c02e0734b1300b8b11364c02e364492b00b8929130c02e1304d6300b8d61279c02e27947ef00b87ed04bc02e04b507f00ba065357c02e3574deb00b8de9418c02e8bc4c3f00b8c3d414c02e576504b00b9bd1411c02e95f503f00ba66d0b7c02e0b7500300ba39906ac02e06a4ffb00b9bd937dc02e37d4ff700b94b9354c02e35444cf00b84cd3efc02e8ad4f4300ba2b935ac02e35a4d8f00b8d8d30ec02e30e405700b80553afe75e62e4dab36a9f7e4c1a0d936acdaa12a84b684c4dab7ed84b27d44d831259d712e2d04e5074a3f7e29fca12c9f5d277c0525e648070308da91d7cd820d942b385e83650a8c5da20f8fbd0a0c0524f4403b00e908a3d0a5060ac403b3fd8b8a0a0805200e937a0a883764c842a3014937a3d080c216f82a2425a3461ce88064e4907647193c64e68ebe1d748073d080c20e683a64259ec642e8f2a5bc42a3014937a4f487e241c8f9e1ce93926be880500ecf4201480c20e6804e00a80460e9803a277a64e1ce82a21a28f8a01480c20e6804e00a83a61ce82a27b1907211693d1277c05228f85be00a80460ac8ac28b8a5063b2906a4f189de4ec953e05b49df01492ea00a804655f919622f816e1f887b627793d2982939928fe61e4ec82b29dd96b6461a5064e893c659f906a94e42b3030839a013802a0e982b228f86892e2cb8a3fdc0524f64b8b0e883a6030881a1e6805220a93990a0c45a030839a0e8849a2e296f22eb82812e2c0c23d08c360e68c160e9868a3d18a6f3e2a5050a0cc2e3058bda2f789fa0a044fb1f89559126c4fa126836528fcc36305845a3d1485b3d38859283cc0693b49cb014984d26dcb6e93048cf014980d05dc9ca603403f270817500bc9b600b803e2a688ce4228be526dd3fe00f404b24f9e2900bc02e012816e54f803d268c4d24a7483327e8e19209c34e079464326da31e28343d33ea907e67143670148642590a57a0f4836620997ea20b881e6ab48270f48366194a6264384643190980a0f48836210882a5fa978219497ed190c3d2190978220c88265fa97ee422825d190c3d220683660fe958643843d319097fa6018fd203083660f489a22ac8ab62aa97f26008da225a97f629b980a4228f5687587c21f897ee5f9a29a0a78dae28f4a6f60186fa36c8a3d268c36643786425fe89a26018fd20d983d23fd8a6e6008b8a36c908a6024ff70d99a4a19089a26018fd20d983d26008b8a368896a422a23e87c87c615ea16e8484a3f48c8ff5190c9a26018fd20d983d22a68a6e6008b8a422980a3fe964219090de5f88a3e25a94da2004ffb0d9a61e95e4b8b2f88da225aa24529bda4a0d949a30d989a229b97fa2e2953e29d97f529bc3662e29a4a29a9801268da4a600436760180c25a09782268980a0d987c22d397ed0d9ca6e268980a2cc96825e08366187980257880c20f4908a83a49a353c89a23fe97e1268c9a25fb98061f094f20f484fe175903e400980140fc9a25fb980629b94f20f485de54f97f5400c0c2427861683a49a35a0978226886525fa49a353c89a25f885d629b98063f483d297a92d649f93fe2e2953e6008a8225a9ba1268d6825e08a6e53c89a269e4a6f29b97e253c8ffb1909a7929bca6e9b3964129bd7fa29b94f20de978129bd4f20f498062e2893629b891257e980a20f8f9e4624ff701497fd36fc5be36f8dc93fbc05228787e26134fbb01498ad3d0c0524e34f270e8a4713c6ce2a38da1fd3c5de56108a04d3bdce3a38b9fb63bae0421089e493a5d84e1ed988939dce2638ba23939cc0525df4e6fa10a1528988e6a8924e5b01497b537bcba6847a13238ba135) (ReplayFast.packedGroup 6 0x478cdee3e9a54e4b5912a0149d8e09e9a1e610485301498564628852481848d214c05237b88524b387827639252463d8423d99851424c05222098562198dee21e980e206918a424984698793fe01494fa6039856123845a54f98521779841462d076201848d424c0526158fa6153a54e61092d644a82e243794f930dcc364c342a341c82a1177d06e177418707b81852eeca6a2ee4caf0228cad39de536126470b0198709311ce2a39d4bbf0e792bd0f4cbbe0f4470f1c38c453ebc0c2407444b41d844935dc05235d4f53050918d0fdc2360fd4df310b90910dfc0c20df4d4729a91e132bc67e5234c1332b93f92fecd4612344cb07281ee99d8baa1329206201909e99d860e8fd8c122fea119304d206427805299d910e9eb4bfb030a74d132d206014a67642781ca20183fe304860e2fe84ca17d97c52fec0c28fd805283aa11a1f08bfa6f38d5f0de8bfd2fecbfa6214b4b23591d247f93f640844cb072a67618d805217d97d20d1ca66235834607d84ca47d43ff4818806072909e014a6764ff8b4a598965a595965e29e845a244966a3e78a4e59183fe0828345293c83e46243ff07b83fe0478f5277b41d32a581d229346b701486b5201d09e76a909e9419072014880611698a5201d03299d88061168d792d2c386072480741c80526ce81ca41c909e0148386116966a4ff98ca0de89ea1ab818207a80de5f6428f48291de2358b969cf41cb0149a4a072907209cc45a54641cb69282ea2ab961e01492ea99d950a42780c20a394ae2d2951a09ca6fe2018f6a3cb88d653e82aa0724b4b69282ea2ab961e014828e52b8b4a2a5950e2448f9e4c68f6a2af943256394fa1cd94fd0a3da4a014909e1cf873a53e94fe116951a231828d293cdf229348070308806407940e3eb8d5d4cccff640953272db99314c8c052626531f6739d754c4c2a61b9516f1099da50ffc1ee01483fd3f7c0526294b8f1f897d92ddcb767259ca612c9c9d2ddcb7612a84b673b4b7774584ae73843cf2de8b762e383ce7434cbb45b8fde32e9e653f7cfde3f99e614c3cd521964d7b0148d7920ec05220e954e60c483b20e883e1b3530b0379a9d4c1d30684852fb4c2930e4be9d754c3c4ae12c9d794c2dde276284aa784530712d9f4d4bec4b67734917427a34699d8ed63b68d1a31889154bcd4e62914a4f9168a4d4afc13202f80550edc0a60ed8c511ead0021ea52bb014981d2e3dd462e3529f06c94751eec7da1ee8ded4a2c42e828452f853a07a14ba005499dfe6146a0c1046c9360464c431c18c41498c7061c085ad48dd23616d524b487a37948dc71216c4b0729c960e2c15223014964a0e194f937bc05260e4dcb851a12a394a1391d8c0521d84dbf41883592d3cdee36f8e5637247cb3308c391d8c7ea1ee988d1c2cc4a251876109fd2d2405827d1bfd032123c3261238bae1f244fb42586fd123c70a13e403f123803d121c48e12143671238b4d00bc02e0d9400b1238009485e32a0d951ef6d98365471c48e8ec51bb12398e91efc48e1ef51ab12398f1467c48e52d517712391750f5c48e0f5446f11b8365463c48e4a2477b1238779460c48e8e1496b1238969458c48e64b48db12388d91f5c7d60d9437f0df83652c4cb120d94d9336483652b7cade0d94bf32fc83651f9c7e60d95143123991d440c48e69d4d9f1238d9d43ac48e51e50b312395991f3c48e1f3507f1239181415d07e0d94173123817140fc48e4924fef9d183653ecc48ea0d447b12384793cfe6aa0d94f2b9e383653c8e7960d9481320483653bfe73a0d94e97123a6b1371d03e0d94dc3123a5c9101c4060d94da71239df9368c48e9544d9b123a409363c48e488400f123800d361c48e41543bb12383b935fc48e8c14d731239d81359cd8e0d94d3735c836513cc4f20d944df1378365131c4c60d944db136836513ac4ea0d944d31348365059c1660d944bf12f836511ac46a0d9447311c8365119c4660d9415b0568365185c48e185461b1238619187c48e1874a2b3598365183c60e0d949ef3618365182c60a0d9491b1238da1245c48e369417b1238179120c48e12048f335f83650f2c3ca0d948df1238d99118c4620d941530548365057c15e0d947cb0e187ca51f470b1c28bb21f2c37a03d8bdd13ec32613e8a1e0de8fee1c2c38651f44fb0c883263a5805262d838651f873e2728f0613e870900fc1ee00f46ff48e8bae03090ea3caa5463c886fe201901e0258fb227ba4321f288f11bfc0c27668f3e7c8432703e8e961169072287432301498d109cc0c23caa546766928d03ec0fa01498e24d5947e1168a1e09c83765e9865278e9702527890a5f54273014827243798b509cd47e014988a1bfa2da20a845a2878f9e01493ca4f08b662dc8bae63483765e9a61e63189a609c97023d782e69898b3e0d6949e24381823718a2909cc9a62d18abe2e887c23e78bca97a87f656392ce3c08efe245891a33887824ef8b620c8832634d90b209c88dd1bfc82a)) (q (ReplayFast.packedGroup 6 0x20c8765078d08a078824708e8be5078da520ef41b373f9c9e1a39c85061c4ce4229206692818609195fa1d041870619302422a2662d68889061c1b24c0829e061a6762cc908a3d580c25089a4a58b81e217592063da88fa5879e8623594c906cc4ce00e929e06c45d70148d05133da4a175429f01481860a784ce4ba91264f444cf0618c3e69295190a7d08a3d580c20a78fc27a68de237687e20488c362f78b729778d5213393e50a7c18669282671f09501061c1ee0a781861f885d604841870a780523d59206422a67606c88fa07b8b3209994223878186078863622d9ea1099c29e01481ee1ff875a1cf82650a7c0523d59206422a67606c88fa07b8b32030829e1ff98a62d798ba635a7ae2e5834621147ff99d8faa2ea881118de7ae30f87fe00e429f0148f56481908a99d81b223e81ee2cc80c20a7942238781860788d5e7a1429f48181b299d86360a780523d5908a23e8b320309882621987a61f834623588474fba0d1175d08a175a15e4a845d73788dda211a67617593e5191e3320f693e50a7d2060a745d70ef8d510a7c7c2014a6762cc908a3d580c206c863623e93ee4c088c217583860dea0d22ff95fa191965906ce6764228f562eb8c660a7928e00e81b1230dad2607982260698260d1a0d121fc9ae21f8886233954626b888623380c23e887c2230954a1e1882a072a18e03e952217e88be1cd8f8a3e4919a54ba1821e09432333834a3da88ee54d49af22188ce4f7954653187c20dd954a07293561ec9521233d3de233805254694fe54787c2072951626ac7b253b48cf01480c20b9951a21f94ee1f0951e1e1882a072a18e5458f9240ea18222f8cce465961e22b9c064d7950d230c376221c05252b488302b805521dc65253f478740c81ca1168785219ceae0df48532e892b11ebc0524bb476f1db8e5639a9d3d1dbdce63949ced1b1c5fa469466f014966118cc76e59b43d34c784aa0f4462f1c1a59d127c6e61a281210f4cd8275d436f0a68af90d8ce6a38e93a6838849e7d6431f4028a0a24640ef25190f201980ed08bdd8e24641ab27e8ba9064cd268c996bd05dc1ee2ea412304889ca014822e06494f9048c05208b94fa048906a0d8933e030907a614862e2eda3ea0f48a9a2aa8ab24098dae6129846610983e34b8631048c052048978a46d817606a41939d6836105dc0521eb80521b1836205d8e066118fd2048978a030908a3878be237b866e610831e748819105dc36e0148fd238883624228be2610876634f9d5a9bb8176816436f014836d1b1c362173d33e132d08a8f9444f1828f3d0d8c0520d898360dbc1225e283764784363113805211698520db83622729856048978a97a92ce4b5878249f84ca6108d3e0d2837a0dd88b253e964a988a4964cd9845132dd8e113c052048978a46d80520d889ca615844e36b8db636c88ce5679845113c05260f985611698523e7836e0d889ca048978a21090424b392d61e0927e437984234f8a760d288b239e436f014918a61543630149856072822f01486c6048c1220d881ab69289c9048c05253e81220d889ca20198564cf906a417980e2cc9846063a6766108a6606a983620b947236ba4a247e914617397b9048c05253e8122014980e0d889ca06a983699d984208b985621693fe611422f0d889ca427805299d984206a9836603882e175844e0308b326118a66132875a21da1da0dba2a6840822e87e44cb0d889ca42780c24fba0e9113c3626b589c9048c1220d889ca074e6762ea41230d889ca0148122615844e37b8fa699d909e61081d294184ca611444f06a80c20cc886e118a4ba3bc41230d88122272444b3d388c10d8c0521128362488a61e6118a6229a844d18bc05241ea34661443630148362611a61e18b4363014836261090de18bc44a48843631129222014836241e87ad0d8c852014845a18b98521768ba22339e3a06e8dee1d68fa23d985124aa98562c588860d848530148db236e9856233881f4228f1118bc9a601481aa60d845a6148d3e39e927249d91e622b8782288a5ea3d981826159c1a60e444b01482ce112980e176881e53e845a98790de6149846610907a18b8d3e36e8a622e8818239e95be0d6927237b83163e88b15207c052112980e17681aa60d882e20798564a4911637b98521d6907a214984654f98429d2a491214d3766949841207c05260385da41d92824b5912a49f881e611885a70a844f1139841207d80e36d953e610a88a1ebc45a614444b6f38dee01481aa60d89ae615907645f92ce1e0844a53e845a437918d112c45a6f38dee01481aa60d89ae615907645f860220792de456875a22f41ab06a873a48841ab1eb89ca21482e600e805226a98561948dee06aa626603844a05747af01487ae615908609147af214920699d909e07294aa07b87ae0ff48530b980522068882219887a424885260f51e31ce9649214c0526158dee3e9980e4628852611a54e4b5912a481848e4788ab22a894fa5579841) (ReplayFast.packedGroup 6 0x4b394fe1e086523d996312c3c05213f9bce1388266144403f014803e4d5962e40e8b0e5428bb22f7906a3278bbb061951d2c3c03e4d5845a40e962e014951a061907a5478cae21085ee24d9462303a6322478b6a2918dae71d97b29fd403f014837a00f81865eb403f014837a5e9903a39c907600f8bb254f9d8e2f79462191979636c8e7e49c928642588ae47389ea3008b0e2ee403f014837a5e9907640e89de29f845a27a8d3e3a0927249d88ae1e088025e180525e98a7e00f871a97a834a5e4978e1f88cb33c8812132bd03a014962e546951e2108c9e5428d3e37e8e8249c88ae8f88b99327cbb254f8bda5188a5a6744c83305848d0a1c0c204e813643882852cac0c22b290e20e88d1a30e47cb2ca87c9211cda20904003325800233547ef1fb8f6914bde522119fbd140c50214b488301d81322204c6708c83a5317c53a1dd8a167598dd130fd4be1dd4c375018e663624c23308a2628968e3284f4c234fca14a3898e568544c1741e90761394c0f2a68a8e5874bff8b691062f64bfb83599868384b6f3058c2e365847d2d6cf927ec4b337b59ece12d9eb12c5c9f20238e952bed7ca5f397da14497dd2a9da4a0744a3f0148ae5288d0be66e49d30308bb64cc48df34688dd272c0522fe488b2ac8aaa24041a7162a571068c88a7e4404b0129e26879894687b404b0129e22252a1e9012c9420124013068801206949af1099ffd25ac43e1109f55125c49677248fb23e8e5e34048fb86a8e5683548ef837a1be38fa1cd233c0be9bc48c33948e6a83744af9ba8a3e12d84ae839481369588123958e328804813204a1fd222e026107a0f1211c42281247cb2c98aca1f248330149785171c0a625180661c280ea1719bf2430481338fa2091ffc7fe3948e3a7f147ff7e98e267ea46273b08625140d2661438502817470f1c3a3f91fec1ca547434701485f65f297da5f197d25f38ba20d145ef3e78d3e34e44d701485ee13547ef09d8885185ce2a38d9fb50e9c6160c8862500ac3a600a804e4c447db3168c5e887476703280c6588a6ed1b7dd2a74c8e2674b447f0e683a2126429f11f829d1a3c9fa246468701489691a0cf264c184b212a9fa5191d79e29c97a518dc08a47145bb1c0870616e46133ed8fb1183ddaa047432f1cf8121071c32e0718359175c4327c245cf27c808e9b045cb1f68121132c4ca7f8842277144cb10f8426765447f11fa0261089e2911fc43e45b441b01488065f7429f0a79f910c8c60e18481d10a7df1610c9d7d0a5c86e937425f7f09f2610c9d91078cab63b7419704e8179061c186065829e07841b306c825e720869a726425f1a1868271e41e30658296078818642280c20c899da2d98b6e2ec84ca1068f1e3cd8d5637d86d63d5849a0ef8e7604e99628b09b2e097816e32c80261cfa5f1106c2968cc832211f99da2db84ca2eb908a30492962ec81960a58186030849a0ef813a929a27a6588e161648e76097841a3e3863e51b85ce9ea85ca67b45cf048907a7b145cb7b18c223939ed27d4869a83644f77789dce3f89ded11fc0c211f432367681862db923e132419740481864228be211687660c8829603081965778f1298799da2db84ca4688a0e3d186d6133c3be39d4197061908a2f8845a1d983220308196133849a6768b6e4a5859213244cf0a58c8206581e21918f1e35585cd065c1964229a8d065d3de061908a11682963d581961ce888a8a691a2283873e3d14197014845a4228be20618196676a4962db84ca36b8376133419751f965a58e966a591819659744cf5e789de5e597a65ea923259e43234228be2061832211687650c8c0c20c8847f2ed94850c8d08a0c88be50fcd46e41e97d90c8ca9a6768b6e132908a416a5062ac823e29685be0a581864688a0e3d186d61cf8f8e36b908a2f88efa01483f251f832211f98b50fcc0520fc965a5f298ba62584f662b43f301484ce0fc98d659898c25f484f741e8d45133c0523f797c641e8d3e3f343f3235902247f920a1b791e647792b68fb8b5e41ea3a90a5c18642293e60a583f26768b6e13284f64168be692592410fcc5ce030908a4f9829606187fa2f887660fc849a92590050fcd3de4f9908a06182963478c9e1649a8e38443bf3478d0e12642970ef82964f9818642280c2133873e1ce933e13284f60fca35635690063878c0a303849a3848da694891ee32b8121133c3be0a593e6061908a030933e4a584ca13d83f28d58d5a4018e1e0978c0a1268e121d0813a1dfa52289e86e50fcc18642280c24a584ca8d58d5a4018c0a126859239d43bf061829f422933e0a742974f981e2061908a411829e3d581864f98cf233a81e2411908a37a8cca0fc93e22a987fa8a88766030849a27486469be87361ae99da0a593260ef43f3164a2c21fb81420fc43bf01485ca0ef988e621987e6228d3e0d543bf0149fea50d87c28378fda83a429f4168621078d08a078a2a292583bd078c03a0e8839a061908a030901a078849a)))) (q (q (q (ReplayFast.packedGroup 6 0x14e877644b91368bf90da1b2a1be03a838a866866a86b8a1648440eb03084be825877644ba2fe1b2a1be01880ea0f180e731680e503ac0c2108a0167458fca1c1a1621a480e73e3a1d1019ce4204b401303080662309e8e69281ee08c823a784a1ae02880124e584da86f80e603a8432186a0161ae855a3618572825a082117a1cd03ac0c20198232784801203980ea01786d27bc40eb030806608ea1ae08c9e12004939686f894a13688c27a380a269281ee03a90c28d091b2186899e13f9a160e384a215ca015039e3361364013030806608c9e127e0806208ea1ae2309e8e07b80f213f81e607ea016039a096238855e873a18628585460d3911e4368011039c0c20198232784806207981fa80584fe2309e8e028823a86b81ee04a80e6861857a50fa1cd039c12a01880a2209834e2fa819a435a2fe42b90c60f083ee039867e1baa36107ec0c2019860a13f88c27a3823278480a208ea1ae69281ee0e7855a3618572825a186873812a0d38a1607e819a82090d616e90c604980e62948b1a3b198fd079c0c2019860a08ea1ae08c9e122309e8e6929d16108843e805a1be1568d8615ca09687381fa82085ba3f240f30309f82019823278488c27a39a4a18684be82580f209181e63964247030853a14a8532873a0164f8a185079c0c210f8d4503cc246019c0c203c88c27a3a0de019a1ce1489a4a07988ee52741e703080f22309e8e83780668738522692834252740f3030806603c88ee87381e683740f303080f27e08066873a0de2309e8e69283d686f843a0bda1ae285952a68b42f70309f82313a0de10e806687388c27a39a4a07b9d127469d16296823678480a20188a36866808e27c9a2227391d24348936253893a240a7a6301845603982fa0bd9ef245c8aea3d285c280586f22ff4457313843a49290cd0f5c0c26928f923e3a1d6407819f0618c8103cc0c2230a0de01980f280585b2067842e0ada1bd0d0c0c2079ce4604b419f030a0de019a1ce06781e50adcdc213141e7030a0de2309e8e019a1ce07b8c9a46b9a4a135419f39188ee04bcf9287540f30308066873a0de2309e8e69280f286f88ee04b8442784823686b88ba285819e4eda2ae01498c5067c0c202d88c27a39a4a74580f60c2834e340a71504bc0c201980f223ba1be2309e8e837a1ce04b819e0799e1228d8d19079c0c2692823686b9a1635f893e866419f030806603c88ee04ba1be873a0de2309e8e692a2ae35f9a2e8668a1628da1ae08d9e1104bc0c2019a1ce83788c27a381ee13182b682540f3030806611f9a4a31b8caa3e480c28758cca0674067030847e6929d1603ca01632d81e6019946a31b859e3e480c2875812e067c9d23204067030a1be03080f28058cb6837806632ba58d019c0c203ca0168378cae030a0de0799a4a03ca0160d0a09678488c2090819e0228a0e019888a86640670309a4a83781e603ca0160d0a09678488c2090819e32d8e1233f8a0e1109e8e028812a14281ee019894603a90c28c283d6115419f03084422309e8e028812a14281ee2848a922a2819e8c490d686690c6019937d0d0c58a4e041e703080f28058cb68379a4a12683be162813a0eb848a07988a6a13886a86141e703080f2805849a692a26a2308a9a09040f334e80c22309e8e837851602aa1be0d0911e43681ee120a09604a819e284842e32581e6126808a8d0914a43291128ba9a4a209a18612182367848606399a1d641385c605884560dd8cfe03c8e0a3018901171c0c208d9e12837a1be10b81ee1718d19181c0c2837a1be10b86061c28d19121c0c28379a4a07ba1ae22e8e6a41a904e03e4483030a0de2309e8e86f83428d0914a10b851669281ee3478482784823686b88ba39a906a229860603ea186369887212144830308d1e83788c27a3834244490fa04e88a6861859212093821b29f810ecc42a029851a0ec48c308888c10c9c1860c94d3b3e488b9230c0c208788ba86b8d3a2308d473e4a1bd34ec21e22e906a69281ee06180f922ec0c283788ba8754d1b35fa199341c0c2110843686f8dc27e04d031c4a18532bc59e327c8a68614903030893625189028664b9b805851a3b98c512cbe0167bda1bd0d9c0c20d94a3f014845a546818654781ca1e180fa26a962e28f950a1cf8ba234f878601481222178b992c3cb2e4db4a3f014845a54688421e1953e5438db29fd92de456873e048903a9c249ab014951e072878603e89aa28f94a632792d644a8b0e5428cae060873aa064b0f116805254781ca1e180fa26a94a632792ce1e0951a2c38f660cc9631327c052200827126adbce58c805254781ca1e180fa116873a54694fe09989a92c3c052546951e4d59a620608c9e13f9bce2c384e258c950a36c935e44c8cad327da62060a2862068052547951a4d5907628f8d4e9fd92d644a927e32b950a34f8e7a2968bda32794ed32bcbb254f9d8e2f6950e4d1961d327c05254790762dc8bb2698950a0608b0e28f94a69fd8552) (ReplayFast.packedGroup 6 0x1369f82000a1ce238a0960049d160179e8e01a86a21daa19a066865d01ac0c2262898286f9036866405f02b857e28ea4cd006c0c2000a1ce08381f286b9e8e3a9857e061a2ed002c0c2000a1ce004800a3a994c1002c0c2000a1ce41994b2784400301a805e030a0de4b880c20009e12017a0de006801208290a1000c0c2039a01602a80ae017a0de01ca0961438d0a002807e0068dae004900e42a8936260a1be23ba19a312800237c89c218d40e70309d1625d40ab030805e01c9d1607e80c27a3a0de825850e342801a36b80120f88c9a16c80aa7da4073002807213140ab17a955101cc0c2017a0de01a81fe1a59e8d01ac01a019c012428405f0178009018ca3e550401b002801a017c01201a401b03080627a3800a004a0de0199e1202881f61108d061eba1be1318bf231ba6fa82586ba7bc839204a8776858805e006406700280124c580c2004800a02291be837806236b9d16019a1be10ba01602d957248da715019c0c2004800a0229d1649e4063030800a0188066784401b006912d019c0c20048066837806b0e984d9019c0c2110842a86fa01653383d9018c0c2002839a00480ae01f811604c8882018a0de01aa1be26280c2002806283781320e6888201aa1be0ad806501ac0c2004807e9b282ca02b8116745842e805817e9c5a4ba42d891e14d4067030800a004807e9b2839a22082ca02b811636b9d1631b83da25e8986328828a2cf899252589b6098a8123bb8c39018cc66136400b0309f82002806201a806678480ae0309d1642aa1be10981f9019c0c210f8436108806501ac0c201a849a837847e018800a0049d16039807280588ce02a88822ef9e120218b1a082948222140ab1618a2e233a4ba1c980ea64589f64ce407303080e601c800a02a9e1203c93b902ac0c201aa0de0189f82314866602a40f3030806a039800a83788a6861813212680620049d165348a2e03a89f692940e7030806a126a0de03c800901cc0c2002806a126a0de03c80c27e080120028062039a19a01c8132126a0de745847a35c919e9bc83321948ca636391c645da0162c69e1208283b103ac1420d4878a1e4406b03080ea01a9e12018800a7e0812e02a84be43da096426a01623a80122a5862104bc012187a6762a5817103ac0c27e084fe01a9e12002856e805a57644490fa004806215880aa0399122464921e8258d0a326857686180ea875833a40fa1bd03ac0c28668012189a1be313894633640e727c808e471406b03080620029f820049d1608983a67bc806a0398e22188856e158a016825909a0fd90f6761a1bd039c0c27e0800a0899ef201a80120e980622bc8936262a1be3138c9250a4063030800a7e08dae004a1ae0189e1202b80ea04b822603983a67bca1be128806a3138c92761910a4878cd624d893e0458082866412f0308dae002806278480ea86ba0de1268e4a04b8ed20048216559412f030a1ae0049ef6805851a085955203cc58e32740eb0309f8203aa0de126843a1078b2d03ac0c27e08226039a1be109a0160e7856e964870641240e70308012745807649e4067837a1be1dca015018c0c27e0806601880c286b8dae86f84a2313942d018c0c20198062837800a7e0877280580e612fa095039c0c2108909a43d80e69554067030806204ba0dd018c0c2019800a16f849a004806280581d61f38652363406303080660029f8210da1ae084806200483b6250a19a0238d99019c0c216f849a7e0843686b8e4a084806686f8b9a16f80e9019c436491400b0309f827a3806683785220029e1210d80f286b8a1639281e61929152452a2fe4868bee95541e7030a0de86b9e8e28581f636b8012558a7f22ea40f30309e8e019800a7849f8212680f203080668379e8e0029e1200481f67e0843607981d255941e70048e2247c40f3030a0de10d80a236b80aa43d90fa8d0914e4b6864a80588ee03ac0c283788a6160a18502ac0c21b2838a86f866a866400b0309f82019a0de02a80b6805841e02792da44490fa03c8076126813a004800902ac0c203c80aa3888076019849a04e9e8e837852211f9f82004805642aa1be10e876a86690b203a40f30308066126a0de7a38dae004a1ae0818a16079a7f203c41e704e801292940ab0308066126813a8379e8e36b801202aa1ae0818a1639296169fca4a503ad2ae0e2400b00280c2004824502ac0c201d8066126813a8379e8e7e0801203aa01602a841e4b6911243e81e6091c38a1daa199079c0c2019801200240eb03080668379e8e7e08dae004916a86f88ee10e92a5019c0c27a39f8274580ea784812e12fa0961dd912e42b806686b81e607ec97680541e70309d16151819b10983f686f4067030812e7a384be825877644e919214e8d0a03a9e1228583ea86f80663888322373a586326a015019c0c204b84be8259e8e1dd913a46483ea86f80660309e8e12fa0961bf8c5d04bc0120e940eb0309e8e7e080120e980e903cc05254340eb03084be825812a)) (q (ReplayFast.packedGroup 6 0x1358596057946e17085da39681625f297c629d97da34f81c216f8a9a1d184621b4860e064a7265f4419329d8d3e23591da0649e9e151a0ae7e6869e3c08675183d7c65f28ac64e2a21a5f445c316590de51b85c222c8af9170d7ce5f697de3e783f251b85c25f28d3e2c345c3437859716594ee1ce838658f41e35f6927249d88ae1e088023d9834a39697c20788cb1165d7de0b488365f694ee0e1963e97a92de456946e40e83f25f6a70a0cb453f03b80521f097d9130c3420bd8942157449f77a82f5126c53e97a441b019835210e8619075cf8a1274147427809399d805205180920c881d606197de5f28cf65f18ce633b812200e8aa61f5841a01c81e25f681ee29e8ada08188665f441d70518ce60248322061812200e8aa607585961268d7a62e98be1f884c1165c12233d818628d8fde62a9072130c19a17d81c9126c03a02481463398aa60758cf66c19a4a202832200680de4c285f63ab9dd613d837e9eb42b33e388e9075c3221d782b211a84c1051caa600e81461d78b1227b81d61d684623e5849a69295261e588c28b2449b0c888621b2865e3a3a34d078c0522e341d76928322917814627b875e34b8092061801a075849a06681fa014843a5f297de5f697ce1348a662d88ba226987f21c941d705188f21d7803a2c48f96a078322917809206181d6941a8023078a4216541d702481860c8841a18387f9051c0920c8818611e81d6119814699d81e292985971fe8419075c0920c8803a11e8ece3798dde13085ca05bc4621d6414707e849a31383220668e2211e8ece162859607d85c2075409399d80922eb915e051409399d83de0c88092a128ede0788aae202409399d87ae5628092692816d1ebc3de8cd83222a28a921eb87ce8fe93652a4e3361314a8b0f7a3360c884c61eb87ce3e54a3b692801928dc7e23f74a2f16284790b4c0525ef42cb0b582ca19c40ab0b4a359029c0a602a4a1383c9dd2251a0ed25ecc0a7b7450b142800104bc12e084450b07e8e26142494f2538979274cdca88d8e5689040c30308bf9273c0c251348fb03088f926dc0c22cc49930308b6d25ec0c2519494f030945d12bc0c212b447f030847d0d8c0c20d841b303081b124ec0c233744cf03084cd240c0c24c743d303083d123bc0c22dd4297030829513dc0c213d449f030849d0efc0c20ef43cf03083cd23ac0c232e48cf03092f9230c0c24c947ab03087a922ec0c238046830308681220c0c22b742b303082b121ac0c236a482703092151fec0c24bf46f703086f51f9c0c299847cf0308bf11ebc0c21f947a70308ae11e8c0c243f44c303084c11bbc0c21bb479b0309a811d5c0c21d5479303093691dcc0c2699476b030a39d1c9c0c23fb470b030a1d91a2c0c21a244a303084a11bfc0c27b146eb030a7ed1b4c0c23bf46cb03093851a8c0c27d2466b030a00d199c0c27d1465f030a4dd192c0c242e46370309201189c0c27af461f0308f41186c0c27c446070309d0d17ac0c280445c70309f7d16ec0c280745a7030a1b5163c0c27474587030a181160c0c2868457f030a17d15dc0c28694563030a089157c0c28344547030a19114ec0c240a4537030902514cc0c2867452b030a1b1146c0c283845170309e15143c0c2870450b030a1dd129c0c27a4449b0309f8d125c0c27e1448b0309f2d121c0c27dd44830309d7911ec0c2126445f0309ecd115c0c285644370309ce110bc0c2833441f0309ef90fdc0c27ba43ef0309d010fac0c274943e303087a50f6c0c21e843d7030a0c50f1c0c278043c3030a1a90edc0c278343b3030a0d90e6c0c28714393030a0e50e3c0c2786438b0309f890d4c0c27fb434f0309f410d0c0c2835433b0309f790cac0c278242f70309dcd0adc0c27a2428b0309e69098c0c21e6424b030a08d091c0c282442270309dbd084c0c279e4207030a1b907ec0c287241f7030a021079c0c278741d70309e95066c0c283a417f05f8496778417f12984b276e41733508001050cc36308412f79f84a679d412b030833221b87a5044c0c227e849903ce4ba0e78bbe3fe40eb42580e900ac02a00e40ef01497c103acbc22f740e766f8ef635b40ab10c80ed01fc0c23e38f92407407301481ca5f7401b061801901ac0c23fc9f8d019c0c27e5a0da1079f7d017cfc2348401303092e5002c0c20029f4210a9d79002c0c21078249000c0020028065000c0c201780120029356000a1ce01485fa837862215e857e8618186547884220a883658b963253f8332791405f061800a004801b01487f9002c0c2002a0de01a80c2017800a8378002873807228e801901cc0c201d805e002847e000a1ce00480727a380ae220a4fe5348b1e0ca8aa2169a2860444073030800a07fa0dd01ac20a784405f030800a4b8a0dd006c1fe7a3400b00483a6030800a805800287380120069e12017a1ae0809e8e02b857e933806a3a89b462bc406b030800a8058002873801a784805e86b82027a3857e0048621017c0c2) (ReplayFast.packedGroup 6 0x3ae828a091821a0c6c7fa01c42470a281323ae8eaa4e2801a091821608384360ec82f601d889a02b8af201c841a0e7830a9c595720c6a3ce42d42473ae8eb609183410a2ceb63ae828a091c24601c428b0d082120808a39091ceb63aa8e8a4e285be1fe828a10e83c20858246006428b16f8eaa4e287fa3ad8e8a0ce84961718216006821a0a285e21348c3e12242474e2823201c8066388821a08d843a14383c20ad85ea28580b614885e222984d216182461c48776342841644e8c8e7b043170d083b224f855d0afce3238983b10aec51614c8946143427726789ce073427327690ed056cf8a88d406324781cd006c01a123805209d9632061951e09c831601882720148186547878609d963205689aa3da88861cd81220aa83821fb836509cc27658c80521f0827109dc05209d81e22ee427701482be09d94fe3d38bb909dc2ba0148a3e061951e09d95410aed4a6014818654782ba006848e0a882710afc2ba014801a123837e0148bba01482be53f827658b83761ce888509dc2ba014815a6f387363da888604882aa09d8a9e0d9c41e42595190afc2ba014801a123837e28f88860148bba13f82be0dd962e056886e3da8b4620d82ba0fb8bca014801a123a4be06084e27db844a54292d20d98b210dfd4a61f78bb90aec0522ee82ba5298062014865253f88b6006848e40c928226a92d211d88850d9dd8e073891254f950d0aec0620568f6a2af805219494fe22788b6006848e6f3a64259c9e3222182ba54381822d18bc60c9951e3d38c327db92d25428b22763891207343273f0836622042671f88121056c05205696320df951a099832628f88850dfc01a01492ea13e415b00680524ba84fa014951a0618052056950a006848e2eb951e0df86fa98c950d056c332014815a21b9bce221818654786d23ed951a1b1882618a819221d46d305688da22046c7006848e2eb805254687be165cd42165415b061853e26a88865298052547801a1238ae64ba84fa54688024b5912a49f815a2969575056c05200692ea13e951a3e78786123932a056950e28ca29e3d894fd056c8f60cc8bae2b0892a934815a418437f00680524ba84fa006848e014950a37e83322eb951e1e1951a37f86fa34f950e00087ea1f881221b8837e16f86c653fa5ea4b5927e59c8ae639e46c73c886210c9c6c60488052061951e00683261cd83170c594fd1b1c37658b87b601492ea0bc801a0c984fa061951a305951e42982a253f94a621e887d19dca5a29d8535186c0525e7448f061848d120c05259643d301498cd089c9020f484821248225183c63e01c46031baa24d11fca0611f45c304281cd165c7ea000454f26781cd151c05262041d7096824e075453f76381cd14de40607345133ed8535135c0de01c444f1f8832d0fcc6c601c434734f8001073c1ce014818662a41cf11681cd0c5c7b201c42d31548071073c3f201498a23f783460738316617883697a92ce4b78782456844e59582d21cf834a04898969c290de180961d113cfde01481ce0fc844e628431707383f201498a23f7873a1139655073c052073831659541cf014989e0fc98a23f78f9e0d181ce50c81220dd9626194985e064862a135981a59c886e78e9e324c88f2a58781822c144d797a849b4b48477405922a01c43f3427a5060ff83170c58fdd0d1d07241d880670341cf0d18052629987a62883f259581ce0c5c73a1cf8d75073c052629987a0d198a20fc96561cf8122135849a1f080524e8885611d87f611496260c58efa6069a620738525135c0521cf81221f08b5611d849b1ce985d113e2e201483865418c0e46193221be98950fcc7c201483860dd950658990de987989614493210d1c0520d18122629987a0fc96561ce931a35d43f301483820fc4347014873e0d183f34c6989d0d1cad20ff42d301493a213e8afe28d812109fc5fa01c41e340c9189024c73e024419397a82be09f40fb3338a822574073014845a061807103bc5da9074073064853e03b97da5f7907203e97ce170a67601c909e48197ca5f1854e3968322066a5060d140fb5f697de41c819214f80fa53b859699d909e4818a965f2820629e97c503ed7da5f79072064853e07ba61e2a6807203e8e720dd963e2f9a2e243797d25f2933634f97c600088d629da7521514193061849a51b83f2061849a16585c206482d25f797c607890de5f241e351b97da2708d3e29d81e21fa891a00041e35f68d3e41c81e239e8dae36d8e5a070844d126c18613584990b4c49a06182d2135c37a01c42d35f681865f782d297a92de456849a210907206483769c2832e58f449b06197de5f6977e19482d297a92d644a849a165a61e170449b5dfa67601c92065f297c60e1963e56f93fe06082925f343f3388859617083f24d0963d0fcce2216585c2987837639c419316585c251b85da39681c2064a2aa2daa2d9064c19251b97da16585c213581625f28d3e2e8a61e39c97de0fc853e0dd849a58f873a0b44193))) (q (q (ReplayFast.packedGroup 6 0xdcc47a344a80a246431f11e8d6635a8285086c47a3448c2630b8c1a302821a3598d6a2ca8bb643a421b04a90de08683be0218c2e04a81ae16c801211e8c263068c0a0c7891a37180ca031a6e218788c22df924e2f7431f11e8d120218c2e0048c2628a91029b787a9086c12a0ef808630b8d4a004821a22442bf28a82874408415086c3be30b812a06b85b211e9a4a437891a37181520328dbe2dc8b7e0868bdd04ac01211e8d123098c2e30688e60a19526658837204a867a0af83ba021831e0a9925a69843bb11e83ba1b9873e3e3841678b860d0eee8021a281210e0ca7e29c98ad0dcc47a004828656a952630b8c2630688e6344867204895260afa80294286890afcbae0dc428711e801a3448d3604482861e491ba0838225004c3be11e801248d819793f869634d40130e083be48d92621b28c263068c0a30b8f6e11e873601c82be04080120659056359859a32087561928ded0e0c3be1b2847a1cd8f8e01c82be1fe432b79597327f0431f0218c2630b8c1a04c81ae4608d9289e42bf3098c2e30687ba3598759074c0525e340f70149639003c00e233847a035c13a46e90de46a400f003847a04e808e05e89f21a0a676123807201f886a394896901fcf92386400f00380f67c884ae03381020c7847a04e801a46081d247c89b61cf8ad619b80d601c400f01f80f603381021d8847a04e90de00386e61df889e19940f703381020c780f63e3899e2a883b903dc1ce2518f8e21a407f033810211e813a18488160ca81ce03d831e251807e21a40f703da3f20af432b11e813a1848382023832a05e438303383820ee807e26743bb2ac8ba90e0c47a04e86120cacf2e0af431f1a884b21a884aa7e7404b012854d0c5c5ca04042f784d8946844427f09f8001092e106251a11d085c05261642132538509040c1020e98aa6040823a0118be5082c052608413f2ac81cd040c20a040808e2818c768db8baa450817a04d813e08582126d842172468d9e3fd9441084c20a0408aae20341ab26581cd040c1aa040820a092821609d8c620bd891a2378a0a084a2da07342f78d1821706a8216082424b06a820a0c78217116868d06ac10299d8ab606a808a6d8817906ac1022ad820a09d8e8606a81ce245821313082261e4824a250849212141ab0408ab608282763aa9da9040c01a04081aa082c21600686f6082808a0858d99082c21600688ce082847a0e083ba14682f60858b16157834e04e88ce23b80022ea877a46089f63d4845e08480a20c5821e21a87fa1558a250c5c216467838223388ee0bd801a32a807203786f296b81ce1c889710bdc2160408019085c0020bd832a12388fa08588460c5432b0bd832a0458ed50cac32a11e82f6211432b0bd8d7e0c7cdc209d42f72ad82f503dc08e8c480f50c5cdc211e42f700081162f88bde2ed8685092c56225082490afcbc214e42b799d848d0a2c93a01c427f0af851a395850d087c2f608783b1091c6d631e421b3df9081085c2163978e2e14642170d08e3214a41974e28f921fe411f1cf8145045d09e0114103085832903dc19611e40473e4803f086801a02f800201c80f6091803e78b811e763996100fc21a00680f601c80be000837a011803e333845a07389ea7638d3e2774047086801a02f800201c80f609180760b38046073811633380ba181924d011c2ce01d9d8e040a4a693f804609c40f70e1947e0de80f5091c01a17f82461bd83b238983161478519091c01a0e98622136893a15b85720918e2614581f212942470ed81f20ad421b02f80021238f92091807209f828a0c583b608683b10c5ce560bd84320d4428b02f80020c780720918f7e23e87fa0a283150c7c60639584350c5c07223e83161c78bd22ff4317049899640b81ce32d8cce1438e320ec428b0228c86222427f000824608e84a21e9827646c893a3df8cb615c86f24b1424708d823223e421b10a85e902fcf9208680be0a2421f251855d086c0be09184ea087831e08e8f9209da36e281a6ba3ff916102fc0be31984e902fc0be4e2821a09f9e2e04780b202d8072019898a09e954109fc0be091938a08d827e0588a0601c848e1798f92030806632da58e162831509fc23601d80be091938a268845a9b4827e8b8a36e3e483171238072030831601983be073a58e8b6898e167923e24785a909fc24609f848d019c06610685e90dfcf7e4974367054823601d906209e421b02f82464e28072086801a17d82120d982020d089fa65890a90d9c06610d82120d4820225d8341086c0724e28236042848e4378bda0738b662ed8cce9b48f0a01994d617a40bf091938a086821e01c80be041caf2763a4fd02fc7fa004836602fa5ae32aa5826a595423d78f0a27f81060b98bda2df89710d9c7fa00480be459432b0d0820e0bd421f0e984e9085c2160828329086c2464e2821a08782220d981ce20389ce3c28caa0e043670d9837d0e0c01201c437f08682224cb43679dda36d0a2d38a0c642474e28eaa) (ReplayFast.packedGroup 6 0x99d832a0af873a0858226047835904fc13e4b3845a012a5ea14c821504fc31e116804a04f854654f832a1e084ee0d241ff02d81ed04fc31e04f8f4e142413f36c831e0af85422a0845a012906e3e78c024bd92d607f927e04f8e7d150c31e116804a0af854215188ca14f8329150c31e116804a41b82be010953e0188bda0ca8b662da854234f8a4636b855630092d649f8e7a17f8071155c31e3d28f4e2cf82d608545430c782be29f8a6612393fe151453b41a9f7230545331ce831d149d25e2cf81ee10645230149885147c49212585461be8329146c73608544ff29685d209c44e725181a90d6c05260542bf01c82be09c8bda2ed804a2f9906a2e48b72145832a061873a0ba82c2085835a123967634f885e13942bf145832a13f81861ce82be2f68be60ba8b72123835a29da0462248f9287b451712595750afc48a124848e151818611682be0b0450b1ce821513fccce13eca3a12344ef1cf8759139c73e37b435b0b3a2860d681ba22344e30d88431130c06229444b301881cd12bd25e04341ef07b917912ac1ee2ae416b07b8169043c1ee04341df07b81dd076c1ee07643a707b8621090c1ee0e9401b090801903fc0fe00644a71708019126c60a00644972aa8019124ca9a0064223088801908ec23a006448b2ad801908fc23e006423308c801908dc23600641c3070801906ec1ba00641bf06f8019054c152006415f05780190e5cba28eb416305883950f3cba22d2417f2d983cd040c17e040448731387d911dc23a173446b1168919114c936241444b24d88fd073c99a073443326381cd10ac97e073441f26081cd106c96e07343ef25981cd0eeccea073438333c81cd0dcc98607340ff03f81cd0d9c926073436324881cd0cfc052618432b014987d0c7c05259442f7014965d0b9c05261942e301498bd0b6c05259b42d301498750b0c05262442bf30585ee012425f0978f1610f92990a9c65623042872e08b8605383e10a0c1ce8b6801909cc1ce2ac8019093c766104422708b822644c8b9d092caae073422f3e78219089ca669ad421b116804906dcaa207341af1ff842680c8e2680d419726781ce06581ae0929dd906bc93e2529dd5065c99e06581cd068c2f677941978479dde250a109058cb5a1088f9280f4157227829d04fccce01c412b0148381042c73a225404b0148282012966a0dd838627a801a9878b5e042982e989881e78e81ba61c84e66238ee2483918a0728a1e8e48a3218281ce2ac8366090410b012966a0e1801a0dd89ea06184e646281ca287810a61c86520b98129042c49a4a0404b0128186139404b042982e055988e208804a0069032483918a0588b5e953895604f41631cf8156042982e1d693fe28784522864157042982e012801a0de89ea4a4865256f815613998720608b5e46293fe0b48a1d055c04a006837a27a865261c92921398f4e462810a60b8542216813f4b598ba44a9d8e0b881cd042c73e012801a0de89ea06184e64629bce623882a483807217d875a22f91961ce88ae2129871012c07204f982e01289ea06184e607b81ca287918a21090de62e85fa1ce98723d38156073a4962ac810a4cd8b5e3af99d29a5a3c1055cf4e07b81ca28785fa2108a76a1e8cce2d78a9a070952a36ba63504fc04a27a818613981ee0728a1e462873a13f884261c94360b096024a0404b43798ba07b82ce9878b5e0128186139812a072982e287a62606e987209e863a04f412b62388229878b5e43798ba07b84e6483918a0728e9a28781ce24b8ab20608279012e61e2d790de62e81ee4a486520fe95be1399872206818246281ca3d39f6e28740432a381cd002c46a0024037068928a693402784b88b2081401310e8071002c186002848e00d83be00480261e4836219a402704a803600983be30b8dc606da5a609040130028036009815604a83be3098c2e3068c0a11e8cfa8d180123648dc6057a5a6249a65e1498f8648e4013002822e11e400b00483be3098c2e306847a28a8d62440807210585b21bb81960028226183879a10a8eaa22d9f6100dc12a00483be306847a27e822216c82be0ef812a08885b211e89fa0048c2630b8c1a00d8286359403704a848e0ef822216c823611e802630b8c821a38dc603280c601c8ab2073897a333832a3df8b3e13b9ce9009c036306812a00483be009822296a402700d8c1a00483be96a847a344804200d802630b90020f881961669446183404311e8c2e04a802601080120ef821a2dc81ae058889281185b60888bae8db9446012416300980360b68161086cace004847a3448d16086a4aa224421b04a83be16d82222f641af30b819616d8dbe224415730b847a306815606180360218d1209587aa093812a00483be05888929f2416306e8271055c08604a83be30b8c1a302847a06b8d4a086887237582a60588a060448a0a0558b2a0cf86410a9cc1a30b8c260ef8012021812a06b85b2086831e0dc8dc603280c60218f568b382a61cfa509)) (q (ReplayFast.packedGroup 6 0x1224097006856e00f84ea0c8848e1268c6a50e85e101fc01a1358499013c7e2012401b023803e01f8226025809a00280c6006836a11f87c9006c03e026800a01f829a116804e4978019013c0962798f7e11f8eda264401b006807201f809a031806600f829a11680960708b3e0d8926a046850a1cf816d006c09a01f80c60a6803e0028b362ce80b20c28cc20b0810e00681560c280b21d083020bb804e0968d521b9401b06e962a00640c700f807e089829a1168096026800a0e780b60318c1e100824a9c584d21428d963b681d601581521918145031c03e025829a026800a0e789e60b280b630e84162b28b3e03180d20b742cb2cd8b2632f81c10a6c03e025807e0898072026800a1fe863e0e7a36e1688cbe0498c3a19887361c186aa1d6424b0268ace2b084060d641c739b8eda12341c32cf8526106893249a81c29fc4157026807e01c863e00f82260258a06134926a16b841a1c540c700f809649a809a002839e30e8aca01f8b362ce80c640b82be073407f023803e025807e8b8a35d01fc03e01f41432f68a022eba35d04dccaa14840d31198509025cc7631a822500fc03e01c404715e859211e403f04d82ca00f842a107809a011809604f80f218f857a03440f315c8a2d034c63e24e829e159874e0a64097011803e04d82ca10a841e026846211e857215e815624e4047026803e10a841e011824a123809609c80420618345011c13600f8272071814204d82ca00f824a123842a15a855a03c8b7a2df86de03483e204f874e01140f305082ca15a809a02380f2025803e0fb90b61d08f8a3df8b3e031831287886e5050c1360b2803e092848e010842a0fb841e02688aa01c814212584aa15b856a15684aa08484ca3f3832a08590b606183063eb8f961f49eee1cb92563f995ae28844cb08484ca1438e4e796843e7f1450f228a201132c8a23c644ab09799be38d8e2a3ba8615125c142123857215e856624e825e0a7829a1d3813e19785120534143123814211ea26a18f4137116803e092827206d81350d1d9be0e186310c4c0c61ca996d0c1c6c298042d71f083450b2c03e092848e02582ca09c804206d845a123804a0e185ee12093760bd42cb41a910e053426f09b813d04dc08e8dba56204d8bae37f4097116803e092848e053841e02683060c480961b085d20cb409700f841e0c183120b5842a06d809609c8042026832e1cf87d21a28bd2a1582ca3f18c26122430700f824a123814e10781b602583ee026a3a20c1870e0cb8f7e19240972b38ac29998096515448b023a56204d89bd11dca5e074882e20c435b8db84790cae2068858e26883429b1329d721759f35079d0b69bb41c702689f2071403f116809a00f848e99d848a07981c623c827d079c03e123a6763b2808e9418449071c47a023832900fc9f2023803d053c186305403f49a8c7e112814e00f8e2211d823a4f584aa9588bae3a4804a1f881220a6804a1f0813e1f881221af826226e8e222f7835a29583a62cd81c60e1837a03d414f00f8e22012809a27c827e31d8c6a11e808e04e844a9588ac22eb849208d814e183a26a1f0889e04f878a204403f012803e1258492079827f0239269079ce220268c7631a800234f8fba079849a01c8a0e4ae8cce36e850d079ce2211e827e08da26a183403f01289f241e807233380de00f81e63e483b500fc0723338e22945803e07e40c314a80c239a8e4a143465307e8e56066409b026a339091c8c204f401b06e8152276801a03f8055026c09a8f58bae091409b0268c86194467b2568b0a258466b84c86670ec8fe684e465314f8452a0ba6fa3ac46471cf810d127c49e778457f0c8848d0fcc24a12343c70f1894615f405301483f118cc05218c4643014864518ec0529e746230148cd1187c05231546130149811182c05261a460701498c117bc05259145eb01498d9179c05260c45cb0149825085c5ca085452b03083c238f8529172c7521d3874a8214557155813d05cc04a1728171178deae7a98e267aa45d33e286fd173c122a1181b1171cf722cf45c3189839a7c1869a7ef45ab6b5848d166c0422f6456329889a6271922e475890e49da7e2073455f04f846211e427b4ff848d06fcbda2da81be2928b3609e455721b882508ac22a3fa4547118813d150c65204f45333c8813d148c362073451f0508ece123451b2cd8431142ca0611e44e30d9925e073435b15e8b890cac13a95842c349781190afc0760b582de0438151095c2560c386be55e42272d38ed21234217098813d072c3ba138413f08581ca06182c2116804a04f85222eb851e2f6413f01c845a01282be089813e2d18abe06181ca3058bda55d8b6a0ca851a0728d3e06182c204f85fa0dd9676242958e97a835a24392d606e8a4a49fa622151431f02084490afc1ca06182c209c8496124832a2f38545089c1ca06182c204f8dee0128c161d68a9d072c216123818607282c1085c38604fc13e06182c104fc31e04f848e4ff8546) (ReplayFast.packedGroup 6 0x8803209643af20080210ead40200843a71dc8021090c03209080210e7d08e00841ff008803207f41fb07e802107cc03207c80210abc02200c82ad07bc03207b80210dfd376008437398880210dbc02200ca0fd0d9e492008436349b80210d6c0328e8419f06780210c8ce3e008430f17e80210bfce6200842eb36d80210adce2600842b334f80210a5c0328f6802105ec03205e429300c879d0a3c032120427b38b802108bca6200841eb29d8021076ce6a00841c3394802106dce3a00841af29f802106ac0323ee415b0568021051c146008418f3338021062ca6a00841772a08021059cdba00841271768021047ce82008410f00c80220b78595036c0325b240cf2c99c7274e84e6753402303382ea94182fe2f983f209e802208b8a5a036860616a804a1ce82e6231832d036c10e13e891229340cf13e837a09e802206183d21b3818e070830e0fc85ea00c82e22e581ea2d088d603380da0a38af621382d9008c03204792ba13e827a0828a6626982ea04383860dea50617b88321728be644386ae0fc804a06080220a488d611291e60f38575047c5aa012811e059854605d8126062829606b418b1f884fa0de83860cb80f505dc15613e416701284fa1f08126055c5f601c412715f810e0ba8199047c03205d84f9043c32209e906a13e81860f4810e0b6811e060818a1ab86cd047c03204781860c882e213e827a0f48a66269906a0a4812694185e9049d1e62358b422148219047d06a0fc8be5043c38613e410300c941503ec44201c40eb049a59e06a4023007802102bc73a04740332ec80322f64093855819a3f9a149019c566067403303a8032012851601c80fa27e85f60598066a0b80ae043406701c80fa0248066040810f27d8bde145807203e809206d837e04340fb14581b60d689f601980ea0558a860ad832a2f78072045804a1f082620de889e1f8861a04889120db967a2d080fa470818655f86cd037c25e06a856a049870608540671458066037832a0ad40df14581b6076809201c406706d807201980ea012815615f89fa14581da01c80de333836203782b2a0143633e483b67928fe63e29e510d6c03200f43473888bf504fdc1a04f40c738880c50cdce223d642a70a9813d0ccce22272432b38883a50c9d05204f4323201848d0c4c32604f430f4c6848d0c2ce22264405338880510c1c74613342970a5813d0c0ce2228342ff0ff848d0bbc7aa04f42eb427848d0b7ce2211a42cb388863900bc02e04f42bf388861d0a6ce220eb4287196813d098dbce04f425b388a321092c70a04f42433889a6d081d5be04f41ff388a6d107ece2227841f338893e907bce229ae41df400813d075c65e04f41c30ba848d06ec63604f41b30fe813d06be2ca123419f38887c505bc33604f416b1e3813d058c33204f415b3888e09051ce2238341430f8813d04dc3da04f412f193813d047c746223411321c813d02cc65604f4067019809327e851699d81b612380de33385fe9fa80ea012849e3e184f5019c06603a8049019c1b600c8092044846204f8fd205589fa059851607681fe07b80b202e8066047848e17f812e3e18f7a2cf80af1da9ced019cfd213b8065024cfd202b803205589fa059851613181b607681fe07b85b202c80ba45581363a7809104dc48e17f8cce73aa13284f85c619940af00c816614580ae051413358481f904bc7c2066410f01d81ed040caca2b3830e1cf832e1ce867206c402300881dd022cf7e0434033050851627e803204e907e05a8316022800d00cc9fa0508516044808a00c816a040813204d81f204b415799d819d00cc51601d816a00c814707b81b5050c242145413714585f20ad40d341380d104ae11a77b894684f40d30f18585031e3e6272a15101ac06a07d40b71c0874101fc1ce14899be0d98411006c47204f401706681fa39a8205001c01a12683220238016001807e14f848e00f809a2a080961148c6a01c8d6e02b81ed025c03e8b8407f023803e01fa2e2112407f0068006005808e0c8849a00f809a01f848e01c812a025a4fe35b40978b8a65901fc03e01892f1001c07200f801a025803e8d1804a006849a023807e026801605880060c8848e02d80d213a80c5043d25e0cb810d031c1ae03140d30dca5423de82fe07b40c7128a22e3f9815902dd23a7eca03e8928e1a950842631183aa88b40970c8848e061853901fc01a0c8848e1268a8200f84c202d40170068322123849a00f856e15a80162a084c2025a65601f4097006856e00f8322123849a0058a82130809502dca8214f8129025c48e29c86b501fc37a1904017006855a15a839e0238322123849a00f84ea01f80b607f837210680c604f826240083e22de801696782be12e4017489801501fc01a13a855a15a8322123803e01f813e0318c6a02540c7128a1f61d3a0b682c8e2682e409700f808e050407f00f9576006856e00f800601f84c2156856a19784ea0e7808e1268286025a35e2b081363ef8d2a))))) (q (ReplayFast.packedGroup 6 0x27a24e3e48089027cd2e07a91da2e882de134803e7c880421248222181a3ee269836203b8dae08a85ea17285b63e88111022c012022a235018c06202740a309c85a5018c0960ab82de13481ee07f800a0a58c76018804209c4063002854e14684320418b2601880ba061815a48da71616c409f02582ae07b81fe00480720149cf27d7a13a0938426801409705382ae07b82de00482420028f92014a155011c1ee0c282ae0b784d21e091d634b804a0048b5201087c2057815201d8ba20e5822e0118fea29681ea2348f9a021854e09083be0028d16101820a140a5c2141408703f84a601581de0bb814202c80b501dc2de05782ae07b804a00487e201a80720c3a1567d7a1163e48486581818e84e406b0ab81ee0b7803e04081e231d81aa0a5836e0028402049816685340472e889d5003c00e05c403b02586d9004c14e00486d61cd8f8a3e38f7600e804601c825e1e8902e9bb81fe32d8fce147806a12d8085011c03a0048f363ce8f1e1b58f8a3e38f761cf80da01d82c212b823208d830a07181ca0ef8c3900ec0121b58f8a3e3873e72a803a01c9d4e72a843a1099cf69149cb100edd4e71c843e01c4013048804a01180123e38f8a00e8c2a02780a21f88211028c3163048086061814500ec04600e8f8a0c5a5ee00f923901adfc27f482b67f340473e2814e004803a011939e3e3804a04880721bf806a07f862e028406b01c8122012817201087e2126805a01a40a31f88069011d39e72a83ea723869a048403b0538f8e3e2835a00e8ace2b09512033403b3e28f8e05380128a4803a3cc835a012812201c80aa94c80a209787a215680dd00ec1223e280128a4814e3e3803a0db807202a856601180f201a825e095821502ac072016a50694c825d00ecf8a3e3803a0a5804e0844087010849900eca6e30a4013053803a3dd8f8e3e280120b78c7207c836ea078296a0081c6344803e0f7a5ee2bb8086096a28a04f8252a08823601580aa18340130538f8e3e280d6012812202ba14a7f3801289640d70538f8e3e2939e012812202ba14a79880fa89640af1f88441028c7e222e409f31c8295023c1a63c3405f02b81da070815603d9de208381da070815603d9de2035a10e042809a023813a7d58a5a0f882fe8528cc60e894de183809e028858a0a692ca0159e7e0c1805e413870605b813503dc1da03581c2055a10e29680f68b8831d03dc15607680d6070a10e0268a5a0f8808e05d80f67d5417704e8415055c4be042c1c203581b604288e204ea2220238179042c0d607681c2843808e04e8179035ca5a33188d224f854e03584be24f80ae33188d2296854e07681c204282020419e7d042c0ae07081da24f84c67d58a5a0f88cc6234854e03dc0fe01c81a626b40af0b784d1020c2d20ba8611010c0f6010840201c8082061845a0b8814e04280ae15082060cf81820f340af055808203d832a116804a010840206182e220f810a02b842e1f081b1042c0420de83ed010c0f60ca8082055845a0128186010810a20e844e10b4043116814e01280f601c808205581760e780421508206060819a0b983ce082419b020817601082060b3845a053804a06b80f60ca81561cf81221f8834206684363df82c5010c156116804a0e781ae03d832a01c83da1f083b6010820905dc186116814e01281ae03d832a01c808205585e60df83d205d87c20ed80430d0818e01041770b3818601c854218886b21cf82660d4413f8a2841503dc0720208156116804a053813e05d818e0de818601980f609883ee1b382b23e7811e49c927622b8782212834a07e826503dc7c20ed81d603d41fb14c8262074413f1168072020832e053804a02087e20de80f604f83ee09881d71ce83c60cf413f053804a0208066055839e0d292c245688be206882a1518262075859a18640f706182e21b382621ce836625492c245683a9020c21a03d8082022c18e01c408311480f60e1813e06182da3f4828e0ac81560e782f6331804201881ce10c80820789d3e000a2461f88089078cc7607e836e14d413f06181e20b640f7114844a05583860de828e03d854234c845a012814e0ac811e49c913e22ba5ea0b68312092826e04f85ee1118dae0608269114c1ae0e1828d112c1560e1828e0ed8219019c45a0438049008c06600843470d18021031c0c6008401700580210b5d1ca008427f0b58021053c14e008403300c827d110c652008442b15880210cdc33600840e70398021030c0c2008441f13f8021105c032958417305c80210b8c0320b8431f00c831d0ccc332008432b0ca80210cfc0320cf440719d8021100c0324ae4213084802103bc0ee00843ff27480210c2c02200c8309014c05200843fb1db80210fcc63200843030c080210fbc03227742df00c82de00842a30a880210b2c2ca00843e32e980210f6c5de00843cf15480210afc0320af80210d2c34a008429b0a68021052c03205243c71ec8021038c0e2008436b00c83690edc71a008425b) (ReplayFast.packedGroup 6 0x21a3f4800a048800e019800601280421f8849a00082b20088401002c00a00380720198006053804a004804212680161cda5be00780021f08019007c2b200781f63f9a061006c042126873696f8072816801e0618019007c4020f9833d006c736010849a96fa05a01c8622000a2723f58f820a1873e16f8cc600683ba0e0802e010827200e8bd600a862a091401b18881ea047803a4399271005cf92002400f004804a05380060028f920188091002c06601c80060128012005800a0c38669002c006002803e0058226026847a01c8012063800e0fe805e3df84e20234017002803e010809a01c849a005801a06381b6061823212c819e01f401b001800a00f8042126801e000809a01c80127eda256751869e04882327928422006a041007c01601282b2070827a100801e008c2a206182bd007c012012800a0268006053813201080723f987e289781223df823214ba59668a871e26c8732032a2ce94b4017002809a001804a004801e00880160ce8fe67eb40230f08fe688d40170128012001800a026801e0ac840201c818e109818600582be10682a20d78fe6079a039007c0720009fa6890a22e74f84261a7a032048801b1cda6ed005c52235ba8a6073400f053804a11e800e017803e180400b01c80160028042001804a004801a048801e1f885c23c1800206381c2028401b0618072005800a012810e010800605380121cf873600887c200c801a1b9862a00e802600d82b2152a6ed00ec30e010833e34c80820b486120ac83ae4b5837649f81d2107837206f82e500dc0260ac802a188a0567b28ad680a402b064a5ea20d85ee4b483e69bd40270a381920b8401b001800a01c81861cd80220058ad2004873e00a86be94b8019008c04a043804200082b20af833e0a883c600c8401006c18601c804a04380421f08032102802600d801a091823a2f6401b1f0816204380320618c8a00689e60c98f9600e889e0a7816a00882722f48492063817e052402306f8022039403b08f807a04681c900dc47a057860e041846d00cc49a15740270618072010840a225847600d81ba0a7823e2f6401f01c8ad2048a5321f88f0624e83a616380f201640170048006002804a0078b020a482b209f80021f881221b9862a04b860a1cf866e0648015007c012012814e01c801e1f887c204886be7c8810e1cf873619b860a06185ea0dd890a59e8556172401f012800600480020ac8025002c04a0438006004800a0f281221f880020ac801e009df220a4401f0128006043800a0f281221f880020ac80720c380122b4801e3c1a5320aa96ee0e985820e383920e682f268a80a616e400b002a6fa007c042001804a00480720c3801e19a83561f9818e0708fe609c83fd007c10e136400b012800605380129be810e0108b020a482b200087e2048832e1ae873619b80720b2860a002849a172890a005400b84ca146832a10e0029ed5001c2de13c8005005c18617a400b063806d001c2de0028dae005800631d803e00c81e20618331005c072010801e014804607f804a0049f220c380261f8867e18983b294c8015009c0520108012012802629681227c882de0cb802a00e84d2015403b29681ea062828e02281a9009c00a00780420049f220c38d2e053802609c849200e832e06183f100ec11e4a191ce00e80e2181403b047928647392763388b420b581aa2358d260be8679009c01e01481ee847401f007812200281b636b805207f82de1cd8072009803e0da800609381ee3c3402701c818e07f80ea01081b607b8075007c00a06d8322014804607c81fe012804e009804200740270ce86a61a483f60098455007c01e19f803a0d3401f010867e1a786a61a4801e009845e00ec23e005401f0f5823e0079d9e01c4027095a6e21c18289002c1ee00240170b7807212681221f8893a310801d002c2de134804a00280421f88052053801601482360c640170458015002c0520b78122010815e00e800a01a8086009827622c8195009c14e009873e3df8bda2d982c1021c0420148236183814e014808601081fe124809608782ba22980d20d1409701488b222781a2284836e1678301021c8ba22c812901ac00a04880420c280520128272015400b00e82de0108152057830a0148d2e053804a234803e31d810207882960db8d1200280c284987c2049808601a403b0b781220c28052012809600ea36d025ca5a010812201581ea06281aa0cb828e022c1be0dd83ed015c2de0108152057854e03f80562f9828202f87c20a9407718382363c3405307f82de05382423188d0e3448d1607b82ae0028042014406b100820a2e88429014cf9201480c60cd8c0e14d401f0b784de126840e104824e1cd801e17340630c38071011c2ae07b82de0048046010815e01a809601883920e2839a16081da44685a608d838d018c0420538075011c14e011927647a81ee012801201881ea)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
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
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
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
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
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
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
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
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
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
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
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
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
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
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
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
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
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
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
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
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  intro h16 h32 h70 h78 h84 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u108 := (R u124 (R u112 (R u107 (zu 43 1 [42,47,59] (by decide)) 107) 112) 124)
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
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
  have good : Claims4 f s32361 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 61 1 [60,53,29] (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z980,(zp true [14,61] [16] 1 0 (by decide)),Z980,Z980⟩,⟨Z1563,(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),Z1563,Z1563⟩,⟨(R u49 Z2505 49),(zp true [28,61,62] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,(zb 17 3 (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),Z176⟩,⟨Z1149,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z1780,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1780,Z1780⟩,⟨bk49.2.2.1.1.2.2,(zp false [29,30] [40] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u16 Z362 16),(zb 41 1 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),(R u16 Z362 16)⟩,⟨(R u32 Z1221 32),(zp true [7,35,62] [] 0 0 (by decide)),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u70 Z1987 70),(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2831,(zp false [3,29,30] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z593,(zp true [7,26] [32] 0 1 (by decide)),Z593,Z593⟩,⟨(R u92 Z1387 92),(zp true [11,26,55] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2205 u108 108),(zp true [22,37,61] [] 0 0 (by decide)),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z2963,(zp false [9,39,54] [] 0 0 (by decide)),Z2963,Z2963⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zl 62 0 [63,60,54,46,30] (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1008,(zp true [26,55] [16] 1 0 (by decide)),Z1008,Z1008⟩,⟨(R u32 Z1582 32),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨bk49.1.2.1.2.2.2,(zp true [38,41,62] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 22 3 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1166,(zp true [7,14,55] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1850,(zp true [14,25,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2749,(zp false [39,57] [40] 1 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨(R Z404 u80 80),(zb 51 0 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),(R Z404 u80 80)⟩,⟨Z1276,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z2041,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z2041,Z2041⟩,⟨Z2848,(zp false [3,39,57] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R u16 Z683 16),(zp true [11,22] [16] 1 0 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(zp true [11,37,38] [] 0 0 (by decide)),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk43.2.1.2.1.2.1,(zp true [25,37,38] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2991,(zp false [17,23,29] [] 0 0 (by decide)),Z2991,Z2991⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R u112 (zu 63 1 [62,61,47] (by decide)) 112),(zp false [20,24,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1091,(zp true [37,62] [32] 0 1 (by decide)),Z1091,Z1091⟩,⟨Z1617,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1617,Z1617⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,24] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z300,(zb 28 2 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),Z300⟩,⟨Z1185,(zp true [7,21,55] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1876,(zp true [14,35,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2775,(zp false [3,17,39] [] 0 0 (by decide)),Z2775,Z2775⟩⟩,⟨⟨Z480,(m.conC 9 (by decide)),Z480,Z480⟩,⟨Z1312,(zp true [11,14,28] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2068,(zp true [21,26,28] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z2866,(zp false [6,23,63] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1504,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1504,Z1504⟩,⟨bk109.1.2.1.2.1,(zp true [26,28,55] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [17,29,53] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 3 0 (by decide)),(zp false [20,54,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1125,(zp true [7,11,25] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2626,(zp false [20,30] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z336,(zb 35 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z336⟩,⟨(R u32 Z1203 32),(zp true [7,25,55] [] 0 0 (by decide)),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1943,(R (zp true [19,21,25] [] 0 0 (by decide)) u84 84),Z1943,Z1943⟩,⟨Z2804,(zp false [3,20,39] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 61 5 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1337 92),(zp true [11,21,37] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [21,38,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2884,(zp false [9,17,57] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨Z907,(R (zp true [13,55] [16] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨(R u32 Z1523 32),(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk109.2.1.2.1.2,(zp true [26,41,55] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨bk109.2.2.2.2.1,(zp false [17,51,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 61 1 [57,53,29] (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R Z985 u84 84),(R (zp true [19,25] [16] 1 0 (by decide)) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1569 u78 78) u96 96),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk113.1.1.1.1.2.2,(zp true [35,55,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z189,(zb 18 1 (by decide)),(zp false [23,33,54] [] 0 0 (by decide)),Z189⟩,⟨Z1153,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨bk43.1.1.2.1.2.2,(zp true [14,21,22] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.2,(zp false [29,53] [40] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z372,(zb 42 0 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),Z372⟩,⟨Z1237,(zp true [7,38,41] [] 0 0 (by decide)),Z1237,Z1237⟩,⟨Z1996,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1996,Z1996⟩,⟨Z2836,(zp false [3,29,53] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(zp true [7,61] [32] 0 1 (by decide)),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u92 Z1391 92),(zp true [11,28,37] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.1.2.2.2.1.1,(zp true [22,41,55] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2971,(zp false [17,18,29] [] 0 0 (by decide)),Z2971,Z2971⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111),(zp false [18,53,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1064,(zp true [28,35] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨Z1587,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1587,Z1587⟩,⟨bk49.1.2.2.1.2.1,(zp true [41,55,61] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z276 70),(zb 23 2 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),(R u70 Z276 70)⟩,⟨Z1172,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),Z1172,Z1172⟩,⟨Z1858,(zp true [14,26,35] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2756,(zp false [53,57] [40] 1 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 53 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1283,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨(R Z2047 u111 111),(zp true [21,22,28] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2852,(zp false [3,51,57] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z764,(zp true [11,35] [16] 1 0 (by decide)),Z764,Z764⟩,⟨Z1471,(zp true [11,37,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk45.2.1.1.1.1,(zp true [25,37,62] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [17,23,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u124 (zu 63 1 [61,59,55] (by decide)) 124),(zp false [20,29,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1096,(zp true [41,55] [32] 0 1 (by decide)),Z1096,Z1096⟩,⟨(R Z1621 u96 96),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z319,(m.conC 5 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z319⟩,⟨Z1189,(zp true [7,22,26] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R Z1885 u108 108),(zp true [14,37,62] [] 0 0 (by decide)),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2779,(zp false [3,17,63] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z495,(zb 57 3 (by decide)),Z495,Z495⟩,⟨Z1316,(zp true [11,14,41] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2082,(zp true [21,26,61] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2870,(zp false [6,29,54] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1509,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1509,Z1509⟩,⟨Z2329,(zp true [26,35,55] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [17,30,51] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨Z148,(zb 6 1 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z148⟩,⟨(R u70 Z1131 70),(zp true [7,11,37] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1731,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1731,Z1731⟩,⟨(R Z2650 u60 60),(zp false [20,53] [40] 1 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z346,(zb 37 0 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z346⟩,⟨Z1208,(zp true [7,26,37] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨(R Z1967 u6 6),(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2811,(zp false [3,23,30] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 62 2 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1347 92),(zp true [11,21,62] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2155,(zp true [21,61,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2889,(zp false [9,23,51] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R Z931 u84 84),(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1528,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z1528,Z1528⟩,⟨(R u112 Z2475 112),(zp true [26,55,62] [] 0 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3158,(zp false [17,54,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zl 61 1 [60,63,57,45,29] (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z992,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),Z992,Z992⟩,⟨(R u32 Z1574 32),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨bk113.1.1.2.1.2.1,(zp true [37,41,55] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 18 5 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),(R Z193 u84 84)⟩,⟨Z1158,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z1158,Z1158⟩,⟨bk107.1.1.2.2.1.2,(zp true [14,21,35] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [29,63] [40] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 Z383 70),(zb 44 1 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),(R u70 Z383 70)⟩,⟨(R (R Z1252 u84 84) u96 96),(zp true [7,41,55] [] 0 0 (by decide)),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨Z2020,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z2020,Z2020⟩,⟨Z2840,(zp false [3,30,33] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u92 Z1395 92),(zp true [11,28,61] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2225 43),(zp true [22,61,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2978,(zp false [17,18,54] [] 0 0 (by decide)),Z2978,Z2978⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111),(zp false [18,57,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1070,(zp true [28,61] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨Z1609,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1609,Z1609⟩,⟨bk113.1.2.2.1.1,(zp false [3,17] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u70 Z289 70),(zb 24 3 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),(R u70 Z289 70)⟩,⟨Z1177,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z1177,Z1177⟩,⟨Z1863,(zp true [14,26,55] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2763,(zp false [3,6,29] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z455,(zb 54 1 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),Z455⟩,⟨Z1293,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨Z2052,(zp true [21,22,41] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2857,(zp false [3,53,63] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [11,38] [16] 1 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1493,(zp true [11,38,62] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨(R u45 Z2312 45),(zp true [25,41,55] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk107.2.2.2.1.1,(zp false [17,23,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1102,(zp true [55,62] [32] 0 1 (by decide)),Z1102,Z1102⟩,⟨(R u32 Z1629 32),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨bk113.2.1.2.2.1,(zp false [17,51] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z324,(zb 31 3 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),Z324⟩,⟨Z1193,(zp true [7,22,61] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1890,(zp true [14,38,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2784,(zp false [3,18,29] [] 0 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨(R Z506 u78 78),(m.conC 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1326,(R (zp true [11,19,21] [] 0 0 (by decide)) u84 84),Z1326,Z1326⟩,⟨(R u112 Z2086 112),(zp true [21,35,37] [] 0 0 (by decide)),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2875,(zp false [6,33,63] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1515,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1515,Z1515⟩,⟨bk45.2.1.2.1.2.1,(zp true [26,37,41] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z161,(zb 9 3 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),Z161⟩,⟨(R u70 Z1135 70),(zp true [7,11,61] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1754,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1754,Z1754⟩,⟨(R Z2654 u60 60),(zp false [23,29] [40] 1 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z350,(zb 37 4 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),Z350⟩,⟨(R u32 Z1212 32),(zp true [7,26,61] [] 0 0 (by decide)),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1975,(R (zp true [19,25,28] [] 0 0 (by decide)) u84 84),Z1975,Z1975⟩,⟨Z2818,(zp false [3,23,53] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,11] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1353,(zp true [11,22,55] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2178,(zp true [22,26,61] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2893,(zp false [9,24,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z936,(zp true [14,25] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u32 Z1532 32),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(zp true [28,37,62] [] 0 0 (by decide)),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,⟨Z3173,(zp false [18,20,51] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.sepC 62 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z999,(zp true [25,38] [32] 0 1 (by decide)),Z999,Z999⟩,⟨(R u32 Z1578 32),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk113.1.2.1.1.2.2,(zp true [37,55,62] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 20 3 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1162,(zp true [7,14,26] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1833,(zp true [14,21,61] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2736,(zp false [30,54] [40] 1 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨(R u70 Z391 70),(zb 48 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),(R u70 Z391 70)⟩,⟨Z1258,(zp true [7,55,62] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z2028,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Z2028,Z2028⟩,⟨Z2844,(zp false [3,33,57] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1442 92),(zp true [11,35,41] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.1.2.2.2,(zp true [25,26,61] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u124 Z2986 124),(zp false [17,20,39] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R u32 (zu 63 0 [62,61,31] (by decide)) 32),(zp false [20,23,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1077,(zp true [37,41] [32] 0 1 (by decide)),Z1077,Z1077⟩,⟨Z1613,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1613,Z1613⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,63] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u70 Z296 70),(zb 26 2 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),(R u70 Z296 70)⟩,⟨Z1181,(zp true [7,21,25] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1869,(zp true [14,28,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2770,(zp false [3,17,20] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z474,(zb 55 0 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),Z474⟩,⟨Z1304,(zp true [11,14,21] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2059,(zp true [21,25,28] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2862,(zp false [6,18,30] [] 0 0 (by decide)),Z2862,Z2862⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(zp true [11,61] [16] 1 0 (by decide)),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1497,(zp true [11,55,61] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk109.1.2.2.1.2,(zp true [25,55,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u124 Z3079 124),(zp false [17,29,30] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 0 4 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1110,(zp true [7,11,14] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u32 (R u16 Z1639 16) 32),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨bk113.2.1.1.2.1,(zp false [18,63] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z331,(zb 33 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z331⟩,⟨Z1197,(zp true [7,25,35] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk109.1.1.2.1.1,(zp true [14,55,61] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2795,(zp false [3,18,54] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R Z510 u78 78),(m.conC 7 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1333 u28 28),(zp true [11,21,22] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u112 Z2093 112),(zp true [21,35,62] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z2879,(zp false [9,17,23] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z896,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z896,Z896⟩,⟨Z1519,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u84 84),Z1519,Z1519⟩,⟨(R u112 bk109.2.1.2.2.2.2 112),(zp true [26,38,41] [] 0 0 (by decide)),(R u112 bk109.2.1.2.2.2.2 112),(R u112 bk109.2.1.2.2.2.2 112)⟩,⟨bk109.2.2.2.1.1,(zp false [17,39,63] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z166,(zb 13 1 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),Z166⟩,⟨(R u70 Z1140 70),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1771,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1771,Z1771⟩,⟨(R u124 Z2668 124),(zp false [23,57] [40] 1 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z358 16),(zb 38 3 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1217,(zp true [7,28,61] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨(R u70 Z1982 70),(R (zp true [19,25,62] [] 0 0 (by decide)) u84 84),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2823,(zp false [3,24,29] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z565,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z565,Z565⟩,⟨(R Z1381 u28 28),(zp true [11,25,38] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2201,(zp true [22,28,61] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z958,(zp true [14,37] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1538,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1538,Z1538⟩,⟨bk49.1.1.2.1.2.1,(zp true [28,41,61] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3181,(zp false [18,23,30] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 61 1 [63,57,29] (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z981,(zp true [14,61] [32] 0 1 (by decide)),Z981,Z981⟩,⟨(R (R Z1566 u78 78) u96 96),(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk113.1.1.1.2.1,(zp true [35,37,41] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z178,(zb 17 4 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),Z178⟩,⟨Z1150,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z1781,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1781,Z1781⟩,⟨bk49.2.1.2.2.2.2,(zp false [29,39] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z363,(zb 41 2 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),Z363⟩,⟨Z1224,(zp true [7,37,41] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨(R u70 Z1988 70),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2833,(zp false [3,29,33] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u92 Z594 92),(zp true [7,28] [32] 0 1 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1388 92),(zp true [11,26,61] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2206,(zp true [22,37,62] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2965,(zp false [9,51,57] [] 0 0 (by decide)),Z2965,Z2965⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zl 62 0 [63,58,54,46,30] (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1042,(zp true [26,55] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1583,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1583,Z1583⟩,⟨bk49.1.2.2.1.1,(zp true [38,55,61] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 22 5 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1167,(zp true [7,14,61] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1853,(zp true [14,25,61] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2750,(zp false [51,53] [40] 1 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z406,(zb 51 1 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),Z406⟩,⟨Z1278,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨(R Z2043 u111 111),(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2849,(zp false [3,39,63] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R Z696 u6 6),(zp true [11,26] [16] 1 0 (by decide)),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1466,(zp true [11,37,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.1.1,(zp true [25,37,41] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2997,(zp false [17,23,30] [] 0 0 (by decide)),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(R u124 (zu 63 1 [62,59,55] (by decide)) 124),(zp false [20,24,63] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1093,(zp true [38,41] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1618,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1618,Z1618⟩,⟨bk113.1.2.1.2.1,(zp false [9,29] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z308,(zb 28 4 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z308⟩,⟨Z1186,(zp true [7,21,61] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1879,(zp true [14,37,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2776,(zp false [3,17,51] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨Z484,(zb 55 4 (by decide)),Z484,Z484⟩,⟨Z1313,(zp true [11,14,35] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u112 Z2077 112),(zp true [21,26,37] [] 0 0 (by decide)),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2867,(zp false [6,29,33] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1505,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1505,Z1505⟩,⟨bk109.1.2.1.1.2,(zp true [26,28,61] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u124 Z3089 124),(zp false [17,29,54] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 3 2 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u70 Z1127 70),(zp true [7,11,26] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2628,(zp false [20,33] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z340,(zb 35 1 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),Z340⟩,⟨Z1205,(zp true [7,25,61] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z1964,(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),Z1964,Z1964⟩,⟨Z2807,(zp false [3,20,51] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 62 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1344 92),(zp true [11,21,38] [] 0 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [21,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2885,(zp false [9,17,63] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z908,(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z1525,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1525,Z1525⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [26,41,61] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zu 61 1 [53,45,29] (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R Z986 u84 84),(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk113.1.1.1.1.2.1,(zp true [35,61,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 18 2 (by decide)),(zp false [23,33,57] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨Z1154,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨bk43.1.1.2.2.2.2,(zp true [14,21,25] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 42 2 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),(R u16 Z373 16)⟩,⟨(R (R Z1248 u84 84) u96 96),(zp true [7,38,55] [] 0 0 (by decide)),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2006,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z2006,Z2006⟩,⟨Z2837,(zp false [3,29,54] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z618,(zp true [7,62] [16] 0 0 (by decide)),Z618,Z618⟩,⟨(R u92 Z1392 92),(zp true [11,28,38] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.1.2.2.1.2.1,(zp true [22,41,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u124 Z2973 124),(zp false [17,18,30] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zl 62 1 [63,60,58,54,30] (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1065,(zp true [28,37] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1588,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1588,Z1588⟩,⟨bk49.1.2.2.2.2.2,(zp true [41,55,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u70 Z277 70),(zb 24 0 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),(R u70 Z277 70)⟩,⟨Z1173,(R (zp true [7,19,25] [] 0 0 (by decide)) u84 84),Z1173,Z1173⟩,⟨Z1859,(zp true [14,26,37] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2757,(zp false [53,63] [40] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 53 2 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1286,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨(R Z2048 u111 111),(zp true [21,22,35] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2853,(zp false [3,51,63] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z767,(zp true [11,37] [16] 0 0 (by decide)),Z767,Z767⟩,⟨Z1477,(zp true [11,38,41] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.1.2.2.1.2.2,(zp true [25,38,55] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [17,23,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R u124 (R u112 (zu 63 1 [61,59,47] (by decide)) 112) 124),(zp false [20,29,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1097,(zp true [41,62] [32] 0 1 (by decide)),Z1097,Z1097⟩,⟨(R Z1623 u96 96),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z320,(zb 31 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z320⟩,⟨Z1190,(zp true [7,22,28] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R Z1887 u108 108),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2781,(zp false [3,18,20] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨Z500,(zb 57 4 (by decide)),Z500,Z500⟩,⟨Z1317,(zp true [11,14,55] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u112 Z2083 112),(zp true [21,28,55] [] 0 0 (by decide)),(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨Z2872,(zp false [6,29,63] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1510,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1510,Z1510⟩,⟨bk45.2.1.2.2.1,(zp true [26,35,61] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u124 (R Z3099 u108 108) 124),(zp false [17,30,53] [] 0 0 (by decide)),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z158,(zb 6 2 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),Z158⟩,⟨Z1132,(zp true [7,11,38] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1742,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1742,Z1742⟩,⟨Z2651,(zp false [20,54] [40] 1 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z347,(zb 37 1 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),Z347⟩,⟨(R u32 Z1209 32),(zp true [7,26,38] [] 0 0 (by decide)),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1968 u6 6),(R (zp true [19,21,61] [] 0 0 (by decide)) u84 84),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2812,(zp false [3,23,33] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 62 3 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1348 92),(zp true [11,22,26] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2175,(zp true [22,25,41] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2890,(zp false [9,23,53] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨(R Z932 u84 84),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1529,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),Z1529,Z1529⟩,⟨(R u112 (R (R Z2482 u108 108) u111 111) 112),(zp true [26,61,62] [] 0 0 (by decide)),(R u112 (R (R Z2482 u108 108) u111 111) 112),(R u112 (R (R Z2482 u108 108) u111 111) 112)⟩,⟨Z3165,(zp false [17,57,63] [] 0 0 (by decide)),Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zl 61 1 [60,63,53,45,29] (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z993,(zp true [22,55] [32] 0 1 (by decide)),Z993,Z993⟩,⟨(R u32 Z1575 32),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk113.1.2.1.1.1,(zp true [37,41,61] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z194,(zb 20 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),Z194⟩,⟨Z1159,(zp true [7,14,21] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk107.1.1.2.2.1.1,(zp true [14,21,37] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [29,63] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z385,(zb 44 4 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),Z385⟩,⟨(R (R Z1253 u84 84) u96 96),(zp true [7,41,61] [] 0 0 (by decide)),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2021,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z2021,Z2021⟩,⟨Z2841,(zp false [3,30,39] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1397,(zp true [11,28,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.1.2.1,(zp true [25,26,37] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u124 Z2983 124),(zp false [17,18,63] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111),(zp false [20,23,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1071,(zp true [28,62] [16] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1610,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1610,Z1610⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z292 70),(zb 25 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R u70 Z292 70)⟩,⟨Z1178,(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),Z1178,Z1178⟩,⟨Z1864,(zp true [14,26,61] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2764,(zp false [3,6,39] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z459,(zb 54 2 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),Z459⟩,⟨Z1299,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z1299,Z1299⟩,⟨Z2053,(zp true [21,22,55] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2858,(zp false [3,57,63] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,38] [32] 0 1 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1494,(zp true [11,41,55] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk109.1.2.2.2.2.1,(zp true [25,41,61] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 0 1 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1104,(zp true [61,62] [16] 1 0 (by decide)),Z1104,Z1104⟩,⟨(R u32 (R u16 Z1633 16) 32),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z325,(zb 31 4 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),Z325⟩,⟨Z1194,(zp true [7,22,62] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk45.1.1.2.2.1,(zp true [14,41,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2785,(zp false [3,18,30] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R Z507 u78 78),(m.conC 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1327,Z1327⟩,⟨(R u112 Z2089 112),(zp true [21,35,38] [] 0 0 (by decide)),(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨Z2876,(zp false [6,39,51] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1516,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1516,Z1516⟩,⟨bk45.2.1.2.1.1,(zp true [26,37,55] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,39,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z162,(zb 9 4 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z162⟩,⟨Z1136,(zp true [7,11,62] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨Z1755,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1755,Z1755⟩,⟨(R u124 Z2659 124),(zp false [23,39] [40] 1 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z351,(zb 38 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z351⟩,⟨Z1214,(zp true [7,26,62] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨(R u70 Z1976 70),(R (zp true [19,25,37] [] 0 0 (by decide)) u84 84),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2820,(zp false [3,23,54] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,11] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1358,(zp true [11,22,61] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨Z2180,(zp true [22,26,62] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨bk49.2.2.2.1.1,(zp false [9,24,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z941,(zp true [14,26] [16] 1 0 (by decide)),Z941,Z941⟩,⟨(R u32 Z1533 32),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),(zp true [28,38,41] [] 0 0 (by decide)),(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112)⟩,⟨Z3176,(zp false [18,20,57] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 62 0 [63,54,30] (by decide)),(zp false [18,39,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1001,(zp true [25,61] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨(R u32 Z1579 32),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨bk113.1.2.1.1.2.1,(zp true [37,61,62] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 20 4 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1163,(zp true [7,14,35] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1837,(zp true [14,21,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2742,(zp false [33,53] [40] 1 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨(R u70 Z392 70),(zb 48 2 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),(R u70 Z392 70)⟩,⟨Z1266,(zp true [7,61,62] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2029,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z2029,Z2029⟩,⟨Z2845,(zp false [3,39,51] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp true [11,35,55] [] 0 0 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk107.1.2.1.2.2.1,(zp true [25,28,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u124 Z2987 124),(zp false [17,20,51] [] 0 0 (by decide)),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R u32 (zu 63 0 [62,55,31] (by decide)) 32),(zp false [20,23,54] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1083,(zp true [37,55] [32] 0 1 (by decide)),Z1083,Z1083⟩,⟨Z1614,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1614,Z1614⟩,⟨bk113.1.2.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),(zb 26 5 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),(R (R u70 Z297 70) u78 78)⟩,⟨Z1182,(zp true [7,21,26] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1870,(zp true [14,35,41] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2771,(zp false [3,17,23] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨Z475,(zb 55 1 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z475⟩,⟨Z1305,(zp true [11,14,22] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2061,(zp true [21,25,55] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2863,(zp false [6,20,23] [] 0 0 (by decide)),Z2863,Z2863⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(zp true [11,61] [32] 0 1 (by decide)),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1498,(zp true [11,55,62] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk109.1.2.1.2.2.2,(zp true [25,61,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [17,29,33] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 4 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1113,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),Z1113,Z1113⟩,⟨(R u32 (R u16 Z1641 16) 32),(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z332,(zb 33 3 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),Z332⟩,⟨Z1198,(zp true [7,25,37] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨bk109.1.1.2.2.1,(zp true [14,55,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2796,(zp false [3,18,63] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R Z511 u78 78),(zb 61 2 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1334 92),(zp true [11,21,26] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u112 Z2095 112),(zp true [21,37,61] [] 0 0 (by decide)),(R u112 Z2095 112),(R u112 Z2095 112)⟩,⟨Z2880,(zp false [9,17,24] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z904,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z904,Z904⟩,⟨(R u32 Z1520 32),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp true [26,38,55] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,⟨bk109.2.2.1.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z167,(zb 17 0 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Z167⟩,⟨(R u70 Z1141 70),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1774,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1774,Z1774⟩,⟨(R u124 Z2671 124),(zp false [23,63] [40] 1 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z359,(zb 38 4 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),Z359⟩,⟨(R u32 Z1218 32),(zp true [7,28,62] [] 0 0 (by decide)),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u70 Z1984 70),(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2827,(zp false [3,24,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z570 16),(zp true [7,14] [32] 0 1 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1382 u28 28),(zp true [11,25,61] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2202 u108 108),(zp true [22,28,62] [] 0 0 (by decide)),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2942,(zp false [9,29,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z959,(zp true [14,38] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1544,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1544,Z1544⟩,⟨bk49.1.1.2.1.2.2,(zp true [28,41,62] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3182,(zp false [18,23,39] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 61 1 [63,53,45] (by decide)),(zp false [18,23,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z983 u84 84),(zp true [14,62] [32] 0 1 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1567 u96 96),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨bk113.1.1.1.2.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z185,(zb 17 5 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),Z185⟩,⟨Z1151,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z1782,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1782,Z1782⟩,⟨bk49.2.2.1.2.1,(zp false [29,51] [40] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z370 16),(zb 41 3 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨Z1230,(zp true [7,37,61] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨(R u70 Z1989 70),(R (zp true [19,28,37] [] 0 0 (by decide)) u84 84),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2834,(zp false [3,29,39] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u92 Z599 92),(zp true [7,37] [32] 0 1 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1389 92),(zp true [11,26,62] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.1.2.2.2.1.2,(zp true [22,38,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2968 u60 60),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [18,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1044,(zp true [26,61] [32] 0 1 (by decide)),Z1044,Z1044⟩,⟨Z1584,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1584,Z1584⟩,⟨bk49.1.2.1.2.2.1,(zp true [38,55,62] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 23 0 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1168,(zp true [7,14,62] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1856,(zp true [14,25,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2751,(zp false [51,57] [40] 1 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 51 4 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1279,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨(R Z2044 u111 111),(zp true [21,22,25] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2850,(zp false [3,51,53] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z724,(zp true [11,26] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1467,(zp true [11,37,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.1.2.2.1,(zp true [25,37,55] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2999,(zp false [17,23,33] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R u124 (R u112 (zu 63 1 [62,59,47] (by decide)) 112) 124),(zp false [20,29,33] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1094,(zp true [38,61] [32] 0 1 (by decide)),Z1094,Z1094⟩,⟨(R Z1619 u96 96),(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2574,(zp false [9,53] [40] 1 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z309,(zb 28 5 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z309⟩,⟨Z1187,(zp true [7,21,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1882,(zp true [14,37,55] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2777,(zp false [3,17,53] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z488,(zb 57 0 (by decide)),Z488,Z488⟩,⟨Z1314,(zp true [11,14,37] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2079,(zp true [21,26,38] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2868,(zp false [6,29,51] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1506,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1506,Z1506⟩,⟨bk109.2.1.2.1.1,(zp true [26,28,62] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [17,29,57] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 3 4 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u70 Z1129 70),(zp true [7,11,28] [] 0 0 (by decide)),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2634,(zp false [20,39] [40] 1 0 (by decide)),Z2634,Z2634⟩⟩,⟨⟨Z341,(zb 35 2 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z341⟩,⟨(R u32 Z1206 32),(zp true [7,25,62] [] 0 0 (by decide)),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1965 u6 6),(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2809,(zp false [3,20,53] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(m.conC 6 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1345 92),(zp true [11,21,55] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [21,55,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2886,(zp false [9,18,53] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨Z927,(R (zp true [13,55] [32] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨Z1526,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1526,Z1526⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [26,41,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨bk109.2.2.1.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zl 61 1 [60,63,57,53,45] (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z988,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),Z988,Z988⟩,⟨Z1572,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1572,Z1572⟩,⟨bk113.1.1.2.1.2.2,(zp true [37,38,41] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z191 u84 84),(zb 18 3 (by decide)),(zp false [23,33,63] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨Z1155,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨bk43.1.1.2.2.2.1,(zp true [14,21,26] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.1,(zp false [29,53] [46] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u70 Z380 70),(zb 42 4 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R u70 Z380 70)⟩,⟨(R (R Z1249 u84 84) u96 96),(zp true [7,38,61] [] 0 0 (by decide)),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2017,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z2017,Z2017⟩,⟨Z2838,(zp false [3,29,57] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,62] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1393 92),(zp true [11,28,41] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.1.2.1.2.2.2,(zp true [22,55,61] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u124 Z2975 124),(zp false [17,18,39] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z35,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111),(zp false [18,53,63] [] 0 0 (by decide)),Z35⟩,⟨Z1067,(zp true [28,41] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨Z1590,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1590,Z1590⟩,⟨bk49.1.2.2.2.2.1,(zp true [41,61,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u70 Z283 70),(zb 24 1 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),(R u70 Z283 70)⟩,⟨Z1175,(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),Z1175,Z1175⟩,⟨Z1860,(zp true [14,26,38] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨Z2759,(zp false [53,63] [40] 1 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 53 5 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1287,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z1287,Z1287⟩,⟨Z2049,(zp true [21,22,37] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2855,(zp false [3,53,54] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [11,37] [32] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1489,(zp true [11,38,55] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk45.1.2.2.1.1,(zp true [25,38,61] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,23,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u112 (zu 63 1 [61,55,47] (by decide)) 112),(zp false [20,29,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1099,(zp true [55,61] [32] 0 1 (by decide)),Z1099,Z1099⟩,⟨(R u32 Z1627 32),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z321,(zb 31 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z321⟩,⟨Z1191,(zp true [7,22,41] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨(R Z1888 u108 108),(zp true [14,38,55] [] 0 0 (by decide)),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2782,(zp false [3,18,23] [] 0 0 (by decide)),Z2782,Z2782⟩⟩,⟨⟨Z501,(m.conC 2 (by decide)),Z501,Z501⟩,⟨Z1324,(zp true [11,14,61] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u112 Z2084 112),(zp true [21,28,61] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2873,(zp false [6,30,54] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1513,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1513,Z1513⟩,⟨bk45.2.1.2.2.2.1,(zp true [26,35,62] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3105,(zp false [17,33,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z159,(zb 6 4 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z159⟩,⟨(R u70 Z1133 70),(zp true [7,11,41] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1745,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1745,Z1745⟩,⟨(R Z2652 u60 60),(zp false [20,57] [40] 1 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z348,(zb 37 2 (by decide)),(zp false [29,54,57] [] 0 0 (by decide)),Z348⟩,⟨(R u32 Z1210 32),(zp true [7,26,41] [] 0 0 (by decide)),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1969 u6 6),(R (zp true [19,21,62] [] 0 0 (by decide)) u84 84),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2815,(zp false [3,23,39] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 62 4 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1349 92),(zp true [11,22,37] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2176,(zp true [22,25,55] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2891,(zp false [9,23,63] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨(R Z933 u84 84),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u32 Z1530 32),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(zp true [28,35,62] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112)⟩,⟨Z3169,(zp false [18,20,23] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zl 61 1 [60,57,53,45,29] (by decide)),(zp false [18,33,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z995,(zp true [22,61] [32] 0 1 (by decide)),Z995,Z995⟩,⟨(R u32 Z1576 32),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨bk113.1.1.2.2.2.2,(zp true [37,41,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 20 1 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1160,(zp true [7,14,22] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk107.1.1.2.2.2.2,(zp true [14,21,38] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2731,(zp false [30,51] [40] 1 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z386,(m.conC 4 (by decide)),(zp false [33,54,63] [] 0 0 (by decide)),Z386⟩,⟨Z1254,(zp true [7,41,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2022,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),Z2022,Z2022⟩,⟨Z2842,(zp false [3,30,51] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1400,(zp true [11,35,37] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.1.2.2.1.2.2,(zp true [25,26,38] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u124 Z2984 124),(zp false [17,20,23] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.sepC 63 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1072,(zp true [28,62] [32] 0 1 (by decide)),Z1072,Z1072⟩,⟨Z1611,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1611,Z1611⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),(zb 26 0 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),(R (R u70 Z294 70) u78 78)⟩,⟨Z1179,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z1179,Z1179⟩,⟨Z1866,(zp true [14,26,62] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2768,(zp false [3,9,39] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨Z466,(m.conC 3 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),Z466⟩,⟨Z1301,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨Z2055,(zp true [21,22,61] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2859,(zp false [6,17,29] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R Z776 u111 111),(zp true [11,41] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1495,(zp true [11,41,61] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk109.1.2.2.2.1,(zp true [25,41,62] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 0 2 (by decide)),(zp false [20,30,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1106,(zp true [61,62] [32] 0 1 (by decide)),Z1106,Z1106⟩,⟨(R u32 Z1634 32),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨bk113.2.1.2.1.1,(zp false [17,63] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z328,(zb 31 5 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z328⟩,⟨Z1195,(zp true [7,25,26] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨bk45.1.2.1.1.2.1,(zp true [14,41,61] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2786,(zp false [3,18,39] [] 0 0 (by decide)),Z2786,Z2786⟩⟩,⟨⟨(R Z508 u78 78),(zb 61 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1328 u28 28),(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u112 Z2090 112),(zp true [21,35,55] [] 0 0 (by decide)),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z2877,(zp false [6,39,53] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨Z883,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1517,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1517,Z1517⟩,⟨bk45.2.2.1.2.1,(zp true [26,37,61] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [17,39,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨Z164,(zb 11 2 (by decide)),(zp false [23,29,63] [] 0 0 (by decide)),Z164⟩,⟨(R u70 Z1137 70),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1756,(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),Z1756,Z1756⟩,⟨(R u124 Z2662 124),(zp false [23,51] [40] 1 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z352,(zb 38 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z352⟩,⟨(R u32 Z1215 32),(zp true [7,28,41] [] 0 0 (by decide)),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u70 Z1979 70),(R (zp true [19,25,55] [] 0 0 (by decide)) u84 84),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2821,(zp false [3,23,57] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1360,(zp true [11,22,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2199,(zp true [22,28,35] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,29,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z954,(zp true [14,26] [32] 0 1 (by decide)),Z954,Z954⟩,⟨(R u32 Z1534 32),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk49.1.1.1.1.2.2,(zp true [28,38,61] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3179,(zp false [18,23,24] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zl 62 0 [63,60,58,54,46] (by decide)),(zp false [18,39,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1002,(zp true [26,37] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨(R u32 Z1580 32),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2521 113),(zp true [38,41,55] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 20 5 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1164,(zp true [7,14,37] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1847,(zp true [14,22,61] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2745,(zp false [33,63] [40] 1 0 (by decide)),Z2745,Z2745⟩⟩,⟨⟨(R u70 Z395 70),(zb 48 4 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R u70 Z395 70)⟩,⟨Z1267,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1267,Z1267⟩,⟨Z2032,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z2032,Z2032⟩,⟨Z2846,(zp false [3,39,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,21] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u124 (R u92 Z1449 92) 124),(zp true [11,35,61] [] 0 0 (by decide)),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk107.2.1.1.2.1.2,(zp true [25,28,61] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u124 Z2988 124),(zp false [17,20,53] [] 0 0 (by decide)),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R u32 (zu 63 0 [61,55,31] (by decide)) 32),(zp false [20,23,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1089,(zp true [37,61] [32] 0 1 (by decide)),Z1089,Z1089⟩,⟨Z1615,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1615,Z1615⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),(zb 28 0 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),(R (R u70 Z298 70) u78 78)⟩,⟨Z1183,(zp true [7,21,28] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1873,(zp true [14,35,55] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2772,(zp false [3,17,29] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z477,(zb 55 2 (by decide)),Z477,Z477⟩,⟨Z1306,(zp true [11,14,25] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2062,(zp true [21,25,61] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2864,(zp false [6,23,29] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1499,(zp true [11,61,62] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk109.1.2.2.1.1,(zp true [26,28,37] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u124 Z3083 124),(zp false [17,29,39] [] 0 0 (by decide)),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 0 5 (by decide)),(zp false [20,39,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1123,(zp true [7,11,21] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨(R u32 (R u16 Z1645 16) 32),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z334,(zb 33 4 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),Z334⟩,⟨Z1200,(zp true [7,25,38] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨bk109.1.1.2.2.2.1,(zp true [14,61,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2797,(zp false [3,20,23] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z512,(zb 61 3 (by decide)),Z512,Z512⟩,⟨(R u92 Z1335 92),(zp true [11,21,28] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2098,(zp true [21,37,62] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨Z2881,(zp false [9,17,29] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨Z905,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z905,Z905⟩,⟨(R u32 Z1521 32),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨bk109.2.1.2.2.1,(zp true [26,38,61] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,51,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z172,(zb 17 1 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),Z172⟩,⟨Z1143,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z1143,Z1143⟩,⟨Z1778,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1778,Z1778⟩,⟨(R Z2677 u84 84),(zp false [24,29] [40] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z360,(zb 38 5 (by decide)),(zp false [30,39,63] [] 0 0 (by decide)),Z360⟩,⟨(R u32 Z1219 32),(zp true [7,35,41] [] 0 0 (by decide)),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u70 Z1985 70),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2828,(zp false [3,24,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,25] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1383 u28 28),(zp true [11,26,37] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2203 u108 108),(zp true [22,35,62] [] 0 0 (by decide)),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2946,(zp false [9,29,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z960,(zp true [14,41] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1550,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1550,Z1550⟩,⟨bk49.1.1.2.2.2.2,(zp true [28,55,61] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3184,(zp false [18,23,51] [] 0 0 (by decide)),Z3184,Z3184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zu 61 1 [63,53,29] (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨(R Z984 u84 84),(R (zp true [19,21] [32] 0 1 (by decide)) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk113.1.1.1.2.2.2,(zp true [35,55,61] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 18 0 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨Z1152,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z1784,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1784,Z1784⟩,⟨bk113.2.2.1.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z371 16),(zb 41 4 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),(R u16 Z371 16)⟩,⟨Z1231,(zp true [7,37,62] [] 0 0 (by decide)),Z1231,Z1231⟩,⟨Z1990,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1990,Z1990⟩,⟨Z2835,(zp false [3,29,51] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u92 Z605 92),(zp true [7,55] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1390 92),(zp true [11,28,35] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.2.1.1.1.1,(zp true [22,38,61] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2970 u60 60),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zu 62 1 [63,54,30] (by decide)),(zp false [18,51,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1063,(zp true [26,62] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨Z1585,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1585,Z1585⟩,⟨bk49.1.2.1.2.1,(zp true [38,61,62] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 23 1 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1170,(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),Z1170,Z1170⟩,⟨Z1857,(zp true [14,26,28] [] 0 0 (by decide)),Z1857,Z1857⟩,⟨Z2754,(zp false [51,63] [40] 1 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 51 5 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1281,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨(R Z2046 u111 111),(zp true [21,22,26] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2851,(zp false [3,51,54] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,28] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1468,(zp true [11,37,61] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.1.2.2.2.1,(zp true [25,37,61] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R u112 (zu 63 1 [62,55,47] (by decide)) 112),(zp false [20,29,39] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1095,(zp true [38,62] [32] 0 1 (by decide)),Z1095,Z1095⟩,⟨(R Z1620 u96 96),(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨Z2575,(zp false [9,63] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z310,(zb 29 2 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),Z310⟩,⟨Z1188,(zp true [7,22,25] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨(R Z1884 u108 108),(zp true [14,37,61] [] 0 0 (by decide)),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2778,(zp false [3,17,54] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z489,(zb 57 2 (by decide)),Z489,Z489⟩,⟨Z1315,(zp true [11,14,38] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u112 Z2080 112),(zp true [21,26,55] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2869,(zp false [6,29,53] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1507,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1507,Z1507⟩,⟨(R (R u109 Z2328 109) u111 111),(zp true [26,35,37] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [17,29,63] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨Z141,(zb 3 5 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),Z141⟩,⟨Z1130,(zp true [7,11,35] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2647,(zp false [20,51] [40] 1 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z343,(zb 35 4 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z343⟩,⟨Z1207,(zp true [7,26,28] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨(R Z1966 u6 6),(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2810,(zp false [3,23,29] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 62 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1346 92),(zp true [11,21,61] [] 0 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [21,55,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2888,(zp false [9,23,29] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R Z930 u84 84),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1527,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1527,Z1527⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [26,55,61] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3153,(zp false [17,53,63] [] 0 0 (by decide)),Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zl 61 1 [60,63,57,53,29] (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z990,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),Z990,Z990⟩,⟨(R u32 Z1573 32),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨bk113.1.1.2.2.1,(zp true [37,38,62] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 18 4 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R Z192 u84 84)⟩,⟨Z1157,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨bk107.1.1.2.1.2.2,(zp true [14,21,28] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u70 Z382 70),(zb 44 0 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),(R u70 Z382 70)⟩,⟨(R Z1251 u96 96),(zp true [7,38,62] [] 0 0 (by decide)),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2018,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z2018,Z2018⟩,⟨Z2839,(zp false [3,29,63] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,13] [16] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1394 92),(zp true [11,28,55] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.2.1.1.2.1.2,(zp true [22,55,62] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u124 Z2976 124),(zp false [17,18,51] [] 0 0 (by decide)),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111),(zp false [18,54,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1068,(zp true [28,55] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨Z1591,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1591,Z1591⟩,⟨bk49.1.2.1.1.2.2,(zp true [55,61,62] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u70 Z285 70),(zb 24 2 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),(R u70 Z285 70)⟩,⟨Z1176,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z1176,Z1176⟩,⟨Z1862,(zp true [14,26,41] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2762,(zp false [3,6,18] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 54 0 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1292,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨Z2050,(zp true [21,22,38] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2856,(zp false [3,53,57] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [11,37] [32] 0 1 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1490,(zp true [11,38,61] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk45.1.2.1.2.2.1,(zp true [25,38,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [17,23,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩⟩,⟨⟨⟨Z88,(R u124 (R u112 (zu 63 1 [59,55,47] (by decide)) 112) 124),(zp false [20,29,63] [] 0 0 (by decide)),Z88⟩,⟨Z1100,(zp true [55,62] [16] 1 0 (by decide)),Z1100,Z1100⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z323,(zb 31 2 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z323⟩,⟨Z1192,(zp true [7,22,55] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R Z1889 u108 108),(zp true [14,38,61] [] 0 0 (by decide)),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2783,(zp false [3,18,24] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨Z505,(m.conC 8 (by decide)),Z505,Z505⟩,⟨Z1325,(zp true [11,14,62] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2085,(zp true [21,28,62] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z2874,(zp false [6,33,39] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1514,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1514,Z1514⟩,⟨bk45.2.1.2.1.2.2,(zp true [26,37,38] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,33,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z160,(zb 9 2 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),Z160⟩,⟨Z1134,(zp true [7,11,55] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1749,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z1749,Z1749⟩,⟨(R Z2653 u60 60),(zp false [20,63] [40] 1 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z349,(zb 37 3 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),Z349⟩,⟨Z1211,(zp true [7,26,55] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨(R u70 Z1973 70),(R (zp true [19,22,25] [] 0 0 (by decide)) u84 84),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2817,(zp false [3,23,51] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 62 5 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1352,(zp true [11,22,38] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨Z2177,(zp true [22,25,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2892,(zp false [9,24,29] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨Z934,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z934,Z934⟩,⟨(R u32 Z1531 32),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),(zp true [28,37,41] [] 0 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112)⟩,⟨Z3171,(zp false [18,20,29] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zl 61 1 [63,57,53,45,29] (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z996,(zp true [22,62] [32] 0 1 (by decide)),Z996,Z996⟩,⟨(R u32 Z1577 32),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk113.1.1.2.2.2.1,(zp true [37,55,61] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 20 2 (by decide)),(zp false [23,39,63] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨Z1161,(zp true [7,14,25] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk107.1.1.2.2.2.1,(zp true [14,21,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2734,(zp false [30,53] [40] 1 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z389,(m.conC 10 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z389⟩,⟨Z1255,(zp true [7,55,61] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2026,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z2026,Z2026⟩,⟨Z2843,(zp false [3,33,39] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,14] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1401,(zp true [11,35,38] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.1.2.2.1.1,(zp true [25,26,55] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u124 Z2985 124),(zp false [17,20,29] [] 0 0 (by decide)),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zu 63 0 [62,61,55] (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1076,(zp true [37,41] [16] 1 0 (by decide)),Z1076,Z1076⟩,⟨Z1612,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1612,Z1612⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,51] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(zb 26 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R (R u70 Z295 70) u78 78)⟩,⟨Z1180,(zp true [7,21,22] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1867,(zp true [14,28,61] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2769,(zp false [3,17,18] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z472,(zb 54 5 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),Z472⟩,⟨Z1302,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨Z2056,(zp true [21,22,62] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2861,(zp false [6,18,23] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨(R u16 Z779 16),(zp true [11,55] [32] 0 1 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1496,(zp true [11,41,62] [] 0 0 (by decide)),Z1496,Z1496⟩,⟨bk109.2.1.1.1.1,(zp true [25,55,61] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 2 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1108,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨(R u32 (R u16 Z1635 16) 32),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨bk113.2.1.1.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z329,(m.conC 11 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z329⟩,⟨Z1196,(zp true [7,25,28] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨bk45.1.2.1.1.1,(zp true [14,41,62] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2787,(zp false [3,18,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z509,(zb 61 1 (by decide)),Z509,Z509⟩,⟨(R Z1330 u28 28),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u112 Z2092 112),(zp true [21,35,61] [] 0 0 (by decide)),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨Z2878,(zp false [6,39,54] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z895,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z895,Z895⟩,⟨Z1518,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1518,Z1518⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp true [26,37,62] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,⟨bk109.2.2.2.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z165,(zb 13 0 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),Z165⟩,⟨(R u70 Z1138 70),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1768,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1768,Z1768⟩,⟨(R u124 Z2665 124),(zp false [23,53] [40] 1 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z353,(zb 38 2 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z353⟩,⟨(R u32 Z1216 32),(zp true [7,28,55] [] 0 0 (by decide)),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1981,(R (zp true [19,25,61] [] 0 0 (by decide)) u84 84),Z1981,Z1981⟩,⟨Z2822,(zp false [3,23,63] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z559,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨Z1371,(zp true [11,25,37] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2200,(zp true [22,28,41] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,29,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z957,(zp true [14,28] [32] 0 1 (by decide)),Z957,Z957⟩,⟨(R u32 Z1535 32),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨bk49.1.1.1.2.1,(zp true [28,41,55] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3180,(zp false [18,23,29] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zl 62 0 [63,60,58,46,30] (by decide)),(zp false [18,39,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1005,(zp true [26,38] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨(R u32 Z1581 32),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2522,(zp true [38,41,61] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 22 0 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1165,(zp true [7,14,41] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1849,(zp true [14,22,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2748,(zp false [39,53] [40] 1 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z398,(zb 48 5 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z398⟩,⟨Z1275,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z1275,Z1275⟩,⟨Z2035,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z2035,Z2035⟩,⟨Z2847,(zp false [3,39,54] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R Z665 u78 78),(zp true [11,21] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u124 (R u92 Z1455 92) 124),(zp true [11,35,62] [] 0 0 (by decide)),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(zp true [25,28,62] [] 0 0 (by decide)),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨Z2989,(zp false [17,20,54] [] 0 0 (by decide)),Z2989,Z2989⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R u124 (zu 63 1 [62,61,59] (by decide)) 124),(zp false [20,23,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1090,(zp true [37,62] [16] 1 0 (by decide)),Z1090,Z1090⟩,⟨Z1616,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1616,Z1616⟩,⟨bk113.2.1.1.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),(zb 28 1 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),(R (R u70 Z299 70) u78 78)⟩,⟨Z1184,(zp true [7,21,35] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1875,(zp true [14,35,61] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2773,(zp false [3,17,30] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z478,(zb 55 3 (by decide)),Z478,Z478⟩,⟨Z1307,(zp true [11,14,26] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2065,(zp true [21,25,62] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨Z2865,(zp false [6,23,53] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1503,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1503,Z1503⟩,⟨bk109.1.2.1.2.2.1,(zp true [26,28,38] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u124 (R u92 Z3085 92) 124),(zp false [17,29,51] [] 0 0 (by decide)),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 10 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u70 Z1124 70),(zp true [7,11,22] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u32 (R Z1647 u28 28) 32),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z335,(zb 33 5 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z335⟩,⟨Z1201,(zp true [7,25,41] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1939,(R (zp true [19,21,22] [] 0 0 (by decide)) u84 84),Z1939,Z1939⟩,⟨Z2801,(zp false [3,20,29] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 61 4 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1336 92),(zp true [11,21,35] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [21,38,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2882,(zp false [9,17,51] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z906,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z906,Z906⟩,⟨(R u32 Z1522 32),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨bk109.2.1.2.2.2.1,(zp true [26,38,62] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z174,(zb 17 2 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),Z174⟩,⟨Z1148,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1779,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1779,Z1779⟩,⟨Z2681,(zp false [24,29] [40] 1 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z361 16),(zb 41 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨Z1220,(zp true [7,35,61] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z1986,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z1986,Z1986⟩,⟨Z2830,(zp false [3,24,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z589 u28 28),(zp true [7,26] [16] 1 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1385 u28 28),(zp true [11,26,38] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2204 u108 108),(zp true [22,37,41] [] 0 0 (by decide)),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z2952,(zp false [9,33,63] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z962,(zp true [14,55] [32] 0 1 (by decide)),Z962,Z962⟩,⟨Z1552,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1552,Z1552⟩,⟨bk49.1.1.2.2.2.1,(zp true [28,55,62] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3186,(zp false [18,23,53] [] 0 0 (by decide)),Z3186,Z3186⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
