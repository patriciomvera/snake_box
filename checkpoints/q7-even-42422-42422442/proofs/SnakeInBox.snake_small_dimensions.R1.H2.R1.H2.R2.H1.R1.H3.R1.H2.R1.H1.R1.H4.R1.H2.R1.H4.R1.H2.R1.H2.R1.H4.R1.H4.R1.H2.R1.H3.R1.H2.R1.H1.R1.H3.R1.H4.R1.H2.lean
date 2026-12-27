import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s22809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087146028) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 756691601769955358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448521) (lf 116010289201200) (lf 14027448521) (lf 14027448521)) (lf 8121131113)) (node (node (lf 110511187435657) (lf 139648916504688) (lf 110511187435657) (lf 110511187435657)) (node (lf 91277957943850287122169870) (lf 8265096200508301541416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16711884953) (lf 87970325921804) (lf 16711884953) (lf 16711884953)) (lf 3522833)) (node (node (lf 10035389090457605734408) (lf 954842293356625936) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524279136281) (lf 123151745286190) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564549) (lf 801734202898137130) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 1269787) (lf 9150593950447406153752) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 109958679560256) (lf 57729259987013) (lf 57729259987013)) (lf 1941739) (lf 3473791))) (node (node (node (lf 1335443) (lf 1144021519950659638) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 819741997895434270) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327672045637) (lf 1071972721200316458) (lf 64327672045637) (lf 64327672045637)) (lf 2056435)) (node (node (lf 13624254603) (lf 900799095143366672) (lf 13624254603) (lf 13624254603)) (node (lf 35737416572945) (lf 139646432821292) (lf 35737416572945) (lf 35737416572945)) (node (lf 1663131) (lf 747685508603494414) (lf 1663131) (lf 1663131)) (lf 3359007)) (node (node (lf 7674566190327676371080) (lf 711652311524687896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35738356244527) (lf 1008906378532044854) (lf 35738356244527) (lf 35738356244527)) (node (lf 7986864231) (lf 882803394237464626) (lf 7986864231) (lf 7986864231)) (lf 3211601)) (node (node (lf 10551960982613777399822) (lf 1116985074618007580) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035209) (lf 139646433361984) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946257) (lf 89620398735384))) (node (node (node (lf 11074084997) (lf 123156241842240) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 1144001175226941470) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1827033) (lf 738678308946083848) (lf 1827033) (lf 1827033)) (lf 8523817057)) (node (node (lf 1171471) (lf 1143993478645383184) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 123151745286188) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709622460577) (lf 765699907515662356) (lf 123709622460577) (lf 123709622460577)) (lf 3162411)) (node (node (lf 954846693886673028) (lf 1143997876691894296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216672799) (lf 9371873831031705026614) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500509225) (lf 765702100364902436) (lf 66527500509225) (lf 66527500509225)) (lf 3490145)) (node (node (lf 123705863905425) (lf 100063074762780) (lf 123705863905425) (lf 123705863905425)) (node (lf 15906513037) (lf 9150593980134220103758) (lf 15906513037) (lf 15906513037)) (lf 2007157) (lf 13086752796))) (node (node (node (lf 1122313) (lf 116561319690324) (lf 1122313) (lf 1122313)) (node (lf 11068262641749675245580) (lf 92362869407784) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8120901717) (lf 8560081958509419560968) (lf 8120901717) (lf 8120901717)) (lf 3318163)) (node (node (lf 927828394321764486) (lf 1116971880478621712) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 31339772796967) (lf 1144037459110920236) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 801730904363253796) (lf 1990887) (lf 1990887)) (lf 3424567)) (node (node (lf 31337759301653) (lf 900803493190172696) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734143692805) (lf 136347495432250) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449976939) (lf 882802288551723056) (lf 7449976939) (lf 7449976939)) (lf 3457393)) (node (node (lf 10773348923201055662114) (lf 1117002666804314140) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 131405532717255) (lf 1004407179635572744) (lf 131405532717255) (lf 131405532717255)) (lf 2023543) (lf 89620801781790)))) (node (node (node (node (lf 155659) (lf 13086752814) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 86865713922078) (lf 31338833174537) (lf 31338833174537)) (node (lf 123709085573265) (lf 129756533358700) (lf 123709085573265) (lf 123709085573265)) (lf 1121531563521933528)) (node (node (lf 7379382255801213173892) (lf 684626311284719632) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 9150593959243499175976) (lf 35737416622125) (lf 35737416622125)) (node (lf 761883) (lf 1062937482385784844) (lf 761883) (lf 761883)) (lf 3326229)) (node (node (lf 114908697059469) (lf 9150593946049359642640) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279021593) (lf 113257214492718) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443580645) (lf 936842191719497770) (lf 16443580645) (lf 16443580645)) (lf 3293509)) (node (node (lf 3959676955) (lf 9372062965723380514840) (lf 3959676955) (lf 3959676955)) (node (lf 57729796874309) (lf 1008919572671742016) (lf 57729796874309) (lf 57729796874309)) (lf 69826572574767) (lf 107212047908880))) (node (node (node (lf 872488965) (lf 123158389325882) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 86865714036766) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470204565) (lf 1004407182319927344) (lf 134704470204565) (lf 134704470204565)) (lf 2056437)) (node (node (lf 7453250302387237781643) (lf 1143993478645252112) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91882494649641645491191848) (lf 1116992771199516716) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6510321693) (lf 1098966279539032078) (lf 6510321693) (lf 6510321693)) (lf 3490079)) (node (node (lf 3422773267) (lf 7379454317788934766616) (lf 3422773267) (lf 3422773267)) (node (lf 35738356211743) (lf 900819985864589366) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040927463) (lf 114359947362360) (lf 16040927463) (lf 16040927463)) (lf 3359063)) (node (node (lf 105014166282395) (lf 7516553244) (lf 105014166282395) (lf 105014166282395)) (node (lf 8560226109437932765320) (lf 9150539933640156676168) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7584194665) (lf 1008895936929988632))) (node (node (node (lf 13221601413) (lf 136350381572160) (lf 13221601413) (lf 13221601413)) (node (lf 128654337392778) (lf 9150512888952648220702) (lf 128654337392778) (lf 128654337392778)) (node (lf 1728711) (lf 801728703729385480) (lf 1728711) (lf 1728711)) (lf 8523620417)) (node (node (lf 43433863536651) (lf 79172353769488) (lf 43433863536651) (lf 43433863536651)) (node (lf 1466517) (lf 1008916274136809516) (lf 1466517) (lf 1466517)) (node (lf 123709957996704) (lf 882793497827508244) (lf 123709957996704) (lf 123709957996704)) (lf 3457325)) (node (node (lf 1677910023) (lf 83570400280600) (lf 1677910023) (lf 1677910023)) (node (lf 17047216310) (lf 9371900852629469298742) (lf 17047216310) (lf 17047216310)) (node (lf 108807751488355205487591464) (lf 1062939679261130788) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195235)) (node (node (lf 123156108083344) (lf 123151745237020) (lf 123156108083344) (lf 123156108083344)) (node (lf 129756332376204) (lf 1008922872280514644) (lf 129756332376204) (lf 129756332376204)) (lf 1675403390463279188) (lf 123158389325852))) (node (node (node (lf 40134926082057) (lf 123152819290147) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637904994347) (lf 92366493286440) (lf 34637904994347) (lf 34637904994347)) (node (lf 8120901705) (lf 7674701293364533772296) (lf 8120901705) (lf 8120901705)) (lf 3178761)) (node (node (lf 26939175854093) (lf 954842291477413904) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 100059450884142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 1044925284241702948) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 10330428896601853558792) (lf 83570400428056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 14295834821) (lf 116555749425210) (lf 14295834821) (lf 14295834821)) (node (lf 7181262891) (lf 1044949469739221048) (lf 7181262891) (lf 7181262891)) (lf 3277173)) (node (node (lf 1368103) (lf 1117005965339246620) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 950352989259120652) (lf 1712209) (lf 1712209)) (lf 8523800631) (lf 1116999920575774750)))) (node (node (node (node (lf 1138821) (lf 107214598045750) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 1144001175226777630) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085524113) (lf 950356289807319082) (lf 123709085524113) (lf 123709085524113)) (lf 136905708339416)) (node (node (lf 1138699) (lf 684626315713904656) (lf 1138699) (lf 1138699)) (node (lf 62125695688745) (lf 100059182383148) (lf 62125695688745) (lf 62125695688745)) (node (lf 679963) (lf 765688906225369100) (lf 679963) (lf 679963)) (lf 3473689)) (node (node (lf 97316510998665) (lf 9372062961325334003728) (lf 97316510998665) (lf 97316510998665)) (node (lf 11511308769138242289688) (lf 1117009263874179118) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15906676933) (lf 801737501433020464) (lf 15906676933) (lf 15906676933)) (lf 3424585)) (node (node (lf 1279038238836817932) (lf 1008893184392282140) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874249) (lf 1008922871206674496) (lf 57729796874249) (lf 57729796874249)) (lf 69826438094895) (lf 89619862257680))) (node (node (node (lf 1409392645) (lf 136352529055802) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289417) (lf 1116979577060016158) (lf 128104984289417) (lf 128104984289417)) (node (lf 9002984002601856041108) (lf 1044951125986181200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089087)) (node (node (lf 24740957921293) (lf 9371657637358869921808) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879645328) (lf 116553870164012) (lf 11879645328) (lf 11879645328)) (node (lf 1040479) (lf 8560081961807954444302) (lf 1040479) (lf 1040479)) (lf 3227941)) (node (node (lf 46730922074131) (lf 83565971079192) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823350956063) (lf 100063074844726) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911047) (lf 1044942876427747396) (lf 16040911047) (lf 16040911047)) (lf 3539287)) (node (node (lf 8191075032088930599054) (lf 3892690972) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 1117002666804641864) (lf 1663051) (lf 1663051)) (lf 7584161873) (lf 1116982327987077144))) (node (node (node (lf 1105927) (lf 1144024269602144328) (lf 1105927) (lf 1105927)) (node (lf 59926672416811) (lf 9371900839435329765406) (lf 59926672416811) (lf 59926672416811)) (node (lf 1826967) (lf 1044923083607834632) (lf 1826967) (lf 1826967)) (lf 7584096321)) (node (node (lf 87420906365067) (lf 7822239221555506102288) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443138197) (lf 113257214492716) (lf 16443138197) (lf 16443138197)) (node (lf 942183) (lf 1098966279941685268) (lf 942183) (lf 942183)) (lf 3211569)) (node (node (lf 10268893319) (lf 9150404799263056248856) (lf 10268893319) (lf 10268893319)) (node (lf 4362592305) (lf 1116992771199991862) (lf 4362592305) (lf 4362592305)) (node (lf 136904835899561) (lf 792726996664057898) (lf 136904835899561) (lf 136904835899561)) (lf 3228009)) (node (node (lf 417827) (lf 109955995140124) (lf 417827) (lf 417827)) (node (lf 61028331806735) (lf 1144030862041284692) (lf 61028331806735) (lf 61028331806735)) (lf 16712114389) (lf 136352529055772))) (node (node (node (lf 79791760605869319544422404) (lf 1117015863829921888) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189316623) (lf 8264961092519480180776) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564368585) (lf 8781587002582412951560) (lf 14564368585) (lf 14564368585)) (lf 3293453)) (node (node (lf 26939175837705) (lf 1143993478645547024) (lf 26939175837705) (lf 26939175837705)) (node (lf 855784546461073558) (lf 4295442478) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876069) (lf 792724804620124198) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 10330573028832560971784) (lf 9150485864056349065240) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670170696942895236) (lf 1117015860944044090) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943819) (lf 3449251)) (node (node (lf 88859811120685952419553314) (lf 1117009263874179100) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 62128917192783) (lf 950356287928270862) (lf 62128917192783) (lf 62128917192783)) (lf 16712130743) (lf 10939121708)))) (node (node (node (node (lf 1204359) (lf 100066497790006) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 86868935163934) (lf 57728186064937) (lf 57728186064937)) (node (lf 1728707) (lf 950367284923760682) (lf 1728707) (lf 1728707)) (lf 8523833403)) (node (node (lf 2885804043) (lf 79167790219280) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605737) (lf 116553870065708) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608356753915930) (lf 8560081960708442816524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440925)) (node (node (lf 97317584773257) (lf 1116976278524887064) (lf 97317584773257) (lf 97317584773257)) (node (lf 11585104751532957909018) (lf 136347495825454) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369543845) (lf 1044931881311469616) (lf 15369543845) (lf 15369543845)) (lf 3408207)) (node (node (lf 1279072873654419468) (lf 92361929850908) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135754527527676485861384) (lf 123152819290176) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1144045712696983758) (lf 878288798956634136))) (node (node (node (lf 4630683653) (lf 113260637044800) (lf 4630683653) (lf 4630683653)) (node (lf 1044931881915941000) (lf 954849988058808350) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 581655) (lf 720654014831771656) (lf 581655) (lf 581655)) (lf 1148555359906676926)) (node (node (lf 9887652997286160605188) (lf 79169132527632) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 32439284424723) (lf 139646432919596) (lf 32439284424723) (lf 32439284424723)) (node (lf 2089183) (lf 1044913185855307790) (lf 2089183) (lf 2089183)) (lf 3162407)) (node (node (lf 14295408787) (lf 900803493190008856) (lf 14295408787) (lf 14295408787)) (node (lf 34638576082975) (lf 900819988549009462) (lf 34638576082975) (lf 34638576082975)) (node (lf 1908841) (lf 1098992669026058320) (lf 1908841) (lf 1908841)) (lf 3375457)) (node (node (lf 8191210140077751713934) (lf 136347495284764) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15906463941) (lf 954876378217087054) (lf 15906463941) (lf 15906463941)) (lf 7986913395) (lf 100066497314844))) (node (node (node (lf 9597689991) (lf 1008922871206674467) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 1116979577060458526) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002143725928598) (lf 7674611221371986198536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3219847)) (node (node (lf 711647915559436422) (lf 9371765723749927010320) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16443023509) (lf 1117009263874179116) (lf 16443023509) (lf 16443023509)) (node (lf 1925349) (lf 8560226080294565445652) (lf 1925349) (lf 1925349)) (lf 3277107)) (node (node (lf 12282224791) (lf 1008889885857628184) (lf 12282224791) (lf 12282224791)) (node (lf 1614019) (lf 113254932676666) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425576) (lf 1062942977796014122) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244397)) (node (node (lf 1466531) (lf 7516717084) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 9372063005305799114848) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712114389) (lf 107212987432990))) (node (node (node (lf 92918464454791) (lf 136347495825443) (lf 92918464454791) (lf 92918464454791)) (node (lf 34637770711055) (lf 1008898681950699560) (lf 34637770711055) (lf 34637770711055)) (node (lf 16711950553) (lf 747685508469276684) (lf 16711950553) (lf 16711950553)) (lf 3375377)) (node (node (lf 10035244958226898321416) (lf 927820695592353808) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737953558569) (lf 139646432919598) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258149) (lf 936839992696242214) (lf 7047258149) (lf 7047258149)) (lf 3473729)) (node (node (lf 972865490711134356) (lf 954846691403137048) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15503794375) (lf 1144050653250650170) (lf 15503794375) (lf 15503794375)) (lf 9224444023324234301610) (lf 3359103)) (node (node (lf 819747502366670982) (lf 1144037459110920220) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 53331750363153) (lf 116009483894820) (lf 53331750363153) (lf 53331750363153)) (lf 17114783927) (lf 4496818220))))) (node (node (node (node (node (lf 155653) (lf 139648916504620) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 756691606333358110) (lf 1384489) (lf 1384489)) (node (lf 15101206735) (lf 14966587448) (lf 15101206735) (lf 15101206735)) (lf 8121131065)) (node (node (lf 110512261177481) (lf 139651063988336) (lf 110512261177481) (lf 110512261177481)) (node (lf 91277957943850287122137102) (lf 954855487496159272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 761939) (lf 882793497290637324) (lf 761939) (lf 761939)) (lf 3178773)) (node (node (lf 79724190736521) (lf 9150539902853831098384) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953443865) (lf 7516717102) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852564517) (lf 93469226237994) (lf 7852564517) (lf 7852564517)) (lf 3195205)) (node (node (lf 2080612379) (lf 9371954879332323426328) (lf 2080612379) (lf 2080612379)) (node (lf 40136939708425) (lf 1117002666804314176) (lf 40136939708425) (lf 40136939708425)) (lf 1941733) (lf 3506559))) (node (node (node (lf 1597587) (lf 10939269178) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 819742001116659742) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327135043605) (lf 1098994318964588586) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 11476787339) (lf 927820693310242832) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446953) (lf 100059853537324) (lf 62126769446953) (lf 62126769446953)) (node (lf 2056347) (lf 765699907113009166) (lf 2056347) (lf 2056347)) (lf 3408159)) (node (node (lf 7674638247921714299016) (lf 9150296712871999160344) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35738356244511) (lf 100063074795574) (lf 35738356244511) (lf 35738356244511)) (node (lf 7449927751) (lf 936846589766008882) (lf 7449927751) (lf 7449927751)) (lf 3391829)) (node (node (lf 10551960982613777367054) (lf 3087368220) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107668906121) (lf 1144050653250650176) (lf 128107668906121) (lf 128107668906121)) (lf 62129856946225) (lf 107212584779800))) (node (node (node (lf 13221568645) (lf 123158389325888) (lf 13221568645) (lf 13221568645)) (node (lf 11476942986) (lf 900806794409476126) (lf 11476942986) (lf 11476942986)) (node (lf 1777863) (lf 747685508200841224) (lf 1777863) (lf 1777863)) (lf 8523817025)) (node (node (lf 25840603766799) (lf 79169132544016) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308953267) (lf 7516717100) (lf 16308953267) (lf 16308953267)) (node (lf 123709958062288) (lf 792721505279934484) (lf 123709958062288) (lf 123709958062288)) (lf 3244331)) (node (node (lf 1237015) (lf 819738698689396760) (lf 1237015) (lf 1237015)) (node (lf 69823216607263) (lf 8265096208204882935862) (lf 69823216607263) (lf 69823216607263)) (node (lf 108807751488355205487820840) (lf 7010528450110397169700) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3514795)) (node (node (lf 88521290481808) (lf 1116992771199516700) (lf 88521290481808) (lf 88521290481808)) (node (lf 15906414733) (lf 1117005965339525198) (lf 15906414733) (lf 15906414733)) (lf 66528306159701) (lf 123151745048604))) (node (node (node (lf 22541666230281) (lf 1117009266760155220) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532859376786292772) (lf 92363272060968) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5973385241) (lf 7674647250169005228040) (lf 5973385241) (lf 5973385241)) (lf 3326211)) (node (node (lf 927828394254614662) (lf 1143993478645497872) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 65424767508531) (lf 136347495825452) (lf 65424767508531) (lf 65424767508531)) (node (lf 1892547) (lf 90170691354660) (lf 1892547) (lf 1892547)) (lf 3178809)) (node (node (lf 31337759301641) (lf 927825091357048856) (lf 31337759301641) (lf 31337759301641)) (node (lf 11953940559313576148996) (lf 139646432968762) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 1044931877552980016) (lf 7315742763) (lf 7315742763)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 1144024264971190300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125297862) (lf 950373879711924232) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523817079) (lf 86868935335966)))) (node (node (node (node (lf 548875) (lf 123158389325870) (lf 548875) (lf 548875)) (node (lf 57728185999399) (lf 1008893184392396830) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101206729) (lf 950352990869733412) (lf 15101206729) (lf 15101206729)) (lf 136905708437736)) (node (node (lf 7379454313395251101828) (lf 684626312492679184) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189365777) (lf 9371954888128416448552) (lf 26941189365777) (lf 26941189365777)) (node (lf 1007711) (lf 1098966279404814348) (lf 1007711) (lf 1007711)) (lf 3375385)) (node (node (lf 88520417992841) (lf 9371954874934276915216) (lf 88520417992841) (lf 88520417992841)) (node (lf 11511056563710617518104) (lf 1117005965339246638) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15638241477) (lf 1044928582776586282) (lf 15638241477) (lf 15638241477)) (lf 3342661)) (node (node (lf 10671579283) (lf 86865713807388) (lf 10671579283) (lf 10671579283)) (node (lf 44535120437257) (lf 113257214492736) (lf 44535120437257) (lf 44535120437257)) (lf 62129856700463) (lf 900827137522073616))) (node (node (node (lf 1409359877) (lf 7516667939) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 954849988058759198) (lf 97318121808009) (lf 97318121808009)) (node (lf 1098997070630109380) (lf 122608297689144) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2056429)) (node (node (lf 1155085) (lf 711647910256951312) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645356941328) (lf 1144014369366392876) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 6241820701) (lf 7010510423617259749390) (lf 6241820701) (lf 6241820701)) (lf 3522847)) (node (node (lf 10134659219) (lf 7822176175558769311768) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 927841584031465526) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577798375) (lf 127554087092280) (lf 16577798375) (lf 16577798375)) (lf 3424599)) (node (node (lf 105014166282391) (lf 136347495268380) (lf 105014166282391) (lf 105014166282391)) (node (lf 8560262138234951729288) (lf 9371900862525073948744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129722695761) (lf 1008913529116033048))) (node (node (node (lf 11074183301) (lf 136352529055808) (lf 11074183301) (lf 11074183301)) (node (lf 128654337392778) (lf 8265096195010743402526) (lf 128654337392778) (lf 128654337392778)) (node (lf 2023635) (lf 87970057486344) (lf 2023635) (lf 2023635)) (lf 8121098337)) (node (node (lf 43433863667727) (lf 1116971880478523408) (lf 43433863667727) (lf 43433863667727)) (node (lf 2007219) (lf 109958679560236) (lf 2007219) (lf 2007219)) (node (lf 843877) (lf 936836693356052500) (lf 843877) (lf 843877)) (lf 3359023)) (node (node (lf 3691192343) (lf 1116976278525034520) (lf 3691192343) (lf 3691192343)) (node (lf 139650796011678) (lf 1008906379606097974) (lf 139650796011678) (lf 139650796011678)) (node (lf 108807751488355205353373736) (lf 6494019617145101828134) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309923)) (node (node (lf 303139) (lf 7516667932) (lf 303139) (lf 303139)) (node (lf 129755929673868) (lf 9150593983432754987092) (lf 129755929673868) (lf 129755929673868)) (lf 1675405039932047444) (lf 10939662364))) (node (node (node (lf 79790579942186610048679940) (lf 123156241973344) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189349391) (lf 1116985074618040360) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973286937) (lf 7674728314962298044424) (lf 5973286937) (lf 5973286937)) (lf 3211529)) (node (node (lf 26939175854089) (lf 1008885487811166224) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 100059853537326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 1071946882005975076) (lf 1990851) (lf 1990851)) (lf 3391803)) (node (node (lf 10330573011789929414664) (lf 1116976278525181976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15369576645) (lf 1117009263874179130) (lf 15369576645) (lf 15369576645)) (node (lf 16040960235) (lf 1071984262045827128) (lf 16040960235) (lf 16040960235)) (lf 3309941)) (node (node (lf 30239724216359) (lf 1144027563506122780) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412361) (lf 122604942196748) (lf 53331750412361) (lf 53331750412361)) (lf 16712130803) (lf 1144003926154002462)))) (node (node (node (node (lf 1335429) (lf 900819991971561526) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 819741997224280094) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 950357389318963242) (lf 1728595) (lf 1728595)) (lf 136905574121688)) (node (node (lf 1006739467) (lf 9150269686876188377104) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622097) (lf 4295344172) (lf 35737416622097) (lf 35737416622097)) (node (lf 1007691) (lf 7010528436916257636364) (lf 1007691) (lf 1007691)) (lf 3522841)) (node (node (lf 97317584773261) (lf 83567178907672) (lf 97317584773261) (lf 97317584773261)) (node (lf 34638576115755) (lf 123152819290158) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906676901) (lf 96767761121328) (lf 15906676901) (lf 15906676901)) (lf 3457353)) (node (node (lf 10478164980977407000588) (lf 86868935032860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877828) (lf 116555749425216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 110620845065368920025317422) (lf 107212048302096))) (node (node (node (lf 2483134469) (lf 139651063988282) (lf 2483134469) (lf 2483134469)) (node (lf 792726454291169416) (lf 1144001175226892318) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1098995421161226388) (lf 1099008066416705644) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 115457101795695841518534718)) (node (node (lf 80999653353768227677749252) (lf 7379454313390888255504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450128) (lf 123151745237036) (lf 1450128) (lf 1450128)) (node (lf 778271) (lf 7010564466812788293646) (lf 778271) (lf 778271)) (lf 3260709)) (node (node (lf 46731190542357) (lf 819738698689380376) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576148527) (lf 1116992771199598646) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911015) (lf 1062957274937262148) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 8191210140627843104918) (lf 4295344156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1695947) (lf 1144024264971518024) (lf 1695947) (lf 1695947)) (lf 7584161841) (lf 1116999920173121560))) (node (node (node (lf 1006706695) (lf 113262784806990) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 1008893185466564638) (lf 24741897609229) (lf 24741897609229)) (node (lf 2023623) (lf 1098966279136378888) (lf 2023623) (lf 2023623)) (lf 3162371)) (node (node (lf 87420906365063) (lf 8264961079325340647440) (lf 87420906365063) (lf 87420906365063)) (node (lf 1351829) (lf 1117005965339246636) (lf 1351829) (lf 1351829)) (node (lf 942147) (lf 6272640663966070390804) (lf 942147) (lf 942147)) (lf 3162419)) (node (node (lf 12282175639) (lf 9371765728147973521432) (lf 12282175639) (lf 12282175639)) (node (lf 4362543153) (lf 1144014369366868022) (lf 4362543153) (lf 4362543153)) (node (lf 128108474212521) (lf 7010555475006696325162) (lf 128108474212521) (lf 128108474212521)) (lf 3309929)) (node (node (lf 1351843) (lf 113254932676636) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465414) (lf 9372062998708729348180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2040053) (lf 139648916504604))) (node (node (node (lf 79791760605869320014209030) (lf 1117015865977405536) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 61027123601455) (lf 819747498674798632) (lf 61027123601455) (lf 61027123601455)) (node (lf 16711885013) (lf 9002947931467330224136) (lf 16711885013) (lf 16711885013)) (lf 3211535)) (node (node (lf 44531361882121) (lf 900799097828081680) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161174) (lf 123151745237038) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315726437) (lf 801732003874881574) (lf 7315726437) (lf 7315726437)) (lf 3375425)) (node (node (lf 84122774184073) (lf 927825093638864920) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 1144037459110920250) (lf 1630279) (lf 1630279)) (lf 16040943787) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 1144030862041055260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412305) (lf 122605076414478) (lf 53331750412305) (lf 53331750412305)) (lf 17114783987) (lf 13086605356)))) (node (node (node (node (lf 1597575) (lf 100063074869302) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 1116979577059917854) (lf 57727649128457) (lf 57727649128457)) (node (lf 1990867) (lf 950373881993625642) (lf 1990867) (lf 1990867)) (lf 8255332411)) (node (node (lf 9597722763) (lf 79167924437008) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605713) (lf 123151745138732) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728715) (lf 1062926485121597452) (lf 1728715) (lf 1728715)) (lf 3473693)) (node (node (lf 114909770817673) (lf 1143997876691763224) (lf 114909770817673) (lf 114909770817673)) (node (lf 11585104751532957843482) (lf 139646433361966) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892455) (lf 1062946279820984368) (lf 1892455) (lf 1892455)) (lf 3440975)) (node (node (lf 1302559) (lf 92363272028188) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 1117015860944044096) (lf 114912455598217) (lf 114912455598217)) (lf 139654017663206) (lf 107212584632344))) (node (node (node (lf 4630814725) (lf 113262784528448) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1008893184392560670) (lf 1400875) (lf 1400875)) (node (lf 974871) (lf 7674485120582419595272) (lf 974871) (lf 974871)) (lf 1148553160883421374)) (node (node (lf 9731940491) (lf 927820693310373904) (lf 9731940491) (lf 9731940491)) (node (lf 11289668611578869858322) (lf 109955995140140) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1826975) (lf 8781505941087655018510) (lf 1826975) (lf 1826975)) (lf 3211559)) (node (node (lf 10268876933) (lf 1008889885857513496) (lf 10268876933) (lf 10268876933)) (node (lf 69823216705583) (lf 9371846809433940754486) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642313) (lf 1062977066146562152) (lf 66528037642313) (lf 66528037642313)) (lf 3408225)) (node (node (lf 88521357598865) (lf 100059450884124) (lf 88521357598865) (lf 88521357598865)) (node (lf 13624713357) (lf 9150539936938691559502) (lf 13624713357) (lf 13624713357)) (lf 8255348851) (lf 107214597963804))) (node (node (node (lf 11208302727) (lf 1008922875703066708) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 1144001175227334686) (lf 59926672416805) (lf 59926672416805)) (node (lf 1777753) (lf 792708304966385672) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 7600770206283894702214) (lf 79169132642320) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134152365310100) (lf 1144030862041055276) (lf 134152365310100) (lf 134152365310100)) (node (lf 1876163) (lf 747687708834709540) (lf 1876163) (lf 1876163)) (lf 3309875)) (node (node (lf 12282159239) (lf 83570400378904) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 116553870213178) (lf 1630403) (lf 1630403)) (node (lf 1049465172316979368) (lf 8560226092389193351210) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342701)) (node (node (lf 1351717) (lf 136347495432220) (lf 1351717) (lf 1351717)) (node (lf 100949364644899552838074382) (lf 1144050653250650224) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2007269) (lf 1008895937332641822))) (node (node (node (lf 84122371432581) (lf 136350381572208) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049777679) (lf 92366493450280) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101272217) (lf 765699906978791436) (lf 15101272217) (lf 15101272217)) (lf 3408145)) (node (node (lf 10035389073414974177288) (lf 9150512881256066826256) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737953558553) (lf 109955995140142) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 1044926383753330726) (lf 7852630117) (lf 7852630117)) (lf 3506497)) (node (node (lf 972861642219094152) (lf 9150539907251877609496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503843527) (lf 927851479636181056) (lf 15503843527) (lf 15503843527)) (lf 1941613) (lf 3383707)) (node (node (lf 1035927981128999074) (lf 136347495825436) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 62127843385361) (lf 122606553661476) (lf 62127843385361) (lf 62127843385361)) (lf 2039929) (lf 13086752812))))) (node (node (node (node (node (lf 90119) (lf 139651063988268) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 9371702681051725103134) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027448465) (lf 122608298491966) (lf 14027448465) (lf 14027448465)) (lf 66528306077753)) (node (node (lf 110512261243017) (lf 1144050657881211000) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 9150539916047970631720) (lf 1450033) (lf 1450033)) (node (lf 761931) (lf 936836692819181580) (lf 761931) (lf 761931)) (lf 3277077)) (node (node (lf 88520417992845) (lf 9371900831738748370960) (lf 88520417992845) (lf 88520417992845)) (node (lf 66524816023593) (lf 136347495432238) (lf 66524816023593) (lf 66524816023593)) (node (lf 6778560549) (lf 855777398426681386) (lf 6778560549) (lf 6778560549)) (lf 3227973)) (node (node (lf 1946378259) (lf 1116976278525575192) (lf 1946378259) (lf 1946378259)) (node (lf 44535120453641) (lf 1144024264971190336) (lf 44535120453641) (lf 44535120453641)) (lf 1957999) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 13086752826) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 9150404802561591132190) (lf 97318121824393) (lf 97318121824393)) (node (lf 102762089264516544363790356) (lf 116010288349232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816755)) (node (node (lf 11476885643) (lf 79172353622032) (lf 11476885643) (lf 11476885643)) (node (lf 62125695639569) (lf 1008906378532012076) (lf 62125695639569) (lf 62125695639569)) (node (lf 1126021966727823514) (lf 792721504877281294) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3440927)) (node (node (lf 1204243) (lf 756688303235072024) (lf 1204243) (lf 1204243)) (node (lf 69823350956091) (lf 1116992771199549494) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449927719) (lf 1044932980823097394) (lf 7449927719) (lf 7449927719)) (lf 3424597)) (node (node (lf 86441664369572064459407374) (lf 4295327772) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769540) (lf 8265096218100487585864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584211049) (lf 900827138058944536))) (node (node (node (lf 10000375941) (lf 10939662400) (lf 10000375941) (lf 10000375941)) (node (lf 15704875170) (lf 9150485867354883948574) (lf 15704875170) (lf 15704875170)) (node (lf 2023641) (lf 765699906710355976) (lf 2023641) (lf 2023641)) (lf 8523751521)) (node (node (lf 43432789811215) (lf 954842291477266448) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089971177395601554) (lf 136347495432236) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1013431976446263456) (lf 801728704534691860) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260715)) (node (node (lf 1677910035) (lf 83567179055128) (lf 1677910035) (lf 1677910035)) (node (lf 140200551833759) (lf 954863184077553718) (lf 140200551833759) (lf 140200551833759)) (node (lf 108807456308923179341512744) (lf 792723698129174564) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539297)) (node (node (lf 123156108132504) (lf 1144014369366392860) (lf 123156108132504) (lf 123156108132504)) (node (lf 129756332376260) (lf 1144027563506401358) (lf 129756332376260) (lf 129756332376260)) (lf 1675405039932162148) (lf 123156241842204))) (node (node (node (lf 40133852274697) (lf 1117009268907638868) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532859376786292748) (lf 954855485616783400) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510288969) (lf 936823494652919816) (lf 6510288969) (lf 6510288969)) (lf 3350935)) (node (node (lf 1187857) (lf 900799095143661584) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 139646433361964) (lf 34638441930791) (lf 34638441930791)) (node (lf 1892515) (lf 882795697656070180) (lf 1892515) (lf 1892515)) (lf 3277113)) (node (node (lf 31337759285257) (lf 954846689523925016) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 1144024264971190330) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8255299691) (lf 1062946276330897456) (lf 8255299691) (lf 8255299691)) (lf 3178869)) (node (node (lf 10773348921001831055364) (lf 1008919572671741980) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8191291231262545068174) (lf 1004417075240370184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8121147447) (lf 107212987826206)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139651063988270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 86868935147550) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399313) (lf 1004407181514620964) (lf 14027399313) (lf 14027399313)) (lf 136905708437720)) (node (node (lf 7379454317793767399558) (lf 7822104113566684741648) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62125695688749) (lf 1116985074618597416) (lf 62125695688749) (lf 62125695688749)) (node (lf 680011) (lf 738667308461096972) (lf 680011) (lf 680011)) (lf 3408153)) (node (node (lf 97317584773263) (lf 1116971880479064080) (lf 97317584773263) (lf 97317584773263)) (node (lf 11511308769138242404392) (lf 1008922871206674478) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15638241445) (lf 1062942981286101034) (lf 15638241445) (lf 15638241445)) (lf 3375433)) (node (node (lf 10671579275) (lf 900806791724777500) (lf 10671579275) (lf 10671579275)) (node (lf 48933166948361) (lf 1117005965339246656) (lf 48933166948361) (lf 48933166948361)) (lf 61030076637231) (lf 954852740864573456))) (node (node (node (lf 2483101701) (lf 7516741690) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289445) (lf 1008893184392511518) (lf 128104984289445) (lf 128104984289445)) (node (lf 972894631594852500) (lf 1099000917376532542) (lf 972894631594852500) (lf 972894631594852500)) (lf 2007277)) (node (node (lf 15944059559947) (lf 711647913478176784) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879645328) (lf 4295442476) (lf 11879645328) (lf 11879645328)) (node (lf 794719) (lf 6494019603950962294798) (lf 794719) (lf 794719)) (lf 3178789)) (node (node (lf 10403094675) (lf 756688307798474776) (lf 10403094675) (lf 10403094675)) (node (lf 35738356146207) (lf 954863182198341686) (lf 35738356146207) (lf 35738356146207)) (node (lf 15638257863) (lf 134151156957240) (lf 15638257863) (lf 15638257863)) (lf 3473751)) (node (node (lf 105014166282383) (lf 139646432804892) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560262142083443769480) (lf 1008916275210747976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129722695729) (lf 89620399128600))) (node (node (node (lf 13221666949) (lf 139651063988288) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 954849989938020382) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728663) (lf 882793497022201864) (lf 1728663) (lf 1728663)) (lf 8121098305)) (node (node (lf 81604190059559036492267526) (lf 1143993478645399568) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12013838485) (lf 1117002666804314156) (lf 12013838485) (lf 12013838485)) (node (lf 827459) (lf 1044923084413141012) (lf 827459) (lf 827459)) (lf 3457327)) (node (node (lf 3691241495) (lf 819738699360550936) (lf 3691241495) (lf 3691241495)) (node (lf 17047216286) (lf 9150593966940080570422) (lf 17047216286) (lf 17047216286)) (node (lf 136904835915945) (lf 936839987327336486) (lf 136904835915945) (lf 136904835915945)) (lf 3178857)) (node (node (lf 319523) (lf 136347495383068) (lf 319523) (lf 319523)) (node (lf 129756332327052) (lf 9371954912317672259668) (lf 129756332327052) (lf 129756332327052)) (lf 16712114419) (lf 13087146012))) (node (node (node (lf 79791760533807327459983364) (lf 123152819290179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61026184060971) (lf 1144006672784916520) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120901657) (lf 8560226073697495678984) (lf 8120901657) (lf 8120901657)) (lf 3293449)) (node (node (lf 44531361898505) (lf 79172353916944) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015642841255) (lf 100063074762798) (lf 105015642841255) (lf 105015642841255)) (node (lf 1597603) (lf 1098968479770247204) (lf 1597603) (lf 1597603)) (lf 3473723)) (node (node (lf 10330573028832560988180) (lf 1143997876692058136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15369674949) (lf 1144030862041055290) (lf 15369674949) (lf 15369674949)) (node (lf 15906726059) (lf 1099005860212703288) (lf 15906726059) (lf 15906726059)) (lf 3342709)) (node (node (lf 56628540203047) (lf 1008922871206674460) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843434569) (lf 1004407179904008204) (lf 62127843434569) (lf 62127843434569)) (lf 17114800375) (lf 1144021518340046878)))) (node (node (node (node (lf 1597573) (lf 1008913531129298998) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 86865311285278) (lf 57728185999397) (lf 57728185999397)) (node (lf 696403) (lf 116009885696042) (lf 696403) (lf 696403)) (lf 2056315)) (node (node (lf 1812045835) (lf 9371630615761105649680) (lf 1812045835) (lf 1812045835)) (node (lf 62126769446959) (lf 109955994992684) (lf 62126769446959) (lf 62126769446959)) (node (lf 614427) (lf 792710503989641228) (lf 614427) (lf 614427)) (lf 3375389)) (node (node (lf 114909770817677) (lf 1008889885857382424) (lf 114909770817677) (lf 114909770817677)) (node (lf 11584834533905444192282) (lf 1117015860944044078) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16443547845) (lf 882802294725836848) (lf 16443547845) (lf 16443547845)) (lf 3539273)) (node (node (lf 1279072873654468628) (lf 1116979577059786780) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135164195684672269221896) (lf 1117009263874179136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 140203773485263) (lf 1144003925214478352))) (node (node (node (lf 4630618117) (lf 109962102112320) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915957412) (lf 900806791725056030) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 729111) (lf 720652915320127496) (lf 729111) (lf 729111)) (lf 1148555360443678942)) (node (node (lf 9887652990688889487364) (lf 79167924568080) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879645328) (lf 7516667948) (lf 11879645328) (lf 11879645328)) (node (lf 1843423) (lf 855761998687174670) (lf 1843423) (lf 1843423)) (lf 3309861)) (node (node (lf 10182981044251920580612) (lf 83566776385560) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576148511) (lf 1144014369366474806) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577781927) (lf 1098986071956291652) (lf 16577781927) (lf 16577781927)) (lf 3440987)) (node (node (lf 8191210140627843104910) (lf 123151745138716) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663115) (lf 9372062992111659581512) (lf 1663115) (lf 1663115)) (lf 62129454063665) (lf 1144003925751349272))) (node (node (node (lf 2617319431) (lf 1117005970372755534) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 9150593953745941037086) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630359) (lf 7674584199774221926408) (lf 1630359) (lf 1630359)) (lf 3187075)) (node (node (lf 113809185431687) (lf 819734304535265296) (lf 113809185431687) (lf 113809185431687)) (node (lf 2007205) (lf 1008922871206674476) (lf 2007205) (lf 2007205)) (node (lf 106994141370981130044981282) (lf 6567806583544469602324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195187)) (node (node (lf 10671546515) (lf 83567179153432) (lf 10671546515) (lf 10671546515)) (node (lf 1441187619047669808) (lf 9372062982216054931510) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 136904835670185) (lf 8560081977201117233194) (lf 136904835670185) (lf 136904835670185)) (lf 3342697)) (node (node (lf 1368227) (lf 116553870213148) (lf 1368227) (lf 1368227)) (node (lf 100948774286038799349235726) (lf 1117015860944175200) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905641205973) (lf 139651063988252))) (node (node (node (lf 79791760605869320014209028) (lf 1144037461594194016) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 25841409253391) (lf 9150404808059149271080) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564368537) (lf 720657313635139596) (lf 14564368537) (lf 14564368537)) (lf 3244303)) (node (node (lf 44533509398541) (lf 9150485859658302554128) (lf 44533509398541) (lf 44533509398541)) (node (lf 1107986125593821334) (lf 7516667950) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852597349) (lf 91270202982438) (lf 7852597349) (lf 7852597349)) (lf 3408193)) (node (node (lf 88520954912905) (lf 9150512885654113337368) (lf 88520954912905) (lf 88520954912905)) (node (lf 5302198343) (lf 136347495825466) (lf 5302198343) (lf 5302198343)) (lf 16846250155) (lf 3219847)) (node (node (lf 88859811120682653817520134) (lf 123152819290140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 1004407180038225934) (lf 62127843434513) (lf 62127843434513)) (lf 16577880247) (lf 4295327779)))) (node (node (node (node (lf 1204363) (lf 107214598438966) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 1144001175226794014) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728659) (lf 1044951123436044330) (lf 1728659) (lf 1728659)) (lf 8255266875)) (node (node (lf 10403029131) (lf 79168729743376) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446957) (lf 7516569644) (lf 62126769446957) (lf 62126769446957)) (node (lf 2056403) (lf 720657313769357326) (lf 2056403) (lf 2056403)) (lf 3490077)) (node (node (lf 114910844559497) (lf 711652308303462424) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564735) (lf 1144050653250650158) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 1098975076840013872) (lf 7449944167) (lf 7449944167)) (lf 3457359)) (node (node (lf 10551960965571011592206) (lf 1008898681950502940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 119310502109321) (lf 1144037459110920256) (lf 119310502109321) (lf 119310502109321)) (lf 131407344877774) (lf 878301993096364056))) (node (node (node (lf 9463472261) (lf 116559171977280) (lf 9463472261) (lf 9463472261)) (node (lf 32438747504683) (lf 86868935311390) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038938879508502) (lf 720657313366704136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9408965512754617893054)) (node (node (lf 9731940485) (lf 79172353753104) (lf 9731940485) (lf 9731940485)) (node (lf 11289920815357227327522) (lf 113254932676652) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1843297) (lf 738678309751390228) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 14295441557) (lf 83570400264216) (lf 14295441557) (lf 14295441557)) (node (lf 69823216705567) (lf 927841586313281590) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642281) (lf 1099005863165591656) (lf 66528037642281) (lf 66528037642281)) (lf 3440993)) (node (node (lf 123705863954585) (lf 100059853537308) (lf 123705863954585) (lf 123705863954585)) (node (lf 15906513093) (lf 9371900865823608832078) (lf 15906513093) (lf 15906513093)) (lf 7852679219) (lf 13086703644))) (node (node (node (lf 11208351879) (lf 1008922871206674499) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 9372062969021915398174) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510288981) (lf 7010555456314998652936) (lf 6510288981) (lf 6510288981)) (lf 3285391)) (node (node (lf 927820697673220230) (lf 1008885487811117072) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1499191) (lf 123152819290156) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 765702107344224292) (lf 1876131) (lf 1876131)) (lf 3326259)) (node (node (lf 6715326495144419672198) (lf 1116976278525132824) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663171) (lf 123151745286202) (lf 1663171) (lf 1663171)) (node (lf 1117020816129196200) (lf 8781695107665167712298) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3285391)) (node (node (lf 24741763391493) (lf 139646432968732) (lf 24741763391493) (lf 24741763391493)) (node (lf 131405666967751) (lf 116009886015530) (lf 131405666967751) (lf 131405666967751)) (lf 2007253) (lf 1008913529518686238))) (node (node (node (lf 92919001325701) (lf 136347495825475) (lf 92919001325701) (lf 92919001325701)) (node (lf 91276186993368266130636814) (lf 1116985074618204200) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16711885001) (lf 792721504743063564) (lf 16711885001) (lf 16711885001)) (lf 3440913)) (node (node (lf 10035389090457605750796) (lf 9371873810140984098832) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 66524816023607) (lf 113254932676654) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 1098969579281874982) (lf 7315693637) (lf 7315693637)) (lf 3522881)) (node (node (lf 972865490711134344) (lf 9371900836136794882072) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13893165191) (lf 954873077803057216) (lf 13893165191) (lf 13893165191)) (lf 1639371844329750628) (lf 3408255)) (node (node (lf 1035920284480454790) (lf 139646433361948) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192721) (lf 116009886548010) (lf 62128917192721) (lf 62128917192721)) (lf 66528440393785) (lf 123158389325868))))) (node (node (node (node (node (lf 155655) (lf 13086703662) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 86864505962526) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858284177) (lf 114359947386960) (lf 114912858284177) (lf 114912858284177)) (lf 8121032761)) (node (node (lf 6198790635083801870468) (lf 684626311150501904) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189365801) (lf 1008898683024703528) (lf 26941189365801) (lf 26941189365801)) (node (lf 1007709) (lf 1044923083876270092) (lf 1007709) (lf 1007709)) (lf 3293461)) (node (node (lf 97316511015053) (lf 1008885488885170192) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524816023577) (lf 139646432968750) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906709733) (lf 882798996190953514) (lf 15906709733) (lf 15906709733)) (lf 3260741)) (node (node (lf 3959660571) (lf 1143997876692451352) (lf 3959660571) (lf 3959660571)) (node (lf 57729259986953) (lf 954876376337989696) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574799) (lf 878285499884830736))) (node (node (node (lf 1089541) (lf 116561319460922) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 9371765731446508404766) (lf 128104984289447) (lf 128104984289447)) (node (lf 102762974726248130400632852) (lf 122607358115888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747)) (node (node (lf 13624500363) (lf 1116971880478375952) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446929) (lf 100063074762796) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510321749) (lf 87970460139534) (lf 6510321749) (lf 6510321749)) (lf 3473695)) (node (node (lf 3422724115) (lf 756688304577249304) (lf 3422724115) (lf 3422724115)) (node (lf 35738356211759) (lf 1144014369366425654) (lf 35738356211759) (lf 35738356211759)) (node (lf 6912794663) (lf 107762877497400) (lf 6912794663) (lf 6912794663)) (lf 3539285)) (node (node (lf 88521357615247) (lf 123151745122332) (lf 88521357615247) (lf 88521357615247)) (node (lf 7969930299079227113608) (lf 954873079682203720) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856913457) (lf 954870333587488792))) (node (node (node (lf 11074117765) (lf 13087146048) (lf 11074117765) (lf 11074117765)) (node (lf 128654337392778) (lf 927828392173748254) (lf 128654337392778) (lf 128654337392778)) (node (lf 1777815) (lf 792721504474628104) (lf 1777815) (lf 1777815)) (lf 8523751489)) (node (node (lf 43433863553039) (lf 1008885487811018768) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466533) (lf 139646432968748) (lf 1466533) (lf 1466533)) (node (lf 123709958062240) (lf 87970862792724) (lf 123709958062240) (lf 123709958062240)) (lf 3391789)) (node (node (lf 2080579607) (lf 1008889885857529880) (lf 2080579607) (lf 2080579607)) (node (lf 12819284126) (lf 9150539923744552026166) (lf 12819284126) (lf 12819284126)) (node (lf 108807751456828358694338600) (lf 7010555471708161441828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162467)) (node (node (lf 123156108132496) (lf 4295442460) (lf 123156108132496) (lf 123156108132496)) (node (lf 114362766885004) (lf 9372062995410194464846) (lf 114362766885004) (lf 114362766885004)) (lf 13724918087124272316500) (lf 123151745310748))) (node (node (node (lf 40134926016521) (lf 1144030866671910996) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189349415) (lf 1008898681950535720) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510288921) (lf 1044909887320424456) (lf 6510288921) (lf 6510288921)) (lf 3547567)) (node (node (lf 9346855575561) (lf 927820693310537744) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 1144050653250650156) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 936838893184614436) (lf 1990891) (lf 1990891)) (lf 3326265)) (node (node (lf 48932092846101) (lf 1008889885857677336) (lf 48932092846101) (lf 48932092846101)) (node (lf 11953940565910645915652) (lf 1008922871206674490) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960523) (lf 1098975073886732336) (lf 7449960523) (lf 7449960523)) (lf 3195253)) (node (node (lf 1026913085091496068) (lf 113257214492700) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125297806) (lf 1044909887320645640) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523800679) (lf 1116982328389730334)))) (node (node (node (node (lf 1106053) (lf 107214597996598) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 1116979577059901470) (lf 31339370061861) (lf 31339370061861)) (node (lf 15101206673) (lf 950352991003951142) (lf 15101206673) (lf 15101206673)) (lf 1121531563521933528)) (node (node (lf 7379454317793767399556) (lf 8264825971336519286800) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416622121) (lf 1144006672785473576) (lf 35737416622121) (lf 35737416622121)) (node (lf 1007699) (lf 7010501415318493364236) (lf 1007699) (lf 1007699)) (lf 3424537)) (node (node (lf 88520417976457) (lf 1143993478645940240) (lf 88520417976457) (lf 88520417976457)) (node (lf 11511308765289750265880) (lf 116555749425198) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16443613413) (lf 1098971778305130538) (lf 16443613413) (lf 16443613413)) (lf 3408201)) (node (node (lf 86871821664394) (lf 954849988058529820) (lf 86871821664394) (lf 86871821664394)) (node (lf 57729259970569) (lf 1144027563506122816) (lf 57729259970569) (lf 57729259970569)) (lf 61029808201775) (lf 954870333050617872))) (node (node (node (lf 4630585349) (lf 13087146042) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 86868935262238) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098997070630109332) (lf 1099000917779185732) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16779215084)) (node (node (lf 15944059559941) (lf 9150296708473952649232) (lf 15944059559941) (lf 15944059559941)) (node (lf 1450152) (lf 109955995090988) (lf 1450152) (lf 1450152)) (node (lf 778319) (lf 792711603501269006) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 1220629) (lf 9371702677753190219800) (lf 1220629) (lf 1220629)) (node (lf 69823350956079) (lf 1008906378532094006) (lf 69823350956079) (lf 69823350956079)) (node (lf 15638257831) (lf 936856485370658884) (lf 15638257831) (lf 15638257831)) (lf 3490135)) (node (node (lf 105014032031887) (lf 100059182383132) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560262142083443753096) (lf 9371954905720602493000) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7584194641) (lf 107212585173016))) (node (node (node (lf 13221798021) (lf 109964249923656) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 9150539910550412492830) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023647) (lf 936836692550746120) (lf 2023647) (lf 2023647)) (lf 8120967233)) (node (node (lf 81605370723237347941498886) (lf 819734301314039824) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16443138213) (lf 1144024264971190316) (lf 16443138213) (lf 16443138213)) (node (lf 876647) (lf 1062937482922655764) (lf 876647) (lf 876647)) (lf 3522863)) (node (node (lf 10671562903) (lf 819738702581776408) (lf 10671562903) (lf 10671562903)) (node (lf 4362592313) (lf 9371954895824997842998) (lf 4362592313) (lf 4362592313)) (node (lf 136904835899593) (lf 1044926379994841126) (lf 136904835899593) (lf 136904835899593)) (lf 3211625)) (node (node (lf 352291) (lf 139646432919580) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 1117009263874408532) (lf 1695823) (lf 1695823)) (lf 2007283) (lf 136350381572124))) (node (node (node (lf 79791760605864921497911300) (lf 123158389456992) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34637904994343) (lf 1008898681950552104) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101272277) (lf 8707800026287440527368) (lf 15101272277) (lf 15101272277)) (lf 3326217)) (node (node (lf 44533509398543) (lf 1116971880478670864) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015642841239) (lf 1116992771199516718) (lf 105015642841239) (lf 105015642841239)) (node (lf 8929278100447367282850) (lf 765703206855852070) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 10330573028832560988168) (lf 900803495874592792) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 14295801989) (lf 123152819290170) (lf 14295801989) (lf 14295801989)) (lf 16846282987) (lf 3252619)) (node (node (lf 88858040197222780681601030) (lf 116555749425180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523123217) (lf 950352989393338382) (lf 44535523123217) (lf 44535523123217)) (lf 16712130791) (lf 819747502097350696)))) (node (node (node (node (lf 1138823) (lf 100063074762787) (lf 1138823) (lf 1138823)) (node (lf 31339370061833) (lf 86865713938462) (lf 31339370061833) (lf 31339370061833)) (node (lf 1745107) (lf 950363986388828202) (lf 1745107) (lf 1745107)) (lf 8523833451)) (node (node (lf 1812062219) (lf 711647907975233552) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688721) (lf 113254932529196) (lf 62125695688721) (lf 62125695688721)) (node (lf 1007643) (lf 7010555458514021908492) (lf 1007643) (lf 1007643)) (lf 3391773)) (node (node (lf 114910844559501) (lf 83570400133144) (lf 114910844559501) (lf 114910844559501)) (node (lf 11585104751532957909034) (lf 1144037459110920238) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16443547813) (lf 936845490254381104) (lf 16443547813) (lf 16443547813)) (lf 3359055)) (node (node (lf 1279072873654468620) (lf 1144001175226662940) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485877768) (lf 1144030862041055296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140203773452495) (lf 1144021517400522768))) (node (node (node (lf 2483200005) (lf 109964249595968) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915957384) (lf 927828389891932190) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 974919) (lf 7674476113383164837896) (lf 974919) (lf 974919)) (lf 1148555360443547838)) (node (node (lf 9887652997285959254020) (lf 79168729874448) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 136347495383084) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 936826793187803150) (lf 1827023) (lf 1827023)) (lf 3326245)) (node (node (lf 10268876947) (lf 83567179038744) (lf 10268876947) (lf 10268876947)) (node (lf 69823216705591) (lf 8265042165009354391606) (lf 69823216705591) (lf 69823216705591)) (node (lf 15503777959) (lf 1044949473497514064) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 8191210140627843072142) (lf 7516569628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15906513099) (lf 8265096221399022469198) (lf 15906513099) (lf 15906513099)) (lf 111225344864161882050265136) (lf 1144021517937393688))) (node (node (node (lf 2617368583) (lf 1144027568137027662) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 9371954882630858309662) (lf 59926403964941) (lf 59926403964941)) (node (lf 2023575) (lf 7674593206973476683784) (lf 2023575) (lf 2023575)) (lf 3195139)) (node (node (lf 113810124972175) (lf 9150404794865009737744) (lf 113810124972175) (lf 113810124972175)) (node (lf 2007189) (lf 116555749425196) (lf 2007189) (lf 2007189)) (node (lf 1892581) (lf 792714902036152340) (lf 1892581) (lf 1892581)) (lf 3227955)) (node (node (lf 10671546503) (lf 954846689523875864) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 109955995140154) (lf 565315) (lf 565315)) (node (lf 1117020816129425608) (lf 1044928579018096682) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178861)) (node (node (lf 1400995) (lf 123151745286172) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 1144037459111051360) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712114405) (lf 89620801388574))) (node (node (node (lf 84122371432583) (lf 1144037463741677664) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049810447) (lf 9371765736944066543656) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101272265) (lf 738678309214519308) (lf 15101272265) (lf 15101272265)) (lf 3326223)) (node (node (lf 44533509398537) (lf 9371846788543219826704) (lf 44533509398537) (lf 44533509398537)) (node (lf 1107989974220062870) (lf 136347495383086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7047258181) (lf 882796797167697958) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 720660063086346376) (lf 8265096191712208519192) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13893181639) (lf 139646433361978) (lf 13893181639) (lf 13893181639)) (lf 15772246187) (lf 3416479)) (node (node (lf 100616656707719) (lf 1117015860944044060) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192777) (lf 950352989795991572) (lf 62128917192777) (lf 62128917192777)) (lf 17114783975) (lf 10939269164)))) (node (node (node (node (lf 1597579) (lf 1116999922186387510) (lf 1597579) (lf 1597579)) (node (lf 97318121824421) (lf 819741997492781086) (lf 97318121824421) (lf 97318121824421)) (node (lf 1744981) (lf 1062965521945559082) (lf 1744981) (lf 1744981)) (lf 2089211)) (node (node (lf 11476770955) (lf 79169132396560) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 136347495284780) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728667) (lf 738678309348737038) (lf 1728667) (lf 1728667)) (lf 3522845)) (node (node (lf 114910844690577) (lf 8264852997332330070040) (lf 114910844690577) (lf 114910844690577)) (node (lf 35738356244535) (lf 100059853570102) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047274535) (lf 97867272749106) (lf 7047274535) (lf 7047274535)) (lf 3539279)) (node (node (lf 10551960982613777399830) (lf 92366493253660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595131529) (lf 136347495825472) (lf 128106595131529) (lf 128106595131529)) (lf 7584211053) (lf 107212584730648))) (node (node (node (lf 10000343173) (lf 116561319460928) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1116979577060065310) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777875) (lf 7674512142180183867400) (lf 1777875) (lf 1777875)) (lf 8523817073)) (node (node (lf 79174300680324) (lf 1116971880478507024) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920813158002606098) (lf 116553870213164) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12986944728738600517712) (lf 747685509006147604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326247)) (node (node (lf 14295408773) (lf 1116976278525018136) (lf 14295408773) (lf 14295408773)) (node (lf 34638307647519) (lf 9150512902146787754038) (lf 34638307647519) (lf 34638307647519)) (node (lf 62129453998121) (lf 1099008062188847212) (lf 62129453998121) (lf 62129453998121)) (lf 3473761)) (node (node (lf 123705863954577) (lf 1008906378532012060) (lf 123705863954577) (lf 123705863954577)) (node (lf 14027366541) (lf 1008919573745631310) (lf 14027366541) (lf 14027366541)) (lf 9224480056519836713138) (lf 10939269148))) (node (node (node (lf 7305658333200028598407) (lf 1008922877850550356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 819747494782402600) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973385289) (lf 7674638242969750470664) (lf 5973385289) (lf 5973385289)) (lf 3293443)) (node (node (lf 927828394321764490) (lf 79172353867792) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34638441930803) (lf 1117015860944044076) (lf 34638441930803) (lf 34638441930803)) (node (lf 1925351) (lf 792723705108496420) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 1253401) (lf 1143997876692008984) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 7516717114) (lf 1613893) (lf 1613893)) (node (lf 1117020815994978472) (lf 855780690384846896) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342703)) (node (node (lf 10773096719422698307588) (lf 109958679560220) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 131405666967695) (lf 950352988990685192) (lf 131405666967695) (lf 131405666967695)) (lf 16443547861) (lf 86868935073822))) (node (node (node (lf 92919001391241) (lf 136352529055856) (lf 92919001391241) (lf 92919001391241)) (node (lf 91277957943850287122169894) (lf 9150485872852442087464) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564270233) (lf 801728703997820940) (lf 14564270233) (lf 14564270233)) (lf 3457297)) (node (node (lf 10035389090457605750792) (lf 8265096187314162008080) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339772715033) (lf 116553870213166) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693605) (lf 792727003643379754) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 972865490711117960) (lf 1008889886931681304) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1646665) (lf 1008916274136809536) (lf 1646665) (lf 1646665)) (lf 13429734148749317144620) (lf 3441023)) (node (node (lf 8486322021408760414342) (lf 1144050653250650140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396716473473078722576) (lf 122606956314666) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 66528440295481) (lf 10939662380))))))
set_option maxRecDepth 524288 in
private def p22809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c26b8c463082a35c26dfc7411b7b1d0c37d4db78ef61de26d7c4b3064606240cf47258ee21c926cec7770ef935c6213816d0e471c8c3bb868c98e7109c39287710d320652638c5290c6931be0a9817898db1bec6ba87430d5131ae3bb869698d31a843bd86f298cb060c6bb8c63832a317e350877b0d29316625a8dae987f11cc2174c3b8bda30de2ec876d88e618323b4c467097d078e01d81e28a6f0c1c236816e8a6b14dc29a84588e1317e431b46d389ea18042a146c1820e02fa35cc52f18dd19963ae86b88cbb02942524655890205ea309c56d04890bbe0a782ef068d182e2978227075d133e0d6834686cf17c4136c47d0aaa183a11fc35706cd07e639b870881d31d743b485c481670d5c211836480a3024c07480b28017002c2678c3700a231a413682dd03f208fc63142198cca1db2005c00b09a2132c10c8c6b044631b46328c3718b2073c10182c705a60b546318c3f18e6049c3028c6904da0b7461d82bf0da619543a6876518be1522125c60b088a184a005c2c718c6002c13682dd047f30dc62c81cf05a60b5461f8c73024e16f41258c7080170b1c631821918d6088c6368c3718b2073c32e82d305aa30fc63985bd09ea31c432a86c10e8e08fc00584d498e308646358c65044631b430284f504061d343b2854718bf171c1bf8db68ea31dbc3a8426d98d630dc62c805118be074c1364c3b98d6014462f8219044616cc636426d84da09ac6388c3b0a6631be02e820098d7014461b8d9d18d1194e329800c98d3319432e805118be0d4c5494c3780a2317c32e81d30486091404f80a30ada15cc61b8123187635c407488bc857b073417082bc8caf195c006465d80a2317c1698c3f0cba00c401c8c3718d60f0c637825118d119760288c5f0cba31bc12e8251186e31a662c809f03a6090a5f1c76f0eb119761698c3f0cba30dc16a82c718e6318c6328be3078631ac2808be589be1daa5f1c423078631aa3b5c3570a02108c1b3465d85a630fc32e862d18e519760288c5f049e31640e9856d0e422f8c5f282c718c6319432e8c6b0c560ee2289c6050a9113c6238842e87730ee4252424b8caa1b4c15f421980a2317c0e9821909e2079c0088047186e093c12e8c59049631ba278c57718d60d5c278851718e60b4c1638c3f18c6319421180390a251d6e3b986d28ccf199c34946d58cc21daa35cc7690d0f180c2e246858e0e10c63ae876884330b54639805118be074c5f182d3187e3194342804703ce15dc2868c6b18da108c10c860514ca10c4535468598ca0b1c63182d3187e0b546398c37006215dc635865d86ae1404211851386ce137e09385bd03a21c0438386550cba1b4c3428769057e171c1808134875f01740fe43138cca1d6a134c7730d7107e662c8c5f1b3a09a41768c6882b7056c17b405185a630fc63281d3075e087c2bb8c6b0daa0c4c634805103ce003c0fe81f90a5e0b741768c6d18c613dc09382d518e6108c30285bd1b7e0afa189c3af0daa1a1c289405185a630fc28b8c73075e087c2bb850d075236dc6328c6d0c0a13c426b84df18b21b54635803906ae074c0fd81fd00a2017461d80991b820c4c63482ed18c6049c2de800d0b8e36f43294dc1875e1b5428944df843e074c26f46d5843e074c0e78c5909bf137c0f384d90489137e007801103fa137c1234687843e074c1898c59048a090c26c801103cd0c4e18986868a270b4c1d7821f0aee31ac16a8c7318ca074c289804703ce143463686050da936fe2e386d31b7b1dcc3b246d5987e108c280803906ae1b52289c3af043e15dc0e98dbd05ba0f3428981e7001e07e26dec2d3075e087c2bb8c6b05aa0b1c61f8c730846140401c835718c636ec36986550e020d9a1d7c3af05aa31ca6ddc12705751b6632e86d89b731b4c3b986e29b6f107c2118c6b18af0d64027851906e10ebe62b83af0d0f0b1c631443188e610c2330c6610d0d36d63b986c08dab172c3b4865d0e0e0d9a1d7c1cd05a630fc63281270b7a0b8415f86d30caa1d941d7857718d6140421186598c06171a1d7cc6505c207342de82d3187e049c15f86d50cb21aec101822d18da0ebc02b8c4f187636ce08682b29b631dd436a46b183a2082c17083af000e0afa338c7370ce115de0e9804f0a32079a124c7590ede1ac2053c577014e09226d7c46f098936b60e7805704ea07ca6d5c6791b531dec35040e1887a1a943b8872a81bf037c00b80e09b4f2e0431f8b849b4b015428f81f29b4729ac29f8acc9b4316c41c88bb0849715b41254d9f8ec61c4a6cecc5718be099c62c455f896a11dc20884c48abb157c26b855c9b370a9c14989489b3312d420b846f08b1365e25a8d9588f2131a6c9c4b508060ecc1f245998ae216626becd7d037236460c68024875f147c0fa43a9875e110c1d445718ae215bc2524d8f88fe05ea6c6c47f02f9152e3bb87228a93152c26585489b171c943b886989b1312a40c984bf1b0f1a5c3bb873a9b0b12dc1bb83b308020f926c1c4b50816130a6c0c16f1aff1a843bd868a85e30bc417a85f906991e0e240817c82ff1aa43a1878282ef05fc22381768e43029412443ff87160d8c1ff87030eea1c826bec155031606e26bdc5090aad35e62c0858309dd35de25981831aeb0ca46b9c14d033d35c66388c6f0b46317a050c09d014212926b7c1cb03c5) (ReplayFast.packedGroup 6 0x1de45644941924a0a4429f8ddf1b3a0a4429f89251bbe2ae46de8c6715ca250457082a3142235fc1aa4a119bce1bcc37b877b0ee21a843478e4d155635dc50881bf1182018c3898adb02d1319e1928e0d0c8e2abe25a84c31bce24f436b8e29117a0d5403186f70e261dc456b868f085e04bc0b446d7837e104450686d7159522de0b4806300d222dc2088aae8a7f0a446e58c67090211ec29f4c67852224947058c6d05f238443238c669c2339345534c6d8522372c7058ab9030e24947088ae515c20a8c6f58a1109660c8c726835518da2aaa708c9250522372c7058ab9064a38346f38deb038238a415a8e4d0696357a55ccab50c8e2ae2705c2911bbf38bc7138ae68c47188c31084ee95b704bc56d4dcb852236f63248e109b17194455a47118ee21c42212c415026626646c5842495932b245598ad51276317603483030e251de63bc83030c9225023bccc5d0c921de26d7c3551c5605ba56dc42f15b5367617c83031c9a24ca558c12f026610bc55846a98d5236f41aa4d9583b604bc16d4d7f863e319e7268aaa98bb192455c46ff9c720d52349c693072a1bfc38a469f8dfe1a7a567cacd0ed22b623bcc941159e2b6c3b4c0690e2712ac09981691ba2266236bc46b00d2051c0b78d7f1b5d14fe70f8ade8a7b0be471242a58ede1b5a148c2910a7e2b0423c8d830a7e2b0425a829108f20a9430f85ed0c6a174c3178dcb0c110a964928ac315760a94148853f15822ab456384790a7a1864258893708d612d4261833705fe17a40a58e130d161dec3bc86330b0e100c55e453f854a24dc1488925095a12a42338ac30e2611cc23e8abf157604cc03483f70a7e1da439e87710e221a3c6ef471385222b0c3228ac70bda392a152c2a505221bae2f6867d8902392a152cac3052212044928ac71c162b0425a8d95038222e415a82a51b062aec033853f1c9a2ab45638deb14120cf425a8d95038222e424084c307d2061c1a58aa318ba35cc0ba86a1085e1dec55f845f1cad157e6ce86ea8a7b393455144358ba6092a148c925158a19f449b83091c3a2b0429e8ac31ca62b1c30f871314120a4445c82b51caa0a9423b843485232b0c25a8925158a0c240df84c90abe2aec2ae806918ce047454982911ac519f671d8a09158a249470e8ac1096a11ec26384c303820fa445c8ac3054a100c55e80c50cfa360c55d467d80ce19f271dce3b1bd62b02721c4751c851c2625d83450e11397e05e80249cbb10542124e5b860a0c0c49f4d71826635c271ccc6b0de9389e3268ae48a8324941828e290aba193456585411ac519f671380ff0e221dc433e4e2f8c86191c5714713926e051c0c184b3033611b471c868b0d221dec3b186a10e26067c18e893708da14f425a8e5b088a18dc7178ac69cb724dc25a84c70986070c1f4841108122aec55e80691cb30dd41cb4e578e1a19e41cb80ff06e60dd40608d931579395649288b915860a9415a8d631b061572729ce2f158939460978e049c9f12043064e4d8be2392e2e9860c9c9317b43064e4786862a4a722c65115c5197e00687370cbd390e2ee813c9c83051c0b64e3f825e06526b9c4b3068235ca71ecac11c7738745624e39828e0c24709433f89660cfc6b94e3798d619ea71aca0f1412193450646818dfe1a02719cdd50cf91c5e3bd871698b724941508435127311dc6c14435924a023462d806300ce24e20b8c2af1a2505a60b8843502d138c60df88b88a7b14f45614e2f8c7e2b0a6f5c4b5037a37aa716c497090e0652715cdd50ded38a6150828f116910be20b842e8857105c2154e278a8211a4033837507de0e5a712c28f1c470c9c1aa4e218c9a2b7270fc64315c138763258ac29c371d8c3b04e19888e115c3064e178c822b1a70ac4b90bda18da709c16d02de04bc0998069157e2aec278c4170bba13c2708c65115c910be2e8842e9c1f0a8c1478a9c9bd3118c6f44e0d8c8e2b72701c14f097606ec0d8817d02f203447014e0b8c8a2b0a704c12f1c0f04cc55f8e058ba630fa701c13700ed1b3e37f86ce9c031d8c3664dff8266065209ec417027904e609f8139004937f629d83969bf70ecc2524df98bf2371a6fbc4170bba10ba6fac4b5081e13226f9c3df01bd37c625a8dea80f702046c6407780f601dc0124def88fe05e26f6c7770dd51b7e3bd86de9bd711ec26347298ef61ca421e4a6b8be617dc27746fd8dfe1bf2534c7810e3b1d8c38e4a6380ca05ba492ca63124a29ac3268a689bd304cc0b64de7896a131a09ec13d085d379606b8d849bc714bc2ad4de18be218326efc3971bbb10e40b54ddb80ca05aa6ecc18b0049375e23283f9097d30fe20b8c3e8d571bfc3554a6d881e1312492ca63124a29b43238a688dc31dc43704dd58ee21a3a6e1c5ef0bd613ba533c43d0d161dec3944925924a298a532cdc30d41298620d86250b7d297e20b842e88570da42154a01882e10aa3a0c7430e8124962e985ed124a18324ccc187032924962f684b908b612042398479124a299453384a7095a187c31b831d133204cc6e78a01068a297c53082fb0296061c0b68dd3832a3746635868c9b9f060c0a38c63033d37366bf816c811f051c6d7408d811a003c0474dcb8a52141c2ad4c73826610546394dc98bda371e25c861f0c6d371624081789b871dec39c4c6f890231ba6e0c18d01a2)) (q (ReplayFast.packedGroup 6 0x1dcc55d84bd038a250449b8acf0e7a1c4423987f58bb228041af83930a721fd24a0c37306ea2af406b87f987660f923fac5d104951dce1b4877082471dcc09189a5126e2afc09984ab08c617ec14882030ff21fd4207840d080a2b0455d8abd15862b3c1ba87390e761cf438b854b1baa39740b5816906c2052c0a2814915262ab42c5818707b21d2418680930ca61b8a3b9c7730246269449b8abf026612ac2318291159e1cec39e854b0e223754213816b0b8210e40a58aa306ce2aec3bdcab9072d1dde23e855507561dd6229860e876f067c54983391559048e4d28937157e04cc25584630246103c20684051582071455d8abd15862b3c1ba873b0a96109c2e0877502962a8c2f883b68eeb04cc2558463159e1cec2a584270b821ce425684150e5217841dbc9410976372430f860d035218bc21f83b70949048e0918773958209ee23c84c28247269449b8abf0266118c09180ab0e92061c5564123934a24dc099846309562b3c39d854b1cba0a44030835f0ee22aec1c783830e7e386c39c8717097a07141e6857b0eea058c0a58aa30be235a43b98123196e2b0c14282270b6e2a4c13d8d4c8eeb269449b81330956118c567873b0a96109c2e0873f1c361ce438b84bd038a12b420a82910fee1fec39485e10ee6048c1428ac30b6e19142c2824b158e15342a886230c691dce06080d7035a2af454983d90b0a164431d8ac68ee315541d4476f805604c403786570cd50a4614889a48ecf00fc021842c8ec70db4500475f895e2ac21ffc35707fd1d762598dce8eab12ac639474b897635f23a4c4ad1b111d1e2568dd683c714140f1461383ae184a3a1c4fd047d07460e88dba841b08346d241a1896606820f7c1cd03dd0afe0e882be8583074416042bb83a20aea0f9c1cd03e507c60e681f08483073c120436386ae0d8a1b2c35706c907860e581e087ab12bc1ea4427882a109a0d2c4b303490676259819c834712cc0d14633896218ca1edc4af07b50f6625783d887a712bc1e943d7895e0f5a0f2c1cb03c9077e0e581de8cc71d0c331469d8e861a7232dc76f0cb51cc63ba87308caf1dd432b47378eea1d9a381c7750e051abe3ba86ae8d931d8c364467f8ec619fa395c7710e551b1e3bb86c68e5b1dec39646e98ef61ba2365c77b0d951bc6378875e8e6b1bc43aa470b8de21c2a336c7370cd91b963ae86e489ab1dcc26a46538ee6194a26ac74709a91cce3a584d48e631d2426a44998e6a1262396c733093110f6396843c8e5f1cc421e472b8e5610f2331c72f08790036331800c8cb7196c0064ae58a3e07d60e681f495b705340cfc4b3033d2b3e23384bf895a12fa215c47108552b262598d74926b12e449a4a6d896a29b2263c4b9098d1dae01c876a8d73075435c43af83aa0eba1b8c35906e116fe20d85be8e43075c39041e783a6079a0ffc1d503fd08060ea82008487075c12144c9896a1322261c4b5098507f60ea81fc83f707540fd4433882e10ca216c41708590f9625b83e4848b075c122424783ae091a1f3c4b707cd0f8e25b83e28c7b12e431e4635897218d231cc4b90c71002e0058c54858b076416241b7897606da0d8c4bb036106ce25d81b2836b12ec0da4637897218da31dc4b90c75131623b84c494c317cc530460b83aa182a053c1d7014d2ae629c824a837312ec0dc4ab1833a12541ea4aaf86ee101c1d64aab87660f224a0c645158d021e01e8086926b17dc63848b78c3e1c223b4cded0d451d8625d8dc0898b12d420584c48e0b17b430846a197c61c12347c70f0d1a05ac21c8147072e28241fd8e308a831704125453f81a2034c012442f9ba605a208fc92505221504217811f0a7e11cc23c847d159114fe29f861f023e38542f684b90c6a161418e842f0a820a444928d9d0d420a8c1aa86f90ec61d8434784c307d21a5e2e986090c5e14e42bd85b68d1f2494148811f0a7e15046ce861f1c2a0c7421786a1054612e434783550dea1ddc34b85ed12761b5c56a86cd8ba21832347cd9d126a2acc55884c306aa1bdc3b8868f116d1a8656e8aaf1569047e21785410522249472d8941023e1a84366864d15be11dc2378ace8d9b193449f46a195ba11dc23786a0823f0a4449286cd054610bc2a0853f0972193449f8adf098e130c3b481c30822046c08f855d159a368c0348c608ed310bc56f81bf056a1da2508c4b3028e067a3b4c42f15be249414885411cb606fc62d88be8daf12ac09989988d9b2494148853f0a8210bc4a08e5b09722b7449e84c709861b5c15a8c5b117910be2a0853f052224943bc842f08e611f46c586cd0606194449e46cd8ca21a8649e8ad70ed22b2a217c61f0ef2385418e84a91b3a362c70783550dea1ddc34b8999025e10bc328893d02662b5a2a0c2910a82120423d87791c422b7a2a0c53f0dd614fc30f84b9052224943bc8a11030e150418282f915c62b7c55482a3098e17e40de81c1098618dc31a8e35117e0fa418e858509662ae454f81a10d421a9c3bd87630cf21b3407f8209050515061488a11030e14fc3bc84b9124a15041518aab098e06f40e08e3509660c8c1aa86f30ef61a840d0864d157322fc0618a9e9557193456f4541852214fc3bc84b915c62b7426381c1056a360c2a04a118522250655b864d15691de63278e448a7f0a44492853f1bbe2504239847908fa) (q (ReplayFast.packedGroup 6 0x26c05f43e386ee0f8a6e5cd791b83188c3174dbb830606526d2c45702f1368e28a83709b3b03140d04d8b86e214441e44d8380ba0802560c74d0a85056e5608ac31b06056a6c4ca65097d360e5608ac30c8a2b1c37580789aff01fc0bb4d7d8b0a161c5638d758c3e17b431a4c7180fe05f222ac44308aa05ea636c55109dd316e22b817c957f1c7439f4aad88720f5249bc33503122b6a3bdc495033913066e4831d034206245564291863a18da09cc05b046901e6148813900f222e456184c107f6131455d44c1852204e418681390522365c5628c6d158624dc03c88b9134a2afc2608abb00ca14ec2648403157a0dd41cb870f0e2a152c333877a898304e4262829195822b0c0ad8291157e24dc4d2807911722b0456183fd15621cf423385d108562aec0328c5a8733052c1808de886cf0d140d9429195822b0c0ad89371582119c4d28133095201e445c8ac307fa2ac439d854b1cba0d7c21385c10e7a37543888399126e0a443bb836700c22a8c0a5816a87332aec03283990a721302636c139126e119c2368ac11b2e2b1262dc7111baa17f23fdc33d14211fde0a380c502d61fd66ea875e8e930dd406287490ebd1dce62d84268e931c441cb439987320e5c2118ddc8d9b11ac2e0843306be0e643a483948b7310e40b745418bf20d1431e44c1926e118c3928541084d04e609c877309822b0c1f48079117224dc205840315762af4032846b06ea1b34562853b072e1c3c38a854b0cce26943bd8abf0bba28041de862f0c3e16e23bdc13309561fd40b446cd82721dcc26087f70ff61dec55f85d114020ef41b6862f0c4617bc366477b926e1dcc4d28e090272102c55d8403157a0dd4257846b00f222e403284150ef617842f88aa3029625023bdc773134a12ac49b8e090272102c55d807911720194260877b1585318602c80888ef711ac30686110b8214e43bd842698ab1c743534c07878a01241b8468f878a026c02480be827324dc3b9827b158a11b403c88b9158626945f184c3157e11dc25581331576019429d81390d1d2abe63589989527069c1f245f5808a02fa161c5f5058616fa21ec43d1b3e0e5a4a0ca6702d51dee2a5868e8ebf1a9438d875e8ee701e40e44749887218140b745fd88e638142e8812f140205ac1af84390729056e3258ac481a3052c180816e80f3034403c83e9099201e41f480d104f62b1462a893708da03440df8a09028e269403c83e90bfa04cc0ad816a8dcf051c0c1819c81a3034471e462b8c561292068cac100f20a4456183f707e22aec55e808308fa1554557407981a2103c03c45b98c7e2b1a186c46f1bcd048e1ba8dfc81a32b0470e8ac101a224dc03c8ac502461cec4d284a9027331ac6384123959e129c55f84730ba2280456183bd0c8a2a4c31740d1958a24dc0978e07134901e609184c90b720c3455f89371582119c63081230522332c03c8ac506022a8c4d28ab10e721cf46d48dd501a228240a3874900c205aa068c13f0fee1fec06840798b72048c665830d157e24dc560846705221fdc3fd89a515621cf46ea86e7189e05ac03c8143028e28243b081388dcf24dc560812318c20c3455f85b9134a2ac439e87110e7236a423384ad052201840b18749141211cc2ec87731576301c500835f0dce1ca41c985e10ee314e430746e792822aea2dccac11c3a04bc1868abf1c0a2b12186cac1126e119c636830d18c2129c25f873b0a961fd2186cac1158a0c3463684a7126e119c0918291189e12fc041873b0e7a2aec2a587111baa109c0b585c108721dea186cac518da2b042538415126e119c2568c6102460a440308163097e332c39c873b0a96109c72e835f0a021dc455d83830e5216e418682e30592348a186c2910406171418682190dcd1d260c18749033a02ac06081209a9b0ecc1f14c738b160f62636c93702662692633c49507a931860918d288e97177450041238246103c63047338cbe1cca091c9a5126e048c562846d18ce31b40df8a090306051c639830115461d2c50886a51baa05ac0978133157e32de2378df698e731b44d28c6702462b140df8a09126e051c236815b02dd31b64d28937158212a4558873b18d631b4638c999155931b649b8123158a2b044d28ab10e7a1c440e28c6708da04bc0998abf0bba297c219847106be2aec4a0839498cf26940918ac518c206fc5048c550bfb24dc0a38183096611b420a84ab0266056c6f4830115460edc55d874b14221a8c355854b1cba109c1c185fd0e5d1d2e18e8e471bf22b1a1dbc4770985056e0c1868b1b520eda068ce1702b20d142fc815b0e96034409c4c61824638f262dc72302d531565f18abe82b707dc0ad4be388de130a3fac603084d1dd618e8df8881b187c31a41238eea31542068123134a24dc2338ab10e7a1c446ea8e510fe92ac62548ace8eeb048c2398ab1134a048c5f1840d126e119c567873d0e2237543ba87f58fea05aa3bace5102451dce04185550eea0eb2206c773081a31562078ac09527187c56347f5852224dc21c814b154617641b38a93157510364d281230ee624dc23384a9159e1cf43888473081a101455d8abd06ea1fd2549c4730be21764500860f06be14e41c94773934a048c5f18061052224dc3b98abb08d62a4a5f1c47309522ac2549c12308e62a4c558c4c315812a4e03082910246) (ReplayFast.packedGroup 6 0x1562637c22b03cd20362c58587101931b66198d5904b63542619c24d04aa3592421c5f9108530be19e8d9c894f0d641ad808108fe0e9a178c4a71b0e2b0a0b6c4ef06b20054011801f00362fcc17886510c8a212c4268e6b1b921bac41f831d0f46117425387c1028204cc61787d9068a20441628809048e0804412814b030e065403c8699047a375466a8cd305c205b2617c4a7185704cc3ae4c29904230362408e4c980b08b46134bf5830e1d52532c48108320d6c2f8884382a61162227ca65033d0bc627782f1089d20561ac8e6a8ffb056417b42f197e621cc42180230c8e21dc6e486eb038a0d1416282f0889f13bc5f988731086191c43b844f05e320a46e4831d06b239ac42f8843002a008c3e487fd053a0bc440a86eb0f560bec405c6ff0dad0bc62e98dc9068a39341258447090211f417881410ab6088c74b444f86b239ac42f80150046007c00d8829058a0b243e487fd089e31bc40587ab047a04cc6604bf38c961934421453f86ba1064011801f1cc510a6183853e862f10a41b84315862e125c18a4be18a9a31b23aac4630ea915be294856f09dd2a8e23c85ed1545287623d84c69177287454b80c31175287606580c5116915e60758e8c88a314bc10f850d03ce003c0fe420d8af213ba0e6c1cd0419021e0888086889f075c12384e900490d461a88a1d17e6057c22782d305ae39f46158c0d1d16114461480e5180a043c0828be117ea00b473a4c298a0a140c27f8c2f078630ca5f9ca1d096a12ec0e28bf2813f027c12144519d361142613c50d1807011c0f34451981a30a41098e7917c1113e25a845109761104741817886a30d442278bf39cfa3012227c4b509762fcc227810d038d113e1a8844f1cfa2fd25f9c35117e639f46144bf39cfa309a1a8c44f18060d4425a84bb038e04341a78bf29d3b043406f4e958b7a0b02740c2190d6d113e2278e9c9ceb39d40f2444f9cfa113a73dc18914212fb6286822f0082079a5f5c2291d29113e2278bed069e2faa227c44f06a230a4613c35318550d461a8834f184d39d60298c2d9d4a1ad2227ce81096a114425d844101ca04647508033185a39d42278451059239ea616cea1096a12ec6158be10426014c7518c2d0a0607940e286b502be3a96336806a9d4712d422884bb08820b5c73a4ea1889e12d422884bb088207140bd82d30592303473dc2f31cf53a7e11882b49d3b39f46028c03869e300a74dcc2b041e3032741c1c7021e05ea73dc4b909763a0c74d8e7f1cf6290274dce83097212ec5108b351d330cf458f4e9785da0b6a74ac52f00b607fa73cce7918093a4e3888e589cef14cc0fd4a1d9cee287257ccafd018a230a50ec4b90976287457c83311429287625c84bb06460c9450e4e9180b607f2747c0e71d1b014c035417f82fe18ca745ce8118093a262818e878b7a1712741c4bb1d063a16198832b064a287a741c4b909763a0c5938323144d3a0e25c84bb063e0ca45194e81896a12ec0e34e7f86820cdc5144e7d897212ec1a64e7b866a2d8a73cc4b5097604640e34e77897212ec197832d064228ca71ac05503e9078627c85a70a3a38d40f04e7582f60712561c45d158539ce39a86be875f14cc1d74e71890218426b7c02d1add39be23d81c114d939b61ba83eb07a939ae23985d1140139a61cf850b00860dc231ec05d0c79399e2de82bc9ccb0ef42614019801e00640a04e63831e1292730c5b10a89299622e8a649cb7100c26146398c3e360c31c45f5814217d272bc68d18d606426c3cd87032d15ce05385730e431c842524ccf84aa333a72ac1971c6e03f26c1c5730489055e0508157017d06662998d828323064424481989ca70f5c723c485097d39161458cfe9c7b0ccc682463d840217dc299863c891b12341e94d918d4e1c7435284b3018a0dd4395848d07a914fe236816c82af0114024842c82ab055429f8155036e06d40ab8d909c77026c06e4e358a8a1cd435b40d586fa03541f24155831605540d94e3182b60d8a705c0af1c1538be33687529c3f052c70f4adb8266118c0c18ada91fb12c425788fc887b12bc1ba843c9ae312ac0a58d709c5311b403280d09b9b35f40d24adb829a373456d47f786ea1fda713c1471b9a28423fbc0650fed14b60a6814b124514ae296852b08b1389625384269c43052c0b64e1f828e289270ecdd302d5385e49c8aca9c2b1a743774a6594ca2b0a709c2b714c1384623c8e4c9c1f1cb434a4e0b815a0d8c704c70b0019381e02380be9bfb0a5c07f4d7d98aa0f62563c0651595021e02d8086958b019c07f4ac3894e12fa55ec55104952aee14b80c301fd2a8e31b863b1c92184431386250a5214242774a098312154e19c81a086d7154c1b583a48ef703143bd83d6934b155430847fb818a0672260c1890ff5056e38586b680f3056c03c847b0982379a45cc5970b2a13ba260c07902b626940de8a09030612cc0e088b908f624e42618abb15860fa42018abd06ea03142608ac508d218fc563861f1bba17842fc8dfd1545130603c815b134a06f450481c1117211ec2618403157a031449c8abb06ea0fa456181831afa0f6438f86ab098206847238ac69bfb05343af819d0e561a9c246871d07a9377631a86370b0a0c746ee83d89ae7060c6b94df78306067a6eec71f0d560682556caad0339375e0a8808a9b9f)))) (q (q (ReplayFast.packedGroup 6 0x1dcc4828a9f134b11e445ac40f09851dce4828a9f08f21dcc0a58e4d15211dce4828a9f04f622d44828a9f134a2a54032846b07d201e423c8403152e1dc454c87730e2a199c53182fb1dee2a423b9ca9906ea0e541af8e6a8ee30dd4257846b082a04cc255877302d6170434586910e52367c2f087711cb1269603c8479153a191c55085ed134a047a74ec4150dae36e634f872e920b01e43268a9c92072a746f38479153e2406326807891ff15d46c1863491d3044c08381b091a314a42b5816c918b06b474e488d861e36e478b478f805613d41c7842306ca3b742a3478d86ea11b421e872f0c0e199c53146978d2e23a23b4c3391d421da437cc1871d151a5e34b88ff0ca2240234bc6970df22414480864d1206365c37581c28d2f240434b864d12051a5e34b89050df3191c48046978f1e1e3434b834515451a5e46885ed08f2187c6e4840d1bd609ec18e8585111a23141f482fb12020a541aa86f91c361a5a382c4790e09116620d84589e47032c55f45078bae141c12546d38b521b4a106c4190836126c24e820c8d0b14043424f218a160dc278fc38b06c51a1621180b30d0a172a5ecc6dd04321712320cbd91e221904325863f17393c7663a86d518fd3c6e00b801101153c6609381349e2f16f415f4f1589f20792785c2e11e153c4e10281e49db30cc43ae4e2185f63882208c411076d298e2358a629baf05e46eb81768dab049c21185bd026a1b542e44bd99db23c4c323865117b13c4e5ea864917b519067888ba10c822e62788c6430c9a193c5eb4ed99db22e6a787c12d031d3c362ce86349e1709a43ad8e3509a20afa784c189029a0cd40d24f0780a600a4073806e9e0b13cc28f83910b561512781c46b0872058c1cb413d88ea04f26b2c05704e207ca556cced197a108c6724a698bd20baa2bac5750489125e38b8da9155910ee30f862e87b70fec6b241a38346068421c843b092a125c1ed8a690c653c0638183629dff00a42798efd871e0d8a701c0e51dc62dfc1fd8b9882fb380c0c5817c9c4f04cc7134efb80b608940fe4edb83120c8c0d04e83972e19145c94ac5966a1914598477b8ca22f423b1c7171b523b6a150c2a1158918ee0628da90e2e3ba418e863b0b0a1dea2eac5d508e61d8a108ce830421389622e8e2482af105c0ab4d9187de36423b9c4630ee50ffe01783fe886f10dc3194ef98ba210aa77bc4730ba2378277ac8ef1de719444864ef19de21924328890e9de323c432288ec9ddf2e343288bc2961703140618b0a9ddb032c2444eeb8a66167226ac4d50b893b665d18645173d3b5676c8ed517013b661fb8ed89dd31c5c6d480c518cf068c0d0843918cd3ad60618eb49dcf160c45c4ee39dc623941fe8b809dcb054c7604ee387f20fdc4764ee1854e0a6c5534edf87fa0fcc59e4dfb80c205ea216c4b71bf50dbe1b7842c9dbb1c0c3a74edb818a1dee3bd843907b1394e0618d648aa706242a943e3876610041f14e47847a2afa1eac6a71b521c7439c8e4707a92afe0d082811c021a9a244c6350c6e161418e8e530342122424a84bf157e0f5a556c0c51559394e3538da90e3a1ce472945538186154a76ac3f71da93b661f88b7a98b7111462d4ed78b0e274a213c133084d3b561f58b8a9da700b427f81e49af724d42ab8d7b0c5d0f4e24283d2862f013418b4e859d0a2524144893c95d30ca45744ed18a320dc2767c14d0652068a741c3311d053b3626384451b8d373602281409b030fb41ba80cb1b011fe620287f89b030ce42c58dcc98e70dd4639419d828e36040ce4ecb8ed20c6a764cda91d41016602c80249d8f1a8c3538ded1c020c5413e82b703d20bd271cce39032d3b1601681e49b17362c1e34ec3890a065a03ec07d027605da62cc40f18b1135626a87649d830d341794ebf852603fa574c32d15d10f261d98405079130be0c48c2e9d7b02c40cb48899b36222414a88909d770c1c713436d86da335274cc3411d3129c618282fd14e13ae630f83470c6d13be49a84ee9d6f032c6ee4eb5852603f2759c44b0c693ac62378a5e9d5f19e407f4a6f8bf218d22abc5070aad0a8e1518295053a2a6a151cb1305122b72147c28f16260a8c537428f851e0a545434ead865a0c8c57945358a6a07fa2acc4db09c61562755c4db09c6155a295c52b0aad036604d80d89d5308ac60140d980b20362719ce3301fd3a9e1be80249d4b08e4119852f1af507de223844505ea1ee40fb4ea3818a0f52601c517180514462fc863a88831104252450f8a1e144421941f783ee009209cc13904713a8619c8e7a827304e40444e9b903220740124e97818a3772746c0c303413a2e11e831a9d0b0a5414e89309d070ca41918b2684233a141088a329cff003c00880d89cfb0d6c20c84589b4b11146d247bb82a2017a3dcc1d903aa0bd2108c323042101d63dd87b9004901ce039800100e931c60a98c709cf30c9418f89c484230c7c1928a2683c308440f04e75823a3a7a6ddc32b1cfd034623680d09ab312a46dd45158972356218bc515062d021e11280868147028c1214e6388f239221b3c15906cd078e0e581e29bfb00d43a14d9d87d636661ba83d287c3366429883e10b3935960328dfc82fb06ec0a7817d0ec201da6acc41906b612042f6845899ab11bc5004cd386b20d6c27184db08ee10441d283a70106) (ReplayFast.packedGroup 6 0xf621b0c6cf0e3d0b0e31082c283270a241aa40f98266397204bc097025e2704509894f02662d147028b51196e0eda04bcb31012e2d2c00680f9144606160df8df481f303e41968aec81f327040c18a13129e025c5a5800d01f22d4c2088b3908d63aec5a881498ba6398a07cc9c11426253c04b8b4b001a03e4511814703060cc40cf86a51baa10a44d28b5081f3025c5a5800d037e2a4204bcb31012e2d143248b530c9e30ec5a84097812e0d8434640979382025c34c8184812f284c4a78467138212a400687251c4a39741af8097167a03e46f4816b00c2052459c8377080e0e9c23e8eb4829327042548a13129e119c72e835f001a0e2c558840507661cec1e38c6b015605240c940f9896e27042548a13129e119c72e835f001a206440e81471446035c20283b307ce0f9406a83c7078a14c422480bd0176160c3118dd90949025e5988a95012e2ce43928e250b8227042548a13129e119c72e835f01f21cec1b0cc6b1382061625481950293061c59140f98c3e0f3c4e08a13129e206440e8ab107d218bc2c1858114d618d42ce8b3106f224d432783a508fa2d42056c33b0df1025e4e084a91426253c1f58ab10e7631ac04b84950329025e509894f13820fac558873b18d61ce438b83750952119c3928e5d06c238942808d9d1cda03e404b8149030a065204bc093012e02b20a4c585082a270425484ad001a0394509894f1036205c32d867502920da439985bb0b861cb45a881831aea03342c88b5286d312a425685650b1a1cb40c180cc8293119c256858f0a4203340a3872a81f3014c0a4816a801b235407c83e9001a2f8c5a58e8d07f23b7c59c83b306ee0da423883a7078e1d9c6e7400d801a2d121dbca1f16950036509894f08c6003207dc4ab084d03e659880f91426253c46a89391672019407d8b4508de396c59e83b716a20c1c2fe81690d2704bc65b45fd9426253c59c837511aa019423580f90d22367c1ca835f0aab177466a415b82b608fa21cc46b0bb23814500812f06be1a4a1dbc0fb168a03e42ec8efc81f7284c4a780f912722ce4235800d801a270425584270e4e1a7c77040f99426253c4e08b4b09522ac439d8c6b11aa2c8c0c38e71032d02b625581330325003646a8a13129e02b4006806100ca018c5398b3907d203e41db8b4a81f32ce41f48edf06ee2a6c2aa89a2801b003459840af8bda09b2006c0ad07d2284c4a7800d168a118c4e08133095617f406088d51036205c59189990e261a6434d83071baa1c9433f8b5102d6397413d8145029214045a583f91c160d4c07c40ad8bfa00345a28b310182235459189c10956061c6c6400d8bfa03042e089c11426253c46a8a071696119c00683f91be10036558873d0e8a1c446ea8681083e17044e08a13129e206c40b842b0d9a2ce4097806501f605a40b580af015a10e40a281491e0600341ca84f50e1608fa366c5c11426253c2158c3f16722d4403286cc940f17042158b391d6204bc2fe8a13129e2cc477e8a07060e2d42503c8d51426253c03280c102d21a4433f88d515da396475f45fd8b8217f45038efd1cca2d42349c69302d1399666a846f1662190c5a98e6508753bf666a8819103a09ec1b68edd877a18bc31185ef186d39661f48be2940f17f45a28b310b8223545038b5108f2284c4a784631382130c1f48edd0606092c53985390aaa2ce40328403167a39643878c6b1dc31b5c5914edd88f2130c1f489c11426253c0998939167201940b486910cfe100c59e8aed018e3afa707c4b1095610540c386d70c32383a503c5fd168a2cc4509894f138223541838b230e26019449c8b388bfb17f45a288d516963a345038b229d6b180c5a84a079382284c4a781330952119c50384be8bfb2d2c46a8e8d1382284c4a784a908ce12fc39e8dd50e2217042158b3900ca1b342fe8b508d9b1b34097816902d618147814df188562ce26e0c47b098617447358e4f049617bc28583bd1b8128560e08d9694272cc45098b53142a2d2c76e8df1166228545a581bd14463ad44e088d51646061c1f48e43168a12ac6c680c508062cf26f8ca151be22d2a76ec1c115213ad65988a1316a63ad43248b4a9d1b3a341fc8b389d8b12040be4eb588f6130a09ec5d902793a366c28ede9c970d0c0d04aaf8bc2392a509cb31155e284c5a54aaf955e2ba60de8a1c955f2abc5a58e8d15d22352746caaf169611ec74683e909853a364e08b311446060c5768e551ce302c45534e55953236ac75a4d8d93822a9c77080b11ca92ba60e08a1c955f2cc4509c6eb14250a4630f8290953b01fc0bd4a9b943e2d4254cc32d1d192a5e1aa8c69011d2a563248b529523365c3218b50943f193c5984a159662193c3248b510dd62d4a509c64f16a1281e557873a934711f41d6493189ee3bf2482c009000a0b8415f84d103e906760c180c503391c860428d8c8adb029c2b6872092070ca41918b24917715741188176866b17940a6833508d203140c481a59b2206923f9c7f31176287c1908a1291770c7c1938a14908712e442147f386462ba23f8c5031d891dce54d8773126211ec261890300f2268c0de8a07038211ec3f987f107d222ec54e864d0c8e2a7c55085ed1c9239c408f840d0b9a16545f048bb83062a5c45d8939152a2a741ba864d0c8e2a7c55085ed0c3e37723b9ca9b1346)) (q (ReplayFast.packedGroup 6 0x4ae10d851f09a2005c12f812b043e33d416a804b19f904ae00b803504a2158c12b821b0256147c12f805309a2080c27e872706c61c2c337807102ca32f416b804b19d904ae28e851f09fa0b6412f821518ee327c66d8ceb020e017471d83df19ce16ac0958f1e842b147c10f8c79042a328216cc4d119be05e410c82d51a260b3e0258d1c859b087c67a860505aa33f212fc25f1886087c620425f844a08ac66d417999be31f4652804102f1086e10184fd0b52163c2a242199882311c61a8c39042b011c36041dd80721a12074c20b150902ce3a787370b89012e30284fd005e0d8c0748706806b012c68384fd006a0dfc00b8cdd01660b4c01c8cc0809700d41bf801719ba14642bb82031a06012c6228bed0c4208846858cff19de13cc2d6851f0a8a1d3416a82c704d21d6c6878d010b7a1ac2025cd03002e337402582d51a1d012e00b8cdd009e15dc101803506fe15ec0258cef043e088c2988cff1a1614842d686050a920b4c3a98cc10cda00ac0b287388097005c66e8577040600d41bf805500963304015816500e219a40ee8173824e3c2a025c01705a6337201ac01719ba00d462281730096080c116821f1a1633bc68184f30a3e08646838519009e0dc420f821b1a1e181410a82cd1a020b842e58e3504d21d9210ac21b1a1e18146608165058e340409382148437013c28c8371083e0c5c1678cc11a0200ac0b281271e323c2c341421982e6005c66e804b045a342c10f8cef0a3e00d462280551a06080c017838f0432343c16c82cf198234040b2812700e23c2c3344219871e13cc302878f0a8e33043a782cd0e6e3a1c68040b385a60b546608d0f043602ca025c035188a005c66e85771a0e13f401782191a1614340f3804b05aa3304687821b0ed5086600b8cdd05a600d4622801719ba15dc683838f005e13f4660821918f63bfc10dc2d51a1e108c12f42198aee341c27e8c031a1e108c0598707086216342e54173806a311400b8cdd0af614c467f852102e6309c2bb8d0b1a0e0b4c1c7821b1982340c0bb8165125105ce00b8cdd05a6080c00b8cdd0af614c4290804705aa343c27d8035188a330401581731a0e3b4420f82c71a02340c09385bd02ca04d434186891e16086467785c70446150212fcd0309be07761638d0082e700ac00b8cdd05aa343c27d8d03058e059436a8d00806b005c66e857b00822fb468584f3006a14c467f85210b5a0b546878173040608846778d030a3e18142a1874d04d2359465181798206373a0b9c2d51a1e15dc68382c705a634046608d0301db00e42118be4806b005c66e8bed1a1613cc02086210456145c28c8d0f1a0e027463d82c705a600d204ec1110e59005e12d825519fe097c63d80ed188a044401e8bff0af61aa40ed8727013a000c01d803703ba1a7c66082d7059202fc3668d01077e005c00e85bd1a1205e433a86050b560bbc1bf842b073a15240a0874d02be05cc04282690eb6223435882dd0a6a33ba177c0171e360224112815f19de0856170888c82f308c41cf8f1a813b096c12a8cff04be31ec0768c45022200f42bd80bf076a027468582311e360e7c1d083c4813b15ec12a809d19820b5c36682c91a02076c39384ff042a18140f286b308623a2204ec1db0e4e09540768c4504be31ec12d8cff09fe15ec09781790d5a1ad435b826903f21cd41d18675042a02741bf82ef0ece1512177c37f04aa03b462284ff0af616ac1b18d0907361a7a04ec111007a1e0c04e8089002e02fa04ec22519de044401e80bf013a026c651805715ca0b7417082e51a02341417781b1068d1e0e088803d0e5b3c6c05f43a389fe095412d8cff04be31ec0768c4503b61c9c0bc86b503f2044401e857b04621cb41d18dd7090222ea1d1c25501da311427f81db0af60e8a396c08d07470dfc1cf83630e5905e6088803d03ca3c4c101821519de342c5f5805b010e054c04583a302f11d9e28d851f1df633ba39ec0bf076a15ec1e24629817e18a405040ed83b61c9c109857b01da1cb4016825504be31ec12d8cff09fe3b4c35a81f91e3e3424350c117056519ee727855c8cb3089c6f1412b8d4215f2076c57b04aa1cf4076812b0cf60594681412d824e3a52095c25b04aa097c63d873d01da01240168cff09fe076c0f286ad0d6610c4393812b05ae343a095c75b02be0b246808659083e050400e8125025a04ac05f8f1711d20b7416f83471a0919662de865881db095412f8c7b04b633fc27f8049005a03b40f2473d8426340a076c6b50cda1cf403580e50092373c1df8ca301da342239ec05319461b0604d86c08e7301c4039805301ca373c651472d8d3e3392393cce304aa340a366cd0f04aa34fa354cbfd04aa302234fcd3304aa341a33dcccf198119d668582551a7500d66608d011a06108c01a84df1bf918860208c6e8bfb3a043f845c38a8e38bc03845bb9ce6151a2c7cf010e9d16363028d028acb159469686071a79159630186011a5515063028d0a8a6314c412e825719fd14c6686824f1a35148663e8c8904a231ea25bc07f0f05125e062818301620a6c07e84958cf219ec24b8c6b1d8510a67158354884f1c643518c6681bb017406e436786ce128c384440786ce128c2a043e786520bec56d43b7895604cc191875c86f30c8c17e86a9126d06960a685e9068206921b4c37507de) (q (ReplayFast.packedGroup 6 0x14c2b1803919da01b40018047009619a46da824104ea013c66d404b800601ac0378165009632f466d82c91cce3382001c003005632f41648e9519c1013e023804b009e01bc674866f0b56181439a854880db02642b186dd0db21cd4362824104ea336c023804b009e33a42d58512809f089c157404b86fe0e44674850b0cb1011e10182ae8073026402981cf05960b5c6708cbd024e059401580390d86090413b827519d6336c02386db0cda1984035806d026a08741bf841f1e4233a2023c05305760b0416e84d31cee0274101866900d500e6152865b09a60b02017c017006a002c12882b319bd002e00e803504ae09440058d151906349c16a8d35180a34c4302802f1a5e045c1698cc9058e348409385bd09f600e45ec82be80730b8467b821f055900be16982511a2a095c6418c051a6216ac02382d51a6a349c30284fb199200bc0f382c709ae34842de8127007231340438cf70a3e082c0254039843a00e2017c25719060b541288d15180a34c4101822b043e313467b82c7005d002e01a825704a2005c027857705a60b5410182c7001631f46898d1d1986344409383bf1a2e023468c822f0446311c6788165005605cc02a86690d0601c409a837f083e3b42046c1270b7a13ec10185ab0c0a00e4623822119e2147c025c2e10a860afc6d8874e80731814025400b8a320b1c2bb820305aa0b4c12b8621045a087c01c800b077e30d46408c87191631d463f808d18f1002e69b8d291a4634e40058ccb19f20236170860502ca049c44640398aee087c11685190c420b1c10182d505a6158c01c8ccd1a7a34946288d2b19f6059401584fb02e601543ab866900d601c41fd857c807315dc10f85190c420b1c10182d505a613cc2d5803904be0b3467e8cf300970e442a485bd016500e62d584f30406147c0178c4b187a314c6248605023a2b02017c51f07220154782874d0ea609a43ad866d039a07d411e802f05c2331c0968d2c805f347c6628165005601c200ec04b00c200e401a8017011a1c9c674801d02ee32f412b8c7704a2337c01784fd06ae03a41658ce1024e04943808f1f0d42339a092c09d193e182c66d82091e1503a61af8aad01d20d7c5568ced197a059427e843304a2337c38384310e0209a42e585c912ca255c26882fd060a08f40f8892b044e336a00ec039002e02346748727006a012c16482d719da094466f825718ee01143608c9f00a60074017806109fa33842de8125047e0d8c20f837f0282316c33d8203044e336c170827503de1aec39b8686824b16f4332870681d300bc3a1409d839e02640298652803b00bc27e8357039e007409280bf020e045c64f8ce70132014c7048f1e811b012c01c808d05a60b5469e8d2b005e33340b2809d058e349204ec4fd0da90236025802f09fa00d412b825105a602346408c7502ca0b541638f1d19150236169802f09fa309c16a822d058e344c6618d1d1a22059436a404b807200d412b8251009602346238c35180a3142046cbed1a560b5469e82d3058e33340ff8d248097005c6208017007233a401a825119be095c63b804b074200f4088835f0e79012e1188782807313f41ab803504ae158c128801700960dfc1c783890072073c1698bf917f6337c63b8c4103ba011405f8dcf1e36327c101825f04ea015c28f81f30d761cc43148ced0b7a0b24670403980960e3c1bf803504ae094400b8039197a30f46638c75198608ac0208ea9022202340458dd7058e33446d2805b02a212046628605197e0bd410582e114e900e60258389071e0dfc1af8357006a095c12880170072027466f8c7718821c9c0ee803d025633841658ced155a10cc3028179011a022c6eb805b090203a466d417984ae31dc620803d04a2337c101825f02f2147c6d686bb0e061daa095c127188200f40e780bf1b9e024478d8c9f0406097c02b851f0cbe1af46d6411d8eb609a4101825f0a3e0b840f8823d03a10276025838f06fe00d412b825105aa047468e8c53013a322a08ec04b071e0dfc01a825704a204746258d1319020276115804101390476163803900960e241c7837f09fa00d412b812b042a30d4642822b023a02340af8f1c842b1814211804703ba07fc624822b011602346eb805b02a2371423a80e919e507fe211803909fa2f920eec111022e313a095c423007213f401a825117ca3442025c03504a2005c0258cdf05aa0b4c68e8cc30432344a025c12b006a012c10a40878222016c04381ff0116054c6f7404b84ae012c16982d518ea322c10c8c80809714e427e835f06ae073c60182d3058e0ab40888107022e05dc10d83a9009602646258d29198e347c01780531e3e049c704404b809633446298165043a24a2025c60503ba30f466285bd0095086e6548c9d194e086630281dc842b00d400b812b04ae31dc10a8c9f043203940888c41005e014c498870b0cde01bc10e8ce2843304ac1584215820e0ac20bccdcf193d04ae27e803504ae005c101812b004e00bc01c817904be147c10a8c77188232f408887271b9e327c6d686bf0e6a151c30282d719d908560bc825f0a3e080c27e825704a208ac16a8c4b0432314c6d686050b7505e610184fd04ae094466f8c4705aa08840bc8d1d19e2344c302851f0b7636b2095c03504a2005c10d84d10a3e04ac66f8cf104420b5468982cf188d) (ReplayFast.packedGroup 6 0x1f5416682ac85872184323886704d717b4161826a85df11e413384bd0286052c13580970bda191c15642d99272213a0cec19d05b20bbc25a853f0c3e0b441db87d485df13a427584ed09c6136c0b683591cd621841db87cc85b306743f6861f097214fa0cec6470fca191c16c82b10f9a067443042d98c921f240ce82ce85a30d647358866859f0d6416742ad90ee20840ac82ac859f39ac42f4075802a008c00f801b00ea0d146e442cd85f60572161cdc90356365a158c3590bb23352156c5f104d50a9641d84e909d613b427184db10a619340b6864710aa12d442b84791b2e187c2f68dc91cfa06ac29f42778c3e14fa13ac3590aa909ae25a84791cf9099e2f8825f8976056473e425389d613b426d84e909c605b2124c56109fe15fc1248d6e849b093412c82531aa5093664b824d192509566468c9104aa326a12bc32316ed00d60a380348483053c25b422f8c3e35ea10ac5cf058503ee07d80f90a0213520fdc1330435033e2ec8eb0801701e406785fb0016377a067c1fb019e085208fcdb70c65033e08f80cf08f201e432389a91b2e09ec6f581bf07d224f445e89391cb62b2c568837500ca08bc55382fb02961dc421c8ad6845f384406741fb842a047c11781fb141908fe06281a4845f047c0fd822f023e12c40678479127a051c49c8e5b09862b2c56883e9081e11ac1ba88bd00ca03143a4875f0a7218442f082319b221cac24887fa845f047c0678479045e01e432387ff100222f44d48dc11272396c0c18ad715962b4422f80c5034a3034553422f942a033a10dc46b1bb508560058ae715c607ee3238078833b12ac0998ed8819b0d14288406d818a0fbc1ba81470fea298a005c00b00f1011e6ab8d6304ce09ac6a78199197100d623580650e9100362f281fb1d9d002e318811f006a26a4318811f006a187c067800d1cde002c38481bf154e0c34036400b8c62047c01a80cf001a39bc49e8047060e28340058ad7081e2f8a005c93d00161dd4066400d8c62047c0238035019e085449e8307001a28340e1830d1d9a2b5c18e80cc801b18c408f8035033a2b4410a861f019e1c240068e5b08de01b20cec631023e011c01a8215127a11b418388bd0c3e033c257819d0e1200342f2814b12722b2c03283ef14c61e3434684150922120c6358ad71c7e32da0cec93d117a033c50681c3033a131456342158c62047c01a88bd008e187c0678deb08f62834261818307d208545688e1708d2086a10ac215019d086e1ba80c51bba17842fc809703f62b220ffc46f03fd08662558dfe842b11ec72d41fb829a3642023c03515c500e60638046806b187c067864d135600d45078deb0e1224fc55482fb03f611bc01c8ad883f719340678035141e37ac49f861f0e122aa417d89ab096a12f426381bf117e0a9c0fd8ad9082e1dcc15983271abe06b40d48caf094a031c1d98ad283f7033c6f5893f0c3e1c2455482fb007100d632689ab019e07ec0ff8ad9006a0c741948df9155107fe26185dd025a0ef45004035819e19340fd84c307d2131c30f80351bf22aa41f3893f038207fc45f4035819e19340fd84c307d2131c0cd861f097a026449f81c1117e0a9c0ff8aa90bf21dcc15980c3006a210c72d80df17e107fe0c180cf1592053449c8e5b159a2b4c22f8d9106ea03142f08ddc83f7033c222846f08f6371c56c893f063a026208fc0cf029226b421a81fb019e11e408f8803100a15442a686230ba6183431785eb1af107ee0a480ce83e715ac2ce41dd85f635c20e8c1830ea9073e2858dca839b35e4317419f8306356462f819e82d7157c319413582a60b4417a412b9ba205aa067c0cf00f204ac7068ae0825701e46de80cf80f204d4095864f0ca22b8c2f68dc9039a28341a28aa7156a073c727893d02960bec0ae80ce839f194432785d315c5073609586510c9e2b8c2e9812b026a193c3288ae30bda393c49e8ab5076e033a0a8c4a90306362419f4135826a04ac3bc8078826b04ac2f685d30eda2b5c3288078825704d456f85ed025604d456f861f02a21c24552807915661bac49d89a702f30bec0a5815d8dae37446f44151941605442f68dc90dd6174c18e893b134e1db404c8ad482a32b7c09ac90115b904b62ee843a825730dc56a41258036008c0ae8e7c823b052c17d81078852298a074c35518d235da067c9a70ca226a2066c18308c6389a059c1fb1cee17dc206409d818a1d8c7574099895630aa046c0650ee1021e6e88e2080db2b8c49e8ab515ae26a41cc8dd10dad011e0328e3314c500e60a58de90d1a31ac36b8ab6806b0dcc1f483450c3e103455b8a0f07ba062475b8ad2805f0d546df8ac2803b0fb46cc401787d62b0a005c93d154e0f9c4d44003802e00d412b800b18ee007467280490e4e094466f8563077e339c01780e50222041c6208c9f000608f4023803919d213cc2d583910afa1d643a8804b8c0e152201cc3bf19ce011c0888c41020e327c029809901ca2fec5fc83bb017600e43378677019e03341e783d1033633ac294806c807302640298bfb17f2158c01c8ceb0a52012c3358673019e03341e7819b00db013c7878cbd02ca00ac035404f894a187c2cc404b8ac60c4c04c8053039e012c2d7857c8097133427d8ced05960b5c6708cbd024e00ac32b40398de20c4c2d083d10b26132c2be40038132))))) (q (q (q (ReplayFast.packedGroup 6 0x30b4789439f89ae13642cd43598c9628f21a5c143038d04360d6810d0386071c23d8e5b11890d0646f88db0ca2193446e827b11c10cfe079806e86270c4c14982a716250c4e4638295120d0c1645c8d74802f0a7c00b40dd813604241ef80dc83c700ec0f142a580523a3a0b6c46b02d903e623180f8850f17e447f40d98206036213bc3311d3109ae0b2807083c7141471881e2836b028c0da818d0485067632880968303032c19681a082db0fbc3fb41438992130c23d81c281c71114206401f882a299c1cc4017816203f200ac01f0336005400b882502da20a425a864304ee20ca00fc015002e007c0b6814310520604071883283031ef43cf84bb06ba106413a861f0e12209c252880f095604cc0c08dd30731050e00f816d002e20a423d81bd098e005c419801501c7190c41240238bca052c394401f8fb2005432687e4802b09ac00a87d90fca050c0ce401586260a1c18284b5002a2994135801b84f6103c0e18d96802b0054011801f0036038c74d81430c8e20820a1c143050d08060c181a081c7005c403801b09c6080400f826b01c60ca415284eb0046032c1628347196632ac1708cb482ff0d042f4817f1ae509ae0b6826b002e20a2135c017105e0a1c189801704d6191c4194313802e2092182c16d073902060408d8e85df04bc6fd42d9818e0f6a0b6c017097a13a427584ed09c6136c0b6882e8563032c72542ad82663882143c0171061097e2548dfe810b11fc1ac835b074a0e9c0428558849b07ac1438d4a834b193404b407b8376053c03d401785620ab40d2801705de094c189841906b611dc326824d04be1ebc42182d884bf0edc32187e5110617e412f424d812e190c441824d0f5e052c18243138c9a1f32177c2b1034a0bbc326886085df0ab423882d186b21d2a158c1a5002e094c00b81a505620bbc3d942b1855a11dc00b81a505622194231887f0fa21b5c09983b70d321fa46ea8e21103e097c2fc82d085630ac413a887285df0934442864710fd0ac625e8252855b0ab400b81a504a7094c43f864f10dd0ab600b81a505620934156864d096a0d643e887b30c3e14fc384881f05f6052c0ae855510c90ab6755884f10fe09343e6818708d2005401187af060e09d44308141095604cc2128713055a0e2c1c78793081e3362158c017034a0ac443f82d98c86220a158c1a5002e0ac4168c64711090ac632681a4855b0c1c032842e849f0c8474541a5834a211a123c1bf18b106961278017054a13a400f84e3034a0dfc7558809048e16742c58d5d04cf08f403c41fb831236020d2c017109606940fd8788849f06943c48017109614ec0fdc83719a62fca0d2c01710960a9400a801b01ca211c1fa81a5097207ec12687a308da187c29f8709102217940a589391d5620dc04480650a762f9c21e424d8972187c6f5853e83f7211c00b8bf3109506964238017109618fc426418f830e12a455880b11b0d0496062861907ea0492046c37507d60f52027c24d1a8e350c1278c8e802f005c027808c826b04d40bd41438c3e17b427484e31e19023627484eb09da138c26d816d108d013e00b82a5009e023450a8788811b023417787d8811b12d4532881103360314784827b0a7e0fa430a861f109a0494423404f854a005c02784790fb21e8c13382b10f82204441f808d0f1206fc536408d8296211c1fa847904f6102c046883680eb06fc6cb404f833611e425a82a5095e0d64735827b009e103c49c87870f161a5c0a3846b06ea105429f861f0f2e13043528aaf0e55013e15281891272013c0a387fb0d4a37540a182d900ea086c09987cc828709ec1f484b50312051c3fd86a51baa03140cd853f0c2a187c09287d505a207ec42841258d561e14353871d0b0e0cf421b83d8809f24e4062827b07d2066c25a87af0f4a0dd429f861f0f6e161c6be8c2e802f005c0a18479009e0494726879c824b013c0a184b50626299429f861f1042036e3238096809f0a9400b8313055a050c09282dd096a062450a853f0c3e0d2c027833f018a01d444182d908be0692027c4b50a7e187c00d801f01b6008c0c78323054a0d7420c84e30c8e013c3cb80c5101a32ea092c2dd08f212d409285ed0f6e191c3d7414382860e7627484eb09da138c26d816d10dd0c4e0a1801706261ebc177886e867f39bc3c943138286005c18987ab0c8e09ac3db431389d213ac27684e309b60bbc0b6424183760902177c1bd1b2d0ab60a187dd096a1f9429f861f033b191c3f64143833a0ab40a1848108320d6c32482ef0fd9050e0ce82ad064606243248651067e050c18982d08287113c0a1814d0a2a30a219fc2a507d20fac1f9884f094e1e4a189c35b08321204177c843058717b475c42ad802e06743cc82a506b20ab473586490f4e1edc22e85ed0c3e3bb43cd42ad854a0fc43d7419d8c9219444418651002e1ebc0a78514802f13ac27684db09d2138c0ce82ad02da21bc0ce82ad002e052c27584ed09b613a4271816d0c92220c45b8096802f005c27584ed09b613a4271819d055a05b403ac3591cd6218200bc4eb09da136c27484e3054a0674156816d05860b74133847d00ea1b5c635873b10de005c42740758f92192403a87d4858713ac27684db09d2138c0ce82ad02da0c12156c47904ce0ac417782c3055a0c163e682cd012d0ab625e864704d6) (ReplayFast.packedGroup 6 0xbcc16f8b2515de0c845994019882e107478382a5071e057c60c804d028100260038bdf04262fa401980050002303c20b852f044e182c5f7805301260024152815f02ca2fdc00c81fc8013072c334866b0d5e07943f884cd1846194c16582d71826049c5fb4007800a00046078bfd0232089415a400597fa30441078001181e0014003805b007e00f40878bf7006e002412d8c1f07820f0c60d8c190a0a079435a81f906c60dfc1c4808b04523072004c03f17ee00dc0008c0f03aa0164107841703be1adc35787350da200240138c1d1cd2078c60c402797de083c0138c1b01de16d41a982aa804f0f0460f85ad0095002601f8bf7006e083c0ef86b30dca0004607805b007a043c1bf808b011208a40af80d8800f0014608820f03b62f7c0138007183a08e4004838f072230641df8c1a801300b410781df0d6a19b40008c0f03c2002461083af17dd009e016825b183e0f0c1e08c19183614141c58e3103c9001e5ef802d041e000460781d5083210740ef86b503f219b4003800917de017404d8025008a2fdc01d8165004d00ee20c841d03aa017404d8025008a2fdc29783c1183e13fc1df80dd183208341b285090846308a004c05301d601ba003cbdf005a083c0ef86b50cda0004607841706fe001c5fb83a3008a057c7908c190716306c1e08c1f0012308406e857917dd001e5ef802d041e077c35a866d0002303c226843f025e05940bd803b18320e2c60d800701d62fbc06e8c210782307c004c5a30491001e1c58c1b022a221a002cc11041e0004607841717d200cc12c81df0d5a1ad43ad86710cda01440388bdf01e2001c1bf800918323c84026800517ed00260008c0f0a5e00cc0ef86b50cda07e433886b308621ab43ad8505001200160b2806b000a02d2004c37f17ba104c5fb80b905ae0b246118c130b7a00242e38dfd0bf6155c60f400987060e3421080b5000a002404a806b1e2e06540b182e31b71001e0788f0700e601bc5f78165000e2fdc16b82c91846304c78b82dd0d7101c66088be904b208a4492405197d200cc608820f04b2077c35986e5183a01c460e8c11041e076c20b841d0892112c21f815f00a22f7c11c816517ee0b5c0a08c230c1e01343028c1907560e3c53f405182be2fa40008c0f03aa127c24d8419082e107402d80510122306402180250152042c6308697073603d460d409189f22fa4019820f04b2056c0ef4051807e2fdc0b0816709f200cc107825903be1abc36886b70e6a1ad433886ad0eb600046078bdd082604cc098805117de042c04880431832108c61182cb1826039c61085a70a3a07842a1838106020c1c2ff80b705760afc1548663012a186c13986ef0635039e225844d03320bcc0d68e7e812300cc107825903be1ad43388001181e016c0ea8419083a009404880b681b33074038c60706a60c4201dc41700923c841df837f004f306c07b8072800300041028417004e1ad4336803b0a0a13fc28184f91832307c6118c1d078639a45f48bdf00660154073806f00d60dfc0b2831717ed00ee01d82e11826106c16e82c4807703cc5f4802700e2306401d86b50cda1ab43ad8269000208140f481db020603645ef80551c6a07bc2928c2102122fbc1388c110566039408b811082132f7c60c810902ea0acc6084175850a08cc0d981751be506ce5ef8c19089210fc60d83a7071603dc459410981ca0424088c06f0716306a06cc111182203640f881ef09a2001c02b82bf17de304c0ec805881b309c45f780d902eb06b45fe411182223a7a081c1e90896113460e851f15ca38d402b8bdf17de016408187b90fde0acc11a40f381e6072c1028001004e1ad435682690eb601c460c803b17fa0d5c0fc803f17ee05d4165876b184505d60f4844b089a0bd46098905024e197c02b84cf17dd00fe20b841d007e05d2079c0270d6610c40008bdf00aa039c1038bf705ae0b246118c130b7a1a1a038c6b50cda01c45f481f50d6e1cd4102841701e606cc5ef8e69073630746d183bd0a3e308c3698c1e836700cc0008205082e107402a80e7040e01ac5fb815f0281039e07381b283eb00041028043009a2f7c5fb805502ca081c15281b381e22fbc5fe810d182103ce0388be90066081460d81b3008601345ef8bf700aa03cc10341b398362fa435b87350d6a19b424d84170366307428f8e6106fe362a0d9c4171cd23c845ef837f00aa0cfa038c6b70e6a1ad43368205082e01241df8c1b036630747348f2117be0dfc016805500e209ac0af83a317ed06ce20b83c3183e012428f85ab0a8a150c1bf86051b46308a013c1b3004d000600081b389fe140c60f862d1845000600086bb0d5e009e7898027005a00dc5ef8bf7074a2ff2000cc1705ca081420b81b30eb61ab40008ae503ea30742658f13007600b460c8e6917bd00061028417000201547898f1517be141460e8e69183106ce19d8c1705ca112c22681e905ee081426883a918260afc15e800703de09bc13c8321067230445f7849f089a28846d981b28753112c22681e905ee106c162c41d05890cee60b82e5089611340f482f7040a106c20e81f103ea001c19d82c518250cee60b82e5089611340f482f7093a0aec19d83210c6e2cd202cc03d0832107404d8058874b105c20e817582ea05021d1c417083a37321d0c43f0881081e103802d02ca)) (q (ReplayFast.packedGroup 6 0x5540fb802505da034c02f40df830e065a038c07100d2045c23d8a1d037a070451c869715fe030c14b84c30816396c5be822f01be14ec1598cb080e318fc5cb406980e204840928bcf00d2190c5e88bcf0c3e1c2404b8979060e2da418f8b0f030a1a5c14983550dee3754714811280d301c40928979179e0c1c0908a4d0306051c3218bd102b6025c2f28ac906521a946d48dd50dc21bcc29b82eb00c207a40138ba7045e01a45418237050a0d52013c0270989056e5e7864317a20c1c6fc8b69063a2c3c0478da90de604c60c9800a824b01c40b08131024201c40a582fb024a05945888295064e0d5437b8dd5030a1a5c531815a82cb0494098807105f6293c0c18ac9065236a43798b1102c70a541aa413180e204c40b0c64d12f504c60908071024a2d1c5b58131149e22dc0afc64717a504c64328863028e191c5e9861f14de2c4410a813111722eec0fd815b92722ea2098c61f024f176c2c1862e824b1934038412180e204845e781238c9e2f22090c071015302a43268bca80e32e545c9863f172e045c0388965127208bc5ca893916fa14ec30f84b5165a11b45ad81210d2e38a403283fb0d161a446d48d9f126e04441cb8a39170e0dcc20183b31b26132461881a7094904862078df5098606fc2228eb88233161402a4117972a2e4c3258b9080e32e4c5ca8965015218fc5c88b970c3e37e445b8a6f063a2bfc5ad8a39021e01c40a3858508222df40fd8b870812130c2218d9300f203041468e4681c7038c5a1411587c60ddc1b588b8822724e45d3407192ca1a5c0cd81c3098a2df40388afe822311b40328122821f060c0c38a2a821b385437c410b847a3b1a084c125185d040e062837507de377207bc3fb06ea0da438d871f0e221a041cb85b301fd03d60c880f39c6e040200cc0191d1500ee01d80b70dd602a2078c1c71b4903760058083014708f4001409b830e3af201dc03b016e02a425c85f90c3e1c2429f82150ba618bc1258e190b0624d43dc8dca8077028c04d80a901ba02dc0718dc900760d1a06ec0dd15fd00ee05b861f0ba618bc00586130b02160c2bd8dc9063a35d42c285ed095208f400080f1051a03cc270803b0b3a0adc1d9842d062a092c72481af0dda14e42218e1b07ca0fa42db40f38ca220f42e98d75097a234412540f1847a061c5c980eb05121bcc37a86e918d61b1c18a819501df098c15b8d9481db076c16d40eb85f6064a073c3330df1038e0ce8b2c81b3032c63940a981b202a206ec651161d03663278651179d02de05b86491d0502ee0a3832d1bed02e605d8e5e816f1dec5cb40b581620642054cb930c962e52051cb690ca22d6a04dc9790ca2259204ac29f01623252038c3fb0186394c6d586e680b301c402c40918166093202cc0591a89022e2408dc30c19000e0018d0c8113000c6818d0d0c0618b468740838486028c05281b080e70cf404c407198da35041288d4880df0624765893680d717f4744405d814e1974121405b882e129202ccc331aa101560718de680a7101c1d781b6806f140c01b87328087128405e840501ae0f1c021812080a3020c3bb404d8186031c02686eb149101363268a46809738e41aa40458dfe3af2020c903144a0c7c518403f8b060f2a01ec46b0e2237542dc8394807717342df403380562c04589864d162900b64a28651129100ae0158b030c9e2c62015c64b0ca22c12007cdcf001e38ea014c18718c6154a013c4110385006637486f28013100c1d98c071555001e2408de0800b127475940018002302c0038bed183a001460c84f70002302c16a8c2305a60b1c60a8bf701da304a002cc1d0002302c0038041000a30440e984170896113421f8c570a320e6c60d801900b2079c16a8bef058e08840418c230c1e03bc0044019882e00046058c57000e0e6c60d8519183a01040028c110896113421f8be901ea079c16a82c70442020c611860f0013305460982f5181e181417088d6800f30540048c1d17be000460582d317ee059421f844d02f6001460884170892112c16a8c230c1e18144bd8423183224fc62b8007075a2fa41de825d183d00265ef800118160b4c5fb8165087e11340bd80051822085c20b800917d20064111892b05aa308c21185771831006660780550052001460880f1042e05940358669000a304410b800118160b1c0b98c12801300046058bdf000a304410b844b089a10fc61382d304460b1c5fb817b181e0bd4609802b02ca05cc02a82e10cd21b8c499806b05360c2a003c449087e0eac1df83ac800b000460582d50002302c61182d3182a00145ef8bf7005600046058417089a10fc0b2817b000e080c10f822d181e307402a851f09ea18143c78c1918ae0dfc2e14007800a2f7c0b280011816105c2bb8c19084624ac104821d181e114460e40058002302c1698bf7182a0004605822b082e112c21f862117da15dc26b8517183a3064611860f08461814542820b1d22303a000cc1517fa00140008113056500060028001181e112c226843f17d200cc0038bdf0426002460e8f150d661ad4372866d00322fdc0bd8165054a2fbc5fe810d182e009c1658c230c1e1814188830f064e252a013cc17093a112c2268c1305e60b7c31e895312860cbc4a64019983a2f7c225843f05ae0b24611860f0c0a00645f78bfd1826112c226810d182e) (q (ReplayFast.packedGroup 6 0x24e472d88f5033a23ea0b0c323030e11ec2618e5b07d22c2c0d086a30d4e31ac33f899905de03fa078ce6f11c1017e02f80e5005617e4016861f028218d438482b3004e071c069803280bf00b402f8ef31211037658a8bc1047a0a24791405f805a00740158053042a187c0a985f90f7212e429f840d0c6e049c2c2831d001622e401982890332060c0a0823d157e032c7778bc080a7054c2fc87b9068a05840dd81b700a6035c00a805e80570074016802b08f628740de81c101ba289446b84c307d2396c59f849700150376016802b003a28740de847b01ba03c426183e91cb629645e1849715c503c600e8a1d038200b448640dd8056007450e81bd005a11ec25580dd09860fa472d800b01e205760c18d7718be3af2078ca311492026c34d867f002e031c50d40dd8056007450e81bd005a070423d88af11c2053449c8e5b11ea23ec0fd88ca808304bc035402b805a0594016801d0056002c06e865114b201042558d7718ca36a409786f30c3e03b41a38637151a01ac07840ed853203b206ec02b005a002c00e84ab169a29540c18d7718ca1a8c6d4812f18d61bcc75e89090c3e2c541a3853d0c6e2a24035c44508ae2a72015c01d005a12ac00580dd024a01ac013815d030e194425581651dea00ac058809b008a08f4178869507e60fe436586e917862ec418a8d8505c2030413e415d805a19445ba406b8ca200740168b75001600ac144806a81bb002c5a68b15064e0a245b88187047a01ac48480b10136011434a869b0d961ba4364831504ca0b8413f859f17a901ae005823d029e06ec04180dd19fe18b41578d0f040601fc6bf8c4505a60b2466e806b1a0104960b18b25064e2bda013c02705260a6c54f402791960a2445f401d805a00740ae85f9024a059c4918215004e25c44c2840d0c3e252c4ae81870f621ecc0ce8975035f22e42cb85db03990676065837507da377200ec15d0bf2049401684b902ce187c10a8df9081a14fc013831d0b0a02640ce8a590fce28c450d8a450d2a061c37487170eaa17043178d790016165c7458a49092600720cec13309561b5c0ca81831461059e45b815d805a05744a88125130a25740b389230a5a009c4b883471296371c76681fb088a070c4ba84090985059e016815d12ba252c01684ab024a26140c288930c3e24e44b8816712ea0ecc2018e5b074213242218a9282cf162c06383690e3231ac04d893e81b30fb406c415d82ba00b470f80410132059a0aec12502ba0614159415d824a00b40ba861f02ba2c9457781870dae0a543aa869b0b821b2431786130af62aa411e8cff04ca06fc05888d682bb04cc231814b05f638840ae8dd515ee1bdc14a8e2282eb025c0bc8b7482cf28941668a30824b05d4016812502ce0c7404c819882cf37e40b3419994aa194452c4175916e059e016816682e712ac6f4872301f1059e0a0816502f204920b2c19d1699058e190831f15dd05862fc83450ff905065ba865116e104964c081238ca22612046c18302050086065808d0301004e0ec80130042074c0a082da81db0be41aa40cd8526286203ec31f064e2bd2016c6eb0292033403e8123039235d4016865112b62224076412392fe223c1538d75128e25640e480ed8566034e0058d83047a33fa066c07d01da194406683b701320cb457a40cd80fa03b406680d30ca228bc50c861f1aea0c8409240ed819a034c07683b701320cb457940ed8c3e048c6ba40d385860336099846303920d9c06680d3012d033609984630ca20c4c6e4831d019a1b5c0c3869918d61d543888dd50dea1704710835511a63924125847d0a722cdc10d83fb1e05033659082fb015310a4710407d815201d405480cd00fa194430f8709012e25244ad85d302c231ac3638ded0956266409785d30ca225246e4831d0c3e002c742823d062a18bc15b857b01da098a0b0c6f50e7614f4561892d015e39244b7844307d605544b9415b88fa182203ec0cd0c3e35d43d485d31c92092c221893500fa0554098c4e70b3903362f680cd0ca204c40b0809682631944099846301a7052c17d8e2102ba375457a86f7064e04c2066c13308c617b40ad886b16de21bc36b81870d321d546ea85c11c42025c0ac8345019a1c24251862503720bdc12580d30a6607f42a8856e82b717b40ad816182b20d1406687090946189c0dc82f701ae3baa0adc61f1b9235d418e815b1642061c3aa85c102bf39241258443126a18bc0aa81f282b704cc231814b05f638840ae8dd515e61bdc0b1415581ae1fe2054c9a5058602a430f8dc91aea0c7409289210ca2247a092c4ab08c6048c32887e10fbe1f8c3f28a2f14321b5c0c386950d321d5437487250b8218bc0058e8b042a186c30e8d790a3603ea091ca530fb628b40c387550b8218bc2c1824b042a2342054cdc9063a026430f85ed0ba6393410a844704961ee449a807d0ca21ebc0e6407d8f560732038c14b05f60cac6d7406980d201c45c98bcf00fa048c57480a882472c3c5268b93030611ec26183e91cde1a5c090ce55022f02c400540a98c862f4203ec071179e048c5c9407180d201c45ca807d01522ba40af4113818e0da2054cb11149e2e540c1847b09860fa4737869715321a9c49c8e5b0e3a2ea406c8bba80fb01c40548b9480e31934038405f837631c42218d7f00fe054c3b0807d026e) (ReplayFast.packedGroup 6 0x11ac77c88f681bf0a7400540759c2237ac0a4869704f601d434b827b0c8e25e45b4809705f6052c19280df06aa1bdc6ea8a6308162e9a06fc69701270a6c005407597a22d244be8b6d054e0c7c17d814b06aa1bdc6ea8a6308162eaa018c417097617b46cb861f1b9218d40d481ab0ae20f84252401d8036024c01b801b003a30ec027401d803a1a5c01d8dc9068a038c5b3807500622c3203ac293161900de03a801b006e024e324809308e60b4432380a99cd6174461b824b0bde17ac43581ce812719243238bc8810f0f9400a4037803601d401b801d009f38140978ef91c863bdc005804f095219445bb8bb3130e025c4cc8465010d013e4c18b73175e2f5c5a782fb063e11ac14e80a8806f30ec03a803b16ce2f246e48b0d068a0a5407180319aea16146e4831d0c3e061c01d885f10b2217442d86eb0ba6013c317800b05f615ec2c0823d01d61bcc37a86cb0dd231ac363828104fe3a2c18a826504c6024c02b81eb03da186c30e8e2d056e0ae40188a810e6600dc5308be109f235b2027c03b12ed007601d8bcc8037006c02780fb1cde037c0a183e900be00743238b1914b20484486401d8036037c02f804f003a03ec737847b14ba244458e8bdb15321a9c49c8e5b0e3a03b45da40fb8036043407d86471309043606f801b005a03ec3238a5881f7037c00d801d14ba00b44c440df821a013c6f5814501be0b7400d864716ea21e443e80fb130905160278939003a006c013800b17b626244888bb5026602c403283fb01e904360c2804e81f7383c1928619030e1b5c34a86e9063615a43aa83190b7a1a643928db70956118c21285010962171407d87650bce1d6c3198f170a46051474e40df8036037c32381751309037e00d801d16f2037c4c440f186560c9459240ed81b22f1a06fc17916a901be19783311435017e0c181871461013e00e801b0c8100b609981a0805700ac149829b154100ae46082891199006e00e84ab005600b402f801b069a38440ea867d086a025c3f9804f0bde17ac037815d01bd006e02f801b0055018e45a81c280bf0074015802d00be01d46f584791c2206f404b405f9bd6261c70881c7012d00b6015801d005a006c323867d0bd617bc70887f30ba62854031879700be233447187950d4637b400586f90c2a0732031c2a702c100b6015801d0c8e384403a8deb00c6058a015c01d005a06e4076864903720074016802b01da03c46068a53012e35dc3518ded16de1864073800a81e30704076832f09562dbc30c800b021a026a015c02d12fe21ac434886d10de00740dc80ed0ba600ac04b82151c9a2dbc125847d175a31740ec8a8680570cbc2f4802b05f607740a581790d161a346ea81730dbe36dc2a5850114d20ba40f680f081db12ac0e58a5b065a03b452d8099130d072e0e58bd70956261c0e3809716ee1b5c7268c6b088611f439d8bb315621d1c1f5890f02aa2f120e3c17916ed06e6016801d1636192458941678c8e06e2016c651005a007425581df0c8e174c58b8a5716e6059c70c80e50052071c0978dc483bf00b400e8647090221d458b8877052a3b144858e4d169e0c9c00582b301622dcc1a4823d192e027c6a941b98ca22c5a016c01d0372191c2e98651169e21dc43a82151c9a092c23e802d03b315442a68dca837300743238651130605e45b940df830e384404b85d30fc21f94005829b008a0be40dc8a0280df0574517404f8ba6386421a8a151c22025c13d88ad11be35dc30c86a3001631940378c6b025e08ec06f8655015639d45f6804e837b07640ef85d3001605e43d687af030e0cac255829b008a0be4306824b037a24b20efc32b0bd212c420a895b105620b4231802b05f607740a5868b0d1a37540b986df1b6e1ca42a5850105d229a429380f083b322440bc88de83ab384404b8a151bd6296c487815d82ba002a076cc0d012e174c70c848114b60ca46bb800b1b5205743798c65121e03b40978a9d151d072e33e85eb0bde10d42e98bd7110622045bb8ec5030e002c48780b105e2372c1fc854f17650706483886f10d63b12079c0f301350586005867d0bd617bc2e98e191bd63844108843504f60fa425580b102c2061c04d804b0d3619fc08080610caa04bc0e08a27092e100c5a041c18956319417c87eb0fda06e4502416182c228cc351818318d63af2031ce110ba609ec1f482a70956002c05881c112a62c9c0998463084a03d41af806100c6019453b87771675070600585d308f20a9c25581b70f6e1ed44af8187063e011417c860d049624bc0dec5ef0bd606e62a88dca836f04cc01581b39ba202d20d0c1830956065434c8dd508c61d741a78e4082cf19f46068b73121621d443b8b4f1d8a0c7c52b800b1aee31946d4812f0de601ac0768a8a82c7238c46c8179112905865198d77164d04a62018d4c81e316f423184b10956105407d85c50c2e1d94319875b0ace0b040948498816b02d4005405f91b235dc458402d96e6260c5d78c5d151500ae23182ac803b007401684ab0056054c02f8deb143a07041a583e9004e03c40b18161005a0074015805f1bd628740e0834b07d2009c0788163143601362fc847b1bd628740e0834b0c3e18d46f98e5b009a002c1598287047a32b20b1ca3115ee060c72a80b1156d03c62fc847b1bd628740e0861f01e2232c457890d030e)))) (q (q (ReplayFast.packedGroup 6 0xaa022c021008a006c3268a52808b02a4022404b8c9a00cc11e8b6e80930c7c1938af2808b00b401b804503760d9c0a781bb003600740248d7f0e420b5c11785648093006c01081bb051e29c40b84045806e002c01688b7004212ec00d801d0c3e390c034804b0036008402282b30162012417e81a48093309464a809f0142381c05f85f500b2012466b862d1ac2108c6b3404b8c9a241a022c2890536231a01bc021003a1902016c01b0c9a008400d864f12fd008600d864d0036190c066801d004201a40168021006e39bc0c1800b12b6261c3d687af0646187c0228097042a29bc4a48e850b0a08f455f80cb035e25ca022c01b004200dc737895b1d0a0de201bc01b0c86006c326803680130e7c00440378042060c0cd8037008a187c0a1804d0bf223241f4840300963adc47c404d8042066c0a180cd0d2e006c23084150966025c2f28d77029a1a94395804b9272100c479837511f1011648780378042066c0a183e90042060c201800b0162125c72a8b088057006c17e8036804300840158e6f003619340268187009600ac208801d045e0114066806901ca12f400d8a4312420c1c03a87130eaa14041ff838f081e35a2026c01b008a039a025c0e9008b0614015c01b0056012c06d802b009637ac00d807d008a017c326804d14310116066801d005601f40c380690956012c6f5801b0fe6017c3268045012d01f6015804b1bd6039c00d404b809601f400d88b70c9a22b203ec07d0096006c066801d00d203ac069407d8096006c32688de8097012c066801d00d2006c03e8df9116e0c7402f80e30c9a248203ec0cd003a01a400d807d01d705e40d2407d830e033400e80690956006c6cd864d012e01f4022c2fd008a002a025c01b009622dc073c64d145d012e00d80cd003a01a432680eb12b500ae00d802b0c9a37ac52d402b819a0074034800b0056039c058804a81cf006c47188cd01ce2252025c4ab003619345bb8b1b130e061c1908307009503ae0db809681d3006c3268a5a81cf0c84071c3071015033672180cc81bb0cd408185f9012d036e3268deb1159033600d864d004211bc45a81ff0bba10ac5d980cd00360c1c65b812f121e01940d98168819b006c326801b03fe0332069c64d112103363218986817704146e74075895601d205ac4ab01f102a6327801a803b17ec00e402388da008a03ac463084900d61f7803480bf0a9c066402789e20b5c21540218c86006e010801b003a01a2010ce430042017c0548027003a32dc0ff812f00ea002c05a829b18d61bd41aa82fb130a191c4c4405f80422f8c00e840f03fe017a054c027003a02a40ff80208153036c5aa40938bbe0db203ac31f01e22de2037c0c10501018e09f836e80bf24343238910804f007400d80691c8600842378027004222d401081c31bcd009e0318e43004211bc00e88b71312091c48880270bba32dc215812f00be2ed2031ce4300c60074037802108de177465b842b025e191c52c89851762060c0a38a110d4a375410d88b51219018e00e802108de091c0138e430bba32dc215812f0c8e26144868bb100bf019426183e9022e03d2027c06501e900f62c881128033061c00c81928043006c00e80691c860074320801d007a017c00d8069009e018c233819904a600cc0a08651025a051c2ee8321017621ec0cf8da9025e1bcc2788a5f0a1e002c5d8844501d6008420681651dde085445c4063803a048a027c01d007a017c439887117aa260452a8b71162a0a5404783231b521bcc30f835505f6002c5a6821514de161409388b901b900f600e8641007a007430f870902c900f601e84a90976006c00e8069082e0b7409285dd0c3e19441298033028204b44c2887b0c26119c17d814b001603ac11e86f50dee1bec6358dd50e8226640b78ab1024e1604215812f1b4229ac11784331a1618dc0d483b8807b0074320801d007a22dc5a6403d803a2dc458a832117aa0a544c0801b00d20bec1aa85dd0de61bd43748c6b0d8e04b42bd8adf01ce08f471680ef0629007600e813d00c5007601e801d0036018c50a8697009e01d413d83e908f2396c5dc849715ad01d63758a150d2e09ec1f484790c8e002c72d84971779013e52686eb009d018e01e8d9708f20074031404f8c8e294201ec01b003a00f404980750c92013a049c5ed186e01d601d803d807a3bdc03a803d042a17c416785d31aea187c3758e491dee092c0e2847d161a2f24525885b021e2d9c5d28295033a2edc06983050aa20aba01ec2cf007a024c0548647009d024e01e80759792191c5e6403d98761bac5e48a4b168625dc6bb82fb1b521bcc6e4831d06aa0a7456a4037865203a2018c2b71dc9007600d8037003a01d47088deb0062038c01e809301f6048413a80ed04f5048632387ac81f709d4702812f1cd609ec1f48ef9077e0ef4076800b03a6075c058825501ea0bec0328812807b37ac01880e304ea09ec07d8deb006209d413d803d0f6a03b201ec031007a38140978121016a0bec37f403d806200f418f81219c0a04bc13d83e91df22cec0058065021b02c407a403d80622c9c17d8e6b06be3814097827b07d23be45b280b500ca00f434c40fb854e220407640e384ea09ec07180ed0c8e1e42076ce6b0ba2175476e40e39c0a04bc4718895121e236418f82fb01be0d5437b8dd51c42) (q (ReplayFast.packedGroup 6 0x278c08e89c4806b038c4ec89df13fa01d404b829b08d601c2011c01908f2130c1f48e5b12722e4c5c08b8b1c0a176477b846b00ca04bc61b824b012e178429c814b087a124470e401f8266118c20a801917422e045c584b100ca0dd400f8097029617a44a0401f803217c43068b5f0b822fd2007c603027d002649c84b5001e028420183b31cb613245f1834b087e110c2228d93035a069c6e3862b0011003e49c80350032003c0a181c307d2379c222801f111625a44b5896112c6247401183750306187c74b401f806a006400781c3061a044c49c813302da00d400c800f03860c340898de708b624e400f80371d9a015418e8585013222ac51b8a3500ca00b407b4037806e024c031401f8032038c5c080391715003e01a80191272007c4b4896b12c214ec011822f0032258c4b4888b00f20a7c058894505663264063800f1961008e00c863f12d9007e01a80191272008c0ae88ef01c6239c29d8063116e08bc4678301003e044c074858b025a0acc30980471ad5007e00c88b7119e17940a588e706ea12bc235801e80c7006431f88f0804700d400c893900462e7c5c183fb00ca018c036811280c712ac031406d80320432031c019013a2d82011c0350032018c45b861f01ea01b4011811301a22cac180809481a30fec00c81110e2a199c3408e2905b22baa011c01900462cac18080d0804710541fd8019095e0dd4088870d0e1e008c6358219030e2c7a036c0191716056c01c806d022503d6031861f116e00d400c893917022ca418080d1022602562378019096a01e40ab82b3012903460a5801901ea0492031c035003224e401b8063020e0342086ccb700f204bc14f810c820f0fec00c81110c7e1c3c6358b63030e04f407ac0b100f1024e00c809301a318fc5c7409d80f20a7c079409387f60064088863f0e1e31ac10c818716c5018e49c8035006e019400c84b517160fbc01c8113082e11bc036830902b629ec0498063196e056403c852b025e0b4c0588139050a03d2036c01900ca2d7c0c38019196e01e409780b102d2374409e4039826612ac1f7806508da00645af8079030e026c3aa842f0d32181474940378032369a01ac939006e274c4e88913113e276c4ec803507de0444032863f0e2a277433388b701a226f201bc19b006e24e40c9814307d2070c01c89e1021627a44ca8065054e191c04e811913fd00e618380390c9a01b44f340398c9a277a01bc19b0326041c5f183e91272060401b810b13d20a9c0bc88b7138626e417d814b007100de49c8be303020fa41838117116e19344f38097029600dc01c80e6820f066c0c981a1034a042c4e682a7030a27fc45b89c305f6052c18f8106834b019408b88b70c9a279c4f78097095e0dd420a80230d1603420d0c9390301066e48c81998c9a245a0c9c8a50c9a229a0c2c6470215045e32681168303277c32689e082f3042c32389fe82eb190c32689fc82db23bc5c18b8d02da28fa01ac9d11226227c4ed89d313b200d44c5417380962762095c463026604ac0c840cf825e04cc0678b9682e31a5409e40f3816203ca0b3ca390032263a0b2c8db003222720b1c8ab0032225a0b0ca35003226320aec8e5003222820adc15b12d101ce5d1807316c1056e1808096827b065c0c884ab027900d629d8034828b062411f414192aa0cdc4a6412984ee04a209fc147030612ac0998dd31bd104f63498068825336ec51041258266395c6f4412380320a74153889882430fd477441178032190c4fe411380d22752087c52903e503be07787c482172e7c00c89fa820b0064326865113ed03ae07581050c963bd2082c8eb0c9a242207dc96706022cba07cc5ed02b503c632489fc81a7034c07340ef80322102043c35b06ba021a076c0ed1de223ac323890a81db3bc448340eb91da2434327890681a7059c06940e99186006444d40e7936e006458140e3914a006447640db8032245a069cb070c8a2c02066cb99003227d203ec07d003229ec53c864b14f9030e5808019136902fe2ba86348153192c4ed407d9342266c327899c806f00dc03e406d80da264a050c1290886396a03ec8a5136e0a4c4ec4075914a277c032891680bf22ac50b8297147901664d98267138d012e76b89dc8093012473c89cf065626ea024c9c713ba0cdc4de4045809201144d8831f135d01264e389b3066626f2022c321064e26ea01bc03713660a9c44d4037852e0a5444f402d805a2be406180cb11cd00b64558a37018e285a010c021138e0cf44ee402b913e03144e9402186620c8c4e7401d8042007412b8ba0804328f452d8325145d0076198833d16bd006e40a8dc0803300ac016814700360c1c010801d003200dc30f85f9001618dc18e8df71b521bcc0c98032805b00b400d80210c9a193c529402d8036008401680198036193c32680211626002c00d864f0c9a00ac23683070042007401b804503261bcc37b804b012e2dbc6ea83991c42034400c8069025e122c247812d0bba13c42198023077a184c5d6822f070a0e1c6ad404580920c84590401986420062016c8b71e2100ae05480210056011401b82a3005a0074010821502a617e402c87b90c3e094c0d78a6e80b3008475680590042007401940598306008400d864d177e2dbc56e81810196042a026c40515563b9c6a6402b808a006c0d280210546) (ReplayFast.packedGroup 6 0xb0c062801908f6054c57d85530b162aec35380610e3a05ec1eb812f090a00a2003c01f003a006c0078019001211ec72d84c307d237ac737893902c20b0c3eb85ed002a11ec0038153154600b402f8a17063a162c1b4871f0d021b3c07f828300c207a409a401f803a003c00c800d001237ac49c8b61170628fc06280231609007600d800f001a002423d8e5b1bd624e430f8019173e28f45c08b8b0bda023200dc00f00320034004847b1cb637ac737801b02c6038c47388f111de05942c3861902fe00ac467401b801e0064006800908f6396c6f5801d171e2e345ac8a371072006c5c384ab181a2cac6b980310d45007649c80091bd611ec72d84c307d2003c00e8019006a00246f5800d001e006449c847b1cb6007400f87d7148228a42c386190036059c2558c0d025228842f486330efa00c6635809b00f100ae00385f102a60b2c760401f96c22e8c0848a3e803b00645d08a3d17022e2c0c180e7007a3154158400f801a002423d8e5b1cde24e4007801d003e276c44f89d113a617b44e381890043187c081401f803a003c006800908f6396c7378939003e228407188a3114e22742f681890c3e013a00fc01d001a002423d8e5b003e0074007800d00420524062893913c2273401189b88043003c062801d001a002423d8e5b002a130c1f4893902161f2c4ef89cb0bda062431d81030cf2189431382a10e0a2f844cf401f829227a200ec00f001211ec26183e91cb639bc49c801d13a2274c01589dd02e60dd41ec871f0d56068c1a189b2803b00247378037001237ac23d8e5b001a003c26183e91272007c00e8939001237ac23d8e5b09860fa4006800f003e0a9c0108015018a191c09089ff0fa6278c4e7870d0cf2006c1ba8edb01fa27cc35380ab08be1c747518369076216941c9835f079600fc31685810115007e01089fd02161f2c4ef89e71396006c06281890c3227bc213845f1bda007c18c85f1006100de02580e2803b191c4f5400f801a00246f5899513161bac4c98647132d0036007861f001a00dc0c180190bf6002423d84c307d2396c73789391c8601e4034841508c200e400e815d11ce05941ba8049119e17e4027c19d01d10126259814d0bca038449b401d83060064058801d027a2d6434a8da90aa62bf201cc0e317022e2c06e8b5e806f17ec004847b1bd6003400c8e5b147a39bc45584c307d201e451480b1030e04f434d867f005a005a007c00d0032002423d84c307d2396c6f58e6f0072003c31f88f1171e00d603c801d818a060c0588495002d003e004847b1cb6003400c8b8b1cde038c6f58039030617ec26183e900f200740588ee902e10036004847b09860fa472d8deb1cde24e4006889f131627444ec89d3005618fc4ee861f001e26f42fc81030312271a007c37508d212cc0a685e504621d7a006c00908f6396c6f58e6f127205d430f864d01c6264c4ef89e7001a025c2fc81030312272a006c469018a0032004c009116a11e40078035123200644b54035801e002445a84451bea06fc49c8035003224744b08183006e187c6e3812712d20d1c206861f0f421e8c10a88b9128a06744b14037806a003c00c896d0c7e25a201ac00f0332244a007c009116a11e42078be3001e00dc45a8479088a37d40df800b006a00642558133147e01cc148875c806b22d423c84451bea06fc49c87d113b627843e789cd132a023c19181470d4636a46f686f3006a27fc30f840d024e042c14e835505f6270c10a89b9117207ec4f440359bea06fc45a8479132a06244ed8619049e26e2007c009116a11e4222843f1bea06fc2078be3127212d40058035003201a42558133001e187c2068dc70a7e049c2b9831d045e02640b08a290fae28f40c3853b032a1a646ea83991442085445c8a17146e08f41f68d5a801f37d40df8039001e074201cc019148218fc51e4035801237d400588b508f2111422181bf081e2f8c49c803902261f044e387bf1316274420a8189006a187c2068dc7024e276402489d31b2622e410a84ce8093187c0ce89b2806b37d40df898b028e12cc49c89d1138e22d422d802113ba39ec2f186190d4a1aac395878506ea18cc01a89d2807322d42228307007205d46e3831d0c9a272c0478da90de60d54023c28901cd00e66fa81bf0c9a264a01bc06913e100d62c280a08047036462a8a08803f279c4fe89931396051404b400980120524004847909860fa472d89391c22002c00f80230032222c4b0896312d225b44aa894d0b0e0dd40a086190bd218cc3be878118d61c741e9809a8047244c48d8647122d007e004800b0ba6384423c84c307d2396c49c80350032007c011815d11ce23c447e8165119e11ac2c383750c320cdc01c40238032002c23c84c307d224e414f80b100462e14067804e804724e423c84c307d238440058023029602c414f80191cb617a401b806500da04040958b8716b619e42c38619066e047a01bc5e900322dec5ab8587030e186419b86330efa31ac10c81911ca22df2011c29f00322ca458f806501e601b42558b2c803f006423c84c307d2396c49c80e317422e045c5801f012e11ac0328023029617a42418ab9087900d60248035008e048c01b804b8c8e22a2023c04913ba012c4e989d1138e26f4258837508d6186401cc14b0bd218cc3bf87810e561c7424640378c8e))) (q (ReplayFast.packedGroup 6 0x714328864f00160a1c53789cb0f9a26dc4fd80a30a0e15ac009401f916e00760318014801f006400780df1351005600a8021002a00744ee801f13b2001c0e480a900f2227c4ec829f056635d46c1805919fd007600a801c803f005400f802193b2008437580a8803f00544ec80a9002a007c010861f0f82174c0278dc8803f00544ec80210152187c2e98d750e1218bc6c18059008e1604724824b0886153400f4021802a277400ec64513b10056010801d005212a403c8015147a038c04d86951b52154c0734015830e007403c80070062390c01a803b0dd6005407540318c96007403c8007006200e4075803312d500e630f8127005212e429f85d300963722018c0ed006200ce1fe818e803b0074010cb5f005228a425486450c962d8c5b08dc90dd60c744aa875d013204bc7028b5a803b013401480210072001c320861f003a01e4019823d0672014c1a380970c6e18e40a680550082067a029c029004200e419c804d000e190430f8127097214fc03e801d1c8600ec22e8187095208540a985f914de22e45c580cb040212243518ed518d638fc040404d80420074721803b08ba192c0148039000e190430f8127097214fc03e818700f200cc11e8339051a0134599834702a218dc31c83e907ee019422285f300aa04545c1404d800e190430f821514de161445c8abf01963bba01cca3d0c9628fa01bc3c9009a0dec6bc4021803a00a437580210d2a36a46068ac5126e28f43228a408043174c00e8e43030e12a40cb8195015604bc33e84351c3217bc0358da50caa02042ad811b1cd2141c1e6401d8052001c0e28039006e00a403c8007006608f400e86951b5200847508358803b001c320861f0972061c2548195003a04bc20b85dd004e04b4219856d045e0ef46878d0b1a1218042d88b9e806f00dc325896a807300a42e980390972187c6e4853f009f049c025c62f007f16041a380138c3e174c10a8ef7002613bc12540398052001c03c80d3006201c403986951d922902018c03f12d900860108a3e805300a45af80311c8600a45ad845d029e12a403c803902ca02c41fe829f097e1cec3a28c6b0d020644080812f00c2195402540398072012e3258b608053061c018814f1c8612ec03c8007005200d430f86eb00fa01a407580b105e20fa41fe83f31dc6049c0428b8b08fe0f8c2ca8377117229ac22c40359c8601e4003864101da02dc2e9867d086a02c42f585ef05e20ff47718847108a153c6e54029806201e4003807b037600a437580530066006c11e80a30c5a08bc6878d0b0c022e7c2d8804a8053001c320802900bd00c6018895500f22d7c322864b16c62d8430f8d7515e21614146804f07d200d41fe8340809f12a4567873f1c36174c317857b157216da01ac06d07ee2d5a018c031095201e400380350c82187c384804f01d6026c0c783fd1c061a640138dd500ea01a203ec8450c962122027c079000e00cc11e86410c3e061c25d84a9009e2b3c39d8c6b032a007409784170bba04b42198a5f0c260ef41dc84451a1201de0d48636809f001c320861f0e12013c0138069003a1a646ea80751bca019203ac09707322e7a032c64b07e22e32027c3e909763b5406b81550766021c229844906fa129431b818d031606a4021804f0116009201ac075006212a400385d300e21a5463586e90e762b3c01a81c91dc611f41bf85d31c92019201ac3e900f200d430f8dc91aea18bc18e8d830b0201dc11e831500020adc530807d01ae165c21680871b0a35e40c681a9009e022e1fb884480fb3b542ce852901f101de07383f707e22bec6f28afc806b2e841fb83f1006a2e1203ac0310c8a18c403c80070c8201cc0734071830e12a403840738c32061c25480ad0dde1a74038c1951ca20072018c03f12da187c3848079000e00dc325896b1aea25146c1823d051a00c40e482b319fd01b61f88de516b1019603c8b63160e2e1411e806506922cd40da8e3c80cb11f472640638032194407840298c8a10d4426802880bf211c4228ec480ab0abc048807c8097012c03c823d000e190403d810b16662e0c146833300be030406b8eef06ea162c02a405f909621240a787610362062c03b861f024e05f42218445081a05dc09d82d70592009453087bb0a66372a02ac28106c20f62027c18b106e20d40aa80431d4d012e0038032808f26f44d9807901660abc126899a8063255403c8945047a35d43d087a30ba6011c0188e490496110c2a681550262372a023c94d128a01e405982af049a249a01fc645006d00f65978019137d00e641188251d89002619b85e90c321624004403781b625a201acde5171d00c62eb8abc805b0c8c14c8303152d00a6120802880570f8c2c58b8880533b1403d84dd09ca156a00ec01d007500867508b04803f05542ce401d830e097a00dcd830106115c05f401581620ff4178400f853a011a006c0b1051631f2004c16b0df1001e49c80091cde37ac23d8e5b001e0064003815d01c60594473816301d200b401140078036003c00c800d001211ec72d8deb000e2e34161800f0032002423d8e5b000e2d6400d800d171a17b441c8deb146e007400a8e6f02a62a8c0168afd063a154c14b82671d8d001e00d800f003e17b400381830042006c00f85ed001211ec26183e9000e18ec33c801d001e00646f5893916ae) (q (ReplayFast.packedGroup 5 0x2c00289a71392030c11e89d706a2191c4fc861f001e0004077839d001a0554216800908a601da007c0a70c260042006c005000e002c4eb864713f2187c08285d31aea18bc087824a80130ecc20280d5085a06340c580430049001600c80790016001c0028e43172212ac5ae800d11d6026c34d86c90cfe033400480c3003201e4475829f016208f4132857b001e2e241fa80c7002d003e1d984011b0a1a3c555400d8016001c00c8005001201ec51d80cd16ba061c03c80c3047a0a3419c800d157e1614015400d8182032c6c28b888013002c00c8007000a002437580cd1c862e442558b5d00f2003447580b1053e380c04d80f30d361b245bf88eb00ce29e40308079019a0a7c30f8b5d01860acc11e826504c215ec0ed8ea50c5d0036003800b019a006400280090dd62e6c5bf853b1c862e44230841516ba01e4061823d051a003451d833900262e241d98405001e2cbc49b80490d4e0dcc7008d4d07ca161403740138196008a007c2150dd6001c00580ef073a0ecc202803701aa027c05e80b9002a04dc03f8d7f08aa02ec1f2400d829e06ec041822f1a150026003800b018600640058007173a03340028b5d00f200243208c0d165d001600c800b000e2d740618967030e007430f800d038a07240028027172208645fa86990b82375439280b506be1c243178b2f0c260e64009805117350016003800b0032030c4b3801d0c3e12e400780a71b06090c05280050949003e003800b0032259c061801d001a071430f870900f22d7411e80cd03922dfc0078b9b01f614ec1178d5680230914121809f014a0f2c26c801100b60dc2006c0070016006403c8b5d018608f4066828d003a061c006801f004e2e4410c8bf50d2a1a642e08da90e4a3a8405a8a3b06be006c67f82af00a202245cd400d803201e45ae823d11d60acc722809f0019007e00c800700162dfc061801d019a01e45ae823d030e03bc1ce801f14760ce473d8769028e0264351848703f62e446358ded032e2e242ee83150156384c01b401f8032001c0058b7f01860074066807916ba08f400d800f173608bc29d8d0a803b001c00580cd00322d740c38079173a186400480ad0c822cbc3778ef70d3a08645c84015855e15746aa401380f2001c5ae80c3047a03341468a79055e0bfc6a8400f8c3e174c0af8d748017005400c800b0ca2193c03186eb13f5002e00a8019095a003c00e8013008a1944327800b122e272c4db809713f608f423382fb0296174c2f68d7518760d542c289ef0de61bdc37e8415005e1b2c3748dd504fe0c540b782e703d61cbc4cf838504da277a009c01d0c3e005400c8007003e) (ReplayFast.packedGroup 3 0x1c005800513ae269c066829d06a22724061823d0c8e27e430f80010566000c0e48cff18020172000c005000e002c4eb80cd0c8e27e400080038dd60412000c005000e002c4eb89a71392191c4fc89150002009c4f68003132200b4082899d0ba602ba001c46306fe039400389d7134e2724061864713f208f4190829d0f8e1f0c45b803d02960bec1aa86f30dee1b2c6ea8e2102de000c6f289e48007162c13f828100ae07ac064876e80030014003800b13ae269c4e480c30c8e27e430f823d06420d441ce800f000207140018d05020a160c01f4001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22809 : (runProg 6 (evenMask 217) (s22809,get4 s22809 0) p22809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h87 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u90 Z1552 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1558 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1563 90) 94) 126)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4356 u86 86) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u87 87),(R Z5193 u86 86),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u102 Z2076 102),(R Z6246 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R u64 Z3063 64)⟩,⟨⟨Z185,(R Z4718 u120 120),Z185,Z185⟩,⟨Z1172,Z5403,Z1172,Z1172⟩,⟨(R u107 Z2278 107),(R (R Z6922 u16 16) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3399⟩,⟨⟨(R Z379 u16 16),(R Z4890 u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1423,(R (R Z5546 u87 87) u96 96),Z1423,Z1423⟩,⟨(R u49 Z2530 49),(R Z7321 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩,⟨⟨Z618,Z5048,Z618,Z618⟩,⟨Z1840,(R (R Z5757 u96 96) u120 120),Z1840,Z1840⟩,(R u126 (R u102 Z2768 102) 126),Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R Z5248 u96 96),Z1018,Z1018⟩,⟨Z2172,Z6438,Z2172,Z2172⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u65 Z227 65),(R Z4759 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1218,(R (R Z5430 u86 86) u87 87),Z1218,Z1218⟩,⟨(R u109 Z2326 109),(R Z7054 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩,⟨⟨Z401,(R Z4933 u120 120),Z401,Z401⟩,⟨Z1574,(R Z5658 u93 93),Z1574,Z1574⟩,⟨(R u49 Z2586 49),(R Z7346 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3690⟩,⟨⟨(R Z748 u16 16),(R Z5085 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1882,(R (R Z5785 u96 96) u120 120),Z1882,Z1882⟩,Z2843,(R Z4082 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4570 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1068,(R Z5276 u96 96),Z1068,Z1068⟩,⟨(R u107 Z2227 107),(R Z6764 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 Z3270 64)⟩,⟨⟨Z300,(R Z4812 u86 86),Z300,Z300⟩,⟨(R Z1279 u26 26),(R (R Z5468 u86 86) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2479,(R Z7175 u16 16),Z2479,Z2479⟩,Z3517⟩,⟨⟨(R Z507 u78 78),(R Z4965 u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1591,Z5692,Z1591,Z1591⟩,⟨Z2648,(R Z7413 u92 92),Z2648,Z2648⟩,Z3762⟩,⟨⟨Z821,(R (R Z5134 u78 78) u120 120),Z821,Z821⟩,⟨(R u102 Z1985 102),Z5844,(R u102 Z1985 102),(R u102 Z1985 102)⟩,Z2946,(R (R Z4152 u78 78) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4680 u120 120),Z141,Z141⟩,⟨(R Z1116 u30 30),(R (R Z5316 u86 86) u93 93),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u43 Z2245 43),Z6824,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3326⟩,⟨⟨(R Z351 u87 87),(R Z4856 u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1362,(R Z5502 u86 86),Z1362,Z1362⟩,⟨(R u113 Z2512 113),(R Z7296 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3575⟩,⟨⟨Z568,(R Z5012 u96 96),Z568,Z568⟩,⟨Z1746,(R (R Z5714 u93 93) u96 96),Z1746,Z1746⟩,⟨(R u49 Z2682 49),(R Z7645 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3829⟩,⟨⟨(R Z905 u26 26),(R Z5162 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2034,Z6000,Z2034,Z2034⟩,Z2999,(R Z4238 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4384 u87 87) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z997,(R (R Z5212 u86 86) u96 96),Z997,Z997⟩,⟨Z2084,(R Z6278 u16 16),Z2084,Z2084⟩,(R Z3099 u128 128)⟩,⟨⟨Z189,(R Z4737 u87 87),Z189,Z189⟩,⟨Z1203,Z5409,Z1203,Z1203⟩,⟨(R u45 Z2301 45),(R Z6928 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3420⟩,⟨⟨Z383,Z4895,Z383,Z383⟩,⟨Z1433,(R (R Z5568 u87 87) u120 120),Z1433,Z1433⟩,⟨(R u113 Z2550 113),(R Z7326 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3639⟩,⟨⟨(R u45 Z634 45),Z5055,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1849,(R Z5769 u96 96),Z1849,Z1849⟩,Z2796,(R Z4012 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4536 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z5258 u93 93) u96 96),Z1025,Z1025⟩,⟨Z2201,Z6464,Z2201,Z2201⟩,(R u126 (R u94 Z3191 94) 126)⟩,⟨⟨Z244,(R Z4767 u78 78),Z244,Z244⟩,⟨Z1223,(R Z5451 u86 86),Z1223,Z1223⟩,⟨(R u45 Z2333 45),(R Z7066 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3465⟩,⟨⟨(R u1 Z423 1),Z4943,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1578,(R Z5663 u96 96),Z1578,Z1578⟩,⟨(R u113 Z2602 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩,⟨⟨Z753,(R (R (R Z5098 u78 78) u86 86) u120 120),Z753,Z753⟩,⟨Z1886,Z5804,Z1886,Z1886⟩,(R u64 Z2851 64),Z4102⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4578 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1093 u86 86) u93 93),Z5295,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u107 Z2232 107),(R Z6768 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z316,(R (R Z4822 u87 87) u120 120),Z316,Z316⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5476 u86 86),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z7181 u16 16),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3531⟩,⟨⟨(R u43 Z521 43),(R (R Z4975 u87 87) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z5697,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨Z2653,(R Z7449 u92 92),Z2653,Z2653⟩,Z3767⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (R Z5143 u78 78) u93 93),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R (R u102 Z1993 102) u110 110),(R Z5853 u120 120),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,(R (R Z2971 u26 26) u62 62),(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z4693 u120 120),Z161,Z161⟩,⟨Z1150,(R (R Z5323 u86 86) u120 120),Z1150,Z1150⟩,⟨(R u43 Z2250 43),Z6857,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3351⟩,⟨⟨Z356,(R Z4862 u96 96),Z356,Z356⟩,⟨Z1383,(R (R Z5521 u87 87) u93 93),Z1383,Z1383⟩,⟨(R u113 Z2516 113),(R Z7302 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩,⟨⟨(R Z586 u16 16),(R (R Z5017 u96 96) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u102 Z1768 102),(R (R Z5739 u93 93) u120 120),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2700 49),(R Z7754 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3847⟩,⟨⟨Z936,(R Z5175 u78 78),Z936,Z936⟩,⟨Z2049,Z6050,Z2049,Z2049⟩,(R u43 Z3018 43),Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4476 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,(R Z5221 u86 86),Z1002,Z1002⟩,⟨Z2093,Z6402,Z2093,Z2093⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z194,(R Z4747 u120 120),Z194,Z194⟩,⟨Z1208,(R (R Z5419 u86 86) u87 87),Z1208,Z1208⟩,⟨(R u45 Z2308 45),(R Z6961 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3436⟩,⟨⟨Z391,Z4902,Z391,Z391⟩,⟨(R Z1439 u26 26),(R Z5574 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u113 Z2554 113),(R Z7332 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3654⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5068 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1856,(R Z5774 u96 96),Z1856,Z1856⟩,Z2807,(R Z4034 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4544 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1034,(R Z5265 u93 93),Z1034,Z1034⟩,⟨Z2205,Z6654,Z2205,Z2205⟩,Z3211⟩,⟨⟨Z261,Z4783,Z261,Z261⟩,⟨(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R Z5458 u86 86) u93 93),(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R (R Z1250 u86 86) u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7113,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3491⟩,⟨⟨Z463,(R (R Z4952 u86 86) u87 87),Z463,Z463⟩,⟨Z1582,(R (R Z5668 u96 96) u120 120),Z1582,Z1582⟩,⟨(R u113 Z2613 113),(R Z7378 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3724⟩,⟨⟨Z772,(R (R (R Z5104 u78 78) u87 87) u93 93),Z772,Z772⟩,⟨Z1890,(R Z5811 u120 120),Z1890,Z1890⟩,(R u64 Z2857 64),Z4110⟩⟩,⟨⟨⟨Z88,Z4620,Z88,Z88⟩,⟨Z1099,Z5302,Z1099,Z1099⟩,⟨(R u107 Z2237 107),(R Z6774 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u64 Z3284 64)⟩,⟨⟨Z328,Z4843,Z328,Z328⟩,⟨(R u90 Z1343 90),(R (R Z5490 u86 86) u120 120),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u49 Z2496 49),(R Z7186 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3546⟩,⟨⟨(R u107 Z547 107),Z4999,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u64 Z1634 64),(R Z5702 u120 120),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2669,(R Z7568 u92 92),Z2669,Z2669⟩,Z3795⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5148 u78 78) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2006,(R Z5859 u120 120),Z2006,Z2006⟩,(R u126 Z2984 126),(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z165,Z4698,Z165,Z165⟩,⟨Z1154,Z5358,Z1154,Z1154⟩,⟨(R u107 Z2270 107),Z6871,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3378⟩,⟨⟨Z365,(R Z4867 u96 96),Z365,Z365⟩,⟨(R Z1407 u92 92),(R (R (R Z5532 u87 87) u93 93) u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2522,(R Z7308 u16 16),Z2522,Z2522⟩,Z3613⟩,⟨⟨(R Z591 u16 16),Z5026,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1781,(R Z5744 u93 93),Z1781,Z1781⟩,(R u113 Z2719 113),Z3861⟩,⟨⟨Z958,(R Z5180 u78 78),Z958,Z958⟩,⟨Z2057,Z6122,Z2057,Z2057⟩,(R u107 Z3035 107),(R (R Z4314 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4498 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1007,(R (R Z5231 u87 87) u120 120),Z1007,Z1007⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6422,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u1 Z206 1),(R (R Z4753 u78 78) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1212,(R (R Z5425 u86 86) u87 87),Z1212,Z1212⟩,⟨(R u45 Z2312 45),Z6977,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3454⟩,⟨⟨Z396,(R Z4918 u78 78),Z396,Z396⟩,⟨(R Z1489 u30 30),(R (R Z5581 u87 87) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2558 113),(R Z7338 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3682⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5073 u78 78) u86 86),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1863,(R (R Z5779 u96 96) u120 120),Z1863,Z1863⟩,(R Z2834 u120 120),Z4056⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4562 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u92 92),(R Z5271 u96 96),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 Z2223 43),(R Z6732 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z273 u38 38),(R (R Z4803 u86 86) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1266,(R (R Z5463 u86 86) u93 93),Z1266,Z1266⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7132 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3498⟩,⟨⟨(R u90 Z495 90),(R Z4957 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1586,(R Z5676 u120 120),Z1586,Z1586⟩,⟨Z2628,(R Z7386 u16 16),Z2628,Z2628⟩,Z3758⟩,⟨⟨Z776,(R (R Z5112 u78 78) u87 87),Z776,Z776⟩,⟨(R u102 Z1975 102),(R Z5839 u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u49 Z2895 49),(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4673,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,(R Z5307 u120 120),Z1107,Z1107⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3320⟩,⟨⟨(R Z347 u87 87),Z4848,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1353 90),(R Z5496 u86 86),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u113 Z2507 113),Z7278,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3559⟩,⟨⟨(R u107 Z557 107),(R Z5007 u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5710 u93 93) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2676 u120 120),(R Z7593 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5153 u78 78) u96 96) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2021,Z5867,Z2021,Z2021⟩,(R u90 Z2988 90),(R Z4216 u96 96)⟩⟩,⟨⟨⟨Z173,(R Z4709 u120 120),Z173,Z173⟩,⟨Z1165,(R Z5377 u96 96),Z1165,Z1165⟩,⟨(R u107 Z2274 107),(R Z6918 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3392⟩,⟨⟨(R Z374 u16 16),(R Z4885 u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1418,(R (R Z5541 u87 87) u93 93),Z1418,Z1418⟩,⟨(R u49 Z2526 49),(R Z7314 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3617⟩,⟨⟨(R Z614 u92 92),(R Z5043 u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u107 Z1818 107),(R Z5751 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2731,Z3880⟩,⟨⟨(R Z983 u87 87),(R Z5186 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2067,(R Z6234 u16 16),Z2067,Z2067⟩,(R u107 Z3044 107),(R (R Z4331 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4366 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R Z5204 u120 120),Z989,Z989⟩,⟨(R u102 Z2077 102),(R (R Z6256 u16 16) u92 92),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R u64 Z3065 64)⟩,⟨⟨Z186,(R Z4720 u120 120),Z186,Z186⟩,⟨Z1173,(R Z5404 u120 120),Z1173,Z1173⟩,⟨(R u45 Z2298 45),(R Z6925 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3412⟩,⟨⟨Z380,Z4891,Z380,Z380⟩,⟨Z1430,(R (R (R Z5547 u87 87) u96 96) u120 120),Z1430,Z1430⟩,⟨(R u49 Z2531 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3633⟩,⟨⟨(R u45 Z622 45),Z5050,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1841,(R Z5758 u96 96),Z1841,Z1841⟩,(R u126 (R u102 Z2777 102) 126),Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4514 u93 93) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R Z5254 u120 120),Z1019,Z1019⟩,⟨Z2175,Z6442,Z2175,Z2175⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u65 Z232 65),(R Z4761 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1219,(R (R Z5444 u86 86) u96 96),Z1219,Z1219⟩,⟨(R u109 Z2327 109),(R Z7055 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3462⟩,⟨⟨Z402,Z4934,Z402,Z402⟩,⟨Z1575,(R (R Z5659 u93 93) u120 120),Z1575,Z1575⟩,⟨(R u49 Z2587 49),(R Z7347 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3708⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5088 u78 78) u86 86) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1883,(R Z5787 u96 96),Z1883,Z1883⟩,Z2844,(R Z4084 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4572 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z5281 u120 120),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u107 Z2228 107),(R Z6765 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3271 64)⟩,⟨⟨Z308,(R (R Z4816 u87 87) u96 96),Z308,Z308⟩,⟨(R u90 Z1284 90),(R (R (R Z5469 u86 86) u96 96) u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z7176 u16 16),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3521⟩,⟨⟨Z512,(R Z4967 u87 87),Z512,Z512⟩,⟨Z1592,Z5693,Z1592,Z1592⟩,⟨Z2650,Z7415,Z2650,Z2650⟩,Z3763⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z5135 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u102 Z1988 102),(R Z5847 u120 120),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2949,(R Z4169 u78 78)⟩⟩,⟨⟨⟨Z158,Z4682,Z158,Z158⟩,⟨(R Z1117 u30 30),(R (R Z5317 u86 86) u96 96),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u43 Z2246 43),Z6833,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3327⟩,⟨⟨(R Z352 u87 87),(R Z4858 u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1364,(R (R Z5503 u86 86) u120 120),Z1364,Z1364⟩,⟨(R u113 Z2513 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3581⟩,⟨⟨Z573,(R Z5014 u96 96),Z573,Z573⟩,⟨(R Z1754 u38 38),(R (R Z5716 u93 93) u96 96),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2688 49),(R Z7647 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3830⟩,⟨⟨Z906,(R Z5164 u78 78),Z906,Z906⟩,⟨Z2043,Z6006,Z2043,Z2043⟩,(R u43 Z3005 43),(R Z4239 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4404 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z998,(R Z5217 u86 86),Z998,Z998⟩,⟨(R u102 Z2086 102),Z6298,(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z190,(R Z4741 u96 96),Z190,Z190⟩,⟨Z1204,Z5411,Z1204,Z1204⟩,⟨(R u45 Z2304 45),(R Z6930 u16 16),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3432⟩,⟨⟨Z384,Z4897,Z384,Z384⟩,⟨(R Z1434 u26 26),(R Z5569 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u113 Z2551 113),(R Z7327 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3641⟩,⟨⟨(R u109 Z657 109),(R (R Z5063 u78 78) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1850,(R (R Z5770 u96 96) u120 120),Z1850,Z1850⟩,Z2797,Z4016⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4537 u93 93) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R Z5262 u93 93),Z1027,Z1027⟩,⟨(R Z2202 u110 110),(R Z6540 u92 92),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u126 (R u94 Z3193 94) 126)⟩,⟨⟨Z247,(R Z4774 u96 96),Z247,Z247⟩,⟨Z1227,(R Z5453 u86 86),Z1227,Z1227⟩,⟨(R u45 Z2336 45),Z7087,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3467⟩,⟨⟨(R u65 Z434 65),Z4946,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1579,(R Z5665 u96 96),Z1579,Z1579⟩,⟨(R u113 Z2603 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3719⟩,⟨⟨Z756,(R (R Z5099 u78 78) u86 86),Z756,Z756⟩,⟨Z1887,Z5806,Z1887,Z1887⟩,Z2852,Z4104⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4580 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5298,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u107 Z2233 107),(R (R Z6769 u16 16) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3281 64)⟩,⟨⟨Z320,(R Z4823 u87 87),Z320,Z320⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (R Z5477 u86 86) u120 120),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u49 Z2490 49),(R Z7182 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3536⟩,⟨⟨(R u43 Z522 43),(R Z4976 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5698 u120 120),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2654,Z7489,Z2654,Z2654⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5144 u78 78) u93 93) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u102 Z1994 102) u110 110),Z5854,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,(R (R Z2972 u26 26) u62 62),(R (R Z4174 u78 78) u120 120)⟩⟩,⟨⟨⟨Z162,(R Z4694 u120 120),Z162,Z162⟩,⟨Z1151,(R Z5324 u86 86),Z1151,Z1151⟩,⟨(R u43 Z2251 43),Z6863,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3352⟩,⟨⟨Z359,(R Z4863 u96 96),Z359,Z359⟩,⟨Z1385,(R (R Z5522 u87 87) u96 96),Z1385,Z1385⟩,⟨(R u113 Z2518 113),(R Z7304 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩,⟨⟨(R Z587 u16 16),(R Z5018 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u102 Z1769 102),(R Z5740 u93 93),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2708 113),(R Z7760 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3848⟩,⟨⟨Z941,(R Z5177 u78 78),Z941,Z941⟩,⟨Z2054,(R Z6064 u92 92),Z2054,Z2054⟩,(R u107 Z3028 107),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4478,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R Z5223 u87 87),Z1003,Z1003⟩,⟨Z2102,Z6406,Z2102,Z2102⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u1 Z195 1),Z4748,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1209,(R (R (R Z5421 u86 86) u87 87) u96 96),Z1209,Z1209⟩,⟨(R u45 Z2309 45),Z6963,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3439⟩,⟨⟨Z393,(R (R Z4911 u78 78) u96 96),Z393,Z393⟩,⟨Z1477,(R (R Z5577 u87 87) u120 120),Z1477,Z1477⟩,⟨(R u113 Z2555 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩,⟨⟨(R Z693 u16 16),(R (R Z5069 u78 78) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1858,(R (R Z5775 u96 96) u120 120),Z1858,Z1858⟩,Z2810,(R Z4036 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4552 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u92 92),(R Z5267 u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z2206 u110 110),Z6696,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3237⟩,⟨⟨Z268,Z4790,Z268,Z268⟩,⟨(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),(R (R Z5459 u86 86) u93 93),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7120,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3493⟩,⟨⟨Z472,(R Z4954 u86 86),Z472,Z472⟩,⟨Z1583,(R Z5669 u96 96),Z1583,Z1583⟩,⟨(R u113 Z2614 113),(R Z7379 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3733⟩,⟨⟨Z773,(R (R (R Z5105 u78 78) u87 87) u96 96),Z773,Z773⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5813 u120 120),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u64 Z2858 64),Z4112⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4660 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R Z5303 u120 120),Z1101,Z1101⟩,⟨(R u107 Z2238 107),(R Z6777 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3317⟩,⟨⟨Z331,Z4844,Z331,Z331⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5491 u86 86),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u49 Z2502 49),Z7202,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3553⟩,⟨⟨(R u107 Z548 107),Z5001,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u64 Z1643 64),(R Z5704 u120 120),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2670,Z7570,Z2670,Z2670⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5150 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2017,Z5861,Z2017,Z2017⟩,(R u126 (R u90 Z2985 90) 126),(R Z4186 u78 78)⟩⟩,⟨⟨⟨Z166,Z4700,Z166,Z166⟩,⟨Z1157,(R Z5359 u120 120),Z1157,Z1157⟩,⟨(R u107 Z2271 107),Z6872,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3384⟩,⟨⟨Z366,(R Z4872 u120 120),Z366,Z366⟩,⟨(R Z1409 u92 92),(R (R Z5537 u87 87) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2523 49),(R Z7309 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩,⟨⟨Z593,(R Z5038 u120 120),Z593,Z593⟩,⟨Z1784,(R Z5746 u93 93),Z1784,Z1784⟩,(R u113 Z2720 113),Z3866⟩,⟨⟨Z959,(R Z5182 u78 78),Z959,Z959⟩,⟨Z2058,(R Z6132 u92 92),Z2058,Z2058⟩,(R u107 Z3037 107),(R (R Z4316 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4499 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,(R Z5232 u87 87),Z1008,Z1008⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6426,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3124 45)⟩,⟨⟨(R u65 Z221 65),(R (R Z4754 u78 78) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1215,(R (R Z5426 u86 86) u87 87),Z1215,Z1215⟩,⟨(R u109 Z2322 109),(R Z6997 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3455⟩,⟨⟨Z397,(R Z4920 u78 78),Z397,Z397⟩,⟨(R Z1490 u30 30),(R (R Z5583 u87 87) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2575,(R Z7339 u16 16),Z2575,Z2575⟩,Z3683⟩,⟨⟨Z724,(R (R Z5078 u78 78) u96 96),Z724,Z724⟩,⟨Z1876,(R Z5780 u96 96),Z1876,Z1876⟩,(R (R Z2835 u87 87) u120 120),(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4564 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R Z5272 u96 96),Z1042,Z1042⟩,⟨(R u43 Z2224 43),Z6742,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u102 Z277 102),(R Z4806 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1275 u26 26),(R (R Z5464 u86 86) u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7149,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3500⟩,⟨⟨(R u90 Z499 90),(R Z4961 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1587,Z5679,Z1587,Z1587⟩,⟨Z2645,(R Z7388 u16 16),Z2645,Z2645⟩,Z3759⟩,⟨⟨Z808,(R (R Z5127 u78 78) u93 93),Z808,Z808⟩,⟨(R u102 Z1976 102),Z5840,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u49 Z2898 49),(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4674,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,(R Z5309 u120 120),Z1108,Z1108⟩,⟨Z2242,(R Z6819 u92 92),Z2242,Z2242⟩,Z3321⟩,⟨⟨Z348,(R (R Z4849 u93 93) u96 96),Z348,Z348⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5498 u86 86),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u113 Z2509 113),(R Z7293 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3560⟩,⟨⟨(R u107 Z558 107),(R (R Z5008 u93 93) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5711 u93 93) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2677 u120 120),Z7618,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3817⟩,⟨⟨Z883,(R (R Z5154 u78 78) u96 96),Z883,Z883⟩,⟨Z2022,(R Z5870 u120 120),Z2022,Z2022⟩,(R u126 (R u90 Z2990 90) 126),Z4234⟩⟩,⟨⟨⟨Z178,(R Z4710 u120 120),Z178,Z178⟩,⟨Z1167,(R (R Z5378 u96 96) u120 120),Z1167,Z1167⟩,⟨(R u107 Z2275 107),(R Z6919 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3393⟩,⟨⟨(R Z375 u16 16),Z4886,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1419,(R (R Z5542 u87 87) u96 96),Z1419,Z1419⟩,⟨(R u49 Z2527 49),(R Z7315 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3618⟩,⟨⟨(R Z615 u92 92),Z5044,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1827 107),(R Z5754 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2734,Z3881⟩,⟨⟨(R Z984 u87 87),(R (R Z5187 u78 78) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2068,(R Z6236 u16 16),Z2068,Z2068⟩,Z3052,(R (R Z4332 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4368 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z991,Z5207,Z991,Z991⟩,⟨(R u102 Z2079 102),(R Z6264 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z3067⟩,⟨⟨Z187,Z4728,Z187,Z187⟩,⟨Z1201,Z5405,Z1201,Z1201⟩,⟨(R u45 Z2299 45),(R Z6926 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩,⟨⟨Z381,Z4893,Z381,Z381⟩,⟨Z1431,(R (R Z5548 u87 87) u96 96),Z1431,Z1431⟩,⟨(R u49 Z2532 49),(R Z7324 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3635⟩,⟨⟨(R u45 Z625 45),(R Z5051 u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1844,(R Z5760 u96 96),Z1844,Z1844⟩,Z2787,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4516 u93 93) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1021,Z5255,Z1021,Z1021⟩,⟨Z2177,(R Z6454 u92 92),Z2177,Z2177⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z237 65),(R (R Z4764 u78 78) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1220,(R Z5449 u86 86),Z1220,Z1220⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7056 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3463⟩,⟨⟨Z406,(R Z4937 u86 86),Z406,Z406⟩,⟨Z1576,(R Z5660 u93 93),Z1576,Z1576⟩,⟨(R u49 Z2588 49),(R Z7348 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3710⟩,⟨⟨Z750,(R (R (R Z5092 u78 78) u86 86) u96 96),Z750,Z750⟩,⟨Z1884,Z5802,Z1884,Z1884⟩,(R u64 Z2845 64),Z4088⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4574 u96 96) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z5282,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u107 Z2229 107),(R Z6766 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3272 64)⟩,⟨⟨Z309,(R Z4820 u87 87),Z309,Z309⟩,⟨(R Z1306 u93 93),(R (R Z5470 u86 86) u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2483 u110 110),(R Z7177 u16 16),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3522⟩,⟨⟨(R u43 Z516 43),(R (R Z4969 u87 87) u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1617,(R Z5694 u120 120),Z1617,Z1617⟩,⟨Z2651,(R Z7424 u92 92),Z2651,Z2651⟩,Z3764⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5137 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z5849 u120 120),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,(R (R Z2968 u26 26) u62 62),(R Z4170 u78 78)⟩⟩,⟨⟨⟨Z159,Z4684,Z159,Z159⟩,⟨(R Z1119 u30 30),(R Z5321 u86 86),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u43 Z2247 43),(R Z6842 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3328⟩,⟨⟨Z353,(R Z4859 u96 96),Z353,Z353⟩,⟨Z1365,(R (R Z5505 u86 86) u120 120),Z1365,Z1365⟩,⟨(R u113 Z2514 113),(R Z7300 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3585⟩,⟨⟨Z579,(R Z5015 u96 96),Z579,Z579⟩,⟨Z1755,(R Z5724 u93 93),Z1755,Z1755⟩,⟨(R u49 Z2692 49),(R Z7648 u92 92),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3842⟩,⟨⟨(R Z907 u26 26),(R Z5173 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,(R u43 Z3009 43),(R Z4240 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4420 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R Z5218 u86 86) u120 120),Z999,Z999⟩,⟨(R u102 Z2088 102),Z6320,(R u102 Z2088 102),(R u102 Z2088 102)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z192,Z4745,Z192,Z192⟩,⟨Z1205,(R Z5412 u120 120),Z1205,Z1205⟩,⟨(R u45 Z2306 45),(R Z6936 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3433⟩,⟨⟨Z387,(R Z4898 u120 120),Z387,Z387⟩,⟨(R Z1435 u26 26),(R Z5572 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2552 113),(R Z7328 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3652⟩,⟨⟨(R u109 Z659 109),(R Z5064 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1852,(R Z5771 u96 96),Z1852,Z1852⟩,Z2803,Z4026⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4539 u93 93) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,(R Z5263 u93 93),Z1028,Z1028⟩,⟨(R Z2203 u110 110),Z6624,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u126 (R u94 Z3202 94) 126)⟩,⟨⟨Z249,(R Z4780 u120 120),Z249,Z249⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z5454 u86 86) u93 93) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7095,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3488⟩,⟨⟨(R u65 Z437 65),(R Z4948 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1580,(R Z5666 u96 96),Z1580,Z1580⟩,⟨(R u113 Z2604 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3721⟩,⟨⟨Z758,(R (R Z5101 u78 78) u86 86),Z758,Z758⟩,⟨Z1888,(R Z5807 u120 120),Z1888,Z1888⟩,Z2853,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4588 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,(R Z5299 u120 120),Z1096,Z1096⟩,⟨(R u107 Z2234 107),(R Z6772 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 Z3282 64)⟩,⟨⟨Z321,(R Z4825 u87 87),Z321,Z321⟩,⟨(R u90 Z1341 90),(R Z5478 u86 86),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u49 Z2493 49),(R Z7183 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3540⟩,⟨⟨(R u43 Z531 43),(R Z4992 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z5699,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨Z2663,(R Z7525 u92 92),Z2663,Z2663⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5145 u78 78) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u102 Z1995 102) u110 110),Z5856,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,(R u126 Z2973 126),(R (R Z4176 u78 78) u120 120)⟩⟩,⟨⟨⟨Z163,(R Z4695 u120 120),Z163,Z163⟩,⟨Z1152,(R Z5326 u86 86),Z1152,Z1152⟩,⟨(R u43 Z2252 43),Z6869,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3357⟩,⟨⟨Z360,(R (R Z4864 u96 96) u120 120),Z360,Z360⟩,⟨Z1397,(R (R Z5528 u87 87) u120 120),Z1397,Z1397⟩,⟨(R u113 Z2520 113),(R Z7305 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3594⟩,⟨⟨(R Z588 u16 16),(R Z5020 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u102 Z1774 102),(R Z5742 u93 93),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2714 113),(R Z7761 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3849⟩,⟨⟨Z954,(R Z5178 u78 78),Z954,Z954⟩,⟨Z2055,Z6072,Z2055,Z2055⟩,(R u107 Z3031 107),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R (R Z5224 u87 87) u93 93),Z1004,Z1004⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6410 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3105⟩,⟨⟨(R u1 Z199 1),Z4750,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1210,(R (R Z5422 u86 86) u87 87),Z1210,Z1210⟩,⟨(R u45 Z2310 45),(R Z6972 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3451⟩,⟨⟨Z394,(R Z4916 u78 78),Z394,Z394⟩,⟨(R Z1487 u30 30),(R Z5578 u87 87),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2556 113),(R Z7336 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3660⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5070 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1859,(R Z5776 u96 96),Z1859,Z1859⟩,Z2827,Z4046⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4554 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u92 92),(R Z5268 u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u43 Z2214 43),(R Z6715 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z270 u38 38),(R (R Z4799 u86 86) u87 87),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z5460 u86 86) u93 93) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7129 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3495⟩,⟨⟨(R Z483 u26 26),(R (R Z4955 u86 86) u93 93),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1584,(R Z5671 u96 96),Z1584,Z1584⟩,⟨(R u113 Z2616 113),(R Z7381 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3737⟩,⟨⟨Z774,(R (R Z5110 u78 78) u87 87),Z774,Z774⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5815,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2859,Z4118⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4664,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,Z5304,Z1102,Z1102⟩,⟨(R u107 Z2239 107),Z6787,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3318⟩,⟨⟨Z333,(R Z4845 u120 120),Z333,Z333⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z5494 u86 86),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u49 Z2505 49),Z7216,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3555⟩,⟨⟨(R u107 Z551 107),(R (R Z5002 u93 93) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5706,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2674,Z7573,Z2674,Z2674⟩,Z3800⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5151 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2018,(R Z5863 u120 120),Z2018,Z2018⟩,Z2986,(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z167,Z4706,Z167,Z167⟩,⟨Z1160,Z5360,Z1160,Z1160⟩,⟨(R u107 Z2272 107),(R Z6901 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3385⟩,⟨⟨Z369,Z4873,Z369,Z369⟩,⟨(R Z1410 u92 92),(R (R (R Z5538 u87 87) u93 93) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2524 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨Z602,Z5039,Z602,Z602⟩,⟨(R u43 Z1789 43),(R (R Z5747 u93 93) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2725 113),Z3868⟩,⟨⟨Z960,(R (R Z5183 u78 78) u120 120),Z960,Z960⟩,⟨Z2059,Z6140,Z2059,Z2059⟩,(R u107 Z3041 107),(R (R Z4329 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4500 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R Z5234 u87 87),Z1009,Z1009⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6430,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u65 Z225 65),(R (R Z4757 u78 78) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1216,(R (R (R Z5427 u86 86) u87 87) u120 120),Z1216,Z1216⟩,⟨(R u109 Z2323 109),(R Z7037 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3456⟩,⟨⟨Z398,(R Z4927 u96 96),Z398,Z398⟩,⟨Z1572,(R Z5585 u87 87),Z1572,Z1572⟩,⟨(R u49 Z2576 49),(R Z7341 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3684⟩,⟨⟨(R Z746 u16 16),(R Z5083 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1878,(R Z5782 u96 96),Z1878,Z1878⟩,(R (R Z2836 u87 87) u120 120),Z4076⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4566 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R (R Z5273 u96 96) u120 120),Z1044,Z1044⟩,⟨(R u43 Z2225 43),(R Z6748 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3263⟩,⟨⟨(R u102 Z286 102),(R (R Z4809 u86 86) u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1276 u26 26),(R (R Z5466 u86 86) u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2435,(R Z7173 u16 16),Z2435,Z2435⟩,Z3505⟩,⟨⟨(R u90 Z501 90),(R (R Z4962 u86 86) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1588,(R Z5689 u120 120),Z1588,Z1588⟩,⟨Z2646,(R Z7390 u16 16),Z2646,Z2646⟩,Z3760⟩,⟨⟨Z810,(R (R Z5128 u78 78) u96 96),Z810,Z810⟩,⟨(R u102 Z1981 102),Z5842,(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R u49 Z2902 49),(R (R Z4148 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,Z5311,Z1111,Z1111⟩,⟨(R u43 Z2243 43),Z6821,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3324⟩,⟨⟨(R Z349 u87 87),(R Z4854 u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1360,(R (R Z5499 u86 86) u120 120),Z1360,Z1360⟩,⟨(R u113 Z2510 113),(R Z7294 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3561⟩,⟨⟨Z559,(R Z5009 u93 93),Z559,Z559⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5712 u93 93) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2679 u120 120),Z7624,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3823⟩,⟨⟨Z895,(R (R Z5156 u78 78) u96 96),Z895,Z895⟩,⟨Z2028,Z5903,Z2028,Z2028⟩,(R u126 (R u90 Z2991 90) 126),Z4236⟩⟩,⟨⟨⟨Z181,(R Z4711 u120 120),Z181,Z181⟩,⟨Z1169,(R Z5379 u96 96),Z1169,Z1169⟩,⟨(R u107 Z2276 107),(R Z6920 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3394⟩,⟨⟨(R Z377 u16 16),Z4888,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1420,(R (R Z5544 u87 87) u96 96),Z1420,Z1420⟩,⟨(R u49 Z2528 49),(R Z7318 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3619⟩,⟨⟨(R Z616 u92 92),Z5046,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u107 Z1828 107),(R Z5755 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2755 u38 38) u62 62),Z3882⟩,⟨⟨(R Z985 u87 87),(R (R Z5189 u78 78) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2069,(R Z6242 u16 16),Z2069,Z2069⟩,Z3056,(R Z4352 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4380 u87 87) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,(R (R Z5208 u86 86) u87 87),Z992,Z992⟩,⟨Z2082,(R Z6269 u16 16),Z2082,Z2082⟩,(R u64 Z3070 64)⟩,⟨⟨Z188,(R Z4736 u86 86),Z188,Z188⟩,⟨Z1202,(R Z5408 u120 120),Z1202,Z1202⟩,⟨(R u45 Z2300 45),(R Z6927 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3418⟩,⟨⟨Z382,(R Z4894 u120 120),Z382,Z382⟩,⟨Z1432,(R (R Z5550 u87 87) u96 96),Z1432,Z1432⟩,⟨(R u113 Z2549 113),(R Z7325 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3637⟩,⟨⟨(R u45 Z628 45),(R Z5053 u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1847,(R Z5768 u96 96),Z1847,Z1847⟩,Z2795,Z3976⟩⟩,⟨⟨⟨Z35,(R Z4532 u93 93),Z35,Z35⟩,⟨Z1022,Z5257,Z1022,Z1022⟩,⟨Z2178,(R Z6456 u92 92),Z2178,Z2178⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z239 65),(R Z4765 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1221,(R (R Z5450 u86 86) u120 120),Z1221,Z1221⟩,⟨(R u45 Z2330 45),(R (R Z7058 u16 16) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464⟩,⟨⟨(R u1 Z414 1),(R Z4942 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1577,(R Z5662 u93 93),Z1577,Z1577⟩,⟨(R u49 Z2591 49),(R (R Z7355 u16 16) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3715⟩,⟨⟨Z752,(R (R Z5097 u78 78) u86 86),Z752,Z752⟩,⟨Z1885,(R Z5803 u120 120),Z1885,Z1885⟩,Z2847,Z4100⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4576 u96 96) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5294 u120 120),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u107 Z2230 107),(R Z6767 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3273 64)⟩,⟨⟨Z310,(R Z4821 u87 87),Z310,Z310⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R Z5472 u86 86) u96 96),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R (R Z2484 u110 110) u128 128),(R (R Z7178 u16 16) u92 92),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3528⟩,⟨⟨(R u43 Z519 43),(R Z4974 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z5695,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨Z2652,Z7426,Z2652,Z2652⟩,Z3765⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R (R Z5138 u78 78) u93 93) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R (R u102 Z1991 102) u110 110),Z5851,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,(R Z2970 u26 26),(R Z4171 u78 78)⟩⟩,⟨⟨⟨Z160,Z4692,Z160,Z160⟩,⟨Z1149,(R Z5322 u86 86),Z1149,Z1149⟩,⟨(R u43 Z2249 43),(R Z6843 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3339⟩,⟨⟨Z354,(R Z4861 u96 96),Z354,Z354⟩,⟨Z1375,(R Z5507 u86 86),Z1375,Z1375⟩,⟨(R u113 Z2515 113),(R Z7301 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3587⟩,⟨⟨Z581,(R Z5016 u96 96),Z581,Z581⟩,⟨(R Z1756 u38 38),(R Z5738 u93 93),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2693 49),(R Z7650 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3843⟩,⟨⟨(R Z932 u86 86),(R (R Z5174 u78 78) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2046,Z6009,Z2046,Z2046⟩,(R u43 Z3016 43),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4472 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,(R Z5219 u86 86),Z1000,Z1000⟩,⟨(R u102 Z2090 102),Z6350,(R u102 Z2090 102),(R u102 Z2090 102)⟩,(R Z3102 u92 92)⟩,⟨⟨Z193,Z4746,Z193,Z193⟩,⟨Z1206,(R Z5414 u120 120),Z1206,Z1206⟩,⟨(R u45 Z2307 45),Z6938,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3434⟩,⟨⟨Z390,(R Z4900 u120 120),Z390,Z390⟩,⟨(R Z1437 u26 26),(R (R Z5573 u87 87) u120 120),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u113 Z2553 113),(R Z7330 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3653⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5067 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1853,(R Z5773 u96 96),Z1853,Z1853⟩,Z2806,Z4028⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4540 u93 93) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R (R Z5264 u93 93) u120 120),Z1031,Z1031⟩,⟨(R Z2204 u110 110),Z6648,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩,⟨⟨Z258,Z4781,Z258,Z258⟩,⟨(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),(R (R Z5455 u86 86) u93 93),(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7108 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3489⟩,⟨⟨Z459,Z4951,Z459,Z459⟩,⟨Z1581,(R Z5667 u96 96),Z1581,Z1581⟩,⟨(R u113 Z2605 113),(R Z7377 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3722⟩,⟨⟨Z764,(R (R Z5103 u78 78) u87 87),Z764,Z764⟩,⟨Z1889,Z5810,Z1889,Z1889⟩,(R u64 Z2854 64),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4608 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,Z5300,Z1098,Z1098⟩,⟨(R u107 Z2236 107),(R Z6773 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z323,(R Z4839 u96 96),Z323,Z323⟩,⟨(R u90 Z1342 90),(R Z5480 u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u49 Z2495 49),(R Z7184 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3543⟩,⟨⟨(R u107 Z545 107),(R Z4998 u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u64 Z1632 64),Z5701,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2668,(R Z7526 u92 92),Z2668,Z2668⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5147 u78 78) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1996,(R Z5857 u120 120),Z1996,Z1996⟩,(R u126 (R u90 Z2979 90) 126),(R Z4178 u78 78)⟩⟩,⟨⟨⟨Z164,(R Z4696 u120 120),Z164,Z164⟩,⟨Z1153,(R Z5335 u87 87),Z1153,Z1153⟩,⟨(R u107 Z2269 107),Z6870,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3359⟩,⟨⟨Z363,(R Z4865 u96 96),Z363,Z363⟩,⟨Z1398,(R Z5529 u87 87),Z1398,Z1398⟩,⟨(R u113 Z2521 113),(R Z7307 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩,⟨⟨(R Z590 u16 16),(R Z5025 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u102 Z1775 102),(R (R Z5743 u93 93) u120 120),(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R u113 Z2718 113),Z3854⟩,⟨⟨Z957,(R (R Z5179 u78 78) u120 120),Z957,Z957⟩,⟨Z2056,Z6118,Z2056,Z2056⟩,(R u107 Z3033 107),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4497 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R (R Z5225 u87 87) u96 96),Z1006,Z1006⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6418,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u1 Z205 1),(R Z4751 u78 78),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1211,(R (R Z5424 u86 86) u87 87),Z1211,Z1211⟩,⟨(R u45 Z2311 45),Z6974,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3452⟩,⟨⟨Z395,(R (R Z4917 u78 78) u120 120),Z395,Z395⟩,⟨(R Z1488 u30 30),(R Z5580 u87 87),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2557 113),(R Z7337 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3680⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5072 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1862,(R Z5778 u96 96),Z1862,Z1862⟩,Z2830,Z4048⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4556 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u92 92),(R Z5270 u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u43 Z2222 43),Z6725,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z272 u38 38),(R (R Z4802 u86 86) u93 93),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1254,(R (R Z5461 u86 86) u93 93),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7131 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3496⟩,⟨⟨(R u90 Z488 90),(R (R Z4956 u86 86) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1585,Z5675,Z1585,Z1585⟩,⟨(R u113 Z2617 113),(R Z7383 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩,⟨⟨Z775,(R (R (R Z5111 u78 78) u87 87) u120 120),Z775,Z775⟩,⟨(R u102 Z1972 102),Z5838,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2863,Z4120⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,Z5306,Z1105,Z1105⟩,⟨(R u107 Z2240 107),Z6800,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3319⟩,⟨⟨Z335,Z4846,Z335,Z335⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R Z5495 u86 86) u120 120),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u113 Z2506 113),(R Z7228 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3557⟩,⟨⟨(R u107 Z556 107),(R Z5006 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5708 u93 93) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2675 u120 120),(R Z7592 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3810⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5152 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2020,(R Z5865 u120 120),Z2020,Z2020⟩,(R u90 Z2987 90),(R Z4214 u96 96)⟩⟩,⟨⟨⟨Z172,Z4708,Z172,Z172⟩,⟨Z1164,Z5362,Z1164,Z1164⟩,⟨(R u107 Z2273 107),(R Z6917 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3390⟩,⟨⟨Z372,Z4875,Z372,Z372⟩,⟨(R Z1411 u92 92),(R (R Z5539 u87 87) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2525 49),(R Z7313 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩,⟨⟨(R Z612 u92 92),Z5042,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z5749 u93 93) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2726 113),Z3875⟩,⟨⟨Z970,(R Z5184 u78 78),Z970,Z970⟩,⟨Z2066,Z6182,Z2066,Z2066⟩,(R u107 Z3042 107),(R (R Z4330 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4504,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1016,(R Z5247 u93 93),Z1016,Z1016⟩,⟨Z2155,Z6434,Z2155,Z2155⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u65 Z226 65),(R (R Z4758 u78 78) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1217,(R (R Z5428 u86 86) u87 87),Z1217,Z1217⟩,⟨(R u109 Z2324 109),(R Z7053 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3458⟩,⟨⟨Z399,Z4932,Z399,Z399⟩,⟨Z1573,(R (R Z5653 u93 93) u96 96),Z1573,Z1573⟩,⟨(R u49 Z2579 49),(R (R Z7343 u16 16) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3688⟩,⟨⟨(R Z747 u16 16),(R (R Z5084 u78 78) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1879,(R (R Z5783 u96 96) u120 120),Z1879,Z1879⟩,(R u64 Z2842 64),(R Z4080 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4568 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,(R Z5274 u96 96),Z1065,Z1065⟩,⟨(R u107 Z2226 107),Z6758,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3269 64)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4810 u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1278 u26 26),(R (R Z5467 u86 86) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2457 u16 16),(R Z7174 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3506⟩,⟨⟨(R u90 Z505 90),(R Z4963 u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1589,Z5690,Z1589,Z1589⟩,⟨Z2647,(R Z7393 u16 16),Z2647,Z2647⟩,Z3761⟩,⟨⟨Z812,(R Z5133 u78 78),Z812,Z812⟩,⟨(R u102 Z1982 102),(R Z5843 u120 120),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2942,(R (R Z4150 u78 78) u96 96)⟩⟩,⟨⟨⟨Z139,Z4676,Z139,Z139⟩,⟨Z1114,(R Z5315 u86 86),Z1114,Z1114⟩,⟨(R u43 Z2244 43),Z6823,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3325⟩,⟨⟨(R Z350 u87 87),(R (R Z4855 u93 93) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1361,(R Z5500 u86 86),Z1361,Z1361⟩,⟨(R u113 Z2511 113),(R Z7295 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩,⟨⟨Z565,(R Z5011 u93 93),Z565,Z565⟩,⟨Z1731,(R (R (R Z5713 u93 93) u96 96) u120 120),Z1731,Z1731⟩,⟨(R Z2680 u120 120),(R Z7644 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3825⟩,⟨⟨(R Z904 u26 26),(R (R Z5161 u78 78) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2032,Z5978,Z2032,Z2032⟩,(R u90 Z2992 90),(R Z4237 u120 120)⟩⟩,⟨⟨⟨Z184,(R Z4712 u120 120),Z184,Z184⟩,⟨Z1170,Z5387,Z1170,Z1170⟩,⟨(R u107 Z2277 107),(R Z6921 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3395⟩,⟨⟨(R Z378 u16 16),Z4889,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1421,(R (R Z5545 u87 87) u96 96),Z1421,Z1421⟩,⟨(R u49 Z2529 49),(R Z7320 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩,⟨⟨(R Z617 u92 92),(R Z5047 u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1837,(R Z5756 u96 96),Z1837,Z1837⟩,(R Z2756 u62 62),Z3883⟩,⟨⟨Z986,(R Z5191 u78 78),Z986,Z986⟩,⟨(R Z2075 u38 38),(R Z6244 u16 16),(R Z2075 u38 38),(R Z2075 u38 38)⟩,Z3061,(R (R Z4354 u86 86) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22809 ok22809)
