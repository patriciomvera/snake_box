import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s24247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 1116979577060327454) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 6567806579146423091212) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579048063144) (lf 936852081955274808) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 110512261243017) (lf 810737553727979550) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049810447) (lf 1080980466318442580) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297862) (lf 801722100888240148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419314385)) (node (node (lf 936828446616682632) (lf 7527172381168909221904) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 122606955397162) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777863) (lf 90167201693732) (lf 1777863) (lf 1777863)) (lf 1153058410315186392)) (node (node (lf 87421577519247) (lf 92365419511836) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 5239505895649074839560) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 855777394937020458) (lf 1892581) (lf 1892581)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 9372026945722454507560) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560226109437932765320) (lf 1098955282677366796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574767) (lf 1153052355081388088) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5167521805) (lf 918841538581725238) (lf 5167521805) (lf 5167521805)) (node (lf 3288719401) (lf 116007872430092) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395921) (lf 1098959680723943444) (lf 53331750395921) (lf 53331750395921)) (lf 16712114419)) (node (node (lf 83418980840616371454885892) (lf 918817891967795224) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772796967) (lf 116011093688368) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 1044925280752042020) (lf 6510288969) (lf 6510288969)) (lf 115457138711704186097745982)) (node (node (lf 794655) (lf 954862082686615580) (lf 794655) (lf 794655)) (node (lf 140200551833775) (lf 747672308692598792) (lf 140200551833775) (lf 140200551833775)) (node (lf 7315726437) (lf 114354578456624) (lf 7315726437) (lf 7315726437)) (lf 3506487))) (node (node (node (lf 1006706695) (lf 89619862126608) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 927840485727911988) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947140) (lf 882782500026875916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485231) (lf 1071960072790048828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96216999387271) (lf 131952334995552) (lf 96216999387271) (lf 96216999387271)) (node (lf 11289920813158069854242) (lf 122605479493652) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 132505178546321) (lf 765702099828031524) (lf 132505178546321) (lf 132505178546321)) (lf 8523817079)) (node (node (lf 10671562903) (lf 7379508360984463310872) (lf 10671562903) (lf 10671562903)) (node (lf 3825655849) (lf 950363986925699122) (lf 3825655849) (lf 3825655849)) (node (lf 1007691) (lf 1071947978161717286) (lf 1007691) (lf 1007691)) (lf 8658083937)) (node (node (lf 1400995) (lf 1144024264971190300) (lf 1400995) (lf 1400995)) (node (lf 11806492702015303909424) (lf 1044909887320424456) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 16040927463) (lf 107759387836464) (lf 16040927463) (lf 16040927463)) (lf 3408201))) (node (node (node (lf 79791760605869319544422404) (lf 107214061027356) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315365937) (lf 1080973869248675912) (lf 7315365937) (lf 7315365937)) (node (lf 990904631520952460) (lf 6272631656766815633428) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856913457)) (node (node (lf 3288473615) (lf 900799095143366672) (lf 3288473615) (lf 3288473615)) (node (lf 64325255864371) (lf 1044951123033391140) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771141) (lf 1044925280483147812) (lf 134704738771141) (lf 134704738771141)) (lf 113643749955258445950943320)) (node (node (lf 972861642219094152) (lf 819741997224149020) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685041835) (lf 140752454680632) (lf 12685041835) (lf 12685041835)) (node (lf 6241820749) (lf 1098971775351783466) (lf 6241820749) (lf 6241820749)) (lf 3293449)) (node (node (lf 100617059377319) (lf 1144046255204073500) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 666609713886167052) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 936846584397103154) (lf 136905372803303) (lf 136905372803303)) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 8855220874082240544808) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135164195684672269221896) (lf 7674611223571009454092) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052578913616040) (lf 1153024867290284088) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7379454317793767399556) (lf 89620801650718) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105015105904807) (lf 1117024657037197408) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092016033906830) (lf 81371108605972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140753663492304)) (node (node (lf 114358941221000) (lf 8855355968876922372112) (lf 114358941221000) (lf 114358941221000)) (node (lf 99517816152213) (lf 950367284923760682) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023635) (lf 7010609514903689986084) (lf 2023635) (lf 2023635)) (lf 17248985309)) (node (node (lf 999903581552459918) (lf 810743593928343580) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 639585917098639368) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1098971775352274986) (lf 1876131) (lf 1876131)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 918829987938271278) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 9002812825677532119052) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567834670) (lf 855787290541670460) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 79174300680324) (lf 918844288233209928) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695688745) (lf 1004407179904008204) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843385361) (lf 9445588731040941719572) (lf 62127843385361) (lf 62127843385361)) (lf 16443662517)) (node (node (lf 117108257235077) (lf 1080947480969052184) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 116012436029488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 9445831934216913190948) (lf 8120901657) (lf 8120901657)) (lf 141304358953151)) (node (node (lf 237585) (lf 1144013269854748700) (lf 237585) (lf 237585)) (node (lf 4228358201) (lf 765686707202113544) (lf 4228358201) (lf 4228358201)) (node (lf 7852564549) (lf 134148203675696) (lf 7852564549) (lf 7852564549)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 878297595049787416) (lf 9597689991) (lf 9597689991)) (node (lf 3288686605) (lf 1116991671688233012) (lf 3288686605) (lf 3288686605)) (node (lf 100344827939109294114897932) (lf 9445831921022773657612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773255855) (lf 1044949470007853136) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198713999) (lf 139648916504672) (lf 113811198713999) (lf 113811198713999)) (node (lf 12282405043) (lf 950352990869733412) (lf 12282405043) (lf 12282405043)) (node (lf 696403) (lf 7010528450110397169700) (lf 696403) (lf 696403)) (lf 17114800375)) (node (node (lf 12282159251) (lf 9150404799263056248856) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 1099000916571226162) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810643) (lf 7674692302657953431590) (lf 1810643) (lf 1810643)) (lf 8657969249)) (node (node (lf 88255274414891845003001860) (lf 1144026463994478620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 7674692286165279014920) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 1071971067906097200) (lf 16577847527) (lf 16577847527)) (lf 3440973))) (node (node (node (lf 92918464454791) (lf 112163272884252) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315169293) (lf 8855365009061525962828) (lf 7315169293) (lf 7315169293)) (node (lf 61028331806735) (lf 6936714443421567451156) (lf 61028331806735) (lf 61028331806735)) (lf 62129722695761)) (node (node (lf 26939175837705) (lf 79171279880208) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 1071979317867429924) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 801730897383931940) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 113643749955258445145505848)) (node (node (lf 118757524668552) (lf 954849988058529820) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819194011) (lf 122608163848252) (lf 12819194011) (lf 12819194011)) (node (lf 1810645) (lf 9002812842170206535722) (lf 1810645) (lf 1810645)) (lf 3391773)) (node (node (lf 127005875314855) (lf 783713203023888414) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302198343) (lf 666609717912698892) (lf 5302198343) (lf 5302198343)) (node (lf 128108608430249) (lf 9002857882564526833714) (lf 128108608430249) (lf 128108608430249)) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 819747497601056808) (lf 31339370061861) (lf 31339370061861)) (node (lf 119311039013061) (lf 801717702841729036) (lf 119311039013061) (lf 119311039013061)) (node (lf 15772246187) (lf 107759387836472) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 1144021519011135528) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 950349690455752712) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434573) (lf 801722101290909716) (lf 62127843434573) (lf 62127843434573)) (lf 16577880243)) (node (node (lf 10134659219) (lf 1116971880478933008) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 122606955888682) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826967) (lf 846766897147379748) (lf 1826967) (lf 1826967)) (lf 17181868252)) (node (node (lf 2080612369) (lf 95663954444316) (lf 2080612369) (lf 2080612369)) (node (lf 69823216672815) (lf 666607518889443336) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892515) (lf 846774590507466800) (lf 1892515) (lf 1892515)) (lf 3162419))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 92919873962120) (lf 8855392014166615818286) (lf 92919873962120) (lf 92919873962120)) (node (lf 13758980235) (lf 1098955282677432332) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 8781532987974186729532) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112159649513604) (lf 927853686511222860) (lf 112159649513604) (lf 112159649513604)) (node (lf 7583703081) (lf 1004396184921784334) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595533) (lf 1071938082557493268) (lf 132505178595533) (lf 132505178595533)) (lf 136905641205973)) (node (node (lf 954862087250813074) (lf 6641584554839210524696) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 855784546461073558) (lf 130856044576816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885001) (lf 936839987327270950) (lf 16711885001) (lf 16711885001)) (lf 1153061708313116862)) (node (node (lf 6509764625) (lf 1116992771199516700) (lf 6509764625) (lf 6509764625)) (node (lf 8657559609) (lf 74770549178376) (lf 8657559609) (lf 8657559609)) (node (lf 15638241445) (lf 936852081955274800) (lf 15638241445) (lf 15638241445)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 89620398997528) (lf 11208351879) (lf 11208351879)) (node (lf 7315218469) (lf 1080963973644025910) (lf 7315218469) (lf 7315218469)) (node (lf 121510062301381) (lf 846754799298150414) (lf 121510062301381) (lf 121510062301381)) (node (lf 9372026984762365821102) (lf 9445804936808404729936) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113810124955783) (lf 684626310076760080) (lf 113810124955783) (lf 113810124955783)) (node (lf 12282388627) (lf 950357388916310052) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 9002776810074652622884) (lf 1728659) (lf 1728659)) (lf 16577880247)) (node (node (lf 1253401) (lf 954846690329395224) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 122608163455032) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826971) (lf 801734195516145706) (lf 1826971) (lf 1826971)) (lf 17249018097)) (node (node (lf 1026919682362613922) (lf 1117005965339246620) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 97926681079912863791333380) (lf 9445579717244617195528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 1153049056546455600) (lf 15503777959) (lf 15503777959)) (lf 3440975))) (node (node (node (lf 110512261111943) (lf 10939531292) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189349415) (lf 1144026463994642508) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 9445471637450629873684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129454063665)) (node (node (lf 3288473609) (lf 6198817656675055681552) (lf 3288473609) (lf 3288473609)) (node (lf 64325524332597) (lf 1153044111160246308) (lf 64325524332597) (lf 64325524332597)) (node (lf 729159) (lf 801730900873592868) (lf 729159) (lf 729159)) (lf 141303956300009)) (node (node (lf 1302683) (lf 1144001175226662940) (lf 1302683) (lf 1302683)) (node (lf 103366039781530) (lf 116011630952516) (lf 103366039781530) (lf 103366039781530)) (node (lf 1040479) (lf 1098971775351849002) (lf 1040479) (lf 1040479)) (lf 3440927)) (node (node (lf 6715398561535624495238) (lf 7600959365160463040542) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893181639) (lf 6567779557548658819084) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 1044932977333436466) (lf 136904835899593) (lf 136904835899593)) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 9371873823335123632168) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 882782497342357516) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194637) (lf 1099005860212703288) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624500363) (lf 95668451147822) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 950340894631034892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 9445534687845413175316) (lf 53331750395977) (lf 53331750395977)) (lf 66528306045013)) (node (node (lf 7748434236364146507923) (lf 783709901133414424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 1153044111562899498) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002143725928598) (lf 9445588739837034741796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16376365244)) (node (node (lf 253977) (lf 819754091852234780) (lf 253977) (lf 253977)) (node (lf 12819226783) (lf 6936714436824497684488) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 1098976173398310960) (lf 1990851) (lf 1990851)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 127554691563656) (lf 1144009971320225838) (lf 127554691563656) (lf 127554691563656)) (node (lf 1679437) (lf 8560136003903971360780) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 8781587031169715273788) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87420906365067) (lf 113260637192270) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703081) (lf 950352989795991572) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595473) (lf 747687701855387684) (lf 132505178595473) (lf 132505178595473)) (lf 16443547829)) (node (node (lf 1237015) (lf 9150341748868272947224) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 140751649374256) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007709) (lf 846767993437749286) (lf 1007709) (lf 1007709)) (lf 70927023808609)) (node (node (lf 319523) (lf 954873077803057180) (lf 319523) (lf 319523)) (node (lf 1056829) (lf 1044909887320358920) (lf 1056829) (lf 1056829)) (node (lf 7449944167) (lf 1098981670956531760) (lf 7449944167) (lf 7449944167)) (lf 3293509))) (node (node (node (lf 1122313) (lf 89620801110044) (lf 1122313) (lf 1122313)) (node (lf 4094042149) (lf 918844281589432392) (lf 4094042149) (lf 4094042149)) (node (lf 990906280989769924) (lf 7231970431693979353102) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856946281) (lf 1153055653616320620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842271574514024582) (lf 756683904920027152) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482805) (lf 950362886474530852) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 846766893926055972) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9372063017957968363702)) (node (node (lf 3825410057) (lf 1143997876692320280) (lf 3825410057) (lf 3825410057)) (node (lf 94300641405253634983526424) (lf 14966161464) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 999920077649821850) (lf 882798990016774186) (lf 999920077649821850) (lf 999920077649821850)) (lf 3514795)) (node (node (lf 1368103) (lf 131948912312348) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 1098953083654602760) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642281) (lf 1153052355081388080) (lf 66528037642281) (lf 66528037642281)) (lf 3293521))) (node (node (node (lf 110511187370117) (lf 136350381572124) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060967) (lf 1080977167783559246) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967751) (lf 6936741465019331723284) (lf 131405666967751) (lf 131405666967751)) (lf 111225898279994892218925104)) (node (node (lf 114908697059469) (lf 783705506442493968) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661720085) (lf 122606686961702) (lf 33538661720085) (lf 33538661720085)) (node (lf 581655) (lf 855774093315080228) (lf 581655) (lf 581655)) (lf 141303956185305)) (node (node (lf 33537050976269) (lf 900812289282998300) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 134154579509356) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 8560136020396645777450) (lf 1826975) (lf 1826975)) (lf 3309861)) (node (node (lf 8486322024707295297670) (lf 927828391100006430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777927) (lf 738667311950757900) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803241) (lf 1153019369732538418) (lf 136905372803241) (lf 136905372803241)) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 1144001175227203614) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 765688906225369100) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 1044938474622779448) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454313395251101828) (lf 900809546275553310) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049777679) (lf 1117009263874277460) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 81367618945044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140753663541480)) (node (node (lf 936828446616682632) (lf 900799096754339856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593222676) (lf 950357389318963242) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2023641) (lf 1071946878650089508) (lf 2023641) (lf 2023641)) (lf 1153058410180968664)) (node (node (lf 105014032031887) (lf 1080956277062172700) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309039) (lf 630578717843881992) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 882798992701292586) (lf 1925349) (lf 1925349)) (lf 3424553))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 810743596881182766) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262138234951729288) (lf 1152998479011119116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856700463) (lf 1153055653616320568) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5167620109) (lf 100066497658934) (lf 5167620109) (lf 5167620109)) (node (lf 401455) (lf 122604942196748) (lf 401455) (lf 401455)) (node (lf 62127843418129) (lf 1153002877057695764) (lf 62127843418129) (lf 62127843418129)) (lf 136905641320661)) (node (node (lf 99516071190675) (lf 927825091356753944) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680295) (lf 122608163455024) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967257) (lf 1071946878650515492) (lf 8120967257) (lf 8120967257)) (lf 115457138711701987074490430)) (node (node (lf 1946361873) (lf 98962489376796) (lf 1946361873) (lf 1946361873)) (node (lf 140200551833759) (lf 6936723444023752441864) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258181) (lf 127550328602672) (lf 7047258181) (lf 7047258181)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 107212048171024) (lf 2617319431) (lf 2617319431)) (node (lf 1053937981793255562) (lf 954862083492184116) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100344237589254090412032012) (lf 936825695555420172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407411798191) (lf 1098981670956924988) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 113809185431687) (lf 131954482479200) (lf 113809185431687) (lf 113809185431687)) (node (lf 92487031301390908245950482) (lf 1153037513016737812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1080978823360118984) (lf 6567806592340562624548) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8121147447)) (node (node (lf 10268893319) (lf 810731502253277208) (lf 10268893319) (lf 10268893319)) (node (lf 3825655833) (lf 116010422992946) (lf 3825655833) (lf 3825655833)) (node (lf 614427) (lf 1098969576328593446) (lf 614427) (lf 614427)) (lf 70926621089889)) (node (node (lf 1466531) (lf 927853678659469340) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 74774038904840) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1153029265336860720) (lf 16577798375) (lf 16577798375)) (lf 3424585))) (node (node (node (lf 79791760605869320014209030) (lf 98966985670684) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7315267597) (lf 1117002666804510792) (lf 7315267597) (lf 7315267597)) (node (lf 990906280989720716) (lf 738671705970737172) (lf 990906280989720716) (lf 990906280989720716)) (lf 70926084202545)) (node (node (lf 5435957263) (lf 918813493921284112) (lf 5435957263) (lf 5435957263)) (node (lf 33538661834789) (lf 1044957720103157796) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206549) (lf 90167201628196) (lf 134705007206549) (lf 134705007206549)) (lf 113643749955258445950943288)) (node (node (lf 118757524684948) (lf 900806791724777500) (lf 118757524684948) (lf 118757524684948)) (node (lf 12685041819) (lf 950367286131720252) (lf 12685041819) (lf 12685041819)) (node (lf 6241820701) (lf 1153014971685535786) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 96218610196615) (lf 1144050653250650140) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670170696942895236) (lf 6567707499954620760076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 97863783088178) (lf 132506789404873) (lf 132506789404873)) (lf 3490133)))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 9371729708147047514152) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 765688909715030028) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1071961172301299768) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 86867861594142) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 1144046255204073568) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 1071938082557001748) (lf 1712209) (lf 1712209)) (lf 7852679219)) (node (node (lf 1204243) (lf 927820694518611984) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 950373881993625642) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 7231970443788607258660) (lf 1728663) (lf 1728663)) (lf 17248985277)) (node (node (lf 999903581552427150) (lf 900815587817930780) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341871) (lf 6936615357632695353352) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 1153014971686027306) (lf 1925351) (lf 1925351)) (lf 3440943))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 7822347324439237607470) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 9445534683447366664204) (lf 5302231115) (lf 5302231115)) (node (lf 110620845065368920025317422) (lf 7674728343549600366652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918813498284261508) (lf 927851487487967304) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719377) (lf 116007872856076) (lf 3288719377) (lf 3288719377)) (node (lf 62128917192721) (lf 9002947938064399990804) (lf 62128917192721) (lf 62128917192721)) (lf 16712114405)) (node (node (lf 117110136316053) (lf 1116976278524887064) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 127558314950704) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 6936741474914936373286) (lf 14564368585) (lf 14564368585)) (lf 141304358887615)) (node (node (lf 6509797393) (lf 900819985864507420) (lf 6509797393) (lf 6509797393)) (node (lf 516157) (lf 6936741458422261956616) (lf 516157) (lf 516157)) (node (lf 6778560549) (lf 140746078748720) (lf 6778560549) (lf 6778560549)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 878301993096364056) (lf 10134560903) (lf 10134560903)) (node (lf 7315267627) (lf 1144013269855109172) (lf 7315267627) (lf 7315267627)) (node (lf 114912724082885) (lf 6936714440123032567822) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762366017742) (lf 8781695128555888640080) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 96217938911371) (lf 139651063988320) (lf 96217938911371) (lf 96217938911371)) (node (lf 133602945179827) (lf 1004396186398179364) (lf 133602945179827) (lf 133602945179827)) (node (lf 1745107) (lf 7231889378995314442276) (lf 1745107) (lf 1745107)) (lf 16712130791)) (node (node (lf 10671546503) (lf 900803494800850968) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 1153037515030003762) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 8560136018197622521894) (lf 1810635) (lf 1810635)) (lf 17249067257)) (node (node (lf 99517145063557) (lf 954876376337989660) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 8560136001704948105224) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1153035862406725680) (lf 16040911047) (lf 16040911047)) (lf 3457357))) (node (node (node (lf 110510650499207) (lf 113260637044764) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315365901) (lf 954875277631717452) (lf 7315365901) (lf 7315365901)) (node (lf 61028197523471) (lf 7674584206371291693076) (lf 61028197523471) (lf 61028197523471)) (lf 62129722695729)) (node (node (lf 3288473613) (lf 1080943082922541072) (lf 3288473613) (lf 3288473613)) (node (lf 64324987412501) (lf 1098994318561935396) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 6936777502612443775012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 113643749955257345633878072)) (node (node (lf 1269787) (lf 86867861291036) (lf 1269787) (lf 1269787)) (node (lf 12013887643) (lf 1071972722408276028) (lf 12013887643) (lf 12013887643)) (node (lf 1810637) (lf 9445534699940041080874) (lf 1810637) (lf 1810637)) (lf 3440925)) (node (node (lf 100617059360903) (lf 810734800788160542) (lf 100617059360903) (lf 100617059360903)) (node (lf 6912860231) (lf 9002677717688710758412) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803301) (lf 9445588747533616136242) (lf 136905372803301) (lf 136905372803301)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 9150404808059149271080) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 76969572433932) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857655943338) (lf 1098992666072973368) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11476787339) (lf 878301994572759086) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 950352988990685192) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412361) (lf 7674647256766074994708) (lf 53331750412361) (lf 53331750412361)) (lf 1108019665060905138)) (node (node (lf 10403094675) (lf 1143993478645809168) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460757) (lf 1071979318270083114) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 9002857874867945439268) (lf 2023623) (lf 2023623)) (lf 17181868220)) (node (node (lf 253981) (lf 1080959575597105180) (lf 253981) (lf 253981)) (node (lf 12819292335) (lf 6125057697579801018376) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1044932977064558640) (lf 1990891) (lf 1990891)) (lf 3309875))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 127554691580068) (lf 9371900848231422787630) (lf 127554691580068) (lf 127554691580068)) (node (lf 15772278987) (lf 1152998479011184652) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735783) (lf 9445615774628938547260) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112159850864772) (lf 112163273048140) (lf 112159850864772) (lf 112159850864772)) (node (lf 401425) (lf 122605076348942) (lf 401425) (lf 401425)) (node (lf 114912858316945) (lf 1098959680724369428) (lf 114912858316945) (lf 114912858316945)) (lf 136905641205941)) (node (node (lf 7822230218758660702340) (lf 6715371531134182948888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161190) (lf 130856849883184) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564270233) (lf 1044926379994775590) (lf 14564270233) (lf 14564270233)) (lf 1148553160883421374)) (node (node (lf 794649) (lf 1144014369366392860) (lf 794649) (lf 794649)) (node (lf 516145) (lf 846751500763267080) (lf 516145) (lf 516145)) (node (lf 16443547845) (lf 1044938474622779440) (lf 16443547845) (lf 16443547845)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 107212585041944) (lf 11208417415) (lf 11208417415)) (node (lf 4093992973) (lf 1116992771199860790) (lf 4093992973) (lf 4093992973)) (node (lf 114912724033677) (lf 855761998687174670) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762097385646) (lf 1071984262045859944) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198828687) (lf 5829855753602429288464) (lf 113811198828687) (lf 113811198828687)) (node (lf 16308953267) (lf 1004400584444756004) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 9445498667844487168036) (lf 1744981) (lf 1744981)) (lf 17114783975)) (node (node (lf 1677893641) (lf 9150539907251877609496) (lf 1677893641) (lf 1677893641)) (node (lf 3825541145) (lf 116011227922488) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 93462246850602) (lf 1728715) (lf 1728715)) (lf 141304291852528)) (node (node (lf 1026913085091496068) (lf 116554675683356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 9002866866674037407752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 130849266565168) (lf 1908841) (lf 1908841)) (lf 3457359))) (node (node (node (lf 84122371432581) (lf 6442999836) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189349391) (lf 954876377143345230) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 765693303735009300) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 70926083956785)) (node (node (lf 5435957257) (lf 711647912404434960) (lf 5435957257) (lf 5435957257)) (node (lf 31339638464533) (lf 950352991003951142) (lf 31339638464533) (lf 31339638464533)) (node (lf 974937) (lf 9002812838871671652388) (lf 974937) (lf 974937)) (lf 141303956283625)) (node (node (lf 1269907) (lf 783718697226534940) (lf 1269907) (lf 1269907)) (node (lf 104465551409306) (lf 116012436258896) (lf 104465551409306) (lf 104465551409306)) (node (lf 778271) (lf 1153014971685601322) (lf 778271) (lf 778271)) (lf 3473695)) (node (node (lf 8486322024707362447522) (lf 900806793335734302) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512007) (lf 738667308461096972) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899561) (lf 8781695112063214223410) (lf 136904835899561) (lf 136904835899561)) (lf 3375457)))) (node (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1080956277062631464) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 936825693676109836) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693645) (lf 130849266565176) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 107214061436974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 950349690724188172) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418185) (lf 846758097833099284) (lf 62127843418185) (lf 62127843418185)) (lf 66528305913909)) (node (node (lf 1220629) (lf 810731499300290584) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 116010422517808) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288981) (lf 882795694166409252) (lf 6510288981) (lf 6510288981)) (lf 2089087)) (node (node (lf 6509813785) (lf 900818886352863260) (lf 6509813785) (lf 6509813785)) (node (lf 17114325167) (lf 8560027915313891016712) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 1153019369732063280) (lf 1990819) (lf 1990819)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 878285499884830736) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 9372062977818008420398) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 846753703007846412) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735727) (lf 9445669817824467091516) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96216999387275) (lf 113262784675918) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695639569) (lf 116008409235476) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178579145) (lf 6936723459416915230756) (lf 132505178579145) (lf 132505178579145)) (lf 16443416757)) (node (node (lf 3691192343) (lf 6715398552731947221016) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 140752454680624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 855775192826708006) (lf 680011) (lf 680011)) (lf 8658083961)) (node (node (lf 417827) (lf 109957605818396) (lf 417827) (lf 417827)) (node (lf 466993) (lf 74774038839304) (lf 466993) (lf 466993)) (node (lf 7047274535) (lf 1153024867290284080) (lf 7047274535) (lf 7047274535)) (lf 3342661))) (node (node (node (lf 40134926016521) (lf 107212987154460) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288637453) (lf 8855355999663247949896) (lf 3288637453) (lf 3288637453)) (node (lf 8117504253868195217548) (lf 7674692289463813898254) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856946257)) (node (node (lf 1187857) (lf 783705503086903312) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 1004406082002976804) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632852) (lf 855774093315014692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2039929)) (node (node (lf 84122774184073) (lf 756691601501437980) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819341491) (lf 134154579509304) (lf 12819341491) (lf 12819341491)) (node (lf 1810525) (lf 936842186350526506) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 30239724216359) (lf 136347495694364) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111478853765) (lf 639588116121894924) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 1153055653616320560) (lf 62129453998121) (lf 62129453998121)) (lf 3375445))) (node (node (node (lf 92919001391241) (lf 136352529055772) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060943) (lf 1117005965339394126) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967695) (lf 765693307761541140) (lf 131405666967695) (lf 131405666967695)) (lf 141303419363561)) (node (node (lf 114908697059465) (lf 810727104206766096) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524299813) (lf 122606687027238) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038938879508502) (lf 882795691481956388) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1153058410315284712)) (node (node (lf 85837127663780156267462668) (lf 918826688060915740) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499741) (lf 134155384815724) (lf 499741) (lf 499741)) (node (lf 106390194929471084095537232) (lf 846770195682263082) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162407)) (node (node (lf 1384489) (lf 8855364983772758523934) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9002749775282748817420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789159081) (lf 9445831941913494585394) (lf 132506789159081) (lf 132506789159081)) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 7600842277067709333544) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874249) (lf 6936741460621285212172) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150634525732254580904) (lf 103361341259832) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793297612932) (lf 927831144039825438) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 91277957943850287122169870) (lf 1144030862041153620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297806) (lf 846758097833033748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507124957392)) (node (node (lf 114358941237388) (lf 8855337954478412857360) (lf 114358941237388) (lf 114358941237388)) (node (lf 103915996995749) (lf 116009885696042) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777815) (lf 1098968476816965668) (lf 1777815) (lf 1777815)) (lf 8523833459)) (node (node (lf 999886538786652302) (lf 1116985074618007580) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 6936606350433440595976) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 936842188229836842) (lf 1990885) (lf 1990885)) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 819750796135940142) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8560262142083443769480) (lf 801717703244398604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438291503) (lf 7231979464182001549372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112709673787531) (lf 107214598307894) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703087) (lf 950362884863918092) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192777) (lf 846758101054357524) (lf 62128917192777) (lf 62128917192777)) (lf 136905641320629)) (node (node (lf 117108257235091) (lf 954846689523630104) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 122608297689136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 1098968476817391652) (lf 6510288921) (lf 6510288921)) (lf 115457101795695841518534718)) (node (node (lf 237593) (lf 1080962874132037660) (lf 237593) (lf 237593)) (node (lf 140200551768223) (lf 8560036922513145774088) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315693637) (lf 7248216112) (lf 7315693637) (lf 7315693637)) (lf 3277113))) (node (node (node (lf 2617368583) (lf 89620398440472) (lf 2617368583) (lf 2617368583)) (node (lf 3288686629) (lf 9150539922645040398388) (lf 3288686629) (lf 3288686629)) (node (lf 100344827885064449117683724) (lf 1098955282677858316) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773452495) (lf 1153024867290677308) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 96217938927759) (lf 136350381572192) (lf 96217938927759) (lf 96217938927759)) (node (lf 11289920812058490978322) (lf 1153044110086504468) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1080978823360086160) (lf 765702100364902436) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 8523800631)) (node (node (lf 12282175639) (lf 9150395792063801491480) (lf 12282175639) (lf 12282175639)) (node (lf 8120639543) (lf 122607492759602) (lf 8120639543) (lf 8120639543)) (node (lf 1007643) (lf 1153012772662345766) (lf 1007643) (lf 1007643)) (lf 8658034801)) (node (node (lf 1351717) (lf 954875276826345500) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 7010609499510527197192) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1044949469739221040) (lf 15638257863) (lf 15638257863)) (lf 3375437))) (node (node (node (lf 79791760605869320014209028) (lf 100066497314844) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 4093943821) (lf 1144024264971386952) (lf 4093943821) (lf 4093943821)) (node (lf 1695823) (lf 6567779561946705330196) (lf 1695823) (lf 1695823)) (lf 62129856716849)) (node (node (lf 44533509398543) (lf 927820693310242832) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325524299827) (lf 116009483468836) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470204565) (lf 1098968476816900132) (lf 134704470204565) (lf 134704470204565)) (lf 113643749955258445950812216)) (node (node (lf 972861642219094152) (lf 918821190502694940) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684976283) (lf 1044951124644003900) (lf 12684976283) (lf 12684976283)) (node (lf 6241755165) (lf 801734195918815274) (lf 6241755165) (lf 6241755165)) (lf 3293461)) (node (node (lf 127005338443943) (lf 6715371534432717832222) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 666609714423037964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404841) (lf 1098976173398360114) (lf 132506789404841) (lf 132506789404841)) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 810740298346299432) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 9002776796880513089548) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 1098982770468175928) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 107212987695134) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 1144050653250650208) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523156041) (lf 1098959680723877908) (lf 44535523156041) (lf 44535523156041)) (lf 16577896691)) (node (node (lf 3422724115) (lf 954842292282884112) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 1044951123436044330) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827015) (lf 7674692301558441803812) (lf 1827015) (lf 1827015)) (lf 17248788669)) (node (node (lf 8191210140077751713934) (lf 918829986595848220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 6272559592575707807752) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 9445831937515448074282) (lf 1990887) (lf 1990887)) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 927837187193028654) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214411) (lf 846753699786588172) (lf 13893214411) (lf 13893214411)) (node (lf 140203907735787) (lf 8560172059089269456956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918813498284261508) (lf 954873085252239432) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703087) (lf 1098994316951322636) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461298487312) (lf 1044916484659019796) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712114389)) (node (node (lf 810731505810817156) (lf 1143997876691763224) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968418983) (lf 14160855088) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885013) (lf 91263223595046) (lf 16711885013) (lf 16711885013)) (lf 1153061708850118878)) (node (node (lf 794653) (lf 100062001020956) (lf 794653) (lf 794653)) (node (lf 4228325425) (lf 7231889363602151653384) (lf 4228325425) (lf 4228325425)) (node (lf 16443580645) (lf 855787287454646320) (lf 16443580645) (lf 16443580645)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 900827138058944536) (lf 11208302727) (lf 11208302727)) (node (lf 4093992997) (lf 927841585239539766) (lf 4093992997) (lf 4093992997)) (node (lf 114912724082829) (lf 6936723447322287325198) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762366017710) (lf 1071971067906326608) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113810124955787) (lf 1144046259834699888) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170899) (lf 116009482977316) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 7674611236765148987428) (lf 1728707) (lf 1728707)) (lf 16712130743)) (node (node (lf 12282224791) (lf 918817893310365720) (lf 12282224791) (lf 12282224791)) (node (lf 3825639449) (lf 1153044112099770418) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 8781496947082539794470) (lf 1810587) (lf 1810587)) (lf 17249067249)) (node (node (lf 125906229469349) (lf 113256140750876) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 846751503984590856) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 127550597431344) (lf 16040911015) (lf 16040911015)) (lf 3539277))) (node (node (node (lf 92919001325703) (lf 113262784528412) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865974057336844) (lf 1080976068271931468) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 100949364644900102929465414) (lf 738671709997269012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 70926084186161)) (node (node (lf 5435957261) (lf 1116971880478375952) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 1099000915631702052) (lf 33538930286629) (lf 33538930286629)) (node (lf 9002984002601856041108) (lf 7010564478907416199204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141303956300021)) (node (node (lf 10671579283) (lf 1080950779503951900) (lf 10671579283) (lf 10671579283)) (node (lf 104466222563482) (lf 1098994320172548156) (lf 104466222563482) (lf 104466222563482)) (node (lf 794719) (lf 846770192461004842) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 127005875364007) (lf 819742000042917918) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302181895) (lf 6272631652368769122316) (lf 5302181895) (lf 5302181895)) (node (lf 132506789388489) (lf 882803390747803698) (lf 132506789388489) (lf 132506789388489)) (lf 3473751)))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 927833888658145320) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 846753699786522636) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722712141) (lf 127550597431352) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624270987) (lf 900827139535339566) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 950362884595482632) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434569) (lf 801722104780570644) (lf 62127843434569) (lf 62127843434569)) (lf 2007157)) (node (node (lf 12013707411) (lf 711652306021744664) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1098994318964588586) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 9445579732637779984420) (lf 1630359) (lf 1630359)) (lf 140753864720572)) (node (node (lf 6509813789) (lf 1116988373152940060) (lf 6509813789) (lf 6509813789)) (node (lf 12819292319) (lf 738665108900970504) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 97863783039024) (lf 1925315) (lf 1925315)) (lf 3326259))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 1080959575597514798) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893197963) (lf 7231970430594467725324) (lf 13893197963) (lf 13893197963)) (node (lf 132507192058063) (lf 8560226102284798001212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1171471) (lf 1080976073842098252) (lf 1171471) (lf 1171471)) (node (lf 925745) (lf 1071979316391034894) (lf 925745) (lf 925745)) (node (lf 132505178595529) (lf 1153002877058121748) (lf 132505178595529) (lf 132505178595529)) (lf 136905641074869)) (node (node (lf 954862087049461892) (lf 7822176175558769311768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220161174) (lf 134154579509296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711884953) (lf 1071947978161651750) (lf 16711884953) (lf 16711884953)) (lf 2105473)) (node (node (lf 794641) (lf 918844280247222300) (lf 794641) (lf 794641)) (node (lf 499769) (lf 855758700152225800) (lf 499769) (lf 499769)) (node (lf 16443547813) (lf 103361341259824) (lf 16443547813) (lf 16443547813)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 1080971123154092056) (lf 13356032135) (lf 13356032135)) (node (lf 7315365931) (lf 1144014369366736950) (lf 7315365931) (lf 7315365931)) (node (lf 121510062301325) (lf 1071934784022183950) (lf 121510062301325) (lf 121510062301325)) (node (lf 9372022478413690945710) (lf 1099005860212736104) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6420178585566483398790) (lf 684626314640162832) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 116009483042852) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 801730896981262372) (lf 64327135043605) (lf 64327135043605)) (lf 17114783927)) (node (node (lf 3825410069) (lf 1080947480969609240) (lf 3825410069) (lf 3825410069)) (node (lf 8120639529) (lf 127558314950712) (lf 8120639529) (lf 8120639529)) (node (lf 1728667) (lf 846770192460939306) (lf 1728667) (lf 1728667)) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 1080980466318344220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 9445588724443871952904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642341) (lf 134148204101680) (lf 66528037642341) (lf 66528037642341)) (lf 3490127))) (node (node (node (lf 92918464454789) (lf 13087014940) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060971) (lf 8855392031758801862734) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644899552838074382) (lf 6567806583544469602324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 111225898279995991998988336)) (node (node (lf 5436219409) (lf 756683908678221840) (lf 5436219409) (lf 5436219409)) (node (lf 64325255864357) (lf 1004396186532397094) (lf 64325255864357) (lf 64325255864357)) (node (lf 729111) (lf 9445534696641506197540) (lf 729111) (lf 729111)) (lf 141303956283609)) (node (node (lf 1269899) (lf 810740295393411100) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 1071972723750453328) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 7231970447087142141994) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 8486285992611741450374) (lf 8855337962174994251806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503843527) (lf 6936714439023520940044) (lf 15503843527) (lf 15503843527)) (node (lf 128108474212521) (lf 1071954575231909938) (lf 128108474212521) (lf 128108474212521)) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 1116985074618466344) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769540) (lf 1044912086343614476) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 134148204101688) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1080971124630487086) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 950352989259120652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388905489) (lf 936830091722686484) (lf 44535388905489) (lf 44535388905489)) (lf 112434528969722038816768052)) (node (node (lf 46732801155093) (lf 819738698689249304) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319459988) (lf 14160429104) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973385289) (lf 936838889694953508) (lf 5973385289) (lf 5973385289)) (lf 115457138711704186634747998)) (node (node (lf 253969) (lf 918833285130780700) (lf 253969) (lf 253969)) (node (lf 17114325151) (lf 738665112927502344) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 103358120001584) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 89619861569552) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 819754094670823476) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 9002857861673805905932) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507191861423) (lf 1044938474891575356) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113809185431691) (lf 116559172075604) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703057) (lf 950362885400789012) (lf 7583703057) (lf 7583703057)) (node (lf 114912724066449) (lf 7674593222366639472676) (lf 114912724066449) (lf 114912724066449)) (lf 9150688575524852891828)) (node (node (lf 3691241495) (lf 783709904489005080) (lf 3691241495) (lf 3691241495)) (node (lf 3825655861) (lf 116010422566962) (lf 3825655861) (lf 3825655861)) (node (lf 1007699) (lf 936839987327336486) (lf 1007699) (lf 1007699)) (lf 70927023743073)) (node (node (lf 1351843) (lf 1080973869248479260) (lf 1351843) (lf 1351843)) (node (lf 1056825) (lf 801715507710803976) (lf 1056825) (lf 1056825)) (node (lf 7449927719) (lf 104460852903984) (lf 7449927719) (lf 7449927719)) (lf 3342663))) (node (node (node (lf 79790579942186610048679940) (lf 92369915805724) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315267621) (lf 927851480844189768) (lf 7315267621) (lf 7315267621)) (node (lf 936861435992506508) (lf 8560136005003482988558) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129856946225)) (node (node (lf 1140973581) (lf 810727101253779472) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 950363985986175012) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974708232082422267924) (lf 882795691481890852) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 70926621122665)) (node (node (lf 119307280490633) (lf 783713199668314140) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819341483) (lf 134155384815672) (lf 12819341483) (lf 12819341483)) (node (lf 6510321749) (lf 1044928579018031146) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 88859811084653856798556166) (lf 139646433230876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 6051198665889813790732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500509225) (lf 846774590507515954) (lf 66527500509225) (lf 66527500509225)) (lf 3391829))) (node (node (node (lf 110511187435657) (lf 139648916504604) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637770743847) (lf 1144027563506270286) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717255) (lf 9002776801278559600660) (lf 131405532717255) (lf 131405532717255)) (lf 132507192074449)) (node (node (lf 114908697043081) (lf 819734303461523472) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299797) (lf 116009617686566) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777875) (lf 936838887815708708) (lf 1777875) (lf 1777875)) (lf 1153058410315284696)) (node (node (lf 1302559) (lf 927833887449874460) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 140752454680684) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 9002857878166480322602) (lf 942183) (lf 942183)) (lf 3211559)) (node (node (lf 26940786663461) (lf 954849988864278558) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 9445471633052583362572) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 855787287454646328) (lf 136904835670185) (lf 136904835670185)) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 783718700582027304) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877828) (lf 7231889365801174908940) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579047833768) (lf 1098981670956531768) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7379454317793767399558) (lf 86867861331998) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 91277957943850287122137102) (lf 9372026969911710318676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 1044916484390125588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140753663541456)) (node (node (lf 114358941237384) (lf 918813495263854608) (lf 114358941237384) (lf 114358941237384)) (node (lf 103915996995733) (lf 950362886877184042) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728711) (lf 1153011673150717988) (lf 1728711) (lf 1728711)) (lf 8523833451)) (node (node (lf 999903581552459926) (lf 1144006672784883740) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341879) (lf 630578721870413832) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 1044928579286925354) (lf 1876163) (lf 1876163)) (lf 3391789))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 89464347826477860678565896) (lf 900815589428756526) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443753096) (lf 801717706734059532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438094895) (lf 8560145037491505184828) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112709673787525) (lf 1144021519950659638) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719401) (lf 950363984375562252) (lf 3288719401) (lf 3288719401)) (node (lf 53331750363153) (lf 9002857866071852417044) (lf 53331750363153) (lf 53331750363153)) (lf 16443662549)) (node (node (lf 99516071190661) (lf 83569326391320) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 116011630624816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 1153011673151143972) (lf 8120901705) (lf 8120901705)) (lf 141304358953199)) (node (node (lf 6509797401) (lf 1116991671687872540) (lf 6509797401) (lf 6509797401)) (node (lf 1144019320927797406) (lf 765686706665242632) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7315693605) (lf 130849266139184) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 107212584484888) (lf 4765048839) (lf 4765048839)) (node (lf 4094042155) (lf 1080962874132398132) (lf 4094042155) (lf 4094042155)) (node (lf 100344827939109294114947084) (lf 1152998479011610636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452463) (lf 1098986069003436100) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113810124972175) (lf 136352529055840) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920813158002606098) (lf 1004393987374891044) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080978823225868432) (lf 6936741473815424745508) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16712130803)) (node (node (lf 10671546515) (lf 819738701508034584) (lf 10671546515) (lf 10671546515)) (node (lf 31339772715033) (lf 1098994319501459506) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827037) (lf 7231970444888118886438) (lf 1827037) (lf 1827037)) (lf 8658034785)) (node (node (lf 3557105701) (lf 112156629106716) (lf 3557105701) (lf 3557105701)) (node (lf 1614019) (lf 7231970428395444469768) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 114356457701424) (lf 15638257831) (lf 15638257831)) (lf 3391821))) (node (node (node (lf 84122371432583) (lf 107214597963804) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315365925) (lf 927853679867445324) (lf 7315365925) (lf 7315365925)) (node (lf 44535523106831) (lf 738671706507608084) (lf 44535523106831) (lf 44535523106831)) (lf 70926084186217)) (node (node (lf 1140957193) (lf 954842291477118992) (lf 1140957193) (lf 1140957193)) (node (lf 29140480991253) (lf 122606553235492) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 1153011673150652452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 113643491687329514818043960)) (node (node (lf 118757524684936) (lf 927828389891653660) (lf 118757524684936) (lf 118757524684936)) (node (lf 12819259563) (lf 116011094081596) (lf 12819259563) (lf 12819259563)) (node (lf 14832804045) (lf 801734199408476202) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 100616656707719) (lf 756691605259616286) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 6936642381429482881036) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1153019369732112434) (lf 136904835915945) (lf 136904835915945)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 9150395800859894513704) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 9445498654650347634700) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 1153025966801928248) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 107213658783784) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 9372063014101892137072) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412365) (lf 1153002877057630228) (lf 53331750412365) (lf 53331750412365)) (lf 16443662515)) (node (node (lf 3422740499) (lf 1080943082923098128) (lf 3422740499) (lf 3422740499)) (node (lf 103915996881045) (lf 116009886122026) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023647) (lf 8560136017098110894116) (lf 2023647) (lf 2023647)) (lf 16443482301)) (node (node (lf 2080612377) (lf 954858784151683100) (lf 2080612377) (lf 2080612377)) (node (lf 34638307647519) (lf 6936642379230459625480) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 97860293378096) (lf 1892547) (lf 1892547)) (lf 3506479))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 954858784957300782) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 76973062160396) (lf 15772262603) (lf 15772262603)) (node (lf 132507192090831) (lf 882808888305942588) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112159850864778) (lf 109964249792584) (lf 112159850864778) (lf 112159850864778)) (node (lf 401449) (lf 950352989393338382) (lf 401449) (lf 401449)) (node (lf 114912858317001) (lf 8781695095570539806740) (lf 114912858317001) (lf 114912858317001)) (lf 16712114357)) (node (node (lf 954846693886673028) (lf 711652310450946072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322663) (lf 14966161456) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 846767993437683750) (lf 14564368537) (lf 14564368537)) (lf 1153061708849987774)) (node (node (lf 204817) (lf 1080963973643681820) (lf 204817) (lf 204817)) (node (lf 516153) (lf 765686710691774472) (lf 516153) (lf 516153)) (node (lf 15638241477) (lf 882808885621522480) (lf 15638241477) (lf 15638241477)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 918841536568459288) (lf 13355786375) (lf 13355786375)) (node (lf 2885984269) (lf 954863183003811894) (lf 2885984269) (lf 2885984269)) (node (lf 112713566560397) (lf 6936741461720796839950) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 1153035862406955088) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96217938911367) (lf 1144050657881211000) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 122606552743972) (lf 16308936883) (lf 16308936883)) (node (lf 1990867) (lf 765702103854563364) (lf 1990867) (lf 1990867)) (lf 17114783987)) (node (node (lf 12282159239) (lf 927825092565123096) (lf 12282159239) (lf 12282159239)) (node (lf 8120639541) (lf 116011093688376) (lf 8120639541) (lf 8120639541)) (node (lf 1827019) (lf 9445588740936546369574) (lf 1827019) (lf 1827019)) (lf 141304358969585)) (node (node (lf 810740302977712260) (lf 1080977167783411740) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 46734412161093) (lf 8781496930589865377800) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1071984262045827120) (lf 16577781927) (lf 16577781927)) (lf 3359055))) (node (node (node (lf 110511187370119) (lf 6442737692) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 1117004865827766348) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 9002749779680795328532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129722499121)) (node (node (lf 44533509398541) (lf 1143993478645252112) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538930286613) (lf 1153037514090479652) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 7674647265562168016932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905775554793)) (node (node (lf 10671579275) (lf 1116979577059786780) (lf 10671579275) (lf 10671579275)) (node (lf 104466222497946) (lf 122608298065982) (lf 104466222497946) (lf 104466222497946)) (node (lf 778319) (lf 93465736577066) (lf 778319) (lf 778319)) (lf 3359007)) (node (node (lf 127005875298439) (lf 9150404802561591132190) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217785703672605851654) (lf 738667307924226060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 9002947954557074407474) (lf 132506789388457) (lf 132506789388457)) (lf 3490135)))) (node (node (node (node (lf 1597579) (lf 3309941) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 8855364989270316662824) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 855760899175481356) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584194661) (lf 1071984262045827128) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 918841538044854318) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 1044951121154342920) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192783) (lf 9002812830075578630164) (lf 62128917192783) (lf 62128917192783)) (lf 66528306159701)) (node (node (lf 12013723795) (lf 756688302966538264) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 1099000916034355242) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023575) (lf 855774096402137124) (lf 2023575) (lf 2023575)) (lf 17181671612)) (node (node (lf 2080579601) (lf 1144009971319816220) (lf 2080579601) (lf 2080579601)) (node (lf 17114325175) (lf 738665109437841416) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 1071954575231434800) (lf 1925283) (lf 1925283)) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 127554691580040) (lf 1116988373153349678) (lf 127554691580040) (lf 127554691580040)) (node (lf 8634004080183119200394) (lf 7674692288364302270476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192058031) (lf 936852083834486844) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 43433863667727) (lf 1144026468625399884) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703057) (lf 950349691261059092) (lf 7583703057) (lf 7583703057)) (node (lf 114912858284177) (lf 747687701318516772) (lf 114912858284177) (lf 114912858284177)) (lf 16443547861)) (node (node (lf 954862087250813060) (lf 756688306724732952) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107986125593821334) (lf 134155384815664) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761931) (lf 801731996895559718) (lf 761931) (lf 761931)) (lf 70927023808625)) (node (node (lf 303139) (lf 927851479636181020) (lf 303139) (lf 303139)) (node (lf 499761) (lf 936823494652854280) (lf 499761) (lf 499761)) (node (lf 15369543845) (lf 1071960072789655600) (lf 15369543845) (lf 15369543845)) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 1144021517937393688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315218445) (lf 7600977402648716738632) (lf 7315218445) (lf 7315218445)) (node (lf 121509793800333) (lf 1152999578522812430) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 1153052355081388140) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 711647907975233552) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 122606552809508) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 90163711967268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781943)) (node (node (lf 31337759285257) (lf 1116976278525444120) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639513) (lf 14160855096) (lf 8120639513) (lf 8120639513)) (node (lf 1663131) (lf 855777391849898026) (lf 1663131) (lf 1663131)) (lf 3350935)) (node (node (lf 1026919682161262724) (lf 1144030862041055260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 882780301003620360) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642313) (lf 140746079174704) (lf 66528037642313) (lf 66528037642313)) (lf 3539279))) (node (node (node (lf 92919001325701) (lf 131952334995484) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189316623) (lf 9371900865823608832078) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967755) (lf 765693304271880212) (lf 131405666967755) (lf 131405666967755)) (lf 111225898279995991730552880)) (node (node (lf 79724190736521) (lf 8855193839290336739344) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 116009617195046) (lf 64325255864341) (lf 64325255864341)) (node (lf 974919) (lf 846766893926121508) (lf 974919) (lf 974919)) (lf 136905641238745)) (node (node (lf 1946329101) (lf 819747494782369820) (lf 1946329101) (lf 1946329101)) (node (lf 499765) (lf 130856044576876) (lf 499765) (lf 499765)) (node (lf 2089183) (lf 7674692304856976687146) (lf 2089183) (lf 2089183)) (lf 3195173)) (node (node (lf 8486322021408760414342) (lf 918821191845249054) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893165191) (lf 7674584201973245181964) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803273) (lf 1098976173398786098) (lf 136905372803273) (lf 136905372803273)) (lf 3440993)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 1144006672785342504) (lf 57728186064937) (lf 57728186064937)) (node (lf 7969930299079227113608) (lf 76973062094860) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826572574799) (lf 140746079174712) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1946296333) (lf 1144021519413788718) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664227982) (lf 116007872364556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 81371108671508) (lf 62128917192781) (lf 62128917192781)) (lf 13724904574675183108148)) (node (node (lf 46732801187861) (lf 900803493189877784) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 14965735472) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 9002947946860493013028) (lf 8120901717) (lf 8120901717)) (lf 115457138711704186634616894)) (node (node (lf 6509813777) (lf 927840484519739420) (lf 6509813777) (lf 6509813777)) (node (lf 105015642808479) (lf 747672308155727880) (lf 105015642808479) (lf 105015642808479)) (node (lf 1876069) (lf 104457765847088) (lf 1876069) (lf 1876069)) (lf 3473719))) (node (node (node (lf 7231862348606289805445) (lf 107212047613968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 9150404814656219037748) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 9445579719443640451084) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485263) (lf 8781695117560772362300) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 87420906365063) (lf 116561319559252) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 116008409726996) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 8560036937906308562980) (lf 132505178579089) (lf 132505178579089)) (lf 2023543)) (node (node (lf 10268893331) (lf 6715425574329711493144) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136309) (lf 122607492333618) (lf 66524279136309) (lf 66524279136309)) (node (lf 679963) (lf 1044926379994841126) (lf 679963) (lf 679963)) (lf 8658083953)) (node (node (lf 1368227) (lf 1117002666804314140) (lf 1368227) (lf 1368227)) (node (lf 1056817) (lf 846751500763332616) (lf 1056817) (lf 1056817)) (node (lf 6912794663) (lf 1153025966801928240) (lf 6912794663) (lf 6912794663)) (lf 3375433))) (node (node (node (lf 79791760605864921497911300) (lf 95668450738204) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094042125) (lf 8855365006862502707272) (lf 4094042125) (lf 4094042125)) (node (lf 990906280989769868) (lf 8781496933888400261134) (lf 990906280989769868) (lf 990906280989769868)) (lf 62129856913489)) (node (node (lf 1140973577) (lf 819734300642738192) (lf 1140973577) (lf 1140973577)) (node (lf 31339638579221) (lf 1004407181514620964) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 936838887815643172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 66528306077753)) (node (node (lf 84122707067016) (lf 810734797835190300) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819341467) (lf 140751649374264) (lf 12819341467) (lf 12819341467)) (node (lf 6510321741) (lf 93465736511530) (lf 6510321741) (lf 6510321741)) (lf 3260681)) (node (node (lf 88859811120682653817520134) (lf 1117024657037197340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 6272559594774731063308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807456308923179341512744) (lf 855781789896474674) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597))) (node (node (node (lf 110512261177481) (lf 139651063988252) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841409253391) (lf 9372026966613175435342) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 9445498659048394145812) (lf 131405532717199) (lf 131405532717199)) (lf 141303419363537)) (node (node (lf 79724123619464) (lf 9150404794865009737744) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 116009885630506) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827033) (lf 1044925280483213348) (lf 1827033) (lf 1827033)) (lf 1121531563521933528)) (node (node (lf 86441664369572064459407374) (lf 954855485616750620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548469) (lf 1153052361456877678) (lf 1548469) (lf 1548469)) (node (lf 106994141370981130044981282) (lf 9445579735936314867754) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 31338833174565) (lf 1080950779504492574) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 765688905688498188) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579048063176) (lf 882808885621522488) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p24247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ece216845e9f633bd400d4faf818a05c41cc81898af206227d6c58d0c010f6626586b707b13b763698edc9f571adc3538ef89f53145c0b14fa78aea0fc428c4fa585ee0bfc67b4fa382c6059c0928f329deb15e477a4fa1881e14627cfc4d516693e7603e81411ce93e6e2d886029f3305140b247dd8fba101a373cf350dcd3e5e05c80bf0035182630483c09f2b129433b4f13837a3c4a7c9c1db1a5d3e4608d8f049f1f3b4c1e04f8d896611627c5c54d0e311f0e40f87c28edb1ecc3b64f89828201f40b04f61874a3d827c3c1db1a593e163748819105b20bc2b8882d0e3d3e0e35786fc9f031b343804f7f828215e40628107030a019c039816d084d3c262bc83f1096e3c221a4c3490d861ba27bec62303b634d2791c52f1e453dee053801a89b3132426c4dd18e8a17646e84f118a5a3c427bcc7010b8a14627bbc74b1eeb1b2437e433385920e4c77d817302ea0cca791c6bb1e4513ae265856909d53dce03e8f718982041a7b7c39b1ec13b362bb8ecc9edb14cc03e8109020e022c05880370066107c7b5c51502c11f8e3fe87e28f9f20bc3e74f698b82192a77dc37f1df53d9e01580a89ecb0e447a74f618aee3d82788c4cb1e2113d627a84f306513d8e264851f023e1a6c2b184da9e07132c78148278996209a7b0c74d0c761cc2407c811101d3d7e28285170df93d762b5871089cf08045d843d987b2139a7adc3831b3d3d662bb874b0d921cba768c39d0aee3b42788c6ad1e213d5e3a886869eab15e47684e5f8af2397a791c4cb0ad23c8a7a8c1410af206140b3816301723d42329cd330446194a7a9c7511dd93d460918f329e9f076c1944f4d850e3d2e41a878d90221e327a4c56b0e313d1e2658f229e8b3cd43724f438af205340b8818c9e8310b42ac4f3f824a006a79ec40d0a313cee353859c8667051419883350a063ccc0f58165024e006a198c3310a2e0cca766c3971d993ce61cb8ee89e6f01f473a4f359ce2206a799c07300ce006a798c69b0dc93b862bc8ee09e5f14cc0b14f2d805602b23cdc82f0f3519063208f28902f205c3cd4f2b9dde20623f3c82f0fce13ea794c6cf0da61672275c52f09d51ec63d987b09e4f20d43e9c8110fa50c9635d82c58ad21c52087c3250652043c1624f258af20e7472f4f23825613aa790c5270bae1ba278fc521094a15ea78ec0c7095d3c6e26785589e33397400d4f178972121a78ac6cd0df93c4e2d881d09e2315a42754f0f819212ba3bac7b30ee91e7640f879c9e1b1b2c363859c9da73b4c4164693899e1a4a785c577073a1cca784c0c709053c1e265856709d53c1626584ea9e070f5c2734f01896610b422d47fb8996139a044c7fd0ff5021e043800301113bfe32086470b393bf635286b30b393bee164836c9df318b4319859c9def14d40b14edb8a6a3b6a77ac16f017206123d1c7b30f453bce29885f70e013bc63f98eef905e20b2776c56b0e2d3bae366814d1dd30b2419a4ee78ae21b141c3871e9dcb08fc2ce4ee387e210923eec7dd10561f023efc81f0fbd3b861ca814d1cbd3b7e0a081629dbb17043964edb828a058a76cc4cb0d6239e42ce4ed78d421aac2ce476990561da276ac7fb0ffa208a769c82f0f513b460a08e5e9d9f1ad4744c52d0df9209e2b383d709d11dee047828d1d1117463bd88270eb5173e2e885cf0a313b3636a872e9cfb06fc2e88e7c9d9700cc0584ec9811e02a2763c0331cba02a2762c5ad0c013b062d7840b0c0902ce2e38ec0815f02bc00280b29d8714d40b24e8f8b9a183c74781f89d8301440fc4ebf8a2e059275ec6cd1d7714c42fe86fe9d73156472e844f01611ee63f887b89d6f045475ac03302593ace22b85589d63170c2ce4eaf87e6006a756c3c309aa0f4a755c52b0a313aa601d84e5026939f602a81f68e0700ec73e46fb8df6140c3814ea782ea05cc00d4817905e20623c8c28b00a2090c2c581f88eab06f401c830f03ad1a7e413879082431a7c0908755102d0f961e383e49d4b015428c4ea38b82180a40ac5c10c011ede3db880910293a860de8035039d3a7e02881f49d3b15fc3be882910013a6e413877a9d3306f401e85b703a9200e2e086f30c011d5e2bf875710053a5e2ce801b03de167400d86d7029e0ce274ac1bd0b6a1a3c0eb800705ad3a4e001800503ea162c1214e91878e00f42db83e08ecb0f1c01e85b707c51d563aa87649d1f002c12144638a0a0ce222ec4630a961172746c1bd007a16dc0e94e8b806a02a2744c60f04851dbe417876e9d0f17047304e858b8217fa741c5af0bfd3a06347830b0d7939fe1aa834506ae24ca2ddc0430b760772736c0990ab1182640e881f0f59181e30485810c0d105e2ba8e6c8817105c20585189553183c3274aa7954e2aa428c442782de006a210c4270a02108273ec3c709ca16cc1f24e7b8e521d4a73cc60d0ab139de29981649ceb14cc0b34e738fea39c641587dc888710ac22147d5886a12223acc7590fa939be1cc8395144912be2ba83f1085a12bc2414e6d87e2121a735c42d08b1194e5cf8bb1041a2ee2328c6530b161942734c53502cd399e308855882d30d942ac415f82d214140af4e65828e05b40c64e63852a07e2730c5ad0bfd397e0b88186947f28fc4a4833d128928fe1a68343147d397604680910ab1165e2cb85830072075a72dc11505ad) (q (ReplayFast.packedGroup 6 0x183c34345ff8b1617fa853c033006e13a2793c62707d210ac79384749f2f424c7cb8427a126062c0c4814b084d429605d80c10035428e03a80690035428604580d68f9718e421684810a261cb2320c72f0c821cc23e4c07f020d1b761e783e90aba1f2c22187c90f4e1f0c3fa84070dba15b23e0c3e90fba101c3e087a702ee110a84fc1710311427628285150845426e25e8420a1330fdc0618482999309746645097833e234284ac5930d79421e03f9086a0e31b04838509382da051c0c350918d8a0c9a847c4c102113f160b68fc480bf017c3b088069fb713047ed508d82da1562832c42b03913f3e0a58fce94ef15140bd49b38d861b044d94a3394ee188c519482390461ba2373c51f0dce136a180c4db20ca0c02843c5fb09821082126d087211a09346aa826517fd4236122825b04b23012126c24d049e3052843d08719b22fbc1298cc0a10f421c5f6825f198d422e122825d04b235ea844c24d04a236d2843c249048e2fd2842c58d0d79420e01c90818b6a075a83fc0b502fd41f601d83e4a0f7032408350798e463cac37450778e463bc42b650758b8a170c28c50738aba136a838c73920d920b6416856ca0df031c0c2506d8aba3fda835c3cf09b141a63728ed59daa15b2833c6c10d862952832c7e30f2d418e1f884b50849418604081451ce920b641687f2826f15ac22c4131826e001c098505f9ffe11c282ec5310bee107282dc5c703f1416631087228f23024c3c8505781a6122282ac60f051a090a829c1d9046d41460478242a09f3be4396504d87961562825c63909013bee0b88efaa09300d40eb50478d821b922f4c5e90bea1672822c1e30461410e2fe87008c8b191431f859ca08305bc0668184a07f0fec28c47cb8ac2110c3e584d690471fa4411503d8ad214bc7828fab1f521cb281dc08b015140e619f86e4a06f0fc42405035828a059a819cef50ff940c6036814302c140be040815ea05b1b1c3494ebf8a063afa815c4bf0d1140a601b83dea04f14d47d4901ea04b155c22f5023806e16cc1f1502187d23b6280fc535203b17e4380501b80f608e27e9c55d0a3612641e78fd2a033030c00d50178bf21bea80ac7510e21033e0c680cb8196033c00d42c780a20b1a809c5dd069140461bf87189cd712c4735500f80f6057a806c74b20171b24396500980f6059a803c2d30d253dae2808f6aa00b17cc2ce50038b6e0f92800c51702cd3ffe3e987f89ffb05040b34ffb851a08f411881cb00353fe61e686950ff53fde7a284da9feb00dc1f040ad811602b27f9c14d0daa0e8c19a4ff18daa0e8c3994fef873a1cba7f6c00d02593fae21185130e013fa601980a89fcf10bc22c42cb8da20b2c349471d8a821c727f2c01302593f8e1f884829fc310c422d4fdf87d211ba7eec42f0ab13f6e03f85fb0212041c21080371fb3022c0584149829e0522739ce7309ad3f5e03f85310bfa3ed2793cf2708d91f2e3e587e09fab054c5e14fd389b239c43fa856c8fbb15841e787dd09b13f463ac88129f9f051c00d4fcd82e206127e5c5b307c13f2621684809f8f0fa4215846e9f8b051c08c4fc39cf2193a7e0c6d50e5d3efe2d783e09f4b078419c4fa3811e02c27b2c03d0b6e075a78bc6390e593b66215846c9d270c2411583369d1f174c11c4e6385920cc26e8c03b07c120be2168482905718841c8872290530784198481f8bfa108240ec6cd0dfd20461f8841c901700b401884e89013053c027c04f0a3105260a4801a90031a8c76c47fd8a5e3e8a3f8c2b91ba11fbe3628f6485fb0bf47d247b38aea3c5a3c8c1c10f211c960e08e8e8b77083c2dd457b83823a4a163c1bf1cc506ee0dd82c6858706ec16142c183760b020eec1b903b90f461e183d087a70f0c1e943d587860f5226ec4c909b911be2b7846e89b7132426d44d78992135a26fc4c909bd15b62b6857a8e3f15c438f417f8ae605fa390c5710e411c762b8871c88eb15c439244738ade11d2238c56f08e511b62b7846c839315bc23841b7836e07223ccc7b30f311fa63fe87e88aff20a42bf47b590521ed23bbc8290eed1f2e40887ca8f0b20443c247eb903e1faa3c1c81f0f051f1e40f881c8f4f20ac3e3478790561e1a3c4c82f0f110fbe3d383ee8fdb1e9c40547bb8f4e1eea3ecc7f10fb11d863f887608f4b20243d2457f900215fa27dc7ed09f51fae3f584fa8fd31fbc27d47bd8fd213ea1f7c7bd07dd077e0dc81de9e3f15b478f4f038a56159c7814fbd8282061a391c5710e450f662b483d89dbb15dc76e4f818a6a3e027c4c5331f1102ce0df80b29d3f06fc74f477b83821dea740c5b51d013a561858e948fab15d43ea41d7837a075a0eac1bd03a90f761e383dc87c70f1c1f1411989a204620e8c1bd03a1074e0de81d2839f06f40e741f7837e07da0fcc1bf03f107d60df81f483e706fc0f941f1837e07c2277c4cb09dd13a626584e889db132c2764437879610da1efc3c707bd0f861e383e0890715d424143fb87920fea121c1c1048512162ba8484890315d424044878aea121a244c57509111cce2bb87328e5b15dc39647318aee1cc216bc1c305ad396e0e18e5a9f770514734418b8af2062a0c2c5790309061e2bc81868e5f15dc3974f43872a3d0a7dcc6cf0d2539962bc8e649f6f04fc0b0418d8af206327dac3f1096e1092220c42b0881) (ReplayFast.packedGroup 6 0x430c32044878192192424347c98c3e124433a461589821f222eac42b0c3e1c8c41988350f8e1e743e9880f08da19dc33a84f909e20fac1f685d90baa185419383290dca1a2c74e81dca2cb15c477787e722c714f438f51618aae06128afc56120d541c60d781b311d1282629190708fbb14743ee4a05940a282252fca5714bd43b624b90ec900716b4401482b8d8a20aa844c14703090bbe17b82ee87df091484443c5878a0fba5cdc55d173513962d984e4a19b023c8664efb872a3bea392c28d0e49420e18a908287b314ac1ec432586fe0c928aec2cf1f7142be30f90af0e411c7e360871ea2b71b3c77c87309d57132c7554f459e8a135a8acc49307d211b279cc6d51e71455e0b8857921d145560a081671dea3cca87bc42b21ed454e7028c2d087e37fa8a8cd851b8e091c71b514f8a060cda8a6c58f0b0e181489f86008c0701ec3014e4b82b61462724ce491b8a1974725514b98ca328416e8c6e8c9b193424451498c46187c44f513f898244fa8a3c3c7079214cc211509da13a39d21b4c3690ab1451616e9143a28235bc12e8d52a28309141288da4a273071c63348b18aee13341e488ab8daa44e209bc4b1026d22a6454848f093222aa454c8b1092622a209bc3c7079604da89fc3c7079201f4299841ea09712e482548cf8e8e1d04467513d982630bc1258c02a0970f2c1e4904aa0bb0f1c1e4905ca27714d426683c90d9a44e60a28518a26f053419c513590a6069443a512ba25621d2899c0bd086a120a802c74f20152e6e28d856c902312d44084b9397262e6a778c5d30d052cce0f083930671139627283e296030e6c3974ab38bce4012148c0930c1e0a42140c56d1de21c8213ac27516022ccc1408ab2a263002c0544adb95b644c412c9132a26344c4567513384ce2cba898c26115cd425e28884ff02cd18de31b86310b39234e46981ab1229066e0ca819b212d2bee1bf8afaa25f070c0e08370a25b2b3c5978251160144ae0c9888c8b7706e42dd512983c6015a893c2c9074d449628884ff02c12da607e80a8964700240584adb96d22c8c12e8adaa247160c0e95119a23206da5b7c5b115bf00d40e9450d8a1a2b7a553c19314051436286850f0a2213fc5b78aa6a24306940d6892ea23f2c7c1318b588dbb149c36e511d8b6208bc88dc02f03a544561169114a2331d843bc4b6f84d22dba88bc5cd03ed440e28884ff02c52d462e381f695f72bec1db910295f72c8c1dd8b50958f2b1c58f8acf03fe2be2563d117158e084457d5117840a07f456b51158b8e01340fb51138b9a07ca888c05103e12ac61678692943301340fa427584ea2ac250bc04d1417171c0fa4a058aea15dc5028a0b0aea15dc502862314312816310861f140928262ba8577144228243138a16a21b15e4884910d221f06b40d488f2a21b44242bc910b92d606d446b5109833a064c0d088e8a20f256c0d689e6a203064c589c1a113012bd60219100956b17340fa41df8086077a558cb1304e62ad22efc5b90bbd09d62ba857904de09d413c827b15ea2ac4028808b01b1441614980d8808b01141419100a2070ed458f51018b7a077287fc5cd1d3d43f602880d896572cac5aa8b1f042a2b5a87dc5350e010bbe17782f31a252cae87d8b2b04322b3a87dc211043e2b8a3ddc0930516090a148c29104851d8e3dd8762a1f3189c39050f787d2124c23750f5892e0722878c68f05ad29a68788c9d19fa0b9c6f040ad805603dc0564a5f94be296c2498a68a1e70bcc16f8cd4a1e343c464982f319dd43c616e82df18d543be87782f305be33c2877cd0105ce378a52bc49f14ad43b6248849514b1295e24b84a514ad297e247849914bd43ae025815b21b918d629685690d5a1fea240c63507ea1202874c56b0ab1106620c85af00620f8a873c521092615b2872c835106e1f4c044846d09e215b2039c52f00e604a40b050e3982a33641348db4a1c317cc37f43e1806216bc20c83e0a19b00d40584d3b83b60e4469d4b9ba19a33fc65f820b1735433686681ff042e2e92866cbc1040234fa5cfc5b30e251b7624c86dc97272e7c10a820904422e4a5cfd0cd0436080c5cf50cda19a2e5286fc60f20a143760168084a1b70014009812e9c53080c1048cd8839b073435c83169a13436c7148d1704c23422714c25904ba38a286dccdb1b7a099c6d650d98e8641a286bc5b503a11e6634d8798a1ab366c6d582e105be0b746ed8c8f2106339a3cccf63023e1f943cc8302a1a73344692824b19c943465fd8d2504c63392867cce717fa098c69350c18ad2140c0de90b703ae160c2c390c09dab3b5437450c18ad2430479450cd841e32da865cd9b19ea09746fc4c97992e432c6ca824519e1432e125825119a9330e0098134992f359c6a8825d1985324672e90a7015131966488c9719e60bdc6324c9785ea0bcc64b4c919bca324417f8ce88dcf1a6c37350c9806604d2863c565014605ea163c5cd058d170e2e186d8a18b00ec00d50c38ad2430635b8710a0c717ec83150bf8abe15b285ec55f093e15b285dc55f093215b229dc53b0fd5033606880cd003542e604780aaa16f00e401e84e8a16b163c2ca864ea167160c32747cb89621f2a858cfab0d0d42be2a0846ca15b13042fd8424a157130474847a38f461f5a0a5c5150296120c21a801a904f14ac41350a98486))) (q (ReplayFast.packedGroup 6 0x36c137839b235627343c2879f13a6132428f869b00ca20643cd87e706520fac1f681dd0efe1d840008bd317aa2ed438583b717891e7e03e85691f6e22c4903801a8f0b01f489442259346484c4d68345070a1b0c2bb853313023cdc28587a3132207c40ed838f054e35143cf879b0e9a1e143d4881913b20f0440d85d905f608923d1cf6f07362e7c6cf416ba42626b41a283850d8621c443a85770a6601f4791837f13a6132428f816b220240bc902923302463cdc4ec850b0a2e050c753801b1ff6264425789cd016e188c3d18c5318ae1cac62a47a3827a0254049855906e215ac15f89c7064e1e8c8e044af9d5e02f4257416b868a1b0c09e857302d626441c787a10f361fa440c83e70692174c2ec8487884a13044ec416b868a0e14361813d0ae63dbc1cd89d90bb20d24411881910421dbc3cd880f064e0afc1b6816b0aae05fc05a8fe3139a119c2358486a46713043a685fb0d1148c61a2834f1331481e8bf9206916314cc094803e88fb051436a8397245a1ccc2bb84cb0ad214bc45885191d4e172c1fd847d0ab148be1688134a45b070c0df833aa253050c894446f81fe042405a848b08dd48ae8478b9e9e630d141a78f311e6d48a60c99227834226ea912c4bf0d0d488e2fd8752a4431a9c803521f86ee268a90ec2b513b1486e15c85d923d92e7e4ec82b91301121e2ec82b90ced0fc61f8848683d7053c0f543e5973e0f9290cc5690d76404290bc0c90c7a1eca90ad0991d4d10261f4848d0811484e0a28f36a42301440fb4f4f9f6e006a1c7c13d071e3d3a7e8c3e9016e188c7e8520f806604ba417c4b3105d483603d8108a41744f412b82631aa51bae24d86eaa413012400d50138a4e404a166c1730599481e05d80fea40b01dc093815ea407114c814520180f608c2891c035011e448c12151ff896644ca8fec4bf08b947ee05a80b7020e12e44e648f7855e0acc15a88f6a3f326e424689ca87b7014406a403f87b6202c85390b7007d47de1538982a3eb123481051f39dfe475a8f8c1e10daa0e8419c509b87ae01f484d51dd834247728f7c5070ab147b630486e2833306640d08193124d47ae1c482ad078147a62979168a3cf16748f2c42f047e184a8f1c08b021141a62919068a3c318ec8eb4fd18cee3f44238447988f214628efc4c10d11101e2eb85270f8e101c27b8f20a3bb066449351db822a0dca49fc345069e0d5c49f481b86a2206a7fdc39b0e663fec1b743f382860fca831c08120c547661aa834514213fe636a83970e653cc60a28a3c9d5f0fc425b8f309bd7020473b4ca99bd632a41738d189cc71ae4354859c9037176437147dd8c2210da3e1c3c91d5d0f161e287808dd715842eb906b0fba39c427b881b1e4116ee0f08e62821f16ec08744078f8e1f0c3758ff9080d475e36a83a10e65475636183450dc9474e1c6838514a947468e88a350572281a8e8c2a7055a286a8e7c2a3140d01a6034801aa24f0dc4893836ea39b1b4c39951cb8d721aa477f51c986ee0f028e3c74d1d99471635b8718882f12dc20b51c38bae126c33b51c1892202dc8c440698292079c03480c307ee015a8dfc07f08490be670382f91a0946f62e68236a377173c0fb51b98b1e166436c9182816708c405982388c9b163c1e48595079619322c4c5890b2218028dbc51f1fed423e03e908e958b2bc456282e7169946d620a84130472400e01e9002a3670f7c1ee8e91006216bc11c51b1973e0f728d7c5830b1618028d6c03903a946ae25b907a83e307c40f980530b9d3aae7218dd504b234921f9c3f31d552dfe12c8d26940b28145bf504580d241128d4c06903ce08c2224c2390bd246a2222c4450a6e11227eaceef0e3d2e465c88fd4a35308e411885c71cc13efe2098fbea34f16dc3aa51a58a06141419a51978a0a140c19b916d232d2e460aa81591721386e6d28e150cc2386a877d0ef193e31b416e8c94a34713fc2ac4fd59faa327a8d0c42b091e189c872d0e50e45467e1f98424a17f123c85f519d8b6a07528cdc63d019212128ccc57507e23aaa8cbc1e700354656291855f0d3639ca8c9c3cd210d118e2818462a30b46146c3519187e244ca81cc6c32071463e02680829ce712641e78e730ad942562c19094920b12644824e97847e08f474b518d8b6a1c628c5c80b02c119d631191891fa219d28c4c62320c9398e1c98e62a30f338c1f78d5ea30b35bc36f8d88a3070f242668518a303186433a517f8aee132c2b48e5ca2fb216c0d088749f6f14bc0928fb6a2f721c40d08858a217442488541eb818207ac8a642cd859a04628bcc4fd0a160582869d0d322f209741228d88a2f337541288d60a2ef308426a8be09b0745dc13182491b0545de6e082571ab1046609f8118a2eb36bc66e82671b8145ce27e850b02c53ea62818fa8a25303041f99128a2e312e483d516f97d22f7412e8be0a2db070c0df8336a29f05148a78166a2d736bc6dc84d5190937f66fe83b5077636ea6fecdab076e38221d7cdfd076a0ebc1dd8dac9bfb45ac6cf83b71bf945ae1d983ab1b3945361f98056a28f01f48a691469e63109420f85af07c9219e024802b0105019628f8f3080c7219c432801a8003018c00080648dc71b8c27986eaa2d305148044fa587421b540a28fa49e8b149c2b083cf0d363d128b3c3991cbd3f8e25b8fe29d3b) (q (ReplayFast.packedGroup 6 0x206e2f586fa902f15d421684b123de3f223f8c6d5074248b48f943f1896e0fc22f6c4b72321178e2f685e28fdb0e4c0f090a504620cc411b829705a616c474b45e38bc616723f4c4cd20991f866698d2704ae2ff23ecce431afa092c6dc47a3897611623d0c4cf0d791e7e16881188f270324259842d09091e1634d903889af157426b478189961dfe2ba8f408edf00e4118470583da0a7a320c39b0c8112062ba84811e361672375c5e308411b8e0ba85588c4b1a6c7b18f350dc5186e2498a688c2b429407f45d58a16050c78c43f587ea14621bec37d218d0d462ee83510dd116fe34d8a0889cb157c8d044af8e9a430c7d58fb91df112b61bf8712890f17641a4446f8e9a3bb2235c09d08dd0fb672e80b086271d34861831287d71a5482343e78ad612f403f8f0307ae1a9c2108fe70bd10c4e8ad872e858300842d381b6817b453c1188069822a00e409a40478326011a032c34506ae251a023c2c1008e01948ee81a100d2276405e82d9069e2774360838d062502f60d089a3058247740d0804700ca01a436d875308d501a64ec806913460d3c05e89ad0d860e14189cf21104a1ec490e921f078102f64d1834f1f4a26441c482ad072e367a034c5d710e221d429385731e46403c902812313a6046c2648069135a04f4361834510461bac1f383e9138e2734259842d2266406424140698bae21c443a852722d23e94280899106260ab47e889cd00d20fac05e89c70faa1584835861d0fc2203c8e143eba3fe01a2189c87110ea122c24a89cd226601a2183c03b09c9030e1a2835712390196160817d00ca0d141a791dd00f6403c0d089a322fa26b4061837f090d030e3a68dfd061e0c4c183917d22f626b411c8fb90daa17bc82740958ad64042032c2c1008e149c2b9817d23ba01ec0d083eb13ba1b041c684ad07da45f48bd89a3135a04f404a89d300ca3d1440c89c70ede3bbc25f871f020e151483f409580f6149c26585690a5e3edc25783e9139a15d425c920d020e429c0618094895f15a4360916510321ba437285d30d2a1fec7828719095e0ca40ec91a7046912be36087a10f3a1fa4419916287db1b048b4900f0a5e046c4d183ed13a512b60d08047058247741f589dd071a1b0403d85270ae605f479189d306fe13241d7917d090e26b41d3813d22e227341f487e910461e842e990530651121e112920500f645a416485bb232e05d48938093011e03fa1f5c1a100f6149c2b9817d0e9a471c7b7846b22fa45ec4d189ad132204f436191fb090e274c26480651e8a20644e387e70f960faa243c74d090e12fc8588f5c890f15a43a68527138e1c4434a90b12072122c25c8819139a1f3c7e3446b86fe37f221ac50320010fae1f489cc878b1fb43c041bb8eae1e540dd438f8bae3e52166c4e91f963c12160d10103260b3402383fd0db60b0430381a10db61d4c3f889d885830b341aa80470bba149c2b982c1078a06844ee9067071e1ba42a2853d10321dbc77787230c3a26b409e882302fe0f9c1f480b50f6627321e2c1a123a50b061668355008e177429380db03422774360838d071e1ba438387051032209477787b10e460abc1e08377243e0b24439886f063e195c6cf8da31b56363c1c98681058226446d08da50f261e5431386250fb21d5c30d84ac871f1b047c242cd832606840238355059a177429391c71ede26b44c886c30692205c1c742cd973e17741fe86db0c0e368a0f5c039039d05ae1a7835506ae24c2023c193033248a40d0816b059a3cc40f5906120ce474c0fd857302fa27744d189ad027a0fac4e984c90a3e019440c876f0f363bbc3f383290e3e1c8c02385bf0a8a05fc23583c500890fae438906100fa1b6c26585691f6e22c41f583a7086a1d4c70744358a6601f430a908f215a022c3e143eb90e221d403e8785003602ec7b880ff0ea6397490e8b3a859b064c0f58f3702860894902837f1e4641848e9853300fa1b6c0be887510e226b400d8ea7068a12bc4e682cd13220e9c89380b70126314a166c2cd0ea637f20f5c19303d5025600d8ea71cba156404a810083d701f41f5815f02363cc44ee89a30d820e340f589d30a3e0fb634d80651fee206429c8fd483d7268c4c0856903d626441f689dd0d821b6c4ec87530c421c8c41987c710361a5438843ed90e21304299807d0ad222c47db908f1ee6022c3e1841f07ae3db20f5c3d90ad222c40ea807d1f6e132c4ee86c113462604439887110de3cc436d914704de07ac4d68f370a22050c00d8ea7017639742ac8f712456040421a843113b2122c4e685d5138d07ae43881eb0726006c05d8f710ea6071c68c43eb8a6601f4791903523b20fac0c9807d0a6640d4833857313ba26044e989ad1322132428f813d0fde1e843cd879d0fd2206441983e7069220ac2e9848687d701f4299903523a63c8c0c9822500fa14cc81a90670db6451c43889dd1302274c4d6851f027a0b344ec85d9069220643b78eef0e3e1c8c2a2861d0c3e05fc4e680b5082d0b3603e84c11ee2042405d80c11ef63db2112c123059905ae0c981a1033248a42b99213135a04f43618385068a05ac4d1822507d626441f689d3246601944ec88250f62487c8f543ed90e221d403e85691f6e22c479b81430ad2132c2bb8ea7003615648bf809501fd0fae0fd83450d8621c443a807d02a2) (ReplayFast.packedGroup 6 0x416a5c7d20d193605645c7520d82aa054c5df505b8462416c11c5207828246b28ffc56b0efd47ee90282250035417e87383e920bd47ce24b861f20a547be2fc8688a3d70e4427251dd830a155c78451d383fe368a165c6a905954076366901ca39f155c22c50b78da20b4c19a44ed825613b2836c7d105a241b22d9c69b0d860cfc2d9486f825621ba235c14122cd1026204805908d52086362839110413f1e85b90809d4b3a947e3508d89a24232733c6c71f95350e1e78dfe942f399c1b9422d845a285a69bcd4319720ba469b430d8d1e0c326d0c14302cd34f636585e10e0134c618890d6997b32f46d08d3d03fa33f265ecd3119be081465e4d3183fe0844698434782760d1a5cbcbb1174207f45cb4ee59dca0a728e6c5690d5a4052862c07d1e6e41340af813f2189470e69f82151a59470617e8ba2a22712f422f427f9a5e314413f8d5487bf00ec1ef47818ace1e02162c6ad058907ce0f991130da61cb27fac58d0c091b9e08f85630dcd3efe2b487169d73114c7df4807806e3ae2402c5af1fe9077e29787fa821b04340ef47618aee1d4a0dbc805100e06dc3b08060a36f0c44840412189aa009c086868b05d604828d6c07b1cd129c64e481ad14e12cce0a28b329fd714c47f550438a621b3482151ab8e8a011a8d3cfcf0a3111ae1f4842b08d6110a829d05317351dd62a08774a3432c7458d832115ed1c7687386270fe61f3c777871d22b146462b486ad0e21462e364872e901703147cb90a7101603fa8c4c1710ab121be35a886e9e6315a42ac4a518a6a3cc24d7c9af035a294280cc1411dea406479951658d461ac477f516380f605928afc741071613928adc60d086d451e1c083c0a25304fc77b510f8a26107a885c47b0ca10c562da8314a20314642078166a1c7070c0df83308e731cdc39c8a1a86df05c41ce836ea1b31cec3608722a07f0d542ee86c1207d41e61c586270e761b0483c477383e6444c8e64771873a3d622b9c69b236d14ee3b987d30ee215cc1f480b70a7611ca86ac0811ce942c609f81231ded42b6065828f2125423e16e8df6a113070c0e08372a0ff05040c240dd81be03745c148ab8aee22aa775c143009d2f6e12b8cc097132e240738bda8bab04fc2ea4d119cf211dc21b4cc7872a3baa1f7ccc721160fbc6aa4cc799b234441258cc69bbb05bc0c24ca1815e15ac72e42fd842e082c65d42f999420bf417c42fb85f633a2172c2e505b533ae6ee82e105ea33aa6eeccf705d23772839c62f206d41c629a9042a05b1a94167902ca0db1b3419a506b828a0cd23e8cedb1f7600b409a477589ee11ca29fc5730fa21f5c3f587750a7d3f767ee859c9dd31b34774490d80aa07d2473c90d035a239a829c1c90fe5413e1cc836ca09b050c0378e74859b202c1664ead8516171c74f47b78b5e0f8a1e8c43b08020f4234ec4d51d5a1edc34e4a7f94f21d0453f4a899daa2a2273ec5c700a739f40fb80530a3119ce7e683a68cc7198c339866d1c99411e054808d030940fe3a3857c8d234424887910a86371a34348831a83bf0c840ef50018b5e18123e1c5330f86006c037841e943b400450e4777818e12e43bb503d8c7a1a1a81cc049214140be0a0816722aa406607d900782da0612800c1ad13093fee0a180bf03093f8603e85330ace0f5c41384bd1162107c09287c3014a3f827a3c1ad0352235279dc1a9035a23ea64ccc9905e60b9c6f34c9999460b7464c430d861a396a547c00d0026035a544ca890e7e1d245464a8995121d045474ed58e761d143a38a8a9c0f187c0e4469f837a06fc118457d8a463b52161c2af239d06361ce81710e5e1cc428b82910319077e74d869f03be15f416147638b46100c000876307a1353e0ed8d4e9bd300bc0eac5b103a937960ed8a0c99e71344265813497a714bc094918a8eef050477a8185020e05b479943d38ad2430c79d8710862b0c548d641b78b561ddc3da83d3036d14ae00280d684cb09945e942e38a5e3d1a01fc52b007d0b6e16d8cf31bd20bb46f242db85b6344c16e8e0685b70b6c1718d049fef03147a141c98f9e3bbc0e44fe383b60a1a40dc6cb0d8e167476b881a9fab18e48024fd1801607d27e5c5350df933fe66b8cff041232e2633cc6705d63412132cfcb04ca096412d8c3a84cb3f2c60f826521c53f2e133826904ba30525e9cfcb17a62fbc13590e297a709845e94fcb99c62fe412f8d109f8f173c81f4a3f927e28fa7d5c6370d053e561c590589f0b05047e64f738e76011a7b8c6d50e65072623881c909ee1c727a8c51503093d0631e87928a7f14fc0bf43d3823a0f4a650cc9b19420bec6334f319ea205b48aa4f278c22090a78dc1450d9a45b278cc7511de53c1e24891889df306948384eaf8a3641ca3cfc1730f3d135e28d84d69d2f1b448034e6b8a3a457a433c0f710cd200e33d88029a3305b48444c918e9a40f262bc4cb192131562b4871098a7148c86c4bfd85b24352410c48d1e4d052e0a3814a8b67147c83644b1885e184a240c42d225e12c44108e6b0e3216cc2404bf58bee1bea5eac39b0e6518ee31d900497a7098c5fa4bb58d961c025cfc5b114d300e40eb41e583ca08da504c35b067124c626884cf05ad1fbe3a78ecc813708f404d4347868e1fba439cab3047121be2968f06904b17dc21048238be21bfa410c62f102d)))) (q (q (ReplayFast.packedGroup 6 0x245626784d10a12142c50482d6919f2bfc10e88bb11522b2416c8305021a2c0a00fc8a9159216c45498aff043a22ec01a8b6f03ae1d5411582d9060a2ae45798b03003e055c08680430eb60acc02e48cd8a921c6245dcb0715fe098458744258996141c27e8423084a114c80148b782ce04ca457c4cb115d22ce03f80ae915f0ff420184051612480c58548ad806633ca454cb0f04ba2bfa266c02b099a13440459208914f2af40ab8a94914b13f48d148a18b7a0114315c3c50c55227e1238c3a913b09841258c050eaa2f7a129c253113a2ffc12a8c14913b09ac12b8d5484a7307c6af82531b69226e905913d049235ba44bd20b1b49225644a825b04c60924667489591262fe41228c0a9127092c12e8bec8947096c1318ae485f70bd484742f986aa0d144f240d586a6283a00bc4a70956296a008c011002e0352177c2e506b63192176c2ed0946127c48142ed920212ac52c42e585f20bb41778c6905ea329a16dc2e519d60b6a178c145066d0b9617282fa85db0be417782ed05e231ba448c7530de61c62368c6d11d61223e44782ab057a28d2447c8f9055a243a43fcef91e8e249c0da88d090c345dc60c44fb89f6218466b82491989218612d824f1aa5216e322900c8fcf226c0d688608ec7008c3b141378ad604da2d4c74510b5169607987e6858b1d4416241218b5204821e8c5a507a121ee39f8f948b57157c63340298b5600a2439c43320e521b63a68f168c9b19340d747dd81321f72434c0991e4d1eee82581ae89030a2c74f858b0f7511264398448817b02f40984137826e120242dc355243519d6248867486a3149c1a84857a36a46ca3c2c51f0f091e8e2b587a290ab1b44910484f8ad24712426c30f007204b2014c02907a9212e015903a909300ac0478b68852b0a5487f483b86c639e2102c207040a2e5a41bcd0104c62fca416c65b135d194e41688370ca6087c10e8ba4906f20b45d08d2d044234fa416c82d106e081c1048bc0906f20b45d8820f1b4520b6102820d04162ee2101c82d040633fc102820d19c120b641691c304220864699482d997232dc10f8cbe840707f410191d28fef15e42ac850b030d1fa65f28beb05c22f8a03cc53300f205823f3c0f101ce306a2cac199224224540d9896a8adf16147d644f78a6a3ff2238c1350036050c3fe41af835e05f40c9917c83f3011c34841af89ee44d42b781f9028213dc2bc81af0db621b41e584cd11961b0439d8ee108d646e444d85330a7a189c45788350fa647d4238456f9da207e227bc4f703f114f6313838b0e4513de1e584cd22ae14f427b905d10d206bc360886d22be14140d6916710c114f627b81af0af21b6c0d68ee12372050491e44f7879613348ab8869073a427c27b886d035e148c85f87f30f9e123c05a90650c3a13962728f0a89ef06bc36d8735119e3fbc272c5171e4907e642d81ad1119072630f873f0e4506be0e4912b03f2139451081a9035d1396510883b034a20fa238d157116507e6436887b039211c438d85950b1e00447708faf114a226c32a81f90c4e21d40d28853240e13dc447447188e2139443d44719196072643d924b24660724238924120b911c6272886d0b2a163c466864b0a7a11ac238453da292227c2c780111dc2229c0fc81b310ae481c44884f78682076c6a044e59f5e42d2238c87f10ad072643d9243249648cc238886d0e82123c2af842b03921fa436290e50d8a0724272848f0abe15bc30f87f70a4a04ec2b6882d0fe614f43f383e91f5e13da3fbc1c909ca20dc29083e9091e157c2b7856d105a1fcc3fb853d0f9e43dc3f580b502723e140c58399109120de41b846b10aa22ec42648379092227489f88948fd313947708faf112507261c084e5091e157c7d7909f1eaa212405a85250ada1fcc3e781c921ee187c27bd24711291396247855f0c4e13cc272871d07020e4484f80b50392414c3f988ad217e14c429291831eaa212a279c48f0abe13cc27b856d1ffe3b62238c86d11523b847d788a1216a225c45b862707221b143a087e90e4620d441b87d3011215b4278852508e2213c45ac0b51f0922a64368497115222ec45a47e98ab61fa2927c07d0845492e0da924aa49b07dc14c524b835a20fa924c6c90e962c02857c387215d491e45d889ca487490c919c1a1246549163648b00a4870f2c2669156a16b1b2492090b51e154906364874f1fdd21ee43d81ad118d288600b80111f0a11ac06b47398e72288291fc1a911cd48f60d98846835f06bc423523b818a41fa8a5c251163135fe6bf8dbb04963912434c1ad10d139ce26683c90a5e22aa633c51b1ce521fe0d3887e98cb452c63282e105d2319a17dc2db24720bec675523985b60bc467548ad878e18d445652379ebe3bda91ac34105720f02919c1ad10b541760d6887e835f06bc41f48bb89824172436c86d117513b635a84ec90db06b443644e98a5e13a23f4c57902e21fa2276c52f09d9452e632914b05be0b9c6824de9845e37a28c1c6cd0af205348c1522d9d3e0ce2915c26919ad48a60e38cd6944328843a18a1e82d3143c284861102d148762b487fa98071b3436a87528f7f00e418781ce8f7b2ecc2b0c0e1171514ae09a80030a5513ee6098bf3048a300a204c56f091a0fa42648561079e1ef43f384fb0f4e1efc3e98408a4271ff4517520d80f6) (q (ReplayFast.packedGroup 6 0x359600990c89abf1b0c2be4d578a5e132c85383ec8db31a3436c42fb9aae33c412e82fa9aaf0b7417090d099eb023c76540e581ca2b32570cae11bce33d417a8dfa95a30bfc6cc4ab7956e2b441758aea99e32fc466a826319e135562c28ff49a0f18142d68f5c95c32b8468382e91c45333e8698ccf192d2dd664b8b7105be2dd2667c2e116e13306001800b01612c8e1e58b2287df0fbc6aa8cc1048e09846674cc199c609546604d5587de422c1339186985b30b46aa8c1304c230ba6aac26b04be3692616cd9d185a098c7024c0b811e355218dc2cf0d520c6c3494c058d0e17043444b238792120c0d7463d8c7a06bc31b489f802a2c8a129c253180a302c124889e981730146bd825f18153016130826304963012009c013000e02c25bacb6916ea31c66388c629aab00ac0584d2b84ee34aa6a0c4cb1e6134fe6b1825d1b15334e6698cc319cd120e25c84829933002400c813496e332645b8481b8a6a34f476b881b1f9534ce0ae8cf31c9534a600680030269349e01c88949a2f363c674825d1bc52dc65b88cd698ef00cc01a8c6498c314bc6754bb9977231825d4cf0d0df92e3625b8f6c888b126c1e7844482ab2e340a9815517512e365c6815918ed2bfe015884b208d225644a8afe99ff00bc88e90810df533ae2b487fb9eca1fea277c56909dd31f61318d5098eb31d463b8d7105d6359263acc7518fa0b7c6b44c7585ee0b8463a4cdb85c23312664cc7304c62f7a662cd61181a098c6c4489b9136092412b8c8891372f841258be8912f226c44b47fb9f8e1fea661c2450496349a65fc24504b6303a5ffcce71ac6093c6114aff95fe2f6e5ff826917b52ffe5f7825117fd31866308cda9933450c662824b1a0131c65b4824b18d9250664c894118e1329e83a860498df31bc6538c8305ce363a653c2f305ba3202637ccd721e6318a633c013000e02a2630cdbd04a2355a61dc00519852fb61708ad097d7098c58e4b75847609145ba45e18bc23b5a41bc83719ad2f961318d0097c716c43aa4bc18d421aac2fc8faa97732ee468b82451b012ee61258cc8976316d48244ba584563c4a5d0c02f039d2e5e29a8f1496ef378c1748e1c96eb2dc41798c7316e709446444b71a282354a5b4cc7b18e609746304b15a19e097412d8c46961f191c3698bd4961b171c50c81451f762c2e73a860696131b540a68339160f3fc414a818a91e304ac0af47398e7228720d5c3151bd21bea0cac19511e206ac4f34195960e06440ca88f4960f23640cf8980960b159c29687fa8357067c0d5895a951f14cc7da452b951e14aa080c5570a9a029c25980c708b600c40804b03885a3e3257fc89519c6357c1278c1e95e73a9419b4ae185ba0b846944ac98d2216542898503249d2ae64b591ab13b11b8e12188690dc5137679a84dc94b3044c1bf813486a7296473f835292af255c0d289da92933974765435386a60d044a44a9d953a2ae46cc82dd19c92ae617a82e119a92abe60882e118412a766d48cd705d2363a54bc34b15270a9c1e04a918a6a3e0a52dc09301ad296652c8e7f127129661a18e7f1425174602e85d115e929164e381b31241288652c81ad1369283e3508692941315ac22f4a018a5a14624f2cd851886093c68e492f851603fa46ac8d5125d0a660df81c10531257e0018fec92a7063c46ac195032223520d1c1a311e50c0608f83009283341c16f8cf4926b07a419c4915800a3f923ddc1411ff63ec2008c3c9035e1eec0088639091123fe8b48690832f065c47448cf897e1162454c50511523d7a45dc5af0b5a1fea45bc1a112bd22be4af81ad13d522a62d687008d3b064c0d68a008b473ccc0b04425823a249a20ace990ff5075601c81d4862334bc1418db6861f3a9419c40cf8732033a182d00f0b2908a6114865d0cde2dd2114cb770cca2dca077c37f01dd043655f8b7909aa2dc2077c25f004d03a619089ae81cb039410a8213152d0396548822115c1009e1318b66803f0d8419a401d91522b2400e911d15fe007c4548ac9003a2bfc0de84cd155e0394070802681cb22a4564801d005e22ec8db8b1501ca2c2458684cb0a1213f44568ab9160a1bfc26a82f70dbe2912013c8a91592007401788bb236e2c5458680e51612168c26582d9061e0c145828ab916061b7c26a80270d16239c34e80fd07fe2c2a072cb0d11522b2400e802f11762bfc0de84cb0a12142c27e87650b6e105458580ef099a41240e991b7155e0c14114807f162a1bfc07280e881df132c4548ac90eca007420a8b0b0b6e2c3401788bb15fe142428584fd153a03bc7b281d3236e0c14114807f162a1bfc074cb0516060cdc57986df064223fa00ecb05152622ec4548ac90a1613f40868ab902ca055c00e8b0d062203a454e8035084a22bc8db894105ee2c52074c31111522b247b28aff152603a400e8b0d11522b2445d810d1572055c10e8b090ec610fc5874311803a2c3454988a9159222ec0868ab902ae13f4285816515fe132c2848311162a1bfc36f895309aa2c243b28425003f2a741318b0e803b2a4c4548ac91176043455c815709fa142c0b28aff043a132c00f8a9d003a08ac49a88b706222c5426a8e8d161122de4548f131591043626584d10a1613f401c830f116d00765798043003a2bfc074821d1176055c02e875b119e245458182df0219) (ReplayFast.packedGroup 6 0x3e3a390c62107161cfc15692071f0a02d406387e706f234ec5088a4d152e1ea43e78eef03921dd43904d3b87161cfc156882b141a3e3a3f3c621147a37947a6882a8f930b1c0bb8293002206b477082ad028229540d48fcd1226031c903865114fa287c8888f7c858f05dc136829300220b1c0d6873f0282288c1bc87c90d8a0e1c19e81a91f9a23e40639207145a47447c781c88f9339bc7aa4417835223e2163c1ad147109b60d681770a6a0a4c00881a9032642c420b826d058e1a423c3c6cd20d50b1e4f4873f15f614d46c083a713da20ac4188e710f0e403c08d82c68f0f27b44f4838b13ce0d045a981f11a750b1e357807b012a10d44fb8ebb058d09b60d490b10a6a064c20b81411dee14d47fe802d0e7e42c41bf8efb02e23f3489780b504da1e1c47e88431056034441a890b0fa63c1c04a89068f0f3c54528426d8fce294447c422d8d9a051411641778b2a05dc1498011034a06b47708959127a250c4a388811f1a1cfc156882b06f23e3a0bbc293002206940d689591df60dec39f81a5035a24f44a3882b10721ec441a880f106239c43c3837f055a0e2c43f86af246a24dc3e4811b02ee0c740e2826d0c3240442b5894c8f9302544a686191cd61f244a58fd7129d0256357809495e706a46a1429385262bcc2358a909a87243c46188c114a12a460d68a9095e70a4c553c1a5035a25523a7cfaf10fd190e0d68a8a852706a400882930e7e1d24579864312262a9c46588c90a6a134c0a080c5030a3bd40b68f3302c243243a746438e7e1d243214af38c86244c46488cb14a22a9a321c1a512b1105e48988c911964554501429386f60a4a0a1c14300ce059a149c93b09a63a7c49d846b0c861a4400884d3035a064c26f89eb13da280c08f86c5070e0cf414989e7246a1ea43d58eef1ce2072439189f90c3a03243c9841713ee0b1e73589f28527223403d900f1cd230ec0a1813f0036432401c80ff1dd2032414982c713f2187c7054643927611ac348902d0d5e24ec112837f002211ac78081ad0326137c44689ed1e16190c57947d59a8627ca321c0c90a6a01ec9028e69086a14540a186ff00362acc32187d49e170e1c362888d13f2072441c87b1246a279c03d92051cd210d430a90a502863aec0838dfb09853c060d68aa695e727b44f382b9068236724abc56b1e0124ee43f8faf0b29243628c85cf121922160a085350d9a3c2c76d87d11f3a134408a8af291073b842ca488187160e1c49d474f82823bd40c2816d1e6603fa359c5fb23bd18ee0a286d522da0e8c31d818b160e031c0d7832a8d4b140c28b91628023004434e8ed10022180a33ece6505ad18ee36a83a3226d0c461888c508c730e740b883728c0706b44ab40118c0600447c144df835a064c44444d78ac6135c26f811f13d5186e22684550ab1004600884d3032640143a786c921f619f477986390c5a3fbc31d81c3037a222464c88811106186c442463b835e206a008c1930a6a1d3c3648d3d1f961acc352874f0d9240147f7863b0c5a00442ce81ad11113e364a1833d128d00461e580109f07180c3a786c91fde16527afc58d1ebd3bfe32481af1dfd3d460d4890e941b0d0419e8a0c8c07180c7a88ed10d213dfe2f88ea49523064c4ff4603835a49247a8874b1522180a42dc5550309180e0c98ed11d9a134c4f58889111a27b419e900b0a6a1b2437e87010d421aac76e885b0c062aa40b3815f027e04d4864803909f52a463a58f510d922a426f2cde514793dee0c989e89ebf164c3274f518ee21652417c0c7105d39fe2e683389bcf188c8ac4b338c922f52068d04101a2006a515ca2b035a2a02515ca2b035a2a0a515c1ad247e1d145998a2f055a064c4fe8a751f0a3b4406387530ca228ac6ec44f583b613d424345018d8221ea195d1690a02403c03d81451dea48140918f97232e006c19580bf00ad2cce53a8193035a11ac4fe4a87872601ec2dd8b3303c2140c41482311cfe3e6253acde7034a2542519d1e3020d28c625c919a945728cc5188a750c4228aa519ca33150d28c6313861f14613d1e36291ea9e6b155c1b64f31816a3c1a793ce0504ba33da78bc1b312493c5606381ae9e1715e478d913b14a108b629a86ff02ca08b419c40cba126032c0c54e939d2600340fa4ef98ea240aa301c07d0c051fb625f8f7e8edf1cf441540bb8fda1dbc7cc409b814a10c40ba80bb01353ba603b82309db3407c7a1839524593a4e29a8d3d203e3a4a758c2511bad13e623a84f90a8211ca74fc3931ce93a662d885b50dfd3a4e0fa8a19000604d40b24e7f807248ba73ac1451dd241b2725c2d10fa1388e39a8ecd151137ee0528f7a9bcf069c0d689249b1f187c87a4a6b831a0dba4e2c9c5035a29aa6c2ced303912a3e03e8a8e9b031b3429a814505920dfc3578319062e1bfc09385b11d26074a4a2c7dd06d124c61b287dd0ab105ae2bc8931231103560b580d48907031c59184b9090625146bdc107005604126b8cb232146041a6b4cd69143928ee76b901492670d3419e8932927342642168cc0913f320c6d482eb1b1d05ae0b5834d069624e23d9c7b30e8e1d0451d47b394721cec51b4483818e12e408280c70f661454241842d113d1ece0638fcc890b031c25c84850f66155c7a84945818e006c0a59161213103560b580d5128935a63a3873b143d))) (q (q (ReplayFast.packedGroup 6 0x4640d681930a6a1a441ee916913ce2a440a28f3713e6176c09589eb06960ae47dd8059111a137c3fe837900aa280c39f809b13d21e2c54b87ad0f06071c113409b8d9a026c35683e10c690f760d68193025604644f583790d222a444f6823914060a4c39f86c50eea27a41ee89e7246a1ea43d58eef0ed23b9c39181c90a8a18744fc8f110f26046c1be89f687bb064c08c81ad13da08e4501812b13d62a441bc877513d20cf444684df0d2246b4807813f025211c404d89f70c320ad46d241199dc21e3c09581ad0f2e04ac0a091ad0eb23bd40398579099614d40b88faf1eaa2bcc7c28ffb111e07c431780b509f20de408c87210f661b1473741198e3619440d78a3507ba230453c801b0c4e049408c835b1a991ece3178af30e7e1c841e08d8514591e5e0d681a911fa243c47d83790eea11ac47c478f828206b40d48ed111962324819891289e33b4448943a5950227f445f88bd11ce13c45288a4f14860de47688a850eea3ebc5174189835a06942ca89511dc22a9c0d681a5128e06244ac83a509a6250a1d2c595035a06941bc87750e9e24f20c4c1a5035a251c296885110a621fc2ca8aa7031224f41568383074a3e341ce8d9e874b1b243a58ece831303141d281890a9a202a0f3c35b1a5d053e0a781e7066d192650b859c8c8b01fc40f44ed9c1a33e41748dde825714d435a812b10de13b40af8fa907c10c3e31e8ee485a712347ef40558a5a132c45581450d9215dc1cb8ff9066a0ce473f82d300aa1924486807b1f3204a4753830f09c62002187c52d0d920ce426585770c9224348708645061d192636485770a5a132c32491651dfe208c75247898742475c8718efe8ed7457477f8bd4819f05c41cc9089019d1d9e7dc8efe87c30f8437f430f8d9a14b42658ebd061d13ce899848289e322fc45e87c912a1136631384f322bd134e2b486ad202111d678d913b0ff90f764d78a3503b6286a14bc1bf03820a5a11cc52d0d5a3dda091d00f024601ec902869f22e2041c056c1af2149028e8038482802306b4056869d015a08e45248011151a134c1c58379023e09bc2b1878f0e6a2a240d48603077a0efc1ee8ee1122205043398a5315e602d453d879708ea028c0bd44758c4e1b143b3876b0f121f3c77787df050e11d40ed8541143a11cc27883e909b2464c53147978c4e1b142a1854508ea20c441a8e710fa61e34239828709e20fa40ed84d914c6464c50e40a3813a028c5378eed23fa0d747b284fa8f1f02b411c8a4900222a34269838b06f206a43018ee11222294c57986c5067a29ec26dc53d10721ec415183c089af15ac40b44d3835a02b451b869d015a0e641eecf550c0508e61bd80ad0d3a3b8411c43038c3a121211cc1ad04720efc00880ad0c061a740a081a912223bd452988c5118e08941bf846b02e23e143d98ffb0036481450e91111f2508e605681a912221a74301823914a60e1c362846b15e60c0c51b87e714f50c0e0a08ef5118a231c112846b02e228dc7fd801b240a204450e4239815a00440d68a8c82ef14cc83140ad91861e3c05681770326134c11c81fb06061d4472585351a7a05143668335066e0e4c7494303847207ec0d68759035a27ac1bc811f111a137c3a885631036160c1ee8695038e0c0c3cb87e309b6135c28e83cd13e617dc5648f1887bb27ac3a881fb09a61bec7ae81d10bee27dc1ee81c713e60f3c67d4239835a1a444f38751202e407c28b85350bf201ec11c908302c9230e2568176910b0d0415783c09043225400fc35d003d1e3e05685948f170e2c1c689e885270e1c1c689ec815b05dc14981a901591d665068a11069628f2317c38b070e28921e5c63d0796415c0d740ad895a1d64056452b8146241a056c751028214d469e846b015a1b3476c40ad88d61d440a0853509a606b479d8f551f9a058c7fe88fd108621041bc852b005a0cf440d843319e6160c317915720fa184c48380ad06ba454a3acc4ad09a63e1457981af035513e651e8a411446208436286271bca1e3c3c5878d0eb21e7441a84f9065106ae9038751028214d47ce81631ffa32640d5886701f6206c7ab860f112920865208a230c4e3794143481186822a4a3e8ca55143e076c51c46438bee14c4408429382ee004414981a5035a3b84256894306f2047c26981310ea2251c7c683870fa2253443f874f127a20844a58fdb17ea435c32148218d8a39ac3ed87e51dde1db4863854508ea208416347d1895a3e344a1811f09a604c43a88f531eba21fc25f91ef1a62190e89c8936895b1d4435784ac858f1874242894e852706940d6895884db11340574177835a09b4008829302ee0b1c54888c11186134c32187c91ea1190e4d7888f02821f445238643110a06a47e6890f240e031c50d91110ca229fc0ed86271a692bce0638f84911f223c90391d0910b0cf4362814106f20e2c0d48fcd121e481c06391d114f20f043f3ced30a791f465798a90858f05dc553426d82ee0a4c0d68a3482ef0a4c008817704da0b1c3f38f01035a14d426981930d2227ac1bc877513da1b340a287d11db645a479b84d1022a279c4f983370696176c5868b5512191dd61c5873f055a1dd23f3c2c7052606b47bd47c9828215e429a9155110a05b483742c784da05dc16387c9035a3b841c5873f055a1c840d48f3b11fa0de43bac82b067a) (ReplayFast.packedGroup 6 0x1940bd81450352052c0088055140623cc36a807323ae47847d283a113fe279c3a282b90bb20d5409589fd0c4a27ac16583391b461e2414685b116e104ae7d289e706aa47844ff85d90572475c32382cc80e7052c032814500e63ce44f54073829627a48e389ff055a00443a280650daa05141a7807313fa0c047b182bf0fca0cd43d8914680e701cc8f4806480e701940a28f39029627a44f3801106aa019402a89eb238e27fc3a285d90c4a27f40a2852f0daa15dc265890d115615a42ec83971ff20cec2e5860100e604ac3278aa9107635e4713827d1a9505ee0c9817a83cf2c3c2b5901123964794731417b8352052c0088a0311e627b41a281e7078a0dfc0bd82b51b390f160a58a03035223cc0f389eb002227b41a286c3111a2224032839b02f61d142b989fd0a5e3a7415a83c487cf15a429784cb00f64874782803b024a429430a810708a625221e2c9eb1b3a1c2c6758a9d07070d845b842cd8a5e15a43008da283cf00440a589ed068a0b340f343138546367a166c9e906fe0a8c6ce41e7829627a400889ed068a1b0c03289eb059a0ab44ff81e713fa0efc2b941e78e9a079a166c14b13da0b34032807b029627ac00883450d860e0c39a874513fe079c4fe87990dce071474741e78aee2234444852f0ad2079c189835b06ba33ac25792251aae22521c1c06500f6052c4f589e9070600441a286c30aee22344448573078227f43d487ad099615a43e787c7078a27fc79089f307ce22c44fb83ed171a03fc79889f8878b14bc44688890e9a079c1898c9106b60d7467584af17fe48948bf8eca85a7366c1738ce6859b052c4f589ed13d200441a289e703b60b3439a81f31a590b360a589ed13d2279c0ed838300220d14361857700ca15cc1e089fd0f521eb4265852f0f361f1c0f884f51a8a1d344ff42c38a4e14ea0bdca031ede27fa0a5c1ad00ca11ac0a580651dc218bc1bd80110e761c6c0a0817102f608941668ef515e60b1c7fd82d31132289400d8345024e481403c82c3140e182451342d38d821cec16992050036228c45c834509b50b4e15186c10e7647641e084db0f5a285452688b90f8e404c00d8a5d024e01e2166c41702f60894317837b00221b0439d8141059a06a47e692051086210447e80d1068a136c48542cd8f2605ec1bd8141035223f447a837f03b634bc8888fcc82f718bc1bd80110d821cec38d81410eb205ec77a8af3058e0b3426d8899144615cc90942cd80221d6452088b90ae61ff4539417b80221d640b8862f06f61b0439d81410f260f043d487ab1dde1da438f85450a7206a447c88fb0a7a15cc48588e70f0214bc2b4852b02f6046c79782cc858f06bc0638b230c99052e0a5846b00c9052e0d6814b00c907760ee83c50c51052e278801100aa3b445798ee1147229f452a834502963b5454587530ca2188c710414b9da2232c46484f102e23fec0a08ef5029647ec76881411dea05c47fd88c9119601ec2b18a8500223b8452a834520ce3e1405a8af314fa292c16387351ec61b9c3ed85d30f9e40ac5388fdb05a629922b1c0731e9d052e76884f115e629f446588c902e23fec0a08ef50022287c0a582251e66006c0398127150a3e242b18a650f0629c425f8dfb0211052e2788ee11f0a44447688a1f002229541a2837b1496052c0e38799150913c60d484f08f2f1b7c6d9479385460acc47c452b813e14aa3c7c0af0ace315a3c1c51f0bba0f3c24687c08603158c008851f069e0c02300c8bb0c010b3616681608eb30d3c1a28a3c858f004452a83451192419c0a08ef5149615cc542852f00e63cfc76f40658b2a1d3c77081ad06f61d6444080110d821cec43f8065127a1c14151895507821ea477782c68eb33b843ac43018d360c023acc1ad0eb225643a78011128e1b0c1ce806502e20ad43a2837b127a0e0c1e087a90f363c94272909f02720a4419382bf06e51d6600881ad12b225540328f61073a251c49e82a31eb50b1e360873b21b214f416346098c12404a390c3450c1247522b9c563023e15ca382c2ad10f60e2c7c745878aa6161a18dc37f06351a7e1d18b088d3b2f6c26fc26311250f2626f917a874b0f241d246378d8e283a319c0f7109518b628b88a887a3008c1e84603806e3ae202ac6db00a91756806862d0c663f540d78ed688931a7c22445a38e7e42ba0dbc533220105a60b48242804b00940db43c7878e43122ccc5110ba9161e2a58d108a870704856430f8c7a1c1418744f98c6e479a0f1c1731d4e42940f1829e88d311a414188a087d71f1c1f543cb9f9e033a0d5c1250f3d00460d681a90021032e0a2839f0195004602a891100aa1a741e5801100aa06ac541447d897e3f848158f5d244a301468385ef0d4e18da1fac5750dae0fd2239c56909723ecc3c080a712723a9a1f0c4b510e60f642ce42d388560b4a1eec1411dea168a1e5c0550c050e962c385990795089e2a1847283cf1d347df41ab918e23140c4c141206504ae265852f11561b540a28fa702330fdc23e405580aa064c0d68011023204ac8e689fc825706b40d491cd0255052e0a080731dea06b40b88ed11eaa3fec4648a391196292c50f87d100360a9c1bc812503ce3f12095c8e7117e22f452881ab1f09046602a81ad034a00448e689508137031c7e68d7b029501560088193035a06a40d28189074a)) (q (ReplayFast.packedGroup 6 0x433c0328c228fc32ffc65f87e0900300444ee47fd802225aa069c0d311b51f96770896e81a7034c47247e3836624b23efc1b312511f6e6448dc109aa37523eac1c3038218e23e8c4cb0a5a24320d3c8d30362069c46b40d182823f1403c80d08f9b276c0d0896e8f8b30cc6d582631c3d1f062c090848cfb3d0c33e43438686246c19e891c86870d0c1a6899885e31b3417847bd8bb6245a3d9cda52456304a3d5c01112d11e7e00888d68f3300444b1479580222382381cebb0bfa1c0c84e40eb9bf6117206ec0eb01ba2e22075c0f101c203ac5c045ff8b0617fa3c9c093051643f23c5c291213d1e0e00892308f0300441c6838712c10af600882b9057a23622d2d03512c103b62d28bb701da2e0a3bec38d12b9193e4ca89e30c4e27422b0c5610c9d1db600889bc809b01348dd4769802221c2326c64d04611d6600889de8eaf3ff4348474581ee40e238fc0110e8a1d244ed470794be2984536848d14f11b9e1ce85948d3300444ed4697805e0422328ced71751193e71a8bc9080638aa149ca570525193603d85948c8f459c2ca462f88d61a42315c0110e7e1d244ee43f587ea2c82314cbe7186a135461e4473802211ca110c2211b6636741118bb28c4b00bc8c746158b9a3f4482a4609800644c21ebc3d71d050f160478e8a81bf1ef41e280df18a1180600888da84ff00444754085810a013e025804e84e309c413f45df805e46722e5c6ef0dee3e841f345c98a9a473a2ddc011125116e60af85948aff153481245738022260a2b2c01113b115162278eb28887004422144a98022264217ec5b11d450bb64538b4e840312a417641ff83fe470469c41ff83fe080417e8cf683ff2e640ff8bbe89eb13d42a28e0303fe343a2b0c5611c5a10145e3456187fe10045e545459c5213d210dc21b1a1e2e641118cf68437086c10b82191795086e701821b177d14ee281910e8a3b132c50044f59a9632ec10c8d3889e31d044f04487a092094a23ec9810e82261a239c4730e8e1d044f1447393b61cec4ee4443930a1d1c4c042aba3ee264a154c2a905550d460de8350877b17042e4870084e715e48d3427184e6313c1388c4c84e709cc695437b86f636741de8dfc83bb16f40ee4417806a00f42304409855e260a1fac0ef15490f9e04180870a6a3baa1f0c60b08d10f6e5b68b6309aa2af2110c2211796087470142218442087c5df43c581e21582055c08f01550ebe12e8e3c815700ac07e80aa86fb462414583da86f70efc6fe43798b7a18ac57a42ab91d60aac4c943518b6a18f21a4c1a112d90c0618080178942005a199c6590bbd0c06180849f12090c0648484a512010b3647083cf11cd0b2e2e38f9a8593147420442a9855a0af446d4293a1da297424d8a6684fb126c48341f992da25bc2eb896283c323bc31088da831f063c46a41cd98e22da41228b728347117422c85531d8d063e0c781a2835b096c5f241ab9742073c01c815e83533a640eb41a590d20da20c9c52f1eca3f1c0ef414b896610b490a877e82572fe41748c2682470454864410f82fa07e205dc2a91fc500460d2801080e71b5c49a406584d2375a008c1ad0326004202ac2a71b5500460878065017604ac0a5801100e61cec38d80550b7627b41a2869106f63c8c1bf89fd1c121d4c09184bf0982215c3ea89f6817701940a5801113d60d3c03986c10e7615cc4fe852f021e04ac4468889035207840d5869100f602ea0d4c065029600444f5834f00e61b0439d857313fa14bc1bc871b00aa0a4c0d489ff0ea633ac15a8dbb1b7e339c1ae8eb11ac506a6095810f029601cc4f583790d22019403d89ed052600441a786c10e7615cc4fe85690a5e132c446888900aa33ac7db917104fa06a4684826507de2b6c1478369128a113408341a98a5e33ac39d81cd035109f68b889f90ad2223444480110e76487478283cd0076046c30a90a5013a041c24584bf13ee159422187c50f9a3bbc3b68a771dcd07362b4852f0e1611f458a8cc3214e02c40478b191aad06a62978ceb069e1cec1e087a91dde436430e81a907ce2cdc5678b2505d20d6c1ae8c9683531a543858ef123d9043e095814b111a2224032810f039a0ccc348410f8296279c039829313da07341bd80110256052c0398065035223cc79189fd0a3e0b641aa826f1116221c360873b06fe0abc1e087210f521eb434c86970f363bbc3e38ee721b2404c1a487070b7227cc2bf875700fa1df43ca810f176507360a580730022279c1aa86c10e7601944f5857313fa14bc67582af245104ae095814b059a27ac1bf827d00ca0b240e682cb00e62234444871b060201ec11282c922d248148a7919703d205d42ce8241224d0c060a58690859b09f4032812b00e6052c00886c10e760d3c2b989fd0a5e23fa095c14b13ce0044166837b13d627a4153835502550b360a580730f1627a4008835500ca09f40a2888d11121b0439d83790ae62a5c38289fd0f521eb44ff84cb0a5e215477787c70a7a0d444fc89f307ea0f8213ec0730e36052c1d3827d06fe0eba13ec07302961e2c4f6871b074e00441a289e9111a2224360873b00ca27ac1bc85730eea27f44ff852f0ad20a8c26d83c113f21ea43d58eef0ed23b9c2a281a911e611cc6d68dbf13ee1c2c7c8837c82f71b0482c8f2b090d01ce1bd819300e504ae1bf8d9c80e7) (ReplayFast.packedGroup 6 0xa240fa47738ee62c3c0fb49099a2634941308ce4825b2d44341403b825a04c401d921c920f0d2c499490580222592481c1b3122d240600888f891ff0d2c19e897691fb06843d548fb99ce36ac16e8d9a91f32c4c4ad48f591ea2b545ad82e9167923d647a8bed15d523d616e82f5168d23ce5b08af105ba2d3237fc5350dfd236e8498ee105ae18e23fbcb271f3e2aea0c0d09f0fee060472f48d789fe143c37e48d5802226ea469d09306b63f1243cc89710fa092c12b8aae801f21e4662800f09aa332243cc24b04ae218226fc87910fa0b7c26f8c7290fb31f460048799136092c12b82df182121de43b889690cb225c43582df10c9218e43188791bc60bac70e487990c60bdc16f8df690ef21ac1708dd5188a09246c4486b9b2a309c1248d6690cb226c63d4863996632541708c9e90bf33c46ca825b184d2166008891a908b33d4605815e8fab073486982f716e1128e17b90d28907447c55143c985ea0bfc64f439599a2349412b8bfa85f72b2c57381ad84962b3a095cacd09462a6a067c25b04d237541748d9480c7018c09582e904ba3042031cc4504ba308200cca9d05f6345c0d68c3105d22fca00accef1a3e0b8467e400f9b06301a004c00903661da2004c011079221643ea81af072a218c46a80110ed200640048015001e211443e81411e36018c0678377067a0e1c362885f05460f043d48eef0a7a21ac5798414872b0f24431839511aa00443b481c1003200540e1884510f221641a781b5107a120c43587d510fa1b040b8846b1eaa0dc442f838106ea136a1e4c1a10ed10e561e488d3002207040e1887710c621f40b8837106e60dd41ca839910ca1dd442f48d38382070c46948d58ed21d0400881c1038621f4469c6390791232e0b88370919315e42ac424d838206f412648c7838206f41f748638022218a462c5812165230e00889a4917f06cc48d48bb9b5635cc1258e1e916f00444c448b1802222da456c1cf006a094a423c00f00ce211c0af484b8022268a423c1af0016212a41fc237173e08c240dc6df1ba906be008917d103606bc00881b5036620fc5798846915722ac1db83bb1c0922ae6da83b51b4921760e68c9705d6434a42ac521217520c61338ce6904b335467282eb18c51b5e36b8d7f1ac609546eb43b987722142404c4c110491eee3dd81831f2d08f611e83ca8fe322c445c473984c2092c6bc8d7d0dbe35b236bcd7f048e09846c545cf8aca18642c8411982321b544184119872e0462248c3f30b22124400889cc8b2300444e343f3892e127c00889c282331b542bb811907e605148cc83d91ce607b48e388ad0ad2132c7b888551d4e1fc47e141198a5e22b426588ab0232132c29788ab03da0fec2bb86d5101240d22c7cee1069110560da883c84eb004443b41ef802221720f6c8bb0dae16442c788ad028a14bc7918569099622fc2e785cd03da07bc0f485c7082a2cac39c84eb024a006c410808f011609d4460c01112e51ce62bb86ad0e161a0c39c8a04917f22ec0a286d7117b0ce41ad833691771b5c0a2852f099621c445d8339066e0d9c1f748bb95b6173a417c65f1b8a373432d8dce8cbf20bc334865f1ba520be4178dc691733924332866f1ca522c633086711c9922b62b4814517a522a61358dd682ab05545c88255171d229e238917291473d9425f91fd0d1217bc82448a19e4e367244ec2651d920fba44cc5b11d09224e4cd89a5071e269a180c23f112909f62b381de815b03240564017802e0c04481827d121d223e2f381e4911b00444d444158a5e1052100c0111239067e00888ec832306440cf4017802e0804530849d14d9222e3348db29113179c5da407180e2467a443c06d1b41220618e8115062d194e37d86530bbe080a39ecb1f163a24321c8c627139d02ee1c886210175105639e84148e87157c834457d8b66239a294c7430af91496292852913b521ee4c8862113b1067e0cf89d882c334a40b041a79e521cba0cdc58505ad065e1c88d4e831f063c0cd8953032e249a0c7c1a7031e25aa43ac2d705b51f4636687d10671101e25284069057098c6d8473d862a177c0af463b824e1cf205dc0bb10550cae3b28307062d0b1e7fb863b058e0caa439c1c3037a0c5a42dc6f11f411f2606391dc88eb050477a857908ea44ec3e4484b8006003414c482f8cb237220f8c5792222216c0f844f38bee477a051c4b9014614540a384f28147031c77a80a28f1715ac41785070efd15f625285d70af90a861508fe289cb0e74272473d83960c72272c4e50f160dba1c7c743071d1c1639f870489bf098c26f47078022487a30ac73d23e50d0e00883428b430a4c383420181b60802199c5a106650e8e1d1884a8b0f153c2c3428d851a1852438cf2318c10c661bf8318863b0dfc18e431786fe0c5a238c37f11590c3e1bf8ea0853311c40964297852e0c3a0f1c29903c521be3a88bc090af004455c48538dde1a2223ac14508e91f2678d87c88fdb00b469944df913a137a365c6cb1ef10e961d287ec840b0764102417b872205ea05dcf4b0175214639a837a909705345834843885a12cc84c877f02de05b4080801a9083146c2928924906305148b648238aea3d0490b84b914620324283854b020a35ec1f644f180221d24278481b802221d240bc01113592046008897090170d8444a4065962a))))) (q (q (q (ReplayFast.packedGroup 6 0xad422e846d09e3358c61182571bad11b65d88f5c88bb02542b5800306fe1c5418588ca884b02e427880b9030e065a04acfaf0129061e008873f13b902fe0b8904e812b15ac001871710d20d740c04003800602e404a803d0a3a00d44ab8039000e15ac39a81bd0ea61914212837506fe004422e8461091610a40cb82b5030e27744e689bb017e249c4d183e9069a11b43eb87b107820e1c7708816830f00442d181870b1e1e122d1cb9b1e2d163e00887f30f9e456430f87e2884b00442c787350172025401e851d000600e40cb81bd000e1d4c32284250b4606cc3de891e8c8b14d41ee460d9336176c4ba45a3807a00d44ab80b9032e481c0e58f1708de168c5cd87f51ce21fcc3e7856b08c210a438c86951d5e183448f811d133518368ac8186884b02e404a803d0a3a00e40cb858f00061d4c4e989bb0bb6260490381cb0e0e249c21289a3069a326a2c7c7350172025401e803512ae14740018039032e163c2378007037a0ad42b581970ea6255c39a8677017e1c6437a83dd0b471f8c30f81868b1f11bc40687cf1dde163c4ee89cd13760fa470385a3016a3d0c40b458f9026022440687cf1736275c4e589b90c3e3c7c29b915888df11bc4e68495137511be2528497136d000e04a803d000e000c0de84bd01d502fe4ee861f1399025605c80bf0ea612f404a8f650c8a073a05fc0b908de1d4c28e856b037a2c0c04a81d7039e42042c085830b62192c05f8431014a118205fcf49240e02542b589530c1a11842ab858f017e195400d47db998a375412b8c208d2f354443582571821195609888d2801f003c3ed460d832e05c422d80f90309163e4a981848a3b18d43a9446f81721d943a984d31ec9116e41787f10cd622e2187c42f21d105b64b4851c820715ac0e9830f231902e625f80b9020602940824103897e06f405c810312a6051c0c28e8d0b91012e68c8105020e3f3402589a4828f12fc08280a5028d040e01a802f0205051e68c8d70817315ac0a380b9000e031c06284bf037a3a340e98fe70b0216c434286890c1a251a05cc4bf037a02fc4d280b90d2e006a0a3c0b9017e12fc0de8147003600f40754147897e051c34285b102da001c0eb416d897e051c34285e5017202fc0de857906fe072c00d84d102da43a421789590e31051e06380c5097e116c0a3837f0522094c319858f08de19522c7c5e52379051e25f845b0b1e155c0a347df8fc627723c2c1b3123d061e0d98922828f031c06280bf097e06f47b288a308ba03ac82481470b02061c306c72b0ca9163e25f8f6508b1116e05c80bf0c1a0e462bc908d037a006c4d2803d08b50a1e81e90a884ff24140d0859084eb1d044eb420b841634ba0cbc9d904fe15940088275034225b40cb89d503121f7a0cbc01113b20e442b28197034225b44f0827f0e8206cc494846b15e6264c7ce8932832f27844ec827f050e065c2b2801104ea06cc494895106910e46008858f0ac90a1e008838707160e344d789931fee25b20cbc565002206cc49485650022065c0d0896d1dc200444ec8565034225b44ef88c313c21d0413f8275135e11ac4c989cf10661f1c3c288ea832f27642b289e10e8209fc00881b3034224a44b68535140205049038475130626bc2358993055607c44e781db032e20d4339878d15e602d41c8828693c300444f04a079fd211c461d85671cb928162aa8551011a3b1c7b3815e87430e847e04a03870e4242500c56503420d024ffc1d705ae00bc7cc434180220d044f08ed112d923ae0c489d486831c6c008896d028227644758753235a14d423a8573135e0d042358993055607c47c349cf8d8a004429e8af3139d27de6ee801a93b300440da89d8884b10944d148619c0a1b7c71e481b903627dc6e6481b848e09846c346298c52206c12f82611882311426a8be890371f6c13588608f2f206c4ff82550fb21e5c6ce49ff9ac2354c36f8d5c93fb420c2da911b02bd27de12a8d5c93db029c4a3412da22e04b24f5c01111b118a68b5862904c6329471784d51c85033e71b8d0d04ba36c2030c157042e44640304063819e018a4f4c95f21b9279e307859c9367041411ec2910d0906be0d7823c8f7706bc3dd43cb835e0f2a066c1af0199069e0d781a6908706bc42140d1835e0342328c1af0ca1052e0d7814a84e706bc13941e7835e079a2b1c1af0ac526b60d78fdc852f06bc14b4649835e19220f1c1af03c5026e0d7809a87bb06bc1ee40cb835e032a0c4c1af031113e60d784f8934b06bc6fd45e1835e17824b9c1af147521be0d7886e92d306bc78646d1835e1b4214cc1af05311dde0d7877692c706bc851495b835e45924acc1af1cc525560d7901892a706bc7e74543835e150a4a8c1af14a116660d785988c8306bc320494f835e40ba3e1c1af0f850f4e0d783d28bc706bc2f144af835e12ba224c1af089105260d78148929b06bc559494b835e3a9a4a3c1af1f2d109e0d784268bd306bc2f44943835e324249ec1af1df924e60d78f32926f06bc76b4935835e3ca22cec1af0b39006e0d7801a924300444904933937a27644ef89e1139e15744d9871c923b0d741ad8b749227091c8c2481b9b9a206c6d243af9226343c1d78db29227244c12c82671b99244e690826119c124466e68db304d63072075c1af01d5243e12a8d58921709541308d5a8513) (q (ReplayFast.packedGroup 6 0x462c0b4822b20aa0b240cb416986ba0cfc38591b7000a462c0de8d310b0e0d840b4802f084a08dc37b85e106ca065c1528bfd15f22bdc2ba433f89060cc40ec861f08490cc68db800506c234c41bf835d105246941218ceb2129076638591b7000a0d842418d31084a420c19f8331045641541648683135e3b340cb416983b218b40b48331a36e0d84241802f21060d741bf833102be24fa316c48306fe2ec421290830b6a137c74a835b08c60e446758e8087230dfc841868f0b6a46dc003835b1d2a118c4ff8d31005e08dc37788bd029a16520b4d1b7000a34c4212837f0b6a06f41b0870b0e1e18b4137824310d20e440b4872d0b260d9420b88a519d61af42c381970b9e0a943a48bfc8c5b46dc1b08d31005e120c0ec8237084a17841ae83310c3f004419e89b08bc31c3c38591b7000a34c42da81bd0d42161c377894d095e18443968417032e08fc30c80111319136e607824b188d120e385837f1762225c24185a309b616d40de85e10c3e1c3c2ac461f8c2221a449a8b008bc30dfc5d887c5236e225c24185a309b600bc69881bd0e1e1564308886908e6173644789368b472a845f58b568b0f21bc2fc83910d0515d62da81bd15121c3c44485590c22194229fc6890b0e1a0a279c0b70f02204226dc37f17620d9444b44af8b82279a24ac425092a2fbc44a8c1305ba0d8460844958e16308c8418be1084a304c16f8c1106b60ec460b409b8972026a1c6c38d1291121e50380ae88ef11dc8ad447985b211be2ca8ee106850f7e1e79239153a325c1ae83ad19d90f3e16e82f5153a09746fb43978e223d741c6c5691ac90e161c282f505ba2d221c2caed05c22b4a19ccb5d05d22b5a194c5ad194d0c7e5a08b5305ba2b72189d0f1061a44a2169c2d30cca19bc72b42d39c9e197472842c985920b4c6d28d9505be3222169c2d306260b7c6458659190d0c4e6d186591b4d0b4e6cb86591b250b26164865d0cd632bc6f982df1c2d0b2670d82c905be32b43308cb0859337c43308df4858714bc0ef8dd11e090a9e41282a719020ba464642a785ce2b4208fd1951fa6047c4b7429f8e3e15943a38758847315d423c422d840a34da113c22718d6347c17b8cfc844f089c65582f51939089e17982ff1c2507ce1698c8e839311ac3a741a98352347c67782eb18d506a60d48def05ce32aa0d5cde119fa0ba470941a985d20bfc649419d816e259a0ccc93517a9061e008846e82fb02dc0be856513ea124c4fd417d830e05f424a89f2830f129424b89f082fb02dc4fc40d9867a0d3c4f740b78022068406c89db016e05f47668735021d05f600881a101b2276c09ec473021d03660d08199016e0514008842506fe14d436688bd030e26041a580d90aee0e5c3f790b70aca0ae40be881d027a1e245998b1d1efd036600881a1030e02dc0cc89dd071a00442128981069603640a286cd117a14d40ce84a90726383c212837f038e1c2c67c8ba510390676212801113020d2c29a826f054e1cf20c3c1a1016e06640a28011033a46b447440d98d9a051445e801f0a6a1cd47c087351d9a0044212837f030e065c06c8ba513020d2c5b8417f805e06a20bec6cd0a6a05141bf8577072e3fe419c85cd02fa1f4450c8161156905f61cb8ff906fe00244ad8e74827b051436683390a6a20743e8822d1a52282a05bc0b70342205a06cc75120390326092801a816f068405b801101b203247b789db0aca1c7c08740c98192200206cc0b70192004492489dc816f109419e831f02fa00440e483a706b60d7425482a3033a23a40cc80b70e9608e406c81f31f0e260206cc37f235a403c09f862d219229a427d40b78332109419e837f016e06ac5b840b786fe00240be801109520a8c0ce88e913b6215c3a686c3033204f41c2807b0d6626ec293829f13a603647d4886d0e5a273430e82c3016e0fa40bf853f044d03661bf8d2918760b2425f87cb01b2041a164c37f0b220f7c6b283cf1b06306214fc74d0aee132c4388569095e250c44a922512910326064817d063e1c6c1d381c9884a0cf41c2831309510326362871b084a0cf409e838500220dd48848f7313b60a7c0cb8187056a0f043d4879b1dde0ca40e4872303b2273430e80c905350a7e008837f00121d448e6882309e6274c4e689bb0592164477c8f5d244a18c42f0429b85360d7414f442586fe1094425446d9eca1182212c42502fa121c1bf8011134e1dc4446874108d9121e212837f0b462234360848700220dd40da88dd09b6230c3828faf116d136e21281b306fe21640a08011036a23742d1888d0d82121c3a383750146267c72f846b0702136c45b45a3884a0dfc0d98ed110b1121e1bf87831dc210960d0842488db109423684868b1f0e747aa88be890f00441bf837513321dc444686c503660e1c48d81b511ba481c2358af312ea22dc4cf87e7110911b6770842586fe22ba1b7c5b1090d05be001816f0e563ebc236836f02de3ebc212446d852221a40c5850b22ad0dbe1b7800282df3ebc00180b908da163c1bf918b0ad605bc388872f1ebe16d486086bc8b1f29ac001446d873a000a212c0030e5602e40b78f5f0ad60dfc2bc8171084a39947a1818b05ae142c31c845d942e1b8a212c29111b50e46307824282df10b425990990ad61e2c0b78390812b3c244914003884a02e40cb80950006) (ReplayFast.packedGroup 6 0x5b41fc859c819f033c0f2826104b234720c3c18708021db21ebc6f307ad015e8a680570b8a400219ec4a110ea04020e0c1c1047e066215cc15f10fd040e01a810284530d2c1a7833d1425022604488ee8417333412b8bf683e337a438041db99ae139c69641779766082c6ce414f8c1e0fba068c049003502260a78011011206cc4684089829e06843cf8ee1029e06843cf814122ce109400888df067a0e1c36280ef029e06843cf817106ea1c6c30082a30eea0f040cb87a90f5e3bbc04487230a7a187447284d711c621543ca817713d6071c0ed8533028205c41bf80091eaa41fc1ad80d10f7e07c465b414f802223a2077c0110e8223a2036c06d003503a678b89d280e300449138798804f009c1bf814e804f233401380ef099610642db84cf1eca420c746830b0bf60cfc2578587083e09840384027804e03bc26590030aa6152474680e9067e0f1422f4027829e03bc265900308a6009a0a7cf6501dd009e01382b907b503a628384fd097a46fa038c0ef1d1a00f426590030b6e06f426784d10a1213f45ab8b43067e009c5558453011e006c0a780710bf608ac2578afd045203a220fcb2d01de3a3401e84cb200616dc0de84cf09a2142427e833f004e2a7c229808f1652006c0a780710bf608ac25791a1105a2cc21fac027154a0ae65558261153d009e15c802716410ae612f826b165903be07782b906fe2c84596833f04d60fd454f40ef857203bc20f83f507b60984555441f85720dfc19f43f5883e43321edc37f07e90ae62cd852b057200bc840810105db168c2f085cd15320bdc55642b989fa141c211852b0b36183427e8507084616c4295859b099e132c2858f130bfa39dc35e8629057229d41bb89a08573132c1ed82ed0a610aae15c82aa8c1b14242858f13174a17f473b85a3117a28fa2f0c5a3157e0bdc5bc45cd84c6168c55d82f71669168655f8b7905d62d0a2cdc41f0a0e13f475090490b6222cc211458f8b62412220fc41f097a13642c7410d821a092c3fb458f8aa615242304587a2f22d9c59082ed16d619742dd441f8a0e13f420f8557a23a1072298c011124914ae01c8cf289b31554285869110fe061457f917901163fa2255c49f0956238a050c52b138e028447444b38022278a250c2e51102045416d810089330f7c674448f891e26d425388e2891f128424c88e0891331a40a98b9885cb0c74172810088db0b6416d8eb705c9060643481808883031c2c98436833721a42364007839e0744003819a87cb00ac019815e858b0dec4548c228063190c2fb84b50a623b8c01882c51dda0f92216c48f08810fde3a084d8820300444d188b10022268c45f817100223b844cc848913520e1c36281011186268c21683f724762bcc7c28ffb1312267c05a862722be14f44ce883501721e34150920d12e91226008858f134506260048188885b00444d18101118600443a08747135249044d343f78022161a080c011085a00444d1801109662374080849f094a125c4ce899b1e3a267a080c0110e92050425988dd1dea11ac4c482ad001216844cf8101018e1f243fa87f9030a34644cd8e71101e15342aa85571272166c421861d133a12247b583f70236158c73589a08b43004425988dd0e9205042358989055a3e74311899b0b36203440987cf0112379c29b8f1e8b37195c33b8893235a18321dec74b201a3ddc1de863f126d04060a080110f92268c080899a89670044259458791ba12ce0da89a2885b246c0d989a2820341040048011036a215446e899d018e12cc21681851a324264080801a8aeb01d44a342c98b360b2229fc39d11b506be0e081ae89bf0d3c30f42d38cc60b4a028c1bf00a112be0e084ae890721cc00441c383861a3c2ce437d81260df214cc00905310a5e1c9829682f71cdc0bd44638dda214a1c8c9c5139626e48fc9020871300444db433f803a0cfc123825516590cfe590824b16cd0cc600889be865b0cb45668ae504c22b62196c32d04b2099c596432d96ce097459042c9927a2ac20f4c01103d21df44cb41e987120e2c40840c38022030a0f2c1e51b8d07660f482c903b22e52164c25d04c22e620f4cbbb173a09645e641e584ce337a0ecc267176505a66218261183501460458051003501ce4a58370807f17940f24005807e05a48db802f06fe2ec46988425210606f4039800510ca21a430885cc800b01cc2ab854f0aa600fc350870f0e1646dc0028d310b6a06f474a83911d9a410c11581e90b3a26b441d84330a7e0b22039c03f0e1e1c2c0b4848306fe2ec4698908300e63a541b183910d9a2294115870080e71094432807306ca15645a282df158101ce5a182df157d00fe0b4848306fe2ec42129083007e219419881d90c3d00fe387870b02d246dc0028d3106fe420c2da81bd0d1e3a541b1835b1d02132c675803f09fe141423188a500e608ac2ce89ad086614fc2d084c31c46393a0b4c483236e0dfc5d88d31084a420c2da81bd02d2137c316868f1d2a0d8c1ad832d045607a42ce85750e161c3c740872f099633ac01f833e8aeb16d42419083084a0dfc5d8816909be1a3c0de862d1a623a540f4859d045646dc196835b06c600bc7b2870b0e1e3d647f5870109fa0cfe27f88a5107626b421986830593130c152c45b032d05a619f91b7000a0d846988425210606f4385858706ba))) (q (q (ReplayFast.packedGroup 6 0x3a401d82bd084a014c1b084df16e1014e07482bd00a644341b0842506fe1f54243889480a7014c07482bd0705014e38680e9057a014c06a811705de46a41bf8009084a0d8416887d5112a07dc09189a50585045e38680e9057a014c1bf8009084a15dc1b08ff91d2e17042ce883b044e1f5206ac03b00a60dfc06a81170e9a20547fc41178e1a03a401d82bd00a60dfc00484250ea619ec1b083631d2e1f5444a84710246077c0f688070b3a153c30940e9884a1c2c15e8ccf084a0af438580e911ea1c34029837f00120f6c08b87670381045e3868425057a1c2c07488f507b608fc1ae805306fe002400c8c77022e16541cf81670da20cd20b3c425057a1c2c632803b0ea6006467a88f50e1a03a41ed835d18ee045c2ca839f153a19ec02981af0d26140c0dd829b222a059a0ddc633086906be2ca842501d231941bf80090b8613e42f285c50b8e06ec11487ed0459045e84981ae80771d4437982bd041600ec386836306c210943ea851107b2225201dc20b022e1be4379835b1cbe0e141bf8115007646b4348420b822e17f42f386f3057a014c1bf8009084a319447a80e90e1a1d2c31b8197129a082c1b2833884170dfc0048559135a1844219829309862524105439f86fe00242128c770b310e1677b8594844f11c444a41178e1a1bcc15e8425073e0f0c11384790f0e045a113c38506c20d8c44a8425044e0f661bf84710246201c31a4385884a0e141b083d915ce0bd45bd43d987b206b60d68aca87b30bd41288b1687870af43798383084a102454e439f86b60d7419ccb71084a126486943238ffa127c48242ef8bfa488a15ec053084a0dfc5f19049000a0aae12d83610217218c08582630553166c44f425b800a109444b84d70b0d089e25181cc8373096c637410b89fa1fa2074c3850371014e02980e90be616c42d685af0bd6089c008810b11f210941548a9d05560e4c3c3859485530dfc1b088950c6a048a085c42506fe18d4098810b08ea2a743c3839f0551089e7708edb0b2903a600880e883ef0dfc0fb410b8246202a074c0e900a602dc3f240e981d210941a780530b5e16b42d884ef057a042a074c0e9084a0d3c05b80530b5e16b408d82270e1a077c770842512e21ff42df87aa844f014c0748145084a0d3c2d886d5003e2dc2074c0530b5e16b42d8837f01d21d4c601870d044e04c490e850505de3fcc2ca42278b5e16b42d884250b2a05347f8869f23e217d44628f4308f6031c23f822708b2005a074c425069e014c2d785ad0b6217bc19182bd01d10c8e1bf84ef243a257c281850505de0cd419b8a0b073e1652177c37f1d6e208215ec69b0b4636a211cc1b313a507de1b08eb71129042e05b8ee10f5503ae05b83408167004420f4053821610942d685b106fe16140598e5b153a160407586f90de217cc2f8811700a609745bb41b986722cfa029c425153a045c47a837f15ae34040298d3703720814875804f13d21fb450083fb0cba19bc6818239197906e6212837f00120ba42b9866f002a004415e88f9129e240a08bc01111fd03ae08585b10b5a0dfc2c280b31cb616bc2c181170bea03aa0d5c425098e005c0d540eb86fe1d8421288f500320e3424384df0e1a2c0c1bf842511ea006472e8a9d00122dc413e824306ca0d7412e90450c360054075909302f9045e08584250b6216b41bf85850166396c54e85810c0e08a41ec81311a5207dc69b88f700fa3e741028900821710942d885ad06fe16140598e5b0b5e167c2c0867b0bd617bc1148117001a042c0fb81b91a6d06ee05b9106837306e42128a9d16e209f468b85a306ba097434584ed19f6340c19183c30b7a182c0dd411786fe161472d842500321c3475a81df219102ce2d685b1016617ac2f7842518ca0d8408b40b38b6210942d68c650b0a0dfc1b085830012173405985e9022f08a45b840b38b6216b42c2837f084a319416b82ef09b6173408b80090c0e403c2ca91670cfa15d405945cd8b0a16c42d6837f084a319416b81170be63bdc2128c6506c2241c5b844db8b6210942d68c6506c2319c44a42ef85de1092124cb1509b6098c12f8e45000a396421282491b160d846fc82e11c3d136e26d8c4704c230fc212800518920d8461582e1186516ce33786650b65102600882b5081116ce72082591a45096e12d90ef106e33c413182df22dd096e12d825d185e0b7442f45a39a0a097470e449985ea0b8424c459b8b360bdc16f8d988b3732341708c808b0f1f6c17b8553913631ca2a1c89710ee2abc1258cdb10f913f627e8c2905be30c227ec2f705d630921e5cfc50795135e002842509ae150c44d824b09fa31122a1c00509ae10946628bdf09fb0bdc44b44d7884a092413184fc8417279426b8269041513f66c484fd18f6225c1708d670a0f045401c82d9109a21c409a44fd85ee35ba273cc0d04a2311226bcbf71886094460440938126022c44a445d800a2ec41294097812e39b2211c5431a31067e0da819e883f02dc20cc4250ffa1eac4b785b312c10fe619d861b020e0a443988a89032e0b4c6eb8dd90cb6372a19dc57715122df459d825d15e105260a4833a85d300444c0427d884a0dfc5ac8b571a021c2c3868e1d07920ba46f18361022a0d8c27d8807071a432413e8eb487b70d741b0836508b9079629a888882db1ad400486a30d62) (ReplayFast.packedGroup 6 0xf6c34e801d06b60e74001801f0072165c08c8953086e031c339401f884a135c3ed869705d6154a00ec0150e1a15e40ce8faf07b63d5403a8896802b00741bf80152092160c01a8ea1033a1c2c004803b0e6a023c1ae8243128e16544388111150e007c08d80b2803b0dfc00a8f65033a001c386870b084a02f426884cb08e20074086824b15762cd41758b1b012207a205ec37f002a41242c28035033a1c3405e85790a7e000c1f640bd86fe0054750819d0e1a1c2c01d87350b2a21c403d8111003e046c08c80b3017a45a427f8128803f00542ca819d06fe403c7504015833a018c003870d0e1600ec074847102d600541b18361003e06b440340158b2a03a4019847106fe0024212833906ca33d40a581cd035203f403d807d002a24040be82030ef61a120d4c1a9020e1dec30d84bf15d215dc5718659032d0736319879303532e4c11a890082d700ec385870d000e018c0ce80e9006611c41bf8009084a15e47d7894707b60d6c66740e9884a03a42bc8faf11a6024442e8ab707b50246770837f00120d6c0b582d7213e27b4048844081d3165427581df0c6603e489291791d7e06a41b18361100e073486980e909aa07a20d4c425054e21740d4835d052219bc3998685032d077e2128c650b2a0dfc004836306c20d6c0d681cd21a6077c033807d03d213540748807205213444d241e9816e1eaa0efcbb90b2a041c8bc8ebf0c3639742ac84770e660a740f441c58e6a1d448438331008e1e620cec19d02460d7c26c80af0c121a4443f839923fe428483f41b98552092c63a419d81d61c2c0dc8425033a150a0dcc70b000e1094131825701d61f6c90582e11aa206761ad812282cf1a74075c35d024503662128bfb0d3a2f74175836117e1018e031800704ba0944386870b01b2071454e842481b310940e2836306c2007489690d3100e0bfc00f8c7280c70714385842500c60d8406c4063838a1c2c031842481b3059c17a84fa800f001c07580d911290626008895c81d7001c1b080ea82471a447aa887e822301ec21a86fe81b3001c38580d9022210946928c6d05ee3402088c42501b20f24385842501b232cc1798e1c81b3001c386870b01b203ae212870b04fa0f3c24c8d2481b311c400f836106c6201c5888ae7048a2cba00fc37f0246077c75b4007800e1c2c01d80d9003e044203ac37f08dd007e00f807500f60dfc00484250b2a03ac4a3401f884a0dfc11b80ff003e1e4443b825b022a00e408c8298803f10941bf8883201e21c421a8145007204d400f811510ed044634880d90e16109443f8f5501d70d741ad887681b31c3406c84d91d161a442bc8e5c81b31c2c1bf800701b203ac8248585006a1c342128111031202c400988830b2a0b5c2bc85a11cb9062601a807b22f244941f64111806a0dfc00480a502220c12075c37f023203ac7f4411192a60672075c37f02323b2c21c8f650222387472380eb01b607ec0a8807b0ec62f62088c37f006a046414c81151eca10940888e1105c237b208cc91510e230ea088c03506fe3b2c14c84390222045408c81890b2a067679280028313036c0fd815100f61d8c5e141198872036c0fd842505c203ac0a8807b0ec62ef2075c37f1106165451f877100050366385803b01b21c2c01d8e55084a385417085071be1036672a8425195a0bdc70a400786fe2e843df80d9000e3b842dc40d98f7e1c2c431842481ab047411c405380a6062402983810e1a1c2c0ef83cd09d6046c3a981190a5e00ec39a842506ea004405b80d901d625bc3fe852303721e64547909b01aa0674482855f217a1fd43ff87a70f6210b433583c083730dd420387ad056a0f02029c3810e161d4c01d8735084a0dd40dc8011016e03ac4b787fd0f560d3c291869b0aba16a488381ed12c21b0c3908c530a5219c4029879883db41840fc8e1883733b443a9418986fe062208bc11709fe14448048594822f045c0f688950e1e0dfc2d6812500760024212836107b6190411f8a89037217941e981f70262415490041ed822e1c3c1bf85ad024a00ec00481ed07b6190454481f720aa19320fbc687244a12e449841ed8e1e0dfc2d681250b2a01ec094823082eb0dfc0928425039a0b7c64b83630d1e201c27486bc825301ec004900f108e0f9476582991296052c30d811506e6441408341178e1e0dfc2d681250076082c04c811700ca04a4387820b01320dfc004842519a62dc48a282f3219607341b1868f02460c3475b8ecb03da26b2094c20b00ca02641bf8009084a0d841ae83651282165450b81a70ab23b2c03d88fb0462113482a82d30d0e065a04cc1751cba156404c87e0824b132c3d04117884a00ec094894104161c3c1bf8125022e3aa40898806824b00ec0324117884a00ec09485951282082c38785ad06fe00240198599024a1af43468116825300ec105870f0b5a0dfc004836306c21a3c3f086bd0996201c2ca8125899613a42978125025216640fb420b884a23cc5be8af106c2452a0fbd07506523b1426087c2837700341448e64836f34a49068130819304a406441af80f63cb200bc01707be0b7400a4167872a139c12782691b11045e0db8d5481db03d407640e999ba346c1258cca8113004404440d588321ff44b0896f1e060c8c4b2855f1abd014e05b82ad12c225bc4ae8d5f07e2125c0ce403b8e16)) (q (ReplayFast.packedGroup 6 0x1a3407580e5050e1a1c3bd8931014e0f2c0a4811d09e632a208ec05508e50466003842508e62b12072c35d109212fc07c84b9213e24c4892859481ab0dfc00480070996039435b86a70e1e0d841ae836501aa429c27f88a507b6192431e8c0503ee09b206ac08f0162035405440e581ca132c00280070d6e1ab4387833b07b60d841bf8009000e1094320810b95122502072c4cb000a023c1bf8009000e3b2c7f4836109c61adc35686a706ba0d9406a833b142e069c5448197000e109415a8bfc81ab4894257902a8147001c21281c701462124072861a81471a240cb82b119be338c3348ce0807700ec0038f5c8077028c8668361084a042c05180070e2215a4866837f17c607ac2cb81190262090c1ae837f024600ec497823681470d8400cc42518ca001c1bf839700310156003918b0059014e003842516962bbc1738ac2805b001c8c88425002e00b402a834d0022014c08e837f02620efc64140558022249c3a0892c80a709d44e9402d80a60dfc00b8131000e00b41a18ca2805b3b840164053805a004406a80551dc20dd40168011002e249c3ef887f084a08047d789190eea065c2fc80a31df2014c522413f8272280a02ac02d0022005c43f891700aa3ebc48c4055884a0d2c003805481ab0354212412d91d212dc4dd409f88a600dc85c409990d205cc2ac408994561eac0d089d281070924162402d8b2a005e0b586ad005a005c1ad8e74805b05ac1bf8313002d007679e83e6802f05ac00b853506fe00240038425003a15dc36490fb23164914396835f06ba3b74356870f077a17547e190d709a22254864891c803b020c00e816b002e14d4212837f21ae1ab438786ab0d420224016809916ea11c461d809e81330dfc004905107b6090428584d108e224e40b2402d811205ac00e86a10d561ab41bf801721ae020c0168007084a15e4287855111e6440c1d390fb02fa30ec7658373095e4892044c16b0d421aac387837f002e435c01685350012001c0448d3d01320d941ae8f55025a1924279850c825b1094279831e8133005c1bf816b21ae2252044c00702fa0192041c01d005a020c0b5801706fe001c21290d70d5a1c3c35586a1011205f4479894102ce0264032809f8a6a0dfc00480071d96432409f81130d9626b2044c16b0d421aac38780170a6a0dfc00480071a7a04b44b9863d047e0a6c34380f91129020e29a8142805b05ac00b8535000e0dfc3668f81028a0cdc2e380831432282c3568160803f225464b8b711d8e0b7417d401d803e14d4003801d1a7a05ac00b837f0012057c01680830d5a1c3c35586a112e61a44694863d047e0e64926408387261e1a016c16b002e14d400f815f062a06a40448007003a34f4212837f0d5a34a461d82b303ea3fa424a87b305e2027c47f401f8c5e007c77b81410d21007e29a8007003a34f400b8a1906fe05ac2ef815b005a17dc779904d0ca6118c25a8195003e3f32016c37f005a33cc0ad8535000e007469e8017143205ac2ef808300923f340d585cb0ca606520d5cac7032906a600386c91fde1a4200ec535003a1d5a0b3c007084a2bbc5a582dd16bd00761bf816b002e177c47b842518de0dfc3568c3b003a3fa40b3419d885e105a0bec62b032d05ae0038535002e2e5c7e586fb0d8e3ea41bf8e5b03aa10945708f750c56065c8e68f5d1aca006200bc007002e48dc00b816b02fa01ec003842506fe33fc48e918b032e022415b862b00ca082c59c8ca11ecd05f60b580170a6a001c212837f1d863e6428b813f21e200144a08c6f123a43bc397866d032d05ae00b8007204d005e0b5843502d61b1c1bf86cd1cb6001c0f2842500f6020403b817d202e1bec1178f5d0356131c00b417d8d92143c284837f0012001c37786ad0e1e24dc09a81131cf20c3c34184c7054905ae00390710a6a1bf4183901f03ca0dfc00486350e1e24dc61d816b219211c40198599022639a403d81af0efe10bc262845882d714d400386fd03ca0dfc00489370e1e41c4183863502d601ec03b81f119e604d444a81130c222324348416b800e41c429a86fd060e18d41bf8d29000e079400489371f760014180905a82971a9c35b859c825708f40834129899615a40d2411f84be2e1a088c26104d62e0a086cd5b04aa36c2074c26104aa31ca06cc3ef04a62b7c5b785b50165035e1238bae817b31ec1238c88816f02dc337888a816f38d43358db081671e5c059873912262182059c7d904c2091c6c4409387ca281481d907e80d30c2403440919d562424133825d1b7101d60dc886280c70014155842480a706cc3ef891912463d1c100401f8126035a00ec4251b4a00146ca82dd19c5005608787fc801f21dc43c88970a860b8413187da800f0054031870b000e10941bf812b0a560bb2003c01d0b2a014c1bf870b033a005400e8007003e003c03a85970232090c3df803b125e20fa03ac36100321092029c70b000e005400e801f001e0d84031842500a60a9c13180d880a700742ca819d06fe00ec00e85b8807701ec5d0400f86fe1a742ca8f6510e200ec26b800f03d100ee1bf803914b2476c09a401f803a00540ce80070e1600ec212837f0e6a0d741ad869d003e16547b287bf022221c403d80b700a61eac08487fd097e071408f827e803b00540ce80070e1a1c2c1bf80090af205c47d78ee10ab2) (ReplayFast.packedGroup 6 0x37e00280de85b700148b542d7800a3e2a169c0051e690b460028c2c859f001444842c5800a2e3a138c00504e104de0028136857b00148d842b7800a213a155c00522e90aa60029150854f001456d42a5800a342214fc0051e910a760028eec853700147a94299800a32ea149c00518710a260028b64850f001461a427d800a316213ac0051bfd09a60028e2484cf00147194265800a35d212dc0051b5d095e0028d4684a700147154251800a1c62127c0050e2d09260028c5a848f00147184245800a38e2120c0051b6d08f60028bce8473001471f4233800a317a117c0051a9908b60028ad88453001468a4227800a342a105c005173108160028cf6840700146424201800a2c820ffc005152907e6002836c83ef00146c841f5800a2f120f9c0051c6907c60028db283db001470141eb800a34ba0f4c00519b107960028db083bf00146a441d5800a30da0e6c0051709071e0028bc8838b001462641c3800a34e20dfc005174506e60028e00836f001460a41af800a2eca0d6c00518b906ae0028c4a835300141b841a7800a35da0d1c0051af106560028baa831f00145c5418d800a36720bec005177d05de0028c5082eb001471d416b800a2f420b3c0051b75059613180e482c7097407240bd800a02f40728c7904963212074c0051ada092c6ce40d781d2035c5dd40e984aa09845d340bd81d202f20b0c1111775057e072800502be20ac61b415f84d605a20aec00507e905260a48255048e36920adc26b04be36f20a5c261106105266a982611add024e43f80930d210516458884a826b424c0df8051084d04ce3b48011082904c6258859c824b089449c4123800a05da024c00500921d1452d8252823b001427a4119800a07fa036c22500d9045e00283ee8217001442840d9840e010c13c85d08037001400d808f01b103ae002911d18160fba072c005115503560de900f11e20f1c184832a81a300142724075800a13940c740659272041a031c291020d015600285ad03860db2029c005077237f2016c00505c9006600283b8801f00142fc8483001e2dbc17284a10066006437c8adb07de0cb4047801b005a483c0a1889c805b001404785f916de0b940298101005a0b6a029c08f062e00b67658b0506d6151200cc005001e17e45b782e5090617ac46b80190a5a3a244b4878f000a0fbc0a7808f244a3b2a00cc005001e17e45b782e50942006400285f9001e2dbc1f785eb011e0cb446b82e5006600b418b836b059e12bc343861b1d9500b600284a105ca0cf4733813280332e5c907400f8bd617e400b81d31e26003c01c8318802f0014132400f800a17ac2fc8f13000e0b3c2578f570d021c4a003c253000b014c002800702f9002606380fe800f005c002829f00a5001600c8005005a001c21280090eaa015400781152186034202ac019000a001c1bf839680130064002837f005a0024003842500c601d42c780350d1201941ad894701fa16e200fc213040a32e200bc055002e1b9a00cc02d112a0064072870f003e0354238894881ab035400c80e50e1e007c0af802b114e0fb200fc0e50032004c05780d5002e001c881833b01a21adc84b80fd00fa01ec60286050d11006600c8053005a03ac5b840198ad6042c06a8053005a001c212835b06be00645b88895123a325c238801f05ba029408b817d205616b417d856b06fe0024003861b180a26b208bc017000e1094766839d0452045c80d410b805a22540858593099e16342c280d5002e00b41bf8009000e10942b5811906b604742bb8ecd0c823ee42a2861b02962dc448e81a3036e08a208ec0d5002e11cc0294119805a001c1b9868f1eb9042e2c9858d0b0a035400b802d06fe0024003854d0aa205cc7ae83d316e22254068817481ab00b406a8053000e0dfc2ca810b1d6e04c431c919108e5042e0168b7100a6109448e80eb87622ee2072c02d000e10941bf83970fa90356016889481a300b41bf90c91a4e04d2034c9531f990196003837f17623d74057405380ca00b400388bb00a60dfc5d880d1084a0bdc06a806906fe014c5d88007072e323a06ac42500a60dfc5d880d105ee001c1cb8cb480d31094029837f1762034417b82e1005a001c1258c7f1ad6315403440d1805a001c6c68e590496376a032c02d000e334c0328d3e814700ac04580d080cb00b40038cd319863ac2029c02d000e0924278403b802225da016c0a3000e00ec016800500a611cc03240a380760014029837f0012001c032835d23163b3439787310e4a1b4c367860f0b3a16b410182330885014e01d805306fe0354098801700121c3c04780330b323fa47658005000e3cdc18380a30a9e233c19d40a380a60d74019837f00120354694894b0262005c387808f1fd211c47658005000e186c05183f9020e0a440fb40a3811e014c765847100660dfc00480d51a52252c098870f0b323fa400b909520a23cdc1ae8f55000a001c03d815d06522404051820307421dca029c35d000e00140298361084a03940758ca9076607ca075c055000e2a2439785030a2e058c2ca40e586ba01541b08007084a063408540538e1e0354002800706fe0d841ae8055212a41447b781190b5a1a0c344877b10922e4c11a8d6900a603940754119800a03541b0835d00aa0dfc84a90511ede0464387808f0012001c21286bd024a)))) (q (q (ReplayFast.packedGroup 6 0x2342a8814f0ef605cc4a589391726015c8a6800f02da1eda032c02708a6024c18a808d02e6019206ac027012602a40468453006e0c542a680d50b2a051c0c1894681ab045c01b859900f604ac2fd87b70ac614bc1288307206102a6013808d006e02a405c8e8d1eca165403d80d4815302340544027833e3d940cd8451004e2bec22585588337066c09d86910336067c7b2803d037a06ac14f8a092432420c218876512a637ac43f41ab9d1a067e0cd8016833b420c15c40b38166021a049c4570125066e0cd830d004f132c01387648337113c22b855915f63d941534193856e0b0a0bac07b201e10d4381410f85ee045a043c08702ea004434c81b5034206cc476896f15e624aa043c10f010d04b6249905e810f04b4008808712de1194068864e810f00444b78193010e1a620c9c699025a00444ca807101a2124c29084b308e60e2c0c991590a8214dc14041938f9e1f4c3f9883521ce14e487c417580222742043c087033d05ae81b8070825b00440e487cc821f004409640c384ee08ba05fc1ab05060a6205dc171073a3ef443f407180e200444e088d50342043c3cc407180e2030c008816b137a02fc198801911aa3b840b8846b028241fc4d5898b016a06d405d88e1235a00ea061c0c311a905ae05f8331027312b43a8816a817f23540d088d50f3202fc087c01103663b4448f40bf8db6004446a80bf036a238205fc8d5066202fc0878af3018700443c240bf91aa0cc4291801900220e2408781750d82064c4da83f7217e262c3f9846b1fee02fc3cd9167018626ac15f8139070e0c9a0c9c011053e1a540c98ee11355064e36088d50a46006400891d510323bbc0e4853d131505d600889c0821f00640878798810f00444ed81b3034224ac7ce896e807724040ba88c10022021c4c382e90af206d40d988d9122e064c23a803b033615cc3b788350fa605c47c28af3016a25f46c78615085235044bf419b80220ba40da88d90366245c0c9847503de25444ba88ff010e261c01d86c502ea23041c5847d033625f429e88390f620a8c8e44193802226140c9819d1305064e0c98835101e0ba400881b3122e05040da88d902ea230404389870c420ab41c78f3712f106760088985032620d43c682e90366245c0da88d9010e261c0ba88c10716066c4be862707ee25ec05c811704760a8c45a82848337004417481b511b206cc48b81ef0eed064e0088087130e1b0417481b511b205d4460838b08fa140429e872313060c0c4be417583922402043c90100220ba4768890280b707940d7840104b501362018292805f00ac0178016803b016c1fe857902ea08040d7804d010e05343668535031a007410c802f03d105d61fe85d30412085410f8205044218940e1404d8af208040d780870a6a05040c6820d009a07aa0b5c10106ee0b7209fc26702d610040ba405f835e036c0f880e50d0a090426080f91d2205dc12d80410046100c111805f066504ee00b813b000d04f6131826b05ba1a04173801709823a4412d813d049a164400889b5080606bc52281a112aa241209ec017087210f40b190ab02bd04ee084911d136504a61218129002e0a7c765802c825b06844ed41298ea24252062c49f094a288200ac73b002a026e38d80c51dc2026a062c769069e0d541a283570202260440b82c7124d026e4ee8817070e1b0439d810f0ffa064c137809b0f523bbc86c853d0c3a21ec24289cc8137277439d8387027a064c36d813f018a1b043b483c10e0e026c4e686270a7a04a44198835124e1f1c3c68f85044a1b9405a87bb0d2a0a8431d898081371da40638fcd0a0a1454096809b032d04b62e980db0bb2175c4c089bb025a46fa094c13b070e1cec0c9826f02e21b6c09f85790d8215c4313853d106620d43ce878d101e280c1a382bf130207e40d4823b025221a414289d3016a13247e687eb0a160fa423391571376271c7ed91810ac904f636d813d05461ff40c9c1c91321031636086e910321e6c777819b102e0e1c86c8193018a21ea0c9c6c10dd22064777819b102e0e1c86c861d1f5e12140c984a8827f276c2928527124e3e744dd40c5818a02fc1cc82bf027e062a0cdcff71e8612a40638193a0f2273203ac0070032020c00b80751d1a16d40e8824d0ad61abc230875303ce21a203ac00704520674434819315f6066c35d81cb0b6a0934357875302ba118422f855907c610444a59113110e01d2114c709033506760cd8193049a1abc0f38752833700640414193800e06742b387fb0326066c2828646833b00640418f65000e15ac0cd9081005e16d4126819d08c208a435e888f0b3908a6350868f0ea60e6c1694163887e09ac131825a82970c440a581630451052e0a58b7e86230b740a58dd6836306c42b242238442052440d822301ad0b264a6888f12d20b22002c00506210c660028560816f001405b4083800a020a086c005021902460028090862b00144634313800a1282186c00506590c1600285b286030014244414f800a053a17fc005067d00c6002803082ab00140aa41d9800a076217dc00508d901ce002807285ef00141b740b3800a02ca067c005019d0bc60028628817f001405f42ed800a0eba175c00511590b9e0028910849b001412642e5800a1b5a170c00511410b7e002889c85bb00141bd4221800a088210dc0050435) (q (ReplayFast.packedGroup 6 0x21407240c3849619ac0d140a381aa0904335823880bf4334072805f0496028c0ca40bf835e049c0f840a38346100c132408b81ce06da042c1af04c60732033c2370009013e0df823d038e0f840c7404981fe0374018401d803a19bc32d8240803b079432e82448037006c00e81af042e07a200ec21d0422082a00dc17d040a084c0c64005803a021400d8315007603ac024804f01ee03f4033806f00d60014045867b156a0474891827081171a1412082331416030a002c61d0d0a282c5b78005017e07f413d81c480df0504064406b895206840c4404f8076088400d801d00762dbc08b821b0d0204aa024c01d007603ac18a808501ca01245b781cf1d1a013c07e807d00e203b4125808d011e0492027c03b00922dbc1104049803a00ec075801b022e023c05884bf009204ac00d803b003a03ac08b808f016212fc0248085062a0e9439a80f7127201f417083130de616b40438d55008e0a5c17c4049822e04741468684805707641768403044d00760428691028215e4045802b007600c400d831500163cb400e80a3099a219c84985330976013c035867b0bee41d42078fc904e6012439480cb0db20a7a035c1f301ea07c2027c8670976174c342829500d6013a00ec141007600c4064806f00e2038c34080e1003a177404340e381c603bc0f240e381ea038c0bb408b8062006c045868101e5022e110803a8017002c04580c8810b021443f40f3822603ca09ac0cf04ba04ce2008226810b00ec075808482570464756810681d7006c01780350436046408b86811d5a35ea042c0eb0256330418a803b003602c47ec808f022e0bac17f8b6f15f6165406485050a2a145c04280fd0cfe0abc02f408594661074042412b9d1a00dc091cfa3022d03ae00d887f014a029c25f8595001e172405c803b062a045c4a981850c66120408c40e183e203840d6406b843e08340f5404f83da063410481c28037013c00d887f0d2204cc0a0806b1cd22c2a035c14100d641fc2a6809181a20b3a035c02b0af2022c05184cd10ce424c207841b10b639ec139404f803621fc00d8691003600c488680e500760244027802b028200ec01882bb0266072405b806b03e217642ed8659010e01c4120853500de103428c80c90d92442a048c1b10b7606441a0404f80620aec06f81f10cb2024414a82408037019400d804e812319ac0d7820f03d5013e072803b009e0882035c2890cd60802027c0fd016d006e032803b01ca006c027806b0df2024407581190b2a3eec0a18b5081d70bf416581230cba08f4103822e812300ec2ca8fbb209a2d445b7811880d7013c00d85d300ca00ec39a8589235e021c303806b0b2a1d4c04882510d2a200c2d689350e660e042d44091808e1ff42ad856b064600441aa8d5f0b4901ae2998594809f006c027801b0de61654032803b062a447415880eb01220b840f480a505ea04940a2404f8c0e01f42ca401b809e16240438607025600ac07b806b1a32006a095cb6f009e00ec09585050ea604642e383a31d8a484416b8184825700ec09a81370a2e04ac08c4137807604d4027856f022e0464756812b03160cbc39485c2826b08b40ff8213040104ae2bc8e7d029a3fdc486404f8de6120c37886f90af204ac07b8d19223a03ac186804f134904ae37986f91ffa2dbc01d811702320bec75685c7037604ac75a82c510b104ae18e831700660d9c09a41278806096a079c1e501e606ba089c0f501e2071a077c0e1049103b60f281f107fe096a06ac65d0cb207c2069c25b121e3702066c421063201c2064cd1913ed02ee200807080f300d40e986b904a100c6348803103921802018c079015a004405d8065239a0a6c471875111de03bc47483f711ca00c415e82cd0546370a05dc69100f202b400888ef11d202ec08084d311ce03241378399213e02d430a80d2819302b400888ef00f202ec0808cc711be0e1c36288e909a6239c28d855d0d5e03bc0f09077053e12aa05dc87f015a032203cc01111d206843cf887f015a02ec080807900ca032600888ef1dc211ac46f860106ee1dd205dc08700f202b43a9832511ce21fc00888e90aba019447786c10a4602ec46f81a1068a1e7c294814108d601c430090d502f600ea05dc01111d23bec05d4079810e032443f80ad002223bc089860111d220f479188e70aba03b446f81a1068a1e7c06a817111ca04dc0a0822500223f340668127240a01e401d8071091e40fa089c011022623a2064c87f002223a40648113834207243cf40c9819203b67708690819302b4008808702020d3c30080d511ca23bc36080ef11d206843cf8171026e03244718071091e3d143a188e70d2a15a40c940d5815a004447786c111d2148c07783f70a7a238c41983eb053d0326056801111d2021c46f81a10f3e050408088ef01de20f47979041209a046c064857c817706843cf40ad81761a42054c48b093605aa049c01112cd023613281a708020ffc0ca81a3223a045a032c565032e0344008834880af03b40af403d972608d401d40278226483a007c027001e15fc00b84bb1eca16dc01e921907c5003e013800f02e21652007c0270126035401d80a9022e0c5402b8291001d015e054802708a6024c06a83150a9a00dc2cc81170aa21554342806501ee05cc05686e30b160a6c21a8ec0801f153401b8599022e) (ReplayFast.packedGroup 6 0x46bc28f865f0d7e1a94370811b09b9010608b8017011e02c414f86af053a1cd40204045803e045c00b808f00b200041868afb009e3b2c18d805b0842012435c86af095e14ec022872d03821ccc38481a48093016400f804f022e005c047804880b7045c00b808f1d9602bc25b831d0032052c186811715f61c244a283ab0549013e00b830d15f60a7c35c86a9009e113425e91570d21013e08b829d0ad60c3418a85c908b2108418789ad10d217040cc82ce803f045c02c8001062a007c007829d053e00a435c86a9009e01c43d184bb0dd613e4434404f880610041768681019d007e08b8017011e016400080af016200dc014801f098201c420182ed0d0200640a5401f80b2000400b8117011e02c401b80291d960c6c0578315019e10040388809210e10842f1823f0af63db401d80590b2a3bec1a9801f03b5013614f80499d960c72022ca8900831d4c0a5402b862a1a042f180bb019d00a615582610556096468d4027880a0ffc5eb825517590096291851f13a5008628a85051d1a155a00dc07700d9005601a8a3301610006000803101be012400a8035000240ea00ac0010062076407881170092009c3bd8241002a000404f825b03d2023c0ec82a7061a0394057826d1fd211541be820302ee010400d80bf05da086c01283328037006c00a8049000202bc01580270b8e0764153830d022e1154136837d02ee01040478fe9040610e407281e90b4e008404f825b05c20bcc16080610ef20ff43dc802905b6398437982dc80571a0416e4027823208c401d401d89d221fa00ac00101e600c2000c01500ca0124009801505ba0004072801d016e17040158805006e1edc1eb829e8003005400980db01ca0c5402482dd000a07ec02680a700ca007405b85fd0bea1d84013829f0ad601142cc82ef0e4e0004125866f019e069c5d886a9095d00061fe81e5040206bc205800104b61d743da83d0808b0054026804901ca019400982dd000a02dc013801d053e0bbc0278011056a249c491849703c9009e02480e5002600540268065016e00740a8805d1e06011486f811705ee016c013830903510116026805d01ca004c00a82dd0092001403280b70bea007418a8f0f00be163c031804502b203a2031c60f1ed224d43b5405f822e1dec118405d81ca004c00a8065003a018c08b908300b501360248013002a013416e405b81ca011405e815701d1013e2e0831507e218fc86f8959021d013600280e500ca173c00e80b705de010c1f985ed07e202c486f8035022d010e07281e5019e092c86681a6802b004c0248015001e042c026813f0296010c038404d8026005400780cd00920014843802a802b004c0248015009a1a1c34285fb0009013602681170026018a026c015002601240218fdb1d1901160d7824b0329010e066908716dd0056009807100863a4400a810b027d010e038804903b2033c0218405100a0bb2009c013021612fc260804900460054019c14b219a0b92011c0371d22048a009c01301ca019405180450c32008c02482dd00ce1dec06180e9035e16540ac816f1241004e02486030046039403286190066013c00980b1009a04bc48a917f0a3a0c92027c0490046115416e80910b29013649080b1011e0552019c0e5009200d4053803303b22484180815304ba080a011c04901f2039418a82dd0e6a001401184bd0a6605d4660801300ca021c30c8047120a01bc01983dc8047012407282dd00e2008c033804d08a6019405f80a30ef6030a026c2dd004601c4072804900ca01148668e91018602fa011c0490c060c540028023061a0a9c08b808f108a029c22a844d0b32156473485ff053e090c743836903c5011608b80e500920bb405186670cd61dec033816680870764072813500b5008e00a80650092163c16c800504560054015804301f207ec06d80e50c2e186415a825b02ee07ac0c680230082056402e875b0eba1d7c74d87b50f4a01141ea824111321b6c379835905b60c8418481f6808701240728315035e0764125858f0b620654032865d008608f2015c01500e2039402d802b038e19bc032402b81ca01c402d825d005604cc067402b809201c4072805b049600ac00a8005062a163c2d8804d00860072026c01500c9010e44c90df0c1e0b22015c2650802069a00ac65700e2012400281fb01ca00ac25f80cd00b617e433d825d0496021c0468015041608f411580b902fa013c0df8279075a07d4147806a802b039412e807101b600542008023048a033c11581b903be0d5c06c401580e207ec1298247044e182c1158257008609e41bc81dd0022124c00a402b8cae01c4024800503f6039401586810cf6016c12e824b011a013402f8253048e089c305822b04ea095c13c8379075a11a4246849304d209f41478a2880bf10041dd81b8809b0974866820a805701c402480e5019a02fc33f825d00be00aa024c08b01ca021406580dd00e203240858083009247f409e8681009a0a1a024c04900ea0a7a024c0e50116019430c80c901ba130c2e78049018e035206ec08b0212022c260806501ca186404584c1097a021416881591242173c7ce80d583422412065c0e5000e022c06580c90982104c03280a305220122065c0171d221d942b3800f1eca022c03a82e30b2a000e068800281930424045c031019203c404580308193))) (q (q (ReplayFast.packedGroup 5 0x15a42b590030022122c2a58039210e207c032808709223c240114039805a447400085b10ad215ac8018011003200ec5b781d3010600e438482f1008a271400982af0876307a018c5690ad600b4008848b003200c405780830e12011c88e8056808f00c40238071015e122c801887f0a66108420e80810a2600ec37f808706aa0b42023c4a7093a1642016c0190ad615242a380170296007c384838d0059010e03880c509361642019c4910522031c054827e8023004404e80170ad215ac0088033013a00642a68083008e1c24017804301f6027480181bd01ca058c13f89c500d241fc86d82f0808f0044000826b01c9011612f826b1baa370404e8007191205e40908d9505a20d9c1d4815a808700c40da80a08067004404e815e804b00640194013983231041308286802300642b58011006202bc1598c1b18461c24610801302721a040438c1d0dbe304a009c56b002202bc01882b3183e06d42e74011802215ac01280cf003e045c0558013020100960128065056a15ac866804301fa00041da814880870434154402580a615a42b5802518164334020c001003e0ddc0804025822e400c01282a91216010a012c0fd09821a0400080d700e2206c1db840301a5004600c804100221d3404140118032156c2b48011008204e40438025009215b43f987cf008a05a40ea4045803204e40438047002215a42b5855b098212e4038804b009a01144eb83911396189c7d7898e809b00444e489c30d821c747d7898c808b00647e985ab02361a54022404b8f56241436e89668093010409c808700220064024804712d5012609c8087013603444ee4041808215ac2e780e4808301942b48041009223f2020c065002200642b4856b0ab61534025907f247602d4063804d131a270c311812d0081013603282b500221864026898f0cea272a026c0650c322e6c3fa87a7088a0102025c011003215a42b5855b0a9621042b687f50f4e06cc52285310c321114223807108560252024c59500322e6c3fc880f0fea1e9c15a856b0ab6068413f8619088a111c33c80710856174c5478092808b15a42b5801720060bc2020cf9d00e1004e1bb8012806f34642ca402380ca00640238322803f005c00f81d9022e023c7b386331092302c18a804b024a165200ec117002e023c0578fe90ace007200fc0590002005c90c801f006e01c4011802908060bb402086a90d5e17fc22486068083045c00b808f0099008e0119023053d00de00f8117002e023c90c830d062a2bec02283cd006e0b7c0588065097a15ac14e829f089e033c1b487350d2a1abc8ab80870082079c86f82430b2a0224182845b0e66) (ReplayFast.packedGroup 4 0x600480a7014a0c54000863300d20012000c009014e003414f9081054e0c3418a8001134a002c1278019020e0144060803d10d21b8c37984590b16425400783d68033002405380a5001a0c5400089a501f201a44238594801b002c08b845d04a10006268800d0012029c18a829f21020a9c000894b0c35000600480a70016134414f9081054e0264211824f019e001400081d920f6041c145828f047e05cc01e81f90a8a0154379811505aa00a43e0802b104e061a002c0090016093c080859506ee01ec0024009800e057400580210af209440118075001205c42ac88690fba2e3449d400980160944011807500ca008400c8083002e0344021875302be1abc37686f5098605fc0044023804215e4003815d002e002c09d80b909721f748c44021802e165400582512106403c4fe4015a10616e2009c30b21010046128800b8ad6004400a80310a96002c003848b136604140198064801715ac008802d0ad2400c00a8013005e00c40de848b0162008c038807f00fa00840058594804715ac0128709005a4334008801507fa010c03281390165004e2458001084201c400990cd004e206a00ac0310ad215ac0169003002244740118071002a004e000801308020584088811e8027004c0b2826b1b81005688e848b0029008e016911d0062)) (q (ReplayFast.packedGroup 3 0x2600280170b6a0042002c005011e000c0008f66800b000c0178004800700240298001001a000c3a984f710fd003600080ac8013000434840038016093c0018001008202bc1e280410012000c18a800b04a22ec42da86a900f20d4401f81308013000c000800b0012094400f8117054e023c094801d09c21e3a004c003001200d4002c0010c120012004c00300020f12001c00b04a2005c0ce8001801200040018117006a3304002c117062a002c128801300e5000e0058009011e000486680b107ca0a9c1868595127606940c040018002007c0028003002a0a7a002c001003e002405283150c66040c4b1807b006d) (ReplayFast.packedGroup 0 0x1400b8003001200bc0eb8afb03a6057400383150002002c43f80970035))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24247 : (runProg 6 (evenMask 217) (s24247,get4 s24247 0) p24247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h88 h92 h93 h112 h118 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s24247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R Z5304 u112 112),Z992,Z992⟩,⟨Z1850,Z6960,Z1850,Z1850⟩,⟨Z2676,(R Z7735 u92 92),Z2676,Z2676⟩⟩,⟨⟨Z187,Z4202,Z187,Z187⟩,⟨Z1164,(R Z5853 u112 112),Z1164,Z1164⟩,⟨Z2043,(R Z7227 u88 88),Z2043,Z2043⟩,Z2883⟩,⟨⟨(R Z401 u80 80),Z4868,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1330,(R Z6404 u88 88),Z1330,Z1330⟩,⟨(R u107 Z2228 107),(R (R Z7449 u92 92) u118 118),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3103 u92 92)⟩,⟨⟨Z761,(R (R Z5083 u78 78) u112 112),Z761,Z761⟩,⟨Z1572,Z6713,Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R Z7608 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,Z5414,Z1008,Z1008⟩,⟨Z1886,(R Z6980 u88 88),Z1886,Z1886⟩,⟨Z2796,(R Z7767 u92 92),Z2796,Z2796⟩⟩,⟨⟨(R u22 Z263 22),Z4484,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1202 22),(R Z6062 u92 92),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2064,(R Z7255 u92 92),Z2064,Z2064⟩,(R u126 Z2973 126)⟩,⟨⟨Z484,(R Z4913 u78 78),Z484,Z484⟩,⟨Z1362,(R Z6458 u88 88),Z1362,Z1362⟩,⟨(R u43 Z2247 43),(R Z7479 u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3235⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z5121 u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1616,(R Z6796 u92 92),Z1616,Z1616⟩,⟨(R u49 Z2523 49),(R (R Z7646 u88 88) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4030 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),(R Z5633 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1964,(R Z7018 u118 118),Z1964,Z1964⟩,⟨Z2828,(R Z7791 u118 118),Z2828,Z2828⟩⟩,⟨⟨Z332,(R Z4694 u112 112),Z332,Z332⟩,⟨(R Z1276 u29 29),(R Z6220 u118 118),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2094,(R Z7411 u88 88),Z2094,Z2094⟩,(R u43 Z3005 43)⟩,⟨⟨(R u107 Z545 107),Z4982,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u32 Z1418 32),Z6502,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u45 Z2309 45),(R Z7528 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u32 Z3274 32)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5164 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1647 32),(R Z6843 u92 92),(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨(R u113 Z2602 113),(R (R Z7669 u88 88) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3653⟩⟩,⟨⟨⟨Z165,(R Z4136 u78 78),Z165,Z165⟩,⟨(R u22 Z1110 22),(R Z5807 u112 112),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z1994 u118 118),Z7189,(R Z1994 u118 118),(R Z1994 u118 118)⟩,Z2847⟩,⟨⟨(R u16 Z361 16),(R Z4759 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1311,Z6330,Z1311,Z1311⟩,⟨Z2195,(R Z7429 u88 88),Z2195,Z2195⟩,Z3073⟩,⟨⟨(R Z613 u80 80),(R Z5061 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1497 93),(R Z6568 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z7576 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3357⟩,⟨⟨Z967,(R Z5189 u78 78),Z967,Z967⟩,⟨Z1780,(R Z6905 u88 88),Z1780,Z1780⟩,⟨Z2659,(R Z7691 u92 92),Z2659,Z2659⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z996,Z5336,Z996,Z996⟩,⟨Z1859,Z6965,Z1859,Z1859⟩,⟨Z2680,(R Z7740 u92 92),Z2680,Z2680⟩⟩,⟨⟨Z193,(R Z4234 u112 112),Z193,Z193⟩,⟨Z1185,(R Z5863 u112 112),Z1185,Z1185⟩,⟨Z2048,(R (R Z7234 u88 88) u118 118),Z2048,Z2048⟩,(R (R Z2892 u88 88) u118 118)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4879,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1341,Z6422,Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z7453,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3196 126)⟩,⟨⟨(R Z774 u80 80),(R Z5102 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 Z1580 32),(R Z6736 u88 88),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2510 113),(R Z7628 u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,(R Z5561 u112 112),Z1018,Z1018⟩,⟨Z1890,Z6990,Z1890,Z1890⟩,⟨Z2809,(R Z7772 u118 118),Z2809,Z2809⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4592,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1208,Z6072,Z1208,Z1208⟩,⟨Z2068,Z7271,Z2068,Z2068⟩,(R u126 Z2979 126)⟩,⟨⟨Z500,(R Z4917 u78 78),Z500,Z500⟩,⟨Z1385,(R Z6470 u88 88),Z1385,Z1385⟩,⟨(R u43 Z2252 43),Z7488,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3244⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R Z5126 u78 78),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u32 Z1626 32),(R Z6808 u92 92),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u49 Z2530 49),(R (R Z7650 u88 88) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4068,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1098 22),(R Z5644 u112 112),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1969,Z7036,Z1969,Z1969⟩,⟨Z2833,(R Z7833 u118 118),Z2833,Z2833⟩⟩,⟨⟨Z336,(R Z4706 u112 112),Z336,Z336⟩,⟨(R u93 Z1281 93),Z6298,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7415,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u107 Z554 107),Z4999,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1422,Z6528,Z1422,Z1422⟩,⟨(R u109 Z2314 109),Z7533,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u32 Z3284 32)⟩,⟨⟨Z907,(R Z5171 u78 78),Z907,Z907⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6850,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7675 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3674⟩⟩,⟨⟨⟨Z173,(R Z4160 u78 78),Z173,Z173⟩,⟨(R u22 Z1114 22),Z5819,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2006,Z7193,Z2006,Z2006⟩,Z2852⟩,⟨⟨Z365,(R (R Z4763 u78 78) u112 112),Z365,Z365⟩,⟨Z1316,Z6340,Z1316,Z1316⟩,⟨Z2203,(R Z7434 u92 92),Z2203,Z2203⟩,Z3077⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5067 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1506 93),(R Z6588 u118 118),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7586,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3452⟩,⟨⟨Z971,(R Z5230 u112 112),Z971,Z971⟩,⟨(R u43 Z1789 43),(R Z6913 u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2664,Z7703,Z2664,Z2664⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,(R Z5358 u112 112),Z1000,Z1000⟩,⟨Z1874,(R Z6971 u88 88),Z1874,Z1874⟩,⟨(R u113 Z2726 113),(R (R Z7750 u92 92) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4312,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,Z5970,Z1190,Z1190⟩,⟨Z2052,(R Z7238 u92 92),Z2052,Z2052⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z434 65),(R Z4895 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R Z6436 u118 118),Z1351,Z1351⟩,⟨(R u107 Z2237 107),(R Z7457 u118 118),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 (R (R Z3205 u118 118) u125 125) 126)⟩,⟨⟨(R u16 Z779 16),(R (R Z5110 u78 78) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1590,(R Z6760 u118 118),Z1590,Z1590⟩,⟨(R u113 Z2514 113),(R Z7634 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5573,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1925 109),(R Z6999 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2817,Z7779,Z2817,Z2817⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4624,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 Z1214 22),Z6120,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2078,(R Z7287 u118 118),Z2078,Z2078⟩,Z2986⟩,⟨⟨(R Z508 u78 78),Z4939,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1407 u92 92),(R Z6482 u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2276 107),(R Z7506 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u16 Z795 16),(R Z5135 u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u32 Z1632 32),(R (R Z6819 u88 88) u92 92),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2552 113),(R Z7654 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4102 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1102 22),(R Z5698 u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1980,(R Z7109 u88 88),Z1980,Z1980⟩,⟨Z2837,Z7841,Z2837,Z2837⟩⟩,⟨⟨Z344,(R Z4733 u78 78),Z344,Z344⟩,⟨(R u93 Z1292 93),Z6306,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7421,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z565,(R Z5042 u112 112),Z565,Z565⟩,⟨Z1428,(R Z6536 u92 92),Z1428,Z1428⟩,⟨(R u109 Z2321 109),(R Z7567 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z931 u86 86),(R Z5175 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1754,Z6855,Z1754,Z1754⟩,⟨(R u113 Z2617 113),(R Z7681 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3683⟩⟩,⟨⟨⟨Z177,(R (R Z4170 u78 78) u112 112),Z177,Z177⟩,⟨Z1149,(R Z5831 u112 112),Z1149,Z1149⟩,⟨Z2020,Z7201,Z2020,Z2020⟩,Z2859⟩,⟨⟨(R u16 Z370 16),Z4768,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1320,Z6348,Z1320,Z1320⟩,⟨(R u43 Z2212 43),(R Z7440 u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3083⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5072 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1517 93) u125 125),(R Z6638 u118 118),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7595 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3463⟩,⟨⟨Z983,Z5278,Z983,Z983⟩,⟨(R u107 Z1815 107),Z6935,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2668,(R Z7723 u118 118),Z2668,Z2668⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z5402,Z1004,Z1004⟩,⟨Z1879,(R Z6975 u88 88),Z1879,Z1879⟩,⟨(R u22 Z2750 22),(R Z7761 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4402 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1196 u88 88),Z6034,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2060,Z7247,Z2060,Z2060⟩,Z2960⟩,⟨⟨Z455,(R Z4907 u78 78),Z455,Z455⟩,⟨(R Z1356 u92 92),Z6448,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2241 107),Z7467,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (R (R Z3209 u118 118) u125 125) 126)⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z5115 u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u93 Z1612 93),Z6784,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2518 113),(R Z7641 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5580 u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1943,Z7004,Z1943,Z1943⟩,⟨Z2821,Z7784,Z2821,Z2821⟩⟩,⟨⟨Z328,(R Z4654 u112 112),Z328,Z328⟩,⟨(R u32 Z1219 32),Z6182,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2085,(R Z7401 u92 92),Z2085,Z2085⟩,(R u126 Z2990 126)⟩,⟨⟨Z512,Z4949,Z512,Z512⟩,⟨(R Z1411 u92 92),(R Z6490 u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2300 45),(R Z7522 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3270⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z6824 u88 88),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u49 Z2576 49),(R Z7658 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R Z4122 u78 78),Z141,Z141⟩,⟨(R u22 Z1106 22),(R Z5791 u112 112),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1990 u118 118),Z7138,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2841,(R Z7851 u118 118),Z2841,Z2841⟩⟩,⟨⟨Z352,(R Z4752 u78 78),Z352,Z352⟩,⟨Z1307,Z6314,Z1307,Z1307⟩,⟨Z2177,(R Z7425 u88 88),Z2177,Z2177⟩,Z3047⟩,⟨⟨(R u16 Z582 16),(R Z5050 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1437,(R (R Z6556 u92 92) u118 118),Z1437,Z1437⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7571 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3337⟩,⟨⟨Z936,(R (R Z5183 u78 78) u112 112),Z936,Z936⟩,⟨Z1771,(R Z6879 u118 118),Z1771,Z1771⟩,⟨Z2646,(R Z7686 u88 88),Z2646,Z2646⟩,Z3694⟩⟩,⟨⟨⟨Z182,(R Z4178 u78 78),Z182,Z182⟩,⟨Z1155,(R Z5843 u112 112),Z1155,Z1155⟩,⟨Z2028,Z7218,Z2028,Z2028⟩,Z2866⟩,⟨⟨Z383,(R Z4821 u112 112),Z383,Z383⟩,⟨Z1324,(R Z6356 u88 88),Z1324,Z1324⟩,⟨(R u43 Z2223 43),(R Z7445 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3095⟩,⟨⟨Z688,(R Z5079 u78 78),Z688,Z688⟩,⟨(R u32 Z1531 32),(R Z6694 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7600,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3495⟩,⟨⟨Z988,(R Z5293 u112 112),Z988,Z988⟩,⟨(R u107 Z1830 107),(R Z6942 u118 118),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2672,(R Z7729 u118 118),Z2672,Z2672⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,(R Z5306 u112 112),Z993,Z993⟩,⟨Z1853,(R Z6961 u92 92),Z1853,Z1853⟩,⟨Z2677,(R Z7736 u92 92),Z2677,Z2677⟩⟩,⟨⟨Z190,Z4218,Z190,Z190⟩,⟨Z1167,(R Z5854 u112 112),Z1167,Z1167⟩,⟨Z2044,(R (R Z7228 u88 88) u92 92),Z2044,Z2044⟩,(R (R Z2888 u88 88) u118 118)⟩,⟨⟨(R Z402 u88 88),(R Z4871 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1333,Z6406,Z1333,Z1333⟩,⟨(R u107 Z2229 107),(R Z7450 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3104 u92 92)⟩,⟨⟨Z764,(R Z5084 u78 78),Z764,Z764⟩,⟨(R u32 Z1577 32),(R Z6719 u88 88),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2507 113),(R Z7614 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R Z5516 u112 112),Z1009,Z1009⟩,⟨Z1887,(R Z6981 u88 88),Z1887,Z1887⟩,⟨Z2797,(R Z7768 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R u22 Z267 22),(R Z4494 u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u32 (R u22 Z1203 22) 32),(R Z6064 u92 92),(R u32 (R u22 Z1203 22) 32),(R u32 (R u22 Z1203 22) 32)⟩,⟨Z2065,(R Z7256 u92 92),Z2065,Z2065⟩,Z2975⟩,⟨⟨Z488,(R Z4914 u78 78),Z488,Z488⟩,⟨Z1371,(R Z6460 u88 88),Z1371,Z1371⟩,⟨(R u43 Z2248 43),(R Z7483 u118 118),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3236⟩,⟨⟨(R u16 Z788 16),(R (R Z5122 u78 78) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1617,Z6797,Z1617,Z1617⟩,⟨(R u49 Z2525 49),(R (R Z7647 u88 88) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4032 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1091 u86 86),(R Z5638 u112 112),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1965,(R Z7023 u118 118),Z1965,Z1965⟩,⟨Z2829,(R Z7792 u118 118),Z2829,Z2829⟩⟩,⟨⟨Z333,(R Z4696 u112 112),Z333,Z333⟩,⟨Z1278,Z6230,Z1278,Z1278⟩,⟨(R Z2096 u112 112),Z7412,(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z547 107),(R Z4986 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u32 Z1419 32),(R Z6518 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u45 Z2310 45),(R Z7529 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3281⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5165 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6844 u92 92) u118 118),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7672 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3654⟩⟩,⟨⟨⟨Z166,(R Z4138 u78 78),Z166,Z166⟩,⟨(R u22 Z1111 22),(R Z5808 u112 112),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z1995 u118 118),(R Z7190 u88 88),(R Z1995 u118 118),(R Z1995 u118 118)⟩,Z2849⟩,⟨⟨(R u16 Z362 16),(R Z4760 u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1312,Z6332,Z1312,Z1312⟩,⟨Z2200,(R (R Z7430 u88 88) u118 118),Z2200,Z2200⟩,Z3074⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5064 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1498 93),Z6574,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),(R Z7577 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3359⟩,⟨⟨Z968,(R Z5191 u78 78),Z968,Z968⟩,⟨Z1781,Z6906,Z1781,Z1781⟩,⟨Z2660,(R (R Z7693 u92 92) u118 118),Z2660,Z2660⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,Z5339,Z997,Z997⟩,⟨Z1866,(R Z6967 u118 118),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R Z7745 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4235 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,(R Z5865 u112 112),Z1186,Z1186⟩,⟨Z2049,(R Z7235 u88 88),Z2049,Z2049⟩,(R u49 Z2902 49)⟩,⟨⟨Z406,(R Z4884 u112 112),Z406,Z406⟩,⟨Z1342,Z6426,Z1342,Z1342⟩,⟨(R u107 Z2234 107),Z7454,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z775 u80 80),(R Z5106 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1581 32),Z6739,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2511 113),(R Z7629 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,Z5566,Z1019,Z1019⟩,⟨(R u45 Z1892 45),Z6991,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2810,Z7776,Z2810,Z2810⟩⟩,⟨⟨(R Z295 u78 78),Z4596,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u32 Z1209 32),(R Z6086 u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2069,Z7281,Z2069,Z2069⟩,(R u126 Z2983 126)⟩,⟨⟨Z501,(R Z4918 u78 78),Z501,Z501⟩,⟨Z1397,(R Z6476 u88 88),Z1397,Z1397⟩,⟨(R u107 Z2270 107),Z7492,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3246⟩,⟨⟨(R u16 Z792 16),(R Z5129 u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u32 (R u16 Z1628 16) 32),Z6809,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u49 Z2532 49),(R (R Z7651 u88 88) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1099 22),(R Z5646 u112 112),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1970,Z7073,Z1970,Z1970⟩,⟨Z2834,Z7834,Z2834,Z2834⟩⟩,⟨⟨Z340,(R Z4708 u112 112),Z340,Z340⟩,⟨Z1284,Z6300,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7416,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z556 107),(R Z5024 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 Z1424 32),Z6530,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 Z2315 109),Z7534,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u126 Z3291 126)⟩,⟨⟨Z923,(R Z5172 u78 78),Z923,Z923⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6851,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7677 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3675⟩⟩,⟨⟨⟨Z174,(R Z4162 u78 78),Z174,Z174⟩,⟨(R u22 Z1115 22),(R Z5823 u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2015,Z7196,Z2015,Z2015⟩,Z2853⟩,⟨⟨(R u16 Z367 16),(R Z4764 u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1317,Z6342,Z1317,Z1317⟩,⟨Z2204,Z7435,Z2204,Z2204⟩,Z3078⟩,⟨⟨Z618,(R (R Z5068 u78 78) u112 112),Z618,Z618⟩,⟨(R u93 Z1509 93),Z6590,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7587,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3454⟩,⟨⟨Z979,(R Z5242 u112 112),Z979,Z979⟩,⟨(R u43 Z1801 43),Z6915,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2665,Z7711,Z2665,Z2665⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1001,Z5360,Z1001,Z1001⟩,⟨Z1875,(R (R Z6972 u88 88) u92 92),Z1875,Z1875⟩,⟨(R (R Z2731 u118 118) u125 125),(R Z7757 u92 92),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z232 65),Z4376,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,Z5978,Z1191,Z1191⟩,⟨Z2054,Z7242,Z2054,Z2054⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z437 65),(R Z4897 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1352,Z6440,Z1352,Z1352⟩,⟨(R u107 Z2238 107),Z7459,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R (R Z3206 u118 118) u125 125) 126)⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z5111 u78 78),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u93 Z1609 93),Z6779,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2515 113),(R Z7638 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5576,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1930 109),(R Z7000 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2818,Z7781,Z2818,Z2818⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4632 u112 112),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u32 (R u22 Z1215 22) 32),(R Z6124 u88 88),(R u32 (R u22 Z1215 22) 32),(R u32 (R u22 Z1215 22) 32)⟩,⟨Z2079,(R Z7288 u118 118),Z2079,Z2079⟩,Z2987⟩,⟨⟨Z509,Z4940,Z509,Z509⟩,⟨(R Z1408 u92 92),(R Z6484 u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2277 107),(R Z7507 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z5137 u78 78),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z6820 u88 88),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2556 113),(R Z7655 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4104 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1103 22),(R Z5699 u112 112),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1982,(R Z7129 u92 92),Z1982,Z1982⟩,⟨Z2838,(R Z7843 u118 118),Z2838,Z2838⟩⟩,⟨⟨Z346,Z4734,Z346,Z346⟩,⟨(R u93 Z1293 93),Z6308,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2155,Z7422,Z2155,Z2155⟩,(R u107 Z3042 107)⟩,⟨⟨(R u16 Z576 16),Z5044,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u32 Z1430 32),(R Z6538 u92 92),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u109 Z2322 109),(R (R Z7568 u88 88) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R Z932 u86 86),(R (R Z5178 u78 78) u112 112),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1755,Z6861,Z1755,Z1755⟩,⟨Z2628,(R (R Z7682 u88 88) u118 118),Z2628,Z2628⟩,Z3684⟩⟩,⟨⟨⟨Z178,(R (R Z4171 u78 78) u112 112),Z178,Z178⟩,⟨Z1151,(R Z5838 u112 112),Z1151,Z1151⟩,⟨Z2021,(R Z7215 u88 88),Z2021,Z2021⟩,Z2860⟩,⟨⟨(R u16 Z371 16),(R Z4779 u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1321,Z6350,Z1321,Z1321⟩,⟨(R u43 Z2213 43),Z7442,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3089⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5074 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u93 Z1518 93) u125 125),(R Z6658 u118 118),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7596 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3464⟩,⟨⟨Z984,(R Z5280 u112 112),Z984,Z984⟩,⟨(R u107 Z1819 107),(R Z6936 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2669,Z7724,Z2669,Z2669⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R Z5408 u112 112),Z1005,Z1005⟩,⟨Z1883,(R Z6976 u88 88),Z1883,Z1883⟩,⟨(R u22 Z2753 22),(R (R Z7763 u92 92) u118 118),(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨Z244,(R Z4404 u112 112),Z244,Z244⟩,⟨(R Z1197 u88 88),Z6042,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2061,(R Z7248 u92 92),Z2061,Z2061⟩,Z2962⟩,⟨⟨Z459,(R Z4908 u78 78),Z459,Z459⟩,⟨Z1358,(R Z6450 u88 88),Z1358,Z1358⟩,⟨(R u43 Z2243 43),(R Z7470 u118 118),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3211⟩,⟨⟨(R u16 Z784 16),(R Z5118 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1613 93),Z6788,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2519 113),(R Z7642 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3976,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z5585,Z1042,Z1042⟩,⟨Z1955,(R Z7005 u118 118),Z1955,Z1955⟩,⟨Z2822,Z7786,Z2822,Z2822⟩⟩,⟨⟨Z329,(R Z4656 u112 112),Z329,Z329⟩,⟨Z1220,(R Z6186 u88 88),Z1220,Z1220⟩,⟨Z2087,Z7402,Z2087,Z2087⟩,(R u126 Z2991 126)⟩,⟨⟨(R u43 Z522 43),Z4967,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1412,(R Z6492 u88 88),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z7523 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u32 Z3271 32)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5160 u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 (R u16 Z1642 16) 32),(R (R Z6825 u88 88) u118 118),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨(R u49 Z2579 49),(R Z7659 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩⟩,⟨⟨⟨Z160,(R Z4124 u78 78),Z160,Z160⟩,⟨(R u22 Z1107 22),Z5792,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1991,Z7139,Z1991,Z1991⟩,Z2843⟩,⟨⟨Z353,(R Z4754 u78 78),Z353,Z353⟩,⟨Z1308,Z6316,Z1308,Z1308⟩,⟨Z2178,(R Z7426 u88 88),Z2178,Z2178⟩,Z3052⟩,⟨⟨Z593,(R Z5057 u78 78),Z593,Z593⟩,⟨(R u93 Z1493 93),(R Z6562 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,(R Z7572 u88 88),Z2329,Z2329⟩,Z3351⟩,⟨⟨Z941,(R (R Z5184 u78 78) u112 112),Z941,Z941⟩,⟨Z1772,(R Z6889 u88 88),Z1772,Z1772⟩,⟨Z2647,(R Z7687 u88 88),Z2647,Z2647⟩,Z3707⟩⟩,⟨⟨⟨Z184,(R Z4180 u78 78),Z184,Z184⟩,⟨Z1158,(R Z5844 u112 112),Z1158,Z1158⟩,⟨Z2032,(R Z7223 u118 118),Z2032,Z2032⟩,Z2871⟩,⟨⟨Z386,(R Z4833 u112 112),Z386,Z386⟩,⟨Z1325,(R Z6364 u92 92),Z1325,Z1325⟩,⟨(R u43 Z2225 43),(R Z7446 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3100 u92 92)⟩,⟨⟨Z696,(R Z5080 u78 78),Z696,Z696⟩,⟨(R u32 (R u22 Z1533 22) 32),(R Z6696 u118 118),(R u32 (R u22 Z1533 22) 32),(R u32 (R u22 Z1533 22) 32)⟩,⟨Z2456,(R Z7601 u118 118),Z2456,Z2456⟩,Z3498⟩,⟨⟨Z989,Z5294,Z989,Z989⟩,⟨Z1833,Z6944,Z1833,Z1833⟩,⟨Z2673,Z7732,Z2673,Z2673⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z994,Z5333,Z994,Z994⟩,⟨Z1856,Z6962,Z1856,Z1856⟩,⟨Z2678,(R (R Z7737 u92 92) u118 118),Z2678,Z2678⟩⟩,⟨⟨Z191,Z4226,Z191,Z191⟩,⟨Z1172,(R Z5856 u112 112),Z1172,Z1172⟩,⟨Z2046,(R Z7229 u88 88),Z2046,Z2046⟩,(R (R Z2889 u88 88) u118 118)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4872,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1338,(R Z6410 u92 92),Z1338,Z1338⟩,⟨(R u107 Z2230 107),(R Z7451 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z772 u80 80),(R Z5085 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 Z1578 32),Z6722,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2508 113),(R Z7619 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1011,(R Z5527 u112 112),Z1011,Z1011⟩,⟨Z1888,(R Z6982 u92 92),Z1888,Z1888⟩,⟨Z2805,Z7769,Z2805,Z2805⟩⟩,⟨⟨Z277,(R Z4496 u112 112),Z277,Z277⟩,⟨(R u22 Z1205 22),Z6066,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2066,(R Z7261 u118 118),Z2066,Z2066⟩,Z2976⟩,⟨⟨Z489,(R Z4915 u78 78),Z489,Z489⟩,⟨Z1382,(R Z6464 u88 88),Z1382,Z1382⟩,⟨(R u43 Z2249 43),(R Z7484 u118 118),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3237⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z5123 u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1618,Z6801,Z1618,Z1618⟩,⟨(R u49 Z2528 49),(R (R (R Z7648 u88 88) u92 92) u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4050 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1096 22),Z5640,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1966,(R Z7032 u118 118),Z1966,Z1966⟩,⟨Z2830,(R Z7793 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z334,(R Z4698 u112 112),Z334,Z334⟩,⟨(R Z1279 u29 29),Z6232,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R Z2100 u112 112),(R Z7413 u92 92),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z548 107),Z4988,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u32 Z1420 32),(R Z6520 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u45 Z2311 45),(R Z7530 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u32 Z3282 32)⟩,⟨⟨Z883,(R Z5166 u78 78),Z883,Z883⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6848,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2604 113),(R Z7673 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3671⟩⟩,⟨⟨⟨Z167,(R Z4142 u78 78),Z167,Z167⟩,⟨(R u22 Z1112 22),(R Z5810 u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1996,Z7191,Z1996,Z1996⟩,Z2850⟩,⟨⟨Z363,(R Z4761 u78 78),Z363,Z363⟩,⟨Z1314,(R Z6334 u118 118),Z1314,Z1314⟩,⟨Z2201,(R Z7432 u88 88),Z2201,Z2201⟩,Z3075⟩,⟨⟨(R Z615 u92 92),(R Z5065 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1500 93),Z6582,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2338 45),(R Z7578 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3418⟩,⟨⟨Z969,Z5196,Z969,Z969⟩,⟨Z1782,(R Z6907 u92 92),Z1782,Z1782⟩,⟨Z2661,(R Z7695 u92 92),Z2661,Z2661⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R Z5347 u112 112),Z998,Z998⟩,⟨Z1870,Z6969,Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R Z7746 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4236 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1187,(R Z5867 u112 112),Z1187,Z1187⟩,⟨Z2050,(R Z7236 u88 88),Z2050,Z2050⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z414 1),(R Z4889 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z6430,Z1343,Z1343⟩,⟨(R u107 Z2235 107),Z7455,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3200 126)⟩,⟨⟨Z776,(R Z5107 u78 78),Z776,Z776⟩,⟨(R u32 Z1582 32),Z6751,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2512 113),Z7632,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R Z5567 u112 112),Z1025,Z1025⟩,⟨(R u109 Z1918 109),(R Z6992 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2815,Z7777,Z2815,Z2815⟩⟩,⟨⟨(R Z296 u86 86),Z4600,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u32 Z1210 32),Z6094,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2073,(R Z7283 u118 118),Z2073,Z2073⟩,(R u126 Z2984 126)⟩,⟨⟨(R Z506 u78 78),(R Z4920 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1401,(R (R Z6478 u88 88) u118 118),Z1401,Z1401⟩,⟨(R u107 Z2271 107),(R (R Z7502 u88 88) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R (R Z5133 u78 78) u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u32 Z1630 32),Z6811,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2550 113),(R Z7652 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4088,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1100 22),(R Z5688 u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1973,Z7086,Z1973,Z1973⟩,⟨Z2835,(R Z7837 u118 118),Z2835,Z2835⟩⟩,⟨⟨Z341,Z4720,Z341,Z341⟩,⟨(R u93 Z1286 93),(R Z6302 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7417,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z557 107),(R Z5031 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u32 Z1425 32),Z6532,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 Z2317 109),Z7536,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u126 Z3292 126)⟩,⟨⟨Z924,(R (R Z5173 u78 78) u112 112),Z924,Z924⟩,⟨Z1731,(R Z6852 u118 118),Z1731,Z1731⟩,⟨(R u113 Z2614 113),(R (R Z7678 u88 88) u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3679⟩⟩,⟨⟨⟨Z175,(R Z4164 u78 78),Z175,Z175⟩,⟨(R u22 Z1121 22),(R Z5828 u112 112),(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨Z2017,(R Z7198 u118 118),Z2017,Z2017⟩,Z2855⟩,⟨⟨(R u16 Z368 16),(R Z4765 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1318,Z6344,Z1318,Z1318⟩,⟨Z2205,Z7436,Z2205,Z2205⟩,Z3079⟩,⟨⟨(R u109 Z657 109),(R Z5069 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u93 Z1515 93) u125 125),Z6594,(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7588 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3458⟩,⟨⟨Z980,(R Z5253 u112 112),Z980,Z980⟩,⟨(R u43 Z1802 43),Z6933,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2666,(R Z7714 u118 118),Z2666,Z2666⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1002,(R Z5398 u112 112),Z1002,Z1002⟩,⟨Z1876,(R Z6973 u88 88),Z1876,Z1876⟩,⟨Z2737,(R (R Z7759 u92 92) u118 118),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z233 65),Z4388,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,Z5994,Z1193,Z1193⟩,⟨Z2055,(R Z7244 u118 118),Z2055,Z2055⟩,Z2946⟩,⟨⟨(R u65 Z440 65),(R Z4904 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z6442,Z1353,Z1353⟩,⟨(R u107 Z2239 107),Z7460,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R u16 Z781 16),(R Z5112 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1610 93),(R Z6781 u88 88),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2516 113),(R (R Z7639 u88 88) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),(R Z5577 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1931 109),Z7002,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2819,Z7782,Z2819,Z2819⟩⟩,⟨⟨Z300,Z4636,Z300,Z300⟩,⟨(R u32 (R u22 Z1216 22) 32),Z6160,(R u32 (R u22 Z1216 22) 32),(R u32 (R u22 Z1216 22) 32)⟩,⟨Z2081,(R Z7289 u118 118),Z2081,Z2081⟩,Z2988⟩,⟨⟨(R Z510 u78 78),Z4946,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1409 u92 92),(R Z6486 u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2278 107),(R Z7509 u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3264⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R Z5157 u78 78),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 (R u16 Z1637 16) 32),(R Z6821 u88 88),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u113 Z2557 113),(R (R Z7656 u88 88) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1104 22),(R Z5701 u112 112),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1984,(R Z7134 u92 92),Z1984,Z1984⟩,⟨Z2839,(R Z7844 u118 118),Z2839,Z2839⟩⟩,⟨⟨Z347,(R Z4746 u112 112),Z347,Z347⟩,⟨(R u93 Z1299 93),(R Z6310 u92 92),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,(R Z7423 u88 88),Z2175,Z2175⟩,(R u107 Z3044 107)⟩,⟨⟨(R u16 Z577 16),(R Z5047 u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u32 Z1431 32),(R Z6552 u92 92),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u109 Z2324 109),(R Z7569 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3326⟩,⟨⟨Z933,(R Z5179 u78 78),Z933,Z933⟩,⟨Z1756,Z6862,Z1756,Z1756⟩,⟨Z2639,(R (R Z7683 u88 88) u118 118),Z2639,Z2639⟩,Z3686⟩⟩,⟨⟨⟨Z179,(R (R Z4172 u78 78) u112 112),Z179,Z179⟩,⟨Z1152,Z5839,Z1152,Z1152⟩,⟨Z2022,Z7216,Z2022,Z2022⟩,Z2864⟩,⟨⟨(R u16 Z373 16),(R Z4794 u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1322,Z6352,Z1322,Z1322⟩,⟨(R u43 Z2214 43),Z7443,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3090⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5075 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1519,Z6662,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7598,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3467⟩,⟨⟨Z985,Z5281,Z985,Z985⟩,⟨(R u107 Z1827 107),Z6937,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2670,(R Z7727 u118 118),Z2670,Z2670⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,(R Z5409 u112 112),Z1006,Z1006⟩,⟨Z1884,(R Z6977 u88 88),Z1884,Z1884⟩,⟨Z2787,(R (R Z7764 u92 92) u118 118),Z2787,Z2787⟩⟩,⟨⟨Z247,Z4408,Z247,Z247⟩,⟨(R Z1198 u88 88),Z6050,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2062,(R Z7251 u92 92),Z2062,Z2062⟩,Z2970⟩,⟨⟨Z475,(R Z4909 u78 78),Z475,Z475⟩,⟨(R Z1359 u92 92),(R (R Z6454 u88 88) u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2244 43),(R Z7475 u118 118),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3232⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z5119 u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u93 Z1614 93),(R Z6789 u118 118),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2521 113),(R (R Z7643 u88 88) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3978 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z5593 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1959,Z7007,Z1959,Z1959⟩,⟨Z2823,(R Z7787 u118 118),Z2823,Z2823⟩⟩,⟨⟨Z330,(R Z4674 u112 112),Z330,Z330⟩,⟨(R u32 Z1221 32),Z6198,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2088,Z7405,Z2088,Z2088⟩,Z2996⟩,⟨⟨(R u43 Z531 43),(R Z4974 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u32 Z1414 32),(R Z6494 u92 92),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 Z2307 45),(R Z7525 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3272⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 (R u16 Z1644 16) 32),(R Z6835 u118 118),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨(R u49 Z2588 49),(R (R Z7663 u88 88) u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3651⟩⟩,⟨⟨⟨Z162,(R Z4126 u78 78),Z162,Z162⟩,⟨(R u22 Z1108 22),(R Z5797 u112 112),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1992 u118 118),Z7140,(R Z1992 u118 118),(R Z1992 u118 118)⟩,Z2844⟩,⟨⟨(R u16 Z355 16),(R Z4755 u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1309,Z6318,Z1309,Z1309⟩,⟨Z2179,(R Z7427 u88 88),Z2179,Z2179⟩,Z3063⟩,⟨⟨Z606,(R Z5059 u78 78),Z606,Z606⟩,⟨(R u93 Z1494 93),(R Z6564 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R Z7573 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3352⟩,⟨⟨Z959,(R (R Z5186 u78 78) u112 112),Z959,Z959⟩,⟨Z1778,Z6902,Z1778,Z1778⟩,⟨Z2648,(R Z7688 u92 92),Z2648,Z2648⟩,Z3708⟩⟩,⟨⟨⟨Z185,(R Z4186 u78 78),Z185,Z185⟩,⟨Z1159,(R Z5846 u112 112),Z1159,Z1159⟩,⟨Z2034,Z7225,Z2034,Z2034⟩,Z2872⟩,⟨⟨Z392,(R Z4844 u112 112),Z392,Z392⟩,⟨Z1326,(R Z6386 u118 118),Z1326,Z1326⟩,⟨(R u107 Z2226 107),(R Z7447 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3101 u92 92)⟩,⟨⟨Z724,(R Z5081 u78 78),Z724,Z724⟩,⟨(R u22 Z1536 22),(R Z6700 u118 118),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u49 Z2496 49),Z7603,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3500⟩,⟨⟨Z990,(R Z5298 u112 112),Z990,Z990⟩,⟨Z1837,Z6945,Z1837,Z1837⟩,⟨Z2674,(R Z7733 u92 92),Z2674,Z2674⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R Z5335 u112 112),Z995,Z995⟩,⟨Z1858,Z6964,Z1858,Z1858⟩,⟨Z2679,(R Z7739 u92 92),Z2679,Z2679⟩⟩,⟨⟨Z192,(R Z4233 u112 112),Z192,Z192⟩,⟨Z1173,Z5859,Z1173,Z1173⟩,⟨Z2047,(R Z7233 u88 88),Z2047,Z2047⟩,(R (R Z2890 u88 88) u118 118)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4878 u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1339,Z6414,Z1339,Z1339⟩,⟨(R u107 Z2232 107),(R Z7452 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z773 u80 80),(R Z5087 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 Z1579 32),(R Z6727 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2509 113),(R Z7623 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1015,(R Z5554 u112 112),Z1015,Z1015⟩,⟨Z1889,(R Z6988 u118 118),Z1889,Z1889⟩,⟨Z2807,Z7771,Z2807,Z2807⟩⟩,⟨⟨Z286,Z4512,Z286,Z286⟩,⟨(R u32 Z1206 32),Z6070,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2067,Z7263,Z2067,Z2067⟩,(R u126 Z2978 126)⟩,⟨⟨Z499,(R (R Z4916 u78 78) u112 112),Z499,Z499⟩,⟨Z1383,(R Z6466 u88 88),Z1383,Z1383⟩,⟨(R u43 Z2250 43),(R Z7485 u118 118),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3242⟩,⟨⟨(R u16 Z790 16),(R Z5124 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1623 u96 96),(R Z6806 u88 88),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2529 49),(R (R Z7649 u88 88) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4052 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1097 22),(R Z5643 u112 112),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1967,(R Z7033 u118 118),Z1967,Z1967⟩,⟨Z2831,(R Z7828 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z335,(R Z4700 u112 112),Z335,Z335⟩,⟨(R Z1280 u29 29),Z6296,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R Z2101 u112 112),Z7414,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 Z551 107),(R Z4997 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1421,Z6526,Z1421,Z1421⟩,⟨(R u109 Z2313 109),Z7532,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u32 Z3283 32)⟩,⟨⟨(R u22 Z894 22),(R (R Z5167 u78 78) u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6849,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7674 u88 88) u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3672⟩⟩,⟨⟨⟨Z172,(R Z4144 u78 78),Z172,Z172⟩,⟨(R u22 Z1113 22),(R Z5818 u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2003,(R Z7192 u92 92),Z2003,Z2003⟩,Z2851⟩,⟨⟨(R u16 Z364 16),(R Z4762 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1315,(R Z6336 u118 118),Z1315,Z1315⟩,⟨Z2202,(R Z7433 u88 88),Z2202,Z2202⟩,Z3076⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5066 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1503 93),(R Z6586 u118 118),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2360 109),(R Z7584 u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3451⟩,⟨⟨Z970,(R Z5203 u112 112),Z970,Z970⟩,⟨Z1784,Z6908,Z1784,Z1784⟩,⟨Z2663,(R Z7696 u92 92),Z2663,Z2663⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z5349,Z999,Z999⟩,⟨Z1873,Z6970,Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R Z7747 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4296 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1188,Z5870,Z1188,Z1188⟩,⟨Z2051,(R Z7237 u88 88),Z2051,Z2051⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z420 1),(R Z4894 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1350,(R Z6434 u118 118),Z1350,Z1350⟩,⟨(R u107 Z2236 107),Z7456,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u16 Z778 16),(R Z5109 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1589,Z6755,Z1589,Z1589⟩,⟨(R u113 Z2513 113),(R (R Z7633 u88 88) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,(R Z5572 u112 112),Z1031,Z1031⟩,⟨(R u109 Z1924 109),(R (R Z6997 u92 92) u118 118),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2816,(R Z7778 u118 118),Z2816,Z2816⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4604 u112 112),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u32 (R u22 Z1212 22) 32),Z6118,(R u32 (R u22 Z1212 22) 32),(R u32 (R u22 Z1212 22) 32)⟩,⟨Z2076,Z7284,Z2076,Z2076⟩,(R u126 Z2985 126)⟩,⟨⟨(R Z507 u78 78),(R Z4932 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1404,(R (R Z6480 u88 88) u118 118),Z1404,Z1404⟩,⟨(R u107 Z2272 107),(R Z7503 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R Z5134 u78 78),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u32 (R u16 Z1631 16) 32),(R Z6814 u118 118),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u113 Z2551 113),(R Z7653 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4092,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1101 22),(R Z5693 u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1976,Z7098,Z1976,Z1976⟩,⟨Z2836,(R Z7839 u118 118),Z2836,Z2836⟩⟩,⟨⟨Z343,Z4728,Z343,Z343⟩,⟨(R u93 Z1287 93),(R Z6304 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7419 u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z558 107),(R Z5037 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u32 Z1426 32),(R Z6534 u92 92),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u109 Z2319 109),Z7545,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3295⟩,⟨⟨(R Z930 u86 86),(R Z5174 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1742,Z6853,Z1742,Z1742⟩,⟨(R u113 Z2616 113),(R Z7679 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3680⟩⟩,⟨⟨⟨Z176,(R (R Z4169 u78 78) u112 112),Z176,Z176⟩,⟨Z1148,(R Z5829 u112 112),Z1148,Z1148⟩,⟨Z2018,Z7200,Z2018,Z2018⟩,Z2856⟩,⟨⟨Z369,(R Z4767 u78 78),Z369,Z369⟩,⟨Z1319,Z6346,Z1319,Z1319⟩,⟨Z2206,Z7438,Z2206,Z2206⟩,Z3080⟩,⟨⟨(R u109 Z659 109),(R Z5070 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R u93 Z1516 93) u125 125),(R Z6616 u118 118),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7593 u92 92) u118 118),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3460⟩,⟨⟨Z982,Z5255,Z982,Z982⟩,⟨Z1807,(R Z6934 u88 88),Z1807,Z1807⟩,⟨Z2667,Z7721,Z2667,Z2667⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,Z5399,Z1003,Z1003⟩,⟨Z1877,(R Z6974 u88 88),Z1877,Z1877⟩,⟨(R u22 Z2747 22),(R Z7760 u92 92),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨(R u65 Z237 65),Z4392,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1195 u88 88),Z6010,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2057,Z7246,Z2057,Z2057⟩,Z2949⟩,⟨⟨(R u65 Z446 65),(R Z4905 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1355 u92 92),Z6444,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2240 107),(R Z7464 u118 118),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R (R Z3208 u118 118) u125 125) 126)⟩,⟨⟨(R u16 Z782 16),(R Z5114 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1611 93),(R Z6783 u92 92),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2517 113),(R Z7640 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5578 u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1939,Z7003,Z1939,Z1939⟩,⟨Z2820,(R Z7783 u118 118),Z2820,Z2820⟩⟩,⟨⟨Z320,Z4648,Z320,Z320⟩,⟨(R u22 Z1217 22),Z6174,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2082,(R Z7399 u88 88),Z2082,Z2082⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z511 u78 78),(R Z4947 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1410 u92 92),(R Z6488 u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2299 45),(R Z7512 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3269⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5158 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z6823 u88 88),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u113 Z2558 113),(R Z7657 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3637⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,⟨(R u22 Z1105 22),Z5789,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1987,(R Z7136 u92 92),Z1987,Z1987⟩,⟨Z2840,(R Z7850 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z349,(R Z4751 u78 78),Z349,Z349⟩,⟨Z1304,(R Z6312 u92 92),Z1304,Z1304⟩,⟨Z2176,(R (R Z7424 u88 88) u92 92),Z2176,Z2176⟩,(R u107 Z3045 107)⟩,⟨⟨Z579,(R Z5048 u112 112),Z579,Z579⟩,⟨(R u32 Z1432 32),(R (R Z6554 u92 92) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u109 Z2326 109),(R Z7570 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328⟩,⟨⟨(R Z934 u86 86),(R Z5182 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1768,(R Z6865 u118 118),Z1768,Z1768⟩,⟨Z2645,(R (R Z7684 u88 88) u118 118),Z2645,Z2645⟩,Z3688⟩⟩,⟨⟨⟨Z181,(R Z4174 u78 78),Z181,Z181⟩,⟨Z1154,Z5842,Z1154,Z1154⟩,⟨Z2025,(R Z7217 u92 92),Z2025,Z2025⟩,Z2865⟩,⟨⟨Z380,Z4795,Z380,Z380⟩,⟨Z1323,(R Z6354 u88 88),Z1323,Z1323⟩,⟨(R u43 Z2222 43),(R Z7444 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3092⟩,⟨⟨(R u16 Z682 16),(R Z5076 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u32 (R u22 Z1530 22) 32),(R Z6690 u118 118),(R u32 (R u22 Z1530 22) 32),(R u32 (R u22 Z1530 22) 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7599,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3489⟩,⟨⟨Z986,(R Z5287 u112 112),Z986,Z986⟩,⟨(R u107 Z1828 107),Z6940,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2671,(R Z7728 u118 118),Z2671,Z2671⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1007,(R Z5411 u112 112),Z1007,Z1007⟩,⟨Z1885,(R (R Z6978 u88 88) u118 118),Z1885,Z1885⟩,⟨Z2795,(R (R Z7765 u92 92) u118 118),Z2795,Z2795⟩⟩,⟨⟨(R u22 Z261 22),Z4420,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1199 u88 88),(R Z6054 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2063,(R (R Z7253 u92 92) u118 118),Z2063,Z2063⟩,(R Z2971 u62 62)⟩,⟨⟨Z478,(R Z4912 u78 78),Z478,Z478⟩,⟨Z1360,(R (R Z6456 u88 88) u92 92),Z1360,Z1360⟩,⟨(R u43 Z2245 43),Z7477,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3234⟩,⟨⟨(R u16 Z786 16),(R Z5120 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1615,(R Z6794 u88 88),Z1615,Z1615⟩,⟨Z2522,(R (R Z7644 u88 88) u92 92),Z2522,Z2522⟩,Z3577⟩⟩,⟨⟨⟨Z87,(R Z3980 u78 78),Z87,Z87⟩,⟨(R u93 Z1083 93),Z5595,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1962,Z7008,Z1962,Z1962⟩,⟨Z2827,Z7788,Z2827,Z2827⟩⟩,⟨⟨Z331,(R Z4676 u112 112),Z331,Z331⟩,⟨Z1254,(R Z6218 u118 118),Z1254,Z1254⟩,⟨Z2091,Z7406,Z2091,Z2091⟩,Z2999⟩,⟨⟨(R u107 Z542 107),Z4979,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1417,(R Z6496 u92 92),Z1417,Z1417⟩,⟨(R u45 Z2308 45),(R Z7526 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u32 Z3273 32)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5162 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 (R u16 Z1645 16) 32),(R Z6839 u92 92),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u49 Z2591 49),(R Z7666 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3652⟩⟩,⟨⟨⟨Z164,(R Z4134 u78 78),Z164,Z164⟩,⟨(R u22 Z1109 22),Z5798,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z1993 u118 118),Z7142,(R Z1993 u118 118),(R Z1993 u118 118)⟩,Z2846⟩,⟨⟨(R u16 Z358 16),(R Z4756 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1310,Z6320,Z1310,Z1310⟩,⟨Z2180,(R Z7428 u88 88),Z2180,Z2180⟩,Z3067⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5060 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1495 93),(R Z6566 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R (R Z7574 u88 88) u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3355⟩,⟨⟨Z960,(R Z5187 u78 78),Z960,Z960⟩,⟨Z1779,Z6904,Z1779,Z1779⟩,⟨Z2651,(R Z7689 u92 92),Z2651,Z2651⟩,Z3710⟩⟩,⟨⟨⟨Z186,(R Z4188 u78 78),Z186,Z186⟩,⟨Z1160,Z5849,Z1160,Z1160⟩,⟨Z2038,Z7226,Z2038,Z2038⟩,Z2874⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4846,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1327,(R Z6402 u88 88),Z1327,Z1327⟩,⟨(R u107 Z2227 107),(R Z7448 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3102 u92 92)⟩,⟨⟨Z750,(R Z5082 u78 78),Z750,Z750⟩,⟨(R u126 (R u93 Z1552 93) 126),Z6708,(R u126 (R u93 Z1552 93) 126),(R u126 (R u93 Z1552 93) 126)⟩,⟨(R u49 Z2505 49),Z7604,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩,⟨⟨Z991,(R Z5303 u112 112),Z991,Z991⟩,⟨Z1849,(R Z6959 u88 88),Z1849,Z1849⟩,⟨Z2675,(R Z7734 u92 92),Z2675,Z2675⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24247 ok24247)
