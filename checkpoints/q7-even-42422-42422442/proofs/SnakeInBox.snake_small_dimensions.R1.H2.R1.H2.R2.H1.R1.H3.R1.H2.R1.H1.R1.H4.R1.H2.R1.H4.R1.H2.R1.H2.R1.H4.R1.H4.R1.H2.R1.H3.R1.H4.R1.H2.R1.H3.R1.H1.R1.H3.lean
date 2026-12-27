import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s24131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 128104447402121) (lf 86864908615710) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 1004392885984198664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 8707718976887310499876) (lf 7449960491) (lf 7449960491))) (node (node (lf 92919001391241) (lf 13086703660) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403384971431) (lf 9150404808059149271080) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523155985) (lf 1044951123838697520) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130791) (lf 9445669807928862441514) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 819734300642869264) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 954858784151830574) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385241) (lf 7674701293364533772296) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985967) (lf 9003074071839315427408) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 303139) (lf 6715371531134182948888) (lf 303139) (lf 303139)) (node (lf 34638576148527) (lf 109963377180726) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990887) (lf 936846584397053972) (lf 1990887) (lf 1990887)) (lf 3195187))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034107016) (lf 86865311334430) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 122609505796116) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726093) (lf 9003074047650059616292) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187979) (lf 136352529055808) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 11677319212) (lf 35737416622121) (lf 35737416622121)) (node (lf 8265082710607389065360) (lf 1098994319904112696) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 113643749955258445950812216) (lf 8707718983484380266544) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 954842291477315600) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1116992771199516724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711884953) (lf 7010501416418004992014) (lf 16711884953) (lf 16711884953)) (lf 17249067233)) (node (node (lf 11275640964) (lf 83566776451096) (lf 11275640964) (lf 11275640964)) (node (lf 139650796011694) (lf 1144026463994478650) (lf 139650796011694) (lf 139650796011694)) (node (lf 6778560549) (lf 1062977062656868372) (lf 6778560549) (lf 6778560549)) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 1116979577060016158) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 1004417077119418404) (lf 130306155323595) (lf 130306155323595)) (node (lf 1990771) (lf 9003074048749571244070) (lf 1990771) (lf 1990771))) (node (node (lf 87420906365063) (lf 5829855753602429288464) (lf 87420906365063) (lf 87420906365063)) (node (lf 32439284441139) (lf 475180) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974708232082422267924) (lf 1062924286098046984) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445854497302812360920) (lf 8560145031993947045938) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3825410069) (lf 900799095143661584) (lf 3825410069) (lf 3825410069)) (node (lf 35737953443865) (lf 1117002666804314164) (lf 35737953443865) (lf 35737953443865)) (node (lf 137453853360330) (lf 8707691943194918322190) (lf 137453853360330) (lf 137453853360330)) (lf 3162383)) (node (node (lf 100617059360903) (lf 10201022488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 13825065024) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 6789167521225479897124) (lf 7449927719) (lf 7449927719)) (lf 3457353))) (node (node (node (lf 40133852274697) (lf 1008913529116033048) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637770711055) (lf 123155906297886) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967755) (lf 1004399485335765034) (lf 131405666967755) (lf 131405666967755)) (node (lf 112434528969722038816768052) (lf 8707691958588081111082) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1187857) (lf 711647909854298128) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 15033172012) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 8560036922513145774088) (lf 2023641) (lf 2023641)) (node (lf 17249034477) (lf 9445669815625443835960) (lf 17249034477) (lf 17249034477))) (node (node (lf 86441664369572064459407374) (lf 9371954874934276915216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576050203) (lf 1144030862041055284) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958062288) (lf 828755793682972692) (lf 123709958062288) (lf 123709958062288)) (lf 3211559)) (node (node (lf 31339370061861) (lf 112160387203096) (lf 31339370061861) (lf 31339370061861)) (node (lf 6912811079) (lf 139651399532616) (lf 6912811079) (lf 6912811079)) (node (lf 13282128667113555558440) (lf 9445525689442251440164) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359067)))) (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 918821190502809630) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 1004417075240370184) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 8560172045895129923620) (lf 15906726091) (lf 15906726091))) (node (node (lf 6198790635083801870468) (lf 123158389325876) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015105872015) (lf 1116985074618204200) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395977) (lf 1099000916437008432) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 9445831937515448074282) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 1143993478645383184) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 112161863598126) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 8707800026287440527368) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106334) (lf 9445831973799331790956) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 83566373732376) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 9150593966940080570422) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 855785088431357972) (lf 1990851) (lf 1990851)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 1116979577059967006) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560262142083443753096) (lf 140751649374228) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438094895) (lf 9002776811174164250662) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1679493) (lf 927853686511222860) (lf 1679493) (lf 1679493)) (node (lf 35737416605713) (lf 113254932578348) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229187940496) (lf 1099000918584492112) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775554793) (lf 9002893910262034235440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691175943) (lf 1143993478645448720) (lf 3691175943) (lf 3691175943)) (node (lf 31339772813337) (lf 123151745237044) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 9002749776382260445198) (lf 761931) (lf 761931)) (lf 3187075)) (node (node (lf 15302172804) (lf 954846689523826712) (lf 15302172804) (lf 15302172804)) (node (lf 4362592313) (lf 1144037459110920250) (lf 4362592313) (lf 4362592313)) (node (lf 15638241445) (lf 1153051255569743892) (lf 15638241445) (lf 15638241445)) (lf 3408193))) (node (node (node (lf 2617368583) (lf 107212047810576) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994347) (lf 1008893184392560670) (lf 34637904994347) (lf 34637904994347)) (node (lf 15906480331) (lf 1062939679261450276) (lf 15906480331) (lf 15906480331)) (node (lf 16846315699) (lf 7010555475006696325162) (lf 16846315699) (lf 16846315699))) (node (node (lf 113811198713999) (lf 6715299469142098378768) (lf 113811198713999) (lf 113811198713999)) (node (lf 92487031301390908245950482) (lf 1008916274136809516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154714497220) (lf 6272631650169745866760) (lf 134154714497220) (lf 134154714497220)) (node (lf 9445854497302006923448) (lf 8707800049377184710706) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 101715094462601) (lf 9664200720) (lf 101715094462601) (lf 101715094462601)) (node (lf 94298575369917379513745432) (lf 1008918473160097844) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 794719) (lf 792723697592205332) (lf 794719) (lf 794719)) (lf 3375385)) (node (node (lf 1035927981128999046) (lf 1008889885857677336) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 55531042086981) (lf 1144030862041055296) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 8560054952304818077732) (lf 16577798375) (lf 16577798375)) (lf 3457357))) (node (node (node (lf 79791760605864921497911300) (lf 107212987269150) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318524510375) (lf 92362466754600) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 1004407181917274154) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662549) (lf 7674701312056231444522) (lf 16443662549) (lf 16443662549))) (node (node (lf 5435957263) (lf 7600770206279531741200) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864341) (lf 17046683692) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728663) (lf 9002776794681489833992) (lf 1728663) (lf 1728663)) (node (lf 17248985325) (lf 9445831945212029468728) (lf 17248985325) (lf 17248985325))) (node (node (lf 999903581552427150) (lf 711652306961285144) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11585104751532957909018) (lf 16643981364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843877) (lf 1062942977795899412) (lf 843877) (lf 843877)) (lf 3326247)) (node (node (lf 57728185999397) (lf 9371900836136794882072) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 136353133035596) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 8707664933691781955620) (lf 136904835915945) (lf 136904835915945)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521225897) (lf 1144001175226777630) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455598217) (lf 1004407180038225934) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 8560226089090658467876) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454317793767399556) (lf 13087719478) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7010555477762724118670) (lf 116559507521576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858317001) (lf 950363986925699122) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 8781451916583824146480) (lf 2039929) (lf 2039929))) (node (node (lf 115460667523219) (lf 7379481334988652527632) (lf 115460667523219) (lf 115460667523219)) (node (lf 105015642841255) (lf 9150593962542034059310) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 8707908112678497615880) (lf 14564368585) (lf 14564368585)) (lf 9408965512754617893054)) (node (node (lf 55528894308389) (lf 1008889885857513496) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216607263) (lf 116553870213178) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852597349) (lf 1153022668266995732) (lf 7852597349) (lf 7852597349)) (lf 3522871))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 100066161770526) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167996939) (lf 950356289404665892) (lf 5167996939) (lf 5167996939)) (node (lf 140203773452495) (lf 8707655927592038826022) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789811215) (lf 13826023502) (lf 43432789811215) (lf 43432789811215)) (node (lf 11215908654132681342992) (lf 136347495333932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 1153055659186454644) (lf 1728707) (lf 1728707)) (node (lf 141303956283625) (lf 9003074054247129382960) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282175639) (lf 100065222246416) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023607) (lf 123151745286196) (lf 66524816023607) (lf 66524816023607)) (node (lf 614427) (lf 7674611224670521081870) (lf 614427) (lf 614427)) (lf 3318163)) (node (node (lf 88858040197222780681601030) (lf 819738699360550936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8657575999) (lf 1008916274136809536) (lf 8657575999) (lf 8657575999)) (node (lf 16443547845) (lf 7010510435711887654948) (lf 16443547845) (lf 16443547845)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 9664225296) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 8265042151815214858270) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697860) (lf 1153037514090479652) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66528306159669) (lf 9445525692740786323498) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 113810124955783) (lf 7526956208386795044880) (lf 113810124955783) (lf 113810124955783)) (node (lf 16241836211) (lf 954875276826345516) (lf 16241836211) (lf 16241836211)) (node (lf 729111) (lf 7010501413119470108680) (lf 729111) (lf 729111)) (node (lf 8255332411) (lf 9445795913116475555890) (lf 8255332411) (lf 8255332411))) (node (node (lf 118759605084310) (lf 9150485859658302554128) (lf 118759605084310) (lf 118759605084310)) (node (lf 136901614297241) (lf 954876376337989684) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 936838887815544852) (lf 1843423) (lf 1843423)) (lf 3244321)) (node (node (lf 31338833174565) (lf 7527172385566955733016) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 16643981376) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 6567833613938326896676) (lf 16040911015) (lf 16040911015)) (lf 3457359))) (node (node (node (lf 84122371432583) (lf 900827138461597726) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015240155303) (lf 92363272126504) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125297862) (lf 1062965521945559082) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117027414004498644) (lf 7674728333653995716650) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5436219409) (lf 9150296708473952649232) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930803) (lf 954858784151732270) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 8560081958509419560968) (lf 2023623) (lf 2023623)) (node (lf 140754267570412) (lf 9003056047545201262654) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 4362330129) (lf 711652308303462424) (lf 4362330129) (lf 4362330129)) (node (lf 35738356244511) (lf 1008906378532044854) (lf 35738356244511) (lf 35738356244511)) (node (lf 942183) (lf 801737494051029012) (lf 942183) (lf 942183)) (lf 3260715)) (node (node (lf 97318121824421) (lf 139648178307096) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 139651802185806) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425576) (lf 7674674287159932289060) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3195253) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 8264925058224903012382) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668971721) (lf 116010288283668) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 9445669804630327558180) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 123158389325888) (lf 1663115) (lf 1663115)) (node (lf 8781505959233624260750) (lf 95661001654316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573265) (lf 1153037515030003762) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528306077753) (lf 8707691961886615994416) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801155093) (lf 79169132593168) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 100059853537332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 765690004797292558) (lf 16711950553) (lf 16711950553)) (lf 70927023611969)) (node (node (lf 88255274414894044227608610) (lf 783709901536215064) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140200551833775) (lf 1008916274136809530) (lf 140200551833775) (lf 140200551833775)) (node (lf 7315693637) (lf 1062957271447273492) (lf 7315693637) (lf 7315693637)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 128654538793098) (lf 918821190502924318) (lf 128654538793098) (lf 128654538793098)) (node (lf 1679437) (lf 950360687451242532) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 8560118003799113007142) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 81604190059559036492267526) (lf 15033983072) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879694504) (lf 1144014369366392876) (lf 11879694504) (lf 11879694504)) (node (lf 64327135043605) (lf 738665108095533064) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956185305) (lf 7674674294856513683506) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12282224791) (lf 918813493921529872) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023605) (lf 918844280247222324) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056415) (lf 9445498655749859262478) (lf 2056415) (lf 2056415)) (lf 3178761)) (node (node (lf 88859811120685952352403462) (lf 83567179153432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806492703664705568816) (lf 1008918473160097856) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1892455) (lf 9002758795676143108132) (lf 1892455) (lf 1892455)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 107212584615960) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 8265069173412979130398) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 950356289538883622) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528305913909) (lf 9002812842170206535722) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600842263877932630150) (lf 9371630615761105649680) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579237) (lf 1144026463994478636) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038938879508502) (lf 9002749773083725561864) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056427) (lf 8707746009480191049784) (lf 2056427) (lf 2056427))) (node (node (lf 3959676955) (lf 8265096187314162008080) (lf 3959676955) (lf 3959676955)) (node (lf 136351858475160) (lf 1144027563506122804) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843297) (lf 765703198936973332) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 26940786663433) (lf 9150485864056349065240) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 8265096218100487585864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 7674638258362913259556) (lf 1908841) (lf 1908841)) (lf 3539285))) (node (node (node (lf 110512261111943) (lf 13087522846) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458762415) (lf 11274715176) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092016033906830) (lf 1153037514493132842) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800631) (lf 8560226092389193351210) (lf 8523800631) (lf 8523800631))) (node (node (lf 97316511015049) (lf 7379454313390888255504) (lf 97316511015049) (lf 97316511015049)) (node (lf 93694038668630720082395158) (lf 819750793988456494) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 8707664918298619166728) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 8707800059272789360708) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6509764625) (lf 8264852997332330070040) (lf 6509764625) (lf 6509764625)) (node (lf 69823350956087) (lf 1008906378532094006) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 1098975073886666772) (lf 1925349) (lf 1925349)) (lf 3178801)) (node (node (lf 97318121824393) (lf 8264898036627138740254) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 136354475212896) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020815994978472) (lf 9445561718239270469668) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 101716705222821) (lf 819741997224263710) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135164195684672269221896) (lf 950352988990685192) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 109412288176133265261412394) (lf 9002866882067200196644) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 110511187435657) (lf 1597484) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105904783) (lf 92363272175656) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412361) (lf 1044957720908464176) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 9003056036550084984874) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027202705) (lf 79168729874448) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 1008901980485582894) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 8707718961494147710984) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953151) (lf 9003074085033454960744) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 319523) (lf 756688304577249304) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 112162400469046) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892547) (lf 1062947375842476052) (lf 1892547) (lf 1892547)) (lf 3227955))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 86865713987614) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 129756532932628) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676941) (lf 9445795905419894161444) (lf 15906676941) (lf 15906676941))) (node (node (lf 1679499) (lf 918844288233209928) (lf 1679499) (lf 1679499)) (node (lf 35737416622097) (lf 3892740140) (lf 35737416622097) (lf 35737416622097)) (node (lf 941365585509941392) (lf 1099000916973879352) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 113643491687329514818043960) (lf 9445588746434104508464) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2080579607) (lf 1008885487811067920) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 4295442484) (lf 1515577) (lf 1515577)) (node (lf 9150593986187708924056) (lf 7674584203072756809742) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 17249018081)) (node (node (lf 15302197413) (lf 83567179104280) (lf 15302197413) (lf 15302197413)) (node (lf 139650796011678) (lf 14227767354) (lf 139650796011678) (lf 139650796011678)) (node (lf 15906709733) (lf 1153049056546455572) (lf 15906709733) (lf 15906709733)) (lf 3162431))) (node (node (node (lf 1105927) (lf 3244417) (lf 1105927) (lf 1105927)) (node (lf 1351139265060642852) (lf 1144001175226892318) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 14027432139) (lf 1044957720103157796) (lf 14027432139) (lf 14027432139)) (node (lf 7852679219) (lf 9445831935316424818726) (lf 7852679219) (lf 7852679219))) (node (node (lf 113809185431687) (lf 684626311150501904) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439284424723) (lf 524332) (lf 32439284424723) (lf 32439284424723)) (node (lf 1098997070630109380) (lf 1098953083653881864) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812360888) (lf 9002866889763781591090) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759285257) (lf 918813493921579024) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023593) (lf 1144024264971190324) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321749) (lf 8707800029585975410702) (lf 6510321749) (lf 6510321749)) (lf 3293455)) (node (node (lf 819750800968704134) (lf 900803493190172696) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1663171) (lf 1008922871206674496) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 7010528450110397169700) (lf 7986798631) (lf 7986798631)) (lf 3375437))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (node (lf 61027123585063) (lf 9150593953745941037086) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858300559) (lf 950357389318963242) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724904574675183108148) (lf 8781478934883053535274) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1140973577) (lf 711647910256951312) (lf 1140973577) (lf 1140973577)) (node (lf 64324987412501) (lf 1117015860944044076) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 9445480638052814864392) (lf 1777815) (lf 1777815)) (node (lf 2105595) (lf 8707908139066776682552) (lf 2105595) (lf 2105595))) (node (node (lf 122056462221454) (lf 136349106503696) (lf 122056462221454) (lf 122056462221454)) (node (lf 67624193450027) (lf 15033172020) (lf 67624193450027) (lf 67624193450027)) (node (lf 140752589668568) (lf 855777391849848852) (lf 140752589668568) (lf 140752589668568)) (lf 3227943)) (node (node (lf 26940786647049) (lf 9371864807339775852568) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899528711) (lf 113263388508236) (lf 4899528711) (lf 4899528711)) (node (lf 108807751456828358694338600) (lf 6789203550022498926628) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 128105521160357) (lf 927828389891768350) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 1044957718224109576) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 8707745998485074772004) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379382255801213173892) (lf 139651063988276) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131404458746023) (lf 1144006672785080360) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388905489) (lf 1153037514895786032) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783927) (lf 6789203556619568693296) (lf 17114783927) (lf 17114783927))) (node (node (lf 3422724115) (lf 6715398548333900709904) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091735) (lf 8265069182209072152622) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973286937) (lf 8781587002582412951560) (lf 5973286937) (lf 5973286937)) (lf 9445881521099733975230)) (node (node (lf 29140078370853) (lf 83566776385560) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705567) (lf 9371954895824997842998) (lf 69823216705567) (lf 69823216705567)) (node (lf 1089999768121016514) (lf 936849882931986452) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3408183))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 819741997492781086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 140752454680596) (lf 1663051) (lf 1663051)) (node (lf 13503584176538450182190) (lf 6567833615037838524454) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112159850840196) (lf 954875284275494988) (lf 112159850840196) (lf 112159850840196)) (node (lf 35737416572945) (lf 116553870114860) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728595) (lf 1099008065611399276) (lf 1728595) (lf 1728595)) (node (lf 141303956300009) (lf 9002947953457562779696) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10268893331) (lf 819734300911386640) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136309) (lf 475188) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 9445471634152094990350) (lf 1007709) (lf 1007709)) (lf 3219847)) (node (node (lf 1368103) (lf 1008889885857579032) (lf 1368103) (lf 1368103)) (node (lf 70922862583865) (lf 16643981370) (lf 70922862583865) (lf 70922862583865)) (node (lf 16443613413) (lf 1153055653616320532) (lf 16443613413) (lf 16443613413)) (lf 3440961))) (node (node (node (lf 2617434119) (lf 107212047908880) (lf 2617434119) (lf 2617434119)) (node (lf 26941189349391) (lf 10603724830) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432133) (lf 1062972118612672548) (lf 14027432133) (lf 14027432133)) (node (lf 9224480056519836713138) (lf 7674638261661448142890) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96217938911371) (lf 684626312090026000) (lf 96217938911371) (lf 96217938911371)) (node (lf 92487031319405306755432466) (lf 13422362668) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778329) (lf 6493992579054663139336) (lf 778329) (lf 778329)) (node (lf 9445854496202495295672) (lf 9002947954557074407474) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119309428007049) (lf 1116971880478670864) (lf 119309428007049) (lf 119309428007049)) (node (lf 94300641436780481776877608) (lf 13690830900) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 778319) (lf 801730896981164052) (lf 778319) (lf 778319)) (lf 3408153)) (node (node (lf 1035927981531652230) (lf 10201071640) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 97926681079912863791333380) (lf 15033172032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 8707628904894762926116) (lf 15638257863) (lf 15638257863)) (lf 3359055))) (node (node (node (lf 79791760605869319544422404) (lf 107212987334686) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015240155307) (lf 11274649640) (lf 105015240155307) (lf 105015240155307)) (node (lf 113813078204559) (lf 950367284923760682) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 8707718980185845383210) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288473609) (lf 7822131135164449013776) (lf 3288473609) (lf 3288473609)) (node (lf 64324987297813) (lf 1144050653250650156) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 9445498652451324379144) (lf 1827015) (lf 1827015)) (node (lf 2105589) (lf 8707746012778725933118) (lf 2105589) (lf 2105589))) (node (node (lf 2080579601) (lf 711652307498156056) (lf 2080579601) (lf 2080579601)) (node (lf 1564735) (lf 17046683700) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1071950177184858132) (lf 876645) (lf 876645)) (lf 3162411)) (node (node (lf 57727112224777) (lf 123155503644696) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 139651667968076) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899561) (lf 9002812838871671652388) (lf 136904835899561) (lf 136904835899561)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 128104984289417) (lf 6715398556030482104350) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906181) (lf 116009482878996) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 8707800041680603316260) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 13086752826) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651750) (lf 123156577386536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 1062965522482430002) (lf 123709085573325) (lf 123709085573325)) (node (lf 70926621139049) (lf 9002812845468741419056) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 46730922074131) (lf 95667175669776) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642841239) (lf 9371954891426951331886) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 9003074032256896827400) (lf 16711885013) (lf 16711885013)) (lf 2105473)) (node (node (lf 29140078338053) (lf 10200907800) (lf 29140078338053) (lf 29140078338053)) (node (lf 96111964126363120197550110) (lf 123151745286202) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7047258181) (lf 1044939574134423572) (lf 7047258181) (lf 7047258181)) (lf 3178809))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 11678343306) (lf 9371765731446508404766) (lf 11678343306) (lf 11678343306)) (node (lf 13893214411) (lf 1004399484933111844) (lf 13893214411) (lf 13893214411)) (node (lf 140203773452463) (lf 9002803832771928522790) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43433863553039) (lf 14228676692) (lf 43433863553039) (lf 43433863553039)) (node (lf 11215908654132681310224) (lf 100059450884140) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1990867) (lf 1153055659991761012) (lf 1990867) (lf 1990867)) (node (lf 136905641238745) (lf 9445795912016963928112) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671546515) (lf 9150404794865009737744) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136281) (lf 524340) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007643) (lf 8560054940210190172174) (lf 1007643) (lf 1007643)) (lf 3326211)) (node (node (lf 88859811120685952419553314) (lf 8264961083723387158552) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362543153) (lf 13422362688) (lf 4362543153) (lf 4362543153)) (node (lf 16443547813) (lf 7674593222366639472676) (lf 16443547813) (lf 16443547813)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 109961766567966) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 1153044111160246308) (lf 1695823) (lf 1695823)) (node (lf 64329148440629) (lf 6789203553321033809962) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 113811198828687) (lf 8264825971336519286800) (lf 113811198828687) (lf 113811198828687)) (node (lf 133053122240658) (lf 1008918473160097836) (lf 133053122240658) (lf 133053122240658)) (node (lf 974919) (lf 7674584199774221926408) (lf 974919) (lf 974919)) (node (lf 8255266875) (lf 9445831941913494585394) (lf 8255266875) (lf 8255266875))) (node (node (lf 972878684850667656) (lf 112159850332176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 136901614182553) (lf 1008919572671742004) (lf 136901614182553) (lf 136901614182553)) (node (lf 1827023) (lf 1062939679260966932) (lf 1827023) (lf 1827023)) (lf 3178789)) (node (node (lf 22542605918217) (lf 7600959361861928157208) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 17046683712) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 6789194542823244169252) (lf 16577781927) (lf 16577781927)) (lf 3375445))) (node (node (node (lf 92918464454791) (lf 918841536971112478) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318524477583) (lf 900812289283096616) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 1062972119015325738) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 8560172049193664806954) (lf 2023543) (lf 2023543))) (node (node (lf 9731956873) (lf 9371657637358869921808) (lf 9731956873) (lf 9731956873)) (node (lf 31339772796967) (lf 1008901980485484590) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 8707655911099364409352) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 9003074061943710777406) (lf 2089087) (lf 2089087))) (node (node (lf 6509813777) (lf 7379409281792660979736) (lf 6509813777) (lf 6509813777)) (node (lf 69823350956091) (lf 12214288438) (lf 69823350956091) (lf 69823350956091)) (node (lf 942187) (lf 828759092217905172) (lf 942187) (lf 942187)) (lf 3375405)) (node (node (lf 101716168335525) (lf 756691602306826270) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 123159530176596) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 8560118002699601379364) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 8560081976655523119240) (lf 95668115193886) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 122607358050324) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639370194860933164) (lf 8707908128071660404772) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11476787339) (lf 524323) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 819750793317302316) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1153044112099770418) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926621024313) (lf 8781478938181588418608) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 46732801122309) (lf 900799095143563280) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925142) (lf 918834384642424884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 1062927584632930318) (lf 15101272217) (lf 15101272217)) (lf 70926620958785)) (node (node (lf 88255274378863047984037892) (lf 7379481339386699038744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551833759) (lf 13422362682) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693605) (lf 1062963868517138452) (lf 7315693605) (lf 7315693605)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 954849988058759198) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 1004403882979688484) (lf 59928820162629) (lf 59928820162629)) (node (lf 1076488969238724782) (lf 8707691956389057855526) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370651179753903570950) (lf 1117015865977405536) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879694480) (lf 112155286781996) (lf 11879694480) (lf 11879694480)) (node (lf 102762974726248130400632900) (lf 765686706262409224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956185273) (lf 8707691962986127622194) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159239) (lf 1008885487811117072) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 927851479636181044) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 9002803819577788989454) (lf 1728715) (lf 1728715)) (lf 3211529)) (node (node (lf 100617059377319) (lf 900803493190123544) (lf 100617059377319) (lf 100617059377319)) (node (lf 1597507) (lf 13690830912) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 9445480653445977653284) (lf 7449944167) (lf 7449944167)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 878297595049787416) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 113260301500446) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 1004407181648838694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 64328208916533) (lf 9445534699940041080874) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 7600842271574581174410) (lf 6198817656675055681552) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 31339638579221) (lf 13825065004) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777875) (lf 9445471630853560107016) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 9445615772429915291704) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302559) (lf 116557896908816) (lf 1302559) (lf 1302559)) (node (lf 1116994424628641944) (lf 1008922871206674484) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8657838161) (lf 1062940778772611092) (lf 8657838161) (lf 8657838161)) (lf 3309861)) (node (node (lf 57727649128487) (lf 9371846792941266337816) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 116561655005256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 8560081973902582349860) (lf 66527500509225) (lf 66527500509225)) (lf 3359063))) (node (node (node (lf 84122371432581) (lf 1116999920575774750) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403519221903) (lf 1116985074618105896) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 1153044111562899498) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 8707800044979138199594) (lf 7986798647) (lf 7986798647))) (node (node (lf 114908697059465) (lf 92368640737296) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 95661807058990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 9002812823478508863496) (lf 6510288981) (lf 6510288981)) (node (lf 115457138711704186097745982) (lf 8707908145663846449220) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6510092313) (lf 86871619387416) (lf 6510092313) (lf 6510092313)) (node (lf 35738356146207) (lf 12214337590) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990885) (lf 1153018270220419092) (lf 1990885) (lf 1990885)) (lf 3211569)) (node (node (lf 128104984289447) (lf 92369580261406) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 139653010145376) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 7231979450987862016036) (lf 1925227) (lf 1925227)) (lf 3309923))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 97318121808009) (lf 86865311268894) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 1004399483054063624) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 9445588739837034741796) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261177481) (lf 139651063988268) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746027) (lf 1008898681950699560) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523123217) (lf 1062972119417978928) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783987) (lf 9003074050948594499626) (lf 17114783987) (lf 17114783987))) (node (node (lf 114910844559497) (lf 9664036880) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957911) (lf 11677466670) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 7674728314962298044424) (lf 8120967257) (lf 8120967257)) (node (lf 141304358887615) (lf 9445831971600308535400) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 352291) (lf 7527028270378879615000) (lf 352291) (lf 352291)) (node (lf 69823216705591) (lf 116560447045686) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990891) (lf 1098976173398310932) (lf 1990891) (lf 1990891)) (lf 3277107))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 1008893184392462366) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262138234951729288) (lf 129757338238996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307833233612) (lf 9445831934216913190948) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1187973) (lf 927851487487967304) (lf 1187973) (lf 1187973)) (node (lf 35737416605737) (lf 4295393324) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322190992) (lf 1062972120357503038) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 113643749955258445145505848) (lf 7674728336952530599984) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3691192343) (lf 9664102416) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558581) (lf 112155286782004) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 8560027918612425900046) (lf 778333) (lf 778333)) (lf 141304291852512)) (node (node (lf 125355601207428) (lf 900803493190074392) (lf 125355601207428) (lf 125355601207428)) (node (lf 139650795946142) (lf 15033172026) (lf 139650795946142) (lf 139650795946142)) (node (lf 16443580645) (lf 1071986461069115412) (lf 16443580645) (lf 16443580645)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 878285499884830736) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 918821190502973470) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 1062939679261351972) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 6567833617236861780010) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938927759) (lf 6420151563962208682000) (lf 96217938927759) (lf 96217938927759)) (node (lf 92484965266054652776169490) (lf 918844280247222316) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 118761551708356) (lf 1152996279987634184) (lf 118761551708356) (lf 118761551708356)) (node (lf 9445854497302812229816) (lf 9445588747533616136242) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3825410057) (lf 927820693310537744) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023577) (lf 927853678659469364) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321741) (lf 9003074035555431710734) (lf 6510321741) (lf 6510321741)) (lf 3277077)) (node (node (lf 1035927981531660455) (lf 918817891968090136) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1613893) (lf 14227767360) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 7231889378995314442276) (lf 6912794663) (lf 6912794663)) (lf 3391821))) (node (node (node (lf 79790579942186610048679940) (lf 1116999920173121560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026049777679) (lf 136350046027806) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 950360687853895722) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724918087123332661300) (lf 9002839863767970807850) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 44531361898505) (lf 7379409277394614468624) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 1144037459110920236) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728711) (lf 6789167505832317108232) (lf 1728711) (lf 1728711)) (node (lf 2056437) (lf 9003074058645175894072) (lf 2056437) (lf 2056437))) (node (node (lf 122058542669974) (lf 139647641436176) (lf 122058542669974) (lf 122058542669974)) (node (lf 11584834533905444192282) (lf 1117015860944044084) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140752589668560) (lf 936842186350477332) (lf 140752589668560) (lf 140752589668560)) (lf 3260711)) (node (node (lf 57727649128485) (lf 113259898847256) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893181639) (lf 116561923440716) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757367775272) (lf 7010564478907416199204) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3162479) (lf 548875) (lf 548875)) (node (lf 128104447385737) (lf 10603560990) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 950352989393338382) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 9002893903664964468772) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454313395251101828) (lf 954870335600754742) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384938639) (lf 8265060171711282511912) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 1153044111965552688) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781943) (lf 7674647272159237783600) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422740499) (lf 783705503892357136) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 116559910174766) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 9002947931467330224136) (lf 8120901657) (lf 8120901657)) (lf 9445881521099197104318)) (node (node (lf 24741763391493) (lf 918817891967926296) (lf 24741763391493) (lf 24741763391493)) (node (lf 34638307647519) (lf 136351656640566) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876069) (lf 1062950674377408532) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622626) (lf 819741997895434270) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5302231115) (lf 950352990869733412) (lf 5302231115) (lf 5302231115)) (node (lf 13503516619794991923246) (lf 6789194543922755797030) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1171471) (lf 1008918479804039244) (lf 1171471) (lf 1171471)) (node (lf 91880723694654925561987088) (lf 123151745187884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 696403) (lf 1099008066416705644) (lf 696403) (lf 696403)) (node (lf 141303956299961) (lf 8707908134668730171440) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10671562903) (lf 819734301314039824) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558569) (lf 113254932676660) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007699) (lf 6272640660667535507470) (lf 1007699) (lf 1007699)) (lf 3252619)) (node (node (lf 30239724216359) (lf 10200973336) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592305) (lf 17046683706) (lf 4362592305) (lf 4362592305)) (node (lf 15906676933) (lf 6494001601647080685604) (lf 15906676933) (lf 15906676933)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 918841536031588368) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060971) (lf 1116979577060065310) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906513101) (lf 1098994318561935396) (lf 15906513101) (lf 15906513101)) (node (lf 2007157) (lf 8781442906086034505770) (lf 2007157) (lf 2007157))) (node (node (lf 113810124955787) (lf 684626312492679184) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945163411) (lf 1144024264971190316) (lf 133602945163411) (lf 133602945163411)) (node (lf 729159) (lf 6567779555349635563528) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 8707908135768241799218) (lf 2056315) (lf 2056315))) (node (node (lf 101165338640520) (lf 1143993478645547024) (lf 101165338640520) (lf 101165338640520)) (node (lf 101717107875993) (lf 1117004865827602484) (lf 101717107875993) (lf 101717107875993)) (node (lf 1040479) (lf 828752495148040212) (lf 1040479) (lf 1040479)) (lf 3522841)) (node (node (lf 1384489) (lf 1116976278525181976) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 1117015860944044096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 9002776810074652622884) (lf 15638257831) (lf 15638257831)) (lf 3408207))) (node (node (node (lf 79791760605869320014209030) (lf 107212987383838) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318524510351) (lf 783718697629237288) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405532717199) (lf 950373881993625642) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114389) (lf 9002866885365735079978) (lf 16712114389) (lf 16712114389))) (node (node (lf 5435957257) (lf 8264852992934283558928) (lf 5435957257) (lf 5435957257)) (node (lf 11363716797751741530132) (lf 900815587817979950) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023647) (lf 6567833598545164107784) (lf 2023647) (lf 2023647)) (node (lf 2105581) (lf 8707800055974254477374) (lf 2105581) (lf 2105581))) (node (node (lf 4362330137) (lf 6715326495137909162008) (lf 4362330137) (lf 4362330137)) (node (lf 35738356244535) (lf 1144050653250650164) (lf 35738356244535) (lf 35738356244535)) (node (lf 942181) (lf 1098971775351734292) (lf 942181) (lf 942181)) (lf 3195179)) (node (node (lf 57728186064937) (lf 9150593950447406153752) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503777927) (lf 123159127523406) (lf 15503777927) (lf 15503777927)) (node (lf 136904835670185) (lf 9445534696641506197540) (lf 136904835670185) (lf 136904835670185)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 783713200473751582) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 122606552645652) (lf 119310502109321) (lf 119310502109321)) (node (lf 15772246187) (lf 8781587017975575740452) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171595) (lf 1597498) (lf 1171595) (lf 1171595)) (node (lf 8781505959783715651726) (lf 136350717116456) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085573321) (lf 1062972119552196658) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926621122665) (lf 9445534703238575964208) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46732801122323) (lf 9150368766067990708240) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418983) (lf 136351119769646) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 9445831918823750402056) (lf 14564368537) (lf 14564368537)) (lf 70927023808609)) (node (node (lf 55528894341157) (lf 1116976278525018136) (lf 55528894341157) (lf 55528894341157)) (node (lf 96114251527134608856825886) (lf 524346) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7047258149) (lf 1098982770468175892) (lf 7047258149) (lf 7047258149)) (lf 3211577))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 15704899755) (lf 86865714036766) (lf 15704899755) (lf 15704899755)) (node (lf 15772278987) (lf 950357388916310052) (lf 15772278987) (lf 15772278987)) (node (lf 140203773255855) (lf 9445525690541763067942) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 43432789794827) (lf 15033172003) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318524493969) (lf 918834384642424876) (lf 97318524493969) (lf 97318524493969)) (node (lf 1728659) (lf 6051171642093026263048) (lf 1728659) (lf 1728659)) (node (lf 136905641238713) (lf 9445831940813982957616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159251) (lf 79169132642320) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542185) (lf 136347495432244) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608356753915930) (lf 8781415869095107444750) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 100065759117336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8657575993) (lf 1117002666804314176) (lf 8657575993) (lf 8657575993)) (node (lf 15369543845) (lf 8560036937906308562980) (lf 15369543845) (lf 15369543845)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 1116999919636250640) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994319) (lf 8265060166213724373022) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028331806735) (lf 950352991003951142) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528306045013) (lf 7674647268860702900266) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 6420178585566483398790) (lf 83572547584016) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16241811602) (lf 13690830892) (lf 16241811602) (lf 16241811602)) (node (lf 581655) (lf 8560027915313891016712) (lf 581655) (lf 581655)) (node (lf 2089211) (lf 8707718987882426777656) (lf 2089211) (lf 2089211))) (node (node (lf 972878684850667656) (lf 113259361976336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717040758936) (lf 13825065012) (lf 101717040758936) (lf 101717040758936)) (node (lf 2089183) (lf 1098968476816801812) (lf 2089183) (lf 2089183)) (lf 3195173)) (node (node (lf 57727112241189) (lf 7822320290746845429784) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 112163608428616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 7010555471708161441828) (lf 15503777959) (lf 15503777959)) (lf 3391829))) (node (node (node (lf 92919001325703) (lf 954870333990141982) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221927) (lf 954855485616848936) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297806) (lf 1071972721200316458) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523817079) (lf 9002893906963499352106) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456911) (lf 6715371526736136437776) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 11677368366) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 9445525674049088651272) (lf 2023575) (lf 2023575)) (node (lf 70927023726655) (lf 9445795919713545322558) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 6510092319) (lf 7526983234382605828120) (lf 6510092319) (lf 6510092319)) (node (lf 35738356211759) (lf 1144014369366425654) (lf 35738356211759) (lf 35738356211759)) (node (lf 106994141370981130044981282) (lf 936845484885409812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457325)) (node (node (lf 92919941079177) (lf 756691602709479454) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 136353669906516) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150634525732254580904) (lf 8707691955289546227748) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 9371729702649489375262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 122607894986772) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429720636300764741676) (lf 9003056033251550101540) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624270987) (lf 548928) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365801) (lf 95661404307500) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085556881) (lf 950363987328352312) (lf 123709085556881) (lf 123709085556881)) (node (lf 113643749955258445950943320) (lf 9002839867066505691184) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182836929063844724740) (lf 918813493921480720) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076626847213796245654) (lf 1008906378532012084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885001) (lf 1152999578522517518) (lf 16711885001) (lf 16711885001)) (lf 1729453183866962016)) (node (node (lf 88255274414891845003001860) (lf 95667712540696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551768223) (lf 1008918473160097850) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852564549) (lf 1098992666072973332) (lf 7852564549) (lf 7852564549)) (lf 3440955))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 59926672416811) (lf 1008893184392511518) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947140) (lf 950363985986175012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144045712696787118) (lf 8707718977986822127654) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 87420906365067) (lf 16644595832) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879645328) (lf 113254932627500) (lf 11879645328) (lf 11879645328)) (node (lf 102762089264516544363790356) (lf 801715503818244104) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303956054201) (lf 9002839868166017318962) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1253401) (lf 9664151568) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 1008916274136809524) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056403) (lf 9445534684546878291982) (lf 2056403) (lf 2056403)) (lf 3293449)) (node (node (lf 100616656707719) (lf 918817891968040984) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 1144026463994478656) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 6494019616045590200356) (lf 7047274567) (lf 7047274567)) (lf 3408201))) (node (node (node (lf 7305658333200028598407) (lf 107212584779800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770743823) (lf 8265096195010743402526) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929432590) (lf 1062972118746890278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724918087124272316500) (lf 7231952432688632627242) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7600842271574581174406) (lf 711647908914774032) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64325255864371) (lf 1144027563506122796) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827033) (lf 6494001586253917896712) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 8707800052675719594040) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080563215) (lf 123154966773776) (lf 2080563215) (lf 2080563215)) (node (lf 136351858360472) (lf 14227767348) (lf 136351858360472) (lf 136351858360472)) (node (lf 106390194929471084095537232) (lf 792726996127137812) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3326245)) (node (node (lf 57728185999399) (lf 7600977376260437671960) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 8781442902787499622436) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424599))) (node (node (node (lf 92919001325701) (lf 1144021518340046878) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015105904807) (lf 819747495453573160) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523156041) (lf 950357389721616432) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130803) (lf 8781587021274110623786) (lf 16712130803) (lf 16712130803))) (node (node (lf 114910844559503) (lf 783705503087034384) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730989123407855638) (lf 1008901980485533742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 7674674271766769500168) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711701987074490430) (lf 9003074065242245660740) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6510092305) (lf 9150296712871999160344) (lf 6510092305) (lf 6510092305)) (node (lf 69823350956079) (lf 1116992771199598646) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876163) (lf 828760191729549332) (lf 1876163) (lf 1876163)) (lf 3244337)) (node (node (lf 101716168335497) (lf 9371702681051725103134) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 139654620758136) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 7674701308757696561188) (lf 7449976939) (lf 7449976939)) (lf 3342691))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 90119) (lf 90119)) (node (lf 128104984289445) (lf 900806791724892190) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 950373879711924232) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 7674728330355460833316) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261243017) (lf 13087653934) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384971407) (lf 11274813480) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412305) (lf 1098994319367241776) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 9445795908718429044778) (lf 16577880247) (lf 16577880247))) (node (node (lf 936845489248256136) (lf 1116971880478507024) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135802102669491) (lf 1144009971319963694) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 8560226073697495678984) (lf 6510288921) (lf 6510288921)) (node (lf 140204310388927) (lf 9003083094431732973676) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 417827) (lf 9150341748868272947224) (lf 417827) (lf 417827)) (node (lf 34638576082975) (lf 123157516910646) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925315) (lf 1153019369732063252) (lf 1925315) (lf 1925315)) (lf 3424565))) (node (node (node (lf 873778601320824964) (lf 3449251) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 32438613270539) (lf 10603626526) (lf 32438613270539) (lf 32438613270539)) (node (lf 8560262142083443769480) (lf 134155384815636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 6789167522324991524902) (lf 1957999) (lf 1957999))) (node (node (lf 1679505) (lf 13423370312) (lf 1679505) (lf 1679505)) (node (lf 26941055115281) (lf 112155286732844) (lf 26941055115281) (lf 26941055115281)) (node (lf 1008921229322158224) (lf 1062965523690389572) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 113643749955257345633878072) (lf 8707746005082144538672) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691241495) (lf 1116971880478572560) (lf 3691241495) (lf 3691241495)) (node (lf 31339772813353) (lf 113254932627508) (lf 31339772813353) (lf 31339772813353)) (node (lf 761939) (lf 8707601871202370748430) (lf 761939) (lf 761939)) (lf 3162371)) (node (node (lf 125355601207428) (lf 918817891967991832) (lf 125355601207428) (lf 125355601207428)) (node (lf 35738356228145) (lf 1117015860944044090) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241477) (lf 1099008059235991572) (lf 15638241477) (lf 15638241477)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 878288798419763216) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 954849988058808350) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980293) (lf 1062965521542905892) (lf 13758980293) (lf 13758980293)) (node (lf 16577880243) (lf 6789194546121779052586) (lf 16577880243) (lf 16577880243))) (node (node (lf 113810124972175) (lf 684626311687372816) (lf 113810124972175) (lf 113810124972175)) (node (lf 92487031319406406334308386) (lf 927851479636181036) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134154915848402) (lf 6125057697579801018376) (lf 134154915848402) (lf 134154915848402)) (node (lf 9187586568371679461560) (lf 8707746006181656166450) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84628054252196339615170568) (lf 1008885487811166224) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 954875276826345524) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241820749) (lf 765702099425329172) (lf 6241820749) (lf 6241820749)) (lf 3293461)) (node (node (lf 1035923583082487942) (lf 954846689523925016) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 46734412161093) (lf 1117009263874179136) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 7674611236765148987428) (lf 16040927463) (lf 16040927463)) (lf 3440973))) (node (node (node (lf 79791760533807327459983364) (lf 1144021517937393688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91277957943850287122169870) (lf 139648580960286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967695) (lf 950363986388828202) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712114419) (lf 9445561721537805353002) (lf 16712114419) (lf 16712114419))) (node (node (lf 3288473615) (lf 7526983229984559317008) (lf 3288473615) (lf 3288473615)) (node (lf 64325255864357) (lf 16643981356) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023635) (lf 7674611221371986198536) (lf 2023635) (lf 2023635)) (node (lf 2056429) (lf 9445795916415010439224) (lf 2056429) (lf 2056429))) (node (node (lf 122058542669966) (lf 6198817661073102192664) (lf 122058542669966) (lf 122058542669966)) (node (lf 11585104751532957909034) (lf 1144037459110920244) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564909264) (lf 1044928579017981972) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309863)) (node (node (lf 31338833158153) (lf 116558433779736) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 123158993305676) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757233557544) (lf 7674647265562168016932) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3211631) (lf 548883) (lf 548883)) (node (lf 101716705222793) (lf 1116979577059901470) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035269) (lf 1004396184921784334) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 9445615761434799013924) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454317793767399558) (lf 1008913531129298998) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458745999) (lf 112161460944936) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750363153) (lf 950360688390766642) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372063017957968363702) (lf 8707664940288851722288) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12013723795) (lf 783705504295010320) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 123156980039726) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 9445669789237164769288) (lf 15101272277) (lf 15101272277)) (lf 9445881518900173848766)) (node (node (lf 55528357437477) (lf 927825091356885016) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216672799) (lf 139650191573046) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 1098979471933243412) (lf 7315726437) (lf 7315726437)) (lf 3506487))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 8264961087021922041886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7181279307) (lf 1004396186398179364) (lf 7181279307) (lf 7181279307)) (node (lf 140203773485231) (lf 8560081975002093977638) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25840603766799) (lf 13691805772) (lf 25840603766799) (lf 25840603766799)) (node (lf 11215908654132681343016) (lf 426028) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1745107) (lf 1153051261945249900) (lf 1745107) (lf 1745107)) (node (lf 136905775456441) (lf 9003056039848619868208) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893319) (lf 8264961079325340647440) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 116553870213172) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007691) (lf 7231889366900686536718) (lf 1007691) (lf 1007691)) (lf 3293443)) (node (node (lf 30239321546759) (lf 1116976278525083672) (lf 30239321546759) (lf 30239321546759)) (node (lf 70922862583857) (lf 927851479636181056) (lf 70922862583857) (lf 70922862583857)) (node (lf 15906676901) (lf 6789149506826970382372) (lf 15906676901) (lf 15906676901)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994343) (lf 1144001175226941470) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906480325) (lf 1099000915631702052) (lf 15906480325) (lf 15906480325)) (node (lf 66528306159701) (lf 9002803834970951778346) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 96217938911367) (lf 7379382255796850196496) (lf 96217938911367) (lf 96217938911367)) (node (lf 12215279762) (lf 927853678659469356) (lf 12215279762) (lf 12215279762)) (node (lf 974937) (lf 6789140484234552836104) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 9003074055346641010738) (lf 8523833403) (lf 8523833403))) (node (node (lf 118757524684936) (lf 109960827043856) (lf 118757524684936) (lf 118757524684936)) (node (lf 136901614297257) (lf 1144026463994478644) (lf 136901614297257) (lf 136901614297257)) (node (lf 778271) (lf 855774093314916372) (lf 778271) (lf 778271)) (lf 3490079)) (node (node (lf 26940786663461) (lf 1143997876692058136) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115943859833552900) (lf 1144037459110920256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 9445498667844487168036) (lf 16040911047) (lf 16040911047)) (lf 3440975))) (node (node (node (lf 79791760605869320014209028) (lf 107212987432990) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 131403519221931) (lf 92362869473320) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532684431) (lf 1044951123436044330) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443547861) (lf 9445588743135569625130) (lf 16443547861) (lf 16443547861))) (node (node (lf 44533509398537) (lf 86871082516496) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 918829986595897390) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 7674638242969750470664) (lf 1826967) (lf 1826967)) (node (lf 2007277) (lf 8707908142365311565886) (lf 2007277) (lf 2007277))) (node (node (lf 6509813785) (lf 711652307900809240) (lf 6509813785) (lf 6509813785)) (node (lf 35738356244527) (lf 100059853570102) (lf 35738356244527) (lf 35738356244527)) (node (lf 876647) (lf 1153014971685486612) (lf 876647) (lf 876647)) (lf 3244331)) (node (node (lf 57727649128457) (lf 136349643374616) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 136353267253326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 7010591500505180471332) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 783713200876404766) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 116009885581332) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 9002947946860493013028) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1400971) (lf 112163272884288) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715618958) (lf 139649252048936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858284177) (lf 1098994319501459506) (lf 114912858284177) (lf 114912858284177)) (node (lf 70926621122617) (lf 8560118009296671146032) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 46730922074117) (lf 79168729939984) (lf 46730922074117) (lf 46730922074117)) (node (lf 7010591510958326464662) (lf 139649654702126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 738668406630416398) (lf 15101272265) (lf 15101272265)) (lf 70927023808577)) (node (node (lf 88253503491431971867082756) (lf 1143997876691894296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015642808479) (lf 139646432968762) (lf 105015642808479) (lf 105015642808479)) (node (lf 7852630117) (lf 1153025966801928212) (lf 7852630117) (lf 7852630117)) (lf 3277113))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 15704875146) (lf 900806791725006878) (lf 15704875146) (lf 15704875146)) (node (lf 8634004080183119200394) (lf 1004400584444756004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144045712696983758) (lf 7674674288259443916838) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43432789794823) (lf 15033172035) (lf 43432789794823) (lf 43432789794823)) (node (lf 97318457376912) (lf 12214255660) (lf 97318457376912) (lf 97318457376912)) (node (lf 1744981) (lf 7674485120582419595272) (lf 1744981) (lf 1744981)) (node (lf 136905641107641) (lf 7010591508201761865778) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10671546503) (lf 900799095143612432) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542169) (lf 139646432968756) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 9002776797980024717326) (lf 1827019) (lf 1827019)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 9150404799263056248856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8657575985) (lf 1144024264971190336) (lf 8657575985) (lf 8657575985)) (node (lf 9003074085041038983332) (lf 8707610890496253411364) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260741))) (node (node (node (lf 13355835527) (lf 878288798956634136) (lf 13355835527) (lf 13355835527)) (node (lf 34637770743847) (lf 112160789856286) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 1004396186532397094) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528306044981) (lf 8707664936990316838954) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7600770206283894702214) (lf 9150269686876188377104) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133053122240658) (lf 1117004865827602476) (lf 133053122240658) (lf 133053122240658)) (node (lf 974871) (lf 8707601867903835865096) (lf 974871) (lf 974871)) (node (lf 2056435) (lf 9002866893062316474424) (lf 2056435) (lf 2056435))) (node (node (lf 118759605084296) (lf 9150512881256066826256) (lf 118759605084296) (lf 118759605084296)) (node (lf 136351858475176) (lf 1117005965339246644) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826975) (lf 1153011673150554132) (lf 1826975) (lf 1826975)) (lf 3227941)) (node (node (lf 31339370061863) (lf 109961363914776) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 113263120072776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 7231916400593078714404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749))) (node (node (node (lf 110511187370119) (lf 1008913529518686238) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015240155279) (lf 1008898681950601256) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125265038) (lf 1098994318964588586) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 9445615764733333897258) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940559) (lf 756683906530738192) (lf 14026940559) (lf 14026940559)) (node (lf 34638307680295) (lf 819750793585803310) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 7674647250169005228040) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 115457138711704186634747998) (lf 9445831948510564352062) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 4362280977) (lf 7822131139562495524888) (lf 4362280977) (lf 4362280977)) (node (lf 35738356211743) (lf 954863182198341686) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 1062946276330831892) (lf 1892581) (lf 1892581)) (lf 3457327)) (node (node (lf 101716705222823) (lf 756691603112132638) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259986953) (lf 139652204838996) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129196200) (lf 9002839860469435924516) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 819741997224329246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 116011227922452) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1639370194458083372) (lf 9445777891021384646692) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 13624500363) (lf 1597504) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622125) (lf 918829986595848236) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085524113) (lf 1004417078461595704) (lf 123709085524113) (lf 123709085524113)) (node (lf 113643749955258445950943288) (lf 9445561724836340236336) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981059645083369476) (lf 927820693310439440) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 12214255668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 6125057700878335901710) (lf 14564270233) (lf 14564270233)) (lf 17249067257)) (node (node (lf 88255274414894044026257412) (lf 819738698689445912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015575691422) (lf 13690830906) (lf 105015575691422) (lf 105015575691422)) (node (lf 7852564517) (lf 1153035862406725652) (lf 7852564517) (lf 7852564517)) (lf 3473723))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 59926403964965) (lf 10603675678) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249052440094493458500) (lf 1004407181514620964) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1144045712428351662) (lf 7674728331454972461094) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 113809185431691) (lf 17047249022) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 123151745237036) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 936823494652624904) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136904835801273) (lf 9445561725935851864114) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1677893641) (lf 1116971880478621712) (lf 1677893641) (lf 1677893641)) (node (lf 66524279119897) (lf 13422362676) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056395) (lf 7674674275065304383502) (lf 2056395) (lf 2056395)) (lf 3326217)) (node (node (lf 127005875314855) (lf 954846689523875864) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 1008919572671742016) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 6567806592340562624548) (lf 7047274535) (lf 7047274535)) (lf 3424585))) (node (node (node (lf 1122313) (lf 918841536568459288) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 116558836432926) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 950356289807319082) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724918087124272316468) (lf 7674674290458467172394) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7600842271574514024582) (lf 711647909451644944) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 29140480991253) (lf 14227767340) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 7674593206973476683784) (lf 1777863) (lf 1777863)) (node (lf 17249034485) (lf 9002947957855609290808) (lf 17249034485) (lf 17249034485))) (node (node (lf 4228112399) (lf 9150593946049359642640) (lf 4228112399) (lf 4228112399)) (node (lf 34638576115755) (lf 1117009263874179124) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214564909264) (lf 801734195516096532) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162407)) (node (node (lf 57727112241161) (lf 8265060162915189489688) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 136352864600136) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004648) (lf 9002803831672416895012) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490135))) (node (node (node (lf 110511187370117) (lf 107214597963820) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218744414351) (lf 100066832859176) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 950363986791481392) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114800375) (lf 9002947950159027896362) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879456905) (lf 79168327221264) (lf 11879456905) (lf 11879456905)) (node (lf 93696104730988573316399126) (lf 1144009971319914542) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120901717) (lf 8707691939896383438856) (lf 8120901717) (lf 8120901717)) (node (lf 115457101795695841518534718) (lf 8781713142954398154832) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1297071879068254224) (lf 756688303771942936) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 69823350956063) (lf 1144014369366474806) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925351) (lf 855781789896425492) (lf 1925351) (lf 1925351)) (lf 3162419)) (node (node (lf 128105521160359) (lf 783713199668428830) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 116009886015530) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 8560145024297365651492) (lf 7315742763) (lf 7315742763)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p24131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60460481c903fe341c2ca8f3119ce08ec16882cf0c8219140878d0d197e00c417581970ea61d5441788310ed61fd43bd800d1a160a2c1468d0102d232dc049822b055e0dc41b68a1e801b18042dd800c9e63094c798830305a2161411b4f3186060084167424d848a0934222c01b0042072c2c082d6849b091412681cb003a015416b8cb70b0a092c7d1424d848a15fc2e882391a160934673425399de337c222824504a23c8c1298f30888b33bc3328cd30302111441787531f4e3e7c30e819a9f3f1994669859f1f3e34327d3c66519a63e9611d824119ce3e866848f47812e3d1a7cfc66519a6166c7a74f758cca334c30ec031197d111666f8cef0c3a11124f9cd05007e3dda30ec76b0ebe1994669818105de3e7c0d8856f0b82001c0248d0b196e27cc117861c94df026c11c49f38cca334c11d861d99ce025c1438232888b0b3c677866519a606040108017004a042465f803113e60b442bd85850c8219243228d0d0b3e0bac0ce87570eb2207c40988090e8a206c537866519a60bac2cf84451a123dd430e44458cca334c1758031180e302408f84b70972341422283da94df1994669823b046e339a4f9c66519a61dac3af8cdf030215bc0d981b5000e01244f98cb68457060411d822a93e717ec3328cd3197e043c0108cef18120b442bd85810c8e191468682eb1f42086c5368a6f046e339c3008d0b051e34041c1816513e53e8e11c8ce69f43199466982eb0bf6301c6048fa10472339c3008d0b0c7611bc27b86bf0bde101c2888d0509722bc27d0c66519a606042fd8c09046e339c300823b1a1608ac1478d0106da0e0c0b28a229f3f1994669818105de0c0c66f81cf03653e7600e82ce9f370c1408782d29f33101c27b85cb0be93e5e20385f29f2b19946698f9385be32fa7b6c64505a11b2e67e86990d363db468646c38d861384365400d845e00342ba4f9186223cba789c5d100aa3c4a7c7c1850ebe1dac0da8007045d3e362c282d09f17161416a4f8982d60d227c3cd0b051e32da7c2c83710413e0e3008d0a8e4f1c9c0084f7f8b523d227b2c5c71ec93df60c182f3058d1ca61228f7d009234047bf81b48ccb19943948aae9f03060c12281b3036a0bdc0248d01050632da332c66519de3d242bc85af1a1208f44038ce69eff17041428d0a9efb09140c182f5036606c42e080491a160a1c65b4f7b8c261502159cf5f05653de60738cb69eef12dc25c8d05103b0efc22783da879f0ef42ce84b9079d111622285408e9b20bc3bf47378e6e1d32398c663023e1cc440e4f758cc610e425b84b907b634127b4c3bf07b53d9638286389ebb204c40d4f1580aa071a405c8310ef51ca67a9872919fa3d9467b8f351a1a0ba465f47299e9634347b4872919ed201e04b82368e533cbc7ad8f5d05de082c6838d0d0b2207cc66f85bf039a19946778ce71e4606cc3af8729100e00f40d485af1a1208f478a47358e6a202a7b9c82f0ebd3d760c38cf7030a3d727b8c5af03453dbe2d9803d034d3db63758d0e9ed706d40248cb69ed30b8c65f472d8e5a1d8a7b3c6ef1a193d9616d8cbe9ec716cc0d44f618bfe08b2303c6070c1215027afc75f105e1de27aecce71eb73d247acc5790af63d5e16a8f55804208da7a6c03d1e813ce62d986450352005c16946659e7233f465f866505d23d32332c66503e23d4e01e81a09ea3042c1624f4f8dde3422131c25719ce091413182611e6119963328f4d9a1a3d2e2d98f49807a06a2332ccdf0cca341c78ec2071e89199679c8cfd0d3216440ee85bf0cca177a40cc3bf008216d41eb472b877e01042da83d88ccb3ce467e86990b2232fc3ff872b1032199425c8f1c9e8f182c11b4f1d9a0a1d1e0208f1c8e631cc43a34f458b52068a7a1c82f0ed53d062d781a88f031d8441887809e7f14442634f3d8c8a0b5279cc03d1e713cee13582329e73080c0d04f37808216d40d246158b3600c40cf409f8c2a027c11b4f358b66191416a801703513cce39687f90ae93cc665b8d0b0c7b026c31e4f2f859e0b4400b857b03513cb6287856081bb061402482590369036e06d801b01b93cae18083589e533cac794895308fa2552795c94f17aa12045eb4f29891612145f14bb5808e16fc0da49d9976a276419b8b409e4f027c2a04f25904a209c3d545f98bf2294a414c8290f83205c3e04f2399be33bc1238ce69e43154428b849f0ac13c7e06081628bf327ec2ed8a648bef17e42bb85f69987076c0e78cd4997332e466182df19b132e617182e11971101e209840709ed10a62df81b6884710a426f84229e3b16d40d4460d8c1e18342a04f1b8a3e055278cc7eb0bcf20cc3ea45e58bce15a42f24f17885a10fa31fc55307ca10cc24884728abf154424d855e8c7b184411c41578c7e15fc31e414d82ae138c0a64f158bfe186a316c5bb0c0218b2789c28d03952f362d285ee8c431884311858a96430c941b68a6385820bf2176c2c105d9293628683330d4127b60a7815101020d5a4afc9ed149a298c0b8895e949b05d40be88f093db29345e68173129514962928a4d179a05bc4e645259e26298c0b689ec899712b42658525097d26de4db8b2116fa0ca459a49b7939a26dc19289ae96430cdc1978b209e2705ec0ba897c9e2332fc0a08cfc9e1f15142a4848d0a0e1572786ccc105be33e2785c0990a81) (q (ReplayFast.packedGroup 6 0x8e60068cfd0cca334c12e8cef03c208bc10b82391e463edc5364239847218f465b4239845e337c7db86610bfe1d4c417875f001a33f43328cd304ba33bc0f0818104a23d0c0248ce7036a17047dd8d0a845f3edc33085ff0eb2204c40d8753105e1dac12e8cef001a33f43328cd30302098c6808311049a1b2c50f84450c1608e465b8ce701263ec41178d0b0ad615cc2e881cb038a007411082d71eca191468786971a191b2e1318d011f6e19842ff8753105e1dac3328cd3030209f414582891f66339a305c0550c1608840e1466184ba3e9c677463d813608ca30ec80b0ea9182e2e68fc08bff003467e866519a6097467781e1032d0d26305823484bb0974006866519a63edc1d58ce7069208fc6848cfd0dda343c788814d076a268a1a4c25d0756339c7db83490cca334c2ff827104ee337c7a18cb68bff18742ff8d0a8c3b09741d58ce71f6e0d243328cd30c3a337c7a18f99196d187612e8fb706921994669818106223ed42e88d0703961654365801d03320b5c3ac86410c8a204c7d18d0c8bff09741d58ce71f6e3e6465b825f15310eae04b8f3a869709e47c1866519a606041228277045e024c65b434984ba003467e866519a607440f48cdf1f6a341a131c00d19fa19946698f11029a32fc1d482e51345065e3328cd303023dd40cb425d8cca334c680825d04c6341c2ca800d043a07347db83490ea620bc3b5834b075634242ff8a9915460dbc55245ff8cca334c0c0824504d209cc6738cb70bfe3eaa1d5c34b1f6e34040068cfd0dda343c1d58aa4869709743328d0104c6003410e8fbf1a121bb4332825d001a3404131821d1f7e3424680800d19fa343c1d58fb704ba098c683869b039a1994669859506921d54418879506960bbc3ac881310363edc16882cf0af6190432280171a1a32fc7bb86608693199466981810c3a0672131c1cd1f6e003467e866519a607ec66f82f504c61e4c31e8d0f07560d2231ec66519a6301c604863d0dda342411f8f7b19cd18f63328cd303023ebc3a9882f0ebe1dac0d981b10ade17040038049045e342c65b8ce704de18f27d7cfb70cca334c0c081990dda3eba7ddc611046909766808fbb001a33f43328cd303a2337c0f48d070b9a097468487970b4617cc28e86ed0dde1b14323831505a13eee7dd8fb7001a3c444bf4fc180aa072a3cbc5a30b9a07ec2f8479383021e4c3cb882f10261d7c3ac81b3036215a4000819c84bb19946698fb7001a33f40c081cd03a2337c2e68f15196e3efc7e08ce70bfe024c12e822f0ede207c3ab86158c2a32fa7e0c2690466006c0e34fbf8cca334c11f8ce704d23ef604b82329f7700340a646cb801a1b2a7dcc6eb1a193ede0068cfd0cca334c1728cbe9f6b0c442e681fb04e2071234bc6970cbd3e3e3008f8e9f67342c65b8fb18c02097c7d5c093045d3c5613985cd03f63c527a1c04904b206047d881b50ad215bc0cc8f431f553ec60c0875f0ec220bc41887530eda06642b58faa9f5f166c6844fad8b8e18e21a4c00d19fa3c441a44fab812609641174f8f84b617047c74f9d8ade06e27ccc0f505753d0e7a187528f731f9c3dc4f6b9ee61d4a4f9c1f704e20ae2214c57b0b0a189208fc4490a8104760fb81c8801b27cc3328cd30302047417783010606340466f8f75001a341c2ca85bf03aa066c3a9882f0ebe3eaa006c11d060e0c140068c071812084408f8d0d0c8a1ad42d2867106ba14547cc84c4823f047c332825319a5047e08e830319be0c0468082ef13e600343328cd30302047c16a8f3d1a1a167c2148a6f8c3a067a534c4470a8110a62c2866519a606043a9882f0ebe29a468385bf03aa10a40d98049048a095c65b8a6f19cd29a63ac881310361994669859f0c8216042bd82111f391d1637a862a823f04741818cdf06023404183830505de27cc006866519a6060400b802502120b3465f80311f5a34347b58a69096e047c3a288130eb23e7c0cf4a698cca334c33886b5069e341c0ea8a689ed7199466981810af216342d2819f1a0e1d4c2df81d5105e1d7c7b54fad8cca334c01881810b3e067c3a98759105e204c3af8745023e12dc25c8d051f5a15e42d38d070b7e07547b5cf6b0366095c6734fad8cca334c0c08c0718120f642038d070b7e07547d5c263036504764f9800d0cca334c0c082d1059e15ec2c48645002e04246868cbf0b3e00c4175819f0eaa1d6441888130ffe1d1408f811d096e12e409e8d0506b20d541ec8691039a08440fb83f11a0e337c2df85e293e719946698fa919ce08fc6848f9f0dde32fc686803105d63eac16882cf0af6190408489f30e613eae3328cd31f52339c11f8d090dde343465f82eb0dda343c3738c09060a0c1c1808d0102ca1c2c1d88b3716460e2c5114fa9980e30247bdc09f012e3dec11b4f6b8cca334c0c08f6b0472008404d82d7196e0bbc02481b69ed719946698181048a09b47b549f3897227ca7d1c81b0cbd3e762f886910cbd0d6e1de84b907990036677866519a600340e78cdf039a0c0c0f28d070b9a072402c805b003a301c60482d30af6191c27b86bf06b6147c2fa4f31812608aa129c2eb197d00361298303001a3cc42c08f9d03953cc618182d0943f15fc2c281cb0feb007416b400d84a60c0c3fa8f9d00191fd612983030b020b42006ccef04a60c0c126866519a6) (ReplayFast.packedGroup 6 0x146808245001a33dc0c085730ae208b467382811a1618ac15783790499063e673827f1ef106360cd800300b6001c67780051a0209140068cf70cca334c0c68cfd05e207841d381970ea61d5441788310f461e547c48392831b066c02d800719de0014680818d0d76343c1d78b22831b003467b81b91a1a190c3328cd30b3e066c0c88cdf03fe1734001805b000e33bc0cf81ff0b9a003467b866519a606046038c0905de0c3418782c7031a1e146828813006a063a0dcc19b0322337c0ff85cd04c5067e0e480551ef1066e0068f9519ed000e0038cef000a34041d680028323001c677866519a6073c0068cf7000a340417b805b048a06040cb8753105e1d7c3bf81b100120b120c7c759033d000e02d800719de00146808245001a33dc3328cd30302000c65b818f19be0a3413f8d0b19ce1804116876d10621dec158418f85ee073c156877d103e063c0cd4003800e33bc0028d01048a003467b866519a606040018cdf05ee073c02482ad1ebe06c2001c22f19fa003467b866519a606e46878191103e000c1708fb88323001c67782450efa0ac2001c05b000e33bc0068cf70cca334c0c087570f06065c0f28d070b9a000c35d8197039a0642117c00719de09140068cf70cca334c16c81e1055a18740cb41b980b6001c67780051a0209143328cd303721de4417876b0f463cc467382811a161bd40af8394800734342cf8643033e000c16541b9800e33bc12282b0832316942f8418d8b4e101c2fa411d8b46189202dc0051a02003467b835f19ce001c677866519a63d1c4038d090bf6166c120805b0eae207c404861a80b7001c677866519a60014680800d19ee0d7c6738f471a120904403857f0af2060402d861519de199466981e51a0e078467e81cd001a33dc170822f1a19016e0038cef0cca334c0028d01001a33dc1af823919cd003e3088806800f0014680800d19ee001c1af8fa919cd001e0068cf7031a3434321866519a6167c17080051a0209140c08c0718120644673800719be09d4139825d1a1632dc04982310ede207c3ab87830ff20b1c16582ef05e2000c0078cfd033e15d411f85b90b76342408e8d070f2e016c02c86af0d7e13da003c19119ce003467b818d1a1a190c3328cd305c20014680824503020bdc163878510261d943b881b9196e09ec68586010b82001a0dcc09300923e741184191801a33dc0c68d0d0c86199466982e1000a3404122818104da09a41378cb719be342c17b80490b820b1c3c081b8831f15b42b481810ec61e0c0d98191058d06360c6856f04fa342c0c78f4e84fb17f47a7425d84d209d47c18ce6831b0014680800d19ee06342dc825d05ee0bc466f8cfd04ea07dc68585bb1a0e098e2d2822e84bb16e40028d01048a003467b866519a606041318d0b04de09d413d8ce719be32dc1af85bf0092024c68382310b4a1dbc40f8763036207340e8825c84c715c42dc80051a0209140068cf70cca334c0c085c10b76337c683826904e607ec2d28ce7196e0d7c04982310ede207c3c182c705b2097667e822f8d6a17c20c6c6ef1a12063c0c68d0a831f00146808245001a33dc3328cd3030209bc13a827b19ce337c65b822f05ee01243b7872d037106363778d09000a3404122800d19ee19946698181031e20c43b6822f19ce09b41348cb719be012417b81b90ec6207c408818c849b3d4465f422f83020d7c11f8f60831f00146808245101e063637587451a1d001e0dc800704610016122866519a6060411781cd04ba339c002823b047e063c6778d0904e209dc13c8cdf196e342c0e881d50092024c30085c119fa341c0c682310ede207c3b187f903720bbc126800d19ee199466981811a1a098c3218574831b1994669825d19ce001411f8d09047633bc117827119be075468382791a1617043008277196e024c024818f031a09140068cf703021bbc686864304c615d43fe87a50ed21ccc0dc82c30021098e2d18c0707760ef4682844f007e0f5c1ed8413098d0976117866519a609ac13e8cef039e337a002c22f0cca334c0c08005103e1dbc1a58cef039e337c14582891f65001611781cd048a003467b866519a606043ab87630ff23e7c12e827104ee09e466f8cb71a1607440ea80490c02170467e8d0703720bbc002824d1a1900160c082e10c8600140cf425d9f3e1d5c11781cd0cca334c67781e1039e079467e8cdf1a0e003467b866519a6060412e8d0d05c229ba12ec309049b1ad41ab422f8cca334c0c0824d19be09c413e828b051233bc6738d0b196e08ec7d8876f103e1d5c117424d801a33dc3328cd3049a339c12e8d09047e098a0cdc1810eae1d8c0cd8001036109760068cf70cca334c12e82639f260934673866519a6065c7a18753196e20bc1478f8f1a1509761268ce7001a33dc3328cd3030208ec677827704f232dc68586010b8203743af8761105e20c43a987f704ba1bbc686859f0c860674002c0050ae909760068cf70cca334c1708f66849b003467b866519a609ac1428cef1a1617047c0875f105e1d4c11cc22f04823e82117c00d19ee3e540cb400d8cca334c0c0800d19fa097467781e11f6e19842ff8753105e1d7c1178cdf0472098c680824d19ce0a0c3948cb6849b098c6808239045e337c7db86610bfe1d4c417800d19fa1994669825d19de07847c78f431f0d))) (q (ReplayFast.packedGroup 6 0x4c40aa4f1f80ea04bc0a7469d8fba1dac34e4f1980ea04bc6694f1181060532687c4e109ea053a685c03f07a934262d883d88fc70f7c3f14d078186009a682c0cb019e009a680c35319fb02040a64cf78e3e1b54677c67f0e11337e2f5858a99a714841a981528b6b16d47b44cc3825a058a3f7c30d0fdd32fe33e82d08f2704bc3c94cb787ca12922dcc12d0b713026319862f033d301e3028624976b13c423c4b23895e1504262803f088e20ca569c3c5087d2a9637582b0954717fc25f4a99807e0f5a537c0d102c529b604a80aa94c7193425d4a4d8eda150250fc42509e21b2241bc3970fcd20d629786f690673c2c055422f845e12ea201c4d5080520c636786750e2a1be2417c60d08da10da413c52f08b1209601d83d48f8704ec3e1481f9e3212ea40dc6e70a81205e18784568f931f243eb48158e3e0e82409c39d0c39203e13e880e8a6b1b3c29a882a902314d441f480f814a03dc050880d82c6202e09980269013138c0b148058b620f5a2fac5f50975200e09981108ffb183431d45758daa1c32008c0110ae91fee36786f88fe71c843f947f98d161c2a3fbc5a707ad1f9e0dd831e8d3b1f9c34e47f38d161fc636a870a8fcf134c20047e58daa1c223f1c42d08ad110622085408fc31a0c36347df80761312029c05309ed1f0e09a8026887b10f422b84c70f851ec628a89ec85db0c9417642ab854a0aaa30ac2a50c2915760ec8cc28593077c5da41b1830606c20c3c187059106d60c181b48367060c0d943cb877a0f2a1e6c3bd0799130625684c0833306040cc44598a96116225fc4ad097d12ee25684ba8a9315242ae46f98a9a1be20b0c54f02c11bee2a686fa8def153437b46ff8a9a1bfa22fc54b08bd11762a5845c88af152c22b445b8a96116a0cec18103391e863d887a08a6b1fcc29a47bd8fe61ef23e8c8310fa11ed641887b48eab20c43aa47c9902e1f223bac8170ee9136641384d88fbb209c4124787904e1e1a3dfc8330f7d1f1641987c48f9720dc3e54799906e1e623d2c7a510291f6e3d288028f771e943dd47438fce1d0a39ec7e70e791c9e41787268fab20bc4064741905e1d02301c8050c0515d63fd85748fa31fdc2ba45358fca14d23e5c7e10a691efe3f1853489b31f7426c47bd8fbe13623d7c5bf036f060c0db47a38c8a3e6a3cdc12d02c91bf62a686fc8f2f19dc52641c78aaa071a162c55105891d8e28f876283730d440dc405b895e016a178c55505e10f3e01983ce84fb155c13e43d9877e0f62325c4b30c95044625a81108acb15442b245618aa21582264c4af0991131625784c4886f0f0c21b43d5877e0f521ebc3bf07ad11ce2a984728acf15442b343ef87820fba23ac55308e911c62a9847088ef154c23b44798aa611e2388c5550e211c262aa87088e1b155438646658cca334a0b1c55702c51c2e2aa870a8e1f155438747778a2e1dda30ec6d50c39157e28b855e8f2b02940508793804e1e46095814e8ac7154428b85628f1b1c4c165478982720e5c0b4c55702d105962ab81648f0b155c13e80a101e6009c099816282cf155c0b3478387761a823bfc5550efd1e0601b80888eff04e41cd8164838f1a240e3477d8142009a3bdc4f502a11de62a983e509ed098e2ab8262881b103427b47778aa21dda05ec0bd0182009a3bbc49b0ac1114624984508ee33c941dc476f831e0ee23b6c6d90dae162a3b5c8270f7d1d9633e86c08ec704b4041814e8ebf11f456947578d4a20843a7c8370a9a20d437c474b8d9e15341c286790df1001e2ab839b000d12f625684bc8d2f155c34b47458aa2158a397c5db159510162898404802300443f3872e872712bc1c94733829e04c41ab472989e6053a365c5510d2f146c2b144c7906e1f2a155c2ab1209101625784c680c7176c284806307be1214202466189c613d4362461d8aaa1c7c33f870a898f19b4263461585422a82305c8170eed17fe2fa86a0863310cc2a04317862e13d418c45fd826214540a845fb88ce036a2fac5e7104501ee03d8071004d175619c85d38cb21a822dcc55702c603ec0a7456d82b214422b5c4af1e7d144617e83690f16130e419879a889f00dc0554445906e1e22209c62f0729101e35083db9f0a1e221ddc24d10410e9e41b87db09b10e5634286890b150e4e28a84c686971ec43d7430f907a0c3640b87d085ef19dc1958a6285e31c842b142d79e16009a165c5510a32158a163c0c90c7d0b1624e85608587209c3c6418f831e20d2158c4af098d0abe25784c2855b1fcc3f841978c0a0472048c555032d023e047801301210a1631786330b150a06290815084ff0ca417e41b98a4206e213ec1371e3d098e05e816284bb1ec43c8424d906e20d211cc54d0cf20de437c42318aa2065a117c7d510661ef2116c7d510661d2a0cbc519032d08ae0968150838f171c38441b9826205420cfc6670cd6162a0cdc7f30e9d065e391856283231fc43f9882a831f20dc3d3418d8aa23cb202dc51109890036034875f105e1ce2005c5d50ba613da003c68b0e15001602881c68007001c677866519a63e9402d800719de09140068cf70cca334c0c080030336064466f818d1a0e07940cb8753105e1dac3bf80050596002c115818e800b066c0038cef0cca334c0c68d0703ca065c3aa88310ef61d4c417880d0efe1dac0c88cdf00b6) (q (ReplayFast.packedGroup 6 0x20454cc34d02a91f9e1cc868b02620d343f34077825e01dc0a7466f9fca0ac43378a988bff14242a383c70cb217fa809c1711279404628d81010ac1403e4ad817114bd403636a839d0e153e562bc8f9482bb057422c500b8a2e12542b04f818a1a04647c0500989c61582803c0c90c6a11da802c139072e0592801c8c302e225a2800c2a907713ffe2a6824d074e14b47fb4f798932202640485609bc7151c7bc4a3386da0dcc51948d39bc605c40ba88d29bc725e40be88c0850f0b046f1409b81360a1a607c379181d3ff609981629ff31c5c7fc43678a860d9a3c0c1f90f01395601c8e548e9314343a44ffb8a1e13127fcc6cf06e63fde33a86f88bff17fc25d4ff589060f7c22b4ff38a8220be04e882e887b10b421e4ff1885a3efa7f7c5830afa17c264acc9518960b846564fed810217ca228c3bf078611427f5c50f055d18e61e185870782160c24c863908e53fa61df83c10b0615f428b849f083e108404285f099e319d47cc4639819218e42384ce19a96363c16c8d5499bb18e423c455d99ba33c42ae8db503c633827f3c3bf0782147c21248a9914a39841208e46914b08ec11f8e989147228c23f84891149228e454848311453f9628a84c49fc71b542aa8fe1878612c42a04fdf877e0f04041851f084133c666e8cf11bb6074c7174fdd8a4212c41e08683026213da299c17310950d9e27d854886cb0d9c299836499bf17a466f4fdb8a360bc240ec03f0b5a20727ecc1731199320e641886e9faf057c5274b0b81622c2a642c16f1305318630b858a859330cc642823f18c1060e0c182c89fab15542a88c438d761c923c0c0ff0f01301627784dd029d30066008c0492cf05ec4b347c7846e161c013420d8a121f1a0d2c5a9041a00e40d2405184020142605c57f0c4930066008c0b03c6310a600c1e518013f4e27784dd02a1320e0b7885c980b30cc60281eb190531a62aa855718d23f4c607824b8496293a7e9cc690aaa155c5168b7f03930e2c5b740518b9a01440e44c0183de30027e8c5d103892e5e02a81c287230e445cb462d88aa18b27e7cf6b04c9197e2cf86430cbd31a62ab8c691f9b0dfc1bc8373145531a62aa855718d22dd41b88a3298d315542ab836d06ee290a62dc38b151530461b989fc981f0e3c1c28a3484970e0c5cb424984e20c7206fc5530aaa155c12283a501be092412a824f181d037e12285530aae31a412582471822037c62d4fcb808e06da7e4c5530aae025407984d698af16ec2f04c0f98ae303c06fc055012a037a132c04904ca17040da4fc78bc23f163ed876889af013406b42fb8a421b2217cc2fb09ae0be27e1c7bb0e7d3f0628d82c48df718a437d4fbf87be120c22c4fb782de05d44e34eb99f6e362c6f882df1d712f5e5eb8bd509062f8a7dcc2e505b637427dbcfb71b020b946f34fb785b20b6c6a84fb59f6a0b9416d8de89f6b37d416f8eba97af11fc2448bd69b3f367c70c82e51dc1105e6cd8e1305ca3b7201dc4170b4e00ec1ec4fb38b4616ac36045038a06120c2a44fb1907a20fc18682ad08ae13342a44e578a2a131415885b1014a029c05083d701061e4c0a746f78cea1bda3e3c4890f8d337666e81e503b607bc6634cdd9cae07ac0ea8cdc9caf395c665472f94d61cbc57345678926159a72ec4b91cb93ebe1128dbc9f573734710823d1bbd3af61708daa84df09bc7dd4ea3813e1502737ce6f1d4608ec11e8e051e9a3bd272bc1df1b5936f614e8dbc9cab08140d04deb96ca2e9c1608b889bc705641fb83831f5536167648e55047e379a6becd7d1b0a3a3c11d8de89b0b08f411f8dd09afb395c72282411b7d352e6be8d851bd60ba46a54d8585ce0b946c24d7d9d7a35f41758de29f571e2c26183649f53143c3a247fb8cea1fea7d3c5450a913e962c085ee9f470b4432486470e151bde35083bb0ded3e8601f84c4902f18a41ef842d102e1bfa05ec77d01793e7e7a685a3043502f605e81669f3b0e543874f9b82ca1df4271813702ce131404a803f004d3c5e04a80d888271c2c209870c8fd7031c3c2c107014a1e123e4c1cb04351f1e1e383df0a861f2478b87c70f8a1dac3f584010d2a15227ccc6cf0e9d370e1208dc29f2b16143384f93824e3e3e3a5825d1eed1df60998164833702943be41618706049c1fb81590f1e066c0b04f898bc201a4400c73d10013e1e216845a9f0b14fc386480b826e202a798c0c502cd1f6624c85648e9313fc28489d48e6f3cc435246a3893a15921fbc12707ed16f62de8010899710dc2a043f787060bda143c233046e0a1c36e871087e712b41f987d30fb2179c1d387371046051c1fb86a28983032408343f58dfa0eec35243f3895a132c26083f5028e1d2439b83a7105a0fca1fac3f507fa0e9c41086a28b9719dc33a8b8e8833151c25f440b8832102c27b45c98b96172427b492f858224ba3a7c74f0a913e0e09282f69f0319642a38aa29ef30f1c25e41918d4206442a4425d84ba21027bbc38505ed0f46043834d02623c6a02dc3d100b51d3e3a787e89eeb00540454f678d9e0e2437c4f6585b60da23c0c0510f013d86010801701550fce1f986a29ebf13d40b44f518cea1a827a7c1bb04313d0e302858a9e7f19dc19586a29e7703340b143ef87de13da3e4c5471e2e1f2425d4f318f7a20aa796c32b0d413c961f284709e47) (ReplayFast.packedGroup 6 0xf4403b888f0f2908be5b1806f179610e419c901d045e22745f98659152617d45ee422f867233745f98b870cee049c2ff85d3045e2e621f2c3e5092e407a44ec34d19f920467f283bf1cad1f361d184579d8a365c16f8e0480df3e0422b806e8f5b1f742e9445782e21eb2037cf81113a044c58c806f11a910f62a78159102101be0898f2100de1b5439082f11f52159427084f908f61c2431389d713ca279c21683df0a8e0f1c22b843d0f9a18642f38a630de101be0898f2113ae27944f88509085a11f41ef837f00de3c844eb85090fa63e844f38547078e2b4a7d0c8210cea3c844eb85090a1e26b419c86a10c9a0ac258cc11311aa044c4e08f2113ae416c4f383c70a8e1f6439089f10e923fe441c85e715a712ec32c89ac913b3e043d6c11313951dae3b584008eeb1dd43d648058aee18ea2d6c50f05610cce19f83331631149e2878fa11009044e0b68112883f16b42d1841e82272e540898419867e2cca089c1130a4e1b5439087d90e8a3ea42b284e108f61c243138b33178a10645e041138226149a44dc21106b9149e0ad902c82273c84091850d0a9e226c44e8bb317a6044c33a86cf07162f147fb850f031a20e441d883f08f612643e287dd17821a8421683df0c9a1ef4157852715a5044e1e38547095a0564091850d0a9e19d4089505d8d161c2282dc49903193c9e7938232a0b319dc19886a0a0af168c2f74cdd86e2337282acb0f053e2b82039c073004d414e05080a50f85204636788111ff13e06347805a80e71f0c0de807301860fac02e4419885a14347c086590232134c20c8457205f0c343eb4cdd86ee2dc2347c16d13d5160e2c185890d1e40ba2c3c5830782161c1e18cdc954713fc5514c9b812a013406a45b598a630ac16f8c9a808301042da5051844a39da827c3c7137d41265d18bdb0bb64102089c6cf07163fdc41c883b0bce044a820c6750d9e0e2c3ab441b883617da02cc6d9046d002e0e181c500b2002a402c50f056220147fd47f7a0924102207c40f0fed118e2318540a09b013404449e99b4e04fc68949db93d20f1c4ed504b89fe14344f35049828205146604135862e0c7c09a82d48b6316c401f8f68a08f3ed46c68d53208b0b646c1504389ba1502820cd8d027e33fa5ecc4ff0a122f62819c42d08fe18a47d886fc9a0f11fc7d340bf817e341a0d3c5b3034d193e2b5864e9e1f0cfc7c045f58bb6151c1e385f499e30894728480d8a0a151432c86548f2f046432c8418878b0e2c3fd405b878a016c5e585050a8a1e6c09684390d2220342a487ed0fba1e5c5bd86771666256419585d3203a2f12406c489091a2ecc3b1894880b70f144e58bcb00b62ecc8208b7b0a0a15142448549024a19dc3f48445113e2ccc8198bc51f360dac17b8b948f2f33c45ca405b878a2f2c4e5904316f60ccc33b8505113e2ccc7c08bc500b615ac326879710560ab47d38f0f08fe25245e0827d0142031c4065043878a2f2c4e59041827215140bc816502c625245ca80c719e240fe23f8bc099e314141b5839b19e22f4a80bc2f717491a767c7893c87ef031c0b143c59796292c4a783f7202e0f14326903f1796253c52583f7202e1a741e2c5050a8a2ecc24485490fda04c421c8655178a0f147f2503d82e6252280bcbcb1496253c1fb8691202d32de1e887328fbf109465b842287ef2dec1fb8bb30fbe193481e903f87262f1281ecb7b07ee3e4e5d9867720662cca3efc5050a8a3e4a1fbc51f07ee19341588bc50d3b196459943f78cee1414599832b0d42208422283f717290f1628a902b078a1f7c34e81530bb60d34543501782e60f4439989489f2712242a487ed0fba19dc3508f2d86562cca4a7cbcb149605bc4e5481f8fce2a4a40cc6771e59136633a84d88cab12241e3881f0a91193e40c84c889b312243a744bd8106147c03b8794880f0cac2034431a02e2daa217cb8517463e4c5ae43e797022e6c7c98b3e87c712244a743e18d42297c326839287b7196425f422f87b60bda08bc3e7203d044e25e8117022608bc26c84bb085e10c41f183e10caa193c008503ba0561f7c0a750398f2605527e6c339068a26925bac37706e22dd2519cfcd1466290a81bc2ab055229aa81acf011b3612e477c50338bfe0cac5bd5031846e15e40d4502f878212c427b44cb804212d4265502d93963bc6525816b12911e4628a87908beb13fc2fa4ec194be05d45f9427184ea09c43884d939d82364c1718ef0a0573f9428a9029900a0ac23c9c4e30f25409e27084f50d1627b2812c4db09d2053a7d5cfab204a090411d8e84a04b3ac411f8e4e9d5f3abc781823d1d05408e09581109ee3136c27481508ef713843bd4f11825e0172399c51f01061ccc78841a39ee2068c2d986f0863b139c25982d506391ca626f8728a0430f9c02e4fef81063fbc7f34a3386e228ca80fc4270842169c7b4501d8a2a19ba80dcb5b02fa24827ffc04d006e02324acc51f029e0544043835691d723ac0b8817d14b923ae475817512b1174e27f85d2944b3ffc0b8817d14493ffe491817511bd104628f8fe50822053a3dfcff90d9e0b04353c83909860da2117c4ad0a8e1efa0aec22f080101be33a84c702ba3ffa036c06d000201ba34fc69f099e1a9a80cc821049a3fe22fac5f50d4d101e33b840707ed405e5f08b8f17ee19dc2ff50158262)))) (q (q (ReplayFast.packedGroup 6 0x58a7f9c6d51fe61c22801c301059d3f668018e3582ee05b446e4a25944a0b9416f8ebe944b364416c8d869447074c0f18e3493472894511891902e62cc249dc9ab118e05f44d147dfa0da1f7c254492f927624bc49148d391a625c47ec89c8a0db147428c84a8a0d7007401080d8a0d32f445fc871917f9419e8338bd30e2a2f2a833c7170e362fea832c2cf021e053a0b0cb6302c22e92831cf730e9a3f2c2b881869f87164c1fe806d1f860f2a830cb1d15e606b453b443f878e10fa793c5570466184c13184e91e4d417e2c785bf07fe178282bc59303060f2c3da8760a09f3fcc7af504981e602540449023004d3f862ab8fe0a06f405c64c445b898e093422d50338a1a0d1435050318a421b127ffcfff05aa0084818502f809209440da4df39ba637cc0ed8daea05b35341718df693c708bc4db46138c2608d24edc9db13c536ae6d58ee905ca3892814c68b0e21116e22e845b09a620d27bcc0c71ef11bf637e830f08bd3ffe00b80151f173e2c11b4de3859e0b4400e858103952dd67a88bca94672dd45194bd98a0a2f625dac4fd1bc5142e0798ffe80ef147c03b43f38a160fca40bc47d102d1c3e5da870e8d93252438c89648d031a04364501f99be08821e9cf6307a606a280bc4b509660b4a58dcb1b1765144e28e86c68563144c15843db8a0a0f6a199c33313460cac4d8500f86720d144d34b6f870e2dba1f6c3ed0c753e862438bae9ea32ecc24789489e5b196440c43db8a860f6a18cc553063118fe31f85ee9e4b1ed43ff4491886612447924ec1844a099a66ec39904e20c7a16bc4e9025e0b5a1f4c3e909ed2f362a2903297432e441c18b7695ef19347a84a71814e1efc57b87bf14e12e760dd82169637120c5e04af780b62eea538c55915ed0d1e1a38983067a268a1a3c33f068e29c2546c02d0b3606724c2c1c720ae2f3437847bf930a2a340ba806f0f7e0cc419c80a716351efe5468985173a33740ba806f02b61efc7e08ba517f622e47fc86751cae20ec3d68ec08f7f2e845f38beb173e146c0ac87bf202a2e0a66ec175151a3f6c7964b9d82ea01bc5468b4b1f822d8a58dcb4916362a3e28d9014951b05d40b6806f014e27824efc1bd00b924864ce829f13251e961bb89208ed31e943b444c5a05213124c2c9df130a05d45468fc100de2a3a546c06f014e2a324efc9df130a05d41a18cdd0bb614240378fa120822e747e08b9e9f4305d40378fa11f822faa7d0c17517f52e861b8837f00de2e823abc6750ead277e4c2817500de3f6c053817517cd26164ef855902da3e8403780a713093e860b68cdd07e21a444ef85f70ab2176c1a1806f014e02941ae81a1134e26340c58df2937b413c4de4f9386720d0c1a2897e99bb3e4c66e8f211f8215640378bd49f2705d4796c06f1d89101e27f8659080d3b160538be6973b029c5ce4b7586fe2dd266ec9df1e4215640b6806f014e27423c1c6590cea1e0c7fc4bdb854a2a4a4efc17500de05b405389de960f06f481045f18b4e17c257bc06f17752b4e1c38b06952305bc4e24535867a14d253cc04d004d29d62258d0a933f12740c6492186f62bda1e9c3d309910aae155903711f5208e13882b8887b0f1c21e87e388fa1f8a337c1bb0d160e6418f45358bb61a7a25bc6cb06b112563b8869e88cb124c2b0442f8a361582208c2091ea50646282819087cf08442fb438f88ca13da117c33106720d144cf406f80de08bc28d86cb154a0e3c1f38bc4871f0f9c037822f0a3610e41c78fdb082219bc2178bf6882301bc117851b0d962a941178f2107ce12521c7c3e700de08bc28d84390262104481d838f00de08bc21c851b0262104481d83e702b612dc80a900e896f01bc11784390a3604c4208903b07ce3f6c5fb8a9117b61424824438f86720e3c80a817112411046037813107ce08bc28d85611e42104424ac17112b50e3e1a1833914e907261c781c887cf0f9c24a8ec507ce12545cc8822892b01bc11781310a3612541918150892b0f9c037822f0a36158425b8495093214d224ac06f02620f9c117851b0ac210e441184a308a605441a68b330cb21252411c22f07ce12dc80585358cea151c256854f16662f045ca85d3085a056429a44b799ba0f9c5e9443da05e2b4a218c17112c90f9e1f3833106722c7c037822f0a360f9c1a183390862405453c443187ce100619c882287cf01bc117851b0ac23cb424c843107ce19642a384ad16aa10b421e8b2a87cf01bc1178cdd0a361584796849f08020f9a218c06f045e337428d85611e5a127c20084b70861208e0b8892487cf13fc25b84310b961a8441185e707ce3e061e38ad288033374037822f0a36158423d8f2d093e126480a8f810cb213fc59f8b6b16aa29e41e3867507be176c20088290d493e06037822f19ba146c2b08f2d093e405427f8f810cea1a844108823049a179c7fc8ad3078e2e6a7c0cbe10bea2a5a796ccdd09fe05c44b289250cea19643508821049a3fe449e4ec59f262dea66ec22f1fb601ba5cccf2d16f512565438bc10bea12545d9422f845e2c660b88bca95a713fc2a384ba95330d3453b4a6397da18d4587488f85820b443758ebe845f08bc4ae43d182622a62117cb6300de08bc348873300de2f2c11783d110220ce4041851f029e2fcc66e8121111e19dc2e98821088a405a447c51f0106) (q (ReplayFast.packedGroup 6 0x1dc11980a705422d4c5b28af3167a2d2433a862907be10b437e42a18f360dac0668b81171a4074150812d02c602b427d84a116ae2d342dc8b408943150c27d8b81025a058c056879b06d619d42508b45167612243a786cf164d12862508aef15da16e623f8ff10fde3e9a250c83512622ce2150cb4716be2d6c5a88af10cea2f32119c0cd170204b40b182331e2e01340a78515203508ce03b820d0de60aac5c080cd0f3604b40b18f17009a05340a7832309f208cc5a98b6515e62cf41fa85db15320e82119c323019a2e343798b810f360dac2a183a102fa245c1a6891f124e0a847fc4077970204b403b8162841b08cc10682ab170204b40b1809500ee2d0c3bf817d1236029c13e80f3210602940a6902509420d5a03bc76300ee3c5a106c23302fa08cc1558b810f3616e41cd888b12522d645b680a71cae08322dcc233124a04b40b1809507e20aac5c080a704fa03cc3d89083014a0534812835709422d645b6820d969e08345b044a18aae1b542a084370af215fc2f781a90f9108ce5c080cd0aae22245b3877f0466248c053827d03361b54205d0231f1a132a119c0cd05562d94096877f12b22cf458e833102c602545798b8116a6155c07082a3090a102c2dc8f1700260134812823314561282119cb3d16522bcc2ab80ab0daa2ab41198541044a111c7258ce7042239e22dccb8101c204b40b187c50299102e4ac8b3d16ca0d5c5cb8a7720c23dc43bd8e370bb6102c71c42ab9702033409681630a42053c02682ab10922d9c2dc908b1e2d2126155812d02c6212484580c516e624a2424c12d02c614840a7804d17023c5c0968521104b053c281c0f302c50aae0dc879b0de60aac1d042a1907e2104156834b0a060ee457682a114e50aae412812d1702058c06282ab165a0f760be891e85572ccc4128719025a058c06280cb0f3614840a7804d05020d4c19181b9015a0dac2ab80371092148401384b520460b442bd85810cfa293427b842b05560f741dc87a7098e11642438924904b03345b145b9819a2e045a98889025a0a041a98521029e06e40b180a70ec603142dc8e5716922cf44128b9720c22d6c1e3847d1c7d21260be8848971b1c6438b8b64970f05f448d4b8582fa24a25c0c0cd16c604b40b18b8116652e0e0be89269703031c0be892496f704b40b185210502053c1a9850a96e705f459b40cd819a3f6c5b54aa58d96146c55240cd825a058c11880cd00ee3c848058f17025a40144ac4b1f82c6155c00f80230b06401406c40cd885e2c7c24980cc963f2d543cd86cb0e2608c45b4851b163e21041a5883d061a10bc23d812d02c602b41b58b33167e16e41ef892508ba18a457a900511220cc48008aae963f0dac7fb86cf1655128e217851b0b720334251444f809a00dc82440cd825a058c0668f790a36113c0a748358a0618a43f484c7049a20d47fa4a7f8fa6131c3f14a318d821b1466f83548e1f18d47c2870e936b302467b49318e320df45e6489196f624c45c389b512622e1c5bd907f16e628c458f8931170e2dec53f8b8d0e36224405387631cae2e0c5c0880d170929fe5c78405170a14845b98a31025a058c4988b8716f640cc53f90a9014e1d8c2dc80a5018e03145c18bd707aa185415c8b81078e3a92854c931170e41fc5bd5033971e2dcc518812d06a60a025c7c931215e2e1a4dac17b13692dce49890a9170d24c65bd8b1f216626d48588b7b163e42cc4da8b73171e0bc439086a312612dce5b98231171a19d45bd8717216626d419b8ff910761f7481990890c9a16b45c250b396f6146c3658fdb04621c4c5c78b8d06722dcc7fc883b0fba2a948448b84926305dc49850b182da28c2857c9b502f62dea856c60f086d41fe0be8930a073151423f907e80f7148405080a5207201ec0958280a1571c4c36550a982ea2dea37fc3890c521b3c37f50a7842217ca852c1b51f8a177a673ce7107fa339a1fac37d0c521c5c33a83f49e370e7406987110a7e11e4279816894df021c78d412f825e29ba551c659067e2a8a851c14f041e0542850c5471545427e437806f112d42762fb82111053084c0a640639052018a84dca27147e0b0451850998552214a84bc06f17a142561558ac321272a1c1538948a1170e743cd4a2b8aaa110c36a85409287238c037894292670ce419289329427027406c47a58f4a422c515836f1425422e1b6837514291c062aa87011e16422c2a040678f761cfc0335091825e014a3d2c3710f492be657d8a1707062be2847d08d02c60e7a846c131025a0e7a16bc12b05ad422e3068461086d422633a85d2a10f18a456d50858c263eec384508381ea058a840c02b0b220ff425c83cd1e4a178a77ccef91c2616647034ef98b42166c77c431b82620c6a353c2c10d4e1d2a83ec8391076210426182c306960d9483e82f8a0ff18a42168fb10df541f612383b885e31544178872109b613842718ff302c5116e22d87e8831f063c3a5507b8b461b0a83cc13902c9318625884b30a7614f463050698b4e0f6221dc43b07f60f2a205c40b0bed2fc65e08bed0e322fc2833d06720d141de5b68b370e362d9a7e7cfcf033941d65d88485177d005600d8015011141ce2cf82eb006206722cac595033941c60e8819ca0df19e4093851182b21b3c16085108f8b013478b443f8f8a10fa836c12f0182) (ReplayFast.packedGroup 6 0x8cc3af876302f62632106c13902ca0dac0b180ad07ee0f7456d81ad08fe0834263830d0fd220f47d384cf179a1be43678a9c841b10b423f8545035a3e1c22c8629099a134c7cc8a9c81bb033406e820d15ca2ae456c850502720fd40b183f715861fa40568add098e3fc4566817b0ec6265a106c0cd0cea083455f8ab315760f7409c8a9d07ee2b0c4988abc841b08341b5838902ca3cc409c8a9a841b033457081ad0d9e3fdc41f82ad0a0a0fd455a813902c60fdc56180ad159e08340bd8ac50ec626321fac1ad1f4e11fc24483f5158e1d8c561817b131d0fd613e83f7027204cc43f819a81bb037417781ad0d2d037617780cd15ca1bf42888996819b06b406e83f50fa60334118872f15ce2ba434bc6fd13262abc0928f8f158103361fa87d30d2e08c4390861515d22b9c5618077064a04b40b180ad154a146c2b0847b019a0fc40d68adf09464224249882115b6131c12683df104e08e230ac9930c2a2b0a34bc3f51586241434b817713251f4e06e8ab68e5f1c8435182f087eb0d0c1188a0d15ce06b45384343958624140b88a0c845b1b544c240dd81ba2ba439086d5000e2b0c1a181ad045a1efc506422d81ba2ba47ed87210daa001c116434387ea1dfc1a143f586863f6c561823113290d0e1188aea81bb03741a1899307ea05b456143f5a00a28321a1d005141a0d0c1fa81310a36054224cc1d11d2d0fd606683f10462146c3978ac3026206b4191814f07ea29c4284904102e2240a1facac3202205c448343438262146c151c34d02a1037606e87d315862a841a18993057619d455081ad0a3604c421780cd07e21424557890506720a8c1fa849315aa40ec2ff8ade87eb1a44379908702ae2b6c74d83f5069a1cba1a1c6911e4203342848993151e10bc535872f09320d0c1fa8ada81bb2b0c118883701ba20dc0d6888314e22832441ce35106f2b0c5508177046203341be81ad15822b9c48286cf1ff219d41a28f7910762b6c55787dd102e422456a899f15bd097612e827f824a0b0413f4805823219641f947f3810e334a3a1ccd3057103363a187d31fb603323e9c23115cd03365618acb0eee1d0c3e98559035a2b545608adf15d201bc7fc8a0d10761f74066833921111f4e55287428bb705942ed81628e871d0c56547cf873a3cc23c6c27b04f2059a3b5cf6b03051d0e56189931e4218560bb8904835b06b457486150e2e2b0a317c1390d0620da30ac61515cd0e9e1d387d31f0112de3028805180d06b656186d5035a1c4c25b874509c21f943a287d90d46136c2a880a1215a150225bc1ad0e261b542a884b70e8a0bc426d85410886159225bc1ad0e2612da30ac78d0359057627e83c708fa0f7c0ae426d84da18f20d6c62f149a2b8430a81ad0e862b0c38c888500f51d0e570861515861c640be89088c5f2b8456186150e321d0a30acac315c215540d687130e362b9c33f861d19ee1854506839b0c5e40c43b3c17b132518be5608ab711061c6c57381ad0e263db455782c1064a323c306819f02f6171c17d89928c2b05d457045cf8f9e1a543b5446f8d0a0b4212cce3903ca38b2116cfd9158506b611687f30cfe155412c8a6b0c3a33dc3b383510a4229a431782b9158618545508ab7035a31641cf908d02c613dc30685cf08de18ea317c22d0ece1c4c3f9852119ee1b5433f85550c6618bc53986c10de2168c6038883050a12cc08f4a739106067a534c28b1fa11d9e4c98767045928ae6408c3103aa31623f9c7130fe60b2c11647f395862b8438c8ae88a1704b40b1850b029d14460bd8ac2845b09641ae8ae715861c6c38986cb15c1051e1168146896f1b2c7ec4259896e29a4288834f158609643f98a2b0e2e41e45084a2ba0f2283a12cc4b714d214441a6834f158609643f9816d132d0966561871704b1144628890ab14d114461ac878d14d10dde33c812706ee14422b6c2c10ad912de5348a2b0e2612dc5618a2b069a2b9c38b8993158605b4574839b1419265606e899494d328ac526cac315c21c6c5734a2b86a6264c3b3c231158605ec570475f8ece120c3af4767959211fc562474382f6265a12cc16d132903760b68a0e8173096402480dd01721d0c3b345dd8b260fe41e58f250bb9287e5828b0f0e361c6458a8cf7162d103e225840e925316fc2f08fc501b9039601f8a691065019e022802f0b320fec21d80e500cd249e0c28093008a1c9a491c77b05f5247e372891b9066245e22185409117077c445427381ea09cc15b488b8b7e0ff42cc8fc703050d6e019835a9113011c2df81df036d0226027814901112126122883582060aea3f7c2790fc91f262d383d7807e0f5c2b58f688f63084415e45e38bc62004035474f8c920b52398c4b90066042e085864305c61cc237ec79b1986176e06283a08b730204669452f84fa066a294d02b07a9128628e8a1e88bb00dc045445b94fe2ed21eec0c50f110aae40584f685430f7c242845c8467116c1b3420d8e2a141424182331f7e131c18687e9107a15242958ff680ef2ccc1558b81019a04b40b180ad0f360dac03b908b200a03144ac820d170a2d9a106cb8d041a2e0c1ee8b87090608cc7df830d107a05f47fc89168467141433a852f0a521d3a106cb8d16ca248c58e8b2906621d2c420834b20022ab203bc2ab170203340968163015a1e6c1b5820d171a))) (q (ReplayFast.packedGroup 6 0x300c0238fcb0362170463a8217181a094462f82bb01c2040c2b84217980631ac2ca82170576317a10bcc030536085c1fd85fb08ce055c3bf80eb11e90fee6018c6b09ca136c636842107f603bc47c459581c203dc2b8c06907f631b21c3c57118be16540d88049070d16561288386836709140d981b10b82012463a828f181915c607f8213056e091413c81b30b8231d22b4cc6f0b7e1ebc7e5804918060e1e43c8c0c80d712cc25a82d480771d743ed875b0e7a0744257803f070e31bc01d906918060fc40168047028a01aa1c3c4af007e16fc2f085df07e21a646848c7684c3098425782f4800312bc00082f58b42166c635881d18e1000600087610eaa139c19184e903560c7c0c38261a0e200260188c168003139c19184e903560c7c0c38c6705ea074425780090e9a1d4c00087af036e31bc2b49071006a00b4635803b180500060e884af0002011c838859518061684637803b18d5061e16c901718c5002663382f503a214f429d800903663f2c1228261180630343e986388013319c17a84e7064613a40d5831f03a215c443f8c63030e3df400481b106de0e1c2748165145921fe273832309d206ac18f901685a712d41694879806e12c425a809514f1219e26d904290cb04440134341868229ea430c48f17a9217e257854090b7390c78281df1a2911ae2a984e508d6150242cc39f20ba0e9206ac01d0042035242bc5a50ce1213e2458be685130c441448de2906f0d3c16843cd87fa0f32417cb6303162a4a146c09501ee119c02a828c904f1e9457c4817805e415a3f6c02f1f851cc61c1906e8b3b1674398415d8a8e05721bbc32506ed166634590848877166421d465f85c2197a288c5450a210c3e25a830e8fd30c04168463981e6326a03cc13b00f1161e2c382fe893318e417f44518a7620ba1a3c45105fd0c763458cdc861f13a418e42a189fe3cb212ccf93068d01e603c8b0683930dfc0e441ed861e0a820f4c14300d5077616f82e31c49075e0f484991be6075c0ee8dda83d307b412c81e103d238ba0f6cdaf1b5a07b46da4499839e075424c47d38aae150427481648ebf0b8c16f8e168ea33b2c1758de68e5b11fc4aa46f99e1a335a36fc4e90a811a7e28f807f029d12b631a8f1a874f13fc256854b07be0e9a2c1c06f115914ce29988988a9313843f243a98a920ea41d98ea08a933a641d68ed489a705ec437429781ae0a5a17fc2ff11290d6e0ba88a085ff134444f835b05fe1a7c2a480e102ee1b7c43b886109a6147c2c146df913e13441ad82ff0d3e21e4268835b0a2e227c2a4817701c2134c2c188628a9313441ad82ff0a911a7e0b8854990a63fa445c42ff86b6227c268854905fe1a7c28f85830d2d1a7e0bd86de85ff15242848505113e1c6c1ad88b114e2029c17f87511a0e22ba17fc0a70a0a1c6c1df8fe501060bfc7f385d90df20ce439687ed0fba1a7c35286590cee2232396cfa706ce22aa37cc07710d51526284889f0e360d6c26888b102f605d437c854910ae1cb480286cf06e6029c42d903910bd1be626986968dbf05f442245838046007c2ab812d0f36058c2c1839d01b1152628f90151fdd10b63a286df1fc10d6e44f84d1085a15243af88bb06b61be23afc549077e3f9444f842d117222c426886cd0a0a1d44683817b02fa217c05388448ea31fa41268ff902f61cb67f188668d9b22f438d88b88a9322cc453842d113e14245ec88b10d9a1c6c2a184830a921fa41268ff91fc622fa366c42d1171142626888bc88b305ec431442d913e3f8c3a88fe10d9a1344458854b077e229c45e88bf07be142438b83731ff219d441d883d107e1f74186872d014e22bc216847d102e116444380ad200a058c448812120b21ef432684ad1fd622ca396c85302ee218c28d872c8ea33f8c2ac889f09a221e445e88bf0e2e01bc457816d10c63f040b888528e5b04b458f46f982f6219234bc17502fa211a32ac0c5198518be0bc8898851b0a3406c451189f619521b8c3711a960b74170902c89a3134444f450782e2213a268c4d1046222e2268c4d102ea21e2268cfe309a2218c2ab8fdd025a1e6c0b183a1018a05f442944d38272008c00f900501b2058a268c23102f622e2266c34f0c5d131e1cd861c87eb0b041b68eb686e3352c67082db05be37da1adc3bf1fc90bfe23d8fdf11450bf6589836f175109961b88bac84bb03b41ff806c846716441fe835a841b08c458a414789fa051c5da417f9f6a363206ec0a701b904ce1c2867904ba1d2a06ecae901ba0834099823305de03340d68679070a1d2c41d82c302fe1bf41fa417f835a0bbc0ad80e1098e133c132817f0dfa2632132c6fd131d05fe2a282c10e9620fc156883d061a20ec16183850cf211fc2168d071f6213442668b2105fa0bfc22c817f064e09943968750899f01dc4c444c7835a1d2c41f82ad10760b0c1c286790a0e09fc5548d07154d08ce17780cd157e1bf4288898a8267083413e83f7018e04cc0b3836b098e08cc440819a898f0fdc099827d110a066a119c3f7025a03340d686790e9620ec161823307eb264413f8aac846708cc2a28ad484670fdc099812d09e6031c13e823310b2066a119c1ad0e9620fc15685070a9211ec23983c30335083644880cd15d22b8409c8163015a2b0c1fb83dd019a06b41068ad7153e2b3c202862915a2) (q (ReplayFast.packedGroup 6 0x209c0f38381071a28d20f3cb6f14590796273904e83c719143f441e191a607840bd816d11d907864a3816f11c507562bb8c0a83a715542a9815683a3199c32541cb81ea3c5a0dbcb0f160a1c6c58a41b18a3a1082015c04703060ffc015800c833b1b6c36e82851f39014602885f6833337e416d8dec830f0b045bc4155867e046432c8d8e82870b946f24049809216fc12890a481fb0a0c31e4041984632ac25c8ca680630c442e8828b039500060008c2d006206940008c2d006200e47b18c7701fa31ac63784af09ce136c7a98209182e319436384b905d21a645af4031800230b40208c65006200ee1058f52806331bc01d8c5f180607bc0008c2d0082319401e80311ea606a47b1874703e6305c2c68c7718d6315411985bf1e4a1782020cc03000230b427484db0646305c0a9814302aa31bc01e804100623d8c4d282e918ed05560008f7f185903be27484db02a9010625784e509b61094213844b008100ee0008c2d01de3dbc01d8c03000230b40778c17005607340f88203040e31546328c6f008e16fc07e8c6b07fa07a439c8f73036e0bbc1798f3918c503f60008747185903be63b8001185a03bc632820301fa3d1463740fd982e000461680ef18ca080c79b8c6b097200ec27484db029e139426d803b0bb210946018c6b07fa12bc09f89d481df00ec6018c170056000461684af09d2136c191814302a603bc0e681f1040e315463780470b7e164434c908118d61cac1f885e281df00ec6018143000230b42578f3718d612e44f3403b8002395461640358d220d5a016c5bf205d0026071815f11dd00162e380ee8003000463284e509b6001401a802d001207340c38c0303d6074c6378c550d7617dc2e682bd093e17c42104009801200ea028c5a7084100ee01680050002319402882bd041e300c108803b18dd014626d81030ac100ee028859f000a000463282bd057607dc0cc824518aa1dac0ce4031895e00c2016c00118ca00140d881f718aa08446378187180601442cf802d01fa06640ce87531ee6060c122875b0e7a011c01d82ba836300d407e8187180600b4028859f000a000463286ed033231c40ce87530eb61d747b9873d0fb606c462a81d118de09cc6068045057a00ee0708103007601a20e8c53d09ce1aec41187248363011c0d88c6f0d7617dc15e83f101c201a20d8d05f030621246364187800a0004632820f020b03fc15e40fd81fa073401a80050002319429e84e70d761c9415c82bd04e231540e980ff180503f60e68c6f03aa07ac62a8c0300a2305c175800509d209cc07f8163134500d6028864d0a7a1bc401a81b1030e31e4028864d000a000463284e709d2136c83386c11f6608443d882b903a231d40f0810501fa300c606816303c6319c37a83b11fad078e028859f000a000463284b30fd227cc6318c5505c2074c7e741e198ea00140008c6500a2193426d84e718f2061c0d890670d82084415c853b09ca31b42388bf108aa303478a80f904ee31546018c6703a60ec42ad8a8483a318142e38c07214e0b1c31b41b198f201442cf864d000a0004632853d0966139c384870b0fd209e463182e10de200d415c81cd0422067463787590d2a3d7432f418789b61d12086c3fd102d014663b80050002319425984b509ca13a426d8c1700a2043463782d518c60b7c0c3810301fe31b42138c03029e0ffc09f89a4830f13a44d1816500ee058c49d8277027e0adc1078c02821b12cc25785a50d6a19c2028c4db0dd61d12002cc5f000a31dc3778c710482061a002cc5f00023194086824118e206c40e681e5039e078c6378c5518061734028800510f203bc18482948363066401a859f000231940ce87591eba12bc40e8c6b0966305c25c8663165e190c3768c6318f21fa41d78c66821b000463281ad18f206640f0810d0d7631ba0ccc4b3096a0b8416a8c62821b317c0e88a6b000231942cf81990ea63dcc0f08c6f042a07fc6018c55008e079c177810d0362093c63341e798ca13a426d814f06b107862cf8c5f03a206643ae87db0e6a1d647ae81ad18f21bb463884af0c36187c2b785730872178433183f1078e342c63541d18002319456181e5039e078c6378c551806014418483ad18cd04367b98a6b035a31945ff84ab095e0bbc1a683011f9626245558ab118c617142e1850120c6043439b40ef896612c42d18f42806b12bc01a881d18d50196302863a80770ffc636403187e20ff41ff8c6b14ea31b2000cc1702820c8c7b8800118aa00c460187810076000462a80311806317c0f0897f040201943778c7104822622018cc170076000462a8323095e13a426d805f03ce050c0a9897f135200c463b907309721d6c635873d00ca07ec62f84af007e41a420783f118da03bc036406598ee0c8c27384db18de1b1c34c89ae806300ec26d832309d2017c0a98c170286079c4bf8031000231540c486ef18e22a343ad87b90e7a0744606804501c601920e8cc7100be14f429d84b1096a139426d8055012a009c01f8c6b087631b4146861703a23c54637842507fa26920e8c4b3096212bc110901f10ad06ce0bd8175099e28020c3c1ad0dd631e201dc2e5182d000619181ab00020c3c0c34001895e0bd400082f318c612cc17782d28003098401d8c6b006a1d6c39e87531ee600040e881ab064606242b481b3070e) (ReplayFast.packedGroup 6 0x17fc59545fb868a2fac5a58b9f06e63fe4099884111220d2c80283b9053e2c222fcc18d114605dc4b289250cea3c3c2d6895a831b3f844f889c1135a0dcc7fc8339107621043ee834b211240044f388d5101e06320ddc8a70e2629c430b8f210e421a442ac8265112a289c2b38a3f14ae143433a87fb0d9e04cc78788410eae224452f834b0bb217e42fd83b9037618aa452c16d1149229e2ac8713112a228c03788a582ee23ba451c17712a522564bd806f13c1223e1a5900090af1c8438980cd104e215c4f88177111b029c4b2488382da23ca42bc857068a05dc053888192b624f47fc883b0fba21fe844892490af215c430c2a913820dcc7fc884106960ee419c89ac90af029c46a484982e225ea413c6eb0b59208e1c58934903b05dc47946658cca25c240cd00902c9205e40b817702e225f240bc8d702da23c2331c663118118fe77d8e09047e39ca032c5a3180e171c31f80648fc71a644ae47698ed2122423f8bae879b00bc1e647c5814e065a3dcc0f30f891ebe5eb8bdd17ce11f45f647a5821e0b3a3cacb17161e1c64582447387820f0c239478180363dd23b5c017059d1b36366889e8ed32ec423e8bbe8ebb132c0cd46c98d9225723adc94912c61c6c4ae45ab8b5641ea357c1a70eaa10365438a930e362a520d3ca8715261c6454b405387122f3a027c04f00a500e601c81a681131abc35f8089081a023a3acc67f19de09e4385475599ee09e430e43e387c625723a9c55703c112b625681e08e9b09642b4833b139903a607180e900051cf6309870c8e6f05940f042ab8aae0aaa39ac80b02c51cb6273853d0e111cae84c889e8707049c1c1408f811a023c29090908dff05ac52546e987f20f2c7928c568db705ec4a443e387c61a9e24688608d331cb44a943e387c6254a343c30306a9177630b85dc8bc31a1c52545a99f9a2762197c5a9065e17821bcc37917520db45c5468d8f1a11e2231c6d508c5061e0c38b928d0f425c5dd4665938a01bc4e6466391ae01bc46845e3974e178c588465f91ce05dc4ba43f586e62382132c65f07ea09945e9465f9496299c1b98a3e87eb0dfc1c58b9484e30f7409c8466849f0fd4127823b04e1192e538897083b307646dd4643851a0532129c66504a6343229acbc10c522c12031c0630a6918ae14f8a1a8c033a5416f8de08b0f0bfc06385868b830a7c489425b8c02011c2e0825b036a1da431545cf8af63e9221ec43d0b9e1f8a123c247104118f615489648c3f0cc43b890588acf1c8453342af8a1e0efc17f8347055e1ba42b345478d9e187a1e6c593079914de0ef905e813703f404d42178e42085a0e8c67d03a1114629b8450887f151c21f456d864a223a1c1c3830ad90e061c0907c8c5b15547f942d789de0b5a231c55308c5187e1c286a6822704f408945c38cfe409a17ec5c305f902e604980b884bf097c316461b82322a8a30bc339068a25aa2fdc7471ff506ee0dd82b5043517c61ce819c88272ff41b98baa87d3154c34683e8833b067420945e3844a2b8a2f0c337163911ce23982fe8bbb28a419b897c8ba30dcc1bf8a4086f30de41b98b7081a304b406881628b9b1794400806c8b8b138c27a86c08b870df41b98afc8b77015c27b431b8d060c6a123c4450f32091a256c39d095a1df417f849e895b0e7425680d31ebd0fbe00e812b07dd16ce2dd85dc8b5326ac19289b2848f0be412383648b43120c4eb459f94a6116c52d40d19e76034401343e594e22f1a041c51f01060f920f6c6ff0c5202cc0f6405180a2109a2cdc0831fd9165611f8eb28aef16a42d986c688d7146c0ff405780ae13942a0846b1425022e28e808a8ad315a41a04573a0ee2e34598871516690ca61948337064a2602194ca7d0652260a2b8cd891bde0b7c75b456f9ae63a741718e8a8ad3096419b8335130d0d0612c89af06822cd20f4c1e91d7e37b41738ed28a930bac74942b3982630d41718c4c84a330dc60a82e3189d045e05280830a3e1e54408811683d307a46fc82e11dd100b60ed8251056600b229cc0470b7e3e22280c9bd13750fd61fa8d48899f1a1c2678026896712cc40d44cf859a192a258ce5104823a1a1fdcdcf08763782130c3fb04c112ae04b87c6893f34140b344718cb226fa130c2611ba50ebe01e8370858f0b1c1d74145828a04fc0a08ce4828b32ec0a28d6088cf18f40b141a5807206947b186c283eb00e40fa81a088ab11546b08e6505c6394a22ac4551ada0b6c72c445585d20b746af444b8d06198418f443b847608f4711440f8c0a3eb21d7c3af1ba90fee4548dc1047a37d21fac24f047a354a0bfd04502fd066651281991aad0fc61f883f51ae60b7c74543f585ca0b646b843f19ba63ee46a443af9d4208fc724438d85ba30d21c3c06b0a810bd66d582f385e60b9c1748d5685e736441758df885a73b5c6c482eb1bdd0b1e1638e01047639aa163c23d1b8508d604f823510be3e520a1c2c7028635fa163c2d905b6353a14acf4d1dcd0a3601c81a0850b0b4416785851ea909ce29c86f084e308fc6bb4261914a391a127cd691aba09046a342339ae6363411e8d6084433d346d442178a921d12105ca9302e627ea103c505103108061688f6d0c8e40c20ffc12d029d07be19283f483d30b6416e8e2483c3234c0f081e902f205ac52441e991a605dc0f041e78f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec4a64125824a1c5c4a44125824a15841dd41258cea256c0a38125118e06344674147923a24e4807878280c3004c36581c917a207244e580131f5214340e48063002607b45de8bc9166e0cfc21f81190fae1f042b18bb700c2122c1e38403028d07b60e48bc50026018c0e48bbb0ac62ecc24580610cea153428683c716660cfc21f865902321f5c1f987c1080507260e4817713dd0726031801302ee03340e4871713e107264f882a901c2156433a81711f52158c0e486f70cbe17744bb85ff12e507263a284e31f52158c3a4816502c6342c1b580fd039207b411783390b5240144d089a9078e41444cc41ed8cea0ee43d387ab049a1f747fc82710d410726807840117c9063619c85fe80c7004c36580130d46018c4a480130596018c46a818d00c606ee00987450a1e25944b18717024b0d14440406380c6272c092818d8daa004c2b287450886219a092c063024a08c44f8871713dd049603180cd046227c443089ee80c7018c0bb8ef081f728cc0e440638026157c2b287450926143c28c80630efe2244092817717a22ecc5e08bc508322ccc33b854b1009018e00987450a32143c2b284930abe05dc5e88bd317662f045e28419166619d42a681190cb20fcc0928b951122018c8028b0480c719d40f640138e46018c00981bb031a0c244e580fb0e2615642f040638e46018c009818d0e26156414684a30bc10a360c68ac300c6004c0dd87130ab2021c849887f0bc1018e184818d00c61a4440c406380260c240c687130ab20a3433240138612063438980131f820b1424e85190a0614d2009c7230612063438988270026272c28d842f08ca126c5e8894917662e545998bc51782101c32c8063112208345434013831a2b0c37186eb061206ec2a880130a3610bc525807710fe330c3cd909301fa01f448d822b00d60004104823b0565004e009897086130c243908723031a1c4c5e88bd3172a2ccc538813314962244802845c8613063409e828d1de1004e3bb8012831b06ec0c6830908d61c4c20d8a710a4e3f6c07d8a668a4f1c844f8446b82da06342b383091ef20bfc390846a8a072024062872108b9106e391872117f90c263908309031a106a184c309031a2ba431e887e883725940b88a6686130a340c685f913e10a360dd86e310ad06360dd828d20220c240c687230a4e27ba07dc42f01f6330a184c6f30a060a360c681bb0aa21b8c39180cd0546205c28d842f10fe0a3415e820f00fa3dc448d428d8ba20a8c37988a5074604c401b891b041a054420d828d061228ac54a48a598fe228e01b891a90ff1e6c661887f112b09dc15d487f80ee1b8c21786eb0376154401b891b00d6306463e82e3190d205e0c687230dc606ec40b88578aa2004c3bb80370f0302ac419809509d2058a151c2a912c5083609882a2831b06ec106842f0f0204040c647818dd60e4a30bca21146e28e42ff8a3a88030ee43d387ab049a1f747fc908916490636066818d0e26185c20090131ff220ec0b887dd10fe256a30bc617147e1e0419c8a268f033fe4420834b200223ba30bc6f304c90836413818d041a1c4c53886171e4219d40538a2714a6297c2ff8a56841b08340c6c1bb0e260634217879b198601dc1b580fb154a033419c888105520ee43d387ab049a1f747fc908917450636379818d0a073de417f846b8f2e11760dd846b074204e4281418d83761c4c00987770dd61b8c0c680cc8027004c00f845c802711743c08013009a1cd2196c32d0771206639189cc8b5b2da40c58a9488d7059c07d881883771c8c235832303762f445cc85ad10ad15862b088cc90af10644e546f792d601bc4d3464b923a01bc46f4333866626da2d6c51b1e45158648c833f1295106620c8bd088d71c8423545358c962732235c85703762f4c3898b950d9e11ac4e586eb0dc61c8c2d68bd116662f1482586750266196478788910dee2eec80285610a69215e0dd8a4b03762f4c389872317a22e5459983c51076209c3ee90891789208e405816487130e2c1c48a16903b27dc62d8a828f2f028405280c50e690eee4a689351232252c4ad87fb077642222bbc5771e91092e4dc8385136107260e4824b16fd1d5e4a5895b0cb2246234ec82311c507260e4869c893f1df424f469d981e28b21fac37f07e917ee0bb89ac8bf305b440e45cb912a27ba238c16d14ad10c64f8816d14cd104e31489e4841b0834452897a841b05b40b888d4837706ec38986eb0e4611ac7ed820d17fa299c5388430841b3f6c28d820d08e23f6c13283930a3641941d18891082629c45d5837716d108361c9820d08e304c40a7420d84ca41941d18891041a104e5328a2714be426c32c8ec2841b049c0b889630d3a24920ddc1bb0e2611c439187210b9603345fe841317562da43678133066e2244802820d053e0ee40bb87a712c609347bc86fb17dd172e39185268ac3119421988668a4f05b4532447183761c8c4f741bb90ae1c4c37586e30e4203340c681ba887f14343cb427188e226820c6c18d0bf23c8429385fb1e42342c21f900520f209c41b5856116d62eb45fb8be1162e19641e382251ce915861a286750eae3fe4420834b07720a7c57a8f0f161910fe79083450aa2172c44885db09c613a42b0854108f610ac3ab843f16d63c3c5fb443f9ff204cc41c8b5d087e2cfa3abcba31736) (q (ReplayFast.packedGroup 6 0x21ec437887510da21f47fc84ff10761f741e284008353020c06381c5010614cc04180c70365020e05380c71fc60c3417f80190352020c0d686cb06860d6c0e780c71fc60c34268887b10de21b443e887310e22f64367837309b106b626884990e4906a605380c71fc60c3424c886306860d6c26940c79fc6134417f8019078600941e080230afa007c0d680a7018e161c23c8cc30f12091c06687c7180e0d640d4833304c106b60d68852848f0bfc1e183c101a61a320d6c019004602ac7f082ff035a0d1c24986e10ac906b645c8fe3003e009401180190f8e0c34268872502fa224c12381ad019a1cac44382bb19e10d6e2688a7106b50dee1b587f903cd0d0e26888bb0b0621da186c30d11721c4c17f87d90d96214c4318177113d0c3626885590d990ade1278d7d05c63eaa123c84b0c5e21720e2c847038a21ba111cdd11bbe0b8c6a441b38366211c0e2c17d10ed06ce34b8506835b00640128271198502e60af80b881df03bc50a8aff06fe2bea077c0ef06f60e42077ca4306fa28d206ec0cd00d6000464c86ed192608f411f8c7d186a0adc1018e5501dd03360d680cd01ba06cc0e282230aae2b0c30a817d0f36330c096890907360e7448189010582091c48385210cfe1c7c2034247819a2b0c0be81c50446037448486150f360e7447e839b1202240c1b58557036606b428286d504722b7c28a8b2284730c9416086590542091c30f4223868607160e280cd0ece2b0a0e2c223019a2b0c0ba81b301ba06b4326839315be196411c8a11141e170c36a85210372340430e8cf70e3e1bc43608a6b03460e7c3198a691f66166c3aa81c48447204456f80cd158605d41118239061a12f4503430d847203345618175035a144420c4239844604b420441b3958606cc066422381ba3f8c44241ab807a3d2c1e9864e81bb2b0c066817b02fa05d40d58adf0de6088c7f283bf01ba395c46e40dd83562b7c1c985150de6155c06e86e5164506ae37981ab061a08e420a80dd120d1056561817d019908e618682391586033427d86f3035a3fe40be883b0fba0f1406e88fe861b2b0c11c81ab0836033427d81ad141e3fe441d87dd078a280211ccac3019a08e40be89028473106c20a8a048357106c56186f3019a05ec0be81ab140a262c48181b90df906ae56180cd02fa05ec20d86f30356088e4b480dd118506ae56180cd02fa106c2188869140223740d58a0306a201ea0d5cac306e61b3c20d86f3035a0bbc11c8679064a0b042a383a3107220ec41e8841070214c426182c3061a0d2c4ff836516420be41dc822309aa06ac14d8291052602b4064862708be282a218c0cd158605f4379843105de1bf44824431958603340be86f301ba06e4480441b958605d406643c58cea17521c5c6750d9e05641c583c5107220ec26185e70fba0f6c7b285d28833029c50444158de60372066c0cd15c1104e3be827102cd10261fb8263014e09f42ab80dd0daa1dfc052875d1f1a2192203d0370daa16ea201c409082a13da1f4c57f07d210da200c86b004d0fbe23d87eb0f5d0f8e1f783e2815f02bc58543f5882626721f9c5430c350fbe353884f17b907662f48680839f15142a18be4838b073c0e28a2303b1073e0e28cdb039e338a0e2ccf5144637820e1c1c5038616043fa43df81fe05321eec48717810f1e1918af6877716844f2414788fa051a1d3c3f50d390e260e6874c822f029c08b434588e61e12199c9e306650cb62c78c56863704ec4ef430986a20c6a0e8c6d703a107b608080f308e607b211ac61304690bc6177856c859712d41f742c583be14e208bcfdf022d07962ab81e4851b01ac30641db8b12133a02bc4eb00ad00ae0ef802a8093076c024427181a60bfc68241258b320e7c0924231854a0cb2117c6d50aae027c36f846683db02940f6415d82ea05720f6c0a10e6907261b98388831b05c44ae415d82f625ba091cd771d4e12e4758411386321ff207bc17b02fa232a031c01303c10186064870e8027004c7d4818d00c2004c03182310d96272c17881c91776292c5e881230ac62ccc2a78113067e1b2c4a48bc501ee2ecc3ec865907e62f04349815c83930bc437f418d80263ea4030801300c606340e482cb05e21b2c2ac89e111aa3c843ec8565042e11ec31389ef13ae279c2e5814713c907260c6806100c60bc400986cb109106360bb818d02da018403182f114be004c031806105e207245138119042e189c47787d90b3d072617884708377347469e82df1a5506360098562828f0f1c27e83df0879014627884e100a104967dd873c81ef2ccc5e281191395018600982cb00c6004c07b86cb00c21d143ec8fa909c627bc5fe8bf516d22fa408c8f2117a22fbc5ef845b02da18a45328b1507ba176a030c06112c603de030806300261b2c07b8125028e3c843ec8fa9031a10c45e9418d8cea1c5c52589cb178a2eec5d98b331782048c32c83a6828f004c031806101ee04947d486cb028e23cc46c816d1299051e4ad86cb0a9a19d438b891911c623343ab85610ac6048c08c83f31281049636581251e423ea45388a67149619d42ee86171ff220ec51387ad14bd049636585590c96198c4a18fa90a1a0cfc4ad88830232196433a90a1028d03de00985650e8a138c0b180f700261d14271816506d6145c031850f09f21b2c030812511b2) (ReplayFast.packedGroup 6 0x1fc3cd407781ba01dc3bf845a80ef004c06e807700aa2f444488677035a2f143898b990ba620ac156812d0aae2f2c39283670daa102c4ac8f5081bb292c02ac28f08ba117c36a908b19861554096879b0736102c02b889101221c0c382836b035a1c7c7ed87130dda1bac1178095019a0aec23880ab08e60b0406e84f7063213e478b906b0f7208e402a82cf029a0aa41ab81cd19da3914748825b1c5508e64b189130472256a239c93d02fa2e92238c017007a0b3c15b446b85c635f2205c12d04fa098c1fb80a7014a102c013445f947e11747ed845f11de204452f871f0e260244232ca650672298428285430cb2119444e808111220db433b82390c3e064450d829b08f6130408b80a70f5d1196532865913f61ccc52985f5014e295a22fc45d1fb605f4530408f998604b4115814f06a603cc01b87b910f2023a22ec28f14ce116e3cd80130e4a117c03fc07f07410c260be88ee851f1c4c37980130e4a116c03f828314c1092618482491ba50a0e37981b904ca28fc448817d11de3404066802513f501fe29086910aae1e6c0968cc308ba0a0c147827700ee2dec11586e3029e1fcc03f86ed0dd61aec7a98879019a1e0484a80e5049e3eac48d843905d637746ed8dd71bb200cc2d9445b88ca116c235872306a229840be807b11dd11ae379845888cb116c50d8713112204ac1928679147e426c1c08f6688b71bcc3cd83a10de6116a22fc1b90e49117637e845b837211660098724811f1de40474015802a10ba227c2a71ba90d261a486130de107761b881dd087f1b942a04343868636fc6e682dd1b810c7e3418407063d006600c84bc887b006429743ef80320fba218c0190f2d0aae00c82aa885f006439a442d803217c2068c01901a1108600c8864833b00640ce40bf803202fa20dc01910150b5e00c82d688330064227419b8032066a039c01900e5105600c9052881300643c9440780321f0a05ec0190179100600c880e87eb00644da43d380321db20cfc019033d0e5600c83948787006431043c18032162a013c019004d0cf61fa89f086770c9c19e8b7c86530ca41938335067626c21dfc1c915a6293a1d7cb1b1795096612c856915110e361c68c3919420b84647438d875e0e3462643af85b20b9c64b43918a421b1a1bcc0a301520d6a1afcc8b047631421adc01910450d1e26e84ed0d890d0e1a18e6505b239621a1c2e705c2394a199c33306863aec1718ee486870ccc17482db1d9d0cce6d38d8305ba363205cc5bf01710c3625483e31d710bfe1748faa848f01ac055883300421d3a118c2e705d6363210dc6490de1085e6178c4b047a30ca0bfc17f05be0b947da823f1ca505fe0bf823f1ac20b646af41dd987630dc16d8c14836306c43f18481090e2f9a0d8cbed0d3212345f140f78d5e0ae2014c0190f36031406980cb0aae40143be849f02ca3e6c16784e309d213d410b821b03a200a407b86070dde077207bc0190efa401416780290aae032c06980c50f36127c7cd816509d2085c10d881309e6138c0668013046203dc0548f29007e00dc0d842318026110c25240f78152114401e810b1b0a08c401f8037084203dc00142319dfe39f411f8e14821737f4776823f1cd103de07b835f1d0239c46b286f5027e276a07bcb9501ee0de2014c0190aae032c06980c50f36401424f8f9b02ca13a410b821b09e6138c06680130dda1bac11886bb005202a401f8037007a12942128f291df2000c08582af027e091c3a8893a855f359411f8d50848f04fc3af893a82173b2478090350216366a118c3af0255086e066801306660d64118821b0dda00dc01e83af127605143fb823f1a9a04fc66742319f2a02a421b421b8a7e1bc4303811f086d085e0b284f509c61e6c00987d30daa1b6436b86e50dc607741998359007e0ebc2b98edb1dd23afc2ce8d9083bb006451841c5813e03f402c87d2836719fc34183a0835b330c0968557095e14547f283930dca053c07980e483531c5c19c876f1ff1063e079821a82d7077475e8d56828f3ad4744823b1c4904ae063801316c502460488925018e2d8c5998fdb0bf502460638b6301221cbc513409181222da40958a708123031c0488b6282571c4c0638b631e42029c7d487d9042e2cfc5a58b5d16aa189c0a340c79666031c599807702ea289a063c17b1359030600c80c1017a009c180880280e300640a6807d1ee233f404a8a6d00e23d247a080270af6004c09590231ffe0a040638f2f200a1dfc83583190dc6419c04140c79e9215ec7ff86391e5e19bc833872501073a7c733823d1dcd01c600c8cfd029a01f45368fc9012a3dc4013812b00e2059407e82610892206a038c09509ae0c6402c86e704c1007e00c8071003d01ee00c807a804b063c1184023803206e467b861d0cfe1c7c36a8521073e26d437887c50d81007e811819a8033031c011801f00320efc7f28c828047007c01180831131008e00f8899003e14241868019055e427a00fc023003e05dc0b680251172020e00c83bf0a1e10b47f5402580320bfc43b905b108d008e00c83bf1fca218a00fc019077e3f9422c4019803206a42ac8083061a134417f801f1142212c037816b112e2174249842e803f00640d48083061a05c42ac84d105fe2154037884d092605b421788448033031c7f1830d09a200640128023003e))) (q (ReplayFast.packedGroup 6 0x33dc3138267015a01ba090c121139501fe06089f101ba25ec4e587cf00fd048646a817d004503764e580c780260372060c0131396030406e897a81832704038c08f0de601c4448813902c602b4802899d13961c641b986cf00fe0fdc4f2833d0df620f4066860b12423b02038c9cb0e321bcc17786790e9620ec1618071025501fe0be88d480e32c840be81210bb6235202dc0c1172a004c06780230182031c093894900b629c45e8807f00e1016e00980cf018201dc053807100b5049e00980cf004603045e980e102e6292c03b85570f36330c0d6807106d62f145e8805b09f6150c32c86751f32225424380f117823ad46458433087d030600980c101ba1172092c52107221f8465f40c18d9601c401180c1064604940638335152a05f467e8962824b0ce409540c18d96033c0118071019a031c0928127035a03045fe8bf702fa2594053876317d620345f040c18f36330c07e836b025a031c0ab817d02c22eac4b1906d0dfa195405283f704c6227458a80c103962a542d686431f5d05862a18675211219640c88821105a09341a58831077224f414d80a70ec60fba0abcbf5174606a40be829f12b619545864127947e299c5328ff90cea141441d87dd078a0f82092c6cb01bb05d401140b5806e009a02dcbbb00b62f42038c0cf004603740dc80b500e2029c0924071816a01c40be888c80e302d4448836d018e0c941bb817d019a0a0c012812d0f36330c05388fb112a0d4c669807500e1037601181b901ba02d605a8bd281bb008c0dc80dd02ea28fc37e812582fa24f206ec023018e033c0dc8891064a101406e82c10e9605d40be883f07020a0c37e895b055a244c661836701a606c206ec17502fa299c37e8964819f008c3899067018e033c5e98bad019a03741a8835311220b040ba8a670f361bf46618089057a03f43778f6f1eda35f206ec0cf17a6008c3899067018e2eb4290822b0372224410083a303dd033e01190670e321c4c0dc80b596662e5444880b50112292c3988323064e198454385b9207902262908557025a1e6c37e8cc30742032c067815116f6053c1a9869f10f2009c04481110d8219f43f440b5972a224459982c1019a1bbc7b680b514961e6c37e8cc301fa22547a58d7c816b2e544488731064605cc03d8948811f004c011c02301990156188821c80470154011812517961a3c5e5808f17f60dfc0ab80dd0046015409880b517b620bc1dc87a70f32049c5fc868306a22e94367815906d20afc3218248824f2f2c0478bfb06fe04ac0d48ba4816b2f2c06e80b5004604c40938bca82af04ac011805517960ce419b833517f227ac549900502622984093c5b90319023e095802300aa2f2c093808f066e0cd440f89ea824f008c02a8125a00a2982047c08f0daa008c02a8bcb02da27ac09887e706a22f6c4178643063a374a047c0dd17962fe4047815714c1037601180550e26037408dc6d501f30e643fc40dd8046419c0958bcb01f205b44f580230372419a05ac15717f1023e011900500a9008e0118a610aae224402a8bcb02562e9416080b5211604b43cd8cc300ee1954047827712ba419c1548b7b0a4208ac34f814f0fe6068443c882f1ba2022405bc2d11eda1d9205acbcb0046298402a89eb02ee10c44ae406f84fa3ff40cd402397961a3c05a8055048a02dc5f38b1912ba008c5fc806f0e26419c53185c30fc902de5e580a7031902d65e5818d1d8a2244093854f179622d445b802317f20cc433b8ba5025605845908287070602d405b878b0f1e1114114852b0a5a1b442f3882110222fcc27f8659097e12ec3de8f3f022a046c1e485bc804704ac4488ba51796056c1bb802317f50156095812514c22f2c5878ba506de415402a80dd17f21dfc0d48bfa82af05c43df895c824b2f2c0958ba520aa2c3c1b7805517f206a45fd8bcb02da27ac0ab8125057204ac44e80dc824b056c0d981250e2629c438f8bf88367056c5e58ba5161e0dbc11290551c920e7c36a816d025601544f58bf90f7e0ce43898e47069a2a4c41781a31f5d055e0c68bca81bb01545fc8bcb20aa2c3c448867706ea2e9411282c103520a1c1b28bfb14c21e742aa86d505860bdc13f812113d6119c0d6840b17e60aec32c8e451eda393a02ac05501ba055c5fd839f0c39055e530889117960ddc5d24055961e2f2c0ab8bfb06fa037402a41578c3a131c1b5805481bb2f2c82a80f902da27ac098835102e225742dc8a93057220bc32183351ba501565e59055161e056c44880dd13d601543cd8cc3015a2e941d081b3044a0b041b2879f0c16099c31387e481bb2f2c09e80dd080a2fca07cca6117962e9409c84c717f640145879055044a119c0dc89eb066e05dc4ae83f717da055c3148e631c9a0d3c15c40dd93d60374587837513d60cdc08c8557116a22dc5d282c11e4e033482a822500020d943ce84c30f421e1c16187a905da3e0c13f83b90c9a196c32986730cf219ec389871d17f61f9436a88430c4e1bc42a08f330c3210ac369860281bb05dc4ae408f974a1e6c1b58cc3025a2f2c5fd80fd011e22448028b0f20aa08940d48e5117f20aec07c8742811f2e943cd836b17962fec17783250e961bf4420888f12b901fe38f8bd3025601dc38981b9172a22440ac854680ef037403b8521025a155c14086ad00fe422c047407f8372) (q (ReplayFast.packedGroup 6 0x36e475895b148e05cc5e140cb8256032c06d8df71c3a37346dc858f0d360bd437180e512360c647068e1709ae0fe44948d2881b708fc1728e64819735b411f8d548013163c07683ff0589000e0d8816700f2004c0f0835312be083c68790250e520d340fb8203032204f402a81cd019a04ac30c80030f4a0b441678f6d12b215ec36b801d0042005c3c886f107b220cc48d84390632035c00480db211e0e8c38282450196042c07481371969042e4ad86591c3a33643f68e0c819718640c9823f028a042c071895b019619643f68e74821734d46988d2f015a34ca004c1cd0256079c122818d047e05140048d311a5a34640858d32831b09140c68cc9196a335466380e90171063600481379a46347c68b8d25021703b401540db8c3204dc0c6810a8007004c4af81e1019a04ac0de80e501b602a40d9851f0005036e78590230256004c16b8833004e0c6402e80db04f609dc388906701f61c9422b41bd82561b5437186e5074603ec22b81371c061a546c941b3819a04ac009803f01521094001c2bb0c32091425483e300060abc6c282df1c22381c4458db2832313740c841b180f2059c00981e1041e409404b8059013e3dec433819189de428a03cc2b501fe059c05380a1014a01e40ab889d0032102439481e70a5233f409e82b5019a3ef408180f501fe04ac30c820303ee3c4408584211eda04dc0c6cd211bf6019c66841578026055606e818d149501e606682b502ce029c7de80a50142040c07a80ff00aa04ac0098619073e0e9444e84150aaa1b540c8815504060c041a78111084201cc03c831b0f5e137c27282af1b0a13142a081570ebd05560aa821c832306f4188842082ab1b5430c8f4b03561bc4389871f0a4a29c4525817502aa25ea0b3c16702ff028407a80a5085d05de01482ba82cf059c009802300de05e436d41678f362254661415d87fa1404112899a828b33a41758cba826f08fc6b182eb1cd9032e31f8d6709723a0a04cccb9199901561088213029a186402a80631e3a0844066812b00260aec8028029073a09ac44a81631ffa13a409b87a502fe0dc40ee86eb013206640139067015217b4186402982ce032c0e2802880ab0844109814d03f63c7406680130536029c05080f5014a040c15a842f1f7a01544a740dd804605bc06e409b95222ee202ac12b0026186406380550136057437587c9099205d44bd8337028a046411f8d4c82eb25dc0bd8a5c82bb031c2ec812b00260bcc17a86e51eda04bc82e8859063e14942ee8265092904be2d2864503a6171c14683c08137031c009871302ea17ac2f483d30de219147b686a9033e04d41d288590aaa0a3202ac12b00263ae41b886eb0332156c530401f819a1b540638013003e1bbc04d8007023616640ba862b00aa0aec0bb8eb280ab031c06686d50136001c08d862b06f6004c0ba868b0e16417400f86ef0c9a15540c882b9025e057420a80ff014203d4052889d0bba149424a85d900aa3cac088842100e60fb418d405580aa06c20aec2031e6a06c2097c6d520ba15547ca860f10bd026e00f80c70256004c7b6809b025e05d40ae81b106b228fc2328a5e836304ac7a5819883233acc6458ea302ef394411f8f4b07f505d60d98a6482bb007c097809b02ea20440ae41758cd2031c095801310220d641788a2f02f625b2097c1cb0137007c7b686ef0c9a033436a8555013604bc1ac879b2116102c1b580cd057605d4047871b0a0a05f42e08e510c3e24ac112890a82eb0aec00982a302ea05f46f585e31c8905d615d893f0eb633c448a412f813615540958013025e422c20582bb02ea0c9419c893302fa2e220bacf4b04c104be04d8f6d1e9605d4097409b8aaa026c1ce823482eb278c0958261100605fc1d8843d1bde0e7415d412f833204aa00fc0cd0daa155409580130de205d4097801f06b206440d8834902ee1cb43f286070d0a0e5416885af068607a41128a1e8323007c0c841e585a2029c214409d8c8e1fba00fc175013a072c36a801f073e170c38541cb818e0c2400980c714c106ce38d8a60803f05d436a86f10256170c05387e50e16301c2148279051616bc1688371003e3e7c1ab412f82ea031c0d98a3f013b1b543788555025a422c2058cc30576027430281771e260d5c0e5863b025e11b425941cb8aaa0754318811f09b61ee40a7412f8f361c1c3028cc307820f0c7cf88790c59027636a85550816422c6618057025a1cb43f285410c0e13843428689013a0e5416883c3086e04bc231841f2046053c285807d004d06ce0ba86d50de21554095835902ba06c40bb872d0fca181c342839505a216bc1b841778aaa06cc80b82d10b0205da0d9cf4d06e204aa0d8c6d5073a403421685750c4607920aec0c70026057451e41758daa031c0038a3f0daa001c08d80c714361b5400380cd044a05d40c8c0c7002606364bd817b14c105de089842882eb046c2cc86d5000e0e4c063812b0026008c52f8a650e36196474441718e26046a0b6c6eb05f5058621482d082af3e5421b41278dde1b0204dc557013e150427484e7013605a2090c661050103063088236815b164c37440918b260ff4162407f9af63a541718eb480df033400980c113e2008c06e897b1396270403f899d124208941b781210efe2244048832505820d943cf84c30c161ea41dc871b13de) (ReplayFast.packedGroup 6 0xcc47ad8fbd00360cec18d86e300d6027c2a08553050a1bac09580c1068a0d246518c4f05ca309a1a4c34905ce0bac60e4349982a0ba461d43458d760ab4181835d0e660a5a00dc01b003a3e2a1a0c57f0b023d5a19dc6e300d6027c2a085531eb20a143758f5b06620cec7ea80790be62e74095810103890cf602a81c486771bac7ad83310aa604ac0098fd500f2129c64f8c4105ce32a2198c557066e0cc403586e31d450cde1318335a106059444a81628663116435d86b10dda3dfc066832f85f204aa195cdd71c1608f46e2432792b217ba04cc099197233ec1758cbc84a703c40758252864b427467e873285f30be4130431f80ae058a102c20502550c761ef82bc863717b4392431386261e92186ce271ab20ba471442ff8e2240a423742a3854615ba17cc2ff049d0b0e35d821106ad0b0635d889a857f1aec1f3415382a60f443d242ad86020e8a152c23d1b8d0a8e15182e905b63a4a151cd7905ba35c2150ceb11aee0b8c74741c98a820bc41758c2882330464037412d89d204b20acc55520ce32bc646824118a504ce0ac80c70265026e15a81e080ab004c04d80c70392294452a847d00a9026e3b4809b14890766290835303b10a66180830305310a7e0c581ac841b0c344a6420784ee058a0efcdff1b62077c66841b5836a0cd419c8325150106d619d8a89065629f20d6ce1f1b76077c66d41a9a0ea123c7d041739da20b8c6d4416f9cb635bc1718e8882b300944a64133804a23ca096cc3d064203ea094c94d179e05e40b989cf0f36293a08ac7b5022a0f32069c5930b22163c77e408f840608442db4089812e09ac02c870c80e31dfc0f0404d809a009a012c12b061a05bc0d4802502b2031c2a3892c804b05bc0478025041a23240bd892c804b00940d4812b061a04cc10688c0804b06a4186874b107e0ab441d87dd02de023c09586f300e20094096879b19860e8406981ad12b62564150836712a2120c4ab402580e206a409582c1070a0c343a5883909860d9406682250452061441d82c30fba04cc33c808f10a2235c282832b1eee1a9410382f9025216fc32b86510fa223343b08025036901c60d4812b061a04cc0b780710de604b43cd8cc30a420e84140814f006e09c4088823908b602220d4c1a911960836379805a82df023c0b78935041a05ec465420d837205bc49a80c711c2023c095830d127e141419c80cd041a232c0d6879b200a256c1b5890d05460a7c3b8420d82de06a6047817b126905be4a4816f011e05ec0dc806e82df05bc4ad808f02560c340d4894b019a19d415f83f311c623343cd900506d6243c3fd8225107220ec26185e70fba0d941ed82db211106a6047816f12b613ec09581a920320a8a0d4c08f02f61bcc02d88d682df023c0b781ad0352252c0bd88d683532524047812b02f606a40669005053e23120b7c08f02560e9c0b788e311e205ec0d480cd11820a9428a820d045d05be047830d018e252c28287fb02de20ec46687dd07260f1c2fe430d8de6004c3644309877a00cc1e689270f650bee27284e70bae318217bcc2319560b8c64942f198a2314c2a040b3853e2522057c0af143202cc52c42ed8a6e200412e42d989be138c02e42af855e366a162c037029909ee36e827a857f1c541c5402586da0092151c71707890a6e29d83e8812300bc04841a986e606a20d2c4110349074e09688248227074c089429387f224a2147cd611cba399212cc25906810a1e23090ac84b30e2412c428386460dc213fc39f07ea0e8a0a1c1430ae109f66488c9d05b230f213dc5550c1a33ba092c3530249099e0b2826382721e9212dc3111bc508be11788da831b0e7c0f3818c839305ec0e489d1090627720e4c48908fe274a077c0ef077e07241b780c71439088e1118191832235c41708d7883230b7c2a4418d83220632126ce1f1b460bac78242499b9e35bc1758e88848b1fa43be82d484731e8c32287e902c9070e18181c2846b37846bd82eb1d6908be06388f6845704ac035822a824f136c093422b993231441708cb0840b01ac1c642018256004c19b83bb065d075e0eb840c83f3156c01141ef8aa60e3a0eec30306020a4a0e5cc4118420bac65441c5838a354470b82e91be107160e28d9d05ce362a0e2c2e505d63b7a0dec6011af506ce07d87cc8363376474682df1ae905b60638c8482d705ac6f6816d1da506460c88e0305c637920c8c2eb05be3b0a0c6cd7f1a9e0b846ca417d9dee38141758d9682cf059c70b8de705c635420b3c1671d960b7c6ce416d85d6361a0b3c2e105d636020a2c271085d04de0a2813716e90516011848d129104de011810b09222eea085c3dd1291031606283448197004c4fc80c7150902c60098023207e2eea03cc013075e031c0118a530906296a02ac01314b2031c5df400380f2059c02a801303c20644001814d1ee21dec058816d072102c610281f90026078403e81cd019a04ac4af8f7b01620e4c065865901b502c6009895f040a0784043807d019a04ac37586e5123e3c2c419831909ae02c4074810b128a2504241875b1b3d042e09580c706721c6c47488e509063b82074c01311da031c4a340b18256004c07480b1018e0ce45288a59090a37c411f8e5e816329245d88bbf0162121469f8d2305ca0aba074c17302fa292a065cf7b02560dc412380a30195)))) (q (q (ReplayFast.packedGroup 6 0xd447db406d802628ec5238a5d06c20d8c1d681cf0f961dcc121404b8dda354c3758e21097204ac1748df50076386c62580470dc60c4c18087e920060e8c1cf85850212132c3828cf701920d644f68d2702960c2466b4011877a312c6238f7b1b9606146fa812b048a098c0b1864102ca0dac1808289200636dc08485bf00da2e445bb8227044a08a458080110fa20e7402581af0ffe2f247c785de80db01b4154809112b607b466b406d84861dd41dc40198dd61bb4006812b008e1b8c01d87130316064c00c82eb0462308c61285411e1636840098f7b049e35a403680e1014e040c07a80ff1b36346c6608093008a0ffc03487390e7e1d043ea87db04be36948568453017629c42f2406d984a308c07282bd041e07dc6ad806d1ec20b3c8018305069a1cda036cda11b3233041fe8c25184610e448b810d1b36108c11280ed126d0066095819303161bac376800d0dc600ec0098cab1e0632b42a0801900da10e448b84471e023bf40568f07014e0cec0f0878d057501b60958da705ca3b940c580731dfa04ac6d382e51dca011c009806d1ec20784167900320f101b66568cab0676369c03680ff13d101ce6568cab0256011c07283d71ef603842bd833b1d0a1fa416880f51de60c0c6a280b91c81006637586ed0256369c1728ee5195a32ac0068047072601cc05580b3007e00641ea40738dc61bb43758cab195a150403984471df902ce09e86eb0dda3bf40958da705ca3b94656803b1e0632ac0068047015601b607083bd195a32ac0958193031606047bd833b1d0a03fc07a8d131a8a0ff40368093008a1ce439d81150e4d02ae7b082cf06760d3415e4073827a1bac376812b1b4e0b9477286e3195632b401d8f03032606540c5800d0872245c78083f907961eec39f825d1a26029c19d805f841e0af2023c04700be3b3c16f8da680bf0bac1708d82808f38846a982e31bd1010618d8534805f20541ac400d85823d4c37686e30dd600ec0958f49007a15ec006802f0156010420d842f008e0ccc0358f2f05aa0c64802801d01b1011e2ab8f490af600f43a3812b0406082412282f7057e04441508233122e09c412983fd084602cc4884041807a3d242bd8013005e02ac21c87470992036c0f0804105ae0c640218917206a011c5378078808f04f40e6812b040608241a6812305a2094c15f87ed0465010e60282091fa500be095801300420b5417b83331e1608242ab8c0503c100363718f530e261bac37682c10e8e132405380c3007604ac017800d1dfa3b641748d98801b3d242bc80a1046e1d1c06981cd0256003402181f5020203cc023805f05d239047428f010526351202fcd5b1ad2366c1498d1a808f3b747308e3b05263502021ccff1a260ba4660400d82560ccc79782ef1e9215e40508237014e038401e81cd0e8e017c1fe800d0fee010c10f8f91062a0d6c1d485350a26270a021c05f03e20ad4081830d08460572017c0a10dc63d4c38986eb0dda0b043a384c9014e030c0708f490af615e401e81cd0256004c101820903e60b0c177834f00861fa4122852514e200bc7538cf3001a38c2017c04700e63bf40178eea80e7003403940479a26340c017c659008d003601783fd001901ce6ad8e411c7a12e4023c3ad148d0036023800d1111010e203823701c2073409582f704660afc1508421022200bc1fe804300e601a421b87390a823dcc06f818318b90b0e00983590e3e0b0c20d81548587176c0aa40c39e9215ec2bc803d010233f444e8d0105ae409460281f313da3c2c1688541084210dc06182d885833d4c3a386ed0dd600ec3898f490af60b0477d8f03025613246d082e909720b8c7718ecd040608243f482451d5a3444777813f075a271c523835307c90b067a4857b0e8e3bec781812b002613246d0859d05d212e47668ee3048a036a15fcefd1b320b8c763402b99ae384c6db802b1aa505d60ba8a468467344c66082e319f105b6065816d12ce27da109c81d018e30444fa41539b1a3584119823f1a9a050e0018f52818303ec1d18142807703343758f7f007604ac1b886bb0182084c3d840c19efe00ec09582230182186412082b304a201c6038812a81833dfc01d812b0dda325417b80719ef60cec235824e8077030436a855500d63a8c060806b0daa054c2aa801300763c2c03880a5042603d4192842f02a901c63d8807084270afc1608cb7058500ee7bf80c1019a1bb4035803b0daa054c2aa86eb0256004c197833b1e16150412782eb0426029c3e484c9064e1a2c1828301205242b4228870108d2041c27b814b083a148a193c35905a200642e74213849e0394264832b0972256a01dc0cd01c2084c3d8803b01821b540a985550dd604ac00986ed00d60cec1a080e5049e1324175832b0972036c12282630efe15ec2c0832706b10d0603585551d450cee7bd8faa8427038406680c10dd63dfc03886d50aaa01ac3768ea3065d01c60608013057a0aec109814d00e21dac25643319392031c4bc41518b4e3e5a098c15102621e920a9c71f018303040098f1d0e4a1aec35c83310dda1bac19d821306820ad40a98062868304ac1d280ef00060b4c77982e71c010cee06080130e4a0af419881570d7601ea060c6eb01820d0422c86ab0d721bb419d43418026310a19dc0cd0aee0cba18dc0c70bb9030604b80130682) (q (ReplayFast.packedGroup 6 0x10c7b7400b819a0114021803900960af41a880710016010402dc41919850106095818b04fe187409980fb089d002e038805b008a010c01c804b057a1ad41a88521001204ac0ff8c010aba002c1fa827f008206ca038c0430096148403881ff00d901c601b806d1986200c06882710f7101b6009806c80b7010c01c835106460114004812b204a21e4661827f0c3a03ec0d9805b031630f2036c20b045d01a600d8d7c80b704ac065805b018e1c644fe405b951629f4541873113ed012e02d804500720d44290861d07ea012a00dc12b0002093c16f801a807301ec0a68045008600e409582bd212a0fc202ec009025609340d6885b05d607ac6624053801205cc095404b83a60e7a022c0090a420114373805b0aaa19fc67b86c11f66301c002811e808b002437886d500b5010e004835302420d4c0a68353008613bc14040438012010c00480cd034a3c6403e808703b20d4c095819f0dde1b94333804507e2408c8238027047a12ac0008f0a808f3db406040458a420b4416a83870d0610d4165404386a620a4491404180261874067403f82560cfc020403b80260cc2007c4df0a3a003a01acfb702e900ce0958013030d00be0858022805b14544088b2280130024066401b988e08f4618400f88ee01e2006c2fd1606014c5c94009801e002400686ed0dd604ac05280a1003600b4159825106e201c407f8003005e0d5c1aa86bd0812053a017c6eb005a04ac00d800f00120acc376825100e2040c0b3800d000603fc07a8011014202940538415084200bc0e082b8805f0174810872907d60152016c01b001e002437686e30dd604ac016802f0aaa313c1a482ad04ca30fa017c6eb0dc61bb4007801b005a01ac05080a5014e00247bd8541005e066c16a82cf027615ec2c2864707ae10dc26480bf07d600cc27b80ff007e0c0c16c402f80d63dec37586e30dda003c00d802d014202940538009001a0074087802f0af6076c1eb84c9006603fc001803f06ae0d5435e814e8067093c7d5832b09722f140638a5e805f00ec37586e30dda0034004800f003600d4087806b0a823dec016812b05a200cc17c802f060e11842368469020e13dc0a5815680670b44371806b0a823dec37586ed001e006c0168009001a00ec00980f501fe040c001803f006611a415c8157200e0d44392403f829a055a01ac06b0a823dec01680a1014e04ac26590ad0af216141eb802f01ea03fc08184230066053419e403385a21fa4181829905fe03bc6ff81df19a237f46d88d4f027e0bb2017c2d102560be43f481dd05fe03bc163402d80d6029c0958557087a098c1fb8f7b2106132c17c85850489006e00780a70dc63d247a985790af6030c00d8f2f05aa10540ab855707ee132a00dcf530dc6003c05380c302ae0046401843c801f003c004800d0dda1bac095801b1e923d4c00885790006201c151823d08a9006e09582510566006403840118dc6004c7a9803d0022155c3c0837900360d3c1cd87248037003c40185570dc61e04051814506f2056c03b802e80233d242bc88070dd63d4c3768747011e10440d5803d001a1b8c095801303c2036c02182d706a60d348128833123625644af83190cb201e4019400f8012003437686e30dd600ec0098011001e3d247a98f2f0af60d3412281e0801f00ec37586e30dda0034004801100d600640078013049e3eac2cb801b1e16039419584c90972036c131824502ca058c3209003003a3d8421c8319079e03643db839d1eba1c94348865c803730bc11e82c8801f01ac04b801b050a003c7de8f7b06020c0c8028553052d0046095806b003200441978f7b0692313a008c06b0032004401b812b00261d1c7a48f531eb63cbc0d581f50af616340e682d5003a00847b083190056078406d80d70086049448d895f0cb23abc01980351c9e0c341478d3701e20ecc0164035847a34ec71982931d5100ce755823d1cfd00ae00e90051e2e3ff2008c06b0256004c0a681e10aae098c7bd816505f23e4410f8f528013003437686eb001200cc0158019002100ae120806b003200aa019c241031204ac111801980060af2004c00d047e1bac0958009003200cc72c82df1ad900ce17582e11abd0066375800d0482002400c8189007609bc136809f0256029c05280a101fe040c4038167085e11d42bc807907ae108a00cc1910255002600682410dc61bac01d806b00120064015c12b1ef6306c1758c888033027c03581890256029c0528f7b01fe040c7de83ab0826219c2758553180a072c21380548013003437686eb00760044070823f0256064c0c5800301ea03fc08180191d0633a46b68e7f00120ffc172813f1c5239942e683030069006611f812b0326062c0c482eb05ce359c68c8cbb055e054c022800907fe01a46ac873f038609d43ed832d1ad500460c4812b1f560bac127400d801a1bb437186eb007604ac0238019189638846238e1b1aa63c2c2a082e91bea3dec6e58011007e111c07283d701c215e42bd84370fd20b447008303082a0c1c6db82570056342c29482b106ba073405c8d2701ea063a015c0e1188e312c24b84030055004600c86ed001a1bac3718c4b188e3dec6e5812b1c42354c1748df5008e1504215803b1c3616446228c4900261c4c2648e0b097200cc00880db014e012c700806d018e29c45e18ba1178e) (ReplayFast.packedGroup 6 0xc7118da905be3b440f18f6d04723bd418380970fe203ba020c035007600fc00c80091d12389411f80471e1100ee01a80cd007600fe0048f4b1ea63d3402c80488077033401d8025001204ac00982f503323db479e86ef0dca01ac0108017021e00e40a6804b085e00fc0f08405014e040c2d88d9f00a601542a98387086a067c14d86b3008206fc10e4053801212842f680408097005c07a8a6d03c20c64015403b819a00640048e67006a3ba43778ee7047e3d2c6fc4035801204ac01a80cd00760bcc025805305d23a7c11e829480a7002409582f3007635ec11e82208097002409582f300a6017417482dd1b0e36a4001804a80bb00240a18ee680a700240958f4d05e5013e220842880770064004812b1cce0ba46b74035819a00d43268019001204ac3a384c900763d4c029816e807700d409580131e5e012c180834d069e01f40f085250cb229c40ba40358c9a0094004812b002608ac03c800b019a01fc041808f0d06013c0b582b100e20c0c182907902da062c02e8c531aae1afc2e48151027e383c01d84b90069020e1a78009025605ac16886d7014e10a4378407f80f2002c004864d045604ac00981e10ea601fc1a7816b048a0b3c36b8017013e1bc203fc08f00e241e203cc079019901f60b2879b02720d6203cc64d004a0024095801302d6011c37880390daa1b5c16887e9048a0c0c0be80ef012e055c15e8733042617dc14f4047801204ac0b586e7008e11240b086e7008e1824004812b02d60064038830506060c1c0be81650e1603bc03c81dd08a20a4203cc0ef004a00240958013023a025c14f821280db17140b2405980063c22029c2031e9a0024095807f009208f40294047801204ac0238541039232c2027c025001204ac66d8cc505d63452012c0cd009e009401c81050006013c012806d001204ac71182e51b510096027802500120164095406d809e009400c80090256399c6fc823f1dce016637782f4809f009400c8009019a39547a68083019a3d3472a8f4b009204ac1748059009e39540048d7a80b304ac0668f4d1caa3d2c02482e9001236a2027c12b019a3d3472a8f4b00920ba400c8009047a35ba024c01900123a24784823d1d6900e600c800907f60224258402588220064004812b0092009407f8039019a1bbc1fd8d7d05be093a01cc02501fe03cc02484110c8a08e43f48059001602041ab8303019a00e40274059809219143f48025047203fc0798411019a013c01c81fd0d0d013e00c80091ca21bbc044403980320a440048e6f0166016411d8d38804b01240098039004a08e40f040258026002401c8753082200dc0958079002a07841078803037a013404d842f01ce3c2c012806f12921b5403e40398092104401b80090256052c0a480391e3e0d347b685b500f2044402d8026807301242088019001204ac02782bd0dde00e4066405b8dca3c2a026c037012a0132027c23900b5012606680090256104400c8249009e01b407980ff046a08ec7128d2b01560d541ac81fd042a1a446dd824d0b220122055c12b001208d40b5830506060c040b180b302f901b6208803700be0024095816b003202ac124404f801204ac208816b0032092401b800b029602b41ab830306020c1c0be879b020a08d41af823b075a314c02780b31c4a03cc03640b38032002414880591a5501b6036808d054e15ac3ab40ad80121044095816b0032092401b820f010202ae11a835f011208ec629809f8dce047c123409b801206ec0954015802607848268014811f0d5400583568113006400483fb0876165203ec17b12c1006600c80cc80e3002409582f5060205aa02cc25502be0eb450b40199e8e0062023c009025632cc17882eb1855006600480190de209cc29e8f7a80333d2c372805904da09bc04f80090026201c1d58fbd011201f41348071011e150402390671f2a32bc0018019012720441ae4047808e024c0018c69194901c6372805904da09bc04f800904d209ac2ba807d013602ac18b8ea309da01c2055c05904d600241378575013e09b403e812b050a030204dc12b00d60c3c07d827c80fb155c03e4097869a026a049c34f008d023e09584e909ce01ac190816901f604b460f82df19210166004809700b2023c7a386f0811f024c07e808f0aae058c2748f7a8127025c02c809f0fa6023e04788071f2a002c0ab409188860a1a047c4af1e96002400986ef0cda05647bd407d8dbe05a203dc12b073e079c1694077801202da01fc0130a4a00fc0f0407380e608e403b80cc80f300240958c9918a20b7c614407782721a0c2ab8f6f0dde1b94020900508ce35f4008801b063e13da039c0cd00121a0c3608f4502720594004812b00260c041cb816b0572069c3ca829d044501c632281351ed9011e005812b00823dbc1aa8046808b2e541128b0480870ae413c82770012010c022866102c633dc02083a2808b033402180090256004c15c8279008a03dc8338171003e062c36a87e5036a1bc40d184f10d0a1a246f89007078602c2022c0090256011417a804b801206840d180170e9d0116004812b1ea607a2021c04306ae01141cc82b8808b010c1ab8301001204ac00990671ea605aa021c00b00820d52007c00902561b1400781c480830ae4005900502ad00e61fd818b00d9002e022800b03723db2005c0450016))) (q (ReplayFast.packedGroup 6 0x1e0200ac00b03da055a007c001004a004c83380cd001e008c01380370016006409582b7003a0052007c0230016004c37381e1006e155c007402780be0012011c01f03da008c525800b00260372011c0130046031c01280010e32299a00fc001004a004c833401d800a08541a782cf00ee007400b808a801f1e04051811f10f210ba003c001055a0012000c0cd001e001400f868b06b200042e184e70daa15544518d0e800300040038005001e007c3458359011e1a1427384f509c21b542aa85c305a23c2c0108f1f022202d2003c005001e007c34584f509c2001a00fc0010daa003c00c80090fe21c2400f802704f20ae40158045106a000c73d402b804a004c0fc40278026002401286d50e121fc40008555000a006437881e31afa006c7858541012207e40958019049e35f416f802680430064095824f1afa0b7c01080279c260a940d84021804a004c2ad8033125e0edc0768cca800f023c851835880030024007801f000e1b540028019004e1fc4384802102360c2c0228001005612dc0f7846110cd00ae22680068043002436a8005001e001c00f8021004e1c243f8855506b200b422680090daa1c2400981d5094a18d4015402d8102102c1cf827905163e7c0538c06804f004c342868b0d120f0c1ac80270b8612a2013c68b09ea2562003c6ef0daa003c2aa8005001204ac009800709ea13c4342868b0d120f0c1ac801f05a2059c013818d081625641f14027802602c431a9007026d001e00486d50e12001401386310c6a004c007801f004200ac1a68007129d00ae00c8009003e011400086d50e121fc41ac839f1986044c3164027804e00ac004800f003e1b543778555025600b40b382d100d6047c214402d80260ebc08b802e80570024007801f000a0d3401040278026002400786d5000a0d6400381548043003c0028025003200240958013011e103408d818b036e0ae40228dbc801f001430e86d50012008400781e30de1003e0138019001e008406680090daa33bc2aa812b056e35f400d827b1e1615048568631033d009e00c800f00420334002861d0daa19fc00580090026029c05180a903c212b421780570de21adc0f180690555008636a85550042009c035811e804f008436a867f0aaa00240e883c3023e071c09340218daa1bbc0048cef0cfe002c0098197024e1714316816302a9003e00480050c3a1b543ac82b90422003c2e2834f066a0e7a007c0090daa1d6415c82bb0c3a00140f1834f002209fa002c0cd004200940099067000a0064007832f0dce081400485ab068e047c0164021800a0064007832f0dce08140048555023e181c31285ab000a0064007832f040a155430386e7023e04ac1b880250012004c31284290b460b4434587f1062200aa007c005004a0064004812b0026003c37786e504c2093c16d8d7d00d63db479e801d0042009c2aa905d01f21a2c3f88541051a00c421b8631025e067c015c21903ad009e00286ef00320984095824f05b635f43228f6d0282009c037800b0bfa19c2013c025002619ac833400f8152029c0028025003204ac00986ef0dca098412783b505b60b946be806b1eda191479e8319003a00ac0f0800b029a17f4098895f0ce2147c34d85a5011a37247a78044800b003c0028156801f003c0bf82bc801f0cdc00740058016009400990670016001401280090256004c2aa86d50de2053418e8cfd1ee21dec1628075010e000c007805b0a821fc4123891b004e105c7b6843307320e6c06a855b12be03a405781a906723502007c0050256000c82340058dde0094004812b0026001401a9067001e1fc4342868b05a20a0a007c025002600d483386ef025600e43778025002600d48338009003e1b9c007801902560aec022834304b603fc10e822d00761a1434582d080771c24042821d01ea019201ac00f00121bbc36185e90dce081401a8759007633da01ac6ef001e002436181fb025600141418661006a0aec19a83a50896079201ac6ef040a003c00486c30bd217b40958005068e002c14185ab0dce004c15a8035099a181c1688625009e0c640e28637040204da01ac00f056a002c0314005801e0094009800520ce002c01a82b500c60094009800520ce00243778661066900d60128013000a419c00780090dde1b0c0fd86610dce103c19a800910b2112c03d40058dce1bbc00480350d861d6467b81c7000a00ee3028197063218ea01ac6ef004a04ac01a82bb007305c41b880091f4602741684035801e0ad4004801f0dde006401a80451b8100d60228019025639941758d60801f0094004812b0026003c01a8105057a040c37782b901ee419c021818b033a1fc40308df10c4601443d74035857a00242d586ef068e029c102802d8c0e1892007c009025600b400585ab057a0ca408180f50d0610540538163180e1bbc007402d820a053412c4025819a00d400c8009007e009401c86ef028d009601a803b007e00940048041008e0af405380a1014a040c07a842f009200b466d8d571c3234ac09f80671c1e16c42028092805b006400486e5004a04ac0c5823f02da33ac63d8e811a7204f401680670b6239da024c009006a00ec01f80410dde011c15e80a1014a03d421780250256388c6d4818b05be05b47688d0f03c61fc41098ef4808f002402086ef006a00ec01f812b0026) (q (ReplayFast.packedGroup 4 0x92005c6d500023d2c00480050de1001e004806d00f900167a680008007419c005815480030004012801320ce002c0aa80070006000400280a50022100421e80bd048a031416683a0800f05fc001c0cd003e002c00280090026000c00386ef001a0af410885c50e6d003600386ef0006007c0058013002e099c0f040078006007c0058001004a00640958013080a001c163824f0762078400e812920f200a412581790019001e00f80030016004c0bb81e08007007c005800f0002001401280190256004c00382bd042207dc1a780150036078c0f08557074219ac372878d04ee0bec36481630006039478586f9083603b407180a90fbe350a00dc005069e084400485c500020e8c10383a0802b000400f8005000e0af41a7821100121bbc1d185c50669001e00a80070dde005e0078001004a04ac1118099076e03ac1064007800a001c03590030aae005c04f4015803e002c00280090026078400a82390436091200ac0191afa006c00f800502560adc35a801300160784011834f002a003c372802101ca245c3ef40238002001400c812b011e0c0415b86b700e5007608c895a802b0b2410b8241047631ca007c013004a00048338005006e002c0078013002a029c05181e1085e08e4401804c802b00dc005800f002600540f085570dca) (ReplayFast.packedGroup 1 0x98025001600047a58009000a1bc436b906700063d4c7bf803d0d8617140b18007069e20dc08882710741000e009800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24131 : (runProg 6 (evenMask 217) (s24131,get4 s24131 0) p24131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6333 := (m.poolC false [17, 53] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6335 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h81 h90 h94 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s24131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,(R (R Z5209 u86 86) u90 90),Z1025,Z1025⟩,⟨Z1858,Z5972,Z1858,Z1858⟩,⟨(R u49 Z2694 49),Z7464,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z184,(R (R Z4328 u86 86) u93 93),Z184,Z184⟩,⟨Z1187,Z5360,Z1187,Z1187⟩,⟨Z2053,Z6474,Z2053,Z2053⟩,⟨(R u107 Z3033 107),Z7622,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4801 u86 86),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1387,(R Z5545 u96 96),Z1387,Z1387⟩,⟨(R u43 Z2246 43),Z6857,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3239,Z7838,Z3239,Z3239⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4940,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1583,(R (R Z5676 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u113 Z2512 113),(R Z7242 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,(R (R Z5236 u90 90) u93 93),Z1041,Z1041⟩,⟨Z1885,(R Z6212 u74 74),Z1885,Z1885⟩,⟨(R u126 Z2768 126),Z7484,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4580 u96 96),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1206,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1206,Z1206⟩,⟨Z2097,Z6562,Z2097,Z2097⟩,⟨Z3075,Z7663,Z3075,Z3075⟩⟩,⟨⟨Z512,(R Z4832 u90 90),Z512,Z512⟩,⟨Z1412,(R Z5595 u90 90),Z1412,Z1412⟩,⟨(R u107 Z2278 107),Z7074,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R (R Z4980 u90 90) u93 93),(R (R (R Z930 u81 81) u86 86) u90 90),(R (R (R Z930 u81 81) u86 86) u90 90)⟩,⟨(R (R Z1620 u93 93) u96 96),(R Z5731 u93 93),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨(R u49 Z2532 49),(R Z7283 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5265 u93 93),Z1108,Z1108⟩,⟨Z1972,Z6328,Z1972,Z1972⟩,⟨Z2893,Z7562,Z2893,Z2893⟩⟩,⟨⟨Z331,Z4734,Z331,Z331⟩,⟨Z1255,(R (R (R (R Z5460 u56 56) u86 86) u93 93) u120 120),Z1255,Z1255⟩,⟨Z2179,(R Z6760 u74 74),Z2179,Z2179⟩,⟨Z3099,Z7707,Z3099,Z3099⟩⟩,⟨⟨(R u16 Z577 16),(R Z4859 u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1430,(R Z5622 u90 90),Z1430,Z1430⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7133,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3382⟩,⟨⟨Z979,(R (R (R Z5008 u56 56) u93 93) u120 120),Z979,Z979⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5770 u56 56) u96 96) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),Z7413,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3656⟩⟩,⟨⟨⟨Z159,Z4104,Z159,Z159⟩,⟨Z1165,(R (R Z5303 u56 56) u120 120),Z1165,Z1165⟩,⟨Z2025,Z6404,Z2025,Z2025⟩,⟨Z2970,Z7593,Z2970,Z2970⟩⟩,⟨⟨Z353,(R Z4773 u93 93),Z353,Z353⟩,⟨Z1316,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1316,Z1316⟩,⟨(R u107 Z2229 107),Z6801,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3186 126),Z7758,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z750,Z4897,Z750,Z750⟩,⟨Z1480,(R Z5642 u90 90),Z1480,Z1480⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7217 u74 74),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3500⟩,⟨⟨Z1000,(R (R Z5032 u56 56) u120 120),Z1000,Z1000⟩,⟨(R u43 Z1792 43),(R (R Z5813 u56 56) u120 120),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2651 u56 56),Z7433,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,(R Z5214 u86 86),Z1029,Z1029⟩,⟨Z1867,Z6008,Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z7469,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z188,(R Z4452 u90 90),Z188,Z188⟩,⟨Z1191,(R Z5379 u96 96),Z1191,Z1191⟩,⟨Z2060,Z6488,Z2060,Z2060⟩,⟨(R u107 Z3042 107),Z7632,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z406,(R Z4812 u86 86),Z406,Z406⟩,⟨Z1391,(R (R Z5562 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u43 Z2250 43),Z6870,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3258,Z7851,Z3258,Z3258⟩⟩,⟨⟨Z883,(R (R Z4953 u86 86) u90 90),Z883,Z883⟩,⟨Z1587,Z5699,Z1587,Z1587⟩,⟨(R u113 Z2518 113),(R Z7249 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨Z1051,(R Z5244 u90 90),Z1051,Z1051⟩,⟨Z1889,(R Z6230 u74 74),Z1889,Z1889⟩,⟨Z2807,Z7499,Z2807,Z2807⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4624,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1215,(R (R Z5436 u86 86) u90 90),Z1215,Z1215⟩,⟨(R Z2101 u120 120),Z6668,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3080,Z7671,Z3080,Z3080⟩⟩,⟨⟨(R u43 Z532 43),(R Z4837 u90 90),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1416,(R (R Z5603 u90 90) u93 93),Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z7080,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3318⟩,⟨⟨(R (R (R Z934 u81 81) u86 86) u90 90),(R Z4985 u90 90),(R (R (R Z934 u81 81) u86 86) u90 90),(R (R (R Z934 u81 81) u86 86) u90 90)⟩,⟨(R u16 Z1631 16),(R Z5746 u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2552 113),(R Z7289 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4000 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1150,(R Z5272 u96 96),Z1150,Z1150⟩,⟨(R u70 Z1979 70),Z6335,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2937 113),Z7570,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z336,Z4739,Z336,Z336⟩,⟨Z1278,(R Z5476 u86 86),Z1278,Z1278⟩,⟨(R (R Z2206 u74 74) u110 110),Z6780,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z3103,Z7719,Z3103,Z3103⟩⟩,⟨⟨Z599,(R (R (R Z4864 u56 56) u96 96) u120 120),Z599,Z599⟩,⟨Z1434,(R Z5627 u90 90),Z1434,Z1434⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7190 u74 74),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3432⟩,⟨⟨(R Z986 u81 81),(R Z5016 u96 96),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1748,(R Z5778 u96 96),Z1748,Z1748⟩,⟨(R u113 Z2603 113),Z7418,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3675⟩⟩,⟨⟨⟨Z164,(R Z4196 u86 86),Z164,Z164⟩,⟨Z1175,(R (R Z5314 u86 86) u90 90),Z1175,Z1175⟩,⟨Z2034,Z6420,Z2034,Z2034⟩,⟨(R u126 Z2978 126),Z7606,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z362 16),Z4777,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1323,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1323,Z1323⟩,⟨(R u107 Z2234 107),Z6816,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3195 126),Z7768,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4922 u86 86),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1489 u30 30),(R (R (R Z5647 u56 56) u90 90) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2490 49),(R Z7223 u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩,⟨⟨Z1004,Z5046,Z1004,Z1004⟩,⟨(R u107 Z1827 107),(R (R Z5832 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2663,Z7440,Z2663,Z2663⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1033,(R Z5221 u86 86),Z1033,Z1033⟩,⟨Z1876,Z6140,Z1876,Z1876⟩,⟨(R u113 Z2720 113),Z7474,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z193,(R (R Z4500 u56 56) u120 120),Z193,Z193⟩,⟨Z1195,(R (R Z5404 u56 56) u120 120),Z1195,Z1195⟩,⟨Z2076,Z6502,Z2076,Z2076⟩,⟨Z3052,Z7640,Z3052,Z3052⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4817,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1397,Z5578,Z1397,Z1397⟩,⟨(R u107 Z2270 107),Z6874,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3263⟩,⟨⟨Z898,(R Z4961 u86 86),Z898,Z898⟩,⟨Z1592,(R (R Z5711 u93 93) u96 96),Z1592,Z1592⟩,⟨(R u49 Z2524 49),(R Z7256 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1068,(R (R Z5254 u56 56) u120 120),Z1068,Z1068⟩,⟨(R u45 Z1899 45),Z6302,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2830,Z7508,Z2830,Z2830⟩⟩,⟨⟨Z309,(R (R Z4660 u56 56) u120 120),Z309,Z309⟩,⟨(R Z1225 u56 56),(R (R Z5440 u86 86) u90 90),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6710,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3089,Z7683,Z3089,Z3089⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4845 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1420,(R (R Z5612 u90 90) u96 96),Z1420,Z1420⟩,⟨(R u45 Z2310 45),Z7101,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3326⟩,⟨⟨Z957,(R Z4992 u96 96),Z957,Z957⟩,⟨(R u16 Z1635 16),(R Z5756 u96 96),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2556 113),Z7403,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4035 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,Z5280,Z1154,Z1154⟩,⟨(R Z1990 u110 110),Z6346,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2950,Z7577,Z2950,Z2950⟩⟩,⟨⟨Z344,Z4743,Z344,Z344⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R Z5482 u86 86),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨(R u43 Z2214 43),Z6785,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3124 45),Z7729,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4873,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1449,(R Z5632 u90 90),Z1449,Z1449⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7196 u74 74),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3471⟩,⟨⟨Z991,Z5021,Z991,Z991⟩,⟨Z1772,(R (R (R Z5783 u56 56) u96 96) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2614 113),Z7423,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩⟩,⟨⟨⟨Z172,Z4220,Z172,Z172⟩,⟨Z1179,(R (R Z5342 u90 90) u96 96),Z1179,Z1179⟩,⟨Z2043,Z6434,Z2043,Z2043⟩,⟨(R Z2996 u90 90),Z7612,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u16 Z373 16),Z4781,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1361,(R Z5515 u90 90),Z1361,Z1361⟩,⟨(R u107 Z2238 107),Z6824,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7810,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4927 u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1575,(R Z5658 u93 93),Z1575,Z1575⟩,⟨(R u49 Z2496 49),(R Z7227 u74 74),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3522⟩,⟨⟨Z1016,(R (R Z5053 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1837,(R (R Z5849 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2676 u120 120),Z7447,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3843,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,Z5230,Z1037,Z1037⟩,⟨Z1880,(R Z6186 u74 74),Z1880,Z1880⟩,⟨Z2734,Z7478,Z2734,Z2734⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4572 u96 96),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1200,(R (R Z5418 u86 86) u90 90),Z1200,Z1200⟩,⟨Z2084,Z6530,Z2084,Z2084⟩,⟨Z3067,Z7648,Z3067,Z3067⟩⟩,⟨⟨Z475,(R (R Z4828 u90 90) u96 96),Z475,Z475⟩,⟨Z1408,(R (R Z5588 u90 90) u96 96),Z1408,Z1408⟩,⟨(R u107 Z2274 107),(R Z7040 u74 74),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3274⟩,⟨⟨Z905,(R Z4966 u90 90),Z905,Z905⟩,⟨Z1616,(R Z5720 u93 93),Z1616,Z1616⟩,⟨(R u49 Z2528 49),(R Z7274 u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z5260 u93 93),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1943,Z6310,Z1943,Z1943⟩,⟨(R Z2835 u120 120),Z7526,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z321,(R (R Z4696 u56 56) u120 120),Z321,Z321⟩,⟨(R (R (R Z1249 u86 86) u96 96) u120 120),(R Z5453 u86 86),(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R (R Z1249 u86 86) u96 96) u120 120)⟩,⟨Z2175,(R Z6749 u74 74),Z2175,Z2175⟩,⟨Z3095,Z7691,Z3095,Z3095⟩⟩,⟨⟨(R u107 Z557 107),(R Z4851 u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1426,(R Z5617 u90 90),Z1426,Z1426⟩,⟨(R u109 Z2320 109),Z7106,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3351⟩,⟨⟨Z962,(R (R Z5002 u93 93) u96 96),Z962,Z962⟩,⟨(R Z1647 u30 30),(R Z5763 u96 96),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨Z2575,Z7409,Z2575,Z2575⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,Z5293,Z1160,Z1160⟩,⟨Z2018,Z6354,Z2018,Z2018⟩,⟨Z2962,Z7586,Z2962,Z2962⟩⟩,⟨⟨Z349,Z4750,Z349,Z349⟩,⟨Z1309,(R Z5487 u86 86),Z1309,Z1309⟩,⟨(R u43 Z2225 43),Z6791,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7750,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4889,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1462 u90 90) u96 96),(R Z5637 u90 90),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨Z2435,(R Z7202 u74 74),Z2435,Z2435⟩,Z3493⟩,⟨⟨Z995,Z5026,Z995,Z995⟩,⟨Z1781,Z5802,Z1781,Z1781⟩,⟨Z2628,Z7428,Z2628,Z2628⟩,Z3715⟩⟩,⟨⟨⟨Z177,(R (R Z4240 u56 56) u120 120),Z177,Z177⟩,⟨Z1183,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1183,Z1183⟩,⟨Z2048,Z6446,Z2048,Z2048⟩,⟨(R u43 Z3018 43),Z7618,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z385,Z4790,Z385,Z385⟩,⟨Z1381,(R Z5522 u96 96),Z1381,Z1381⟩,⟨Z2242,Z6835,Z2242,Z2242⟩,⟨Z3234,Z7819,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z795 16),Z4932,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1579,(R Z5667 u96 96),Z1579,Z1579⟩,⟨(R u113 Z2507 113),(R Z7236 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3545⟩,⟨⟨Z1021,Z5203,Z1021,Z1021⟩,⟨Z1849,(R (R Z5863 u56 56) u120 120),Z1849,Z1849⟩,⟨(R Z2680 u120 120),Z7452,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1026,(R Z5210 u86 86),Z1026,Z1026⟩,⟨Z1859,Z5978,Z1859,Z1859⟩,⟨Z2705,Z7466,Z2705,Z2705⟩⟩,⟨⟨Z185,(R (R (R Z4356 u56 56) u86 86) u120 120),Z185,Z185⟩,⟨Z1188,(R (R Z5363 u93 93) u96 96),Z1188,Z1188⟩,⟨Z2054,Z6476,Z2054,Z2054⟩,⟨(R u107 Z3035 107),Z7625,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u70 Z395 70),(R (R Z4802 u86 86) u93 93),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1388,(R Z5546 u96 96),Z1388,Z1388⟩,⟨(R u43 Z2247 43),Z6859,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3244,Z7844,Z3244,Z3244⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4942 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,(R (R Z5683 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u113 Z2513 113),(R Z7244 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R (R Z5237 u90 90) u96 96),Z1042,Z1042⟩,⟨Z1886,(R Z6218 u74 74),Z1886,Z1886⟩,⟨(R u126 Z2777 126),Z7485,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4592,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1209,(R (R (R Z5432 u86 86) u90 90) u93 93),Z1209,Z1209⟩,⟨(R Z2098 u120 120),Z6564,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3076,Z7666,Z3076,Z3076⟩⟩,⟨⟨(R u43 Z519 43),(R Z4833 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1413,(R (R (R Z5598 u90 90) u93 93) u96 96),Z1413,Z1413⟩,⟨Z2294,Z7076,Z2294,Z2294⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R (R Z4981 u90 90) u96 96),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R (R Z5739 u56 56) u93 93) u120 120),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2549 113),(R Z7286 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3606⟩⟩,⟨⟨⟨Z88,Z3889,Z88,Z88⟩,⟨(R (R Z1121 u6 6) u30 30),(R Z5267 u93 93),(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨(R u70 Z1973 70),Z6332,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2902 49),Z7566,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z333,(R Z4736 u86 86),Z333,Z333⟩,⟨Z1266,(R (R (R (R Z5469 u56 56) u86 86) u96 96) u120 120),Z1266,Z1266⟩,⟨(R Z2202 u110 110),(R Z6762 u74 74),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3100,Z7710,Z3100,Z3100⟩⟩,⟨⟨Z579,(R Z4860 u96 96),Z579,Z579⟩,⟨Z1431,(R Z5624 u90 90),Z1431,Z1431⟩,⟨(R u45 Z2330 45),Z7159,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3388⟩,⟨⟨(R Z983 u81 81),(R Z5012 u96 96),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5774 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2590 49),Z7415,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3671⟩⟩,⟨⟨⟨Z160,(R (R Z4108 u56 56) u120 120),Z160,Z160⟩,⟨Z1166,Z5304,Z1166,Z1166⟩,⟨Z2026,Z6406,Z2026,Z2026⟩,⟨(R Z2971 u62 62),Z7594,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4774 u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1317,(R Z5500 u86 86),Z1317,Z1317⟩,⟨(R u107 Z2230 107),Z6805,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u94 Z3188 94) 126),Z7759,(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4898 u56 56) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1481,(R (R (R Z5643 u56 56) u90 90) u120 120),Z1481,Z1481⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7219 u74 74),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3501⟩,⟨⟨Z1001,Z5035,Z1001,Z1001⟩,⟨(R u43 Z1793 43),(R (R Z5819 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2652,Z7434,Z2652,Z2652⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1030,(R Z5215 u86 86),Z1030,Z1030⟩,⟨Z1869,Z6012,Z1869,Z1869⟩,⟨(R u113 Z2714 113),Z7470,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z189,(R Z4468 u90 90),Z189,Z189⟩,⟨Z1192,(R Z5381 u96 96),Z1192,Z1192⟩,⟨Z2062,Z6490,Z2062,Z2062⟩,⟨(R u107 Z3044 107),Z7633,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u1 Z414 1),Z4814,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,Z5567,Z1392,Z1392⟩,⟨(R u43 Z2251 43),Z6871,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3260⟩,⟨⟨Z894,(R (R Z4955 u86 86) u93 93),Z894,Z894⟩,⟨Z1588,Z5701,Z1588,Z1588⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7251 u74 74),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1063,(R Z5247 u93 93),Z1063,Z1063⟩,⟨Z1890,(R Z6232 u74 74),Z1890,Z1890⟩,⟨(R Z2809 u56 56),Z7501,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4628,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1218,(R (R Z5437 u86 86) u90 90),Z1218,Z1218⟩,⟨Z2102,Z6694,Z2102,Z2102⟩,⟨Z3083,Z7676,Z3083,Z3083⟩⟩,⟨⟨(R u107 Z542 107),(R Z4838 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1417,(R (R (R (R Z5604 u56 56) u90 90) u93 93) u120 120),Z1417,Z1417⟩,⟨(R u45 Z2300 45),Z7081,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3320⟩,⟨⟨Z936,(R Z4986 u90 90),Z936,Z936⟩,⟨Z1632,(R (R (R Z5747 u56 56) u93 93) u120 120),Z1632,Z1632⟩,⟨(R u113 Z2553 113),(R Z7292 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4012 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1151,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1151,Z1151⟩,⟨(R u70 Z1982 70),Z6336,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2942,Z7572,Z2942,Z2942⟩⟩,⟨⟨Z340,(R Z4740 u93 93),Z340,Z340⟩,⟨Z1279,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1279,Z1279⟩,⟨(R u43 Z2211 43),Z6781,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3104,Z7721,Z3104,Z3104⟩⟩,⟨⟨Z611,(R Z4865 u96 96),Z611,Z611⟩,⟨Z1435,(R (R (R Z5628 u56 56) u90 90) u120 120),Z1435,Z1435⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7191 u74 74),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3433⟩,⟨⟨(R Z988 u81 81),(R (R (R Z5017 u56 56) u96 96) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1754,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z7419,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3680⟩⟩,⟨⟨⟨Z165,(R Z4204 u90 90),Z165,Z165⟩,⟨Z1176,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1176,Z1176⟩,⟨Z2035,Z6422,Z2035,Z2035⟩,⟨(R u126 Z2983 126),Z7608,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 Z370 16),Z4778,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1327,(R Z5507 u86 86),Z1327,Z1327⟩,⟨(R u107 Z2235 107),Z6817,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z7799,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4924 u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1572,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1572,Z1572⟩,⟨(R u49 Z2491 49),(R Z7224 u74 74),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3517⟩,⟨⟨Z1005,(R (R Z5047 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R (R Z5834 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2669,Z7442,Z2669,Z2669⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1034,Z5223,Z1034,Z1034⟩,⟨Z1877,(R Z6174 u74 74),Z1877,Z1877⟩,⟨(R u113 Z2725 113),Z7475,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4516 u93 93) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1196,(R (R Z5408 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2077,Z6518,Z2077,Z2077⟩,⟨Z3057,Z7641,Z3057,Z3057⟩⟩,⟨⟨Z463,(R (R Z4822 u56 56) u120 120),Z463,Z463⟩,⟨Z1398,Z5580,Z1398,Z1398⟩,⟨(R u107 Z2271 107),Z6879,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3264⟩,⟨⟨Z900,(R (R (R Z4962 u56 56) u86 86) u120 120),Z900,Z900⟩,⟨Z1593,(R (R Z5712 u93 93) u96 96),Z1593,Z1593⟩,⟨(R u49 Z2525 49),(R Z7267 u74 74),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),Z5257,(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨(R u109 Z1918 109),Z6304,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2831,Z7510,Z2831,Z2831⟩⟩,⟨⟨Z310,(R (R Z4680 u56 56) u120 120),Z310,Z310⟩,⟨(R Z1226 u56 56),(R (R Z5443 u86 86) u93 93),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6712,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3092,Z7684,Z3092,Z3092⟩⟩,⟨⟨(R u107 Z551 107),Z4846,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1423,(R (R (R (R Z5613 u56 56) u90 90) u96 96) u120 120),Z1423,Z1423⟩,⟨(R u45 Z2311 45),Z7102,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3327⟩,⟨⟨Z958,Z4997,Z958,Z958⟩,⟨(R u16 Z1642 16),(R (R (R Z5757 u56 56) u96 96) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2557 113),Z7405,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4036 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,(R (R Z5281 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1996,Z6348,Z1996,Z1996⟩,⟨Z2956,Z7578,Z2956,Z2956⟩⟩,⟨⟨Z346,Z4746,Z346,Z346⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5483 u86 86),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u43 Z2222 43),Z6787,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3125 45),Z7732,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z615 u74 74),(R (R Z4879 u56 56) u120 120),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1459,(R Z5633 u90 90),Z1459,Z1459⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7198 u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3488⟩,⟨⟨Z992,Z5022,Z992,Z992⟩,⟨Z1774,(R (R (R Z5785 u56 56) u96 96) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2616 113),Z7424,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3707⟩⟩,⟨⟨⟨Z173,Z4224,Z173,Z173⟩,⟨Z1180,(R Z5343 u90 90),Z1180,Z1180⟩,⟨Z2044,Z6436,Z2044,Z2044⟩,⟨Z2999,Z7613,Z2999,Z2999⟩⟩,⟨⟨(R u70 Z380 70),Z4783,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1362,(R Z5516 u90 90),Z1362,Z1362⟩,⟨(R u107 Z2239 107),Z6825,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,Z7813,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z786 16),Z4928,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1576,(R (R (R Z5659 u56 56) u93 93) u120 120),Z1576,Z1576⟩,⟨(R u49 Z2499 49),(R Z7228 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3527⟩,⟨⟨Z1017,(R Z5195 u90 90),Z1017,Z1017⟩,⟨Z1840,(R (R Z5853 u56 56) u120 120),Z1840,Z1840⟩,⟨(R Z2677 u120 120),Z7448,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,(R (R Z5231 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1882,(R Z6188 u74 74),Z1882,Z1882⟩,⟨(R (R Z2756 u56 56) u62 62),Z7479,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4573 u56 56) u96 96) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R Z5419 u86 86),Z1201,Z1201⟩,⟨Z2086,Z6532,Z2086,Z2086⟩,⟨Z3070,Z7649,Z3070,Z3070⟩⟩,⟨⟨Z479,(R Z4829 u90 90),Z479,Z479⟩,⟨Z1409,(R Z5590 u90 90),Z1409,Z1409⟩,⟨(R u107 Z2275 107),(R Z7049 u74 74),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3283⟩,⟨⟨Z906,Z4970,Z906,Z906⟩,⟨Z1617,(R (R (R Z5721 u56 56) u93 93) u120 120),Z1617,Z1617⟩,⟨(R u49 Z2529 49),(R Z7279 u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R Z5262 u93 93),Z1096,Z1096⟩,⟨Z1955,Z6312,Z1955,Z1955⟩,⟨(R Z2836 u120 120),Z7527,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z322,Z4700,Z322,Z322⟩,⟨(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R Z5456 u86 86) u93 93),(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120)⟩,⟨Z2176,(R Z6751 u74 74),Z2176,Z2176⟩,⟨Z3096,Z7693,Z3096,Z3096⟩⟩,⟨⟨(R u107 Z558 107),(R Z4854 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1427,(R Z5618 u90 90),Z1427,Z1427⟩,⟨(R u109 Z2322 109),Z7116,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352⟩,⟨⟨Z967,(R Z5003 u93 93),Z967,Z967⟩,⟨Z1678,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1678,Z1678⟩,⟨(R u49 Z2576 49),Z7410,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,(R (R Z5294 u56 56) u120 120),Z1161,Z1161⟩,⟨Z2020,Z6372,Z2020,Z2020⟩,⟨Z2966,Z7587,Z2966,Z2966⟩⟩,⟨⟨Z350,Z4768,Z350,Z350⟩,⟨Z1310,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1310,Z1310⟩,⟨(R u107 Z2226 107),Z6792,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),Z7753,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z724,(R (R Z4890 u56 56) u120 120),Z724,Z724⟩,⟨(R Z1463 u90 90),(R Z5638 u90 90),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u16 Z2455 16),(R Z7211 u74 74),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3495⟩,⟨⟨Z996,Z5028,Z996,Z996⟩,⟨Z1782,(R (R Z5803 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2648,Z7429,Z2648,Z2648⟩,Z3716⟩⟩,⟨⟨⟨Z178,Z4244,Z178,Z178⟩,⟨Z1184,(R Z5349 u90 90),Z1184,Z1184⟩,⟨Z2049,Z6448,Z2049,Z2049⟩,⟨(R u43 Z3019 43),Z7619,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z386,(R (R Z4795 u56 56) u120 120),Z386,Z386⟩,⟨Z1382,(R (R Z5532 u93 93) u96 96),Z1382,Z1382⟩,⟨(R u43 Z2243 43),Z6837,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3235,Z7823,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4933 u56 56) u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1580,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1580,Z1580⟩,⟨(R u113 Z2508 113),(R Z7237 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩,⟨⟨Z1022,(R (R Z5204 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1850,(R (R Z5865 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2681,Z7461,Z2681,Z2681⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1027,(R (R Z5211 u86 86) u93 93),Z1027,Z1027⟩,⟨Z1862,Z5984,Z1862,Z1862⟩,⟨(R u113 Z2708 113),Z7467,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z186,(R Z4368 u86 86),Z186,Z186⟩,⟨Z1189,(R Z5377 u96 96),Z1189,Z1189⟩,⟨Z2056,Z6480,Z2056,Z2056⟩,⟨(R u107 Z3037 107),Z7628,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z398,(R (R (R Z4809 u56 56) u86 86) u120 120),Z398,Z398⟩,⟨Z1389,(R (R (R Z5547 u56 56) u96 96) u120 120),Z1389,Z1389⟩,⟨(R u43 Z2248 43),Z6863,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3246,Z7848,Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4944,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1585,(R (R Z5694 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u113 Z2515 113),(R Z7246 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5242 u90 90),Z1044,Z1044⟩,⟨Z1887,(R Z6220 u74 74),Z1887,Z1887⟩,⟨(R (R Z2783 u86 86) u120 120),Z7488,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4596,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1212,(R (R (R Z5433 u86 86) u90 90) u96 96),Z1212,Z1212⟩,⟨(R Z2099 u120 120),Z6616,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3077,Z7667,Z3077,Z3077⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4834 u56 56) u90 90) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1414,(R (R Z5600 u90 90) u93 93),Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z7077,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z4982 u90 90),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨(R (R Z1622 u93 93) u96 96),(R (R (R Z5743 u56 56) u93 93) u120 120),(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨(R u113 Z2550 113),(R Z7287 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3976,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R Z5269 u96 96),Z1148,Z1148⟩,⟨Z1975,Z6333,Z1975,Z1975⟩,⟨(R u113 Z2928 113),Z7567,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z334,Z4737,Z334,Z334⟩,⟨Z1275,(R Z5473 u86 86),Z1275,Z1275⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z6763 u74 74),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z3101,Z7711,Z3101,Z3101⟩⟩,⟨⟨(R u16 Z582 16),(R Z4861 u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1432,(R Z5625 u90 90),Z1432,Z1432⟩,⟨(R u45 Z2331 45),Z7168,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3417⟩,⟨⟨(R Z984 u81 81),(R Z5013 u96 96),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1731,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1731,Z1731⟩,⟨(R u49 Z2591 49),Z7416,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3672⟩⟩,⟨⟨⟨Z162,Z4112,Z162,Z162⟩,⟨Z1167,(R (R Z5307 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2028,Z6410,Z2028,Z2028⟩,⟨(R Z2972 u62 62),Z7595,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z360,Z4775,Z360,Z360⟩,⟨Z1321,(R Z5502 u86 86),Z1321,Z1321⟩,⟨(R u107 Z2232 107),Z6808,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u94 Z3191 94) 126),Z7764,(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4900 u56 56) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1487 u30 30),(R Z5644 u90 90),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7221 u74 74),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3503⟩,⟨⟨Z1002,(R (R Z5038 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u107 Z1815 107),(R (R Z5824 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2653 u56 56),Z7436,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1031,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1031,Z1031⟩,⟨Z1873,Z6118,Z1873,Z1873⟩,⟨(R u113 Z2718 113),Z7472,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z190,Z4492,Z190,Z190⟩,⟨Z1193,Z5392,Z1193,Z1193⟩,⟨Z2064,Z6492,Z2064,Z2064⟩,⟨(R u107 Z3045 107),Z7637,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4815 u93 93),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,(R (R Z5573 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u43 Z2252 43),Z6872,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3261⟩,⟨⟨Z895,(R Z4958 u86 86),Z895,Z895⟩,⟨Z1589,(R (R Z5702 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2522,(R Z7253 u74 74),Z2522,Z2522⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1064,(R Z5248 u96 96),Z1064,Z1064⟩,⟨(R u45 Z1892 45),Z6298,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2810 u56 56),Z7502,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z300,Z4632,Z300,Z300⟩,⟨Z1222,(R (R Z5438 u86 86) u90 90),Z1222,Z1222⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6696,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3085,Z7678,Z3085,Z3085⟩⟩,⟨⟨(R u107 Z545 107),(R Z4839 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1418,(R (R Z5610 u90 90) u96 96),Z1418,Z1418⟩,⟨(R u45 Z2307 45),Z7082,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3322⟩,⟨⟨Z941,(R (R (R Z4987 u56 56) u90 90) u120 120),Z941,Z941⟩,⟨(R u16 Z1633 16),(R (R (R Z5749 u56 56) u93 93) u120 120),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2554 113),Z7399,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1152,(R Z5274 u96 96),Z1152,Z1152⟩,⟨(R u70 Z1985 70),Z6342,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2946,Z7575,Z2946,Z2946⟩⟩,⟨⟨Z341,(R Z4741 u96 96),Z341,Z341⟩,⟨Z1296,(R Z5480 u86 86),Z1296,Z1296⟩,⟨(R u43 Z2212 43),Z6782,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,Z7723,Z3105,Z3105⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4867 u96 96),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1447,(R Z5629 u90 90),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7192 u74 74),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3439⟩,⟨⟨Z989,(R Z5018 u96 96),Z989,Z989⟩,⟨Z1755,(R Z5780 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z7421,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3682⟩⟩,⟨⟨⟨Z166,(R Z4212 u93 93),Z166,Z166⟩,⟨Z1177,(R Z5327 u90 90),Z1177,Z1177⟩,⟨Z2038,Z6426,Z2038,Z2038⟩,⟨(R u126 Z2984 126),Z7610,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u16 Z371 16),Z4779,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1330 u30 30),(R Z5512 u90 90),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2236 107),Z6818,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u94 Z3199 94) 126),Z7804,(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨(R u16 Z783 16),Z4925,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1573,(R Z5651 u90 90),Z1573,Z1573⟩,⟨(R u49 Z2492 49),(R Z7225 u74 74),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3519⟩,⟨⟨Z1007,Z5048,Z1007,Z1007⟩,⟨(R u107 Z1830 107),(R (R Z5843 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2674,Z7443,Z2674,Z2674⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,(R Z5224 u93 93),Z1035,Z1035⟩,⟨Z1878,(R Z6176 u74 74),Z1878,Z1878⟩,⟨(R u113 Z2726 113),Z7476,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4540 u56 56) u93 93) u120 120),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1198,(R (R Z5412 u56 56) u120 120),Z1198,Z1198⟩,⟨Z2080,Z6520,Z2080,Z2080⟩,⟨Z3063,Z7642,Z3063,Z3063⟩⟩,⟨⟨Z469,Z4823,Z469,Z469⟩,⟨Z1401,(R (R Z5581 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u107 Z2272 107),Z6883,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3270⟩,⟨⟨Z901,(R Z4963 u86 86),Z901,Z901⟩,⟨Z1596,(R (R (R (R Z5713 u56 56) u93 93) u96 96) u120 120),Z1596,Z1596⟩,⟨(R u49 Z2526 49),(R Z7270 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R Z5258 u93 93) u96 96),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨(R u109 Z1930 109),Z6306,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2833,Z7511,Z2833,Z2833⟩⟩,⟨⟨Z315,(R (R Z4693 u56 56) u120 120),Z315,Z315⟩,⟨Z1233,(R Z5446 u86 86),Z1233,Z1233⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6733,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3093,Z7687,Z3093,Z3093⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4849 u93 93) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1424,(R (R Z5614 u90 90) u96 96),Z1424,Z1424⟩,⟨(R u45 Z2312 45),Z7104,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3328⟩,⟨⟨Z959,(R (R Z4998 u56 56) u120 120),Z959,Z959⟩,⟨(R u16 Z1644 16),(R Z5758 u96 96),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2558 113),Z7406,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1156,Z5287,Z1156,Z1156⟩,⟨Z2006,Z6350,Z2006,Z2006⟩,⟨Z2960,Z7582,Z2960,Z2960⟩⟩,⟨⟨Z347,(R (R Z4747 u56 56) u120 120),Z347,Z347⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z5484 u56 56) u86 86) u120 120),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨(R u43 Z2223 43),Z6788,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7744,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4885 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1460 u90 90) u96 96),(R (R (R Z5634 u56 56) u90 90) u120 120),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7200 u74 74),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3489⟩,⟨⟨Z993,Z5023,Z993,Z993⟩,⟨Z1779,(R (R Z5792 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z7426,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩,⟨⟨⟨Z175,Z4232,Z175,Z175⟩,⟨Z1181,(R Z5346 u90 90),Z1181,Z1181⟩,⟨Z2046,Z6438,Z2046,Z2046⟩,⟨(R u43 Z3005 43),Z7616,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u70 Z382 70),Z4787,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1365,(R (R (R Z5517 u56 56) u90 90) u120 120),Z1365,Z1365⟩,⟨(R u107 Z2240 107),Z6828,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3220,Z7814,Z3220,Z3220⟩⟩,⟨⟨(R u16 Z787 16),Z4929,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1577,(R Z5662 u93 93),Z1577,Z1577⟩,⟨(R u49 Z2505 49),(R Z7232 u74 74),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3531⟩,⟨⟨Z1018,(R Z5197 u93 93),Z1018,Z1018⟩,⟨Z1841,(R (R Z5857 u56 56) u120 120),Z1841,Z1841⟩,⟨Z2678,Z7449,Z2678,Z2678⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,Z5234,Z1039,Z1039⟩,⟨Z1883,(R Z6196 u74 74),Z1883,Z1883⟩,⟨(R Z2759 u62 62),Z7481,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4575 u56 56) u96 96) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1202,(R (R Z5420 u86 86) u93 93),Z1202,Z1202⟩,⟨Z2090,Z6538,Z2090,Z2090⟩,⟨Z3073,Z7650,Z3073,Z3073⟩⟩,⟨⟨(R Z480 u14 14),(R Z4830 u90 90),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1410,(R Z5593 u90 90),Z1410,Z1410⟩,⟨(R u107 Z2276 107),(R Z7052 u74 74),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3285 u56 56) u62 62)⟩,⟨⟨Z907,(R (R Z4975 u56 56) u120 120),Z907,Z907⟩,⟨Z1618,(R Z5727 u93 93),Z1618,Z1618⟩,⟨(R u49 Z2530 49),(R Z7281 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3884,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1099,(R Z5263 u93 93),Z1099,Z1099⟩,⟨Z1964,Z6318,Z1964,Z1964⟩,⟨(R Z2837 u120 120),Z7542,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z328,(R (R Z4712 u56 56) u120 120),Z328,Z328⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R Z5457 u86 86) u93 93),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨Z2177,(R Z6753 u74 74),Z2177,Z2177⟩,⟨Z3097,Z7695,Z3097,Z3097⟩⟩,⟨⟨Z565,(R (R (R Z4855 u56 56) u93 93) u120 120),Z565,Z565⟩,⟨Z1428,(R Z5620 u90 90),Z1428,Z1428⟩,⟨(R u109 Z2323 109),Z7127,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3357⟩,⟨⟨Z970,(R Z5004 u93 93),Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5767 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2578 49),Z7411,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3653⟩⟩,⟨⟨⟨Z139,(R Z4084 u96 96),Z139,Z139⟩,⟨Z1162,Z5298,Z1162,Z1162⟩,⟨Z2021,Z6388,Z2021,Z2021⟩,⟨(R Z2967 u62 62),Z7590,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z351,(R Z4769 u86 86),Z351,Z351⟩,⟨Z1311,(R Z5493 u86 86),Z1311,Z1311⟩,⟨(R u107 Z2227 107),Z6794,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),Z7755,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4894 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1465 u90 90) u96 96),(R (R (R Z5639 u56 56) u90 90) u120 120),(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨Z2456,(R Z7215 u74 74),Z2456,Z2456⟩,Z3496⟩,⟨⟨Z998,Z5029,Z998,Z998⟩,⟨Z1784,(R (R Z5807 u56 56) u120 120),Z1784,Z1784⟩,⟨(R Z2649 u56 56),Z7431,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨Z181,Z4252,Z181,Z181⟩,⟨Z1185,(R Z5353 u96 96),Z1185,Z1185⟩,⟨Z2050,Z6450,Z2050,Z2050⟩,⟨(R u107 Z3028 107),Z7620,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z389,(R Z4799 u86 86),Z389,Z389⟩,⟨Z1383,(R Z5537 u93 93),Z1383,Z1383⟩,⟨(R u43 Z2244 43),Z6842,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3236,Z7828,Z3236,Z3236⟩⟩,⟨⟨(R u16 Z797 16),Z4934,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1581,(R Z5669 u96 96),Z1581,Z1581⟩,⟨(R u113 Z2509 113),(R Z7238 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3547⟩,⟨⟨Z1023,Z5207,Z1023,Z1023⟩,⟨Z1853,(R (R Z5870 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z7462,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1028,(R Z5213 u86 86),Z1028,Z1028⟩,⟨Z1866,Z6006,Z1866,Z1866⟩,⟨(R u113 Z2712 113),Z7468,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z187,(R (R Z4408 u56 56) u120 120),Z187,Z187⟩,⟨Z1190,(R (R (R Z5378 u56 56) u96 96) u120 120),Z1190,Z1190⟩,⟨Z2058,Z6486,Z2058,Z2058⟩,⟨(R u107 Z3041 107),Z7629,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4810 u86 86),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1390,(R Z5550 u96 96),Z1390,Z1390⟩,⟨(R u43 Z2249 43),Z6869,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3255,Z7849,Z3255,Z3255⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4949,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1586,(R (R Z5698 u56 56) u120 120),Z1586,Z1586⟩,⟨(R u113 Z2516 113),(R Z7247 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3566⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3861,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1050,(R (R (R Z5243 u56 56) u90 90) u120 120),Z1050,Z1050⟩,⟨Z1888,(R Z6228 u74 74),Z1888,Z1888⟩,⟨Z2787,Z7491,Z2787,Z2787⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z4608 u56 56) u120 120),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1213,(R (R Z5435 u86 86) u90 90),Z1213,Z1213⟩,⟨(R Z2100 u120 120),Z6638,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3078,Z7669,Z3078,Z3078⟩⟩,⟨⟨(R u43 Z531 43),(R Z4835 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1415,(R (R Z5601 u90 90) u93 93),Z1415,Z1415⟩,⟨(R u45 Z2298 45),Z7078,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3317⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z4983 u90 90),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1630,(R Z5744 u93 93),Z1630,Z1630⟩,⟨(R u113 Z2551 113),(R Z7288 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1149,(R Z5271 u96 96),Z1149,Z1149⟩,⟨(R u70 Z1976 70),Z6334,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2934 113),Z7568,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z335,(R Z4738 u90 90),Z335,Z335⟩,⟨Z1276,(R Z5474 u86 86),Z1276,Z1276⟩,⟨(R (R Z2204 u74 74) u110 110),Z6779,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z3102,Z7714,Z3102,Z3102⟩⟩,⟨⟨Z589,(R Z4863 u96 96),Z589,Z589⟩,⟨Z1433,(R Z5626 u90 90),Z1433,Z1433⟩,⟨(R u45 Z2334 45),(R Z7189 u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3418⟩,⟨⟨(R Z985 u81 81),(R Z5015 u96 96),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1742,(R Z5776 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2602 113),Z7417,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3674⟩⟩,⟨⟨⟨Z163,Z4120,Z163,Z163⟩,⟨Z1172,(R (R Z5309 u56 56) u120 120),Z1172,Z1172⟩,⟨Z2032,Z6418,Z2032,Z2032⟩,⟨(R u126 Z2973 126),Z7596,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 Z361 16),Z4776,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1322,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1322,Z1322⟩,⟨(R u107 Z2233 107),Z6812,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u94 Z3193 94) 126),Z7765,(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4921,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1488 u30 30),(R Z5646 u90 90),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R Z2486 u80 80),(R Z7222 u74 74),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3505⟩,⟨⟨Z1003,(R (R Z5043 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u107 Z1819 107),(R (R Z5828 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2654 u56 56),Z7438,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3820,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R Z5219 u86 86),Z1032,Z1032⟩,⟨Z1875,Z6120,Z1875,Z1875⟩,⟨(R u113 Z2719 113),Z7473,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z192,Z4496,Z192,Z192⟩,⟨Z1194,(R (R Z5393 u56 56) u120 120),Z1194,Z1194⟩,⟨Z2067,Z6494,Z2067,Z2067⟩,⟨Z3047,Z7639,Z3047,Z3047⟩⟩,⟨⟨(R u65 Z446 65),(R Z4816 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5577 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u107 Z2269 107),Z6873,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3262⟩,⟨⟨Z896,(R Z4959 u86 86),Z896,Z896⟩,⟨Z1591,(R (R Z5704 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u49 Z2523 49),(R Z7255 u74 74),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,Z5253,Z1065,Z1065⟩,⟨(R u45 Z1898 45),Z6300,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2828,Z7507,Z2828,Z2828⟩⟩,⟨⟨Z308,(R (R Z4636 u56 56) u120 120),Z308,Z308⟩,⟨(R Z1223 u56 56),(R (R (R (R Z5439 u56 56) u86 86) u90 90) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6700,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3087,Z7680,Z3087,Z3087⟩⟩,⟨⟨(R u107 Z547 107),Z4844,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,(R (R Z5611 u90 90) u96 96),Z1419,Z1419⟩,⟨(R u45 Z2309 45),Z7100,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3325⟩,⟨⟨Z944,(R Z4988 u90 90),Z944,Z944⟩,⟨Z1634,(R Z5754 u96 96),Z1634,Z1634⟩,⟨(R u113 Z2555 113),Z7401,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,(R Z5276 u96 96),Z1153,Z1153⟩,⟨(R u70 Z1988 70),Z6344,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2949,Z7576,Z2949,Z2949⟩⟩,⟨⟨Z343,Z4742,Z343,Z343⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R Z5481 u86 86),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨(R u43 Z2213 43),Z6783,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),Z7728,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R Z4872 u56 56) u120 120),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1448,(R Z5631 u90 90),Z1448,Z1448⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7194 u74 74),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3465⟩,⟨⟨Z990,(R Z5020 u96 96),Z990,Z990⟩,⟨Z1756,(R Z5782 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z7422,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3683⟩⟩,⟨⟨⟨Z167,(R Z4216 u96 96),Z167,Z167⟩,⟨Z1178,(R (R Z5341 u90 90) u93 93),Z1178,Z1178⟩,⟨Z2041,Z6430,Z2041,Z2041⟩,⟨(R u126 Z2989 126),Z7611,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z372,(R (R Z4780 u56 56) u120 120),Z372,Z372⟩,⟨Z1360,(R Z5513 u90 90),Z1360,Z1360⟩,⟨(R u107 Z2237 107),Z6823,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u94 Z3202 94) 126),Z7808,(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4926 u93 93),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1574,(R (R Z5653 u93 93) u96 96),Z1574,Z1574⟩,⟨(R u49 Z2495 49),(R Z7226 u74 74),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3521⟩,⟨⟨Z1008,(R (R Z5051 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1833,(R (R Z5847 u56 56) u120 120),Z1833,Z1833⟩,⟨(R Z2675 u120 120),Z7445,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,(R Z5225 u96 96),Z1036,Z1036⟩,⟨Z1879,(R Z6182 u74 74),Z1879,Z1879⟩,⟨Z2731,Z7477,Z2731,Z2731⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4560 u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1199,(R (R Z5414 u56 56) u120 120),Z1199,Z1199⟩,⟨Z2082,Z6526,Z2082,Z2082⟩,⟨Z3065,Z7647,Z3065,Z3065⟩⟩,⟨⟨Z474,(R (R Z4827 u90 90) u93 93),Z474,Z474⟩,⟨Z1407,(R (R Z5583 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u107 Z2273 107),(R Z7038 u74 74),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3271⟩,⟨⟨Z904,(R Z4965 u86 86),Z904,Z904⟩,⟨Z1615,(R (R Z5716 u93 93) u96 96),Z1615,Z1615⟩,⟨(R u49 Z2527 49),(R Z7271 u74 74),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z5259 u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1939,Z6308,Z1939,Z1939⟩,⟨(R Z2834 u120 120),Z7525,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z318,(R (R Z4695 u56 56) u120 120),Z318,Z318⟩,⟨(R (R Z1248 u86 86) u96 96),(R (R (R Z5450 u56 56) u86 86) u120 120),(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨Z2155,Z6742,Z2155,Z2155⟩,⟨Z3094,Z7689,Z3094,Z3094⟩⟩,⟨⟨(R u107 Z556 107),(R Z4850 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1425,(R (R Z5616 u90 90) u96 96),Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z7105,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3339⟩,⟨⟨Z960,Z4999,Z960,Z960⟩,⟨(R u16 Z1645 16),(R Z5760 u96 96),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2574,Z7407,Z2574,Z2574⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1159,(R (R Z5288 u56 56) u120 120),Z1159,Z1159⟩,⟨Z2017,Z6352,Z2017,Z2017⟩,⟨Z2961,Z7584,Z2961,Z2961⟩⟩,⟨⟨Z348,Z4748,Z348,Z348⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z5485 u86 86),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u43 Z2224 43),Z6789,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7746,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4886,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5635 u90 90),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7201 u74 74),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3491⟩,⟨⟨Z994,(R (R Z5025 u56 56) u120 120),Z994,Z994⟩,⟨Z1780,(R (R Z5798 u56 56) u120 120),Z1780,Z1780⟩,⟨Z2626,Z7427,Z2626,Z2626⟩,Z3712⟩⟩,⟨⟨⟨Z176,Z4236,Z176,Z176⟩,⟨Z1182,(R Z5347 u90 90),Z1182,Z1182⟩,⟨Z2047,Z6442,Z2047,Z2047⟩,⟨(R u43 Z3009 43),Z7617,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4789 u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1371,(R Z5521 u93 93),Z1371,Z1371⟩,⟨(R u107 Z2241 107),Z6833,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3232,Z7817,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z794 16),Z4931,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1578,(R Z5666 u96 96),Z1578,Z1578⟩,⟨(R u113 Z2506 113),(R Z7234 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩,⟨⟨Z1020,(R Z5198 u96 96),Z1020,Z1020⟩,⟨Z1847,(R (R Z5859 u56 56) u120 120),Z1847,Z1847⟩,⟨(R Z2679 u120 120),Z7451,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1040,(R Z5235 u90 90),Z1040,Z1040⟩,⟨Z1884,(R Z6202 u74 74),Z1884,Z1884⟩,⟨(R (R Z2760 u56 56) u62 62),Z7482,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4576 u56 56) u96 96) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1203,(R Z5423 u86 86),Z1203,Z1203⟩,⟨Z2093,Z6548,Z2093,Z2093⟩,⟨Z3074,Z7651,Z3074,Z3074⟩⟩,⟨⟨(R Z484 u14 14),(R Z4831 u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1411,(R (R (R Z5594 u56 56) u90 90) u120 120),Z1411,Z1411⟩,⟨(R u107 Z2277 107),Z7068,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u126 Z3291 126)⟩,⟨⟨Z908,(R Z4979 u90 90),Z908,Z908⟩,⟨(R (R Z1619 u93 93) u96 96),(R (R (R Z5728 u56 56) u93 93) u120 120),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u49 Z2531 49),(R Z7282 u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3885,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1102,(R (R (R Z5264 u56 56) u93 93) u120 120),Z1102,Z1102⟩,⟨(R Z1965 u6 6),Z6320,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2838 u120 120),Z7546,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z330,(R (R Z4720 u56 56) u120 120),Z330,Z330⟩,⟨Z1254,(R (R Z5459 u86 86) u93 93),Z1254,Z1254⟩,⟨Z2178,(R Z6758 u74 74),Z2178,Z2178⟩,⟨Z3098,Z7696,Z3098,Z3098⟩⟩,⟨⟨(R u16 Z576 16),(R Z4856 u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1429,(R (R (R Z5621 u56 56) u90 90) u120 120),Z1429,Z1429⟩,⟨(R u109 Z2325 109),Z7131,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3359⟩,⟨⟨Z971,(R Z5006 u93 93),Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5769 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),Z7412,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3654⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,⟨Z1164,(R (R Z5299 u56 56) u120 120),Z1164,Z1164⟩,⟨Z2022,Z6402,Z2022,Z2022⟩,⟨(R Z2968 u62 62),Z7591,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z352,(R Z4771 u90 90),Z352,Z352⟩,⟨Z1315,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1315,Z1315⟩,⟨(R u107 Z2228 107),Z6800,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3185 126),Z7757,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u16 Z732 16),Z4895,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1477,(R Z5640 u90 90),Z1477,Z1477⟩,⟨(R Z2482 u110 110),(R Z7216 u74 74),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3498⟩,⟨⟨Z999,Z5031,Z999,Z999⟩,⟨(R u43 Z1789 43),(R (R Z5811 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u56 56),Z7432,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3722⟩⟩,⟨⟨⟨Z182,(R Z4324 u86 86),Z182,Z182⟩,⟨Z1186,(R (R Z5359 u56 56) u120 120),Z1186,Z1186⟩,⟨Z2051,Z6462,Z2051,Z2051⟩,⟨(R u107 Z3031 107),Z7621,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u70 Z391 70),(R (R Z4800 u86 86) u90 90),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1386,(R Z5541 u93 93),Z1386,Z1386⟩,⟨(R u43 Z2245 43),Z6844,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3237,Z7837,Z3237,Z3237⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z4939 u90 90),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1582,(R Z5671 u96 96),Z1582,Z1582⟩,⟨(R u113 Z2511 113),(R Z7240 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3553⟩,⟨⟨Z1024,(R Z5208 u86 86),Z1024,Z1024⟩,⟨Z1856,Z5903,Z1856,Z1856⟩,⟨(R u49 Z2688 49),Z7463,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24131 ok24131)
