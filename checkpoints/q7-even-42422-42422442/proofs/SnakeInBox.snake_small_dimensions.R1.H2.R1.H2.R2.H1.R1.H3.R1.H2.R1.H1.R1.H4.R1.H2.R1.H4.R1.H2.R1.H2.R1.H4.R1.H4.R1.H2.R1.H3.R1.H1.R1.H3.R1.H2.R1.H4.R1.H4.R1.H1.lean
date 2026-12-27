import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s33935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 9003074065242245660740) (lf 57349)) (node (lf 10847144904496058220550) (lf 837756396002066460) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124496039062568972) (lf 1144016568389730362) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9298240007367613317292) (lf 140750105968652) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 900799099506311300) (lf 1135014318145765392) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 1135017065582231580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117540287063797563540) (lf 116009215295500) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329300533) (lf 1044938477575929876) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671480967) (lf 927848737165393964) (lf 10671480967) (lf 10671480967)) (node (lf 1564851) (lf 9371846796239801221150) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 6051162634893771505672) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 140753058922600) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 153933104447496) (lf 711647907975233552) (lf 153933104447496) (lf 153933104447496)) (node (lf 97926681079912863791333380) (lf 8855274919476792344620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 6493893502061884063756) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 855787294702420010) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 10994520700901422022666) (lf 116553870016540) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306960629901) (lf 9372080998813587701818) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734831) (lf 846766899428884494) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624500363) (lf 109964249595932) (lf 13624500363) (lf 13624500363)) (node (lf 16040583339) (lf 131948912312348) (lf 16040583339) (lf 16040583339)) (node (lf 1777875) (lf 116009886548010) (lf 1777875) (lf 1777875)) (node (lf 2105589) (lf 103365100175396) (lf 2105589) (lf 2105589))) (node (node (lf 97316511015049) (lf 131952334995508) (lf 97316511015049) (lf 97316511015049)) (node (lf 103916399648923) (lf 9372026940224896368670) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401457348696) (lf 747685508200841224) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249067261) (lf 846773497975144484) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550627475) (lf 711647909451644944) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 9371900847131911159852) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 801728703997820940) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3326251) (lf 7231925414389403238448) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 102258474123292) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214409) (lf 131948912312384) (lf 13893214409) (lf 13893214409)) (node (lf 1657386792527921200) (lf 103364831641620) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 81000834017453136398098442) (lf 878296495940796446) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416605713) (lf 774706000816341022) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368585) (lf 116011094540324) (lf 14564368585) (lf 14564368585)) (node (lf 16980599019) (lf 882798996190953514) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 116561319460928) (lf 1204243) (lf 1204243)) (node (lf 138551150198956) (lf 6442876968) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892515) (lf 1153011673687425032) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 1153029267752779812) (lf 3547567) (lf 3547567))) (node (node (lf 105014166282383) (lf 8855211853688846254096) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490512069) (lf 116553870213172) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 8781388846397831544844) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 8707908134668730171440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 13086556195) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884139) (lf 1080966172666970140) (lf 130304812884139) (lf 130304812884139)) (node (lf 942163) (lf 1135019264605683788) (lf 942163) (lf 942163)) (node (lf 17248952553) (lf 846770198366470164) (lf 17248952553) (lf 17248952553))) (node (node (lf 1171471) (lf 1080971123556745246) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 7527109338470707314718) (lf 132503030833297) (lf 132503030833297)) (node (lf 2056415) (lf 140751649718314) (lf 2056415) (lf 2056415)) (node (lf 141304224768189) (lf 1098976176351641650) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10000416900) (lf 954876383787122766) (lf 10000416900) (lf 10000416900)) (node (lf 17114325151) (lf 954873077803057192) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 846774595607740424) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 882808892198256678) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 1080943082922835984) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 116554675683380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639725) (lf 6567833600744187363340) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424585) (lf 1062953978281427006) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1153055660595642472) (lf 1106053)) (node (lf 1892519) (lf 954849988058529820) (lf 1892519) (lf 1892519)) (node (lf 15906480331) (lf 8855355991966666555450) (lf 15906480331) (lf 15906480331)) (node (lf 62129856897103) (lf 9003056020057410568204) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1138699) (lf 10939072540) (lf 1138699) (lf 1138699)) (node (lf 11879669903) (lf 112156629106716) (lf 11879669903) (lf 11879669903)) (node (lf 729171) (lf 950352989259120652) (lf 729171) (lf 729171)) (node (lf 16980549875) (lf 1153025968144105492) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187857) (lf 107214866432052) (lf 1187857) (lf 1187857)) (node (lf 1564823) (lf 927828391100006430) (lf 1564823) (lf 1564823)) (node (lf 14832804045) (lf 7231754255613330292744) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902529118) (lf 140753461575790) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 153937533632520) (lf 837748699420655632) (lf 153937533632520) (lf 153937533632520)) (node (lf 125907840344261) (lf 927836086473326636) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 6051198665889813790732) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 1071960076816597034) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 139646432772124) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028197556239) (lf 1135017065582231616) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718439) (lf 846770197963816974) (lf 17114718439) (lf 17114718439))) (node (node (lf 42332338626571) (lf 116561319460892) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040386703) (lf 1144046255204073500) (lf 16040386703) (lf 16040386703)) (node (lf 1728711) (lf 14161510560) (lf 1728711) (lf 1728711)) (node (lf 2105577) (lf 1071946882005975076) (lf 2105577) (lf 2105577))) (node (node (lf 11879456911) (lf 918841538850160698) (lf 11879456911) (lf 11879456911)) (node (lf 138001528610987) (lf 94562295316520) (lf 138001528610987) (lf 138001528610987)) (node (lf 843877) (lf 103364831543304) (lf 843877) (lf 843877)) (node (lf 141304291885296) (lf 1153018272636338212) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10478164980977407000588) (lf 7822131135164449013776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503794375) (lf 9372026947921477763116) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461640) (lf 1062937482385784844) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244337) (lf 9002812845468741419056) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 113254932578332) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893181585) (lf 1144046255204073536) (lf 13893181585) (lf 13893181585)) (node (lf 132507192107185) (lf 1071944682177413140) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112709673787531) (lf 89620801388574) (lf 112709673787531) (lf 112709673787531)) (node (lf 62126769446953) (lf 8855211861385427648542) (lf 62126769446953) (lf 62126769446953)) (node (lf 1007709) (lf 140752454975524) (lf 1007709) (lf 1007709)) (node (lf 17114816699) (lf 140748898172970) (lf 17114816699) (lf 17114816699))) (node (node (lf 12013707411) (lf 131954482479168) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 954865381221548072) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990851) (lf 8707610875103090622472) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 1153051257985663012) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843072142) (lf 79171280076816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512009) (lf 139646432968756) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 6494001588452941152268) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 1153051258790969392) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 711647908310794256) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 112155286831132) (lf 130304007577765) (lf 130304007577765)) (node (lf 1990867) (lf 1135020364117311566) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014896) (lf 846773496901402644) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9961376916589078724614) (lf 94568939094056) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11289920812058490978322) (lf 8855274911780210950174) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728667) (lf 140752455090226) (lf 1728667) (lf 1728667)) (node (lf 141304224719069) (lf 127555966599272) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 116558232961156) (lf 116561319559252) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028272) (lf 116554675683368) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241477) (lf 1044938476770623496) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 140750106181670) (lf 3424537) (lf 3424537))) (node (node (lf 29140078370853) (lf 8855355968876922372112) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893214411) (lf 131948912312372) (lf 13893214411) (lf 13893214411)) (node (lf 139104396091597) (lf 8707655913298387664908) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359055) (lf 1071964476071067716) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1144001175226662940) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 8855392020763685584954) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584177088541573222) (lf 1153052355886694412) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5033517067) (lf 102265520603164) (lf 5033517067) (lf 5033517067)) (node (lf 16040468647) (lf 954876376337989660) (lf 16040468647) (lf 16040468647)) (node (lf 680007) (lf 950352989393338382) (lf 680007) (lf 680007)) (node (lf 16980549845) (lf 9003074038853966594068) (lf 16980549845) (lf 16980549845))) (node (node (lf 26939175837705) (lf 13086752820) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638576115755) (lf 954849988864278558) (lf 34638576115755) (lf 34638576115755)) (node (lf 794719) (lf 6051171642093026263048) (lf 794719) (lf 794719)) (node (lf 141304358985967) (lf 8560036937906308562980) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1946378251) (lf 927820693310242832) (lf 1946378251) (lf 1946378251)) (node (lf 125908377247941) (lf 1135001672419377196) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227529) (lf 7231790286609372577804) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227943) (lf 1153029268155433002) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 900814488306286620) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322920488879339945998) (lf 1080976068271767616) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 1044938477173276686) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 13087014940) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071953479747289230) (lf 837756396002148382) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 999917878626533526) (lf 127557510103144) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2056315) (lf 792724804620124198) (lf 2056315) (lf 2056315))) (node (node (lf 97317584773261) (lf 954870335869190202) (lf 97317584773261) (lf 97317584773261)) (node (lf 9224227824150620029098) (lf 954857684640038952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 1098966279136378888) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 855787294299766820) (lf 3227907) (lf 3227907))) (node (node (lf 1279072873654419468) (lf 774698303698042896) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8486430125394151096454) (lf 954865381221548084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 6125057699778824273932) (lf 7449960491) (lf 7449960491)) (node (lf 3277107) (lf 1062952877964492848) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 138546787024924) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174915729) (lf 1080973869248675912) (lf 16174915729) (lf 16174915729)) (node (lf 141303419363505) (lf 846766899831537684) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 112711552868493) (lf 927848736225869854) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161333661736) (lf 918821190502875166) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1007643) (lf 950357389318963242) (lf 1007643) (lf 1007643)) (node (lf 2072701) (lf 882802294725836848) (lf 2072701) (lf 2072701))) (node (node (lf 1946329107) (lf 918844288233209928) (lf 1946329107) (lf 1946329107)) (node (lf 1564859) (lf 109955995140136) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 846770197561163784) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 8707628905994274553894) (lf 3244301) (lf 3244301))) (node (node (lf 10805821584) (lf 837748699823554576) (lf 10805821584) (lf 10805821584)) (node (lf 13490495625) (lf 1080973869248479284) (lf 13490495625) (lf 13490495625)) (node (lf 68726792233005) (lf 6494019602851450667020) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178821) (lf 140750106279986) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899086345) (lf 89619861766160) (lf 4899086345) (lf 4899086345)) (node (lf 103915460010125) (lf 131948912050204) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762089264516544363790356) (lf 9372026969911710318676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 8781442893991406600212) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 13086752808) (lf 9731956875) (lf 9731956875)) (node (lf 16308986035) (lf 918821190502973470) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956932425629850) (lf 134155385405556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224522429) (lf 17181409440) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 253975) (lf 131952334995552) (lf 253975) (lf 253975)) (node (lf 565315) (lf 94562295382060) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 140750105935880) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 846773498377797674) (lf 3440925) (lf 3440925))) (node (node (lf 125905692565637) (lf 9371900831738748370960) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893197963) (lf 1144046255204073524) (lf 13893197963) (lf 13893197963)) (node (lf 139104127590573) (lf 8707664920497642422284) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391829) (lf 1099005865044639848) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 4295295004) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832738445) (lf 1135009369001033786) (lf 14832738445) (lf 14832738445)) (node (lf 16175194347) (lf 103364831592462) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 4496818204) (lf 13624254603) (lf 13624254603)) (node (lf 12819194023) (lf 116554675683356) (lf 12819194023) (lf 12819194023)) (node (lf 778263) (lf 140752454844436) (lf 778263) (lf 778263)) (node (lf 8523800691) (lf 747687708834709540) (lf 8523800691) (lf 8523800691))) (node (node (lf 1225005488064790536) (lf 116559171977268) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 105016045559987) (lf 1080950779504492574) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827023) (lf 846758102933078024) (lf 1827023) (lf 1827023)) (node (lf 1153061709118423230) (lf 846770199440212004) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 3959676955) (lf 1134986279256293392) (lf 3959676955) (lf 3959676955)) (node (lf 7822338331541218279556) (lf 7822338316140471222316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040680) (lf 738678309214519308) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195179) (lf 1153051258388316202) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 94564442800156) (lf 1417261) (lf 1417261)) (node (lf 16040714383) (lf 1135020364117164096) (lf 16040714383) (lf 16040714383)) (node (lf 62129722695729) (lf 738678309751390228) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42334217805837) (lf 138551552344092) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 954849988058611742) (lf 1450033) (lf 1450033)) (node (lf 729173) (lf 134155385176180) (lf 729173) (lf 729173)) (node (lf 8523833459) (lf 140748629737510) (lf 8523833459) (lf 8523833459))) (node (node (lf 10805715081) (lf 1144021520219095098) (lf 10805715081) (lf 10805715081)) (node (lf 9224227823600260169882) (lf 1144008871808172072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 846766899026231304) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 1071960076413943844) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777399830) (lf 1080943082922639376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12101532535098123534404) (lf 1144016568389681204) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726091) (lf 846766899294666764) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 1153025970023153712) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 103915460059301) (lf 918836583665713180) (lf 103915460059301) (lf 103915460059301)) (node (lf 131955221430416) (lf 8855392030659290234956) (lf 131955221430416) (lf 131955221430416)) (node (lf 132507057856689) (lf 6494001592850987663380) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7527046280383705464964) (lf 86867861331998) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494649641645356941328) (lf 1080950779504132126) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1810635) (lf 1044951123436044330) (lf 1810635) (lf 1810635)) (node (lf 1711436586065690716) (lf 1098975076840013872) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 5704491029) (lf 954875284275494988) (lf 5704491029) (lf 5704491029)) (node (lf 17114325179) (lf 6442975272) (lf 17114325179) (lf 17114325179)) (node (lf 7852630117) (lf 8560081958509419560968) (lf 7852630117) (lf 7852630117)) (node (lf 3293455) (lf 8707655927592038826022) (lf 3293455) (lf 3293455))) (node (node (lf 319523) (lf 9371783738148436525072) (lf 319523) (lf 319523)) (node (lf 15638143177) (lf 1144026463994478644) (lf 15638143177) (lf 15638143177)) (node (lf 110016824881924623227781164) (lf 8560054939110678544396) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3293509) (lf 1153051258925187122) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110510650499207) (lf 900827137522073616) (lf 110510650499207) (lf 110510650499207)) (node (lf 6936768500368374268044) (lf 927851479636181020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330671253) (lf 1144052852273938528) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415253) (lf 8707664924895688933396) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 113810124972175) (lf 138551552344104) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412501) (lf 1134993975837982750) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389402717) (lf 140753461993582) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 1062957274937262148) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237139) (lf 139651063988320) (lf 1237139) (lf 1237139)) (node (lf 1613893) (lf 837764092986343468) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1153051256106614792) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359007) (lf 9002803834970951778346) (lf 3359007) (lf 3359007))) (node (node (lf 125355399856260) (lf 9372026932528314974224) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 954865381221597242) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167084) (lf 1044938477039058956) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359067) (lf 140753327587436) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 1153051260133146692) (lf 90117)) (node (lf 10847144904496058220550) (lf 86865713807388) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124504285601153036) (lf 900822186498523194) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 8707745985290935238668) (lf 1957999) (lf 1957999))) (node (node (lf 109960357789828) (lf 1144021517400522768) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 1144024264971190300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834406036) (lf 122606285062156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 1062952876085444628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706439) (lf 1080971124496269356) (lf 13892706439) (lf 13892706439)) (node (lf 1466535) (lf 7822338308443889827870) (lf 1466535) (lf 1466535)) (node (lf 8389369933) (lf 6272523563778688778248) (lf 8389369933) (lf 8389369933)) (node (lf 9445872510601273245884) (lf 1071986464424575084) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1261056275651919880) (lf 79167521783824) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 97926681115941660810297348) (lf 9297996777246626889772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 846754804666581004) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 882808892466692138) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (node (lf 10994736881380184383522) (lf 6442778652) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8707854107422429315212) (lf 918844280247222336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194319) (lf 7231862345302922264590) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 112163272884252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419471) (lf 138546787385372) (lf 16040419471) (lf 16040419471)) (node (lf 1827033) (lf 122606956314666) (lf 1827033) (lf 1827033)) (node (lf 16443580633) (lf 882795697656070180) (lf 16443580633) (lf 16443580633))) (node (node (lf 9731956873) (lf 131954482479156) (lf 9731956873) (lf 9731956873)) (node (lf 103916399583387) (lf 9372080983420424912926) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457348696) (lf 765699906710355976) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002353) (lf 8560081973902582349860) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12550627467) (lf 6862900443329807499280) (lf 12550627467) (lf 12550627467)) (node (lf 5302198343) (lf 1080958476085887020) (lf 5302198343) (lf 5302198343)) (node (lf 16175145191) (lf 103364831576076) (lf 16175145191) (lf 16175145191)) (node (lf 3391789) (lf 8560090987698906873904) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 4295393308) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174932173) (lf 138546787385408) (lf 16174932173) (lf 16174932173)) (node (lf 132507192107241) (lf 855771900063236116) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81000834017453136196747268) (lf 89620801290270) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62126769446957) (lf 774706001621647390) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777877) (lf 122608164306980) (lf 1777877) (lf 1777877)) (node (lf 16980598971) (lf 1044928582776586282) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 10939531328) (lf 3422724115) (lf 3422724115)) (node (lf 16912982188) (lf 138546787024936) (lf 16912982188) (lf 16912982188)) (node (lf 1990891) (lf 6494001586253917896712) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 8781695104366632828964) (lf 3178761) (lf 3178761))) (node (node (lf 8191075032088930599054) (lf 9297933711458680799248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595147973) (lf 6442975284) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 9002749775282748817420) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 9003056039848619868208) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 107214866432035) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 1135009369000722460) (lf 130303739125901) (lf 130303739125901)) (node (lf 679955) (lf 1144026463994642508) (lf 679955) (lf 679955)) (node (lf 141303419314353) (lf 8707628896098669903892) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 43432789811215) (lf 1134996726899245086) (lf 43432789811215) (lf 43432789811215)) (node (lf 131953275011216) (lf 7600896314765679738910) (lf 131953275011216) (lf 131953275011216)) (node (lf 1826971) (lf 116011094638640) (lf 1826971) (lf 1826971)) (node (lf 139105067245805) (lf 140749435043890) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 116558232961156) (lf 113262784675918) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325151) (lf 954875276826345512) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 8707664918298619166728) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 1044938478783889446) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 1134986279256588304) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1080980466318344244) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 846773496364531724) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391821) (lf 140750240579646) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1153052362329145452) (lf 1138821)) (node (lf 26940786663461) (lf 86867861291036) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980237) (lf 9371864826031473524794) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574799) (lf 1153049057351761932) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1006739467) (lf 13086556188) (lf 1006739467) (lf 1006739467)) (node (lf 16040468651) (lf 1080976068271767580) (lf 16040468651) (lf 16040468651)) (node (lf 729159) (lf 116011094343692) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 8707745989688981749780) (lf 16443662549) (lf 16443662549))) (node (node (lf 9346855575561) (lf 4295393315) (lf 9346855575561) (lf 9346855575561)) (node (lf 1368215) (lf 8855364983772758523934) (lf 1368215) (lf 1368215)) (node (lf 16980353237) (lf 8707493781512778776584) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902398014) (lf 140753864228980) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 79169132396560) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 954857684640202796) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 6272559594774731063308) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 1098981674580869162) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 94561490010140) (lf 12550774955) (lf 12550774955)) (node (lf 61028197523471) (lf 927853678659469376) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911055) (lf 1153014972625010702) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217674763) (lf 6442737692) (lf 42334217674763) (lf 42334217674763)) (node (lf 16040583311) (lf 1144052852273938460) (lf 16040583311) (lf 16040583311)) (node (lf 1728663) (lf 12617777247) (lf 1728663) (lf 1728663)) (node (lf 2105561) (lf 1098968479770247204) (lf 2105561) (lf 2105561))) (node (node (lf 88520417976457) (lf 927848738104918074) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816351084699) (lf 900814488306286632) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 882793497022201864) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 846774597486788644) (lf 3162371) (lf 3162371))) (node (node (lf 1279072873654468628) (lf 711647912404434960) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13490512007) (lf 9372080991117006307372) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 1071944681640542220) (lf 1925227) (lf 1925227)) (node (lf 3309873) (lf 855787295105073200) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 116553870114844) (lf 59926672416781) (lf 59926672416781)) (node (lf 16174932113) (lf 1144052852273938496) (lf 16174932113) (lf 16174932113)) (node (lf 16175194345) (lf 1098966279941685268) (lf 16175194345) (lf 16175194345))) (node (node (lf 112711552835723) (lf 107212987432990) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695639569) (lf 9297933719155262193694) (lf 62125695639569) (lf 62125695639569)) (node (lf 761883) (lf 950352991003951142) (lf 761883) (lf 761883)) (node (lf 16846315707) (lf 801737501433020464) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 138549404860480) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956063) (lf 102261024309288) (lf 69823350956063) (lf 69823350956063)) (node (lf 1597603) (lf 8781397851398063046664) (lf 1597603) (lf 1597603)) (node (lf 3326217) (lf 1153055656032239652) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140077751713934) (lf 1080943082922737680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 918844280247222324) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 846767998806310924) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506497) (lf 9003083061446384140336) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2751537159) (lf 711647910458277904) (lf 2751537159) (lf 2751537159)) (node (lf 103915728511117) (lf 113254932676636) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728659) (lf 1080980466318442580) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 7231916391796985692180) (lf 7852679219) (lf 7852679219))) (node (node (lf 9961593089371192508422) (lf 107213926793256) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 92487031319405306755432466) (lf 9297996769550045495326) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2056395) (lf 104466221785150) (lf 2056395) (lf 2056395)) (node (lf 141304224719037) (lf 129754989854828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14228299908) (lf 1080980471888609364) (lf 14228299908) (lf 14228299908)) (node (lf 175926223028272) (lf 131948912312360) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 1062952875280138248) (lf 15638241445) (lf 15638241445)) (node (lf 3522841) (lf 8781695105466144456742) (lf 3522841) (lf 3522841))) (node (node (lf 88255274378863047984037892) (lf 954842292282884112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 138546787385396) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 9002803818478277361676) (lf 139104396091565) (lf 139104396091565)) (node (lf 3457359) (lf 140750643232836) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 94560953106460) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480325) (lf 9298113878533520130106) (lf 15906480325) (lf 15906480325)) (node (lf 13503521126143666995278) (lf 1153055654421626892) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9597722763) (lf 107214866432028) (lf 9597722763) (lf 9597722763)) (node (lf 12819243151) (lf 113256140750876) (lf 12819243151) (lf 12819243151)) (node (lf 974931) (lf 116009215361044) (lf 974931) (lf 974931)) (node (lf 16443547861) (lf 1153051256911921172) (lf 16443547861) (lf 16443547861))) (node (node (lf 1224988445433233416) (lf 112163272884276) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11585104751532957909018) (lf 8855392005370522796062) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778319) (lf 846754804398145544) (lf 778319) (lf 778319)) (node (lf 141304358985919) (lf 8781397866791225835556) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 3959660571) (lf 954842291477118992) (lf 3959660571) (lf 3959660571)) (node (lf 117111747289221) (lf 7527172396562072010796) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454227497) (lf 8559955859918876213260) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309863) (lf 8707908131370195288106) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 12550758539) (lf 918828887084204060) (lf 12550758539) (lf 12550758539)) (node (lf 12322920488879339913230) (lf 1144026463994478656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 1062952875682791438) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143965709) (lf 131952334995484) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731369614) (lf 86865713889310) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1777753) (lf 129756533358700) (lf 1777753) (lf 1777753)) (node (lf 8523849851) (lf 103365234393126) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805715085) (lf 107214866743354) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150620029082) (lf 94564442800168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 140748226887688) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 882808892064038948) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 79169132494864) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 102261024309300) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 6272631652368769122316) (lf 7181262891) (lf 7181262891)) (node (lf 3391797) (lf 1071960077219250224) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511147) (lf 139646432870428) (lf 103915728511147) (lf 103915728511147)) (node (lf 16174882961) (lf 1135017065582428232) (lf 16174882961) (lf 16174882961)) (node (lf 16175194289) (lf 7231862348601457147924) (lf 16175194289) (lf 16175194289))) (node (node (lf 112711552835717) (lf 954849988058570782) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914660876304) (lf 927828389891833886) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584825608356753915930) (lf 116011094589482) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347548) (lf 1044931881311469616) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 46732801122323) (lf 954873085252239432) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819325087) (lf 112155286831144) (lf 12819325087) (lf 12819325087)) (node (lf 7852597349) (lf 8707628889501600137224) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 6567833615037838524454) (lf 3293453) (lf 3293453))) (node (node (lf 10805821584) (lf 7822257235954015617040) (lf 10805821584) (lf 10805821584)) (node (lf 128107668906181) (lf 954875276826345524) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016382146554406048989228) (lf 6567806579146423091212) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3195205) (lf 8707746006181656166450) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 107212047810576) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884133) (lf 138546787123228) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632852) (lf 9372081013107238862932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 9002803822876323872788) (lf 16846315699) (lf 16846315699))) (node (node (lf 87420906365063) (lf 109964249595944) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376418857106) (lf 954849988058808350) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810525) (lf 17181597884) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 1062953976402378814) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 188423) (lf 131954482479200) (lf 188423) (lf 188423)) (node (lf 1614019) (lf 94564442865708) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1153029265873731592) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 7231916403891613597738) (lf 3473693) (lf 3473693))) (node (node (lf 94569074278532) (lf 1080943082923098128) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634004080183119200394) (lf 1144052852273938484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307497500845) (lf 1153019370537369612) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424597) (lf 140753059151976) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 109955994943516) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906480269) (lf 1144016568389992506) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735783) (lf 1062937482520002574) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11476787339) (lf 13086752796) (lf 11476787339) (lf 11476787339)) (node (lf 11476983951) (lf 1080980466318344220) (lf 11476983951) (lf 11476983951)) (node (lf 974919) (lf 116009483894820) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 765702107344224292) (lf 8523800679) (lf 8523800679))) (node (node (lf 79724190736521) (lf 116553870237748) (lf 79724190736521) (lf 79724190736521)) (node (lf 105016045559979) (lf 1134993975838244894) (lf 105016045559979) (lf 105016045559979)) (node (lf 2089183) (lf 8707529810309797806088) (lf 2089183) (lf 2089183)) (node (lf 9445881521099197104318) (lf 8707628904894762926116) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671579283) (lf 1143993478645252112) (lf 10671579283) (lf 10671579283)) (node (lf 8412634141899923931268) (lf 918828888426643500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 747685508469276684) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244331) (lf 1153052357899960362) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 1080958476085461020) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532717199) (lf 116554675683392) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792662171752) (lf 765699907515662356) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 80999653353768227677749252) (lf 139648916504604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 86867861372958) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288969) (lf 17181696160) (lf 6510288969) (lf 6510288969)) (node (lf 8523833403) (lf 792727003643379754) (lf 8523833403) (lf 8523833403))) (node (node (lf 11879456905) (lf 109964249595968) (lf 11879456905) (lf 11879456905)) (node (lf 139100906021037) (lf 4295393320) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925351) (lf 7231862342004387381256) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1098981674178215972) (lf 3318163) (lf 3318163))) (node (node (lf 10551960982613777399822) (lf 6862963493724590800912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12101460469257547055112) (lf 109955995140148) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726059) (lf 7231862344203410636812) (lf 15906726059) (lf 15906726059)) (node (lf 3162431) (lf 8707746005082144538672) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 927843783054671900) (lf 95119232770189) (lf 95119232770189)) (node (lf 131955221397648) (lf 9298113888429124780108) (lf 131955221397648) (lf 131955221397648)) (node (lf 17248952557) (lf 846767999343181844) (lf 17248952557) (lf 17248952557))) (node (node (lf 918828891648401546) (lf 89620801650718) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686289) (lf 1134993975837884446) (lf 11879686289) (lf 11879686289)) (node (lf 2056413) (lf 1062965521945559082) (lf 2056413) (lf 2056413)) (node (lf 1711436585663037532) (lf 140749300826160) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5704687637) (lf 1080976073842098252) (lf 5704687637) (lf 5704687637)) (node (lf 140200551866527) (lf 131948912050216) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693637) (lf 8707655911099364409352) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 9002803832771928522790) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 900799095143661584) (lf 352291) (lf 352291)) (node (lf 14564270217) (lf 954876376337989684) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091627) (lf 8707628891700623392780) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342661) (lf 1153052358436831282) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110510650499205) (lf 918841536031588368) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709976289488486564) (lf 954873077803057180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134705007206549) (lf 950352988990685192) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329415221) (lf 1153019371074240532) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892722831) (lf 139651063988264) (lf 13892722831) (lf 13892722831)) (node (lf 64324987297813) (lf 1144001175226941470) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321693) (lf 140753864646772) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131196) (lf 140750643003460) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671546503) (lf 1135039060579942512) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 7379535393577343860780) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1153055654153191432) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 1153018273038991402) (lf 3408159) (lf 3408159))) (node (node (lf 1026915284114751620) (lf 86864103194652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 102261024358458) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 1062952875548573708) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391835) (lf 140753461805166) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 1153052359644790852) (lf 90119)) (node (lf 1324114368157466630) (lf 900806791724777500) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12249124504285601103884) (lf 7822338323837052616762) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856929871) (lf 1153029266142167052) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 109960827576454) (lf 89620801110044) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879669927) (lf 927853678659469340) (lf 11879669927) (lf 11879669927)) (node (lf 9002984002601856041108) (lf 950349690724188172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 1098981673104474132) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13892837519) (lf 1144021519279570988) (lf 13892837519) (lf 13892837519)) (node (lf 1466519) (lf 918821191845249054) (lf 1466519) (lf 1466519)) (node (lf 6241755165) (lf 6493884492663606050824) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 1099008062188847212) (lf 2089087) (lf 2089087))) (node (node (lf 153937533648916) (lf 774698303697944592) (lf 153937533648916) (lf 153937533648916)) (node (lf 97926681115943859833552900) (lf 900814488306450476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 8707502790911056789516) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 1044938479052324906) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 131948911853596) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1695823) (lf 927851479636181056) (lf 1695823) (lf 1695823)) (node (lf 17114718443) (lf 8781388847497343172622) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155085) (lf 113262784528412) (lf 1155085) (lf 1155085)) (node (lf 12819161231) (lf 139646433230876) (lf 12819161231) (lf 12819161231)) (node (lf 1777863) (lf 122607493185586) (lf 1777863) (lf 1777863)) (node (lf 2007273) (lf 1044925284241702948) (lf 2007273) (lf 2007273))) (node (node (lf 97317584773263) (lf 107214866481210) (lf 97317584773263) (lf 97317584773263)) (node (lf 105015911276715) (lf 94561490010152) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556818524) (lf 792721504474628104) (lf 193520556818524) (lf 193520556818524)) (node (lf 17249067249) (lf 8707655926492527198244) (lf 17249067249) (lf 17249067249))) (node (node (lf 837756402512576650) (lf 711647910256951312) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 6912860231) (lf 1135001672419639340) (lf 6912860231) (lf 6912860231)) (node (lf 16175145189) (lf 882793497290637324) (lf 16175145189) (lf 16175145189)) (node (lf 3178801) (lf 8707664940288851722288) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 109955995041820) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214353) (lf 139646433230912) (lf 13893214353) (lf 13893214353)) (node (lf 141303419363565) (lf 1044923084413141012) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 81000834017453136398098436) (lf 107212987334686) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62125695672337) (lf 7379472335485979164702) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777865) (lf 1062965521542905892) (lf 1777865) (lf 1777865)) (node (lf 17114816755) (lf 1062942981286101034) (lf 17114816755) (lf 17114816755))) (node (node (lf 10134659219) (lf 13087014976) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 139646432870440) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 846767998537875464) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 1153049058962374692) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843104918) (lf 79169132593168) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 131948912050228) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 1153011673955860492) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 1153049059767681072) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 89619861569552) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 1144016568389681180) (lf 103915728511141) (lf 103915728511141)) (node (lf 1745107) (lf 954876377143345230) (lf 1745107) (lf 1745107)) (node (lf 16175145137) (lf 1153014973027663892) (lf 16175145137) (lf 16175145137))) (node (node (lf 43432789794827) (lf 1135014319085289502) (lf 43432789794827) (lf 43432789794827)) (node (lf 1466419) (lf 7822257243650597011486) (lf 1466419) (lf 1466419)) (node (lf 1728715) (lf 122608164405296) (lf 1728715) (lf 1728715)) (node (lf 139105067180221) (lf 104466222415934) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14228299922) (lf 1135020368882270286) (lf 14228299922) (lf 14228299922)) (node (lf 175926223028272) (lf 112156629106728) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906709733) (lf 1153019370268934152) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 1062952877293404198) (lf 3375385) (lf 3375385))) (node (node (lf 1466531) (lf 1143993478645547024) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 1135023662652096564) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091621) (lf 7231916387398939181068) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457357) (lf 1044942878306795588) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1153055660864077932) (lf 1204357)) (node (lf 22542605918217) (lf 1080950779503951900) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 927843784262795322) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324303) (lf 9003074034455920082956) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2885787659) (lf 107213926793244) (lf 2885787659) (lf 2885787659)) (node (lf 12819243175) (lf 1135019264605519900) (lf 12819243175) (lf 12819243175)) (node (lf 974937) (lf 122608164110348) (lf 974937) (lf 974937)) (node (lf 139104664576213) (lf 1153029266679037972) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175854093) (lf 10939269172) (lf 26939175854093) (lf 26939175854093)) (node (lf 104465551376534) (lf 9298086841542593069086) (lf 104465551376534) (lf 104465551376534)) (node (lf 16980353229) (lf 1152998479547695112) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544365527102) (lf 6494001601647080685604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080612379) (lf 900799095143366672) (lf 2080612379) (lf 2080612379)) (node (lf 125908377215173) (lf 94564442964012) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166769830) (lf 6493920523659648335884) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3162407) (lf 140750106214442) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 837764092583575580) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879339946054) (lf 954875276826345536) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114718415) (lf 846773496498749454) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944059559941) (lf 10939531292) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780697633505422) (lf 774706000279437342) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1827015) (lf 14966816928) (lf 1827015) (lf 1827015)) (node (lf 1908953) (lf 140748495519780) (lf 1908953) (lf 1908953))) (node (node (lf 97316510998665) (lf 954865381221548067) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001260109995) (lf 918828887084204072) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 1044923083607834632) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8707664933691781955620) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873654468620) (lf 8855148803294062952464) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15503843527) (lf 102258876825652) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 1098966279404814348) (lf 7449976939) (lf 7449976939)) (node (lf 3162419) (lf 882808892869345328) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 6442876956) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174915785) (lf 918844281589432392) (lf 16174915785) (lf 16174915785)) (node (lf 132507192074417) (lf 140748226986004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 95117487743109) (lf 900827138461597726) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446929) (lf 837756396002246686) (lf 62126769446929) (lf 62126769446929)) (node (lf 1007691) (lf 140751649685542) (lf 1007691) (lf 1007691)) (node (lf 16846250171) (lf 103365905481776) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 138551552344128) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705567) (lf 1135009369000722472) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 1153012773199069192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 6494019617145101828134) (lf 3178765) (lf 3178765))) (node (node (lf 10805821584) (lf 1134986279256490000) (lf 10805821584) (lf 10805821584)) (node (lf 14564270277) (lf 954873077803057204) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930605) (lf 8707610877302113878028) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522881) (lf 1044938479589195826) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899020805) (lf 878288798419763216) (lf 4899020805) (lf 4899020805)) (node (lf 130304812916909) (lf 116553870213148) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 1135023662652194900) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 8560081965106489327636) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9961593097067841052682) (lf 107214866432040) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11289920815357025861650) (lf 9371783745845017919518) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1663131) (lf 129756533588076) (lf 1663131) (lf 1663131)) (node (lf 141304224653533) (lf 130854501482606) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237015) (lf 1135023667417153620) (lf 1237015) (lf 1237015)) (node (lf 21475369008) (lf 138546787385384) (lf 21475369008) (lf 21475369008)) (node (lf 16443613413) (lf 1071960074534895624) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 1153051258119880742) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 8855391997673941401616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 139646433230900) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 1153018271025725452) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490127) (lf 1062977068025610344) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 3489988636) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758931085) (lf 9371900854828492554298) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538450182222) (lf 738678309348737038) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10403029131) (lf 4295254044) (lf 10403029131) (lf 10403029131)) (node (lf 16040583345) (lf 1080977167783411740) (lf 16040583345) (lf 16040583345)) (node (lf 679959) (lf 950352989795991572) (lf 679959) (lf 679959)) (node (lf 139104664461525) (lf 1153052356423565332) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1225005488064806924) (lf 113262784528436) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11585104751532957843482) (lf 9298113863140357341214) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1040479) (lf 720657313366704136) (lf 1040479) (lf 1040479)) (node (lf 141304358887615) (lf 1153012775078117412) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080595987) (lf 79171279880208) (lf 2080595987) (lf 2080595987)) (node (lf 125908377182341) (lf 900814489917128748) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129453998121) (lf 8707529812508821061644) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 1153049059365027882) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 927836086473162780) (lf 15772115115) (lf 15772115115)) (node (lf 16040714439) (lf 113256140750912) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946225) (lf 140750105985038) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 42334217707533) (lf 131954482479132) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176731336846) (lf 918821190502776862) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510288981) (lf 129757338665068) (lf 6510288981) (lf 6510288981)) (node (lf 8389615731) (lf 1044926383753330726) (lf 8389615731) (lf 8389615731))) (node (node (lf 11879456909) (lf 1080971125435793466) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150619963546) (lf 1080958476085461032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 6125057697579801018376) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 1044938478649671716) (lf 3260675) (lf 3260675))) (node (node (lf 34636696870927) (lf 954842291477217296) (lf 34636696870927) (lf 34636696870927)) (node (lf 40136939708425) (lf 1080966172666970164) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 6493992581253686394892) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 1098981674983522352) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 102258876825628) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955221430472) (lf 1144024264971386952) (lf 131955221430472) (lf 131955221430472)) (node (lf 141303419347177) (lf 8707601874500905631764) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 774698310208405636) (lf 954849988058832926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124835161333661712) (lf 954849988058710046) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1827037) (lf 122608164356138) (lf 1827037) (lf 1827037)) (node (lf 1711436586065756268) (lf 1062946279820984368) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1946329093) (lf 1135017070347386952) (lf 1946329093) (lf 1946329093)) (node (lf 17114325179) (lf 113254932676648) (lf 17114325179) (lf 17114325179)) (node (lf 7047258181) (lf 6567833598545164107784) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 846773498109362214) (lf 3326221) (lf 3326221))) (node (node (lf 1319056) (lf 837748701971038224) (lf 1319056) (lf 1319056)) (node (lf 119310502109321) (lf 112156629106740) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016824881924623630434348) (lf 846770197829599244) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3227973) (lf 1153049059901898802) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899282953) (lf 878304191582781456) (lf 4899282953) (lf 4899282953)) (node (lf 130303739076749) (lf 139646432968732) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 1135039055815114848) (lf 119311307415701) (lf 119311307415701)) (node (lf 1126034063570387122) (lf 1153018271562596372) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 9731956871) (lf 112163272884264) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 86867861569566) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321749) (lf 17181696188) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527037) (lf 1071961175657136190) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2080563219) (lf 138549404860512) (lf 2080563219) (lf 2080563219)) (node (lf 1630403) (lf 1135001672419278892) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 8781695088973470040072) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 8560081977201117233194) (lf 3490077) (lf 3490077))) (node (node (lf 125355869642914) (lf 1134986279256850448) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 918836583665762362) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 855787292689154060) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490133) (lf 1071986466303623276) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 112155286634524) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306960629957) (lf 9298239979323086733370) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 140748226936846) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 109955994902556) (lf 13624270987) (lf 13624270987)) (node (lf 16040419495) (lf 1135023662652096540) (lf 16040419495) (lf 16040419495)) (node (lf 581655) (lf 122606553661476) (lf 581655) (lf 581655)) (node (lf 17248985321) (lf 792723705108496420) (lf 17248985321) (lf 17248985321))) (node (node (lf 88520417992845) (lf 116561319460916) (lf 88520417992845) (lf 88520417992845)) (node (lf 105016045559963) (lf 1144001175227203614) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826975) (lf 1153002877594271752) (lf 1826975) (lf 1826975)) (node (lf 1153061708313116862) (lf 1153014974101405732) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10671579275) (lf 711647908646338576) (lf 10671579275) (lf 10671579275)) (node (lf 8412670170696942895236) (lf 9298086849239174463532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 765699906978791436) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260715) (lf 1153055656434892842) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1135001672419213340) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532684431) (lf 1080980466318344256) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657386792662171696) (lf 792721505279934484) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 81000833945388945089052676) (lf 139651063988252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055115281) (lf 1134993975837786142) (lf 26941055115281) (lf 26941055115281)) (node (lf 794713) (lf 950352990869733412) (lf 794713) (lf 794713)) (node (lf 17114833147) (lf 801734202898137130) (lf 17114833147) (lf 17114833147))) (node (node (lf 11879587985) (lf 112163272884288) (lf 11879587985) (lf 11879587985)) (node (lf 12685099180) (lf 112155286732840) (lf 12685099180) (lf 12685099180)) (node (lf 1990887) (lf 8560027915313891016712) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 140750106165284) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777367054) (lf 774698305040252944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12101532535098123534344) (lf 112155286831156) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846282987) (lf 8560027917512914272268) (lf 16846282987) (lf 16846282987)) (node (lf 3211583) (lf 9002893910262034235440) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 954865381221548060) (lf 130303739125925) (lf 130303739125925)) (node (lf 131955087179920) (lf 9371900864724097204300) (lf 131955087179920) (lf 131955087179920)) (node (lf 141303419347121) (lf 1153012774004375572) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 918828891447050372) (lf 86867861594142) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686381) (lf 1144001175226843166) (lf 16174686381) (lf 16174686381)) (node (lf 1810587) (lf 1071972721200316458) (lf 1810587) (lf 1810587)) (node (lf 141304224768245) (lf 103366039699506) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 46732801187861) (lf 1135019269370642508) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564831) (lf 138546787123240) (lf 1564831) (lf 1564831)) (node (lf 7315693605) (lf 9002803816279254106120) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 1153018272770555942) (lf 3408145) (lf 3408145))) (node (node (lf 417827) (lf 954842291477413904) (lf 417827) (lf 417827)) (node (lf 15638012041) (lf 113256140750900) (lf 15638012041) (lf 15638012041)) (node (lf 132507057873069) (lf 9002776796880513089548) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375433) (lf 1153055656971763762) (lf 3375433) (lf 3375433)))) (node (node (node (lf 79174032212100) (lf 107212048171024) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 109957605818396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704470204565) (lf 140751649439752) (lf 134704470204565) (lf 134704470204565)) (node (lf 64329148440629) (lf 855787293226024980) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10671480971) (lf 900827139401121836) (lf 10671480971) (lf 10671480971)) (node (lf 1387137825643986964) (lf 7600959365160463040542) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6241820749) (lf 140753864745076) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 1062977066146562152) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302679) (lf 1144046259834699888) (lf 1302679) (lf 1302679)) (node (lf 55530505183301) (lf 7822257251347178405932) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274535) (lf 720654015100207116) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 8707664936990316838954) (lf 3473695) (lf 3473695))) (node (node (lf 1324080283297005574) (lf 774706000279355420) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12249124504285601153092) (lf 1080966172667019322) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298240007368015970476) (lf 1071960074803331084) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3318163) (lf 140753864458356) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 1153051262549065832) (lf 77978150488493595035746308)) (node (lf 1368199) (lf 918821190502694940) (lf 1368199) (lf 1368199)) (node (lf 13758980293) (lf 918836585008037946) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574823) (lf 8707908114877520871436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 109960827576452) (lf 107212987154460) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819243179) (lf 954875276826345500) (lf 12819243179) (lf 12819243179)) (node (lf 9003002017000365523092) (lf 1004392886252634124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676543674628493180980) (lf 140750106034196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7600770206283894702214) (lf 102265520603188) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564839) (lf 8855355976573503766558) (lf 1564839) (lf 1564839)) (node (lf 8389369885) (lf 846753704886501384) (lf 8389369885) (lf 8389369885)) (node (lf 69827243663423) (lf 140753327358060) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 153937533648904) (lf 79168327090192) (lf 153937533648904) (lf 153937533648904)) (node (lf 117111747322053) (lf 918828887084367916) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 720657313635139596) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 1062952877561839658) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 138546786926620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 109957605818432) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 846767998940528654) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559947) (lf 116559171977244) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040583335) (lf 1135039055815114780) (lf 16040583335) (lf 16040583335)) (node (lf 1777815) (lf 12617777235) (lf 1777815) (lf 1777815)) (node (lf 2007257) (lf 1062939682751217700) (lf 2007257) (lf 2007257))) (node (node (lf 10805715087) (lf 900827140340645946) (lf 10805715087) (lf 10805715087)) (node (lf 105015911211163) (lf 837764092583575592) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818520) (lf 801728703729385480) (lf 193520556818520) (lf 193520556818520)) (node (lf 17249050865) (lf 9002803831672416895012) (lf 17249050865) (lf 17249050865))) (node (node (lf 1279038238836817932) (lf 7526983229984559317008) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13893181639) (lf 1144008871808598060) (lf 13893181639) (lf 13893181639)) (node (lf 16175145161) (lf 1044923083876270092) (lf 16175145161) (lf 16175145161)) (node (lf 3211569) (lf 8781451916583824146480) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 112155286732828) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174932169) (lf 1135039055815114816) (lf 16174932169) (lf 16174932169)) (node (lf 16175194349) (lf 1062937482922655764) (lf 16175194349) (lf 16175194349))) (node (node (lf 95117487743115) (lf 878304192522305566) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416572945) (lf 774706003769131038) (lf 35737416572945) (lf 35737416572945)) (node (lf 761931) (lf 140751649669156) (lf 761931) (lf 761931)) (node (lf 17114816747) (lf 1098971778305130538) (lf 17114816747) (lf 17114816747))) (node (node (lf 10403094675) (lf 131952334995520) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244511) (lf 102258876825640) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 9003074047650059616292) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627843104910) (lf 918813493921480720) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15638012103) (lf 138546787123252) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234301610) (lf 6272640659568023879692) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 9003074054247129382960) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 107212047613968) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 109955995140124) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1080977167783559246) (lf 1728707) (lf 1728707)) (node (lf 17248952497) (lf 6567833605142233874452) (lf 17248952497) (lf 17248952497))) (node (node (lf 43432789794823) (lf 1144021518340046878) (lf 43432789794823) (lf 43432789794823)) (node (lf 11289668610479358230546) (lf 837756398552432670) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 2056403) (lf 122608164421682) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 107764757299268) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 116558232961156) (lf 1144027568137027662) (lf 116558232961156) (lf 116558232961156)) (node (lf 21475369022) (lf 113256140750888) (lf 21475369022) (lf 21475369022)) (node (lf 16443580645) (lf 855787292420718600) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 1098981674312433702) (lf 3408153) (lf 3408153))) (node (node (lf 1351717) (lf 7822320286348798918672) (lf 1351717) (lf 1351717)) (node (lf 5167996939) (lf 1144030862041055284) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823917) (lf 8560081960708442816524) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490125) (lf 1062957276816310340) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 1153055660998295662) (lf 1335429)) (node (lf 57727112241189) (lf 1134993975837704220) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 954865382027067450) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 1153051256375050252) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2885804043) (lf 13086654492) (lf 2885804043) (lf 2885804043)) (node (lf 11879637135) (lf 1144026463994478620) (lf 11879637135) (lf 11879637135)) (node (lf 729111) (lf 140751649472524) (lf 729111) (lf 729111)) (node (lf 16980549861) (lf 1153049057888632852) (lf 16980549861) (lf 16980549861))) (node (node (lf 26939175854089) (lf 4496818228) (lf 26939175854089) (lf 26939175854089)) (node (lf 1531963) (lf 9371873817837565493278) (lf 1531963) (lf 1531963)) (node (lf 138553297895628) (lf 720654014831771656) (lf 138553297895628) (lf 138553297895628)) (node (lf 14093884494345342271550) (lf 846768000416923684) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1946378259) (lf 918813493921284112) (lf 1946378259) (lf 1946378259)) (node (lf 117111478853765) (lf 1080958476085624876) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 846758103201513484) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 8707746001783609655338) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 94562295316508) (lf 15772000427) (lf 15772000427)) (node (lf 12322848423038629232654) (lf 112156629106752) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9372026984762366017742) (lf 882808890587643918) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 42332338626565) (lf 6442999836) (lf 42332338626565) (lf 42332338626565)) (node (lf 1071961176731369638) (lf 86864908582942) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1630359) (lf 116011631378500) (lf 1630359) (lf 1630359)) (node (lf 140753864818904) (lf 765703206855852070) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 9731940489) (lf 954865381221621818) (lf 9731940489) (lf 9731940489)) (node (lf 7010609527555859234970) (lf 927836086473162792) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 1062937482117349384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1153019372147982372) (lf 3195139) (lf 3195139))) (node (node (lf 10478164980977407000588) (lf 9297870661063897497616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893165191) (lf 918836583665713204) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 140748226920460) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 1044938479454978096) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 131948911951900) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13758963857) (lf 954873078608461896) (lf 13758963857) (lf 13758963857)) (node (lf 17248952559) (lf 6493992585651732906004) (lf 17248952559) (lf 17248952559))) (node (node (lf 112709673787525) (lf 918841536971112478) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215908654132547092496) (lf 86865713987614) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 614427) (lf 950356289807319082) (lf 614427) (lf 614427)) (node (lf 9372081034555501134010) (lf 855780696961564720) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1220629) (lf 139651063988288) (lf 1220629) (lf 1220629)) (node (lf 1432213954964701214) (lf 1144016568389681192) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1876069) (lf 6494019600652427411464) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 846770199574429734) (lf 3195149) (lf 3195149))) (node (node (lf 1319070) (lf 1143993478645448720) (lf 1319070) (lf 1319070)) (node (lf 15638012101) (lf 109957605818420) (lf 15638012101) (lf 15638012101)) (node (lf 62129722466349) (lf 1153012773467504652) (lf 62129722466349) (lf 62129722466349)) (node (lf 3547567) (lf 1098981675117740082) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751602697) (lf 878296495001272336) (lf 2751602697) (lf 2751602697)) (node (lf 130304007577741) (lf 6442975260) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 1144030862041153620) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 8707655917696434176020) (lf 16846332147) (lf 16846332147))) (node (node (lf 87420906365067) (lf 10939269160) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550824083) (lf 900806791725056030) (lf 12550824083) (lf 12550824083)) (node (lf 2056347) (lf 129757338894444) (lf 2056347) (lf 2056347)) (node (lf 141304224653501) (lf 134153036365940) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 188435) (lf 1144030866671910996) (lf 188435) (lf 188435)) (node (lf 1597507) (lf 139646433230888) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1098981672299167752) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 6567833617236861780010) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414894044026257412) (lf 9298113855443775946768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15772278987) (lf 1135039055815114804) (lf 15772278987) (lf 15772278987)) (node (lf 139104127590605) (lf 8560090967907697573900) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539279) (lf 1071984267280367720) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 102258474024988) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611405) (lf 1080966172667281466) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735787) (lf 792721504877281294) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476770955) (lf 10939269148) (lf 11476770955) (lf 11476770955)) (node (lf 16040468623) (lf 1135020364117164060) (lf 16040468623) (lf 16040468623)) (node (lf 778311) (lf 140751649538068) (lf 778311) (lf 778311)) (node (lf 1135041812513980628) (lf 1153055654958497812) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1225005488064806920) (lf 116553870114851) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 11585104749883086422042) (lf 9371900839435329765406) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778271) (lf 6493920521460625080328) (lf 778271) (lf 778271)) (node (lf 1153061709118554334) (lf 6494019616045590200356) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 2080595979) (lf 1080943082922541072) (lf 2080595979) (lf 2080595979)) (node (lf 8412670172896167502018) (lf 9371846803936382615596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040712) (lf 1153002877862707212) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162411) (lf 9003074050948594499626) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 954857684640038940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893165199) (lf 1080977167783411776) (lf 13893165199) (lf 13893165199)) (node (lf 62129856913457) (lf 1153051256509267982) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 24740957888517) (lf 138549404860444) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176328683662) (lf 927828389891735582) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5973385289) (lf 134154579869812) (lf 5973385289) (lf 5973385289)) (node (lf 8389615675) (lf 1062940782262845478) (lf 8389615675) (lf 8389615675))) (node (node (lf 97317584773257) (lf 1135014320964337722) (lf 97317584773257) (lf 97317584773257)) (node (lf 9224218816401005428890) (lf 1135001672419213352) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876163) (lf 6493992579054663139336) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 1062952877159186468) (lf 3285391) (lf 3285391))) (node (node (lf 10551960965571011592206) (lf 79171279978512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259970569) (lf 1135009369000722484) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 6567779557548658819084) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 140750106263600) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577771) (lf 900822184887795740) (lf 130304007577771) (lf 130304007577771)) (node (lf 113263389507728) (lf 954875277631717452) (lf 113263389507728) (lf 113263389507728)) (node (lf 16175177961) (lf 1153011674492731412) (lf 16175177961) (lf 16175177961))) (node (node (lf 918813498284261508) (lf 954870333990141982) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11216124835161333628944) (lf 86867861471262) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1810643) (lf 950367284923760682) (lf 1810643) (lf 1810643)) (node (lf 1711436586065756252) (lf 1071953479075741744) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3557007381) (lf 1144024269602144328) (lf 3557007381) (lf 3557007381)) (node (lf 12819325087) (lf 116553870213160) (lf 12819325087) (lf 12819325087)) (node (lf 7047258149) (lf 846773496096096264) (lf 7047258149) (lf 7047258149)) (node (lf 3162383) (lf 8560081975002093977638) (lf 3162383) (lf 3162383))) (node (node (lf 303139) (lf 8855274904083629555728) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 1080976068271767604) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016824868412175078228012) (lf 7231889365801174908940) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3260741) (lf 9003074055346641010738) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605864921497911300) (lf 107212047908880) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304812884109) (lf 918844280247222300) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771093) (lf 1144046255204073568) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 846774596413046804) (lf 2007157) (lf 2007157))) (node (node (lf 10671497359) (lf 131954482479144) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412517) (lf 1080950779504230430) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321741) (lf 140752455237700) (lf 6510321741) (lf 6510321741)) (node (lf 139104127525053) (lf 140750240350270) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10671546515) (lf 138551552344160) (lf 10671546515) (lf 10671546515)) (node (lf 1663171) (lf 1144008871808237612) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 9003074032256896827400) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 8707655929791062081578) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 1143993478645809168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 927843783054721082) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 882808890453426188) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3539285) (lf 1099008064067895404) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597579) (lf 3195245) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 113254932480028) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9372026955618059157562) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735759) (lf 6125057700878335901710) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11476885643) (lf 109955995164700) (lf 11476885643) (lf 11476885643)) (node (lf 12819193999) (lf 1144030862041055260) (lf 12819193999) (lf 12819193999)) (node (lf 974871) (lf 116009618112550) (lf 974871) (lf 974871)) (node (lf 17248985305) (lf 801730904363253796) (lf 17248985305) (lf 17248985305))) (node (node (lf 9731956877) (lf 13087014964) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648939) (lf 9298239963929923944478) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401457348696) (lf 738678308946083848) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555359906676926) (lf 6567833613938326896676) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12550660251) (lf 6346391609265000529936) (lf 12550660251) (lf 12550660251)) (node (lf 8412670172895966150788) (lf 954857685445673004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960348811304) (lf 792721504743063564) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309867) (lf 846774598292095024) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 1144008871808172060) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092016033906830) (lf 1135023662652096576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662138928) (lf 801728704534691860) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81000834017446539126980612) (lf 107212987236382) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 1144001175226744862) (lf 62125695672361) (lf 62125695672361)) (node (lf 729161) (lf 950356289404665892) (lf 729161) (lf 729161)) (node (lf 16980599027) (lf 103365502828586) (lf 16980599027) (lf 16980599027))) (node (node (lf 6493974569610265067656) (lf 113262784528448) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16912982202) (lf 116553870114856) (lf 16912982202) (lf 16912982202)) (node (lf 1892547) (lf 8781388844198808289288) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 8781532974780047196196) (lf 3514795) (lf 3514795))) (node (node (lf 88521357615247) (lf 7822194185559232315408) (lf 88521357615247) (lf 88521357615247)) (node (lf 12101532535098123517960) (lf 113254932676660) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943819) (lf 8707601870102859120652) (lf 16040943819) (lf 16040943819)) (node (lf 3244351) (lf 1153029268558086192) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059277) (lf 102261024309276) (lf 103915460059277) (lf 103915460059277)) (node (lf 696403) (lf 1080976068271931468) (lf 696403) (lf 696403)) (node (lf 16175177905) (lf 6494019607249497178132) (lf 16175177905) (lf 16175177905))) (node (node (lf 918828891648401540) (lf 107212987695134) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686353) (lf 837756396404949022) (lf 16174686353) (lf 16174686353)) (node (lf 1827019) (lf 1098994318964588586) (lf 1827019) (lf 1827019)) (node (lf 141304224768237) (lf 1062947379332612146) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 83418980840616371454885892) (lf 1144026468625399884) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2089151) (lf 139646432968744) (lf 2089151) (lf 2089151)) (node (lf 7852564549) (lf 1153018270757289992) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 855787294433984550) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 79171280175120) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 1080977167783411764) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 1153014972490792972) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408201) (lf 1044939579771912254) (lf 3408201) (lf 3408201)))) (node (node (node (lf 900799099506311300) (lf 1080971122617221136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 1080973869248479260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406084) (lf 87970326142988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329300565) (lf 882808890990297108) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13892706443) (lf 918841537910636588) (lf 13892706443) (lf 13892706443)) (node (lf 1387172460461703188) (lf 900806793335734302) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8389369941) (lf 720652915320127496) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 1071984265401319528) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237127) (lf 1144052856904466556) (lf 1237127) (lf 1237127)) (node (lf 46734143692805) (lf 837764095133827116) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449927719) (lf 6051171644292049518604) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 1153019372550635562) (lf 3490079) (lf 3490079))) (node (node (lf 1324114368224616482) (lf 86864908501020) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 12249052438445024641036) (lf 1135009369000771642) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9298226494919463764140) (lf 1098981672567603212) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375457) (lf 1153049061109858372) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p33935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ee39290fb06d1445e0b889b10a2e146c599901b0ffe215c3bc87e921ce44745938345222e1c7c0db86030c5a133c2188b2ea2471de442b91218f860da2845c5810aca422a88fc2cd0c422cd288ec51721ce06f488b8b26a2370d7c7f15119891e148a88bc51b01c62cbc1ac862d0e3d445634586930c4b1894314854c85ff0bfc599511186be1c6287fc35f0e390bfe17f84f509f243fa17fc4bd0a2219dc291880110961fc442482ff166e1a445988b2508be056c23942ff8cee0bfc59c91110a36442c59383590d421c62889c6210e2d444635886d6a2131c9428d86890d1e1af4884510f82b2434e22f90d2a21b038481a8433031612740db510b8d6e1b5a884c717220f185c30d854ca2031454880510590ae1ffa86bc51521ad440e0be81c4a203148c3ff885721af1de442a90d685ff284c88082ff16514406280850721ff2cc43488b3685ff284c17f8b27032619dc87f8b370d222cc4592845f02ba12e486950ff85fe2c9c1a486772186212442590fd8f8a0d9a86cc50721b143ee1668b34a1b712e422f90daa1f3407c87bc36721eb201c40487caa1df13d487750f38ffe435642b885485ff0bfc86a8b30a1df056c82147b586a614743da484d8ffe407a17fc691166e19dc17f818b033e2ab4509850721b22ca211ac2350a990bfe3488b37164a1a4c877867714260bfc59447b582fa408217fc5072186213442087b510a220243ba884910961f1417f50d98696436217fc8e911d6055c0d582ff06ce06341728345155a0ccc0be86cd21e3082418650efa1aa2cc43488342a1db1c2c875c85510ae1f0c1b350e990962122873c517068e06640dc50e5909a437423947f58fea202442886d6a1c702cc0388cfea1c31b5c86fc7ed203d437642087f2a087117c25a84732086407a86dc473030a1fc44258766a1b3145435990c31092212c3bd885921af06e424f870aa1ab2ccc50984b50a02117c33b901f1002212c3f8815908e5434e23987f310821dc40d550d18dae148c3f6c7ed1091433e344868f0a991dfe404877ea19b40f40d550cb90961dba864c367218f1de4862c8570f85430e35986d6a18306ac3bc88570ed907ae01d81eaa17f14241c384808f1b01dc3c688430e85162e2c584b0a17b1b2438c50bb8a86151c0a682f2a173011406e50b7812e035285ac5650bf5097e0f1809704be08da83ac1d70622090c83a474184ee1d02859c5bb012e098c11b4825904a1e12858c09f09e1037e2b686fc81b7036c00580dea15b079485650af8b6242aa856c14920b942ae0478224a1530dc41fd8384a14f1b441a14741808a03743a08342881f13c480a840f01b9429683287828fb31ff43ec50a3a0f61e0a210c411084213c2850c26d0dea0d0a84fc149213b01140b0509b881e13c284cc5af0bad425e04680c2a12b0dc42378382a127022c08680baa12318c42fb508f898212c2846c3c30b51422e32185a8902f20fc40b50898b6a17e2843c1a3034200923a7c8450e9d4216313854ca1071e6c39982008e571cac00341ff83b215fc0ff5081821a0b3a41ec1a1066520ee3c688430f5f1e94167472f8e5e001a3d6c57b0c6e16623b5c83f10411d0637b86e520290e7e1b9841f073d10761b8855f08de0e120fdc1df009607ea206c41d081a13c239dc8430f591a1e0c387410ed5057e343815f0e7620f2381c7af107e1e6a37dc6fb09b61c0a032c065096120a61b9839e8faf1f5c414883a83e7077c023827103e51cb62d781db0e591e5e3cb88430fa141fe16a907d8e9e209642287a68e5b02341fd85d3103a1cb43cb82248e7b1cf4412507b90861e32829c08d07f6414c113507983be013c2bb81f8a0ef15641b8803507f60e1434185d68f231e3439688130b311cce3998790887b0dd4032843d0b0e0ec283ac5af044516de2db85b909e141ce16890718f1a210c3d2506f811a08f411047b18f1e1e6642287988e6f1cdc3d8506da0ca1d32835c373009e15dc1cd506986e6013c2bb839ca0cf130c242476383b207fa39dc73b0ec541964218796a0c7208c3a9c7fd0ea541863a8905f907e1f5282ec67105e508160ec8204a0b7077c0f9505983be013c2bb81f6a0af20843c3c83f0f0d17162ae803703dd02862e280a1046d41560a48671063e0bca407c733101e14ba829c5d30c031e5c421881c8bfb17f429986008403076c02b8200a0a3215c3bc504f8ade1be2826c4cf0859412e79a82fb1d0116fe02a85be9a7b084c1058d3c87a7025c12a80d487870f4c1e184b0a09316f431746cd8d9a1b2c2a65047a04e072c822c19d004916fe2be82028b7b16fc2de84f0a08720042d0c84b0fe1167e2d085290b3d41063f988410ee140fe27d81a90a4240f63b787ed909620021f8c3f1087d1cfe39f87ec8933127c24c870aa0771b0c115833b066940e6364871aa06f1b0c38050358a361b2438f903385460cd2818c6c90ce60bca817c77910ae1d92816c70b20571dfc404885c86630c8c04f8236865f0cc4277832ea05315ec2d88612a04f05dc0cd81ca8bbf177c2f7854ca04b0b340598114a04717842f8854ca043067c0e2501f8a2212d427a8522a03b07140cd816087ff13dc1ff501b8a2212f4293501989ee405e288851f897a147a80ac095013213c2809c1d703d534268098033005a3422809cdbb005234ea808c04501ad) (ReplayFast.packedGroup 6 0x469e35e9116a34b0d8c0e251a388be11c28d0c157233f45f41b6519d80e60462891c5172245465e0d5916fa1961f124cfc50122c520c61d183bc8ef321044184483933e06348b7919702e246743bc88570eca1db48a184b3097e12e45ca8b9f08ca1a44285913b17361414241519d831a145c0dc834b22e62e9a8a1d143030a2e7c8cdc14f2333130c86b5197933e45bc8ca917323222dda8cac4bd09f645760c6817122b9434e33b8691173e140486945838b0612c28c9c6770d2246345d0519189f6063428b834b166e0d9a8b7c99f0a2e2e3427d8171097a147c40188410ed245ba8c7c15d035546360ae90d28e73001c3fe87388e371b0c38d518b89f60634599c517166546260b88184a30f0d2c1b3471b86b21c6a8c2c06f030d120e28581ab029e120a85ec51b2179460e400884b0ede06b23aed0cb0eb91d863e787609a9735d469f820f1a951fa642b87e8958b16f42c0862e93830b2416389c0831300f406a41818312123c0c0499f85fe459c5618ac71582144427d84bd02ae147c4038803101221043e5876906da062416482c700ea2b244cf845315891c6e28d871aa303134426481aaa2ff053c0ae90d7173d45f60c2917b955a1f1a86bc46521ad44ee232913aa17f119485f471b8e46188438d4833906a20ca8bcc50d0bd21be28bbc5a30d5d45d628686f8a2e71b0c1aa917088ff0e3423f51718a361c8438c516f830a055c5b8516d831606aa86bc69121ad45ae86281caa2d312e48a1516786ae455c86287b4a2cb143437f516382b206aa59ac5171669431e1a3817106ce431c8735161a1d21f128afc50722bb055c89a915ba25a061281ac355033e40d48ab5159869a40b628a902ca1db145487651578a3a05f40cf81caa2ab064c89a515389da108a8a8c68d0a99453e280815902e2436a816d02d037142f61aa90bca247448c0dc485590aa0da2881c14f0355135626e84d52205453635b87f48f73212c3dc514ba1ea0daa3e6c7cf0f99452642d87eb906a1faa8a3c071030d4516166836ca28705640c251418b0a16a289fc5a50bb6153289ac1570355446603881828bb7176c36086f8a20b15ac0fa45218976148286bc50b0905432627d851ea18b03dc0ea4b398c060aca59bc7c30f96215c4048779100e44640dc4b338a3e05c440581b90f031f3c3c04b2989f612f428f8185164f200c556c8410ed1284e42b90d685ff2ca417f8b390a2a284c5938aad06962cda593cb2716652cc61e384b0964f14745098b3116520bfc59c817d03aa2cac1a28349164e067c8a050678f861f2c42b88090ef2201c0dc84cb0a452cc659482ff16722cc4556834b0a2a284c59bc18d02e22cd686481b896632cc45994855a18a2152598cb2914260bfc59c817d165a2c9c597c34916552cb628e835720412cae28a84fb22690bfe17f8b28909344143bc47f3897a14440cc902f0371149636386c50a990d0623486c50ce90bfe17f87f30e421c9459b8b351666144427c8a1306822cb42e585251002212c3b787e310921b6436d84d1099a06ac1fe814f06f211bc598871588ca419a1a0ca1305fe1fcc5998721166e13e41a087151656073c288851f1002212c3b7913f1363146c4d84b2b8fe61c8459b8a1306822ccc27c85110a3612cc2618523039e2cc4400815910961dbc0d58193164e26c6364835b0e3d1c563f98721166e284c59984f90a2226c430185250ffe200442b884b0fd21dbc38a8b2b088a2cba38ac7f3166614443908b3709f21494400884b0ede284c17f8715227f2c9c0c981ab029e44f40ac8b30a27b119489f47158fe61c544d8851b227a2ab40cf817d228303dc0e5513f8a12120a89ec3410366073a592c46509050d063f98721166e2ccc27c85110e4a2cd44d88b250682149289dc38708fd0d0628d8341164e1b241ac871e8683201c40487cb1002212c4248b37061e1adc1a086d91dda18d41b48ecd068a0d1c0948aad02fa072289cc5650bf141361f184229657130c2628b31165605641d1904d03552c963f986030e422cdc59984f90a221c9459a89b10d5212f429187ff1002201c40188571096202442087e90ede21243e5876914260db415c862d165e2c9436c84d1099a06b4218842d014a038424e813f225301a40c34b258c720d0c77448eb88ca11fa474c809100d1fce47588e905fe44a43578a130fe62ab488f8b3106be2c9289bc5b50c8642d288fc1590a0206340d5876f10961d9c0b884b903091fce50987f3223e2cc289ac4bd226743dc291511f91d623a417f91290d5e0d8c592c4650a361c6438e84db0d8e1b142c0847f0ad215323f9c51b08be12e42808159223e1dc442087f308e60d8438c8b250d7a1a0c59b511f8a02447a898c193035544a62618b3122522cca897c1ab225b432c3b3512b831a05c486081b8a05f40bc0c2512989ea407c400884b0ede447c509512782e2439a88fc51b02b206ac0c68193155a2c9c364835b0e3143ee1668511223d26c687d8721166e26c43928b35059a2ccc892c51109f2447e29290ff900e20243e5836ca1f743ec55690ff223b146c1b186210e39021e0bd83ab096102160428009010d43fe17189b121f62ab487f8fb7222e1b2435e8340a22f146c1b18718a1ff146c88f83630e3943ee4d8851b02e2445c3648b27068e439c3bc88570f8643ec1b4911f21fd)) (q (ReplayFast.packedGroup 6 0x17f45c385cb1dfa34bc65a846509863c1c855869d010600fc242510fa0ce2e1425f82ff00ea28bc3b78b910a0e1f54887844b17122e340e783a3202e200c5be8aad07760de48b58840a21f419c8878b84a27f14244209135971a44ae5568803202d0efe1df8b7d1006148c5c6510f85fe2e3c2ca8a2f0ede2e4428387d509862e340e790170a3a200c5be8aad02fa46e2420c4c310821202886c083007e010c24250e1807e010c24050ab82fe017c2584391872223aa854c3c9096205b428f506f8986210485f5067945e1dbc5c885070faa130c2298449089e2e3c5c48b87171a0f942e590171002432c3f190e907fa0de436c86db230219dc829c14f090941360bc8024a08f0d4488650438a26413281fc5a3227d407628991c69a7b156c8294b378a024632594c4f921c127062888b2890af1444833484b8a2e44aa422c501221d210e2888b36907f147482348398a2240fa41ac51d203920ae27a9042904f141c89a472d848a1cb240fc2bb138107ae2b181ea810f1474043481b83b242aa408c55b215120261088d3c8b7f08542df45c583b641ba293c1d70b8906ee28b81ba83fb07640fe42ed8a22149a0eec1dd05d90ba60ee82e885d7077417542e783ba0b9a112c1db044908860ed8220844f076c113422383b6088a114c1db04510e061b8838087070dc41c1438586e20e120f7c1d703dd10be289842e88e7117c239470b8a2a1c2a0dbc517036d06f628b81bc8e1b145438647098a2a1c22219c513086510b6289842c8863144c21841ed83ae07b23bac8090ee91cc641f87308e8f20fc3a347f9908a1fe2397c8450e5d1f4e42287d28f0b21143c2480d908a207a3f2c8350fc91d7e41a875e8e6b212c39a47e390961f8a3d9c84b0f651e8e42587a28cdb215c33644d390ae134a3dbc8570f6d1f063e0882a8ffb1f0440d47db8f821f6a3acc7fd0eb11d263fe87488e57210c39547fb9086209a3ddc8430f751d5e42187568cdb20e4336452f902214ba3fcc80d0a5d134e3fc84d28e6b1fec26940078e6a001a398c731000d456635d819922b1473e2be820383b2080a290c5110a4106e628b81b8a2af006c179513b8982142489d470f8a2a1c3a23fc50b08fd107601c841ca15f076c857505d83ca417281cc51b20710fc628c83f0a063079481841f983be07e21cbc373072d0e761b9839c8ceb11a433a433183c60cc20fac1df03e907de0ef81f6890f1194243448188ca1202242c46509090fce1bb83f287330dcc1cc439b86e60e6a1d8c375076108de0f18236887f146421f471f8a361c7a38bc51b0e2d0bce0f282f2839314740e441c38a3a070a810c51d2041071628e81c4838f14740e347198a361c6238ec51b0e390d4e1a99156a2e31af48b850b383c642ca050c1e30141409e28e9026a39b010c03e51cb82fa0d740e5c51d039547261d484b0a38f06dc267842ea38b00540b3451f897a14440c38b270a3d1a1e343880a8fe705c43f951c3898a1c9c8dfc5a70d5d46d601e807ca32704e4042517f86c2135223fc4650d2a11fa346c6950d1a441a8a1c51917530e9c2584b8b843608547874b718f721dea3f8c683175103ce5c7836501e60bfa3eacb8b06ca2e445c68159096a144422f85070a3e200442587f108e61a0c5b8476b8ba61dac3ea50e58a224392889c5072261441624e83bc973f1fc4425876703011f863418b9e8ef318fc3bc87e08fcf214440487e69753117c2838ba8a1cb2ddc28f50d7831a06aa869c56b0b51434639290bca1931acc28386d6a08314448684ba98dae05748724ba18a224322079c9bd05c60b2c5d040ef81de03cc0124ba1937a2e3c5c88b870bfa036c2e580b31bd12e7e283918c8a4714442914b97a25e06025c0c51702e206e25bfc50102b244c2403c1cf1db5120e0ef910486cb46ec3b782ff0906201c5bf8b81174e1aec1a483649083053c0c04769955a061a1b2cba305920d9487687c7093e1234420876922852dfe5bf8b81970214445978b9717512e062888b81172f0b2487f90c8972b053c5924b7b8d821afc2a649bb89ba13bc38048078ede120c17f8727100e128c26184c516f626ec35e911296fb21043f0447188be0564898904108e12dee5ca8b7f23822e7a4ddc51113762dec5be807502b243245bbcb27030126ee5978ba0900f1c9c8da87270ede120c17f8b970b4e201c5bf81930d5e2dcc348917f173e12e486948078e4e169c27d880703262cbc25e8b770d5d201e28890c9100e20243e5836d058e114c4dd4b978ede120c17f8b9723262e9c3b790d705fd46f625f8186a1af0d245ca8075237e2e7c86b814f03021da442087c706cd464e3b782ff09062dfc5cbd19309f62cbc5cb8ba100ea435c0a791bca32714445bd80752192200c42087690302053c0ac90d716f92dde8c98b768f9f202c89887778f9e1dda5d0cb971742470603a91bf8a0205648dec181225a44c28b5c35d02fa147426e916b09a944ce19e86fc96f313ec288834922651dbe5c684830ede2de28ddc6bd06be45c23b7c511219213ec400884b0ede45545b851b9897a01d41de83a1093a12c40c1846502b22e2a8dbc727236b1af428d9112a36713ec35d8193069a440688091b1891e46be246902ca35b1af43919116a09b18ec21685c9209946ae35e91118a3644428d4c51b0c3e1c5a8d2c51d2349) (q (ReplayFast.packedGroup 6 0x15cc37d4d379a6e0864109821d1a6934de69b821b041e350a786d3231f6d34de7868d36a6473cf41238e009d6b34b475a820d1d494c6601f8082a62b4c6479e4fe19fc24c546ea82431b714c5612293149fc337ec79b82411f0d3e0610782131e4137d67f08f81048a37d2990c57103ed364601b803b0066364298fc3111f194c763b0880aa63702cc08c53199c0209047c653178aea07d298ac24d1e314c4e023905aa09f170412f46958a161a5482788ea966f064c59b5311a306148a74bc2f71d2d4c3e7948dc504963d22986c3111d914c2e1218e469e1b08547865309a4c64552983c1e91d394b0625e92c0a60b15c40fa41af8a0a02e40d741b1a552404a0d3c1a7099606c22f2c50b0bca1a5437c530388624c062638522a5ff13dc29152fd8126035a97dc67722754be621c8668a5ef012c24352f58096013c24052f3826637b2978c34523154bbe419863ca52b4a5440052ed89f2148a974c8eb25d22c92975cb2511d60524974c04d02c14b9e26d84dd06694b96229906aa17f130485f5045808a012424040efa5a603bc0bdd2d30392071c0bd9044a5c703c407a8024a51f011c94752e18b364b7e3fe878aa5bb067c0e352db89ba40ea96cc4a7095e0f8296bcedd1c820bd475052d59092405a5b8cb7106254b4e0cd817703894b46341882aa59f49141c052cd845609fa965c50d0bea1bfa964c5f508454b1e2cd8077258b1d2440c52c390022e82960c15709f6456e8ad9154a57f10e422c52bd87ca10c295dc19f2075436e0ad90daa57308ac19752b782ae390295ac1571c994ace0ac8e4ca56306345c052ad8b964ab2957c0b30a0a06b2956c6b70db14aae2a185fa87e70fcc27850db89fe436a3fac7f508e54aa63c38750a29b12e427f8683229a481a953c5d10db14a8695092a9254e3dc2954c23b048e3752953c2411bc54a8679092a11e314a9611d82491f0d4a8e1218fb0a54308f46dc51c58012471294fc04b253b15d40fb47f3869a1fca94dc5eb04f540be0b8902f17014a660268828a52f13242914b3187b22cc294ac7e308054a4e0ed823b03d54a467fe8fd105ee3cf2678ccf11ddd4a3e2b8827503ed4a361bd91a2a517023c1104cf19dba0bdc7504ce799e2330c17b8ce6a05b132c264902ca51308ac19a528784560cda118c2310a994a161db8efa9c2f1e643d34d7d8326141c0d64d0f9afa343c0888e16a1af13ec86b528390ae0d9a940c157138149fe39e85d28c031804112527d832606b20b5c06f030105960b5800d02c949ee0598838a4f305644e0527780de2e5a93ac8510eea209a939c00b00fd49c6269876ca4df011c06a526d8536072a935c105087d49a621c845aa4cf0564280925ca4cb444c931d03d174149860ac925f8a022e8440090cb21ad49768668ba0a4b701748da525990161d8408b52578d06442a92ac2070049494e2928716a4a306641a686bb2201493e02381f6a42f038c90b8430a49b038c089524b81c606da924c5250e31483e0cc920ea48f172c51952458fb61e2a921c56f073549060c681b8a47f0ec4258523d8eda41443f49219a43206da91dd0d7247340f4291523791d2148a91ac5e90bca0e6a919c09301a948c6364871ea45f20048c6d0cb21d24632266c4cd080548b642888e9202d48ae1f284d2873301241cc4cb187462e1a64fcc9b193e083c658522989ea12d41bd91c6a44f072c912c0fd02020092911d2010e012e263908b88a4430bc433a521f87d210fa90ec5771051486e3f58804a43312742175217899e06da90ac3a708b1484e2da85faa423180c384520f869a2e02906c0490735452621691490e11482e04980d8a4132df41dd520789fe056c3418472a40b1a444755203893a061a900c4eb084547fe2608693071a23aa8fec3610e3d47ee02c807ea3f301fc8fbc01502c147d61b191f38d921c628f8c7eb0ef947be5bd84f0a3db1acc38451eb8b1e0f828f4c04501a9479e2668708a3cb134438551e38b5a15442cd85d3101a20528f0c19f0395477e00d81608b7b19dc5ca443b8b7a10ec1f951dda2ee2dec37e51db874610ba3fcc5990ff220528ecc04307310fae1f584f0a3af024c06e504d82fe41328eac171031a06da8e9c6e509e1474627d8523031a1ffc82881b6a38f468c2d088010a451cfe216863b0e7e20da8dcc6b30e1546368c086d6a2d7172c31e513f86c645c289ac7fd0b31209607083a308650b66809882505b1443e267842ea153155c809506f8e7214ba833c5690735320e283910a9723025c06e4b8f8d7a1c625c6d0510ffe0bb25c4c6bd0e2d2e1e1f2842c970b432c4134ac38fd210b2517c3fd099a1b624dec04d07350efe1df80be908303dc1a947d5881213c23b7c34522e10efe398875081e72b0c17f83bf137a01bc517876f1722141c3ea8465098603cc5c78b85010a21045c380db016633fa420c4bf0a12110c5c68b89202e0e8c4018b7d155a0eec1bc8840971f26f4037844d171a2e1c06d80b319fe320c85440f395860bfc1df89bd00de28bc3b78b910a0e1f545c782e301e60b2c6928085226a41ba561c1d5077f0bfc51787d520ce2e1403a876f1722141c1df8b8d202e200c55684bf08962e241d18b7d07760de4420916b158632d60b8851e877f28bc887876f05fe1f545c8850720ce2e1403a84bf171e16541df8379227e) (ReplayFast.packedGroup 6 0x51fe0b881b6945f140c517547d8c4619a2a3dcedb1a66085c756523d81c60f9491e81aca8f308ac13e5477887a12c2a3ad16f06d951ce1a3835f1dc951c61a583511ded51be164836ca8db172c550546b868e2ed2a10c3552841319e310862d18cd2dae1638b6aa8d3096ca07546786aa48c2a32c56f072d4a9e28192a6a8c71ccc3a8546185864f92a2fc3050961517687486d4a8b741348a154598e9e1d12a2bc4eb28ab0d7c38f5453816a51462e784028feb056c3fa544f86be1c72a26c23b1e791e360ec80550f19512e15d836ca8930f943f484d309222e1aa23d44717f60d2c60d5447868e0d346225445887204faa21c04728155106272843ea83b14c4a0e543f8c9e10faa1ec447020d50ee6648c9905ea33a290ec04f243950e60388d32a86f012c0fc543580964c82a19c14905e550c629c85470bf550be2e782c5016a37a21f8c62d07e1423e1d5908ea55714d4955542d814213c2a15c5bb046d10160ef81e304f1100620084c70809419e1e79066a853081c186542782920ccaa12c3030559508e2b881f8a84318b4918541f8b7617daa0ec53b0bed506e071842ea833016403e541784ea17f2a0acf091db618dc780541384de17f2251c4a309e1504629a85430bed503e04b80d8a81b172413f540b8aea07e21d7c3af087d502611582b2a80f14641d3908ea80b040c01252d786024b5aa01c7ed221517762ee854ca4ab0ad492a82b2a803174405a8402a42b48541f053ff836e038421f52998ade4a629fec32f06060aba9fdc43f074e11729fcc61d0e154fde8959188a7eb207c16082fea7e70b2416182fea7e30b041b652878d864a1a9f7c34b166a134487653ed83320d1c89144cd8db2132426653eb8b961b529f4c2370a6607da9f3c37508ce12c29f2c5cf0c794f8e06380cd00494f86148828d0e3d4f5e07a820727ad4f7e70982f71be53dce7b9824b047a3e3a7b9cfbb048a3dca9eed30503ea15d437c53db85be193c15953d99f5a3ed42378e68a7af0eac03353d586960d2456653d380b200f404044fd88be13f439a48a7914e22a401243f181fe0fc2471c8e311ca00929e8c35725b94f3e0be835d03914a3627e928c8a8315040f081e30a8e18bc1575057849a415a838c21320e1436e34190daa55b140c956409d89b20272594c68316514efe2dd93bea73704ec9cd53cd847a4cfa9a7c217269d4a8e11d92a28cdb118433650d9831a4362422c57310894cae04b932aa797010482d51a582fa4692903c4b9240d07ae0eb81ea902300d4408505583ca41528e3c4b509ea471a23fc4c108fd497e0ae925ea2031acc1a59100a793148440288330c81423e232908ea78f0e8c2164517a0a2145c35b90e703321254269443b89e2027604e843a8fe31f8426887f09ed7067c28e86c30a1a13c27a1c3e523b53c4e35d93349e2303ec22a4d4b897a12e44b447f58d061fd2480c901120a182c4814d479a8e352c10a821b1e2535d6034813e9ab313bc37f4d479aea3dac1068f42901334dc6ac88091e22085c6a353c5869a4f0e38581b9893e06e2193c32709e13d5e27b83e5252a407a791c37306ee14342f484229ab334dc6ac8f23041a3d5a8c1c4f52306407a240c4c309014f060ad815711514efe12b85fa9c7f38fc17b8e38a77b257c4ab837b12dd4eee3928716908b11f41ce46db8972211236ac6d509921b6a9dcc5cd0c794ec60c691009093405c42481ba8c3b13242688b328c3333949d88cd4873f01242b7839e8b7f187430c854c83b307642df525b825a496a9dbc05d00f94ed609780d4a7674b7c2cc53b18476330a9d7c00f01b933be6778ce50492330a9d6c56b249d4eae09581d0a75343fc80f42eb8cd60baa9d3cc8d1986091c672538d80660d949c653a5808207da9d1c07727431d243c4539f8a7617ea9cec75701d54d1e11e9346a737199417153998a36199c3944b9387f62e4a9cbc65905c54e5615685890c5d4e4e1f286b326694e461ee8080a71f41b4857538da6fa07ba9c5c05d00b20ac292ac22d24a94e263c19065215d1cb62ad872ca70f19ac0a182e8a70b16bc11253838b5a174a9c0c3b308a94dfe8519368a6fb4aa405d537b8ea602ea5afc34d16bd4de602a935ea6ef023c1125375821e0b3a9b9c78320f61d8a9b8c5b104494dbe31b936d8af6166a9b5c10901ad4da602b935ea6cf015c0fe4b4f86962d3a9b2c05704054d8e3c19361a0f607f29afc57f04054d76318933aa6b7178c2a651cf80ae473a9acc18d09f606a29abc59b26ab1ff43ca4e17811e385c16750a5a14a08929a9c4c501054d4601a838120c202f29a7c23b269b00b480950578aba4d2c82b85d2a5c315ec9705347811a4d1a970c55725c24d2e0199012a6930f4483553478b620b4c70bce17044941c602b9070a0fb0b4c83e80bea0e315f4169907104054d16294852d0ba54d0e03b93418fb61d2a99fc08d04494cf60828352a5fb00f408d92fca67716d42fb52058986142c90251ef8a1a47ba99cc4bb25d94cde25d82eca66b182c42d8709091a126c2919333a43610b242dc85b10ba1fac474842d0916148a998d0f70a454cbe6f18f21049a3ec2996c0430ad20f5c1cd4eff8b7615c412e85fa9daf3c0c76b86391dfd4cae12d804701b94ca612e9304a64f20cc40253258a1614344145323801e007406a4d438ade)))) (q (q (ReplayFast.packedGroup 6 0x4e8403b559f81d61d643cf559d8aae07b2acdc7950f42566610180050449565e0be871f09de072aacac34b1095451e25f9146ab271aec1a4870cab23066c0e1558f820a07549e74b9f973e12da90cc7e920a2063490c530d9dee4c34771558d848642627aec20d042e3d72ac2ce4d05ea3b8a90ad585242a1172ac5cf3d1d0e0bd47e855899ae20edc7f55587803e004406c5585898a1172ac1c3ef087d06960a381a4ab03182cab3557f89ea13dc27d8a86966f1a0c59b53a1a74207aaabec5050a0e3182abdc4fb26b255e68658801202d55de2819294aaeb41e40fc856b07c121260c68848a52b0f942e59295202d55cea11827f20b555c681e9112aadf0104ab6c56b03f155ae235846502d1474e37b91d2a473140c05992391af9454628585e522a21be2ab4c0530052042c03b554f8aaa07641c087d30f1d4cbe2b187850fa6553c0f64db9a65e36e2882c48f220940ce0cf86c9206626c22e1c5c3046d559e3f490d5086140ae1a586b30e1a40ac5c044ff89fe5502ab2c4810d2d4fa612c831f2a9a0bcc00d93e8aac7020cab0c6ab2155557e12c905aaabb08649a54e53811602fa6ddc05d010536466c88e531b1200e46dd4e53806200d4729532faaba4cbc1238dfaaabb09341248de29b733cdc6dc932ea47f162c91f555ba80a0aec4da555985ba16fc334555782ae212aaaac33b0e71554e41688370fd223a480b82ed098e122c21655518a2613dc915553b8a161af437c4735828e0582248c46508d21a5a213c491084e1cd2218c4330862126c8f347efaa161ffca9d87ee8377443c98187ff0375553e0ad8382aa9b0034005831f04b208dc2a182f2aa9700a42a883fb2a930edc1c0554784ba4c82aa2c15d1b1d550e27d8522aa8305644255539869654e2a94c6bd0e4218b438b53ff82da12bc9ff4103820654a2a9fc525292546c60cc86bb23620bb2a9cd0d520a254e2a84cc010c162ff20ddc1bd0376123ca84550b8fd24144a8553038efa4c0c3f5848b08651fbe80b82ed098e1fbaa9ec34b23e3443c3ff91f0a7a72004874928d89f2544a1c8c69309860e4204ec4ed013912de25b928ca203046c9e950478a26411a81fc727207d34f627c910083b7076c69e540389f2500c97655378d2244ea908c3a10936484421f551589f254529e2c19921aa414435d93c4a8370d2c30581b8a05b405c81682eca3e3038ca9b82ed0996131c24581bb23e2506a3f7c48f0fdd54ee26590168fdf038c3f78430a42f038ca9b9017068a1ffc38f90510fd2180c90b502d891e12348164a138696284aa9cc1bb037a134424c5537a02e443c3ff53018c5610fa80ec0e3097614841d187ff26021fa480e470f8c06519a0dcd05121aa1c3438784d1037154d61a587c30f96215c86a88e9252f4a5c24c53c98b2a4f22a99c27f284609e26dcc24b1b7154c64da807116c154be5938182aa5b15b434b473984560b6c13f452f8d661b621bfc37106fe4f1c39c86090c0a14baa95c3b7279108ce11980a2aa4f1d9455690511006549aa94c3e9075d1dfe474877f2a4f405c2658b80a27b130c89e53f7897a4fda297c6790cfe14ba887c7e920a2038c0de81bb093a443aa92c1710379548e25e92ec87130e2422d552184960db2a8fcf1d1e9209146e2551d89f2430aa8dc5f50e01546635b951789f24bb4a8ac7ed0db1544e35b95118b9a1b62a02c2c1058e0bfa07fc0ff2809421615682b304124212a87c209056954363e98814aa17038c90bd217093a10ca980c77d20a21fac3ff9301085d54262658522a4330f940719218aa0f1fa43ff9016a6071df482887eb0ffe4c0a904d2090a41541627d923926b1540e3a880beaa030384a7fc2db281148ee1d684b0a20f13ec91d468d8d7a1c8c2f2868d0682441aa7ec60b14d553ee1a890f0a9f3056423954f782b2435aa7ac0a5298553ce0ac8bc0a9e3003c0108160a9df4bac1a054eda02a0372a75cb25090e130483554e9955a4622414c56f105146a639186bd2351539e1218ebea9cb43b4a60d4c106cd538e0258168a9c3160415754df86764ae2422c04d108953761618368a9b7093476a54d990860da2895d02f2312132c89554d78f821e525a7c347169d53561d1933729a71ffc3f48b86a9a3180ca04c3512811533e1a3834b14c95336025905aa99734cc756820d1d71532616d822b0559531e87a901ea207440c59254c583ca0784186509b8a16119436186eb0642426c47554c3827e038421754c18f8a52fe8659180a97b0a5ca2a54bba64e18faa5cd0f705d952de1a594b0a96b063459a54b3831a055c81754b186a23b92a57c21126f150a61648a2282ff05fca1453d780f205fc9eb54ad94a6056c54f54ab83ca078c19754a98bda0b8414154a786aa48c4186829d067140e61ac9038a94b15bc2b688ea8fdf1fbc3c081b6a94714ec2fc47f589fe1fd2599c4f91665528632e85fca7ef13e49fb549fa2de0d9a1ccc415073152768b7949b8a0a02e40d654998aae07ba9faca9b059228824dcc2cd06d1207e40f93f527e626e2a4bc0b103595256161836c899b172c28380b3035a1dcc3bb87e510a61332a49c62528a95246072906ea91f0cfc772548da1ee4bb2904d20910054cce1d19332a9171f043c554898c4251529dcc2c32771521e21a84b0a90b18b4a2a5483867e3bc2a40d47117d9) (ReplayFast.packedGroup 6 0x539e76182431df95286a738eeaa16b196485a466babe219ac11c94a12c114cbe9978814a943090c11c94a101b6368ab07c57d0f21528606d8da9294236bab04c0db1b3957c633582392be257ecb0782412c1157c6af882392c224f2c69782451a455846af8866b047215c49d28d29294234cab07c66b2bf63a6c11c82452c1d58360219242abe319ac11c95f12bf6583412282412c1f3a9ca508eac93d327a405c8996ac1b57c4afd866b04723a6cb04c24d1d8a528476455fb9d7e090475055f1abe257d4afcc239260957c6b0495f90cd65814afd95f0a9431bbca5055f1abe2582e2ba95aeabe30914723921d1df257c478256099d7e57e490e8ec1005219acad7856b0ae215d4b028ec31d8a3b1c71d83b707f611bc5e9954f05f23abc1818ebcac0f41ec0ec560584725332afcd5f92c0715d4b00c23903e957e611c95f92bea130ca1a9059090957fe77e83b71df157f611c8342abf715c4ad755f984720d0c28594eb03f615dc90255f59dd6091475f466ba47e57d4afc8239260a19aaafcd5f91b3a08ec6cc55f9848e08f474d55f79b4608f475f55f5a47e19ac75d8d9f047209049828e9cabe754342cf55f188de264c05880b5150d48fe11c80da90bf0ecc03f466b847248fc06d885e82bf11bc01c81430cd60be40af523fa47e092c1228ebaa47f3b1411e8ed490bf367c6d4823f1b3920fe103923e8fd71f1c5be8aad220a451a3c0d225107d06e61a581b88efb1e0442f877d0fd6038c30584308ef721643bd86bb0932439aaf7c5630706491692281eaabdb12340c355eb86920d7477b52f7809e4bdaaf4d1a509de47f2af3c0f7279d57962808159068e212aa00c3e5280154d6a9a901eabc743d480c5123831a448c1b4849f0f861f1486a90cb23021c2a8f3d1e7278d53e628685f5272d468e0ac91a28fcf1f9c36c52198a0253e28bdc36d0eb745ec0c0472b816648643ad924c814f029c39587d1070957860c692ae802700f403f801301ad06a6280815903511d763ae81a6a4e30b1c08b45158a2a140422f819316fe1aec93855df82b213ec3e7c4bd0f9e148aaeec50b09e1576e0c68d3cabb3123c29155d78eda432c86a88010e1657562468522a33b0af48ce523d831a02cc91e55d382220db2a63d4c72b71574607b93d096670d1c59955cf83322cca34bc5310b021a5c35755cd898a450a911c50d0bea488aae5c575286d55262aa9548ab93067c364835b066956662bf85b12b31571e83d9065040214b440d55c5895a129425784a90b060f2c2d447918f22080a684c02f1a11570e2f58727272d57062b285f6ab7f0d8c082871f09d613bc21f84af03952e7e0ac8075173d2dde5bb8522a16302842dd90b1046d56f687b8ba0ab77042c0c155b788b244ec22d55b38b5e27b404690a4ab6300ccad5c5af011a030caadd06d044954460f281e30671528e23482f2903f207c07994a316b60b144d954a3857a0afc4f052bb9b3e042c69252a5a0c2030a951c3b726a13c5e1228f16876314c4a51405f8792017c1d8526583c2078c158518f8696063435990ed093e2cd279bc5830786130c1ce4f199e324a949518f709e333c8479b823f1e3127c6280918e93df09949e54121807e0484a0c49ed8aba09349a549eb8c161acc8b5882d09371fa486a8b8709361c224eec5072a211fb63f692fe93a7055c9324993932627724dfc5072aad26d60ab925c9353067cad5499393de26d44f68993236e27c24c9c99310161f344f789bf06ce0d141a4834b13a64aec4d449bf937e556c1b649b5936a264e4c9901713d5264e4f584fb132548de246923693df56dc4f889ef13d656c44d495b31a7956c6ad88992ab730d241b355b1ab6e27c44f5817d165e0754ad855b7aace27b44f589ef09f2405c4dac80b0f9a51bc4da55b5868e43daa44d1a509de5222ab3c6212acd56ce0c68992ab632cb44e943eb87d61532ad5c357207556a61a490fcaacf1c94a275535aace1ffaa98c7c32a6a210c86a91e5891a47928d8d1b1278a1ffaa5cc4bd29714e5e361833b0dfd456e0ab915aa71b432ca4d5121869606e4890520989760e8c90453778196034c012530d82fa420a939d2ff2aa21ffa841c1c5218a072a779c2d10f521ccc9b449e7a106206a3ebd53100ea01bc4f345278b5e4dda172c2e50a4e56ca3cec2390bf51a1623790950fae1a12293c6a92b510b96ad893972b5656cc172879c85cf04d406d42e58d4a1aa414682851d56050c1728527261a0b9a293c73b0f06149a755c2f505f23aaa3cec79d1de61aa47784e1b9dca0c4475f479d851e050c2b385651e0a3a9c70d82fb0f393bce0a192731d4e0bd41478e1b0d4a3c143cec30705d23bcc39b828505221e747628f030b62023c1888228a4e70a3c172865924e609b435286a902120a14ada85fd026a3ab4ac28f0b1c3a3b246d78561011609049c655b58b0a19642d4844f24e556ce3548eb8ab631aa472655af84ca07d2ad6c08d0b5e089aad5c6a90ad607d41328ef0ab530c0c77153978d523b6a9bfd37f03d9149e7648ead0486149a939c26d272d3f3e00992729e573a84766820b1d653a167428e511e760be47954e859f9e39dc17b8e849f9f0bec17a8fceab4f004c005807cab4b18d49c155a39cba082c73a43d3825a00f41e942e98cd60ba2ad0c56105f600dc0f653a1805e)) (q (ReplayFast.packedGroup 6 0x481439088d702c605640e78e4c92cf25dc902896892cb0dcc0088023003e006445392051171258e0a786770e292096452882512c625945bf90cb10020d8480f917112ed259689f88b892c7229441286b7122a12e44478b7f21962004976891e92c323a43ba8b7f203e22c2495c725223920964b0892b104a469c4b6482592d2352c97687ff02fa589488b83610fd21314277871d12a6072c301882492c31aacb12493f831a44bc8c4491589721fd2452c8a51229234626193e6914b4bc44b388a512ca24fc4b184bd25da202c3e688010b42481c8c3896111a224ae2619624914b4bc44b3893f12c622945d0919110022344865962722ce24aab13c37316fe589a978c9632c522344b15896522e24bc4452562b91a2229425e92ed1002432c0c68827122958a64b196291256067c1ad930cac5312f4b1488d12c562594976880121965894261896116fe2292b15d629227e2342b14c93f068e462c4525627a40a2582b12c51d02fa4f9aaf0d0cb2bc1588e27384e10961356626e8d588f7f1cc43df562180ea2e5ab0fc4fb261158761a38c1eac37142c475538da71a20022eec5e70bb958663e087a08aa7154c1db8ebca45f2e840ab922eac2f09449d253cd8b5e4f3230ac5b10c2957d60868e34a4af13e486f925699ff043467f55d9a8161aba94bc8e92a4520d641a8373240946e640090cb1af940d6976848d237120d626188349757182c24d4ba5897a0d9c3e187c70f96435455688e9252e06125cec6910df92e0e0ab917a96eb42ac870807c95971aec42a4a3d868640d24e1cba5147a2dd4565918b02e22e843ff905101e64644873961717562e0c301862d173a57643f789c296eb57d451e8ba11002432c27d915516e9585e1a3834b1706519c5d55357a6ae4062b0ac0b3203240f40d35613858e0db2426c1b910995846291848f21cd57d68b38b82a147428c9bc55f3820a4f3aaecc841159605c45ba92811479567ea02836a8efb03841a941bd82e2038c1a5877d0379215642a870ca147428c9a64da78696369aaa4c1651c9955060ac84b6a9cf056c8c45119897e4462a50c3610e394e1e97a929ca6af40f4957535587ba1172896d12d030508d611a82b2a3f300fc8fc530ba25a45a28eec02f2a9146f60db87ff2bb1426e03a91bca12b00fc0b34835a40a1a442858d4323b90e3e26088eb164a0e3c41a4fcf861620fa6d5d31725ee416a6d3c5012a8136760c6817122bd366e0c6902e8b3f432c5bf440f80a60edc03b92c50b3d0bae2da86490bf508a620a9066840b567c1144143840a0bac122823f028608e42078ea120b23b9a207c40f03e641646d2440f9d3a36647518135082a036a100c57d0b364d54100420585d6091411f814304723674102840f090607cc6d3440f9d3a366475281698cca05a2173c7fb0c2508166ce82eb048a08fc0a18239040a0ecc1db82e703e6416c0208cfe85cf3a746cc8d1f026a00f420742059b3a0bac122823f0286081474e81f31b3d08166ce820503e60bac6ce82050ab6091411c960320b627bc6d6804b19fe361c75e87d10fb241ec40c81d91b360a446d586330af6165a102c2eb048a050c11c8d99040a0b9a77cc12d01b508160a182eb048a36641028e990ab60fd41488ea91df20e04017925b1a3d3be62bd86330e771f6439d42058286081468f8ebb842a3aba102cef90afa050c17582451b32156c11c812d1d76385406d83f500ae0e043e8907b04093be60a182eb048a366411c8027005e347c763c12d2b4e0352761c7fd0b393aee01e812d24653abe2be83b7005e156caa781d90b9e4d5a6cec5c902863a84afa8d23808e328e11c905a8f23199c171473b9032165a175cebf1d763b043c881431d3608e4b018ec70ab60ecc82d81f303ea012c0208d9d0ad638ec69183fb1d8611bc75e87d120f61cec6518ec71df20854757830305d53be659e913b167d3af601c90949d77050c74d8bcb847241623c8c1431d3608e43c884831d851e460a18e9b047253343c88d2302863a6c11c90591d820edc71d93131b3a0fecaa587d120f6416c98b8ec708de2f2c651c2f91d7a0c0c0ec8eae97972f345e5850925ed1e460a18e9b0cd708e49e5440f9f9e03520a1c249048609346ce81431a4600f475d812d0472103c06a447580b601f2207cebb025a569a172c57d00ae1e420a1c24904863aec1268d9d0472050c0b486631d91050e2e481e702863be4121824d1b3a092475d94e705ca04d420783f50cd5103e1db821b005a1574af9838085cb09241218ebb049a367411c863102d304d4171414384721724a508249048609346ce82e502d24c2c23a81432c250bae9c38ebc828756843c1873b05f6090c1268d9d0092328c2e49611294208e41a1833d061e1b0c0a18ebd06423b24378840e8287050c1754475ac2a0d0a0b4c2390b9252841248243049a36741728049005a15740b481ed0f0611d4b0b8ec688eb1cec0b0814102920ba475e42e580920dcc10d820d05ca3b0c757856903c216141a1833d2c2e1b3499286a90df105a6a5080491946584411c96172c260bdc75e814906860cf40b4850b0d8611d437c901521360372b0bc47d02c90b9610d820d05ca3b0ab0ac6eb1d913be677c8ea2abeb57d46d156139d8e090c78256119942090c6594ef99df2090c760530ba61638eab04c46f1df5) (q (ReplayFast.packedGroup 6 0xdac03a82b90576502447e491d82e224ec49e84f711e2147e03a851e91ff114c494892709764bfc4018aad097605c40c3807511d921be0c688268e57114c395896b123a23fc4a88957127613dc437901691ff535447f491d88a624723f2c453114a180c3f2891d919e535446647e588a61f944a88603096623fe48e893d111b4cdc437c1b90ffd1f96452860329aa114c3f2846d10de56d449d95db0c42255a437d4d511411f9630184530c621f9443787e90ffe4bfc80f84bb12a521be30184530c6232c44a98621109a255a3f2c93b128232c490d901e8e5724a4233d4d5124d06ee0b184b3114a007c00c846710de041c22c872b0fca223430181bb0fde231a0ddc603114a23fc39291f3068a06ec46788e5257a486ca9148ff8c0622943f788cf11ca239c24dc6b30935223644688e512ba13dc91e88b8911b223447f496b8e4a40e247fc91d09f2548c40087e311fd247649490d112bd23fea0088ff2ace24e247fd0d110b62412446c4f90fca22348f89523068a0d2c40087e311fe247416e82b30456249248ed40101e523fe8f8834b127922362a28537119e231c42d9587118217fc2e880b51b091f9607188cf118e239486884f711ce1acc24d860310b62304a0087e5109e4a9a42dc2dd2811126e27b83e510b6126c38487ff2ba91cae22c8467096622941b9837508ae13142d383e100d21cac07188c70da2238c4678011003e035c44380b3203e3d5c40585c90ec24c6c15c888d11820b04465488d86764b32395c6d10e56233c47184f7096a221c29180b310161d84089472b8e4e0dcc90286d10e56407c44687ff1016228ca8587610c06044c08b80b1057258cc47f472b92ca1cac4ac488d8e56407c3ff880b2a161d84301924d022e02d415c9633111922a646785cb11c9223e0ea93d090df058c43747f98ff215542a883fc90ff13141f0486fac4a131422b446790f6119c43f84b310ea21dc447886d10de220443395db21a2220a437c373240a264c80f88012196219c0c6949b10de0d4496d95c2911f12cc0e6887488cf18c422c437f89ee4e4a0b1c8a506e60dfc4b5816308ce21b44478881240a264c27a84b510ee22a443f85230ffe506c8b9888291531434008801f1e46570c06a488f86fe119c43684f9202e2004865891d10cd119e4b5837f06ee119c7b58881097a4bb440085a110e6481cb1d899282c70dfc4b58163039b07543da416392d60dfc452801100462094b1d81cd02c6223c226901d110e235c0ac8e4d1a961c84454501d897a209429187ff20a21fbc0b8910f2496180c1a2818d116a182c91888bc911f12f429187ff20a200440118163039a006403f888f02e2492c80e818d1141223e466888711ae01c4447496b86fe12cc452887512d625bc49384bd207a231c071817123a2224a81ec4c52c4925be1d9845a92d70dfc259844d124e224c43a8011004600641d9963b00fe075403881631262223e0ac8d1486ff223c25988a5112658ec498927911260dfc228893486ff05c44639625098a249c5d0880121961ffc86a87e902b2471c415816f02e6127c431896b12720d848b8893722c6133c0c8837e92d7182c8f3488f9082073c008888f004658ec0b1903d104a22942a2853f08a2405c31787ff1002432c4b588bd116a506c44d496b831a25bcb1a916312d558d6305941b1c9205644a0496f831a458c4b7503d9082223c0088023110e25b4b1d88d702c605642288d4b91ce22942a2853f0c5e352c47048318b2a20c24b6c841039d223e42090bd0e42223c454c8e5110e58ec25e88d70fe22312447d0bd0e422094b1d896d111e22a480b903d1239223eb1d896d203e2004865891d111d25b641288b912da0634b1a9016ac770dcc008802302c258e248ec18d06e6435c0a7963902b2209c48e488f904a0dcc00880231172405c40085a1111e058490388a92c7314242405637823a0d4a981cb85100149c60379270a37b13ec0c680e32606542c8de56359002432c8b1c4fb22c558be0a786772c5d58ce2f58668ac6345bc8a2562f8a0e444c3bb8853221558b61a48ba4ac573d2470782411f31565e30195971e8558a611e8daeac4f3e347db823f1ff1565e070930986c2565a4a9c96b08a6254a259c4b3128a226c412930912212e360cc84bd171a2e02adcc111268d238e1b980110046007c00c88d7240a238a412c8251162141c2808966ab6b0dcc4a9920512a9209627c8824ab5313bc37c549f8d6e141c6be91130db200c404680bf250b41b49c24c7f8212144c1fa83e50a0a4abc05980d70eda31fc269496186922582897c4f92b6a405a744d5510ffe548a412c4fb09ea2592259c825096622924b1d2851e01258635d860b0e1912ce86384b312c644bc45c8965117a0d24744896110b93a26008802306e648140b186bb0e1a182c45a835d0e4e3a249e0d3c1111d44be259912f27ce2cbc4b353e786e625bc902897e92cf0dcc4b351a796fe432cad4496389660dcc0088023003e006444388e711c60d2490288d7293e2dfa259d1a70966258c44344b38a3a05f4b1288d1096625a44b792ed25e30d2487b51a7a25e22f41a490f9116144be5bf90cb0f8a20045d095b912f1352e3058e48904b209486388871a9623944b1c96310022e8446f496386e6432c8748b7f2226320c4b188d69a97221c1b980110046) (ReplayFast.packedGroup 6 0x91c1248c8919b6257417d895b1929257666990a708ca0e7c66b895b192a11bc4ae8be492fb25f46674a1380aa07f24becce10d52336410c82fe92f7119401d803319ae0e7c6444979827a32821ccc3b3076e0e6466b497780a6043c03b496ba68a16624b4ccdb0c6616624afc6eb19c125763778ce092b70114ab544918dea12424acc46508d64252251c4a10945254e2bf936929ae184a4a8cfb11bc609147b8494f929e091c125823d1e35253e49c8dbf0476376a49cc23f049236ca49bc24704963312248c56d092124d61849622926754e43ff47b18e7a175a194c5b126f21ec4112432786520c9a498c0711ae524a632992be924f0d2ca9844978a02555a213c497084d24961ad9032923f00bcaa7491d868e46c2306c03b0c19244e283852e906b1c9c41a415f8abe057a482c03b2bdd240e25c91a2920304dc03e48ff8aba563247ec2472ab9076e12281da8c4f158c31348fb847e149a47cc0691a1123de25c921891eb157c75e48f3808236ea476c4fb2af905fe1af817e813b139404e48e58082502a471c26727590e46284839091c3110c03648c7a4ca4952460c6c9294d22fe289944891530d449fe48a5897a44aa0edc5af03b5218e06894a890c312f48c4462780760e122e3c6270b8d21260c694968ff3066427c94d88fcb0ab410393e28e5700f491946cb843e2ce235ac15914a51a1636592208c1f00f404b93b48c1b158c96781ea8c131574809414d8642053482e46058492092c6cc453f85ea0be47a5451f9d2e395a0fac1f520b614cc005823689ff15749a644fd9dae12ce25986350c6e3bf2259ced50c663b4a233c45b0716108a231c0f70569118627d884888574ab4a4f43fd8c5a56fa1dcc3fb1fd50e9604580e7077d0df6aa993b886df0544398436ba71a4bfa00fc011003201fc00f80d7127a226c43b90e31275039680780e52009058e0b0848681cb11bc74a406d80da12cc499816312f20d6403684b31266058c4bc80e511be0dcc008802322e247cc4bb891f02c205c486d89690377130c350848482c701b40b18944836b432c4f8416380da039446f88b102c620941a584b3126622941b983511dee06d430589730e4e25dc86c84ff0cee212c4b4814f0e2906d60b1806d01ca237c1a588b1096624cc1a88ef7031a1c142a2853f1dea40ac317872712ed058e0e780e580da039425981cd1265039603684b3108224ca036c163037601b407281b5108212cc452893906d640f4493436b897a13dc29187ff0fd2565ca6a41b5914a058c0dd806d01ca12cc0da836b0c1624d422989271126589447684c3173e24c21b5d625098a119a0dac1bb108201b2072c4b3108224a2036c1bb02c62294036837d01ca256c0da895f127a182c1b9941b109a1ffc4ac9523240a25720dac4b3125245cc4ae95231002432c451818d104e244a072c163037601b41be84b3114a0dac0da83a5021203948dd893681cb172c27b83e5202e4a5440087e307fa00d449280e50c061814304836f031a224a1b7c3e509ee405c40087e307fa43a43ff905110c60dbca2a86b102e23a2436981b708c2118c2af80e729210e960b181bb00da06d41b588a506fa45cca3386030772172c27b810906e60dd480b94d52aa61ffc401863b0fd22ab42c78b87093a122c072893b098a44a41f040e58b96554c31d83e509ee405c40087e307fa155494a80350ffe1fa45c383a509164af407290e9219618f4a6a851327720b242ce88150e9e1f4c05d8383031a13f43f091810daa1ad434243b989ee253480b880b0f9a51bc47c41b586d622941be84b3126a45cc4bd84f7202e200486587ff0fd24144a338603257a2e1c24e83b9036a22d441389228773490445a436b86fa12cc2a2853f0c5e0ee449a897d129213dc1a590172a621ffca9c80e111ee0dac15c82bb2812240a1dcc5450a7e18bc452837d0966147c30684f706e60dd480b94d52aa61ffc40090cb0c1e506ca30893912ae241426283b90b9625fc21593e68c1f13dc80b87ff0fd24af407094d506e60dd4492893b098a0ee42e794ff01e5183629b854509ee0f941b985c90bee17ec902860d266a183c49289412a0254d2307c34b0c3918364a795530c1a18f228fc5370a8a14fc31788a509ee0f94259837306ea182c49c894f202e200440287e31066147c2e485f70bf60ff490282db277a131430783e102465022307c58f0c1a190228fc8a50c16253c28f897f0e52172c783813d1f92183616488fa8a3f229427b901710021f8c86584b30c1624e41f286d127ce10ac48085cf080602e445e442baaaa029445e818d03510ee6aa98f030c7604e48f5437d8a8a14fc47088a5119e12cc46388cb06fa180c31791731152554c31e82c9117d0df6a3388e706fe182c4719535203e0384402883328c253fc460406d8376058c25988a508a61f94395806d119e231c466896b0976239c16f92ff0ffe20043f490e91e8603841a89409117e230446582bb06fa1c9c47286b3254d0df61b98fb91f7e1c1c1bd92a711c501b645284b302c606ec3f2872b11fe25ac2298631123a05c4036895f12ae23ec27b851e80db05c425e836f0c1e18341a5861d05da215c3bf95270ffe2004401885d2a72284c3f18b7d27f2038407380e5085610a426581950d3223f447a88f310c21fe40c3806d20de0df41dc48fd830e))))) (q (q (q (ReplayFast.packedGroup 6 0x130c573922f0cee33146784cd9868a0d1c283814f031a06ac3b88aad09b61b246ce8861097e300c66c91ff286e33c266dccdb068e4fdc52f4cdb941627ec25e92ed1016559c3e6946f1419335e6658cd30d7a1b2419f8cd699b34454350871c99af136c2618b250d423bc2669c4ef1996469435e86c9067e0594669815b1c81334e95b8cd2822f045c0e74cd394ba0d1c5044ccb839e0d1408b4cc5a0f223aa650c19324ea320a5c5c02300220dcc0b084808b7b0aa47b441f58a0e1ac426d90cb21d206ac2de86d681fb04540e780fd0d921af419f835f03ea3b941a3919518311976025956c83eb045435e8abd0d7a045407e9567163e1b2436282c902ae2bac19f81cf16363904960943302da0c3476e8ecd050a386a08bc4ef261904562778361261904063898ef081fb1af4513835f0d8a1b2465086bd14c60cfc27781f513320b1c6628a0f02fa072c1868101206250cc00680fd1eaa39a408a89cb2ada355c10a8fae822b3c847c082fb1f5e1a947da40fd86be1af4364833f14c626641638cc5141e05f41869031001a13bc0e580fd01c20ff427584db052e0a2438e836d0f921d7c4198ccb022a172432e8aa7022e2e2c3204cd184363c3a08ac999022a270c06a8fe0822b0a0405281149997416c83c942304ce0b742118458998b06cc65e41f594c60cfc6678a0f068e331416d89c303d23cc40fa8cca999f05f407b81ca998b3d7c7d5820b042608447988fdf2ade359a650c35f0d7a1b24531833f09de289c18583031942283c1a38cc5199e3eac1649567154d333e16d8285138607a47988ccba0b64c140238df4998b1af43648a6309de0d7c18583031942283c65ec34703a23b92650ca2703960a3c07b829b13320b1c7d58f9f06223dc264ac46b2945324631a891299131aec1a4836721da48dc3e54c7b8382049c0e84b9387a247625b0c6350b5a0fec2e9497d8426473a4bcc21328c6473a4b4c78320ca08824aed3cd07e341b405f4399873232f44b4956f073232f44b4804107e2333c272846509ae33644be8cd712ba32244728cdf12b23254a11846f19b6108c1fd8b6317a6084c4bc49cb808201f24bec465073232f483483d112d125e617c8ccb060633424b4c399197a334c63d83f1199e139423284d712d215ac352956d19be07cc2419079286e009c644823904e6335c2118c950222336c1fd846f083a2f4c3ed81570eaa03124b4c399197a334c63d83f1199e336410e895d191204444b4823904e6336c2a8863912f2335c1db954b07f625ee3ec882310324d142cd4979873232f4232846b243a41a40278167089a113c64a89cb02b6264a4b4ccd912ba0e6465e8cd318f612a4250905919ae0f841db8979092250d466f8969192925e666b8c8907e2333c27284d719b6108c1258b9292d331ec1cc8cbd20b2335c1db83f1199e0874232846f16c125761cc8cbd03e6334a47ac631282d1f5e232846b29c50fc61cc8cbd07e20e6465e931719be1f5c1cc94cd19791f5e1cc8cbd0fae33642b595af19a51f5e64a8399197a416466b846f0952128447a858f07c231ec23289790fad23d61cc8cbd27960e6465e83f184ca334a1ccc39912ba32521ccc97d07e20e6409c8ca087e30fc411c803712f633642ab82fb03de1e0c83d88f519ae25a4665897b19b215f41078cc526ca3242662c399008650624b4c39900864eda4afc557041e15f42cd48f587e208e401b897b19b2155c17d81ef0f121f641cc879111e925764ac83988f230ecc042439992f631ec66c839900e2336463d802d043625743c587fd0aae1e4466e857b0b391e4666c83990212331466784e909561e4465081d3052a072a3c8ccc5199e336463d802d043625743c1907b0f210e6663d802d043625743c487490ea6331466783f10472257c66e8ce10ca631ec1d98399191225a41fa80bf01163244094926892d30ecc4bc845c92bf31ec0168cc5199e155c10d895d0f121d243c587fd0f0641ec2bd8d0912be25a2684c07700a61e446484ce180ee014c02a8c91051e332a662cc7b057233846628d0899c331ec6708d089a97192c95f4d0992f63362670c217005a25743c4874912ee32443c587fd0f0641ec2ab936f19ba0aa40ec8cca998b0fc40f3839912be09f25ccc5650cae16a24afc46507660edc66b841328c925761f88239202615842ab8cdf0d4a33623c8c297051e33749bc8cca873311941cc43f199c20fc44af82ff173232244ae81350f212e661268cdb0dde334a4afc97b12be334a4bdc6a919c1257e1f88ce10dde336c4af84e508ca135c66c820f0436332c63d8959192a25ec01e80431912335c211824d08de0fec5cc497b80ba25744808ca087e334244bd8cdb19c2257425486670e520fc4644824d19890fc60248135082a03641f88458998b33843548cd90e52331417f4d0992f6336c4ae8ce10d5233646a5895f0ac2335c01d86670e52331417f8dbf0b9e4ecc684497b92ba33843548cd912f6197439485fd198a0fd46c28cd71b7f25746a5895f0ac236fc3ec88190b3a0ecc1db8db318f536fe8ee838118f60ecc6d9c13b01093616670895d0cba104c2fe4d4b8afa15ec665829119b93426ad089ed192a256c6444cc592ba139c10793e11995247e1db891e92bf337c669895f06852ce61ab833892bb25744beccdf0d4233824aecccf12fa) (ReplayFast.packedGroup 6 0x1fae20a82828edf062c841468182ae2b521ddcc2d0d0230141dd8c5d18ae55fc6444681985a1a043b787b516051a065438c2d0776317462b81d5243256f21ddc3bb0d022c0a3afd0e922150eee6168361150e0eec62c85918e4a3c921ddcc571742202c3e6836d05922d8a053d1450f921d7c3e38aad059a01c43f59147030204641dd859102de05cc0aa80a6966b0b3487f476f950e315c340919118b91a0634091bb18b51a6e3b7918a8d03315ca91880121962a1c4378bd2832f05c459a4195a97a0cfc766402b82e20d2c35991870cf61a043e187c50f8e43b459a9051037243a4556848d0d3606540cb95250a5e061c8c485ad00a600ac837521986920d2c60288411605483e25e948c8ed30da487687c7093e12343b447eb80e21fac1b64831897e01d44185207a48a189a901c0472ad9335e0ab8cd6a3ef363c74182451cc147ae6b88f3d04363fca8f3ce011ff209147c651e3a19e1bea8efc20f1ed1438eabf852296731b0c59c4fa985f63ea2757cf0b05f639326f3c5e9240a01348e192429b9334146e48de51bce438c7574e0d9c1a0be46f851d99e0e36bc76481db1df5473e02a857d258d0cde3618336881f00bc20751bf876e1e328d8cfb71f0f3e1c7c651a38b7e0aba8cec0eb0eb21eaa8c6cea11d7e08ec76651579f1a51347db5151812e42cc2e186fe9d8b025c762512b812e08da894c44b00d9446e6b3801b0016142c9748f790982490a2dfc62300da16fa887c18d02e24c2c0d45109803a4eba871cd051b9208546f34f87847a38026eacce519aa08f4646495192a237547c3823d1bf53e1e7c38dd5849608fc6ea503382ca53c481950d988ca5772853c1f320b6010409f503d9ef609247cc50399e3a3d24794503396f645420bdd22502f510061bd84009d8b00f406e494f82863b12302c94f0c0a3a9c1238da8929f3a74a6d8d9e877f253c1df503182ca4aca815c50b20b24e1cb0d4f798a16121a6eecf791bba092c7cb4d8d9b1a08f41228e6e9b1b363411f8d949eef3ddcaa681f6a03b10e44e94f49847608fc7a44f178476091c6ef4dd1a03a3ca21dfc3bf1b6b36d41268f169b6b36d41218dd096e31aec0cc834d16e2483a80ecf7b048237b2807cdc51e5208f478e5005807e05827efc5a3219d3dde299853522ae08da7b8c575249d3d7e15c930f0492091c70743f39ace1cd41f94f578c52519a690cd1f041e34827a5d259203539267238e490c6639127a1c6c31e6f1434a8d4f3190a21dd40d34f2581fa1c62791c509098623aa78dc4f9245a4ab265ec4dd09b60c1c65e47e78b961f9a781c0b123393a268848e889dbb1af439086fe9daf1b2419c43bf929e3c947bb82411bd1063e97a905a80d7069c0d58181005206440c7806f00d60efa75ec3690f861f2c74bd0d511d240d2198c33128593a5680a90b88bdf17bc2114e89898a1c948df4e7782fa0d749134df58a0e46321ddc4bf16fa2ab490183ba9b7f18cc9c14cd98ab600d41c04ccb8c66478a328c71f0ca21c6265ec303067132ae2ab821b20252e56298939e8f1b08543c64329811a083412083288d131a2433a478d80521e325c5c1431b523b141208ea693a701b4924862e8fcf133c26887e708051fb697481648d8b1b14312871c8fc3386c76e46c79fc64c7c7e842d980760b62004c00923ed0c460ab9276822b1fb495641018202351207ec0fd06221af4364833f172a04540b28bc102b2332c7204115862203f45e18b95197a04540c98dbe86232e5465e81150326141c07e882706221dc43bb90dd10a6481c4e986b109b630ec2618cd907221c9461786d90853172c620431181fa2e5408a8cbd0d7a1b2419f81570622136c0c987e11716332c0c988270eda414436286c70a9a055c28386c909de13ac3588ca7195639048d284d328662bd44df8171036e0d1431282091dda0c3421493ff18692e2e65e8b9513a604523f0c945171612f43f08940862307940f194f11cc2390473b8311039e0d8473e4dbf898636160fa92c29acf002c8ef4d09a4c6069a670c68302ba20aa08ac0fd0d922eb407e8cbd172a04540c686c9104e432c4008ba117f533662b386930d5d045607e86c9022a2b7a5cacccb19b232f407e84ef09b629bc8d28a0302e2436c53684c319c21a845ca93f699c31b2435e948299bf3cdc2d44cdd89864ba266dc15b25a1336607e8a4299af056c5364cbd8d7a32f407e8a728acf15a42b388ea997b32f435e80fd1885334e0c98505117e33463b69154997b03f465e86bd0d92587c5ff4cbd81fa1af45e3411789f6148207ec35f0d7a03f43648117067e294465e89cd19a22b6c35e86c9176e0d1c5f584fb0326210c7f183690e4a2fbc1648b4299a313bc1b18cce997b0d7c35e80fd022e04243648bb7067e334465e8ada99a31af407e811714a21af44958bef17d62ed627d90fa822f1b2435e833f022e0454389c1cf1de1045e39287110d9203f408b83450d7a0cfc27786b10d524c340e78eed1dd233441a38bb30e262ed2668cad715b21c4e25e86332a2d045e36486bd067e446c35e86c9067e1c4c7728713022d03f607e8ccb86be045a080ccd11ec503f607e86bd0d920cfc0808ee481fb03f435e86c9067e1b1427784db199646946698cd7029e50cca788b8b19b6336466e911321961f144e98abb2ace51bc58c4cdd8a0e)) (q (ReplayFast.packedGroup 6 0x32462368e3b03aa324271dc46d1082073c648c16502b2390419d93f298d3056425c836d0f8e1f2c55688e923122e8458e4c0d858e303260ec17d03891d6e037875b22893036037917a9813067c1ab92888feb0a247c640ed81da0d3c3fa4aeb83aa3bc23fac1d50e52302235acb2124c231da076c34f0e52303435a80ed0fea30745978c748feb1fd480f92611002432c5bf8aeb18bb2b8c8b147f598322dfc1a490cb0f8a0da41648b6c81db03b43fa95db203e20048658b2f22c62ba4571c18b10a51fd635984b90fea2fa2215c5690b5103b635981090a02056425c87f52b2a10ac5d9901f1002432c2d090e922c6069c481891313ba062c2678191006a172c99a80bf0e9a1d5c0768853039e2b8c07d8e1c90a70d74986442b8d6614045bf83490eda1ddc21590d510a632443864c5b9842577c63c4c1f983e577c63b46b5869e303435a4c59839e520a35ac72908da059419f8e8702ae1ad2616cc1b18aa47045b74c0d869e210439481cf181311b48184be5833e0d5c8414bdd8a1a1c3e38791328ebb02cc3ae9024979f17cc9ad4b4d9d623b4c10a8d24883347ac17f440b8816106427849a384f6480c13f47bd84f6510c13f434faace0d3a3ccc62d00da18923b9c2cd059226da215c6b703260da43e187c50f6e432c87483152a2610aa388cabb157a3384557450faa161db20cac7bb2bd21c441b0917102fa07243da8194869f143c6168773069e1e643de8ba124c220042cf8ae88f7b2c64af28c168f3314043cc8ba124c220048658b7f21f6268a3ccc72117c6056425c85010f32579462b479995ce27543cc8c0c869f1dcc1a74799831a05c4860924a869f519c3168603061e0d7c390815903aa1c14280846d02ca390c5a68ba124c220041a790cb1c821ef40d583430f32064411c822b044238ea5a6c159097214045ee8c57031a06ac3b687712a162ab4a7389c88ee71dcc3ddc3631e491dce0ea872102b211b43da8165067e3902387c5f522e9143e387836122e21dcc420850f179e12e45a6450f8f76143a5e7cba11002432c1b0817d22c6062c8d2812703951eee1b08ccf0316499c1b08445089e333c0c58159097245c428087bb16fe1dc486586db16fa1f145ee8bcf0d0631625e7cbcf10622d023ddcb4b2c42300a287c3610a1e317caef8c088a1f333c0c59267180e2d945bf82c928e910ee287843a8ee7056425c836122e214043dd877318b62e8440090cb0b422dfc4818be51839316e25c9171169b31d43f88be88ee7056425c836122e21dcc5d088011016471c86587cd16fe2f94a378b4c8ee705641b091710a0203dc66793090316180c3b98b7f21961ddc3e28853255a3166a378b6c8ee730645a585cb03560b2497787728f770d840be91e1024e4082387d1bb0e1e073c88f815909720424382850108da059462b8ba11002432c2d08b7f1206390462c833f0e9a0d543dd834f1c85316672081ab034e0d0c0c88035047202fa62bcc5716352f7663487f117b91c3e8dd870f223e2c6c25c8c578fe22b5a61fc67727d530b61af8f24980b53a43b8470f8e1e30b25f2d181034e0feca8b470f88da0fd425a90e310062ab43ff87e917ca1c3c5c3849d22d12f9623683f5096a438c40090cb28ce18b45f28b0b180a2c32616c46d07ea12d4871880121962dfc23683f5096a438c40090cb17ca2ba45758c0582b2172c8c0951697cb11b41fa84b521c6200486594f697c718b45e9c0fd28a92de6a4e949496c74064af0880096933c1c1378dae967f173c4e14b1791d24062581c6b32a292a1e9fd8458925f055cb0a46fd887e136427586fc925b02e4a28491ba43a3faa48bc1572231234e10f940c891f4f143ff82ed091e12348ac48438692483a230c19309f60d1c421836911a606b4086846091a71db4865905110025842073c0e72c3e2e8440587cd11a62f0446acbe328de2cfa469d56701ce587c25e823316f22f02437c06f05962a1c9e743ed8326525a119d61f17cd032606483ed034603c4119485784863f223dfc33b1e851dbe0e88ef086df10fc0364155a52e2142073c0e714ba459c52e8a6d02aa2a745048a5d06de2a7c8688a9b097a4bb440587cd28de28821b7c34b241d05568b99167153e29b425e8a0902e20d2c42b836714d9039e25e80e717f2055460992ed10161f344018aad100243a4865892f125a13ec5d881572302069c1b686d9049601ac5a4415582aa2b940be836f17611a06a378b4886df2e8440090cb17f213ec0ab95bd068a1dbc0d5415597f2464434d8c1481cf459c0e78681097a13ec0b28b03162e1b24a33835521a2180c5d08801100a432c419886f0f7e246c5f2891715aa2f8c0b8818d23a218b486b81ad01162f6c0aa921701ce4ee41b795028f7f2e844018aad1002432c25e84fb02ae390c0d3818516ee46240d5834f005205bc0b988d511a606443df486f987e2f044378af2962f2c5c5f38d9d18e52c0e25e84fb0e0a2e8440088031016432c8748aad0f9a2c0c8c88b1511aa234c56a891302ae209c1b68e4d034e2ddc0c887290052092c088863100d641f2340c3bb22ce073c0b29173097a13ec3408b1722ba2f9a340c6811742202c3e68b0323222ae4a378b1296072f048ca8af28d0313ec393845113262c0c8c886811c992c0e5e08af316ae0634188436f82aa0dba543c0e11e95) (q (ReplayFast.packedGroup 6 0x7540ca4c07859a24ac6354c03846607321f5c4650722142436683ea87ff02cc28284c320325854400814f21961f8c87492af099e13441ff8379090a19dc36b815717e51dd6a8392bc83eb119426783e303ea13c2266c0b30fce1332340c34909f61aecaeb9130846703b411988410eea130c34084fb174220048658c030d222f6a601c681174213ec3ba84c3100243a4865885325e2062c38881ab0cee055c8648bb697b7214c388c4dd0316440a340c7750eba1dd43888c1917d61aec1a486808e230cfc261870501ee0d744298711204e13740c5872925d23f8c33b8349219249d45d94bd9a98214525e6c0b91e624a9a3bac8410eea2e7e27d8ba110161f3440090cb06ce0d245d88b2f90a6055c8b647759082303c35d834917c21a060ab8515a1da0d9c24f848d22f908ce07686810a2a1d7442082328ebb4664902804d0eb9145634080ed0a2a210438882328eb72e8440090e90eb51c460be851d0986119407b835d10a6409c26e92e9089641741868453107d1b6e0be8bed1836455436d90cb0cee1f141b38345210613740cd92e8846731bc1198c148a2b1454476868101da2cbc261877510822e8440090cb21d203dc1ae8853204e13740c592e9035619dc3884b7f97b2587c6054b37966e405a3bac8ed18ee31e45f68c6310821dd460d4b37900227e686587e321d227e2597c59f18e231cc63785cb202e200486590e90db246040ab8be68d0344fc3404919a3522e24301891917b63a24a6a8bcc8d0324ac340836101fa1c7c0be94c50a3a234426180f710a6445481384dd25d12c8e61f8ac893f34fac33b85cb13f21b62564c5cb2a2e27e6517918106f2414a4eac38d09091a0628a88ed01da0eec42089d51742202c3e688d52c3e1a024eacc6b17c231b46078775a55a21443ba91548d031a0460849b7a3321a44261846525d253c40a28b7b0b061aba28ac4510a29240e85f962f227523de03a92088ee307840f182ac8a2b03b43b885148e1f1a4428687210d7a1c3a3b8c3f5227e167c8cc920507261d7639a88528eb71d6c0ab8bb922162fca3add0cb226237d4610451581da0fd442085150b3e142426188530316066c97486770db613ec5d08801219643a40d5871182ae2ee46418bf28db7306c63c8ca117d91ad635092e88a2b03dc1b19027088a01b428a844507ea03b40738c6b18ca113c5b48c4f28de1f1c5be88308a2b130c284817d2612531428a911502c22c922cfc0e718dd157e16189c118ed14561c991151e45144e359891487ef01b4971434f8a2648aa076c15901da0fdc1a781cf0e4e11b4aa4434f87ee0d3c28a8da70972056407683f70a0211b40e781650e2239041a18c5716ee393435482dd1c8a087471e451589720564280893f16462c746708adc88e316fc1bb926b00d911861268da287f313a40e543f781da0d3c2cf916708c21ad42af86db08da05943ae85eb0972056428091c30eb61dc428a847107ee0fe47238d950ef704cc0ea477198062e7c5a5475d82b21c9c19e8e868abf11b40b2875d067a157c36dc67715c61b6a2afc2390eba17a428683f502fa056439386d10c6214048bc91c309d613bc3bd877121ba23dc48183790abe114421181d504e209ac0698e47038638e471e91fb0bb2345441082170f0e4d323bdd1c32262300c22881d513aa02140388d148ebb0564720845103a91d6e6038c4d23822d9235acc1b03261b6c33b91c31859167e1a791670b3e11b40b281590eb6118419f86b518311d6e2368165067e0564359891508c22ecc35ac34906ba39f22cfc6b518b612d49768ce11002167c5dc46b598f22fb460d84b9166d118680f8801219631721b2c0d1244506d62c3904881db1d6c084836501da0d3c28081d50eba1ad456481b513f2118435d83492bae1dea3aec46d02ca26dc8b3835d10a6062c3ae834902b2390a4dbcc77183e2f940b692788ef71404574902115b106d658c8c17288e2fa40c681b50ef51d6e1b2834f01da1d6c56489b70a02214c0c5875d06924bc480f8be902b212e48ad849f29c92b26236816522ce073c28081592b2a39347208b1906761bbc80f8ac91c8e200440590cb0f9a54840d349b793f22cbc4db49f9982e4984574475da4ce305a3adc9f918ee307c93088411641119e058815d1a110d962338365069e2dfc28090fb02b211b40b2810903aa0b341a88e4318d20d2c3ad8aba88cf0d94233901f1002168423681650212075416680ed0a0205644818e3d06f20d740be8853279e563c26a92d3298a13b4171806d08b2489406992c888cf03b41b2846d02ca04240ea835d02fa214c9e7958f09aa4b4ca6284ed01c201b491282cd021205647268e3d1c821d6c3ae82e30dde09ac2338b64a04305748984f4385924482365c7c528dd0d961b286cb16ff26dc80f92611002202c86587cd16fe3246a378ab0936f05641a78501136e56548d38ae6936f2c74af28c1a8d970d9428081590d96214c0c581ab21961f14400946f203e26da365c159069e140407b835d10a6062c0d5876d21961edc86a87c51002407ca378b6f16960d2435d83690e1a0c5415c86ca86cb03b42368c9106ca07540b281591c7a390419d82e286cb21041b24eb1a1ea51ba71dc34b22450d960e78e3b08da05641b281651c7a390472686ef1c8e050c14586a91c9138ee19d82db1d99) (ReplayFast.packedGroup 6 0x8d20c3d567039e12742ee8171097a13ec0c6954323a2200440180e121962ab416f81ad030e02946ba45dd8bba0d2c8c78beb2aae52cc47684bf089a314a2eec18d17da31e45b781570a0e2e5c03a845318a91276ab381cf0bba13ec365871115b612f45d0815725022ddc3ff8801093a01a43f490cb089606ac0d382df0ebe2c32388c4c31742202c3e6836d05722e8440090e91226172435984fb0dae19dc40587cd21961ffc3f484bd06da1c440ab9281104e2ddc0d3849d099e01a405294c30896114c57e8075156d1c46595834509f62e8440090cb0e2223144618aaf27aa0aec560822b11be053c592848509b641e419c827d05de033497187e491bf2e8440090cb0ffe1fa425e84fb16ee06ac0d389c100d2133c052849d0896530c56946cb89f62b7455f84bd02ae2ddc03a8453160117760e7956715ae236c58d8b1d1576237c0ab8bd9068a0d2457382df136e3bc4726834304561b2c34586930d4a55648d182090bb91b2e65d84c30d5e16942d394370d9651ea4dbc9b708a62bfa4dbcad702ae2f641a48ae7068a141c55d807517062e5c0c082bb099e1d9456387e904564f6c07080fb23b62c223afc4cf29e91b2e23290ab2219189627d8b3687d707d40e783eb0e521894365875f121346440b8928117e51d7eaed817117424a044058bf10f9a51bc5a246cb8ebe13ec25e8ba10ffe200440587e921961f343658ad902ae4a044138b77034e0db424e84cf00d2029415c813f298603ec58546cb9742202c3e6880121d2432c3ff90d50fd212f427d946f155e055c940882716ee46040d3836d093a127c26780690db2029415c8635027e530c78491ed08722c3a312c1cf0c4a05c43658c79069652d2365c7290d96463c63b46cb831a520ca4089bf104e0d2c86587c528de2dba312c729039e3bc41a18b1905b62aec1648eda87d707d42cf80ed0d960fac3128909124705c48c59281068e2eda484c1f50b3e03b436583eb0c4a2424490c17123164a04a3549098b3e03b40fa86cb07d61894483c0fd098612f40b88ba123164a044008345068e242448390cb0fc643a438f911511a22c8c5d746258c4a24848ca8bee924305c45d0928110161f34a378b428c4b26dc1c6c0fd098605c45d0918b25021ffc4008345124624843f490cb0e3e435c301911511a218b40a7868517ae2f7c242862519620e345e849b7898612f40b88ba123164a04400880b068a432c3f190e90f9a47cc86b8b2328de053c59e86a122790fae36583eb0ebf2c7c5d0880b0f9a51bc55e43eb87d61d7c574961f15b11d7e4db867709f62e8491788010ebe2b324dbc0fd0a3613ec2618465097a2e8440090cb0fc643a43888ac9136e1424791840709e126de570961f15a1234607e94550c5a01b4261850929de23421f5c4fb039e0fac56c8157250212f45d08b77093a1ffc400880b00d21fa486587cd28ce209c0d3836d099e029415c94c3288a2c2a1f5d0bd0d42519c316806d1eae0d5407e851b0d0a0faa4b8c2c90c791b2e0e786cb12e225cc8638c1892e725cc8638c1692e70cfc0c694731766209c86587c528de2d2a4b8c6cb12e231d44b38beb02ae25d40c69467222a1a145b688d128de23b48cb49718d960634a338603136e2fa44b889731b3a209c24584bf0eda319c62887e9222a44ec5c38c5e936f42f4350868528ce180c283818d098618b403688d111aa26dc164836d13f21f124dbc18d16822d9c4138d9d07ca1db42458ac291ab2f5446a916f104d2356a378b6491a303f41c8913d29e2524a365cad716322c6c28388d115ce455486586cb1575234646f88db28ce445434294670c062c6c46d86b515760e44a3782c9160a1f242e592ee8db71a2c34986b487d713ec26184bd1742200440590cb0fc643a43e68711159251bca8883eb15691ad63cc94668b3f07d4076859f0d6a234436d8ae52c3e2b52468c6b5039e43443ad87e7a32246545f3475b82ca13ec56a84bd1742055c4058e4d16ee1f34354836d1572087472246b598da2c448c78c6f21a21c9462c459f81da07d435a859e8db705c48c59281068e2ec235ac6b509f6405c400880b21961f3486b815711a91ad60738b1516262b542e584bd1742055ca8b94bf1001167e07681f50a2331b46358b11031a2f8441390cb0f8a51bc5b444d38d220e4426944d588ca2dd2119c2b906d907d611980ed03ea300c26a875d173e075428884c30a161a44974835d25a514466078be102ca0d240ab835d1c85135660181f5046603b428884c303aa520c1ae92d309aa1ad2288c9930a22039c57193568a230754607834906ba523a1ffc2cd16d507d611980ed180607d43ae83fe89a726dc5ee43ff932644fc2cf8c6f182a064c9ab41f58466300c3f388d10db627640ea8bb903ea587c5f941f59772064c1ff8b7f0a120cfc65384c30a3a1adc27d851117421d6c3ff88010cee134c865871103e92ee627d8bb9182312f45d08157101634245bb87cd2ba527664ec961f139d1b6e60187e711a231e428384c30db5234611988d0980f0d043cc48d18a3a05f41b088d1298a301a605c61f2775301e261836103aa57a48bf92d3222a4ba23f3cc03046603b44c987e70b3e31bc6398c15016646e4a9147e781da08cc4c98c071256039c05984fb20322004865927d035a304c3f38c10980f03b41198993180e)))) (q (q (ReplayFast.packedGroup 6 0x125600381d50f6a2fec0c9850b13be14744a2815700e22e5c2828c2f0986134c39386a909aa2d6462085951a59122624489b300ea276a244c07100de2d42231d50917ed069e3488164830b02944694173800e2bd40c2800702e630bc5e18c43188a1acc48a8c3b02ae141c0be9407186a069c4ef884117f6064c889876d069e1254244915e834f001c6218507021202cc0ea81a70f6a1db45fd833f0326329c1a74185800e05cc6178bc3030a277c0038c271886311435989151876130c232849f17f61ed41a980f9024a118a24fc0071886055c28381932c422d62231c17d0a3a001c61a883f10822fec669860306ba118a0b9c0071786310c62286b3122a30ec0b9849f089e277a24fc0070212075448187b517f505ce003849f1786310c0c289df000e309c3b28c41188a11140038c27097e055c61a860b02e51d961d184451869127e2268007030a11444ef4185800e309c5e18157021201c40ea87650f6a0cfa0b9c7e5093e05cc0c247659a5247e472041738eca1d9c3f490cb02e610b23f2c6b322921c242678b8510b11f3e25c87f08f7b18bc21c82ac8f6755bc6b8475f8586467a3adc20b1e791d060bb819b21051cde1a8833b0456537c81d82f120461ef44dd472b9aae042c71646118afe080ca6b86108e230fec7fc470f8f360892365c3e905fa47ba362c3470ff11a562bf86128d0315446df45ef8a1a17ba33dc2432b6518966da824b1271187e094892883230dd40c8461b805a32aa30bc3fb19b1177608d872a8bb70d74667459f84d24c1226fc55711f908a60248228813b137c04e455f8c36185c30f806d0a9914463b890848a1f00dc99744cd92b61d0224ec57b199511c6283884887e7343c95d810f19fd08d62df950f04690fae1b180ec871b1a1435a433386ba3f8a17ec519247507d682292f504f9064629b854908e105ce267882682df0dd41bb836e81db1b1438c40a7aaf2526a035c6912332142c39386c31bce1be2003c00700d61c9c05384c30a161a448cc92050bb645dc1b9804d093a470c91a9032814f001c03581f501da05bc05387e701ce13ec8b891a9068a01b4aab891882df05cc053cbe1162246dc637834b031a055caab902f0a0a12fc1dd844d189d01ae00381f501da05bc03580a6830f0f0c66f406ba332053c0e7806b02e22702035d19929e248141b9804d1ace413439a86910a16130c97584fb030e053c0358b210d0212f45d08ae916ee20044058bd90d8601a486587cd068a0ce40d3836d061a0a1414d80a5022204fc4d6406ba33253c49028373009a359c82687350d22142c26192eb030e053c0c882fd00d61a045d0880b0f9a324217ed199240a013434886c306a20ce4199955f06760c3419c828527e607767658ed905ee3a720c8cba110161f34a378aae814f05bc0c8818d030e07740538c7683bb4664902804d0e6a1a4428584c325d606440c6818705fa0774a23819685fb06348cc814f05fa029c0c69199029e2e9c0b8855f23422de425f8c632a6e315217ecbed16e60b0c71d41dd86764a1a0c3d19929e2061a0c8d1991632236c0c38b1d240a1a44261814f15ae236c02683730a16073c6b392eb0e6a41345ec834506920c3457386c30672537c55d9079050a2b1c9f99306830f4664902804d06e61a4428584c308ca146c8b98b890d7a1c84a9d870f0d2a484c2f092432236516c1f9416f830e05bc8dd87e6830f05bc27d8b13202e202c3e6946f157105ce0e7875a82df2c440c691bb18de029e1a5819680d713ec3e78aec800f07d40c3806b014e0e34003817312120e34aed819102de2d120b9c1f5030e01ac00380a702e6064627d8c1082e72abc0b7c2c721fe2e82003c0a7071a0fac05389a110d621a44d784fb097a2e84b0f922f2502055c400880b0cf605cc0b78b7721961ecc3e68827034e0db44ce81910052085c00382fd0e6e07721c6c1d10e4a4344a4140a7814e559c1c684cd17d631e41a5955702ae132428a44cd8a0e06348c78bed06222dba1c6c9f7231e27d2053c9ab15ae055c6068aba80d707d40c380ed014e0e3403589092bb60fac5da919517e10fae8ca859e80d713ec287838d0bba01ac27d8bb518222b62035c1d10e523bc41a18239098626b44d0862510d621a427d8ba102ae200440190cb155a01ac4ce438d899a06341f585110d9613ec49190fb07191b2e8ca89cc8a231444365890712411b2e5da838c8a231c440c680fd0d961444a2a4711a8ce0e34288c4c30c4a4654316806d138e21c488a88d0899b13ec2ee84cd0a1f2c7c87d89ae899b133427d90fb15b248bc497867711a22c1a266c4c3135a18944d389a109f648bc33b88d0814f07d40c381d101da13343949483014e5204287947118f1143e287818d231e1f9463b450fa8e227da266c0fd01da07d40c38511099a259c4ba94550c5a4454adb44cd81da07d40c380a70e2214440e8818d12e6519c30184cd17d2319c2878826899b141c266875e8fcb58c4413475fa17a1a8446888d48e2303b40fa8187014e27cc4fa89c9031a209c86587c50ee60db2053c51116322b5c4d58b1b0a0e133458282cd11b223740ab836d014e1f1457f92fb1be91b2e59989d687d70fac4c945dd962a13ec4c980e7099a2c4a2cfc9cf2bb627321f5d35701cd061e0fa859f030e0faa24ec4c30d26169435742358b7e) (ReplayFast.packedGroup 6 0x47ac12684ff05ce1e0a199c57b0aa20edc39d954a840b023404587f4823b15bc90640ab823a3bc2054c929015202ac1028fb70442114c550422194460b245374205840a02a409b8ef0840b02ac0548453122a38046b88029151202a408483331542088410240ab9c0202a4055813b1f6e236448d8a38840b28e42e791b11e1a3bfc7fc40ab94fa38040558921147208147db8f0d049641ac4358ff8840b29f451186651fe647ac8359588815735c453e8e01151202a4199830f1542115421289531472174405585cf1ff2259c2fd85ab040a16ec8d84205821204a471a8053277e08147c649679a86159442449539ae200a4084822092432484700493982563bc246cc9150152042446c492f8bf616ec8ab49298152248e0998ef0924335c401480a902120884199491581521f9e09e8ef081530ccc4ca89210fce380405492fd1c6a004c2238a9301c6223c50540a98fce38040548fb7132a35c40878e350126035c0238f3d042e288a3f3c0a91f6e26543f38333014a044408689151ae124864ca80a91f6e2a841668a6e923746c4786824b0082551c7fc4919816a2a2a46cc333045602941108279006a236248ace3500b208ac4e58278844308e4187822b1f1a0234110906d0175244e0528ff905060fec46240a981521f9a3fac7f51c69106679e824d083102a616e80a887730fec113c3d11fd502be13491ea81530ccc1878cf3151226543f38459047211741d98a2307720f441ee83db1fd63fcc2aa891304ae09bc1348f8d1c023cf405480af041e3da41488ffb0b62089c3cd878720be52641c1846d22860c140b2958a92272a845118a891ff21d741fd86330df638047fd94430522477c79e43b9944635c41dc826f04d2380479e810b041a38d4484c28f1ed10ee65118a8906663fe43ae86fb272e142c1dc89091c02099c35291ea92133fe405283fb12360a021dcc25104aa47ac70083cf0771241e1478ffb06523da2481c98300e2286a47ec20f1fe523b618584b091bf41e47f548dd807a236ead380d691b34d247f548d5854638d2469c08b021602ea468cf690d4a0c0c94848c5a0d63faa461c1d91ae121c67fd8f690b5a254a41fc4b929cd1dce01590c322c2461a1ffc77307fe31041658b588ee727cc3b989de8667297c41f871314de4474199486b8cae2122434c03d28312166a7e8a74909708e41714849ab123fca388cfeb0e22380241fcaa1107e3bc4537813d28523eda41fca5f0e26116453783fd06672a941a483328ff3084c10582111fe61ecc79e47f785223da23f8d0bb09e10d36a678a55069a29d23f3ca391512265406d80b51c0110a62148c428ba317f42e88ff88fcb140c29747778fca1ddcb0e8c488fcb2bdc590834915d11dde1a5834d17f91db61a6834b17fd1d9e2e692468ba3174463a8b3f18c11d76551946d15111cde8369370885310a461747098c721544b0745d18ba22e8c2e58b9a8a87092c71e45019b0e36942378dac897f14d42a185f8881b050c72340b7816e1d720b9c1311de102de0b9849f0e6e1d74384849f02e608e425f80b702ca359c232850b0a02481434887270986416402692eb0e6a339c2068239206e1c042e18f188ecb058439a94268a0f050c775450182ca142c2328d670472481434887270986416402692eb0e6a339c2808507081b1b7c2b7840c8a0f08e481b87010b863f82280c13119e102de0b9849f0e12055c00380b71cd21c9c62082bf16b102de0038173093e1c240ab84bf233208e461d80b7260a141c72840b78212055c05b81311c8102de11c95450a0247dc05b80b920b2120c9e582851cfe3a0468c8e5b076e477402a8215268512fe0ab849f097e05ca246cecd1b46091c75044619dd61184750440d881a1232384c7090ebb001c5e1470982e6127c3848737800e055c743823916b207a4a668f3c8e13001c3848bc28ba317342e88c5e8e13001c0b98c4518861acc0ab8709179a30ba384c173093e055c3948451097d141e0f48b58897f08e400389df03aa02c472084bf1b4514067288e83049a363a24fc007093e2f0a269c2111e2912fe6b391e8893f055c0b98239000e0cf48b38af5031a127c61d84b9180a27c224fc17304720cf41a1800722ce073c36184c323321a44285806b20564ba49758c41028a051c1a88b5906720c340f482bf050a3a7224bcf391bfa09047c4448d8b6e17ea0b9c1730623001c079417382e606cc003849f039e2f0c0ab8311188612fc61d8165092e123472044bf82e6127c0038bc30622310c0ab81b3039e142c26192050d224bac83c8cf1097e123619d9446862305c40c680070a0e1acc4df8827288e1db482890d523aa03845ac831122be277c24682db29a21c2225fc171031a212c6cd84c9235d12de16d83512992082439b449f800e311224ad1991781117e6b881111c010d3e30592bc82e7001c5e1800701e605cc0ab8af5188a12543ae8c3b093e30bc4d48bfb069e30d422f8449184d117e2808157096e1fdc3bb9154869f1aec0c9850108be0d3c668449f800e2d6424f8bfb032612fc2278c26897f001c61d85012c41127ea7c86a10f7d1256003817302ae03cc4ef81d5092a059461d8e410a020cec5fd819306222d6224ac17303aa001c4ef8c4515ea05f43da8bfb03261aec24a8c2723324814a9b94071ace01346178c7f1869)) (q (ReplayFast.packedGroup 6 0x276440987fb0af618cc2d688d908b2109430948d985fe0b740494333812602247008ff906661172462cd71012602247008ff90cca11741e78feb07f6263c0378a1c8b7b022470080931ff216f419987f58fce11722dec093011238047fc83b31382254c7f54093812616f446c8d708c1b192c43545bd812604240448e011ff23edc12585bd0c1a0ecc4b98feb079e3fcc10e865385ce273471a460d811238047fc87f5118916f670080291ff23edc1258f3d042e27b422bc7890ea6234c71a82e7824e3bc2049c0931ae23edc0448e011ff20b9c14193491fd6205c48d845c85cf024c6b880891c023fe47db824b130a28cc08683fb077238d47f5845d08ae4cb497c4093811238047fc8fb7049600a4088898f130a0fec489827f1fd60ecc1e78ff30c72154410e91cf132e3da414e86688113022409a80891ff2237406d82671e7a09547c682391ae227c427f878320ca275c06d823904ce3cf427f878320ca41ec12a8f8d0c3e3fecacc89088113022449c809281af15642e94093811200f47db8ff901b6035c04b827b05ce0802044cfb71ff235c42de932b008e3e3449180d70112024c71a810f00a623ec3cf875901d206cc3b745bd924635c47fc8fb71e7a092410b84ff0f161ff43c48749005a036c13d809701ae01243068ffb0ca63fcc31c958912be25dc2de46538c96352c22e8e35076625da306cd710492085c27f87850f4e1e0c83d86350ca500062ab857d12be204c40a907b0f0a080c000901281b33cf47db803d0b9202940978ac11fe60864482940f01b23e348ab808915863fec323921308ba17f46a183b30c1924160978ac11fe608642e480a50472098c7c68ac31ff6191c95f845d1c6a0ecc1e8808f0c1b3fac94989050c1a1e0c27a901f20ca200411287e30b66100a561cac11fe6155c10c8ac307660f449b78feb102a1e149494ac395823fcc31b821908ae58342128feb2052522c9494ac18cae4d5255fc64724252ad6017855512ee4b149b74aaf9e7a155c6b880531f6e085c0168feb2b1225dc9d087430e96455c83d87fd12fa4dbc4fbcf69053a3fea4facf3d1f6e159432b82290bf6484c7f585bb1ff6158c7c6915727124d3a4e5c557042e00b43c4878b0e921ff44bb936f1c6a26b47fd492f9e7a155c6b88fb7042e00b422e86471ff604747f5958926de204c40a881920f61e143a481eb12ee455c4fb8e3487cf3cf47db85650cae0f9c11c892e87cf08a47f585630cae11741d98217005a1724052934d120a18343c1878909ea407c83d90650e9220044bb87e31c6a100c4d683e71ff64dc4a5789f51f1921c633283dd08310b9e01e8cf319ea04bca348f8d05ce3fcc1098f6900ba1a5623a808107920f6c25842e78b5e04bc1ee89f908ba115c880805d0c62192c2128e351ed23fec47d96190d2908067db803d1ff204bc9a48feb0ab651a47c6962710e20ecc1ee82e71fe638d431c82011ed2245602e89ca90e304bc7fc845d08ae109448a8e3528fa18c44fc864b00ba21c24fcc03d025e4e42173cff91fe615447db8639008e024c08f80d904b63e342d789f91ed20aa47fd866926de15ec22c8813084a0b9a4fcc57d0b361ff4acd49f7a95e27d614d8f688ca752bc7b48653021e0b4a4f9c20d050a3da24f8cf3d1ae233cc67a91eb041a19947b4845908ba1ab41858ba893b318cc9b649d78a4e38d24e7c2911ff5273601488d328b225da4e4cf3d1c0235c4014856f07660bac48383cf0aae3fca175cf3d1ae208e412082eb1f1a3fec2dd8289277e42d471a86311fe647ac2ab857b2ad24b142cd49c19ae200a41d98f3d049a27047db8111042e13fc3c48753138f1d2405d800500ed270679e824d1ae200a41d983cf1fe647ac30d87890ea6234c71a861f1ff618cc970481787660ee42ad8617049625cc3ec89a1021a208c0468e35102e3e324dfc57104d24e924dbc6170fb2208c2ad89a10d02022c7fd861f1c6923567fd88d51f1926be26f82190f121e2c3a987fd21264dbc71a8ffb024626b632392be935726ac1078908935716c485281ea934f187c1488e351ed2083cae3878303d5268601a92a50701205e1ee82a31fe61a047fd4747843a205c3a3936f00ee25dc7fd80550b7b16f471a4975870214ac99f93291f1925ce01a824b07f6185c83080c492cf38047db8111006a3cf4786821703d64e843c4800526f5241e10289071fe6186c3c1878920ca1d4c4698e350c3e0a247fd93711f19241e32f820519e633d42b293bf1f1a241c05d87510f0e4d341068f6906162cc2483c1090216116471a8439120d254e79e8d71006a0fec30b824d0c1a1f6c10687551ed2234c494c28f1c692486091808091a33cf42b1803503d6137c0f7820b11a23fca48dcff90ab63edc125803508ae245471a90930eaa1cf45b086231ff5245602091fa91b304e4778486b8b02434a0d8ce0100523edc0888f3d1e1a085c2b181b101891fd601481110496156c1fd80c50ea21d343aa905f0eae1cf48ee8b611fe63fec3258455084a10e471a8053011603aa39dc21d02224d1c7c68029076e15549b791cf10323da43a495690ca70a6c71a45d1852e38d220cc13b08b90cce3188d710cca194c7f98ffb0666109422b810905c204a471a808b0ba23fac83584188ba315441fd92a2866716b47f9857b1ae20ccc7f5906b1e7a) (q (ReplayFast.packedGroup 6 0x3fec14e8f8c8b2f00cc7db82490aba02241fa820b0c121e0c3c4878b20ca1d4c39e93cd0b2d184e04983dd1e7a00cc7db82490aba02241fa805d060e0c0c7f18fd12632562c0f787830f121e2c83287530e7a41d42cbd0932b4a2352199cff91f6e3cf4124855d012602241fa84151fd600ec1508ff30c720864304878b0e7a1ff44b542a19e7a00ec7fc8fb70492157406c8f69041618243c1878b20f6419439e95a51ff60a847c69385000a4d8a150c2a326ce38d206cc05d13f1024e7db8d710126036415083328ac300a4045956928b202f223fc23909050a8611c857103be02241fa841308363fac7008f87005e04442dd847f1ff6191c1518e3500a6022c05e87510e9a417c3ab91dd1fe6160407584250542274a23fc089083638042098feb0c26120c7f9433381b2024c6b883331f6d106615389d2866702241fa841308363fac700802f022203143a8874d0e66417c83291dd1fe610647b48055042252bc7fd83331f1a4cfc29682028833106c70084131fd60fd42c28b99076625d206cc0931ae23edc7fc80d91c02092c014808907ea044406287550e7a1d343a8873320ca4f347c683f5049606c47fd8333854638d4029829d1ed207f610881fc836356942ad85591fd63ff4027940a81b33fe40498fb701b208e4b138d7101120fd420a8feb03623fec14e8f69123e4eb47f941b19fd6156c6b8808907ea4eb47f9821d01bf56248ee950d13b103667fc80931ae23edc04483f5082a3fac2ad80d9275a3fcc31c821d2b1225ec8ee40d9811210547f5855b012635c47db83f504b63e342d780d91fe618e43b591dc81b3480c049cd7101120fd4049841b036202a62098fea812702241fa8fb71ff23cf42ae82491ae200b410b86090f161cf4ad28ffb0f06419483d80a91c6a014c47d80931f1902a679e8fb7049235c410b802d0c121e0c83d82a914263da2049c29d03fa3da2044c089012603644df8f3d0112024c06c83331c020ae4054865f0276106422c83c90ac217f406f8997131e26141208f8d05124efc2b6847f1326407c402883327ca180c37e40df81b2022432f8f3d0ac217f4049841907a23fac1998e0101be090405a8f8d277e15b423f8ffd07763bc42378e87007e471448040df8ac2024c05480d90112197c20c83d11fd60f244388ff3027611641998e01040a0ae42e48a3b1466037c301863d162e20da06fc5fd1ff6165c21f958309b213ac06f85fa8b2f0a244d58f8c8ac3024c05480d90112197c20c83d11fd60dc44388ff30aae04ec22c842507660ccc700803303ae081411c82571f1a269c7fd857b0b6226ac71a90af0f361e843c3905f101e1f04a4c83830c2a19f480f86b90d3220ac3ff82f50cd90cce1378ef881b3024c04480d90ae201040fb80d90666024c044804104ba54ca199c33301b10bae3a8878711a1036679e8fb70126022405480d91c023c3401982eb07660f747f98557135d0bae79e80a90126022406c8e0100663c347db960d1fd623443c48753212638d40918aea8127022404982eb04d241643f380930112197c175826909064852175cd711e7a00b4049808907ce38042b083b313923fac2b1890704820bac7c6856d0aca0a247f991eb1c6a55a43a2874b0f0a1ff4ace92910b3a0c0c2be8f688ac3024c044865f0fe90f9e09a826f01b5024e6b88fb707ce38040888029012602242b083b30b2e3fcc10e873b08a63bfc8d886528e7735c47db809307ce380401481110ac2165c7f9821d1305165e1d98e01011215c40ef85c90152163c32b83cf1dfe3fac7c691b1011a02ec3a8874d20be419499f93710b5614ac7fd83830b02407c40288330c76265c22489d306be18ba2b0cd711f6e0f9c700811100520224049857120d63fac2b08ff32b1215543a387510b2e2afc7fd86138c6e1cea2cbc23904ba02ec0468f8c8ac3380404486571dfe3e348d8808d01761d34832937121163fea1f3c09306674a3c04440939ae2024c1f3833288af1a947fe43e7876604247db8f3d042e00b404483e71c023c344b38feb079e3fcc2ab84df0e8e1e243a889c687cf3edc79e8217005a047c71a89770e861d143a5907b0f0a1ff41f38ff30aae186c4be936f13ee455a1f3cfb71e7a085c11489f51fd608e40f54333812635c47db8f3d005a02241998e011e1a0f9c7f9845709bd0f9e044809306663c347008d711f6e3cf410b802d0cae115c9a581eb0ac23fac7fe946505fe09e42dd86912b810cce0848d71023a047c71a8333155e3fca199c053023a3fac7db8f3d042e195c4fa84550472098c21281eb1f1a1e0c047939c812735c47db8f3d042e024c70081111305024e6b880890152036c11c809307663cf47db83e71fe6272c30d4093811202a46b883e7125e3fca044c093011238047fc8333027621c47f985510c263cf49a48feb07f602141d98617136e1f6411c824510324e947c68575050a1bec7b48a8d0afa1d9c2cb461381260ccc4388ff3011238047fc824d1b660ecc1dc83d1136e3faa199c0930fce0cca2dec3fb1fd60f3c83543338b7a02247008d711ff20ccc71a810b131e0fec46f43339ae2024c4628ff30666085448443338126187c7fd88c51fe63fe42a88333076616f40448e0113b220543e986171fd615dc02786130ff708e40fb461386660ecc7fc88c51fe61544049861f1ff6) (ReplayFast.packedGroup 6 0x3e3420d8e01006609042cb87510f0e404c0f585571fd63fcc1eb908a81bf3cf4054808907ea104c20d8feb1c02158c0b48f8d0482165c954934c817b174c83181408153024c04080a91ae202247fc80df1fe6054c70083f502760a5c1458e351f1a022c12293850f3e1d4c0a08035044e0212054c0df1fe602a47b480890102024c7fc81531c0200a41fa81ef1c6a022c08580bd0ea21ccc0ec41ef81020a5c049415382a63cf4023826720b5075e48f8fea82a70a447b4820f05223da42be828b1f1a090c2d789e70ba1037e7fc8093010202240548f6901be38040eb81530102024c1458f8d048a023404483f50052115a0ebc0890102024c0548f6901be38047fc83f51e7a09340b495b11f1905a6040828b0125054e3048d708283023412280c281bf16043268ff907ea238c79e828b1f1a16bc1218141041a35c414b8e3500ae023c40d879b01be00ec0a9414191c63cf41458f8d0486160432682971c6a571c3c184ff03d635c406fcfeb07ae10aa054c09305220202049c08101120fd406f8093137e35c40a08ff302d23da448f80a882d305047f9808101be024c4df8d7104d202241fa928f20b238047f59589040a15549a8810b1251050604080df012609a4241409381be02040448f3d02d2024c71a828903dd024e79e81ff1fe6024c7b4820f0aae075c06f8ffb010202241fa805726d21e3c3e9841b1c020814019826f26fe104c7f583710c4e050439740939e7a05a406f8089012607ba137cff301120fd46b891eb02161584209958883ff05a479e80df011207bc044808101be3cf40ff816904de3da47fd83f5051238d41e98e01040a00cc30980bd0ea21ccc9b4820d0a59184e085852da73635c21e9c0890836037a137c28503df3e34120841b1c0105a679e826f1fe607bc7c680df07a635c47fd85b103fe020404483f502d200f476343d381120fd430d87890ea61f642cb91dd1fd6107c700426f9e7a07fc06f8ffb010202241fa865903de3e342d882ff04de3da41068d7107a605a6700820502d10f4e09682e284df037c2b280810cb23fec04483f5051e450471a83b3215e1e6c3cf905f0ea6165c700841f1fd600ec2b1838083df020406f8f3d01120fd41448e3504de0a147b4805707a63804102803301861d440548153a0be1e1c0eb83710ac6189c39881ef028311b40a08153212a3a1a137cf3d03fe02046b889f305fd07fe06f8ffb010202241fa823904de095c7008f8d040a16c40b4d55b0b2d037e0408ff903fe08e406f81691f1a090c9e58f3c82d308e49e58ff91e7a09341e98e0081bf07fc11c8ffb1ff205a406f8f8d03ef09149898e0081bf35c47fc808101120fd41428f6909063fcc2a8821501be105470080290c2638d4085808b03ed05a66b881ff1ff63fe404483f51e7a15741268e010a5a3da410681691fe6105406f416983fe02047fc824d1c0208e40b4461385120202296cff903fe3cf412180931f19037e6b880df1fd507fe7fd8ff9010202241fa81ff1fe61a0440e882120ca417c29686131ae218547c690af26e238d40468e0104ce177230ad61704a215d42bb8ffd1fd61074a668e868c2714b47fd808907ea1a0441187531042417c40e907b23ba3fac30981d91ed1184e040808907ea0a1482c8f8d04ce38040468029018514b67fd808907ea1a0440e906520f6020479e852d1f1a42bc71a828f1ed2083cacc45978066425a296c08907ea1a0441087871e7a186c6b8881d20f602040498f69041e27b49b48e011c6a09542ee41ff9ff207fc3d9808111c6380404483f5005214b412884828a5b56ac7c64457a50a030a0ffc0811ff207fc6b8813b05d70f7404241ff9e7a15747fd8081005a0bac70081ff1ed20a3c0498e351f1a4e3c46942eb8aba3fec04080890a5a3e34175802d0aba0fd41478e35215e1e6c3d0878720be1cf40f788ff082a3fac313868308ad14b62ae809305d73da40ffc20d2145024e142808183fe024c17580410ae21fec04041f7a6d2518c05e408183fe0bac2b880930112106c70084131fd600d47db83f50b2e3fec32385b50c123fcc2aa81f71f1a023406189a10ea21d341d9873320ca089429680811ed2084c3b140818082077c02e858901020a9c22289d283ef024c17581ff0ae201040fb459783fe0bac2b880930082022420d8e0108263fac01a83f506663e340fbc25d03ed0cce046873701850bae0ff8089083638042098feb1f6e3c3417585971ff607fc044841b1e1a38042098feb006a3edc1fa9093018638d404683328b2f07fc044841b1e1a3cf470084131fd600d47db83f511a21e0c3c4907b0ea6424c0618e35000a02347c6829b1ed2082c9af433385463e320ffcff90c263fcc2a88fb70c720ccc049808907ea183c700824b0c2a07fc7fd88f31ed2084c2be85971f1a0a8c71a8653821a41c20ffcff90112024c19986130c1e380430a8fb704963fcc1fa8681103a208c83d87530ca63da410981fe8ca7010404483f500ba18340408e350212022c060461581263edc40b82268c1f3fe47f9860f0c2916fe2ba85be8c2b04bc2a88fb70c720fd448a8f69042615f42cb8f8d04b60bfa307c2390c1e589a309c3332ade024a306c059124118261ee860c8b2f16bc93f959a86673fe47db8f3d01120fd41998e010b2e3da43098ff30c72086482b85ad0b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a3c9098f3d0ade00b4ac48076811f35c47db8f69042238d4000808f0a52422a16bcef108360744167c10508b1023e7db8e351ff600042b28d71021e014c01d800719ea33cc7b493690afe1e4c83d82030e921d643d282390b7a0b5c04785bb227217ec286841b0812380415a808b068a0c9c07580e9231642c430586bd1889023e0008f8d09b6023c20d85d082e73cf47db810f0076001c7c691571c2e0b3c29581728bb3042c1f38e008bab05c425e91d08ba7022c8ce90808ba303ac212845487cf106c1f342039076080a2dfc2391ae23804786956920b25622294c3b3021e084401d800700020f3c2de8feb0e861d143a4802f20f61f4c3d59365059e14a411c838107ea44da2dec3b3079e25dc0178fea89b700ec0038f8d1f0e136a2ccc00714fd036e81180da8ac338a41208e208a4f149c68344198b120784316841887730ee4456455d96f619d481145279aa2090469c4483808207e21e1c4c30d161aba1dcc00712850e0e0bb959085b33304671824719150a6602085608453363c6fb846f1bfd036e99185df01b5089e79a8df904823e120d8d5fb1b45035e01f82268003000406b8229053a0b6412d8e01047200ec0038ff9050a3edc7fd863503622d6c14d8299045638d408682d50f521e9c82f880d07063fcc10e86811ae20fd41dc891287073f8c67a8cf30b0a15ac2d4871d07661ddc30b817d07863faa16cc03b000e3fe41428fb71ff618d40d88b5b01e6120c1258ff31c020874995860f1ae106c67fc82851f6e3fec31a803b000e19a414d84831c6a03cc12d8e01021a0b543d3880d03620fd42de42298706035c0008f3d1ff23edc124829d0076001c07982831ff23edc124855d0076001c7fd86350a4e2d6c334829b0452036471a8feb1ae2043c16c45279f6e085c10c8d7101b23fca1c1c0d7050a00020fbc24d1c01035e01d8ff900023e3406b86310b3207dc7db86390c6a3fcc7fd860910d60aa46b883b3079e38d40298feb011e23ec087855b005e1e6c3cf905f0eb2185c1c1910f01d107de2cc80d71f1a3fe400089cf0c6216bc3198ff30b0a0a3c47190d31c6a38041d983cf011e09147f582250f2e185a0b9c7a90f0e4d3a06bc0d70076001cb1380f304fe3edc7c68ff915d6042416a87a520ca23ec08f8e3481af16647fc8f8d0b5e00ec0038001051e38d40fb81731c02091439680f30a4e3fac16d87a1009e278439e940b0166035c7fe417384ce05ca0fbcf8d0076001c7fc82dd03ee03ca2ccc03b000e3e347fc8f3d048603cc13d8ff9048600ec00380f305b62baa06fc0df1e42355c10d8fae83df07bc6944597839e3baa2b0d3532bb114b635386fa84df175429585d883ff07fc13744ff8b5a184226dd5c70f5d127604b825b24dd11d60388d28818b031476642d18d7a4b2a150c3b308b9080609e8eea83df368c0858e188027265c00389e0800311d47fc8f691f6e004c7f98639042607bc000804105420bfc1008e0104fe194c71a82a30c1a3fec1d983b9093908067db8ff3042607bc1008000854311d47b480131fe607bc7db82131ff2000412582011c0100067db82131ff218e401d80071e7a092417f828300020b441d987a922021ccc4be8e3483df3edc6b8821300aa1c247fc401388ea3da426d8fb71ff200ec3fc81ef1ae2004c15086350c123fea150c00716b5004e0f78d711ff23edc24187f905fe0a0c1ee812f0452004c7f583f5054107be26d803b1f6e1fe47fc8483000e13fc0f78ffb10d60ecc1e78feb0a5a380408882052682185a296c00709061fe40f78ffb10d60f3c7f5802f0ab60ecc02a82ff04b63e342d7852d1c6a10e408f845907ea0e049b087d08a5b043c70b44ff9ff23edc241803b0ff20bfc0038f3d04f613fc3c1878520f61e9ca578ffb05464dd471a41ef8c6a07ba26dcfb71ff218c426d8ff30cd215f42a8821305ca166471a881320f64194461852d054608047c693cd1c01136e7db8ff90076001c3fc85611ae2192c26d45618ff2120c31881ef0c963fea100c60f040114b67db82131ff200ec0038f3d04920bfc13d82a31c6a41cc4be44db9ff23edc24182ff0c6200ec0038ffb07ba3bcc71a860d2202010414144838472092c1248e01275a3cf206ac23901a9081602a820488eb3bc409e8aea88af002403e442b8dfe0f7e26d920087af001c618417382e60b8a1e9cb5b000e28921cdcc41000e2a821b8c1d5038d0dbe2628084815315241bb8799015108362be85570b324b7c9a541018202083410782151a71083679a8d69041a3d8a137c72b1bc5075e0ef85be820f14f434b40c583ae3862060c047009e108a032c0c100060312030c10700c20192113d1c500f90816014807683ff07fc683810d1a2507fe08781111b0501860308106838307040e941efa0e652ba0ebc10f1a5105a61248fec82a7017401e812f0d29037e06f8d39043a3cd206fc219042e35a2054c37506dd024e1d9839a81130edc55a408182663baa01dc0a90112104c04483f50102024c054803b04d226fc6b884831fe60a440eb8f688077024c04080a90c9202241fa8cf319ea3cf406f81411ae20a447b4820f1fe61594ae2908b07660f7c1eb8feb096205a401d856307023e343ed875502a63804120859682a700f4096847482833cf410687f681bf3cf4054809301120fd406f8d7102d2) (ReplayFast.packedGroup 6 0x28e447789fd11e60754af448f391e60cf40be83630c4228ec17181d506b60a5c76648f3a2e628f2477c7ef2a7a47c43018a3f068e519c516435b83aa0722193c35b064d238e0798007146d237e1cd85cf11bb30bc0038a8891b3001c54248d5928e001c459488991de001c444423183c608c2469c33506020cda468c2db0679231e559800713f52316b148ec89187150c6c348b1848a3dea456cdb9216e3c620b1d2f702c521c628494a490d317349e441f79ff207dc79e43bd80ea0ef21fbc0fb07ed216627d93b08153152c054485189ce13842c18b7a908f294c08a8bec9037206c550483d82b64392343c4bd00de1a1c80d483b82ae01bc40e4823822a02da212ce571cea08647474217884a085c68f821d1d49207627d90e489a7208c40e8f5d09a520ae6bd8d7308de3472411c81d1a82082c6a6481d9abe3d7479447eb88261faa10bc4250432085c696481b952a28343f78996902f13e40378cb4901b4bac41e92e88dab12f40b8952f202d02a603680fb015105ce36a8677029e05cc24247f989f648b4a8e47f782e2245a3b1c4bd0ec51d2e35984bd0e6d1cc69818ba08ca3200c556880121961ffc828818d02b205c48ea95bb035102a629b80a8892b1aa440443ed8a421654a5d4185851e532a08ac73103aa1ed408a800702ae2e84b0f880313a22ab40b58b46822b125407e80071742200487490cb0ffe1edc39889c503aa13ec0be836123fa1ed40e482a3175a0fb40798115235a19445e3833f1c36061208ac73103aa1ed424a913f022912560038bc9000e1cc44e281d50f6a001c5d681931742200486584fb092a001c5d68ba1100243a486584bd09f62f1c861874b24721fdc35c47f580de0b2c7a5414182aa05023b1c6770e6d1cc642087310fea001c89f8ba12c3e20045ff90cb0ec51fd6420873101fa1fd408a8725222d04560038bc5175a2e8440090e921962f1c6419113255a04543fbc677029e44f45de473182fa2f945d08801219613ec59787310feb2e8440090cb000e2eb40c984fb092b12540d547319742200486580070e62587c5ff876395c6209a398c7f51742200486584bd09f6001c5e38bad0d661cdc3b186770e622f0224ac007029e056424a47f5800e2f24b0f8c00830f15a40c347e7a0324c7498d4317853a0a6c9844185832635f435b86d9030a0c5a193c9b1064e5722106c20f04190cce11e83328113087404445518aa227623f2c007299d1a2608d8868823b107c08e41918a9606421d2c6bf0d1108d63b8823481c7038c1d247df82de231a3eec215239d1dd627b877485cb084c17247d9820a01b491247c1a54250ac6dc477786961dda3b6c34b0ed91ece54b927315191ebe458800712891eae508800715f51e860038a648f2f374478b900e8f13211c74b8850849b377c1268f1c8ec712d43b1478395ea001c505477989ba454a3bbc3690edb1f0c493905121aa132c26493c28ed7312c0038aaa8ecf001c506476382b21d2eab892ec8e8f19dca01473ba1be4a3239bc4f920811cc62618bda8e5f130c3574115897a2e8440090cb0e5e1ae408a8c3c8d731cbc07340ed81da1ae4036472f8326458a396c00715451cae0a18f068e1313044ea46fda7a62e8233ecded0cfa3f2235cc62d289d1a6677d83fb1e0d1a5e0a7919929591a560a7919919ad19361a4864c8d030d2435d815b0a2919f61fd8fbe8cdb01bc48146598d661aec531464d8d761452325ce4d2c123c2a324c19914a9189e54b80071871185e6238007154d11ce57c8007141d10b63ee87df0fd2168421640ed86be03b2216c4730859185610494e08c270d2456545df831a05c42ef460f90b229c2239c4c708e5183635d83148c134e5415945fb897205640c145df8972267c0ac912c8bb32bcc0038a088ba7001c50045d193a2001c4c445bf934a001c4c045bd95de001c502457f93b6001c4c6452babe236a2294c5950ef220c226dc18d15bd118e7558ee105f63a7a212cd251da6086c74e441995662d7c5a343e798961db457c432785464b720bdd2d302f50b9ea378a1485c7001c16182cd13090b5e00382c9059a260a101d46f145105ce1bc87e321d228ba0a0c5cb0fc902be1ac8ed6811f349476883b71da500ee0b8834b06d21f1c55695ed27dd00b60a18d2e8003023c7fd802d00760a3c7b4800105123e346b883e702523804171832904d23cf2047c02d052e00ee6b8802d1c6a023c01d8007000205040b982e3015e26ca0a0cd71005a000401d83e71c0200a471a808f000e05047fd817305c626cc11c825704d227c47c683f5215e41b472941738fce00b20a0c02d1ae200ec003800102e60b8c4d98269028105ce84585b5089e0b6c85a408f8bb20002016cd7100023edc01681090222043c70082d71c6900b67db8d710076001c016808f1ed20aa47fd81731fe6087431b8b5a82e700b40478f6905523fec01d800719e600042b2829b0b0a0a942d4944f098a0c2c18188a922861b1c231408f9ae23edc108802d0076001c17389b2805b3edc6b8803b000e000471a8053005a023c7f9821d16b618dc7fd85b5053a16240b98571251e10647008f870c5e10942e9408f8002159401685850b5213146798cf5078e23b2016cd711c6a014c7db803b000e00047b4821116b6023c7f9897d0c6e15f43c98ffb04061d2411c85bf0836)) (q (ReplayFast.packedGroup 6 0x4411840ff802203fa43ec01126ed21ee008953e82f700440bd455d8022157206dc01101b521e60089252896f004425b43eb80220faa11ac01104691b2e00886ca8f0300443c0487780222f3a43ac01123c521ce0088fde90db004473b486780224452346c0110d1914460088510904b004482647f18022421a077c01101dd1efe0088b7a8f5f004481f47898022433a292c0110a491b3600886cc8ee30044811454d80221532012c01100490936b15951f04860932339c18d262119461ef93dc82d33cd40b48fae8bd705840b2804d2c3516a63778728845708ac07945a195e2001c50344298eba001c214454b876616a22a2c0070a8a2d622a4c08d12d1151600380e724be2aca2a0ce131c0a11bc6cb453f9f3a39942378f908a6f231476d452f992a1fc2291cfa51be208f47be451f853604fa269ccbf126e3212202c9e9016224621dccf4d0496371a1bbcf731bad00767ac8fbb123e3f02007c3b9001e12f400e894b121a225c08a8d9d119100862f580f2803b003c48683b9097a225c34a811509f624fc464400f8042003c00e8007067e459c44242db897a4cc200ec00705b60d141a588bb0b22007216dc3b9080a0ddc16d44058eda0d9a1bbd56700390dd67648ead048236ba010c00f000e22dc1bb80070772078c0ef8891225e22142028375004222ea1bbc00f077252ac00388b706ee0d5445d4377a9560d140f181df0041079680f8b27107d060694d80f280431e2427c852f1d7a172415c8190803b00741dc84f90042001c4598891097a148c87d87ff1016219482887cd06da0d9c15c83450ee2060407080f703ca22140c5947e83cb078c0f280ae8043003c00388b700420ddc1dc4405800e0d241ba88ba86ef13e4644837505b500861dc8377225e00760078007116d005e7568ee305ee3c2a007c00f2376001c1dc88bb06222212007c00703c607940078891033e2ce2007d1bb05b6001c1dc8021001e007400b81612332531c453437b966a0bb21bbc00711090dd60f081e506c205f418643738cbe0a0216dc007117509ee29f851e8383078c0ef8405254203ca0c8c27b1e3203ca0c0c1e303c2150407d82ac82df1efc07941138f8e2ab43e190d520a22e048f2918881532f140038a4e80ff4c1482d804704fd01c685694330ce61c02036cbc30047001c526401f85b603ca00cc3fb0775004600c806d088a01b43d7807100fe001c4519529003e001c45a86d112ca407c40288330ffe435400c88bd000e01b400883770046152c1ba844907ee228421f8603111a518444380f31352564c449407f86e601c490287af003201b449e889b1282407c40085a10892550449d40718f5e209400f801900da0dcc2a285370bee01c439480a9000e01fc45a88a311720ae42e59003089204ec450952b1af102a600f80710e5214dc2a285f70f5e252449e889b129a172c08a81cf1e0d01fe00f80710e5214dc2a285f7000e22d445188b90b963f24164888a80e302a400c401fa25200663d7818102de006443b8867032221b200cc1810322060443e801900da074c221801e803305bc0088019030221f403f886700e206440e99439119901c625e837b02de4bb4433880b0ec2060443e819100da0ddc1ba943f01c2004400c807f06e6074c466807111c2044c69588cf0cb60fec697416f86f605bc27c818110fa255c4418071032232d4473416f86f613e40088019030221f403f806d0a92152c29b87251816157c364816f0e3a03841a281c109a6405c3ff90512a4a21e400394391141134e43a95cf294221b21bdc18100da0dec269888323522202269c37b03022384008801910fa01fc036837309a648148d48727277a24c44ab44d3802200640c0887d00fe15242a5853712fe2554392855f287205bc0e0871c86f70604036844310f6001c1bd846d12c90dee0c0887d06f6264c269815b10e50dee43d8007114619440c0837b0322235a1bdc0110032060443e807f06e6232c038837b1a5606440e948cb90f6001c0c088a110fb111c036487b8ca2060443cc1911195194625e818106e6219c43b894d240a23844a0893d25fe194444d4867897a0d2c3bf861d10ba1c34301816f01c224cc176418190ce060443c814f116a4f041b9846d098658ec242896510f6228c33b88010b96517243cc00702ae2442433c867000e21da0c0c879111601bc0c08aad100621ee3d78825202d21e600388f100de1ebc41281150daa232a13fc95104fe03ca310cf1f1e4e0be472744d390f6264c43e922910f112561318b9085030a047f080f286d31af43908b9c86871a4467843118eda461a17fd5851d590b8e24a84d281e70c441a180f305c627f41a58a3f068e28b48688a3b068a45c44e18a3927e64492171c2e310820b8c51c84bd01e60d0c5168349147e03dc984862114760bb475882fe868728e4a5c80f285c703cc171834311f628b447981d111de28fca5b89fc85c723cc51c89fd05c6238c80f8803155a20fc51542e391f628b44778a3f11e627f41a58a390eda01ac51d82e306d123ee4778a3f11e627f448e8a3891df23cc4fe8a3911de2614316942101e62e2451689c3280a1b12479d58f11df03cc4c28a3911f6202c3e688f3147e23bc51683492b3d23be51a8985147223bc8b389fc91f7407ca9193372032238c4e18a312a6e28ca479ca35130a) (q (ReplayFast.packedGroup 6 0x1f2a048c6b703320d1c27c84b5203e5464a0187ff20a21edc28b90e706260c54048817505d21c0c9c24847908e254c448d167067d211e4a981b3108e224428591990d22254c0d9889109861fb40bb8be4908f001c4a981b312ae211c4489199029e19345204957a27e254e003863f12a6290419f891d2376294a4a9c00712a6294c188863e92a7001c4a98955a2e629424a9c0072ace02a489289518592285249cd01f1495224631f8891022a2904525833f148644fca63884691c321040ea4891a2ce18fe567800713fd156e5208007175914865fd800714bd0cce1778024844311440ac82210665131e1a4835314bd10b62b88938866710b407b8333000110b609c95e687470b24514433386a60cfa110c4510f86088428686d102b2042428e83f5085a001c1d185f501a21114263826520f2108c199855b059201947bd8fc91f7e1d5439e85208667034428e83f508461394276855b06663dec7cc86390c6a3e545628f9a8667001c08480650e9a41940468333270a400a2adc4ed09ca37b470786390c6a382c5628e10866713b427281090a3a019401a874d0eaa1cf42908fc90666402c824858901ee3db4ae38e368a43156c84c43a38a1a0e8a263c5f501a2245483c83de885b10b44118a6e885b14340ac8651022a114428681590bea034422288e720f2108c1f19205128d0886286822107470564328422182b217d412c8d590bb5056622784510e5222440279205008e111428681590dde208c21183e30f860884263895106cb43fc80d4221928229bc5358a670c1e4ccc80f4159912211442278729009e481422287c30442001c08a8941188a309c61a84b902b20e8c3058b59106214a421682bf0cee0d92110c4510f86113c110852114ce165450c4521844211443948891009e481422787c3098e18fc3be84450a411df65228595142914864a9880b0f9a52541b286770a4243bc5488a7b1442182c294463f88a21f0c110844f14fa165451144c785922384511422188a21ca4448804f008e1114902844f0f86131c31f8221009e011c22284510f861df4263850d11c22504533860f203e0e8c90d904291c3013c02384450efa143416182c90bea108c5108a2911c20f8c27a8f13142d1df653582c9143d18fe394850d0f86481422286410c7e17244a483df0e0219dc290860b149243bc5484521908e43bc54f44c7905a43542638a6f154a2a4c4b095810efa297a263c83711d220b43f4901f153e2a4453d860b0a42131c9e34953a03625465498a7d14462524294494d8c824c9c1764949954a182c549489188a21ca4448850d194617d4068842309da176a4a3c7c3128229545378a7514d613d478949459bba3f1c1228dea8a473dbc29182451bc12506536893f822a30ea448c57703f1221e003811518851f762aa83b70fb922166f98d9705f2384a3e1c39b0f862f14538815709f6045425e893f15ed1f0e44887c3002622140038349069629844208a0c910b0e6c0038885241e2a9a442c8910736001c87c8a9b2332053c5d247c38736224408480070f860d241a58a61039a28323e1c367000e1f0c3e590d511d2221c81a8aa6847308e4442493d847244aa328c2390ca124ee11c8f76927308e4844407f847201fa3e0c2391b5508c611c87c081e708c4079418f8472063a456c239115924de95c80f290fb21f407947eb8fd603ca499c23924150ec611c83b0831308e40c4455d8aba03ca498c2391d8924be11c93a485a30b4407944bf847212fa0fdc23903f524a611c91e8924f08e455f44b7896e03ca42dc85b01e5248ea6480f2924351e407941f583ea03ca43bc87701e50d961b280f2923730240794919969203ca48bc9a301e5245696580f2922708e4a7649118472475a486c2392211242611c9150920f08e4853490584722e52480c2391d2923ee11c8f7091e708e493745dd84721772198c239066123c611c90b0903f08e440f48efa44603ca473d4f901e5238e11c924e91c3555407945c38472170a431c86301e5235e11c929c8e731ce407948cfa81203ca466d4df01e5232e11c9320919308e4a1a48c584724aaa45ec239286122ee11c940e8fbf1f7c07948b984724f7245ac239275922ce11c9232914f08e494f48a3847242e2050c2390141228681d80f28ee31dc407945e38bc603ca2f0c5e101e509ce13980f284eb09d4079426984d203ca136c26d01e5099613280f284ef09dc079427184e203ca19dc33b01e5096e12d80f284cf099c079426b84d603ca131c26301e5034e06980f284c30984079425d84ba03ca12cc25901e5094612880f284af095c079425584aa03ca117c22f01e5094e12980f2845b08b407940cb819603ca170c2e101e50b7616e80f28bdb17b407945fd847217f22ffc2390bfd037611c80dc846f08e411b4283850603ca13ec27d01e517ce2f980f28be317c407945e78bce03ca0f8c1f101e509e613c80f28bf308e42fc433d84720cf2063c0c701e5033606680f291373cdc07945f58bea03ca449ca9b000e30f2068c0d101e5224662480071551222e4d480f2910f001c80f9019266e2a6c545953714fd08ee1cc8ce304763302442c12d0311220eb0387d0910333d421048519a1a38146e7891f1c15194682c930526261942114d3d90452092c7418fe708de3fda0f6d3a303d9004600888508463) (ReplayFast.packedGroup 6 0xabc1598063001e23b421b805f00a21fc419f4203863a0cfa04ec09d0c8e080c167c26104da088e1818301055d080e1848367059e02740108203067e196c32b86470c620984139827704da00c418781d10212114c1114309859e027432d827305a70bfc01842238446009c9218d9084470c241c683d905a61ea43d2878720ca088c17a90130aae3a3a111c2231e390f6621282f51e8a08746a0438d9be63dfc6b28fdb1faa08749a34367859e027432d820304e600c417f813903a50b3e167809d0cb6080c136880686133f147948ded1ef6357c2a4861a859f02743238021067e216c04e864704c209b410182cf03a20c249c5803f1ace50f48fd43098c8e196c32b863104c209cc13b826d042e34cc7848ec92b7236ba167c09d0bce114c4de8109059e008419f830f0cae18c4101826104e609dc1368309039e085c16987a90f4a1e1c83281eb1d8217146d24309813a191c010833f0246216a167c09d0cb6080c13982cf05aa04e432d82731d590b560e88eac859f195c32385e70c620984139827704da0b5422989bd059d0b560e88d1f1d523a6c6cc82172b710b3e010833f061e196c32b86470c62098413982770212114c78e822320ca1e9416a802b0b7a3d047a283b71a81088e2e282230b6237020d2c10903a5068e40481ac813b068c354809d034a080c19f90bd0d4a0b3a174c03102ca09ea08bc117056506b60188141035a00ac5ae8b5724ae2d1a0d6cabd1572495c55841a383460274101826d067e073c0d694670b5250520d1c09d034a16d499d95c10ade068c15482ab06ce26b409192d906190b3e13985a90563073c00b80308347027499d856d283a0694130827304ee09b4018838d067e0d44156830b034616a400b427b84f60ac20d1c207001e146ca1088c1217a115422c81a30d5604fc02f807b11da11ac01242b19e5e0b3c7ee409d834a080c13b826d001e1bd42f886ef0aba0ac4315858108aa116404e82e9039e04fa174c3db0d5d027613982030dea0cec00782ab024e0ba4255809c8563069437a800f0be21574104826104da0c24158858d07520d9a184c273034a1bd4377800f0be2098413b826d0aba161430a82b106120d9c63d83dd07b232ec8e48399199a33e46478cc7065231f21b3cf1108b906961c6836704060984139826d067e32541808303055a0abc04ec09d0dde1bd40188ead19763c2c17d89ad23a6393407881a4871b080c0e743678406073c19d831904060984139827704da003c18182ef055a0abc07086030b6a4cecae0856f0ada10e44d6812308aa0fdc10b8051098a0f840a0814f0fda0e8427990170ffe1fa4219862727ee2ada189ceaf1d590c46178833e859f0bec73d42039122008410180f7059d0ba62f890f10ab9080e44885f1001e1bbc1f580210bc21b9437a826104da0d7430482ad0a220c0c33a41ada8ce1f0a0d0c8d91855065e0158a6e82832aec5ac802ba18e00aa08bc307056101b680f90f5289500ae0a0802b00da00c40f28117000e01b41889173153d045e0368007032e2a7408b952327ee0c441a2880b295a16443e693f506d9065e03681e5006101b60038031153205c403690db02270cec551406d806205c441f815b09722ab48cf87c705860d9c1cd834b032d00ae0a0802b0696044c0368197800e4344552402b8282044c036800700d64344551803106ce1f14874819709a2132c00386d7115622bc0158aa4822701b41cd81b3000e073c089946f1445044e3e488330226519c301839b000e003c8b9815107221d744b88a228227001c552834b06ce044c1a8814f1dee4664394406d800e0c44036952310161f340d081ad04062aa20d6c1a100da548c40587cd06da13e465a8311000e28a416380751336114c54141a1a1a201b49fb8117068a48c40a7800f02a2508443383910e121152036c1a1022e0d14188800715561b2403684bd000e003c30b815107222a3497f8eb1144d068608b834522e20cec1888171097a001c03586970ebe1f0a0a8d46710ce0e320a0c33f02820d148b887e48283001c52f8117897a05c494140e38e360cf2036c7250e3100c60368847062a211c521884702822f1c27c80e3179200c44e287f9031a19dc9ab8517177a2f0489d913d1776053c86681168283211c01889c505d2290c19d811509f602c431f818d0a2e4d5c0d68bc1177a432ca9b8801022e2eea071c847062a0ba44238031138a519ca108603177e46f418940318626045431f818d108e06840a084c305d20c4c08a863f031a13ec423890b121e45cc8688bc72bfa02a42ea8ba11002432c86b81ad006205440b98bbd01c611145df4173a1d2172c0b941418626045431f818d09f605043b19199029e49723b1c84717820c4c28bc11524c218fa0a0c8470626045431f818d028206869338bc08283211c5e38bc90d6657f417484c30a2e050426e81a10ec64ba228bc8470626045431f84c3003e0ba422885170e07114c5dd4517831a13ec1d984bb26721cdc40095170cee432c2e490d7035a053c052848520d624820a0c4c305d20c4cafe88471792045431f8bc704561acc42c8345031a02a40a08bbd089e14245dd84bb0e6e361433b92eb06710c4e4238a4285d3211c18982e90a2e2f248d98a428a2f46ec19f43138c7e211c18943158c7e0c4e08a8a4285d3211c5d64175a52e)))) (q (q (ReplayFast.packedGroup 6 0x106c91f4189812e06220dcc6650cae0a0a0ccc1990e4e0f8a0ccc0231786290c08a8acf03322f1c0dc926308e106e621c8023062a2ef45e48bc31486045456784fb05ce06e42ad8031001e0b742f6822b126e09fc177887d040e0ab407085d4887306e4868855a8373008c5e18a43022a06e4567431580462f0c01183150046290c5b1819887c7008c5218bc3022a066408481d100623bc2173c02324a20d445d64199804606645e18a43022a2b3c5d0817110062ab459d909b0e0506e68d995671791066601189c4812303dc1c14023800e29340038091130e008c17389ff033203f4a2a94210c061fbc5244199800e02444c3802301fa0b9c4ff855b068e47c4a428a488123008c0489567015102460038a4d0046001c0dc880b0f9a0f8c5258439148e02445208955000e008c0cc81b910161f341f18a4b0872291c0488a410c0618b4222837d149111160688023001e00c4314822b06b21ce419782f110ed02461738023000e27fc018834729ba0b440488a5085a31c841684439800e0b9c0dc87ff20a227fc21c91270ab510e60038023033206e440288330c0610e48b589548873001c4a843e3800e008c0cc81b9100a20cc301803106d229441f18a4712a245aa1f1c007004600c41b48a5105ce27fc0078391225e054452041b9a66e406422e419997a6008e00382e713fe294c0cc80a9004606e452284bb266e223448e87ff0c06182c5209539149203841f18445148e10e416185cf0efa25321f1c00705ce008c4ff8a53033202a43b6834b1372261a0dcc2e700460664054800714a627fc0188463130e54f42478a4914820e9c23b87ff100254e40dc87e301c2180c220843f06a2291c1f184eb09da0cd427b9453045511de1a5902c88c7008c00384630ffe24e4003802308c61ffc80c8a472a6e548c528446385ce0664054800714a627fca0d8449149110e600f88ce8333001c52982e713fe003c01884390ab6066452692511a7a13d45288835149510e60038a53000e0b9c4ff834b0062073ca5842e7800e293425e843901520bb440587cd05cd10e600384392ace294a21cc007149a001c0be843917ca290222eca47089e291221cc6bb0692001c21c8a4908ba261c25e82ed0ffe435438584930bb6062caa88451148d117600384bd0212075417687b50ffe200c2ad90d5155a0d2435d8499230a285221cc44b2b1d10de54c9199154510d636188d2886755cc13c4425805e1f7220ec93b04b10da62858368877f0efc13e4279a54209e220bc6bd0e46003c34685e50ce2157a1fbc5190d950fae2f8855c846b0d4411a42839b720a0a1edcc25000e29e21ecc1090912001c336415982b2218a1dcccc119da0924671438d9ad6355c1248d3886ef045450c436783b21e543fe87930e9215f402a8555076e247c2cd942f00ed00766ad8fbb1eb23f0400e80b5237d0d067358e591d7639b219ccddf047e383a199c23f07720ddc6ec8ebb1a05067e0cf833c855f073c157431d93be04544c54311800e4202184c18d09f626d40184305826e04ac13e42e994de29d43a58a72859f001c01587830f561d2c50740f38d9a03cc19c42af80620abc66b8e451c8e38f431c889314e2453c57b41f580a2003c0b28d67001241540a4847b03ea0092157c031000e00ac50590ef0bb10aae7d386331f4509de1d9808284e73cfc1db8d3e84db29d45398a6914de126c53540f181e22672130c62104c2399c17b8e7284c30bd47d4420380621bd4377827a835b4df4809414d860a053418081c483470c4c018410788c638fc72540f593f600ac50c40f1805626ca061c035083a11bc3ed87550186001c04ec0e71875014602880f1007e03d404e84130bea17b41fa826104e609b419f816502c21cd42368145029202bc5f285a9039e3c0476d8ead1df6086490340f180a20594078809d082617d4130826d001e3c8c345887704120abc1a8833e81e303d404e85e30be617d42f6827304da003c10185a901e2202415385890606274c43b81a307861a9c17440f180a2027420981651e4611dc083830b00a202742f685f50be6080c20981651e4611dc083817d039e16a407a83f504ee2144078862b0b0e21fc22d81091e023bec75c91bf1a6503c604e85ed0bea17cc2f182030b5203d4130826d001e21dc31780f107861114156958f06a206b2083c09d0bda17d42f985e3040616a407a841307ea09cc3578491055618bc2c38107096211b4664920719ed0aae28c94868407003c28d87990c521494234805f067e0c8485e86a1180d068e2348519086a23b207ac09d082601443528f2302c903b66748cc905ee33f2031d0bd067d0146007809d0be617b402885a90bea098413686a100c60c0c104834110ed018e1af800f055e1e641888c0680bf105c3ea4051813a178c2f985f50bda0984139826d001e017c03180510a7a03b2078c2ab203903b618180ed06021ef2028c09d082e104c2fa85f304da09dc13982610bda178c02f80630406121c007887706021624156862b0b0216240078107098a116c07b80f101ea048c02883330345080e338956480c7102420b8413006209eca1d84912aca19bc278803104f614f4a1d800f0d4e080c4e98439086a23b4156405f813a102420b84130be617d4130827304ee09b401882cf04f650ec24895650a7a19bc27886a70406) (ReplayFast.packedGroup 6 0x77418f825f193a028429742438b0e090a190c1430059090e37586f10dc21bbc016815d0486581437786048487090c302824b0062050c0ee85431db20be4765424383a6050c01881dd1b5a368417c8d8683bb0c7c20e41d38062370c64384d30c4a362417c83311b6d057e65c82f7194905760168249048600c40f386ef0dd605744a7817903b9057619e831f129d03c6142851e81730c8419e409d813a02e47eb82f51d2102e617d82f71cf102767a38e5505f23cb2016c02d0dde1bac0188f051d4e0bec17b8e471dbe074c84f8b8a805b1bbc354809d005a3bf204ecd230cd604242c38ed51b520444697402d867a348c33586ef0d52027418f83030059027619e8d230cd658145e586ef0dd600c41f085c50bc246fc75b830b165a02741998039043a0a6c48380f0813b1bbc75b82852c0a1bbc01886eb1796178469183e10de21f04368840d02be001c05c815d01391036b0286ef0819057e782815f1dbd17868008e8b05f23f4a2e2cd771a360be46b1402d82862e2c0168efd1b523adc5e595ff0f1905e637787210e4e1aac35086a904a60a14143828905160cf41a9831f039e0c342e281790bd517168cc80310f86392434a85c18056056c2ec4331863e028419845b1841e19ea26dc1310e55064e2d8819309b516c63248a028b53418c032446f88de264a2cec569211905de0bb87ec887b50cc18f909f077d0d6e21e835a89a3127c53743399446038c87c8a2082cf012cab6872f02cd02a60cc80a8847b3d7c11e83391c02580c2ce423d849608f47fc8f990062580c8068ca300965534268459d8062328cb02954d1109166e1cd80131036001c61b87ef15ed154e145871e87cf310c239817114e606342a9806b07ce2e843ff880b20a21d8492591d50c4e038422386231852233c7818b5c8aa729cc95890510ffe2e8462144d59fea092479c43679b1a397a1a0c36705f20d0468b43679f423d4c6aa8ebb1f450cce7e38e6f05f23e9201ccbcb2c0600c426a83331b1a08fc7068e03007219ac68583031b9a08441b3847f1c0d0cceb0184d5179600c46ed8ddd1b160be46e9866b08fe0c0c19944d5806208f412584d489af13c422e82fb192d12e626b84b8840b0edc10244d59f2e1354b028e6289ab2f2c7c782f91efa19ac6a9847f1f260c0c2a988831ea111ee82f881083eb069c079c6a50d421a9c19f95fd00a208acae580f3003e09ac0b281d508f632ec7568f071b5e3c0476484d50cf6086c69940f3867e57f4ae5805112420cfcafe86a7008a003c1a881651ace07d439a868b0d262094a7d80f28b232094186458996b2001c511458780d6212a2b0c9150bea0f7a2afc0070d2a53ca2aecf8b048237fa002c0052741152669c8d6105ee35ba038d03700e114ae0ef81e303210ebe4ef89c5063a262c8ca89a481ff03fc1d78024846b01ac11a441988322d3c46344898e4a1c721ecc3d9091215fc00380751205145e0238932856f0c0418182b685bf1b0c2e1406b80d6199c16f876f0cce01ac16f817d06ba0d6c42981bf1de1144636e86ce89cb13bc47844cb9c1637141078dce88e301ac33381f688cf086c1078d4886ef11bc1dd42dd842a3a6216ac99908e2266a0e9c31f067901ae265806a81c70ddc5ac406d89ea20f2035c06b03a60b7c03680e305aa00c416e866703a23ab40f48b5916ae119c07a406b85ba57f4035833c866314bc19841d383a60b7416f85112bfa07ccafc84e5028614aa288c2df03a1135e4428245201a13467ec82f91d2512e67bf8e6505f23e720e9c2dd2c0214d403682df050e0a149f481d287c338346ca42d587c227920e9d6032c0a19ac5e5847f00620c340e992d9091234c469382f91a29038e16e80e309ad01b633382dd05be12e403684cb006207a416a406d85ba135c2728bcb2c0658147bc84d109720b7c03689930776578cb0944e58a1a199c32844d7abfa0b72268c02b09961e0a0b5c15b02d5132e16e819f833e214a25cc0071446001c16f898305ba4fc487a901a894b0f844f28007133508162be859d076e205440c87d30e92477405a820489433eb46ab8faf123e3d5224dc5c10b6a064224cc8b7000e252a238c4f907c211c40e885bf06964944a5885d088e3073427c8007191226221f0c3e108e212460ea87b50b7e00ac184898a88e317441f0847113160c748d989a488e30cfc35d834908e2264c8cc814f0a2911c6a6383e18e0a127c4ca439982fa0d6a061d4c71325028e83c83e10cd6077c23883e10082124412c80a30732014447287d70185028e27484e508d601e409180a30049030e0ea80c289230f846548487827207521f0c4990fae121c238849100a209641cc80c3094212a435283e089331284254847f07c1121e2438491894212a424883e089274fd453644918d5233ca243c4a109520f8423f80510d4a139c26b81cf03aa049c1a986a90df20cfa23bc399018732046598caf07f6030a238c04709521284aba812f08e2011c46d447188e2348c23884e509ae57e421144718fae139426b8471084617d423284692a5a11dc12e839907ea030e2328c81195e32dc649808d018511de22781d488e309c422781d51951118e73082411ca111766638cc909e111167428198887342ac03e4067894a129c03343e38ac2360a1b9c37304f10c560d888f108c10bbe0118a4285cf)) (q (ReplayFast.packedGroup 6 0x56b41fd83f083b73bec0ed8f06834700740d1420589ba56a20eec35b0961074e3198fb2837714cc47141759f623fb431b8ff482bf57dc766415d9dd63b341258da2828742cc1968420820f13bc27184e909ba0cac47840ef8d92170a064c041119502be89a959a807308ac19f402d82be327200ec143005a1aa40ae80c9039e00e400e80af042e0502057d605009602ba00ec039019205740a1801d007e03bc0839605015f09640b08735029202ba083d5fd0456248439a909f015d03be00e95fd00a1032600e833f02ba43440ae8359020e007491880c9085a0142064c15d028600b400786a9019219dc36d82ae819300b407781cf0456057400e8359246218b43018175020e41e40f9851b0286003c354871508ee1aac34286b503e206ec064845b0b3610e4aba83ab0fe202bc1818b4d07fe0b2c24840c98a36003c22780c92ac62094a3b813e837718b41ac86c90a36116422a93d70fe210eca1280ae82eb00b40a04107805a05040168175039e05740a186a90062085c350835f0d12041c18182ad056a0c7c827417581de050c028801d12420cfa0aec01d2bfa00b40ae801d0e52050425281bb000e00acb09819702ea11ca0ddc3e70376065c40b8a02837700c441d80b682bb007401681dd20f2074c0a781bb0062335c015815d059d077600e833f045600b40a081cf00a21ca40a186a9006209f410b80cd0d42046c3428351124608d465e83031b76041c8ff816483a700743948451003a1ca401681410d421aac0e981dd032f065c3c141dd83ba13cc475957e83bb4394229807507c1074e01880b7232a207422980750b7905060a080f50612231a0a1c0ef003e050a0bcceb51a8e18cc2338ea682bb17643418472828701ac00e87290d4203bc13286a9067e0144007942128ce1a143cc857907121162077c01d2bf900e600e833e805b05f400e8be5067d007600e802d01de00e43938721104629bc3e18a19003e0c740ea886e8073007401c833b0da21c840ae4039805a12f415c803881df00b415c80ef000e00ac1b28a0a80730db43e588e905d900b6390802d0286007419d86d102f200ac0ae8a01142200e4b164179805a03be0a180310d2a0772016c35d02f20074077872102fa074c93681bf040a0a743ef8209045e087c39387c306061c9c0a1801d01de096437786eb001e1aa401883a50a9a1aac2bc83950bd60de413082c9005a124c8e38a6e843f007419d80ef02861c840be81d324da062c10f8a191452285c1a4860d0f7243f2102c29b204d074e0e98721028605f400e833b0de21bac355830d143228a450b92eb06920ce20e9c179003a03bc12c86a9090e20220bcc17d0e4203bc37786a903920a8c27e83308287001c0bc40ef8e4203bc26881430ef600740a1827101de00c419d820503a60884af3801d028609c40778031067608140e982210dde1aa439387c30966406c3ff958f279e1fa486a8a6b01c210c2110c01d067629543758031039e280c0ee8eab16e1074e01888232c3e074a102cc012c3e29d2077c01d06761b4439080ef094a057425e872706f61f0a0aec0070062148455286bb06921a0428a814f086d03be0a18721003a0cec37786a9019a1c9c3e181330056003c259815d040a1eaca5c834501dd08160158007001e08141a2834901de2802102d0eb0e1a132416d415d800e148455294290c25050e0ae82210e42050c003801d154a0cec326852082871c84110815d0dde007413e801d06761c9c10281650f86001c0a1962d153e0e8c9d44143800e050c9d482c9142d08860ae86ef003a09f40bc8721003a07743938205128205f4537803100da286419d807500de299c25280a32b9a113c535894707ca29a2102d0792409077600e833b14aa29bc50187210fe629d20bcc01d067605e4290811503a70c2456f41798062587c390849e82bb1bbc00e827d00621a54018815b003a0cec0a78143000e1b443938721233200e434b84370f8612f41a4837b05b61294110957e8287001c8cc8a5c813b16a41374039803a053c19d80310e42466434a855f005628442ec8681140100b60188cd7000e1c9c0ad8492803b02740a186ef003a00b41df833d039e58dc0ea401dac0a1aa437586ef028602746918bcb064200e44a2866b060600746e48559048a3dcc7a68f751a9e0854102401d803a37a204ec02d013a0cf437886eb039e05745f2409d8e42027401886eb0dde050c0ee81790cd62f2c7bc86a90e4e1f0c0e9833305860afc2c480e316ae286492f88c683a700c40e982431f863ef46ae86331f963aec14e8f5a848700c412f82f904860aaa12fc0311cda18cc7388243853a0d020e9c24b0c7237bc6c982f91c1105e6691809d82861bbc37086f10dd600c419e831f04c20274124824b03a60c8c0168853026607420aec4a702ed050e0168587024a0cf41a981cf005b0cf412f86ef02f200b4b028604805b1bac37086ef005a097c0bc8143063e057437880310486098412581d28487090c0bc825f005a1bac0188bcb1ef2230c1b3c5c119ad0c860188039128a148c17c836684875744121417982f20c821f0c5bd0056299a12fc33d0de21b84016815d04be050c37580310646348c64d8c9d020e102c48043318e4e1f0a121c02d0dd600c412183310286025c49488f3020d0cc6121815d005a1b84378825f8286) (q (ReplayFast.packedGroup 6 0x5c903847d1df5027618c815a807f00e400e903904f640f201bc031006e027401f801d03e602f409582fe817b00dc04e812d023600e41809424813b085c01b81d5003a07cc01f82d280b704b42c34037807e016c00e8031006e239410b8884806f016c01f801d1b2e00e40188dc505f6384c04180372142093201bc05b007e044c00e8d970062371417d8e13006e00746e286a50606382c6e784cb0afa4dcc85440838072007405e403f83ea256401f801d013a035c84e800902ca051426186af09620f2c04140d780b607d400e8031017e4f7c6e2956f053200540b340bf8292401205ec797017d027628d80f480b7007405e809d03aa32ec02d409d81ae00e410f8051013a088405e801d006207447648f011e0e3ab417f83030b623ae206bc0bd01ae00fc22b40d781ae02f40ea814d013a097a06bc221017a035a110c2eb017b087c028801d017a027401c83051e0d087e04e80a50072007400c8796817f014413e40bd813a00e405285c9077e0074126801e813b029400e89ef008255bc155805103f241e42a7809d017e087c09c80bc843f0104a05956f01af0dbc06b40bd9db63c1c7808efb0b5e18e401a83fb017902fe0209079014a27bc15580512ade007405f82351e0e087c1378220843f027400e89ef014a0104155805120f207e42a780bf046a3c1c2d7821f011a1b4430085d6846b02fc0ea422180a200e419f830f04c208d210fc007003a02cc18e81d10d3102fe04e804103f2153c83c940b014a27bc15580512ade007408482ad017e19f41578220817f001c0468051003a00c410f8221006a02fc3a8875520be1cf41c0838508da0ac4803859501c61512158c01d006216bc31c90772011087e0468051014a00e400e8fc91f7e087c2d78035061e02fc19f87550da21ec2156c01d13de41e409c8edb1df60424003809d008202944f782ab00a2007401a82ad055f0fec09c8f06855b023483f80be813b010483c940b014a27bc15580512ade00e400e80311f2a3e647bd82ad1f3a3e4431c8035055e027400382b1024638ac83f8e52856300e400e831d03a23b22157c039003a01044f78f7b02120434a0c8e2a813b019404e87510d0611ea156c039003a02944f78041055601447cc83f507f64d247c842ab9196096213dc039003a40e47a4885684b300e400e823d1f9222c46f641ad803a44420c3c39b022a29c201cc03902ef00743dd80f48073061c01c833b04b2014400e81ad02ca142c0fa86f90d7e50cc0bb41ad835a085e180815a835b061c0e781ac8073061c01c41ad84b2097a019c0330359076e00e803119fa117417d8c98830f0cf418d815a82ef0074158415b803a3c9407a4113803a00c46f98dc505ea365a06bc01d0d5d016e01f807d010a035c02d908e81eb003c00e80f30a3a03d42618113067a0cfc02891990d22142c37c81770d7e1cbc3d78186822703cc08990c50f6a03ca089c35301e503d60ad816501ea007472681d501e6208c0898a9f153258b44208a5c8227007400c8e7501e6208c01881db154a288c34085130576044c29041db803a006473a8e4d03aa03cc41184f503b628a46448841142d076e018806d203e202c3e6801d192e1474a378211043a1f0c72e8e8f08a6112c3568fce82b703d4079882302ca00740188a6d14de43bc33b80e3003239d4036827b043a3a3a07ac03119ae03cc411801d01ea07540ad94ad153205f400c8be506ba29741a48c891f7255fc228849281eb00c466b80f310460074018815b295a1ed4af58a5c81e7007401881cf01e605941b38e4c81e70aac07a81cf003a00c415695fd067e0c3c0ed8ead01e6393417d82cf05d1076e00e80511e0e41e40f9825904ca3bec6d78ec91db6076c165821685570aac00e80f30cba572c39740f3839e0ab4afe8051067e03cc0e7801d0062005c178801908790ab6261801d00621a44285920525d641e400b42ab839e007495a803084f729b40b28e8704f6395c23f9079240655bc028826514323a344158d971d2639d403a806f12e509ee0f3827b14320c0c00c95a284a714f429a87bf1135090e29c85470bee14aa102c415009222ea0a0c56d024b16ec2fc40bb847a3eda016c1a7067d006600e802d024a081485e87b5017657f436195fd003a00c40a081e91d5a07cc83c96052c16167c6d7864b1df648148ba80191e0d02ee1878109003a014419d82e104d6094c13287c31d5a3c1c7648daf00660234ad6879f0ea602fc05d85cb016e0c242394205867a007c0164125805a04941024187803a059423284c3240a1a44357804d030d08160e7835311a100b6155833d00a20cfc0ea801d048605f40168301029a08140e2402d855600740ea833f067a014413282d3001e007401881651ace119426192050d22142c02686af25d600b437c8567104a160c3df424385560cf4132833f03aa0074018824302ca130c348850b055d0aae0ea801d00620c3c15587b52bfa0144135825304ca0ab47838ec91b5e090cad681650f3611b482f88111df611f423c82afa5d6005a121c1d5003a00c412182ff1d5a050435283031e02083c75c42ad803a00c426186a702ca0c4a155c587067509be78086391db5098600e91f51045097e00e82d28487007401881d1062508d600e81d123b1088680186391ffd087e7e48ded1f7e3dec10bc035011a) (ReplayFast.packedGroup 6 0x9c600b8d5684df005c718426b802e3882132c0171b05098600b832e84bf005c75f4259802e3e12126c0171f1508ee00b8d508473005c70c4235802e38b2119c0171c01088600b8ff2843f005c7b44217802e35c2105c0171ff9080e00b8e348403092402b41f7802e015c2e781f30c7212820fac5cd00ad06ee0dd893c83e7005c6fc824b1f5d06c600b91e6835b005c7db95f51c01052600b8fb6823f309c08a8a6680c3073c0304107802e0f8a080c0170201008e00b81070046047c13c813d0361047e00b8107083604d40c84107802e008c083841b0b0e0642083c0170046161c13c40cb802e09e420d8190810b405411c4063802e4c52030c0170361008e00b82d1002e008c08385f50502034c06580d1032214340d6889b1376139c270806b0f86003c0f9817b010a4664031814900c2209425881b51c920adc2af8e8505dd021600b85f50502110406881f3010a047a0f9c0170bea0a0406881d483b72d1c0038a16835b1a8400b85f50502034407941a3802e3f8a0cfc0171ff5050e00b8f8c8047005c0a181070bea0a04068835d002e17d42868edd03a2067c011855b159e2f242478bc2833f005c96b4197802e32a20a1c16f0d42239a083c0170bea0a0408380d302c1041e00b82d1020d047e1ec8d28820f005c00a85f5050203440c8806b0f86041c0e891b502860a54146814902f2047c2c44149802e1a9435486fa8287005c0a38149066e1f842ad834302c9047e03587c3029e0d1414a828d02f22294463410783aa02ae1c1829325a5027600b8f0d020e48fc08f80171e1a041c8ab809701ba012405c923e808b005c08391570b7615942ff8643008a3c3485981e3012e48fc4518873002e111419280ab0569011600b8f0d22ae42cc2dd81e3013a15942c2854d05e2011204ec01722ae0a6c14e8f0d020e24c404e811d08a60812083c0170bda3c348ab8cf5010601140838142808b005c0cc95f925220114ac54185802e198422f8fb682cf005c0b34177802e1d6c7db4175802e3e047d7820b1e69059e47e8f3c82b7005c6e582451e9d053616a899480af005c02b81d51dd502261d9884480af005c1008056810322d412d4057829a015c04083d280af005c02b808902e9053600b8fb11ff2059c6b5821d0d523fb2096cc37000e2a5202bc01700ae3d940ad829d026609fa074c3b310d5015e00b805701131aa47fc4057802e3fb400b8fb1011238cc4be87930eb2015c0848eeb026637ec04580e9036604b2044c01702ed020600b80811fce059c6b5814d1ff23fb4333864f1f623fd40448e3302ef049c7754081802e020400b845108a63fe483586670505059e00b81391dd5056e00b8eea829b005c3308ff8825b005c2cb411b802e24944474113802e077c0f181b081eb1cc44e240ed83aa42f439280170026262c4ca80ed0b7e519c3018355097a1b24a42899105da1ffc40590510fd21f348238233002e52541159425126d03ce00b8aea81db005c19340d7802e073c24640cf802e3c32022c017114e01143508f0c817b005c0e8848c808b005c453856d008a035c05e86e30de603b4482879d019e16ec30c891281db02f437186e7002e42742358147110102f600b88a7017a03b206bc0d7002e229c076c6a122ad035e02280bd0bd21252067c01708d208ec0f185bb0a9902f62b685bb028217fc04b8451125102ee00b850b21b2128c0c786188173005c32d86470cae04bc04ecfeb1f6e38d47f98ffb011235c2041c01719e5018e00b86ab0a59014600b8ee88073005c2834037802e4632018c0172c4d00b600b84608057005c778401d802e0072014c01703ed007603582828003005c00040198176005e0bb801d01e600640038016803303cc00e80190056005e0318017039e03cc028801d00620cec34a8e4d005a54ec0b24019802e065c0ad834501e6014400e8a0305b643e427c85d908e61a44a9d40178032005c01c801d005200640cf81cf002e00e400e88c906e900a6b02824c80330cf404e80172bfa0cf43618039003a006412682592c1600e400e84b90061006600e86f71172080a00bc1f30032005c01c801d0051006600c801d006e133401fc51d039e32ea01bc017026657f494786f503450066afe833d0d860074018850d003200dc94784110dea00fc10180b903b6108426b8cfa807f006401b95fd0dea4a3c00b80cf067a1b0c00e803112b6427c39a80ed084100de00b80192bfa0cf43618039003a45d447d802989b600fa00cc0290032020a014d5fd0a1a0074328401783aa005c01b8039003a36bc7648d3300520c3c06b810b0222387476d80bd06ea3ab40288f072b5a1e6c3c3818513d902f600e80171b5e00dc699802901ae044476d80bd04c9035e00e90bd094902f600b8039003a161c29b4029867e005c00e8daf006e34cc19e80291c3a042c25280fd035900a63688037003a34cc00b8daf017a099476d8111094a03f438b8037003a34cc1328edb02220144783802900723b2406b83f507f63bec90e92bf082e54ea06bc08d12b902f600e80511e0e00dc69980391d92005c6d780831d5a02f4784861f07ea23fc410878713da0aa4a6540bd86520a3c75c4017807200740ea8017017a09c4947872a817b0074018821705fd005e0ea8037003a00c46b38165213e24a4808846d04d609c41fa947b1d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x20048658ab30baa03848c5818d08322cec25e8157104e49ec0d78b5d096e26ca030c1731432038c559858909f6060c5d08803155a11045a88b3b02ae1fdcabd86d500c226ca0c1c44302e716240718ab3143213ec0c68b55033e26cc25e918b17420d143ff905123aa03840b98b51030611445a994d50c06122420c836b10b5060e5aa817316a228640718ab30b122e844018aad1002432c27d818d033e26cc0b881a916a6060c030935902ae2cea030c06901c62acc50c858917421ffc82891d501c2200486581cf031a029409f801f00c2458c5ab4061839e130c284818f00c200b420992050971060e25e84fb241217ec0c1837916ae053cb1c41a987ea11520b9c0e3156628642c48ba10ffe41448ea80e110062ab440087e3219613ec0c6819f1366073c0b884bd098a114c1e9844f16a60f94496801f0352029409f806907a217ec0c18b5702e648145ae41a9831a4d640d49577029e2d5c8cc8b5c833f05c496a924a830b08ac1404181876e0e220bbc27105d2084c14c4153807a01041414143910e29ca048c175059e08641d540218006054c03580210ef6196c14140218286000c0358199064e05dc0108d672022024484e4143800601ac0cc81cf007e050c0bbc327052a0a0c15786550c8a014419785570432137c96f87ac82a7000c03581990bda119c14181d5007e050e84f86a107c100fe193802186461a8417d82d08007000c22880f28007000c01f8021037102be0c283088043000c01f806b0332008405780070b4e02945a88b530a0a001c2c480e3097619cc46340218006168c2d3803f00d6559c0cc800f0286286c50e8a290b1213dc99b809d100200848748a2721860cb433b82fb07c6427c1844143807e000c0358199015f05dc10f86a506060f8a010c06b004206041178432800700fc035809d015e00fc035863102920884196821902a6050c0018647033d02be01f80ae830b0bec10540038aae1eb4409881520ca1e149b880032151054e2ab82630466137c106878b043e1ff414e87ad033d02be110832d0aae01ac0a48631032219a414e82a3043e0b94101403f89aa01ac15981850cd218c40eb827f008e07e483c854f007d020e153830308b900fe13f8083007e052402b814304420d9c2d780af043e054c154821704060874087840e815f15f410980ae83af096c14e82a302920884119821f0ca6080a0c2c1d7056601acab79079240619740c2836706121a94129820b08a211ba0ebc2b309aa01ac00784c303ae16942d1843720f2197411784850d1615320ebc4c3056601ac33483c303ae1aba159c4d504ba01ac07984a506ba03dc32382b289ab57e40358d230031134e0a481110465134682e840c899b0a740c843fb8496052433082e10506114c835835b07f6134400384cd14ed13461fd824b02921984170828308a641ac1ad8c23099b0edc138813902b90fee14183f525ca0fea265ca69022a2372264c6a108190506b0180cf04f20a0c3738140896707440af41d385c2074c6f443fb87f6092c1ad41f7853a07da04ec09d096512e6a52812489670524100c20106590dde1bb8056894f4a3c01c4377844218cc0cf425384160d9c18484a706ed005e00b8252894f005c388442b802e10aa1b9c01706e5074e00b81d282bf005c0af415d802e0572121c0170485129600b8712892f005c24b44a3802e14aa250c0170a91118e00b84628773005c1dc449f802e1352038c01700e1126e00b855c8923005c2b0448f802e3752246c0170935089e00b8226862b005c18a4487802e12320dcc017037111f600b8526871b005c1c64159802e056223dc01722c911e600b890888ef005c4244229802e08a223ac017123511b600b88ee88d3005c44d4467802e218a0c0c017030105a600b816880ff005c03f4369802e0da2230c01708e9070600b81c08463005c1184435802e10d222fc0171159117600b893688b7005c7954457802e2032222c0170fd50b6600b82d881bf005c06f41ff802e07fa062c017018907be00b81ee887b005c3b2443b802e26ea21cc017236110de00b89168867005c43a4431802e10ca210c0170d8d09fe00b827e883b005c3f04417802e57ea208c0171d09103600b958a8507005c141440b802e22a21ffc017274d0fc600b8cee87cf005c97343e3802e4a4213cc01704f10f8600b8cf087b3005c82343cb802e412a1dfc0171b950eae00b8f0e874b005c66143a3802e32321cac01719150e2600b8df8870b005c7b14383802e3cd21bdc0171ecd0dd600b8df686df005c7174367802e3faa1b2c0171f050d6e00b8fac86ab005c7734343802e3f921a0c0171ec10cfe00b8700867b005c37d433b802e1bfa19cc0171fd10cde00b8fb2866b005c6b64333802e3fba198c0171bf90cbe00b8eec865b005c79e432b802e3cca140c01705010c9e00b8ea08323005c0c84325802e363a191c0171c810c8600b8fcc863f005c66a431b802e39a218cc01719c50c4e00b8ce4861b005c7d54309802e3a1a182c0171dc90c0600b8cea85ff005c65642f5802e0cd2175c0171f3d0ba600b8d6885c3005c7d742db802e3fc216ac0171f690b4e00b8f3a85a3005c77742cf802e3d5215ac0171e410ac600b8d06855f005c6d142ad802e389a155c0171d650a6600b8d44852b005c766427d802e34a213dc0171bc5) (ReplayFast.packedGroup 6 0x16dc16b827b037e57c216bc08702220abc0dfc1bf09650ac611f8438816b02d4058423f810e02c477f80b58cb6134a058c2710562092c16082c5016202d402b8a6914e208ee20986570cb60de210bc217021248fc173844d00ae047c124823f04760b5a1bec44d023d085e084881e8407021c0a48217013a043c28b820286f3113423b811e86d7040403043698d7a0cfa0a6c14d066e18e4199436384fa01441db835482eb09c40ba82e084770d8c24e823a86c7127412c83b706c90b3e1ba84250711092e138824b05610a6614c82cf02220efa1b0c1d502b90ce61ff84f0866b0a0c2b680f28657196c39443238e3e1ca209fc13f064503c6078829b06470fcc0434037894e00da188c13306210c7694786a901bd0c46188812f04f90c4609a829500c20874354805085af0e340b483b70655073610a82ce82eb0edc1ad409182ea02441c241a9864e086402841738cae06a20a6c6350c660b8208dc33506720edc19940f588a6047a079c283283e09e2076d14b2035030e1d3811e810f021c0a680c3031e004a061c087075e001c4ca899b018616fc16b8776818707342e88087075e001c4cd899502e6030a043c0870b7e03cc00380ed218e1742079c0f31316277c043869b0b7d03ce4c589e3010e16fc0c680f513bd021e043811b0ba1021e043872101e5021e1918013063a001c4ca886502ae266426281d5062212f478d8197132654644c7808706c20e64af4873b0b924b4c151829710fa09fa191c72501e50c460b985d1000e03b20b9c007218e16fc07981d50d4205f4188899b02e645fc1b0838e8623001c4ca88432c5a466c4cc4013807e004a0f5c10d03d6158c3c280330f4e0c420e5c7c302a245c201fc7c3007e1c843e1803f02a22e3a01fc03f06ce03dc01f836702fa1f0c1b086170736548c3ff811502ae0d8c191850306a611240e5930914c204b40c586030d6e22fa0a8c35f0f8500fe1b183230c2e140c1b480070f860e6c80b87ff20a2449c5308803155a06cc0e788d50152079443084a51126053c26186a1007e12142bb815086d3185c538818d01521cc41cd43678ece2bda1b1c44f01070e6c1b187c30106001c506811f09760da43ff836714c20dac54d81e501510dae46a87c3072205421b4c39b0f86407c976889306d2185a1b3c7c301060d8c0038a0d20a2449a1b1c11f0f86020c57b87c306be29c41cd84bb2a862004865818d22e2185c41380a886470f5c54543099012018216eceb504360b720a6c3af000e0532176cbcb0505011632a804481471194051906885a30b4419382fb06450b9653a811518890ace52d800717ed094e26c84eb0675083611583e6838b07140eec13d25e5071676d81351b5d06a632d84768307163429241579256020e0ab8363030e047c0be806101fa1eec2ca807523fa1aac35482e92326146c0e480830389055e49583fd030605cc0ab8007023e06a41cd8a61152a12ec27c92ed0d6e200440590e90f9a1b642e48007073613e407b85db26121374276860300c25354a2588f715160de4068842283530ff40b98157000e047c07b819f03522a4c98486030a52288a0d4c1a901ee4c220d4c4f90c060fb4030419f859201820c1c84102e70d840be851b03aa03ccaf481970d5607720abc157000e44fc5514157823e24ac89f83fd0c2e189c99b880316fa20c4030411f830605cc08f892b0b79047e0ab8599023d05ce0ab811f000e29fc08f81a9000e295c08f8173000e0d1c0cf95cf1501067e8db8183833e060c08f41a982ae047c00381a914fd075e2e58056836f0d1c5c641578c62067c08f80071506055c0db857f02e6047c166819f000e2a0c0eb8a8109f21b1452b86c9242e50841ed41b7833e047c0038a8302e6075c54095230ffe414410686c90a3642f4a10835928ce0f6c301837d08ea08ac2de82f502e2062c27481b70d5603847e78922841b047c00381d71502067c54181730c62295ca9187ff20a2449c0abc5bd07fa055a0ebc19f023e001c8dd8a82833f05cc08f819f000e075c52b41db92c243cc80d419f823e067c3da85bd06960d44182403b80de00ea0cfc11f000e076c52b819f031e08340e8933d02ad083608f800703b625b452b419f823e001c0ed8a5702e6047c003819e83b705cc0ebc11f06921aec00382ef0d02210c28a8a7b23362a0208fc173097a047c2de8a6703ae2eec34a910683af30a4533811f0b7a06340b98731177506be15d87768353001c0018725150605cc0c7819f950213e444e889f05de1dcc8b385bc831f1c9c0014183800e2a0a0b9cc27000e29f20abc00707b629fc0c187ff02e62a0c0ab913f1501060e003901b14f905ce00390d52b022584070835314ad055e0038a7f000e29f4a9180e390161f34a378060810713a4a3b406180c2001c0418a2901c6076c1a490f720361622071c061000e020c514835122ce231c0e7834b0609020e03080070b12559c1e984bd01c6231c1af815728ce50843018a1f0fde260c17687ff20a21fa48b983d9144e0df4041892282af0d7c07181cf118e01840ed83470609038e030800701c6459c50b40e386c61d042c48061000e12f489f8a27280619dc42984dd142a453466e8a2080c328642c48ba1100243a40718ab323160d140308b5302e622240ab91710c5a2d74a10848903b64ab41e941579742)) (q (ReplayFast.packedGroup 6 0x11cc8ca8c4281b7018453980db08e6040408590d10ed60d2c551861d0efe217438686032a4e12f40b89185035e021c00f822b0815042e53980db08e6431c53140db81b61ed4531810114e652243b58349020f0d74182410181b6042c04381012bce11ca080c1010c4e185c083876b0c1629cc7a1806082170404313861714e6041c3b581bd08e60b3430580db0f6a298c1a4835d279e3bd414b8ece820f29cc08584730c2e041c04382cd01b60652085c1010c4e041c0438a73154647c43f783470c06519c531410794e6185c551810708e612641af810b14c61b24a3382ef203607944058a9d0f9a130c4339495041a115a085c1b714e5041e06d95e682032f8c06d80ef8e5200aa06dc0db11c2073a06dca7314c62a8c0e781d5097a036c3b586590692214c1ae818b01de2a8c0d183010e52056422587b281df009c09b830d0576018206dc1cf03aa05f40ab84490c4e147455184bd10a603dc22784c509d24c2454684b10c064bfc1d094d2818b08bc05840bb9b7a35fc4be8db0815f02bc19640b592c634ca058c48d04f20644058811725fa17742f140b18162123408b8223081609e40c8806105c60c74152842107c6156a058c6a503a1026643f811e80bf053402b4055852a09f410e8050804f017c2c38027026a017a017c30f2865009e0308055005e009c02f8285016a040202ac055013202c401381070216021c02f813d082d02c602f81290b0d015602f805500ef04242c3405580be021c09e82ae805f009c02f84710cbe017a013c0ef00be0ae40f380b10b92031412787a3105e026405d83bf00aa009c1ba802f021204a4132847f07120b3c1db821500ee1d0c83d93690c79031604c80bb018a11fc013805f0b0e0424094836f04de46fc15640c5813202ec02f810b010e11fc09e80c50556042c3c68050818b017c0438027018902c605d8099004e017c02b80b108fe036c062858681b7043c1ba83410686036c084878c821f161c084813d021e01448df82aa821f0e2475d83be81b7021c085828906dd031609e83628163017c05880b50cc606c2058c02700ae031405d815b01323aec05840c586ea09141b240bb80be0a142c395f9027a00e2058c259048a0e2204cc05f0b0e017c09e827c804f017c01385868107025c041402780be04d45e5802700be04f40164027821e009c04c804d2331026605d856f023a1e740138465021e02c404c80db179603142db9243098200043738b25028e17aa08ec10f01b6009c2b783930ff6008a087c0bb082617f2077c58700bd036e2b7805f0176104c9df40278ade009c2098396804f02ec04c856f00be104c1e788292532487401380db0b0e017c09e832681b717f402f93bf08fa089c49383b30aae086c06d832501de04240948001020e1b9c029849b05f607b2077c05f277e089c23e821b0f3a16e42fe8927150e0a3c1df81d90f1e018c3c286e72b42126a06dc497044e15ec23e85fd0766118c12080db049a1b9c03140db8436155cad08ec30f1503161d1831f04820e9205dc06b00bd026602f841f0cbe017c2fe8905118a22f409a80da80bf017c06280ef0092107c2b7839f121a037424a80950132043c2fe89050f7e02ea087c05f018a03bc08e841f08a6043a077c14100be03bc0a080c502e603d20a0c0c505ce017a087c65b04050316062805f021e011c03f88b2818b01fc04381d50189043e03f808700ae017c1c68191040a050416282bd0492043c10b826b0546127c2d6829b075601543088705040219843e141418322017c11f829d066e01fc102835b056a025c02b8929063605040ba816901be143c2a8414180fe08fc1c683f10772021c030807306162cc408f40e78f7e07ca03fc0e708a2017c03f809d02234cac01840ef86220002073c07f0001020e07782df0e5101fe188805f80be01fc02b824b0106044408f801901ce11441fd866103020dd2073c07f0106015c02f803f0b9a06fc1ef814103e63c8c073872d1885039e03f80570b9a04442e7811f01060a0c25d80e7000e0b0c54e8175045215ac0fd40e794e6050c23980e7220e053c11441f38a1a0cfa0dfc07f00ae017c01f85cf0222047c46f933710161f340df9495099506fe03f81cf02b9044602f8453007e020c03f828304fe015c23f81f70299020e176807f810601fc13c40b18dda0002041c1bf0222017c0f98413089e047c0ba80b1010507ce0df8eff0222074606f8060837f017c32d84530476047c04e906b02e5044632b80b58d520002058c2bf00c1017e04380b109a6021c05a81f304761024058811103fe0744247815f05321b7c0df805e8533021c0588111016a07cc204823b03fe074413c857102be070421687290762149463d871e83a316ec04d82a3046e021ca3387291ed607443e182c5052907ce04380b503fe09fc04d829903e605041588729053e021c0ff827f0546026c077871e8563143416f833e83e709fc04381ff03e60a6604384d3016102d6158808703fe02d413f80b109a607ce14d829900ae02c43308061042a07ca158c08703fe02d413f82a300ae02c414d829900aa0ac420287c304f60cc438282bd09fd0ac604382c503aa0a5205ac08703fe02d413c829b047f0b8c03040b5810e02c4088823f016a17f2088c31902220e5211fc0870ae202c40ff823f091e02d43ce82b10dda) (q (ReplayFast.packedGroup 6 0x426a004c061014201d4290855b00da054426180a701b6142c8cc8691240a0024975804d20f209dc25040a7833214849078155224902860cc85210142004c071901a8143148480d87ff0fd2055c159837d017a0f9427b880101ea04b40538345033e00ac60e93cf0c9e062c07095e90eea10bc0508707084d029e2908157056603d409691f1020e029a0cfc199000e07220ccc52114aa045405381712502156a0a1c143240905562908155033e004a0aac18f01b606640aa8cdb02a105560e584f900c205542619567057602848618853004219dc26e8cc48397001c0cf80130393559c1a680a6830f559c009415194ba001c5fc410189f221a201fc06b002500ee163803a8027004c01f812d02a205f40e480e102020e6c80d880b0ec249c40304101830e00fe009803f06ce0e6c0e58c4709f212f40b8901710062ab48c28b5a807f0e6c1b380070396040401f912f14c100fe3e181cb07360d9c0038101002613e401f41098212217a0fbc109054107ce084896e81ab042406a407d821201f20f6c10908b107560848790825b04240ea4087825a021a095c12b010d01ee03d808681eb03d4043407980f2021a068c0d1010d007e00f808683d711440434127824e021a099c133010d04f609e8086826304c40434135826a021a09bc137010d048e0918086827304e4043413b8276021a097c12f010d03ee07d808681ef03dc04340f981f2021a063c0c7010d0336066808683cf091c0f541e5850e154a0dac4ad0369077e03482dc83bb0914ad5415f80320faa01bc03702bd039e0b480e683b3143421541d38cde14420ddc1bb04b5005e00c8016824b006409241c5803212420e1c01908d906fe00c88cc837b006445041b180321dc20d7c0190bf105be00c816e835b006444541a38032239a0cac16908f5063600c85fc83130064234418180320ec20b9c019097d05a600c85f482c300642f8415b87660e5a0acc3b30739047e220811e82af111c08f414d879e047a0a3c3d1023d050e1c3811e82830e2c08f412d889e047a095c449023d01ee03d811e82530f2408f411d8782047a08bc3c7023d04461ee811e821f0f3408f407980f2047a085c4c1023d03c61d4811e81af131408f40bd97ea001c52c40a78ba62b7a051cc33000e2a3a050c7a11801027604e83f6813f131c537409b875a4c02041c6c3240a4664026843c80ff12a4a204063803214342fa8368807f1b2490b9421025900c600c87bf0ee20cfa016cb930062006401f802d018e1a442858465001e010c19e833f09c2558c1ea83c511da24d4a2f8590805b00b4018803f0032007c141403fa39a00248cc403187a25832016c019005a097413a8269008610c2016d06b008615dc992921d01461a4426081df067e53ac27087bf02c205148e4401980c600fc03f8361004e018c03f8153007e117c00c8727005a01fc018833f010600fc0ea80388063009c031807f02a6235a00cc06300fe00b419d86c3003211e4018401980fe018c00c407f807e021c031807f014e02f42dd8237013606b405e80a70b7608dc04f80a100c601fc013802d0dbe032416c8338817b01fc03195f904f1029e01380c900fe018c053865b019d029e03f806304f200b401f80d708b202f41ab8105014d02f603f8063007e02f206bc07f00c60b6401f84091ed602f203fc027007e0624013807f0192008a03fd23f007f00fc03f810b01e2018c13c83ff005a0b6406786df11e2459c06b410babf203c60318111007f00fc031815d2bf2018c24340b981e20c22053c51d111e0dc427284ab07f102962ca8060813b077c0f1802280ff04ac013402d805a018e013813b0b0d00b60168063004e01fc09c80a502b901fe052836080c700b4052850d09b21bb401380c9019e018c32f813b013900b6286802d247e00fe0978026805b02e42c380b900fe142c28684f300d600fc0168a6d14d229bc80f85cf10021f8c201840107ca047c2248a6a805b02e415c810f017201ac01f850b0a1a237c2e783bb017201ac01f82b90a16143427984b5038a047437686e9029e029c280921d005902e6085850d0a1601fc0c780b9007e045c02b411d822a407ca8288391002168426787e31259045e46f85cf0996168453483bb031a460a085c50d0dda042a05cc50d01720064085c439019e063c77f40b98dda0d8203fc50d00fe021c91f82c104f601fc2c3409d88b20a2414593fa80ff042c09a810b013a00fc16181170a1a02e40c8893100fd02e6286932b02390276286806b0252027405c932b0de600c2094c50d0dda04744988026823b04cc01c40b980d6142c286809d067a4874023891100d602e2085c18f0215043e08e81dd0dda04f46f4410b8216043a08ecda9022f1bb40e2410b807e042c16184dd1b3e04a40be81c2821f073c157410b89ba176c0e740a78a16042c053810f000e24fa087c50b0a1a042c1dd8a9914da12f40878893046601ac3768111827201fa087c4f3202e201441985cf05865184087894c814f142c286810b077613cc0538a9914da405c4028833031e00fc2e782c328c21904087c1c50c06163c376813d03a5029e28585d90a1a0eec2798007031a029c61d410b821604f4285850d021e1bb4141921d0451043e067921d0a81042e28686f30dd2077415c8201022208f206dc0db000e2f1c06d80070286) (ReplayFast.packedGroup 6 0x81c184401d808241e408c801d00de0294019401d89a202ba005d0790016037400e806880df0464037856920ce1a7489e815880df1a8403d401d803a002c06e907900fe07da00ec00b003901060209079009a0374037807f882a08b4140406f8082013406e9079003a07dc034c0c700dd007606e907900d2031c00e406981ba01ac0444041809a037403f804101260222020c04d01ba010483c801f00d101fe02680dd008241e420a81848083013406e9079008202240498415080e0a040f1828505120a2c0358061002607cc2ca851901fe040c04d807f028a04242ce8eb4812701ac0fb4089a0f2111406c4041809a022483c8041082a024c29a943307c20462020c04d008203762b780dc81b30a0c0c8804901b105fe0978309053a13f20bec093009203ca0b9c29d061105be099813d050615bc07941698c660cba0aec0f50001055e1108639029101760e7805c829704dc0304143852609fa09bc12d00b900ce3338012800f001c0194131800e077208cc00705dd045e003826c822b001c4a4409f800e027a089c00709250436003860e8217001c4d04101800e424a073c007112d01960038064819b001c53540c1800e2a6205bc00714dd02d60038a9e8167001c53440ab800e29b204ec00714e902160038aa480f3001c44c4071800e2252031c0071405008e2b581b8802f006403c40118032005c011801104b641e435081c4802300440d380228023008c008800709920bba011c017004605bc0dd90790385008e003801105de008c0a181650821008e0308169067a005c00880190166063c009802301a2070c020d07900dd008e003806105de01cc165802304a2075425040238d520b8200bc50d02d2008c00b80410182018c00c81f92ada41e42f780d104ce018405982e1059602b2031c37d023e05a400b806303120104360850d02d2008c0608013003207e4ab690790a6217bc3178084802f1a84011850d02d20cf4129809c8023004403881a320ba052c0ca86c1002e05a400780ab086603c4b1140ab802e035a04ec0c12815005e00b801102d20064007809d09ce1b0c36086bd03a641740a580ab03b203440c781f305fa1e22055c09d0d86004482e800d0ae61a440ac409d832a01c63508010802f00440b480190d461a7c348868f0346417400a800d02b207640688109025a02d2008c169067a1aac007801702de0bcc0a5850d02d206242708c950876018c00c8011010e047c1be80130962045c08e80f1036a070c073812d0af2099c27e40118a1a05a40388b25001e005c0b782f30296003400a818909c2325421d833d003202ac018809d02b200442c581c301a207cc33381f902120c22055c00d002a05a419e86a9003202ac2bb806103860344084807305d202ce2ca80ad831e004a055c00705de05a400c807b0af2111403580a500250216133805e80f70f2c16d407984aa099c011406f803e0a0a034c22b0321019e316945680b700240d680da809f08ac004404b85120a02020c4d909d60cfa01ec1ad0011001e01e8115039e018402e82b917422004874806b0026001c00c807701b6129401386fd13ba0404394805b00121ac403d807906b2044c0f287f105e9001e01e8115039e018402e801f05722e844058761021a04640568f4b0fce09f40ea814702220d54028855507021f448328007061e08ac945825e800f2e8440090cb097a13ec08a80070012064c35c81ab2336053c06d87470e2900f6030803d008204b4037827c808301a43c1800710a61374042835d0e8201840be80db007a009c4a1801f01ee01043c08bc3016e081c0bf80670f9e0b8ca0592eb18750106003808501b600f4013801f00d21e0c42984dd019a0104027804b178612043e78c3a8083018413c82e3062e02da01ec0690f061474055835d22ce214c3a084dd09d213bc0ce810b007a0104118831500ee04da055c0ab027202ca085c17d000e0d7428e89430f0202dcab08f24816702ac00f8080815702140348783025a4f3c0038061025a017403580ab03aa250c144829705260a3c08286890fb2010401582810e5204a408881ed0e3e17cc0c1408580d21e0c89f80b680d304c403481b3039e001c4a185df187602cc040801901b6065c01582ff00d6004c39485cd0986015c0c68173030226fc43885090d6a149404283148167001c09880690bbe30ec0d981cf032e0bfc0ab801f03aa042c855807d007a43841578509016630ba0abc1b302a3073c04041318366073c013827d00c2043602e806f003d041e03b813081bb104c049408180c20176040827d00ba0aac10882948103020402e845a81b3025c9b54081aade011a02ec04700aa55bc02e829b0606041a02ec055008e04fc040805c80ab015402ec30302a1015602385850536015409f80bd0221015602380d928f61aa4023c295035200de0cc8157008e4a3c2b88055006e0a6c497813e80ab09740a8404782ae066402384fd054e0a740714047808e055c0cc805504b6054202ac0550082004c0ab827f055e017414a829b0472043413b80f4808f0a5415e82bf006e05740098097008e07ac06e415782ae0a520ccc2950606055e155821300a105561a8800882a30c1c0714107854a038e20e8261001102f614181b90aca152a053c2ff032e23b2050c29704fd01b603a93370b2a200c5be8aad220a)))) (q (q (ReplayFast.packedGroup 6 0xb62c78172802b00b42b780a0802704b4030806f0126020c061803b002618b406080e100ce10fa009c0930106030c28c803b0056005434380ed02da05c41a287ab0692035c0278013096101beaf98082807704b4041803b2be61e0a01dc08300c200540b8803b27da01bc042402b803200ac06d401d8106000c06180988023036c00c8003240a027c08c806102d62ab43e380b4801b0044006801c81ab075c00840d382ae004204ac0950021024e00680930021020e008800d010501b60368010805b003401640898022003404440218022003401040d183b60042067c3770021021e008800d010d032e006811681930454008407f801a01fc008407b801a01ec008407780ee0042063c00d11b903063fa801080d301a400840bd97560042000c001002102e61a78010816b51bc00840b386fe004202fc00d00be0042028c011001a0142026c00d009a0042058c011001a23d2025c00d00960042057c011001a4d72056c637002102a61658010814f0b2400840a58c0e0042051c5cb0021028600690910021027e00683ba810300340d0407d8c760042039c5950021016e00680b28047008c00840418c82004201fc00d014500de00685a080570034008807f03e9006e0788098802f1aec359805a802b0b1c030401389ce13a401b4011802200fc0a54011807e02040088139004e02a40c380ad0026073c06d907901ee1adc00a8017010a144c04f80c10a2a053c8e584dd0901005e35b84f91652322405a84bd0986500c33b91cb09ba23aa00ac6b705ca02dc25e85130e6e472c055867709ba066c0b14011839e03dc023400d808204b4015807301ae003400d8041025a0184008826704aa005c06993990d52005492d807d193e42aa00ac061002a025e148828f051a0adc071407380c2010403981d5025a09f204ac6310a95024e31881f6810718c40f6400981060022044c6310669008631880f28027008400940878c62090a03fc631031901ee318842880ef18c4089406fa8420022035c435001101a6318810c800318c400040658d0a002202fc6312b810166467800880ab06fc00440518c625072026c6312821012e3189412809345cc004404786a60022021c1bd001100e63618008806f0bd4004403385e20022011c6310e51004609b8040801b006c02080110be6003401b837d00460184039806b050609fc0f8829b006605da01bc00d003600442f980370546028201bc01b000600dc01c800d002217cc1ef871f053e050a01bc01b0026003400885f300c200dc2b585750442165406b86ae806f012c141400d8086006c00885f3006e0a0c035800d0d5200aa006c01b002217cc009803705060a04145800c806f00dc021c01b000600442f987790082472c0d240378022006c00185f300c215ac01b825107ea0d54157805704be00d409840118022010c023806b00920a4c14b804d005603f4191404d808e01ac02180ee8093011c0358041008601240f980610026010c020804d022207ba026c0430036000c1fa823906aa0abc028808b0b26042a024c0610026047c1f4809b0b2a152c02840478102010e096804080730044394401b8072006c0218041004e032408c80cf0cb6004c16282b503d2018201cc01b00860a0c33580268037009c02080430836054c251803901aa025400d886d2755010e03b8040805300a4083802a8073010406a8097083600e2020c0410276009c00f404180c2010402180468083021c0f58013014a01040268003026604f40938139008607ac04383f5002605d4174838904de0d0c1da80650116014c3a8874d0e6641943ab804904fe09642e490af01d608942d9873e8093014c009825d00be0a740fe838480830134001813d024e04e4099804303d6004c043830901960a74024817501be0e24137838300820d0a026c139004d01260ba86370235010e008804301a2007c04380db0092160405e81eb0022036c02480e9010d012602180d1000607ac02483df28aa1b44394804c80931b440f5804906560136000813900550126354944e808711fc0248043050604bc01340498276009a022c167043d010e2b28045035e049405840418116079a019c0590211009614884cc803b02cc06689eb01390036028816900ad002e0d28ead12323b247848eb9065234ca001c061000605340a39079001a0054096800a801b002c00181e1001a01ac1478291051a0074096811d038e05ec2768141087e07b200ec003021e047400581a5014d003683c8003028e053406f400b801a000c0a3814d001641e403080159d6a077c690400d803e0184005907900a9002e83c8133027a0a0c00180f5010e05bc00586e7038205340a3830904120c0c0af400b8006051c0ae4003a0f2002c0068133027a111414180150cb6000a00ac133027a0a0c06e804d00290036096800b801641e4006801d00920dcc012401d81ba06441408135082a4daa006c22b00190056141856f02fa46640ad400d803a00cc009800d01ba11ac00a907900820a14144828b003e07dc0f980610212101c90f8519013605e4257859c8083003406e9079088a0a0c044906702fd00ce83c8020803b41e400e8049008600cc0dc806b017100ce00e802580860094230801e804b010c0249079088a04fc0fb80fb270100760f1800b20f20374012801d088a03641419067025e) (ReplayFast.packedGroup 5 0xdaa002c00d0002036c03f80230016001408c868300390016012800101b6008c005802900fe098c010854f0ade046403f82630b921a0c00e800500fa20b441b87e911d200d41c482e107060ccc05382a3000e09ba01ac05b016e4ce4976812b09162e1c066401d802602ac2618485006a0072022c2f7064100a613c8029002600ee005812f03a100a613c811901b6008c34180010156130c0068485005204bc01ac0bf025a0f82014c00b03a1003603f8002801701fc02f800b009602c4062400b80be16d42dd85470aca014403f85c901b60254354887900520ae4134801f0026003406181112b060a3c082800a8053014402f85bb0b6a151c2b286a910f201842d5802300fe036c00080210cba41e438a8149014e01dc0388079013a19fc33c80e50a7e1504052880f011a1c3a011c0610002008c02d80a705aa005401240238002008c354820a804700d405380a90052000401182db0572021c054804d00a2001413c857110f5008e05b80db0046027480480b300e604ac0664035800200d403f82d505b60dec134820f05a500d603f80350076095c0968096807701fc00f8034805b004c016403580020b52016d019016d00a6058804b0002082c16a82d30d5200b416d402781aa016a012c07f003d000601280010d4a009c00e801e804b1a8401288e50d4a0464030840d06060112012c6a10002572c01480250d260592014c07f0051009635086a52b9600d40578061004a011201ac6a10d4a00d405080ce806b000400786a50d4219dc29d8879003e0ae406d8061002a004c0518503013a003435983ef0da6213c419804100e6030c00e8121087d000601a807f0ada0284000928f01890006350808911ca000201ac6a50d42034c02b401d8126007200ac01300b5001e0458006800b001400a802d8432018200ac02d000a02b499481391d5200b409c85bb002a4ca4751829d005a04e4002807f04c64ca401d8e99006a366201dd329005a04e40918e14805b0014056807f2652095c01d8003005a09ca01dc005015a01fc131932904ae163c001803b00a60a7469b80671a2234ec6808d35006b00d44bc810080cf163c47c80671afe387c8df8e2280cf25dc3a1874520f61d3c08080ba80a702b479f8d3f1c4a370401a821d12ee5164080403b80fe4ca412b812706120aa4754400580fe4ca412b82b500fe098c00282570076341409c8d9e807701fc12b800504c6000c6f283b704364e840298d81024e367a002c03b0aae4ca403f82570b1e000c06f827102ea0d6c00280068077155c994807f04ae163c01d808b000e01cc06b83130632024409488ec807701fc12b81230469)) (q (ReplayFast.packedGroup 4 0x1404e8721000a46ac04e4005800a001c09680b7039e12f497f87ff10061fa486a8b7d0016018402386bb017a033442984ed02564844004400b800a038407c80b90199002603983bc800f0014003806301ce02dc27b84bd25fe49443ff815520a2002400680db0086002c0c580e128fd003600284bd25fe028c581400b82aa006401c804300aa013c26e84ed0066026c0d8833f0b8e1e22004c70500d2020c0658019003e0542003c005016e12f497f87ff002e57cc05e80cc800b016c0028011001200fc00280db227e001a004c0070012031c00280db007a034409580808013031c0368060800f031c01b90c7006e001406d8007009200fa003c00501b6001c04f81550011001e80f87ff0056004c9e2884d2a72180c070801f00b1001636880018002036c01380db000201840538057224a01ea000c0db000201fc011800b000a15c41348007286e41e438a806100ee0034181848304e20734170400d80ee046418d82f905d5001e3418118800b001c006803b001a01fc13c804f000a002c011804d02320f2c0178045070500360128007800a172403080a9008220dc474802d0029001608c80db00461a0c00280ad001601fc000800d003a001c03f801f0569001e03f8683003a0bec17b8021000e009418d4021804a0baa003c0bf0606) (q (ReplayFast.packedGroup 3 0x1406480750255000e003800300c205c400840038f06001c00e8017000600543d540038056000400d80032409006e00380170bb1001e0e7800f000e1292007c00d00c1001e000802b0006481401c811902ca006c003800f02c21b9c168826909061aa4047401b800200ac001920502ca046426e86e905a201ac030825100b9003e01580010232000c9028165001e00e400381610dce0194168803109061aa400d4007800e000200ed1bb000100460068010800b1da4002401986da001200bc1b700090056a638004802721540024011a7da0012006c0a70009002e1a480048013004c002400786761a8419f40058002) (ReplayFast.packedGroup 1 0x3c000901b10161f3400c40018002000c01e801d010a018400586bb001a007404280090026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33935 : (runProg 6 (evenMask 217) (s33935,get4 s33935 0) p33935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h30 h64 h78 h87 h91 h92 h104 h112 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u92 (R u91 Z1443 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1446 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1448 91) 92) 124)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z7828,(R u1 Z3 1)⟩,⟨(R Z959 u23 23),(R Z5062 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1966 u40 40),(R Z5716 u96 96),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2786,(R (R Z7008 u30 30) u64 64),Z2786,Z2786⟩⟩,⟨⟨(R Z190 u84 84),Z4044,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1146,(R Z5163 u78 78),Z1146,Z1146⟩,⟨Z2203,(R Z6038 u16 16),Z2203,Z2203⟩,⟨Z2964,(R Z7260 u30 30),Z2964,Z2964⟩⟩,⟨⟨(R u87 Z343 87),Z4344,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u92 (R u91 Z1387 91) 92),Z5284,(R u92 (R u91 Z1387 91) 92),(R u92 (R u91 Z1387 91) 92)⟩,⟨(R u45 Z2336 45),Z6716,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,(R (R Z7391 u16 16) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4751 u78 78),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1754,Z5460,Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z6889,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3467,(R Z7597 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1063 u23 23),(R (R Z5082 u78 78) u84 84),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1989,Z5752,Z1989,Z1989⟩,⟨(R u87 Z2822 87),(R Z7073 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4156 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1189 87),(R (R Z5183 u78 78) u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2226 107),(R Z6242 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R (R Z7298 u16 16) u30 30),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z385,(R Z4454 u90 90),Z385,Z385⟩,⟨Z1498,Z5309,Z1498,Z1498⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6765 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u124 Z3291 124),(R Z7425 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4771 u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1784,Z5498,Z1784,Z1784⟩,⟨(R Z2654 u60 60),(R Z6921 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3525,Z7636,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R (R Z5116 u78 78) u90 90),Z1101,Z1101⟩,⟨(R u104 Z2076 104),(R (R Z5779 u96 96) u112 112),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7179 u16 16) u30 30),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z271,Z4196,Z271,Z271⟩,⟨Z1215,(R Z5209 u90 90),Z1215,Z1215⟩,⟨(R u107 Z2270 107),(R Z6314 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3139 109),(R Z7325 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z406,(R Z4568 u96 96),Z406,Z406⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R (R Z5347 u84 84) u90 90) u112 112),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2514 113),(R Z6792 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,(R Z7473 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z758,Z4809,Z758,Z758⟩,⟨(R u104 Z1864 104),(R (R Z5611 u90 90) u96 96),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2720 113),Z6943,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3613,Z7678,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3910 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1130,(R Z5144 u78 78),Z1130,Z1130⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5830 u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u104 Z2883 104),(R Z7218 u30 30),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z300,Z4240,Z300,Z300⟩,⟨Z1243,Z5260,Z1243,Z1243⟩,⟨(R u109 Z2320 109),(R Z6446 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3188,(R Z7351 u16 16),Z3188,Z3188⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4652,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u91 Z1617 91),(R Z5384 u84 84),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2531 49),(R Z6830 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3399,(R Z7532 u30 30),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4864 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,(R (R Z5638 u90 90) u112 112),Z1887,Z1887⟩,⟨Z2769,Z6971,Z2769,Z2769⟩,⟨Z3654,(R Z7772 u30 30),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7848 u64 64),(R u65 Z19 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5067 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u104 Z1972 104),Z5728,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2793,Z7029,Z2793,Z2793⟩⟩,⟨⟨Z194,(R (R Z4126 u78 78) u84 84),Z194,Z194⟩,⟨(R u87 Z1177 87),(R (R Z5167 u78 78) u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2210 43),Z6050,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z2973 124),(R Z7271 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z353,(R Z4428 u90 90),Z353,Z353⟩,⟨(R u92 (R u91 Z1392 91) 92),(R Z5293 u112 112),(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,⟨(R u109 Z2360 109),Z6724,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3232 u64 64),(R (R Z7396 u16 16) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4757 u78 78),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1769,(R Z5466 u96 96),Z1769,Z1769⟩,⟨(R u113 Z2614 113),Z6902,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3495,(R Z7602 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1068 u23 23),(R (R Z5087 u78 78) u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2012,(R Z5759 u96 96),Z2012,Z2012⟩,⟨(R u87 Z2831 87),(R Z7098 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z251,(R Z4168 u78 78),Z251,Z251⟩,⟨(R u87 Z1193 87),(R Z5189 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2232 107),(R (R Z6258 u16 16) u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7304 u16 16),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u104 Z389 104),Z4524,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1507,(R (R Z5317 u84 84) u96 96),Z1507,Z1507⟩,⟨(R u49 Z2490 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7433 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R Z693 u16 16),Z4778,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1818 107),Z5505,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2677 u84 84),(R Z6928 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3547,Z7641,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z5120 u78 78) u90 90),Z1108,Z1108⟩,⟨(R u104 Z2082 104),(R Z5785 u96 96),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2870,(R Z7185 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z277,(R Z4214 u96 96),Z277,Z277⟩,⟨Z1219,Z5218,Z1219,Z1219⟩,⟨(R u45 Z2300 45),(R Z6348 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3147 109),(R (R Z7331 u16 16) u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4576 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1576,(R Z5367 u84 84),Z1576,Z1576⟩,⟨(R u113 Z2518 113),Z6802,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,(R Z7485 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z775,(R (R Z4833 u90 90) u112 112),Z775,Z775⟩,⟨(R u104 Z1870 104),(R (R Z5616 u90 90) u96 96),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2734,Z6947,Z2734,Z2734⟩,⟨Z3617,(R Z7684 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,⟨Z1134,(R (R Z5149 u78 78) u96 96),Z1134,Z1134⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5845 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2888,(R Z7229 u30 30),Z2888,Z2888⟩⟩,⟨⟨(R Z321 u23 23),(R Z4254 u84 84),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1278 u27 27),Z5264,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2324 109),(R Z6532 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3196,(R (R Z7365 u16 16) u30 30),Z3196,Z3196⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4676 u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5403 u84 84) u112 112),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R Z6851 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3434,(R (R Z7538 u30 30) u64 64),Z3434,Z3434⟩⟩,⟨⟨Z894,Z4879,Z894,Z894⟩,⟨(R u109 Z1918 109),(R (R Z5643 u90 90) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2774,Z6978,Z2774,Z2774⟩,⟨Z3680,(R Z7779 u30 30),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,(R Z5072 u78 78),Z995,Z995⟩,⟨Z1979,Z5739,Z1979,Z1979⟩,⟨(R Z2809 u23 23),(R Z7035 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4146 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1181 87),(R Z5172 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2216 43),Z6118,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2984 124),Z7288,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z365,(R (R Z4432 u90 90) u96 96),Z365,Z365⟩,⟨Z1477,(R Z5298 u112 112),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6733,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3239,Z7406,Z3239,Z3239⟩⟩,⟨⟨(R u45 Z627 45),(R Z4761 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1774,(R Z5471 u96 96),Z1774,Z1774⟩,⟨Z2640,Z6910,Z2640,Z2640⟩,⟨Z3501,(R Z7617 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5093 u78 78),Z1077,Z1077⟩,⟨(R Z2020 u40 40),(R Z5764 u96 96),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2840,(R Z7140 u30 30),Z2840,Z2840⟩⟩,⟨⟨Z261,(R (R Z4172 u78 78) u112 112),Z261,Z261⟩,⟨(R u87 Z1197 87),(R Z5197 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6274 u16 16),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3105,(R Z7308 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z393,Z4532,Z393,Z393⟩,⟨Z1514,(R Z5321 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2506 113),(R Z6777 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,(R Z7453 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4784 u84 84),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1833,(R Z5602 u90 90),Z1833,Z1833⟩,⟨(R u49 Z2694 49),Z6932,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3559,(R Z7656 u30 30),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨Z1122,(R (R Z5125 u78 78) u90 90),Z1122,Z1122⟩,⟨(R u104 Z2091 104),(R Z5807 u112 112),(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2875,(R Z7193 u30 30),Z2875,Z2875⟩⟩,⟨⟨Z289,Z4228,Z289,Z289⟩,⟨(R Z1223 u23 23),(R Z5239 u90 90),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 Z2311 45),Z6406,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3158,(R Z7336 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z460 12),Z4592,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z5373 u84 84) u96 96),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u49 Z2523 49),(R Z6809 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,Z7497,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4849 u96 96),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u104 Z1876 104),(R Z5621 u90 90),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2754,Z6959,Z2754,Z2754⟩,⟨Z3632,(R (R Z7704 u30 30) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3998 u90 90),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1138,(R (R Z5153 u78 78) u96 96),Z1138,Z1138⟩,⟨Z2177,Z5859,Z2177,Z2177⟩,⟨(R u113 Z2928 113),Z7235,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4276 u84 84) u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1293 91),(R Z5269 u96 96),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 Z2328 109),(R Z6596 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3200,(R (R (R Z7369 u16 16) u30 30) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4694 u112 112),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5433 u90 90) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,(R Z7569 u30 30),Z3454,Z3454⟩⟩,⟨⟨Z928,Z4893,Z928,Z928⟩,⟨(R u109 Z1931 109),(R Z5649 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2778,Z6988,Z2778,Z2778⟩,⟨Z3708,(R Z7789 u30 30),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1002,Z1002⟩,⟨(R u104 Z1984 104),(R Z5745 u112 112),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u87 Z2817 87),(R (R Z7059 u16 16) u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4151 u78 78) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1185 87),(R (R Z5178 u78 78) u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2221 43),(R Z6232 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3011 43),(R Z7293 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4446 u90 90),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1493,(R Z5303 u112 112),Z1493,Z1493⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6755 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3260 u123 123),(R Z7414 u30 30),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4766 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1779,Z5482,Z1779,Z1779⟩,⟨(R Z2650 u60 60),(R Z6917 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3519,(R Z7629 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z5097 u78 78) u112 112),Z1095,Z1095⟩,⟨(R u104 Z2032 104),(R Z5772 u96 96),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2853,(R Z7173 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z267,(R Z4184 u78 78),Z267,Z267⟩,⟨Z1201,(R Z5202 u84 84),Z1201,Z1201⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6288 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u45 Z3117 45),(R (R Z7319 u16 16) u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u104 Z397 104),Z4552,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1518,(R Z5326 u84 84),Z1518,Z1518⟩,⟨(R u113 Z2510 113),(R Z6784 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z7458 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R Z747 u16 16),(R Z4795 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1858 u40 40),(R Z5607 u90 90),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2713 113),(R Z6937 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3591,(R Z7666 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1126,(R Z5140 u78 78),Z1126,Z1126⟩,⟨(R (R u104 Z2099 104) u112 112),Z5824,(R (R u104 Z2099 104) u112 112),(R (R u104 Z2099 104) u112 112)⟩,⟨Z2879,Z7203,Z2879,Z2879⟩⟩,⟨⟨Z296,(R Z4233 u112 112),Z296,Z296⟩,⟨Z1227,(R Z5243 u90 90),Z1227,Z1227⟩,⟨(R u109 Z2315 109),Z6430,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7341 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z472 12),Z4628,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u87 Z1613 87),(R (R (R Z5377 u84 84) u96 96) u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2527 49),Z6824,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3388,Z7508,Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4858,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u104 Z1880 104),(R Z5631 u90 90),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2760,Z6966,Z2760,Z2760⟩,⟨Z3639,(R Z7729 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z174,Z4016,Z174,Z174⟩,⟨Z1142,(R Z5158 u78 78),Z1142,Z1142⟩,⟨Z2199,(R Z5868 u112 112),Z2199,Z2199⟩,⟨Z2952,Z7244,Z2952,Z2952⟩⟩,⟨⟨Z335,(R Z4308 u84 84),Z335,Z335⟩,⟨Z1317,(R Z5275 u96 96),Z1317,Z1317⟩,⟨(R u45 Z2332 45),(R Z6706 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,(R Z7379 u16 16),Z3205,Z3205⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4708 u112 112),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1731,(R Z5454 u96 96),Z1731,Z1731⟩,⟨Z2574,(R Z6880 u64 64),Z2574,Z2574⟩,⟨Z3460,Z7576,Z3460,Z3460⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4900,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1950,(R Z5711 u96 96),Z1950,Z1950⟩,⟨Z2782,(R Z7004 u30 30),Z2782,Z2782⟩,⟨Z3733,(R (R Z7793 u30 30) u64 64),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7829 u64 64),(R u1 Z4 1)⟩,⟨(R Z960 u27 27),(R (R Z5063 u78 78) u96 96),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1967 u40 40),(R Z5720 u112 112),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2787,Z7018,Z2787,Z2787⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4048,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1147,(R Z5164 u78 78),Z1147,Z1147⟩,⟨Z2204,(R Z6040 u16 16),Z2204,Z2204⟩,⟨Z2965,(R Z7261 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u87 Z345 87),Z4356,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u92 (R u91 Z1388 91) 92),Z5286,(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,⟨(R u45 Z2337 45),Z6718,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3210,(R Z7392 u16 16),Z3210,Z3210⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4752 u78 78) u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R Z6892 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3488,(R Z7598 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1064 u23 23),(R (R (R Z5083 u78 78) u84 84) u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1994,(R Z5753 u96 96),Z1994,Z1994⟩,⟨(R u87 Z2823 87),Z7075,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z244,(R Z4160 u78 78),Z244,Z244⟩,⟨(R u87 Z1190 87),(R (R Z5185 u78 78) u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2227 107),(R Z6244 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3092 124),(R Z7300 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4456 u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1500,Z5312,Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6766 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3292,Z7429,Z3292,Z3292⟩⟩,⟨⟨(R u109 Z664 109),Z4773,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1789 43),(R Z5499 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2659 124),(R (R Z6923 u16 16) u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3528,Z7638,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R (R (R Z5117 u78 78) u90 90) u96 96),Z1102,Z1102⟩,⟨(R u104 Z2078 104),(R (R Z5781 u96 96) u112 112),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2867,(R Z7180 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z272,(R Z4202 u90 90),Z272,Z272⟩,⟨Z1216,(R Z5212 u96 96),Z1216,Z1216⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6316 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3141 109),(R Z7327 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4570 u96 96) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R Z5350 u84 84) u90 90),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2515 113),Z6794,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,Z7480,Z3351,Z3351⟩⟩,⟨⟨Z772,Z4811,Z772,Z772⟩,⟨Z1866,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1866,Z1866⟩,⟨(R u113 Z2725 113),Z6944,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3614,Z7680,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3930,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,(R Z5146 u78 78),Z1131,Z1131⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5831 u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2884,Z7223,Z2884,Z2884⟩⟩,⟨⟨Z309,Z4246,Z309,Z309⟩,⟨(R (R Z1253 u84 84) u96 96),Z5261,(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u109 Z2321 109),(R Z6458 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3189,(R (R Z7352 u16 16) u64 64),Z3189,Z3189⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4656 u112 112),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u87 Z1618 87),(R Z5391 u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2532 49),Z6835,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3418,(R Z7534 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4866 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,(R Z5639 u90 90),Z1890,Z1890⟩,⟨Z2770,(R Z6973 u30 30),Z2770,Z2770⟩,⟨Z3672,(R (R Z7775 u30 30) u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z7850 u64 64),(R u65 Z20 65)⟩,⟨Z990,(R (R Z5068 u78 78) u112 112),Z990,Z990⟩,⟨(R u104 Z1973 104),Z5731,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2795,(R Z7030 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4128 u78 78) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1178 87),(R Z5168 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2212 43),(R Z6066 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2975 124),Z7274,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z354,(R (R Z4429 u90 90) u96 96),Z354,Z354⟩,⟨(R u92 (R u91 Z1394 91) 92),Z5294,(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,⟨(R u109 Z2361 109),Z6727,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3234 u64 64),(R (R Z7397 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4758 u78 78) u96 96),Z618,Z618⟩,⟨Z1770,(R Z5467 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z6904,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R Z7603 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1070 87),(R (R Z5089 u78 78) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2015,(R Z5761 u96 96),Z2015,Z2015⟩,⟨(R u87 Z2832 87),(R Z7106 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z257,(R (R Z4169 u78 78) u112 112),Z257,Z257⟩,⟨(R u87 Z1194 87),(R Z5192 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2234 107),(R (R Z6259 u16 16) u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R Z7305 u16 16),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z390,Z4528,Z390,Z390⟩,⟨Z1509,(R Z5318 u84 84),Z1509,Z1509⟩,⟨(R u49 Z2491 49),(R Z6772 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3317,(R Z7435 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4779 u112 112),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),Z5508,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,(R Z6929 u16 16),Z2681,Z2681⟩,⟨Z3550,(R Z7652 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R (R Z5121 u78 78) u90 90),Z1111,Z1111⟩,⟨(R u104 Z2085 104),(R Z5788 u96 96),(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R u104 Z2872 104),(R Z7186 u16 16),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z283,(R Z4216 u96 96),Z283,Z283⟩,⟨Z1220,Z5220,Z1220,Z1220⟩,⟨(R u45 Z2301 45),Z6350,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3150 109),(R Z7332 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4582 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1582,(R (R Z5368 u84 84) u112 112),Z1582,Z1582⟩,⟨(R u113 Z2520 113),Z6803,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3359,(R Z7488 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z776,(R Z4834 u90 90),Z776,Z776⟩,⟨Z1873,(R Z5617 u90 90),Z1873,Z1873⟩,⟨Z2748,(R Z6950 u30 30),Z2748,Z2748⟩,⟨Z3618,Z7685,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3983,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1135,(R (R Z5150 u78 78) u96 96),Z1135,Z1135⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5853 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),Z7231,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4256 u84 84),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1279,Z5266,Z1279,Z1279⟩,⟨(R u109 Z2325 109),(R Z6569 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3197,(R (R Z7366 u16 16) u30 30),Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4680,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5408 u84 84) u112 112),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6852 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3439,Z7558,Z3439,Z3439⟩⟩,⟨⟨Z906,(R Z4889 u112 112),Z906,Z906⟩,⟨(R u109 Z1924 109),(R (R Z5645 u90 90) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2775,Z6980,Z2775,Z2775⟩,⟨Z3684,(R (R Z7781 u30 30) u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z996,(R (R Z5073 u78 78) u84 84),Z996,Z996⟩,⟨(R u104 Z1981 104),Z5741,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R Z2810 u23 23),(R Z7036 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4148 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1182 87),(R (R Z5173 u78 78) u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2217 43),(R Z6170 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2986 124),(R Z7289 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4440 u90 90),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1489 u30 30),Z5299,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6739 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3241,Z7408,Z3241,Z3241⟩⟩,⟨⟨(R u45 Z628 45),(R Z4762 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1775,Z5473,Z1775,Z1775⟩,⟨Z2641,Z6912,Z2641,Z2641⟩,⟨Z3505,Z7623,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1082 87),(R Z5094 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z2021 u40 40),(R Z5767 u96 96),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2841,(R Z7141 u30 30),Z2841,Z2841⟩⟩,⟨⟨Z262,(R Z4174 u78 78),Z262,Z262⟩,⟨(R u87 Z1198 87),(R (R Z5198 u84 84) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2242,(R Z6278 u16 16),Z2242,Z2242⟩,⟨(R u45 Z3108 45),(R (R Z7311 u16 16) u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4536 u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1515,(R (R Z5322 u84 84) u112 112),Z1515,Z1515⟩,⟨(R u113 Z2507 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3322,(R Z7454 u30 30),Z3322,Z3322⟩⟩,⟨⟨Z724,(R (R Z4789 u84 84) u96 96),Z724,Z724⟩,⟨Z1837,(R (R Z5603 u90 90) u112 112),Z1837,Z1837⟩,⟨(R u49 Z2700 49),Z6933,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3564,(R Z7657 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1123,(R (R Z5126 u78 78) u90 90),Z1123,Z1123⟩,⟨(R u104 Z2094 104),(R Z5809 u112 112),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R u104 Z2876 104),Z7195,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z292,Z4229,Z292,Z292⟩,⟨(R Z1224 u23 23),(R Z5240 u90 90),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 Z2312 45),(R Z6414 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3179 u64 64),(R Z7338 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z469,Z4600,Z469,Z469⟩,⟨(R u91 Z1610 91),(R (R Z5374 u84 84) u96 96),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2524 49),Z6814,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,Z7501,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z828 u76 76) u96 96) u112 112),Z4853,(R (R (R Z828 u76 76) u96 96) u112 112),(R (R (R Z828 u76 76) u96 96) u112 112)⟩,⟨Z1877,(R Z5626 u90 90),Z1877,Z1877⟩,⟨Z2757,Z6960,Z2757,Z2757⟩,⟨Z3633,Z7714,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,(R Z4000 u90 90),Z160,Z160⟩,⟨Z1139,(R (R Z5155 u78 78) u96 96),Z1139,Z1139⟩,⟨Z2178,Z5862,Z2178,Z2178⟩,⟨(R u113 Z2937 113),Z7236,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z331,(R Z4280 u84 84),Z331,Z331⟩,⟨(R Z1305 u90 90),(R Z5271 u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2329,(R (R Z6598 u30 30) u64 64),Z2329,Z2329⟩,⟨Z3201,(R Z7373 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4696 u112 112),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5438 u90 90) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6868 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,Z7571,Z3455,Z3455⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z4894 u112 112),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1939,(R Z5652 u90 90),Z1939,Z1939⟩,⟨Z2779,(R Z6991 u64 64),Z2779,Z2779⟩,⟨Z3710,(R (R Z7790 u30 30) u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R (R Z5079 u78 78) u84 84),Z1005,Z1005⟩,⟨(R u104 Z1985 104),(R Z5746 u112 112),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2818,(R Z7064 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4152 u78 78) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1186 87),(R Z5179 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2222 43),(R Z6234 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),(R Z7294 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z380,(R Z4447 u90 90),Z380,Z380⟩,⟨Z1494,(R Z5305 u112 112),Z1494,Z1494⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6760,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3261,Z7419,Z3261,Z3261⟩⟩,⟨⟨(R u109 Z657 109),(R Z4767 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1780,(R Z5483 u112 112),Z1780,Z1780⟩,⟨Z2651,(R Z6918 u16 16),Z2651,Z2651⟩,⟨Z3521,(R Z7631 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R Z5098 u78 78),Z1096,Z1096⟩,⟨Z2038,(R (R Z5774 u96 96) u112 112),Z2038,Z2038⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7175 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z268,(R Z4186 u78 78),Z268,Z268⟩,⟨Z1212,(R (R Z5203 u84 84) u112 112),Z1212,Z1212⟩,⟨(R u43 Z2247 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3121 45),(R Z7320 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u104 Z398 104),(R Z4556 u96 96),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1554,(R (R (R Z5342 u84 84) u90 90) u96 96),Z1554,Z1554⟩,⟨(R u113 Z2511 113),Z6786,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R Z7459 u30 30),Z3326,Z3326⟩⟩,⟨⟨(R Z748 u16 16),Z4802,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1859 u40 40),(R (R Z5608 u90 90) u96 96),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2714 113),Z6939,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3606,Z7669,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R Z5141 u78 78),Z1127,Z1127⟩,⟨(R (R u104 Z2100 104) u112 112),Z5826,(R (R u104 Z2100 104) u112 112),(R (R u104 Z2100 104) u112 112)⟩,⟨(R u104 Z2880 104),(R Z7206 u30 30),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4234 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1230 87),(R Z5245 u90 90),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u109 Z2316 109),Z6434,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7342 u16 16) u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4636,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1614,(R (R Z5378 u84 84) u96 96),Z1614,Z1614⟩,⟨(R u49 Z2528 49),Z6825,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3392,Z7510,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4859 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1881 104),(R Z5632 u90 90),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2762,Z6967,Z2762,Z2762⟩,⟨Z3641,(R Z7731 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z180,Z4020,Z180,Z180⟩,⟨Z1143,(R Z5159 u78 78),Z1143,Z1143⟩,⟨Z2200,Z5978,Z2200,Z2200⟩,⟨Z2953,(R Z7247 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u87 Z336 87),(R Z4312 u84 84),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1327,(R Z5276 u96 96),Z1327,Z1327⟩,⟨(R u45 Z2333 45),(R Z6710 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3206,(R (R Z7382 u16 16) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u107 Z556 107),Z4716,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1742,Z5455,Z1742,Z1742⟩,⟨(R u49 Z2576 49),(R Z6883 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,(R Z7577 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5057 u78 78) u84 84),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1962,(R (R Z5712 u96 96) u112 112),Z1962,Z1962⟩,⟨Z2783,(R Z7005 u30 30),Z2783,Z2783⟩,⟨Z3735,(R (R Z7795 u30 30) u64 64),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R Z7831 u64 64),(R u1 Z8 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R Z5064 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R Z1969 u40 40),Z5726,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2790,(R Z7021 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4122 u78 78),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u87 Z1175 87),(R Z5165 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2205,Z6042,Z2205,Z2205⟩,⟨(R Z2970 u60 60),(R Z7263 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u87 Z346 87),Z4368,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u92 (R u91 Z1389 91) 92),(R Z5287 u112 112),(R u92 (R u91 Z1389 91) 92),(R u92 (R u91 Z1389 91) 92)⟩,⟨(R u45 Z2338 45),Z6719,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,(R Z7393 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4753 u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1756,(R Z5464 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6897,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3489,(R Z7600 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),(R (R Z5084 u78 78) u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1996,(R Z5754 u96 96),Z1996,Z1996⟩,⟨(R u87 Z2828 87),Z7079,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z247,(R Z4164 u78 78),Z247,Z247⟩,⟨(R u87 Z1191 87),(R (R Z5186 u78 78) u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2228 107),(R Z6252 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7302 u16 16),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z387,(R Z4516 u96 96),Z387,Z387⟩,⟨Z1503,(R (R Z5314 u84 84) u90 90),Z1503,Z1503⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6767 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u124 Z3295 124),Z7430,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4774 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1801 43),(R Z5501 u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u124 Z2665 124),(R Z6925 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3545,Z7639,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R (R Z5118 u78 78) u90 90),Z1105,Z1105⟩,⟨(R u104 Z2079 104),(R (R Z5782 u96 96) u112 112),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2868,(R Z7183 u16 16),Z2868,Z2868⟩⟩,⟨⟨Z273,(R Z4204 u90 90),Z273,Z273⟩,⟨Z1217,Z5213,Z1217,Z1217⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6334,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3143 109),(R Z7328 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4572 u96 96) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1572,(R (R Z5351 u84 84) u90 90),Z1572,Z1572⟩,⟨(R u113 Z2516 113),(R Z6797 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R Z7482 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z773,(R (R Z4828 u90 90) u96 96),Z773,Z773⟩,⟨Z1867,(R (R Z5613 u90 90) u96 96),Z1867,Z1867⟩,⟨(R u113 Z2726 113),(R Z6945 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3615,(R Z7681 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3978 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R Z5147 u78 78),Z1132,Z1132⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5838 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u104 Z2885 104),(R Z7226 u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z315,Z4248,Z315,Z315⟩,⟨Z1254,Z5262,Z1254,Z1254⟩,⟨(R u109 Z2322 109),(R Z6460 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3193,(R (R Z7362 u16 16) u30 30),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4668,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5392 u84 84) u112 112),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2549 113),(R Z6838 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3432,(R Z7535 u30 30),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4867 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5641 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2771,Z6975,Z2771,Z2771⟩,⟨Z3675,(R Z7777 u30 30),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R Z7851 u64 64),(R u65 Z21 65)⟩,⟨Z992,(R Z5069 u78 78),Z992,Z992⟩,⟨Z1975,(R Z5733 u112 112),Z1975,Z1975⟩,⟨Z2801,Z7032,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z200 1),(R Z4132 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1179 87),(R Z5170 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2213 43),(R Z6068 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2978,(R Z7277 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z356,(R (R Z4430 u90 90) u96 96),Z356,Z356⟩,⟨(R (R u91 Z1412 91) u123 123),Z5296,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u109 Z2363 109),(R Z6730 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3235 u64 64),Z7399,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4759 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1771,(R (R Z5468 u96 96) u112 112),Z1771,Z1771⟩,⟨(R Z2626 u123 123),Z6905,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3498,(R (R Z7604 u30 30) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1071 87),(R Z5091 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2017 u40 40),(R Z5762 u96 96),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u87 Z2833 87),(R Z7109 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z258,(R (R Z4170 u78 78) u112 112),Z258,Z258⟩,⟨(R u87 Z1195 87),(R Z5193 u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2235 107),(R (R Z6260 u16 16) u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (R Z7306 u16 16) u64 64),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z391,Z4529,Z391,Z391⟩,⟨Z1510,(R Z5319 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2495 49),(R Z6774 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3318,Z7440,Z3318,Z3318⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4780,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),(R (R Z5598 u90 90) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R Z6930 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3553,(R Z7653 u30 30),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R (R Z5122 u78 78) u90 90) u112 112),Z1114,Z1114⟩,⟨(R u104 Z2087 104),(R Z5791 u112 112),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2873,(R (R Z7187 u16 16) u64 64),Z2873,Z2873⟩⟩,⟨⟨Z285,Z4220,Z285,Z285⟩,⟨Z1221,(R Z5236 u90 90),Z1221,Z1221⟩,⟨(R u45 Z2309 45),(R Z6398 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3151 109),(R (R Z7334 u16 16) u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4584 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1588,(R Z5371 u84 84),Z1588,Z1588⟩,⟨(R u113 Z2521 113),(R Z6805 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,Z7489,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R Z4836 u90 90),(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,⟨(R u104 Z1874 104),(R Z5619 u90 90),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2749,Z6955,Z2749,Z2749⟩,⟨Z3619,(R Z7700 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3984,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1136,(R (R Z5151 u78 78) u96 96),Z1136,Z1136⟩,⟨Z2155,(R Z5855 u112 112),Z2155,Z2155⟩,⟨Z2916,Z7233,Z2916,Z2916⟩⟩,⟨⟨(R Z324 u23 23),(R Z4272 u84 84),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1280 u27 27),Z5267,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u109 Z2326 109),(R Z6586 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3198,(R (R Z7367 u16 16) u30 30),Z3198,Z3198⟩⟩,⟨⟨Z512,Z4688,Z512,Z512⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5410 u84 84) u112 112),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6853 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,(R Z7563 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z907,Z4890,Z907,Z907⟩,⟨(R u109 Z1925 109),(R (R Z5646 u90 90) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2776,(R Z6981 u64 64),Z2776,Z2776⟩,⟨Z3686,(R Z7787 u30 30),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R (R (R Z5075 u78 78) u84 84) u90 90),Z999,Z999⟩,⟨(R u104 Z1982 104),Z5742,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R Z2813 u23 23),(R Z7053 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4149 u78 78) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1183 87),(R Z5174 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2218 43),Z6182,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2989,(R Z7291 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4444 u90 90),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1490 u30 30),Z5301,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6748 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3246,(R Z7410 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4763 u78 78) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1777,(R Z5476 u112 112),Z1777,Z1777⟩,⟨Z2647,Z6913,Z2647,Z2647⟩,⟨Z3506,(R Z7626 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1083 87),(R Z5095 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u104 Z2028 104),(R (R Z5769 u96 96) u112 112),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2844,(R (R Z7144 u30 30) u64 64),Z2844,Z2844⟩⟩,⟨⟨Z263,(R Z4176 u78 78),Z263,Z263⟩,⟨(R u87 Z1199 87),(R Z5200 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2243 43),(R Z6280 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3111 45),(R Z7315 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u104 Z395 104),Z4540,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1516,(R Z5323 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2508 113),Z6779,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,(R Z7456 u30 30),Z3323,Z3323⟩⟩,⟨⟨Z738,(R Z4793 u84 84),Z738,Z738⟩,⟨Z1841,(R Z5604 u90 90),Z1841,Z1841⟩,⟨(R u113 Z2708 113),Z6934,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3566,(R Z7658 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,(R (R Z5138 u78 78) u96 96),Z1124,Z1124⟩,⟨(R (R u104 Z2096 104) u112 112),(R Z5810 u112 112),(R (R u104 Z2096 104) u112 112),(R (R u104 Z2096 104) u112 112)⟩,⟨Z2877,Z7198,Z2877,Z2877⟩⟩,⟨⟨(R Z294 u78 78),Z4231,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1225 u23 23),(R Z5241 u90 90),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u109 Z2313 109),(R Z6416 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7339 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z470 12),Z4616,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u91 Z1611 91),(R (R Z5375 u84 84) u96 96),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u49 Z2525 49),Z6818,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3380,(R Z7503 u30 30),Z3380,Z3380⟩⟩,⟨⟨(R (R (R (R Z829 u76 76) u78 78) u96 96) u112 112),(R Z4854 u112 112),(R (R (R (R Z829 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z829 u76 76) u78 78) u96 96) u112 112)⟩,⟨Z1878,(R (R Z5627 u90 90) u112 112),Z1878,Z1878⟩,⟨Z2758,(R Z6962 u30 30),Z2758,Z2758⟩,⟨Z3635,(R Z7726 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4008,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1140,(R (R Z5156 u78 78) u96 96),Z1140,Z1140⟩,⟨Z2196,(R Z5864 u112 112),Z2196,Z2196⟩,⟨(R Z2942 u123 123),(R Z7237 u64 64),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4284 u84 84),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1315,(R (R Z5272 u96 96) u112 112),Z1315,Z1315⟩,⟨(R u45 Z2330 45),(R (R Z6600 u30 30) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3202,(R Z7374 u16 16),Z3202,Z3202⟩⟩,⟨⟨(R u43 Z525 43),(R Z4702 u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5441 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),Z6875,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,Z7573,Z3456,Z3456⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z4896 u112 112),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1943,(R Z5709 u96 96),Z1943,Z1943⟩,⟨Z2780,(R Z7001 u30 30),Z2780,Z2780⟩,⟨Z3713,(R Z7791 u30 30),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,(R (R Z5080 u78 78) u84 84),Z1008,Z1008⟩,⟨Z1986,Z5748,Z1986,Z1986⟩,⟨(R u87 Z2820 87),(R (R Z7067 u16 16) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4153 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1187 87),(R Z5181 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2223 43),(R Z6236 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3089 124),(R Z7295 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z381,(R Z4448 u90 90),Z381,Z381⟩,⟨Z1495,(R Z5306 u112 112),Z1495,Z1495⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6763 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3262 u123 123),(R Z7422 u64 64),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4768 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1781,Z5492,Z1781,Z1781⟩,⟨(R Z2652 u60 60),(R Z6919 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3522,(R Z7632 u64 64),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,(R Z5100 u78 78),Z1098,Z1098⟩,⟨Z2041,(R Z5775 u96 96),Z2041,Z2041⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7176 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z269,(R Z4188 u78 78),Z269,Z269⟩,⟨Z1213,(R Z5206 u84 84),Z1213,Z1213⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6298,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u109 Z3134 109),(R Z7321 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u104 Z399 104),(R Z4560 u96 96),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R Z5344 u84 84) u90 90),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2512 113),Z6788,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R (R Z7460 u30 30) u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z749 u16 16),(R Z4803 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1862 u40 40),(R (R Z5609 u90 90) u96 96),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2718 113),Z6941,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3608,Z7671,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R Z5142 u78 78),Z1128,Z1128⟩,⟨(R (R u104 Z2101 104) u112 112),Z5827,(R (R u104 Z2101 104) u112 112),(R (R u104 Z2101 104) u112 112)⟩,⟨Z2881,(R Z7214 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R Z298 u78 78),(R Z4235 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1231 87),(R Z5246 u90 90),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 Z2317 109),Z6438,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3185,(R (R Z7344 u16 16) u30 30),Z3185,Z3185⟩⟩,⟨⟨Z478,Z4644,Z478,Z478⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z5380 u84 84) u96 96),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u49 Z2529 49),Z6827,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3393,(R Z7511 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4862 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1882 104),(R (R Z5633 u90 90) u112 112),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2764,Z6969,Z2764,Z2764⟩,⟨Z3652,(R Z7732 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4032 u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1144,(R (R Z5160 u78 78) u112 112),Z1144,Z1144⟩,⟨Z2201,(R Z6026 u64 64),Z2201,Z2201⟩,⟨Z2956,(R Z7257 u30 30),Z2956,Z2956⟩⟩,⟨⟨(R u87 Z340 87),Z4336,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1328 u28 28) u30 30),Z5278,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u45 Z2334 45),(R Z6712 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,(R Z7388 u16 16),Z3207,Z3207⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4720,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1743,Z5458,Z1743,Z1743⟩,⟨(R u49 Z2579 49),(R Z6885 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,Z7584,Z3464,Z3464⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5058 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z1964 u40 40),(R Z5713 u96 96),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2784,(R Z7006 u30 30),Z2784,Z2784⟩,⟨Z3756,(R (R Z7796 u30 30) u64 64),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7845 u64 64),(R u1 Z18 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z5065 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u104 Z1970 104),(R Z5727 u112 112),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2792,Z7027,Z2792,Z2792⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4124 u78 78),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u87 Z1176 87),(R Z5166 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2206,Z6044,Z2206,Z2206⟩,⟨Z2971,(R (R Z7264 u30 30) u64 64),Z2971,Z2971⟩⟩,⟨⟨Z348,(R Z4426 u90 90),Z348,Z348⟩,⟨(R u92 (R u91 Z1391 91) 92),Z5288,(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,⟨(R u45 Z2339 45),(R Z6722 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3226,(R (R Z7394 u16 16) u64 64),Z3226,Z3226⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4755 u78 78) u90 90),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1768,(R Z5465 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2613 113),(R Z6901 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3491,(R Z7601 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨Z1067,(R (R Z5086 u78 78) u84 84),Z1067,Z1067⟩,⟨Z2008,(R (R Z5756 u96 96) u112 112),Z2008,Z2008⟩,⟨(R u87 Z2829 87),(R Z7086 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z249,(R Z4166 u78 78),Z249,Z249⟩,⟨(R u87 Z1192 87),(R Z5188 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2230 107),(R (R Z6257 u16 16) u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z7303 u16 16),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u104 Z388 104),Z4520,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1506,(R Z5316 u84 84),Z1506,Z1506⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6768 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u124 Z3301 124),Z7432,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4776,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),(R Z5502 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2671 124),(R Z6927 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3546,Z7640,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5119 u78 78) u90 90),Z1107,Z1107⟩,⟨(R u104 Z2081 104),(R Z5784 u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 Z2869 104),(R Z7184 u16 16),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z276,Z4212,Z276,Z276⟩,⟨Z1218,(R Z5217 u112 112),Z1218,Z1218⟩,⟨(R u45 Z2299 45),(R Z6346 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3145 109),(R Z7330 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4574 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1575,(R (R Z5363 u84 84) u96 96),Z1575,Z1575⟩,⟨(R u113 Z2517 113),Z6801,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,Z7484,Z3353,Z3353⟩⟩,⟨⟨Z774,(R Z4830 u90 90),Z774,Z774⟩,⟨(R u104 Z1869 104),(R (R Z5615 u90 90) u96 96),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2731,Z6946,Z2731,Z2731⟩,⟨Z3616,Z7683,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,(R Z3980 u78 78),Z139,Z139⟩,⟨Z1133,(R (R Z5148 u78 78) u96 96),Z1133,Z1133⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5843 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u104 Z2886 104),Z7227,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z318,Z4252,Z318,Z318⟩,⟨(R Z1275 u27 27),(R Z5263 u112 112),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 Z2323 109),(R Z6500 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,(R (R Z7363 u16 16) u30 30),Z3195,Z3195⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4672,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5398 u84 84) u112 112),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6848 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3433,(R Z7537 u30 30),Z3433,Z3433⟩⟩,⟨⟨Z883,Z4870,Z883,Z883⟩,⟨(R u45 Z1899 45),(R Z5642 u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2773,Z6977,Z2773,Z2773⟩,⟨Z3677,(R Z7778 u30 30),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,(R Z7852 u64 64),(R u65 Z22 65)⟩,⟨Z993,(R Z5071 u78 78),Z993,Z993⟩,⟨Z1976,(R Z5738 u112 112),Z1976,Z1976⟩,⟨Z2804,(R Z7033 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4140 u78 78) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1180 87),(R Z5171 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2214 43),(R Z6098 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2983 124),(R Z7286 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z359,(R (R Z4431 u90 90) u96 96),Z359,Z359⟩,⟨Z1466,Z5297,Z1466,Z1466⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6732 u16 16),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3236 u64 64),(R Z7402 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4760 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1772,(R Z5469 u96 96),Z1772,Z1772⟩,⟨Z2628,(R Z6908 u30 30),Z2628,Z2628⟩,⟨Z3500,Z7614,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1072 87),(R (R Z5092 u78 78) u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2018 u40 40),(R (R Z5763 u96 96) u112 112),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2834,(R Z7138 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z260,(R (R Z4171 u78 78) u112 112),Z260,Z260⟩,⟨(R u87 Z1196 87),(R (R Z5195 u84 84) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2239 107),(R Z6266 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7307 u16 16),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u104 Z392 104),Z4531,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1513,(R Z5320 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2505 49),(R Z6775 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R Z7443 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z696 u30 30),Z4782,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1828 107),(R Z5600 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3557,(R Z7655 u30 30),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1121 u30 30),(R (R Z5123 u78 78) u90 90),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u104 Z2088 104),(R Z5802 u112 112),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u104 Z2874 104),Z7190,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z286,Z4224,Z286,Z286⟩,⟨(R Z1222 u23 23),(R (R Z5237 u90 90) u96 96),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 Z2310 45),Z6402,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3153,(R Z7335 u16 16),Z3153,Z3153⟩⟩,⟨⟨Z459,(R Z4588 u96 96),Z459,Z459⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5372 u84 84),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨Z2522,Z6806,Z2522,Z2522⟩,⟨Z3373,(R Z7492 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R Z826 u76 76) u78 78) u96 96) u112 112),(R Z4837 u90 90),(R (R (R (R Z826 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z826 u76 76) u78 78) u96 96) u112 112)⟩,⟨(R u104 Z1875 104),(R (R Z5620 u90 90) u112 112),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2750,(R Z6958 u64 64),Z2750,Z2750⟩,⟨Z3620,(R Z7703 u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3992,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1137,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1137,Z1137⟩,⟨Z2175,(R Z5856 u112 112),Z2175,Z2175⟩,⟨(R u113 Z2924 113),Z7234,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z328,(R (R Z4274 u84 84) u96 96),Z328,Z328⟩,⟨(R u91 Z1292 91),(R Z5268 u96 96),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 Z2327 109),(R Z6588 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3199,(R (R Z7368 u16 16) u30 30),Z3199,Z3199⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4692,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1678,(R (R Z5411 u84 84) u112 112),Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R Z6854 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,Z7567,Z3452,Z3452⟩⟩,⟨⟨Z908,Z4892,Z908,Z908⟩,⟨(R u109 Z1930 109),(R Z5648 u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2777,Z6987,Z2777,Z2777⟩,⟨Z3688,(R Z7788 u30 30),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,(R (R Z5077 u78 78) u84 84),Z1001,Z1001⟩,⟨(R u104 Z1983 104),(R Z5743 u112 112),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2815,(R Z7056 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4150 u78 78) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1184 87),(R Z5176 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2219 43),(R Z6230 u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2997 u90 90),(R Z7292 u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4445 u90 90),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1491 u30 30),Z5302,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6752,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3258 u123 123),Z7411,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4764 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1778,Z5480,Z1778,Z1778⟩,⟨(R Z2649 u60 60),(R Z6916 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3517,Z7628,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1093,(R Z5096 u78 78),Z1093,Z1093⟩,⟨(R u104 Z2029 104),(R Z5770 u96 96),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2847,(R Z7169 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z264,(R Z4182 u78 78),Z264,Z264⟩,⟨(R u87 Z1200 87),(R Z5201 u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2244 43),(R Z6286 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3115 45),(R Z7316 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z396,Z4548,Z396,Z396⟩,⟨Z1517,(R Z5325 u84 84),Z1517,Z1517⟩,⟨(R u113 Z2509 113),Z6781,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3324,(R Z7457 u30 30),Z3324,Z3324⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4794 u84 84) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1853,(R Z5606 u90 90),Z1853,Z1853⟩,⟨(R u113 Z2712 113),Z6935,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3589,(R (R Z7659 u30 30) u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1125,(R Z5139 u78 78),Z1125,Z1125⟩,⟨(R (R u104 Z2097 104) u112 112),(R Z5823 u112 112),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,⟨(R u104 Z2878 104),(R Z7201 u64 64),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z295 u78 78),Z4232,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1226 u23 23),(R (R Z5242 u90 90) u112 112),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u109 Z2314 109),Z6422,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7340 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z471 12),Z4620,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u87 Z1612 87),(R (R Z5376 u84 84) u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2526 49),(R Z6820 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3382,Z7507,Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4855,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1879,(R Z5628 u90 90),Z1879,Z1879⟩,⟨Z2759,Z6964,Z2759,Z2759⟩,⟨Z3637,Z7728,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z164,(R Z4012 u96 96),Z164,Z164⟩,⟨Z1141,(R Z5157 u78 78),Z1141,Z1141⟩,⟨Z2197,(R Z5865 u112 112),Z2197,Z2197⟩,⟨Z2946,(R Z7239 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z334 87),(R Z4300 u84 84),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1316,(R Z5273 u96 96),Z1316,Z1316⟩,⟨(R u45 Z2331 45),(R Z6652 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3204,(R (R Z7376 u16 16) u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u107 Z551 107),(R Z4704 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5442 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),Z6879,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,Z7574,Z3458,Z3458⟩⟩,⟨⟨(R Z932 u84 84),(R Z4897 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1949,(R Z5710 u96 96),Z1949,Z1949⟩,⟨Z2781,(R Z7002 u30 30),Z2781,Z2781⟩,⟨Z3715,(R Z7792 u30 30),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3811,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R (R Z5081 u78 78) u84 84),Z1042,Z1042⟩,⟨Z1988,Z5749,Z1988,Z1988⟩,⟨Z2821,Z7068,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z237 65),(R Z4155 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1188 87),(R Z5182 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2224 43),(R Z6238 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3090 124),(R Z7296 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4452 u90 90) u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1497,Z5308,Z1497,Z1497⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6764 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3263 u123 123),Z7423,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u109 Z660 109),Z4769,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1782,(R Z5494 u112 112),Z1782,Z1782⟩,⟨(R Z2653 u60 60),(R Z6920 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3524,(R Z7634 u30 30),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,(R Z5101 u78 78),Z1099,Z1099⟩,⟨Z2048,(R Z5777 u96 96),Z2048,Z2048⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7177 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z270,(R Z4192 u84 84),Z270,Z270⟩,⟨Z1214,(R Z5207 u84 84),Z1214,Z1214⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6302,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u109 Z3137 109),(R (R Z7323 u16 16) u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z400,(R Z4564 u96 96),Z400,Z400⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R Z5346 u84 84) u90 90),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2513 113),Z6790,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,Z7471,Z3337,Z3337⟩⟩,⟨⟨Z752,Z4807,Z752,Z752⟩,⟨(R Z1863 u40 40),(R (R Z5610 u90 90) u96 96),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2719 113),Z6942,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3609,(R Z7672 u64 64),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R (R Z5143 u78 78) u112 112),Z1129,Z1129⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5828 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u104 Z2882 104),Z7215,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4236 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1237 87),(R Z5258 u96 96),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 Z2319 109),Z6442,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3186,(R Z7349 u16 16),Z3186,Z3186⟩⟩,⟨⟨Z484,Z4648,Z484,Z484⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R Z5381 u84 84) u96 96),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u49 Z2530 49),(R Z6828 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3395,(R Z7531 u30 30),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4863 u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1883,(R Z5634 u90 90),Z1883,Z1883⟩,⟨Z2768,(R Z6970 u64 64),Z2768,Z2768⟩,⟨Z3653,(R Z7771 u30 30),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4036,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1145,(R Z5161 u78 78),Z1145,Z1145⟩,⟨Z2202,(R Z6037 u16 16),Z2202,Z2202⟩,⟨Z2963,(R Z7258 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R u87 Z342 87),Z4340,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5280 u112 112),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u45 Z2335 45),(R Z6715 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,(R Z7389 u16 16),Z3208,Z3208⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4732,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1746,(R Z5459 u112 112),Z1746,Z1746⟩,⟨(R u49 Z2588 49),Z6886,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,(R Z7587 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z5060 u78 78) u90 90),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R Z1965 u40 40),(R Z5715 u96 96),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2785,(R Z7007 u30 30),Z2785,Z2785⟩,⟨Z3758,(R Z7826 u64 64),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33935 ok33935)
