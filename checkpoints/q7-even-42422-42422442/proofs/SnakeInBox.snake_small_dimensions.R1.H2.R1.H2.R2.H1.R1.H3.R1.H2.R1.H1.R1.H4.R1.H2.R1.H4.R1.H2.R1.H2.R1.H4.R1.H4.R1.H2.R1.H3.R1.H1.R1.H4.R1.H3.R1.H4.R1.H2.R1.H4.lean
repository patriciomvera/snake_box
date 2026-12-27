import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s25593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841536971112478) (lf 57349) (lf 57349)) (node (lf 12416589961) (lf 7822284278442500816950) (lf 12416589961) (lf 12416589961)) (node (lf 112713566560397) (lf 8781713125362212110384) (lf 112713566560397) (lf 112713566560397)) (lf 1974385)) (node (node (lf 2885787659) (lf 1080973872671359048) (lf 2885787659) (lf 2885787659)) (node (lf 16174686381) (lf 8265069196502723313736) (lf 16174686381) (lf 16174686381)) (lf 2023635) (lf 2056315)) (node (node (lf 1745045) (lf 7527136356769936703512) (lf 1745045) (lf 1745045)) (node (lf 12953526425) (lf 140751649718314) (lf 12953526425) (lf 12953526425)) (lf 123709823844512) (lf 3408159)) (node (node (lf 10551960982613777399822) (lf 7600977379558972555294) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 801734202898137130) (lf 581699) (lf 581699)) (lf 132506789404873) (lf 3490145))) (node (node (node (lf 1597579) (lf 123156845822019) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 9298077847537477845046) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071970524325265550) (lf 8781505966376422457404) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132507057856689)) (node (node (lf 11610988677) (lf 1080977171206242382) (lf 11610988677) (lf 11610988677)) (node (lf 12013838485) (lf 8265096220299510841420) (lf 12013838485) (lf 12013838485)) (lf 8120901657) (lf 9445872513900345131228)) (node (node (lf 12282159239) (lf 8855355973274968883224) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 882793497022201864) (lf 16980123837) (lf 16980123837)) (lf 1892547) (lf 3195179)) (node (node (lf 15100813465) (lf 9298167906335885885470) (lf 15100813465) (lf 15100813465)) (node (lf 7822338331541218279556) (lf 846774597218435122) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726059) (lf 3244399))) (node (node (node (lf 13221568645) (lf 927848737836482614) (lf 13221568645) (lf 13221568645)) (node (lf 11879669927) (lf 7600959383852160712768) (lf 11879669927) (lf 11879669927)) (node (lf 794697) (lf 1153055660864077932) (lf 794697) (lf 794697)) (lf 66528306159701)) (node (node (lf 927828394254614662) (lf 131954482544752) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675520786580) (lf 9298167936022699835476) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1810587) (lf 17249050849)) (node (node (lf 7969822190145161576596) (lf 819749700785061918) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581247) (lf 1153019370537369612) (lf 1581247) (lf 1581247)) (lf 7852564517) (lf 3350935)) (node (node (lf 1417381) (lf 1080969475228827712) (lf 1417381) (lf 1417381)) (node (lf 7047028805) (lf 1098982773421408318) (lf 7047028805) (lf 7047028805)) (lf 130307900154029) (lf 3375485))) (node (node (node (lf 11208351879) (lf 954870336271843392) (lf 11208351879) (lf 11208351879)) (node (lf 16040386703) (lf 9298086860234290741312) (lf 16040386703) (lf 16040386703)) (lf 134704470204565) (lf 8121147507)) (node (node (lf 7748434236364146507923) (lf 918828892184739864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 116011631378500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305037) (lf 3547567)) (node (node (lf 12684845197) (lf 9297978755151535980574) (lf 12684845197) (lf 12684845197)) (node (lf 1441187618913452080) (lf 846764700808478740) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7047274535) (lf 3375445)) (node (node (lf 11879637157) (lf 1080977171810222158) (lf 11879637157) (lf 11879637157)) (node (lf 5302231115) (lf 8707664936990316838954) (lf 5302231115) (lf 5302231115)) (lf 9298240007367613317292) (lf 1008895936929988632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913529518686238) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099600830600) (lf 9298023804341949300790) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062970472097464516) (lf 1153024870645727282) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7584211049)) (node (node (lf 10403029131) (lf 1135017068199903304) (lf 10403029131) (lf 10403029131)) (node (lf 7717969971) (lf 8265096218100487585864) (lf 7717969971) (lf 7717969971)) (lf 2023575) (lf 16980599019)) (node (node (lf 3691192343) (lf 864774699392434200) (lf 3691192343) (lf 3691192343)) (node (lf 4094058539) (lf 140751649865788) (lf 4094058539) (lf 4094058539)) (lf 843877) (lf 3178789)) (node (node (lf 105014166282383) (lf 918821193455861790) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 1044928582776586282) (lf 1663171) (lf 1663171)) (lf 16175145189) (lf 3178857))) (node (node (node (lf 1409359877) (lf 131952938975299) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059277) (lf 9298086854736732602422) (lf 103915460059277) (lf 103915460059277)) (node (lf 647245) (lf 8707908141265799938108) (lf 647245) (lf 647245)) (lf 1085498367919587504)) (node (node (lf 918828891447050372) (lf 1135020368882270286) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12685090965) (lf 8855446073854818779212) (lf 12685090965) (lf 12685090965)) (lf 15101272265) (lf 9445872510601273245884)) (node (node (lf 10330428896601853558792) (lf 8265069170114444247064) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091053) (lf 6936768480020026228744) (lf 16980091053) (lf 16980091053)) (lf 1925283) (lf 3211569)) (node (node (lf 319523) (lf 900819992575541302) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 846777895753318456) (lf 1630279) (lf 1630279)) (lf 15772246187) (lf 3195253))) (node (node (node (lf 13221666949) (lf 1080971125167358006) (lf 13221666949) (lf 13221666949)) (node (lf 11879637135) (lf 900825486644019264) (lf 11879637135) (lf 11879637135)) (lf 696403) (lf 13724918087124272316500)) (node (node (lf 3288457225) (lf 774706007527112728) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407855638) (lf 1080987063925211232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056395) (lf 17248821441)) (node (node (lf 1269787) (lf 954857689606422558) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 1153052355886694412) (lf 12819292319) (lf 12819292319)) (lf 15638241477) (lf 3506497)) (node (node (lf 15369347237) (lf 1008916279237279816) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147973) (lf 1099008062188847212) (lf 128106595147973) (lf 128106595147973)) (lf 139104396091597) (lf 3506557))) (node (node (node (lf 1677795335) (lf 1008913531800387648) (lf 1677795335) (lf 1677795335)) (node (lf 1071961176731369614) (lf 8855446067257749012544) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 9003002017000365523092) (lf 16577880247)) (node (node (lf 1243006692703223812) (lf 94568201519128) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136281) (lf 950352990869733412) (lf 66524279136281) (lf 66524279136281)) (lf 16980353237) (lf 3244301)) (node (node (lf 12684894349) (lf 7822284265248361283614) (lf 12684894349) (lf 12684894349)) (node (lf 141300197744817) (lf 8560136008302017871892) (lf 141300197744817) (lf 141300197744817)) (lf 16577798375) (lf 3539285)) (node (node (lf 12416589991) (lf 1080980470345105492) (lf 12416589991) (lf 12416589991)) (node (lf 13893214411) (lf 8707718980185845383210) (lf 13893214411) (lf 13893214411)) (lf 1648379043718676558) (lf 1080971123154092056)))) (node (node (node (node (lf 1335429) (lf 107212987891742) (lf 1335429) (lf 1335429)) (node (lf 1044936280432230536) (lf 8265042165009354391606) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8707854107422429315212) (lf 8707709980683172020280) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722695729)) (node (node (lf 13624270987) (lf 1008918477656555596) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 9298167929425630068808) (lf 16308920467) (lf 16308920467)) (lf 5973385289) (lf 68727329366077)) (node (node (lf 10268893331) (lf 7822320290746845429784) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751533025017882) (lf 6936606350433440595976) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 942187) (lf 3309861)) (node (node (lf 855771900802154638) (lf 927828392710619166) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681079912863791333380) (lf 828759099197292592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925227) (lf 3309929))) (node (node (node (lf 2483134469) (lf 138550008840227) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 9298113876334496874550) (lf 103915460010125) (lf 103915460010125)) (node (lf 7584096335) (lf 9003074060844199149628) (lf 7584096335) (lf 7584096335)) (lf 7852679219)) (node (node (lf 5301854223) (lf 116561319755860) (lf 5301854223) (lf 5301854223)) (node (lf 16443187349) (lf 9298239989218691383372) (lf 16443187349) (lf 16443187349)) (lf 778333) (lf 17249001711)) (node (node (lf 10330573028832560988168) (lf 8855392002071987912728) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592311) (lf 8707709954294892953608) (lf 4362592311) (lf 4362592311)) (lf 7315726437) (lf 3424567)) (node (node (lf 1368227) (lf 1008906383632629814) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 1071957877122252856) (lf 15503794375) (lf 15503794375)) (lf 68727060930637) (lf 3375481))) (node (node (node (lf 2617368583) (lf 107214598504502) (lf 2617368583) (lf 2617368583)) (node (lf 16040468623) (lf 8265060184905422045248) (lf 16040468623) (lf 16040468623)) (lf 1728659) (lf 16980549875)) (node (node (lf 106505) (lf 7600770210677578252312) (lf 106505) (lf 106505)) (node (lf 105015642841255) (lf 116009886015530) (lf 105015642841255) (lf 105015642841255)) (lf 1810525) (lf 141303419248833)) (node (node (lf 1302683) (lf 1135001674701570078) (lf 1302683) (lf 1302683)) (node (lf 35738356260913) (lf 140748226936846) (lf 35738356260913) (lf 35738356260913)) (lf 15906676901) (lf 3195205)) (node (node (lf 1324114368157466630) (lf 927853684967718988) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595131529) (lf 6936804524210208047140) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590573) (lf 107213927677976))) (node (node (node (lf 110511187370119) (lf 107215269593152) (lf 110511187370119) (lf 110511187370119)) (node (lf 167133284139057) (lf 9298239982621621616704) (lf 167133284139057) (lf 167133284139057)) (lf 679959) (lf 66528440393833)) (node (node (lf 1220755) (lf 7527091320773662916632) (lf 1220755) (lf 1220755)) (node (lf 1405189058732695576) (lf 950360687853895722) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 2072797) (lf 3293461)) (node (node (lf 990879889287708812) (lf 9298023791147809767454) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 141300197695649) (lf 792723705108496420) (lf 141300197695649) (lf 141300197695649)) (lf 9076870068535266164902) (lf 3539287)) (node (node (lf 15637880999) (lf 123156846018656) (lf 15637880999) (lf 15637880999)) (node (lf 13893197963) (lf 7231970450385677025328) (lf 13893197963) (lf 13893197963)) (lf 16175194319) (lf 94568940027934)))) (node (node (node (node (lf 1335431) (lf 107214598930486) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 7822338321638029361206) (lf 11611234443) (lf 11611234443)) (node (lf 130855776895174) (lf 1153055657374416952) (lf 130855776895174) (lf 130855776895174)) (lf 141303419363565)) (node (node (lf 1207006482449645572) (lf 112163273244748) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443187379) (lf 7822347340931912024140) (lf 16443187379) (lf 16443187379)) (lf 8120967257) (lf 14020088513050138345532)) (node (node (lf 10671546515) (lf 9298059816646293913624) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 1152999579059339272) (lf 1548349) (lf 1548349)) (lf 1990885) (lf 3227943)) (node (node (lf 15100813471) (lf 954849990474891294) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853765) (lf 1044931881311469616) (lf 117111478853765) (lf 117111478853765)) (lf 7449960491) (lf 3244397))) (node (node (node (lf 4630814725) (lf 900819991971561526) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 1080963974181027894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 630857) (lf 1153051260133146692) (lf 630857) (lf 630857)) (lf 16846315699)) (node (node (lf 10671480967) (lf 123158389522528) (lf 10671480967) (lf 10671480967)) (node (lf 846777896962130068) (lf 1080977168320561230) (lf 846777896962130068) (lf 846777896962130068)) (lf 104576584825608356753915930) (lf 140754267521214)) (node (node (lf 101715631349897) (lf 1008889887468552216) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575607) (lf 1152999579327774732) (lf 12953575607) (lf 12953575607)) (lf 7852630117) (lf 3309881)) (node (node (lf 160531180961796) (lf 900825490133680192) (lf 160531180961796) (lf 160531180961796)) (node (lf 57729259987013) (lf 1062952876890751036) (lf 57729259987013) (lf 57729259987013)) (lf 13429788193594314358860) (lf 3506553))) (node (node (node (lf 10134560903) (lf 918839888039215168) (lf 10134560903) (lf 10134560903)) (node (lf 12819193999) (lf 7822347334334842257472) (lf 12819193999) (lf 12819193999)) (lf 102762089264516544363790356) (lf 16980549845)) (node (node (lf 3422724115) (lf 711652312061558808) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 950352989795991572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820749) (lf 3293443)) (node (node (lf 10671579275) (lf 7822239229252087496734) (lf 10671579275) (lf 10671579275)) (node (lf 11806208975238779568176) (lf 8707709957593427836942) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9003074085041038983332) (lf 3211591)) (node (node (lf 1892519) (lf 112161729740876) (lf 1892519) (lf 1892519)) (node (lf 8560262138234951729288) (lf 6936768496512700645414) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9298240007368016167084) (lf 900827138058944536))) (node (node (node (lf 13490135177) (lf 954873083104755784) (lf 13490135177) (lf 13490135177)) (node (lf 1581233) (lf 8855355999663247949896) (lf 1581233) (lf 1581233)) (lf 1777863) (lf 13872496543863466033208)) (node (node (lf 14295441557) (lf 8855256894083166552088) (lf 14295441557) (lf 14295441557)) (node (lf 12953526455) (lf 1044951123436044330) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 3424537)) (node (node (lf 990895282853150860) (lf 8265042151815214858270) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9445602264933595480224) (lf 140748495519780) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 66528037642313) (lf 3318163)) (node (node (lf 15637815461) (lf 138550008840312) (lf 15637815461) (lf 15637815461)) (node (lf 7315497029) (lf 1153025970023153712) (lf 7315497029) (lf 7315497029)) (lf 16040943823) (lf 864780749256523806))))) (node (node (node (node (node (lf 90117) (lf 927848736225869854) (lf 90117) (lf 90117)) (node (lf 15637881009) (lf 8265006136212335362102) (lf 15637881009) (lf 15637881009)) (node (lf 130305886871693) (lf 1153052358302613552) (lf 130305886871693) (lf 130305886871693)) (lf 62129856946281)) (node (node (lf 2885804043) (lf 1080973874818842696) (lf 2885804043) (lf 2885804043)) (node (lf 132504104607917) (lf 8855365006862502707272) (lf 132504104607917) (lf 132504104607917)) (lf 1728663) (lf 1024123)) (node (node (lf 14295408773) (lf 7822284261949826400280) (lf 14295408773) (lf 14295408773)) (node (lf 1515673) (lf 1098994319904112696) (lf 1515673) (lf 1515673)) (lf 1153045214430691488) (lf 3440927)) (node (node (lf 10551960982613777367054) (lf 7822338308443889827870) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 828755800662409258) (lf 614467) (lf 614467)) (lf 16175145191) (lf 3514795))) (node (node (node (lf 1335443) (lf 123158389948512) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 8265069186607118663734) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231113) (lf 1153025970828460092) (lf 5302231113) (lf 5302231113)) (lf 141303419347121)) (node (node (lf 13758472325) (lf 1080977173353726030) (lf 13758472325) (lf 13758472325)) (node (lf 16443138213) (lf 8855392030659290234956) (lf 16443138213) (lf 16443138213)) (lf 15101272277) (lf 9445872513900345000124)) (node (node (lf 6715326495144419672198) (lf 918817894920978456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559213) (lf 1044923083607834632) (lf 12953559213) (lf 12953559213)) (lf 1892515) (lf 3244331)) (node (node (lf 15101075617) (lf 1080950780041494558) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 855781796473192498) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846282987) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1008906383028650038) (lf 10000375941) (lf 10000375941)) (node (lf 11879669903) (lf 7822320312737077985344) (lf 11879669903) (lf 11879669903)) (lf 925769) (lf 68727329415253)) (node (node (lf 1006739465) (lf 1135039058432458864) (lf 1006739465) (lf 1006739465)) (node (lf 1499191) (lf 1080980466855444564) (lf 1499191) (lf 1499191)) (lf 1728715) (lf 17249050817)) (node (node (lf 7969822186296669536392) (lf 900814494077878302) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 8707709956493916209164) (lf 12953575583) (lf 12953575583)) (lf 6778560549) (lf 3375425)) (node (node (lf 1351813) (lf 918844286689706056) (lf 1351813) (lf 1351813)) (node (lf 4899512329) (lf 140750240350270) (lf 4899512329) (lf 4899512329)) (lf 139104396091621) (lf 3391869))) (node (node (node (lf 13355835527) (lf 1008911876090232867) (lf 13355835527) (lf 13355835527)) (node (lf 16040583311) (lf 8265096213702441074752) (lf 16040583311) (lf 16040583311)) (lf 9003002018649834406084) (lf 8121147495)) (node (node (lf 1220629) (lf 954857689203769368) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 130856044986478) (lf 1515577) (lf 1515577)) (lf 16980386013) (lf 3178761)) (node (node (lf 10805747853) (lf 7379562407478526738462) (lf 10805747853) (lf 10805747853)) (node (lf 141300197744829) (lf 855771900063236116) (lf 141300197744829) (lf 141300197744829)) (lf 7449927719) (lf 3391829)) (node (node (lf 12416508069) (lf 113261241368654) (lf 12416508069) (lf 12416508069)) (node (lf 7181295691) (lf 1153019372550635562) (lf 7181295691) (lf 7181295691)) (lf 1648379043718709350) (lf 1008889885857701912)))) (node (node (node (node (lf 1106053) (lf 1080953531370700830) (lf 1106053) (lf 1106053)) (node (lf 1044936280432230564) (lf 7527172402059630149686) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 990904631520952460) (lf 8707718984583891894322) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856913457)) (node (node (lf 11476770955) (lf 1135017070347386952) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 8855392028460266979400) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1108004269683425430) (lf 2056435)) (node (node (lf 2080563219) (lf 9298023787849274884120) (lf 2080563219) (lf 2080563219)) (node (lf 4094058523) (lf 140750105600060) (lf 4094058523) (lf 4094058523)) (lf 876645) (lf 3195173)) (node (node (lf 720663361889681550) (lf 9298077834343338311710) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1613893) (lf 1098971778305130538) (lf 1613893) (lf 1613893)) (lf 15638241481) (lf 3211625))) (node (node (node (lf 2483101701) (lf 131954482970736) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 8265096208204882935862) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510207049) (lf 9003056046445689634876) (lf 6510207049) (lf 6510207049)) (lf 1153054011731837104)) (node (node (lf 1171471) (lf 1008922875703066708) (lf 1171471) (lf 1171471)) (node (lf 16443220153) (lf 1008918474770874444) (lf 16443220153) (lf 16443220153)) (lf 15101272217) (lf 17249034487)) (node (node (lf 10330573011789929414664) (lf 8855364980474223640600) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2072765) (lf 1153018270757289992) (lf 2072765) (lf 2072765)) (lf 1990851) (lf 3162419)) (node (node (lf 352291) (lf 918834391085056054) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 855785095008075832) (lf 5302198343) (lf 5302198343)) (lf 9224444023324234301610) (lf 3277173))) (node (node (node (lf 13221798021) (lf 100063611633699) (lf 13221798021) (lf 13221798021)) (node (lf 16040468647) (lf 9298059838636526469184) (lf 16040468647) (lf 16040468647)) (lf 1745107) (lf 13724936101522781798484)) (node (node (lf 122889) (lf 7084261376612771282968) (lf 122889) (lf 122889)) (node (lf 93696104703966975552176150) (lf 9298240000213807661152) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1663131) (lf 141304224686305)) (node (node (lf 2080595987) (lf 1008900885134966814) (lf 2080595987) (lf 2080595987)) (node (lf 1564831) (lf 792721504877281294) (lf 1564831) (lf 1564831)) (lf 15638241445) (lf 3522881)) (node (node (lf 1368103) (lf 1080973873275338824) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 140753327358060) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091565) (lf 3539325))) (node (node (node (lf 4899151881) (lf 1080969474624847936) (lf 4899151881) (lf 4899151881)) (node (lf 1071961176731336846) (lf 1008911877701107776) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 778329) (lf 2023655)) (node (node (lf 1243039678052057092) (lf 1135001674298916888) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023577) (lf 950352991003951142) (lf 66524816023577) (lf 66524816023577)) (lf 1810645) (lf 3293453)) (node (node (lf 14832377997) (lf 8265006123018195828766) (lf 14832377997) (lf 14832377997)) (node (lf 141300197744801) (lf 8707709960891962720276) (lf 141300197744801) (lf 141300197744801)) (lf 15638257863) (lf 3359063)) (node (node (lf 11879637129) (lf 116559776251988) (lf 11879637129) (lf 11879637129)) (node (lf 15772262603) (lf 1153025969620500522) (lf 15772262603) (lf 15772262603)) (lf 16175194347) (lf 89620399194136)))) (node (node (node (node (lf 1597573) (lf 1134996726899245086) (lf 1597573) (lf 1597573)) (node (lf 1044936280432214152) (lf 8855337975369133785142) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1062970472097415308) (lf 1153024871048380472) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7584194609)) (node (node (lf 11476885643) (lf 1008918479804039244) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 1080973869785677896) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 8120901717) (lf 14020088513050675347548)) (node (node (lf 10671562903) (lf 8265042148516679974936) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751533024952346) (lf 1152998479547695112) (lf 11585104751533024952346) (lf 11585104751533024952346)) (lf 876611) (lf 3326245)) (node (node (lf 855771350710796430) (lf 9298086841542593069086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 846773497706807344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449976939) (lf 3342697))) (node (node (node (lf 4630618117) (lf 138550008840259) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 8855446061760190873654) (lf 130303739076749) (lf 130303739076749)) (node (lf 794703) (lf 1153051259596275772) (lf 794703) (lf 794703)) (lf 16846332147)) (node (node (lf 10671480971) (lf 1080987066810892384) (lf 10671480971) (lf 10671480971)) (node (lf 12684927125) (lf 1135019264605880396) (lf 12684927125) (lf 12684927125)) (lf 761939) (lf 17248936127)) (node (node (lf 10330573028832560971784) (lf 954846691940007960) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592287) (lf 1153024867827154952) (lf 4362592287) (lf 4362592287)) (lf 7852597349) (lf 3506487)) (node (node (lf 1400995) (lf 1080963977670688822) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 140749837697080) (lf 13490512007) (lf 13490512007)) (lf 68726792429645) (lf 3408249))) (node (node (node (lf 4764852231) (lf 1135014320695902262) (lf 4764852231) (lf 4764852231)) (node (lf 12819194023) (lf 8855355995265201438784) (lf 12819194023) (lf 12819194023)) (lf 1744981) (lf 16443662549)) (node (node (lf 401421) (lf 7822131139562495524888) (lf 401421) (lf 401421)) (node (lf 105015642841239) (lf 950352988990685192) (lf 105015642841239) (lf 105015642841239)) (lf 6510321749) (lf 1157563658807279808)) (node (node (lf 1269907) (lf 7084369466302363254814) (lf 1269907) (lf 1269907)) (node (lf 35738356228145) (lf 6936714440123032567822) (lf 35738356228145) (lf 35738356228145)) (lf 16443547845) (lf 3227973)) (node (node (lf 10847144912192639614982) (lf 954875282731991116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044953874296258756) (lf 7010609514903689986084) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 130307497500845) (lf 819744752580083736))) (node (node (node (lf 13490004103) (lf 918844288233209928) (lf 13490004103) (lf 13490004103)) (node (lf 1450157) (lf 1135012667536113728) (lf 1450157) (lf 1450157)) (lf 974871) (lf 66528306077753)) (node (node (lf 14295408787) (lf 7600878297068635340824) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 950362886877184042) (lf 12953526455) (lf 12953526455)) (lf 794719) (lf 3326229)) (node (node (lf 990895282853200020) (lf 7527172388865490616350) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 7121298999747529801888) (lf 801730904363253796) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1908841) (lf 3359067)) (node (node (lf 15637733513) (lf 1135030262943416416) (lf 15637733513) (lf 15637733513)) (node (lf 8634004080183119200394) (lf 8707709976285125509168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1974511) (lf 107213927727134)))) (node (node (node (node (lf 1597575) (lf 113262785298510) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 8265060179407863906358) (lf 15772000427) (lf 15772000427)) (node (lf 113813011087502) (lf 7231979464182001549372) (lf 113813011087502) (lf 113813011087502)) (lf 132507192107185)) (node (node (lf 11610988683) (lf 1135019267223158860) (lf 11610988683) (lf 11610988683)) (node (lf 12685041829) (lf 8265069198701746569292) (lf 12685041829) (lf 12685041829)) (lf 6510288921) (lf 14020088509751603462204)) (node (node (lf 12282159251) (lf 7600977376260437671960) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 792721504474628104) (lf 8389140541) (lf 8389140541)) (lf 1876163) (lf 3309863)) (node (node (lf 106113677910169) (lf 9298113863140357341214) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377247941) (lf 1062946279820984368) (lf 125908377247941) (lf 125908377247941)) (lf 16040960235) (lf 3309933))) (node (node (node (lf 9463472261) (lf 900827140072210486) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 9298239977124063477814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7584096333) (lf 8781713156148537688168) (lf 7584096333) (lf 7584096333)) (lf 9224480056519836713138)) (node (node (lf 113810124955783) (lf 1135030262339436640) (lf 113810124955783) (lf 113810124955783)) (node (lf 1098981675520901284) (lf 9298239990318203011150) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 1810643) (lf 140753999085758)) (node (node (lf 119309428072601) (lf 9298167903037351002136) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691372703) (lf 140748226920460) (lf 106115691372703) (lf 106115691372703)) (lf 7315693637) (lf 3359035)) (node (node (lf 160535408844834) (lf 918839888643194944) (lf 160535408844834) (lf 160535408844834)) (node (lf 40136939708425) (lf 1071960076145508412) (lf 40136939708425) (lf 40136939708425)) (lf 139104396091627) (lf 3539321))) (node (node (node (lf 11208302727) (lf 918841539252813888) (lf 11208302727) (lf 11208302727)) (node (lf 16040583339) (lf 8265069192104676802624) (lf 16040583339) (lf 16040583339)) (lf 102762974726248130400632852) (lf 16443547861)) (node (node (lf 10134659219) (lf 9297870665461944008728) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 116009483894820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369941) (lf 3318163)) (node (node (lf 10805797005) (lf 8264961087021922041886) (lf 10805797005) (lf 10805797005)) (node (lf 1441187619047702584) (lf 8781496933888400261134) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892455) (lf 3293511)) (node (node (lf 12282290311) (lf 1135019267827138636) (lf 12282290311) (lf 12282290311)) (node (lf 1044953874296258696) (lf 8707709970787567370278) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 8855504637150434525356) (lf 918841536568459288))) (node (node (node (lf 900803497552822404) (lf 954873085252239432) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1974449) (lf 918844283200045128) (lf 1974449) (lf 1974449)) (lf 2023641) (lf 113643491687329514818043960)) (node (node (lf 10268876933) (lf 819738703118647320) (lf 10268876933) (lf 10268876933)) (node (lf 106115288719513) (lf 1062965521945559082) (lf 106115288719513) (lf 106115288719513)) (lf 1585320401457348696) (lf 3490073)) (node (node (lf 1302559) (lf 8855337962174994251806) (lf 1302559) (lf 1302559)) (node (lf 9445602264933327044768) (lf 846768000148668454) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13282196226605860044900) (lf 3375457)) (node (node (lf 12416491657) (lf 7379562420672666271798) (lf 12416491657) (lf 12416491657)) (node (lf 5167947789) (lf 8707908134668730171440) (lf 5167947789) (lf 5167947789)) (lf 16040911055) (lf 878307491057238046))))) (node (node (node (node (node (lf 90119) (lf 954870333990141982) (lf 90119) (lf 90119)) (node (lf 15637815433) (lf 8855301946572114755638) (lf 15637815433) (lf 15637815433)) (node (lf 130306960629957) (lf 1153055656837546032) (lf 130306960629957) (lf 130306960629957)) (lf 7584211053)) (node (node (lf 5033287691) (lf 109962102505544) (lf 5033287691) (lf 5033287691)) (node (lf 16174817457) (lf 927851482454802504) (lf 16174817457) (lf 16174817457)) (lf 2023623) (lf 2072827)) (node (node (lf 1237015) (lf 8265006119719660945432) (lf 1237015) (lf 1237015)) (node (lf 4228358195) (lf 1062965523153518652) (lf 4228358195) (lf 4228358195)) (lf 140752589652128) (lf 3490079)) (node (node (lf 86441664369572064459407374) (lf 8265060166213724373022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 846770199171924010) (lf 1614019) (lf 1614019)) (lf 15638257865) (lf 3539297))) (node (node (node (lf 1597587) (lf 131952938975267) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 8855364996966898057270) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510207053) (lf 8560172059089269456956) (lf 6510207053) (lf 6510207053)) (lf 1153054011731837160)) (node (node (lf 112711552835717) (lf 113260637388878) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443138197) (lf 954875279242330188) (lf 16443138197) (lf 16443138197)) (lf 14564368585) (lf 9445872513899808129212)) (node (node (lf 1253401) (lf 9298077831044803428376) (lf 1253401) (lf 1253401)) (node (lf 16980123837) (lf 1062937482117349384) (lf 16980123837) (lf 16980123837)) (lf 1990891) (lf 3326251)) (node (node (lf 1008911880453079192) (lf 9298239963929923944478) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 1044932980823097394) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943819) (lf 3342703))) (node (node (node (lf 11074117765) (lf 1008913531129298998) (lf 11074117765) (lf 11074117765)) (node (lf 16040468651) (lf 8265042170506912530496) (lf 16040468651) (lf 16040468651)) (lf 925793) (lf 68727597867093)) (node (node (lf 3288457229) (lf 1135039060579942512) (lf 3288457229) (lf 3288457229)) (node (lf 31339772796967) (lf 9298239993616737894484) (lf 31339772796967) (lf 31339772796967)) (lf 2056403) (lf 17248952545)) (node (node (lf 7969822190145161576584) (lf 918828892587393054) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292319) (lf 1153024868095590412) (lf 12819292319) (lf 12819292319)) (lf 15906709733) (lf 3408193)) (node (node (lf 1876133) (lf 927851485944463432) (lf 1876133) (lf 1876133)) (node (lf 57729259970569) (lf 140750643003460) (lf 57729259970569) (lf 57729259970569)) (lf 132507057823949) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 1008911880586788928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176731369638) (lf 8855392024062220468288) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 8117540287063797563540) (lf 8121147447)) (node (node (lf 46730922074131) (lf 1008900884732313624) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558553) (lf 17181179987) (lf 35737953558553) (lf 35737953558553)) (lf 1843421) (lf 3293449)) (node (node (lf 12684894357) (lf 7527136360068471586846) (lf 12684894357) (lf 12684894357)) (node (lf 106115691389089) (lf 140748226986004) (lf 106115691389089) (lf 106115691389089)) (lf 6912794663) (lf 3424597)) (node (node (lf 11208532105) (lf 1135020367338766414) (lf 11208532105) (lf 11208532105)) (node (lf 5302214667) (lf 8707709972986590625834) (lf 5302214667) (lf 5302214667)) (lf 13503521126143666995278) (lf 1008913529116033048)))) (node (node (node (node (lf 1138821) (lf 1080971123556745246) (lf 1138821) (lf 1138821)) (node (lf 1044931881714614408) (lf 7600959378354602573878) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1062962225558880396) (lf 1153025970157371442) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584210993)) (node (node (lf 13624254603) (lf 954875282128011340) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 8855446071655795523656) (lf 12282388627) (lf 12282388627)) (lf 1777753) (lf 2056427)) (node (node (lf 2080563207) (lf 7527172385566955733016) (lf 2080563207) (lf 2080563207)) (node (lf 8254890035) (lf 5239505895649074839560) (lf 8254890035) (lf 8254890035)) (lf 876647) (lf 3227941)) (node (node (lf 855771900802187414) (lf 7822347315643144585246) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 46734412161093) (lf 140748898172970) (lf 46734412161093) (lf 46734412161093)) (lf 16175145161) (lf 3228009))) (node (node (node (lf 4630585349) (lf 11544060024) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 8855392018564662329398) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583948873) (lf 1153049060572987452) (lf 7583948873) (lf 7583948873)) (lf 1153054011731804336)) (node (node (lf 2080497675) (lf 1008922877850550356) (lf 2080497675) (lf 2080497675)) (node (lf 12416491669) (lf 9298167931624653324364) (lf 12416491669) (lf 12416491669)) (lf 14564270233) (lf 17249034479)) (node (node (lf 10330573028832560988180) (lf 927825094175735832) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16980091053) (lf 1153019370268934152) (lf 16980091053) (lf 16980091053)) (lf 1990819) (lf 3227955)) (node (node (lf 417827) (lf 927841590339813430) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 882806692772347960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941613) (lf 3309941))) (node (node (node (lf 2617319431) (lf 100066497855542) (lf 2617319431) (lf 2617319431)) (node (lf 12819243151) (lf 7600977398250670227520) (lf 12819243151) (lf 12819243151)) (lf 1728707) (lf 13724936103172250566740)) (node (node (lf 401423) (lf 7379409281792660979736) (lf 401423) (lf 401423)) (node (lf 93696104730989123407757334) (lf 1135030259722158176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2056347) (lf 141304224686273)) (node (node (lf 2080595979) (lf 1080958479173025822) (lf 2080595979) (lf 2080595979)) (node (lf 1581121) (lf 828750301896310798) (lf 1581121) (lf 1581121)) (lf 16443613413) (lf 3547567)) (node (node (lf 1324087979878400006) (lf 109962706485320) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 128107668906181) (lf 140753461575790) (lf 128107668906181) (lf 128107668906181)) (lf 132507057627309) (lf 3383707))) (node (node (node (lf 9740205143286557491204) (lf 1080971125838446656) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 9298167925027583557696) (lf 1450033) (lf 1450033)) (lf 974937) (lf 2023607)) (node (node (lf 1243039678253408260) (lf 7084369463003828371480) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1405158271937331224) (lf 950356289807319082) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 16980353229) (lf 3195157)) (node (node (lf 14832279693) (lf 8855301933377975222302) (lf 14832279693) (lf 14832279693)) (node (lf 141300197728441) (lf 1153024868632461332) (lf 141300197728441) (lf 141300197728441)) (lf 15638257831) (lf 3408215)) (node (node (lf 15637815463) (lf 1135023665873649748) (lf 15637815463) (lf 15637815463)) (node (lf 13758980235) (lf 1153019372953288752) (lf 13758980235) (lf 13758980235)) (lf 132507192090831) (lf 107212585238552)))) (node (node (node (node (lf 1138823) (lf 1135014319085289502) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 900819989085880374) (lf 1400875) (lf 1400875)) (node (lf 7449731087) (lf 1153051259327840312) (lf 7449731087) (lf 7449731087)) (lf 7584161841)) (node (node (lf 13624500363) (lf 1080976071694614604) (lf 13624500363) (lf 13624500363)) (node (lf 12685090995) (lf 9298239987019668127816) (lf 12685090995) (lf 12685090995)) (lf 5973385241) (lf 14020088513050675347516)) (node (node (lf 10268893319) (lf 8855337958876459368472) (lf 10268893319) (lf 10268893319)) (node (lf 11585104750432842235930) (lf 720654014831771656) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 106994141370981130044981282) (lf 3162407)) (node (node (lf 10805829785) (lf 8265096195010743402526) (lf 10805829785) (lf 10805829785)) (node (lf 97926681115943859833552900) (lf 855780696961564720) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315742795) (lf 3178861))) (node (node (node (lf 2483200005) (lf 138551552737404) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 1008906380142968886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 925775) (lf 1153052359107919932) (lf 925775) (lf 925775)) (lf 16443662515)) (node (node (lf 113810124955787) (lf 1080987068958376032) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443220133) (lf 8855446074954330406990) (lf 16443220133) (lf 16443220133)) (lf 1007709) (lf 140754267586798)) (node (node (lf 88520954912905) (lf 9298113859841822457880) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356211743) (lf 1153025967338799112) (lf 35738356211743) (lf 35738356211743)) (lf 7047258181) (lf 3178809)) (node (node (lf 1466531) (lf 100067101835318) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 855787294031331388) (lf 13893165191) (lf 13893165191)) (lf 13429788193594314408036) (lf 3424633))) (node (node (node (lf 4765048839) (lf 900825489529700416) (lf 4765048839) (lf 4765048839)) (node (lf 11476983951) (lf 918839885153534016) (lf 11476983951) (lf 11476983951)) (lf 64327135043605) (lf 139104664461525)) (node (node (lf 401417) (lf 8264852997332330070040) (lf 401417) (lf 401417)) (node (lf 135802505322675) (lf 950352989259120652) (lf 135802505322675) (lf 135802505322675)) (lf 6510321741) (lf 3252619)) (node (node (lf 1269899) (lf 7379517371482252951582) (lf 1269899) (lf 1269899)) (node (lf 35738222010417) (lf 6936723447322287325198) (lf 35738222010417) (lf 35738222010417)) (lf 16443547813) (lf 3293509)) (node (node (lf 1499303) (lf 1008918478260535372) (lf 1499303) (lf 1499303)) (node (lf 972888033719779464) (lf 8707709969688055742500) (lf 972888033719779464) (lf 972888033719779464)) (lf 139104127393965) (lf 878301993096364056))) (node (node (node (lf 10268778629) (lf 927851485340483656) (lf 10268778629) (lf 10268778629)) (node (lf 12953460909) (lf 7600977402648716738632) (lf 12953460909) (lf 12953460909)) (lf 103367511432038938879508502) (lf 13872496543863466164312)) (node (node (lf 10268876933) (lf 7822239225953552613400) (lf 10268876933) (lf 10268876933)) (node (lf 1515703) (lf 950363986388828202) (lf 1515703) (lf 1515703)) (lf 778319) (lf 3375385)) (node (node (lf 990895282853200012) (lf 7600959365160463040542) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9445602264933595545776) (lf 846766900637040676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 66528037642343) (lf 3391835)) (node (node (lf 12416589989) (lf 131952939040880) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 8781496952580097933360) (lf 1679437) (lf 1679437)) (lf 16175194319) (lf 819744752982736926)))) (node (node (node (node (lf 1204363) (lf 123156845821987) (lf 1204363) (lf 1204363)) (node (lf 1053936882281627786) (lf 8855355989767643299894) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130855776895118) (lf 8560145037491505184828) (lf 130855776895118) (lf 130855776895118)) (lf 141303419363561)) (node (node (lf 13758472331) (lf 954876383787122766) (lf 13758472331) (lf 13758472331)) (node (lf 12685041813) (lf 8855365009061525962828) (lf 12685041813) (lf 12685041813)) (lf 8120901705) (lf 139105067245805)) (node (node (lf 10671546503) (lf 7822338305145354944536) (lf 10671546503) (lf 10671546503)) (node (lf 12953559213) (lf 828750301493657608) (lf 12953559213) (lf 12953559213)) (lf 1876131) (lf 3326247)) (node (node (lf 123708011454623) (lf 8855446048566051340318) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 1071953479075741744) (lf 117111747289221) (lf 117111747289221)) (lf 16846266603) (lf 3342701))) (node (node (node (lf 10000343173) (lf 918834390481076278) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1135007169977974838) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 794701) (lf 1153052362060709992) (lf 794701) (lf 794701)) (lf 2007157)) (node (node (lf 13892706439) (lf 1135030264486920288) (lf 13892706439) (lf 13892706439)) (node (lf 1098981675520901268) (lf 8855446078252865290324) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 1810635) (lf 137455464202430)) (node (node (lf 6789122479188201341064) (lf 1080947481506611224) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575607) (lf 6936768482219049484300) (lf 12953575607) (lf 12953575607)) (lf 7315693605) (lf 3391803)) (node (node (lf 1315106069256880132) (lf 927847087897952320) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7047028807) (lf 140750106132540) (lf 7047028807) (lf 7047028807)) (lf 132507057873069) (lf 3187075))) (node (node (node (lf 13355786375) (lf 927847087293972544) (lf 13355786375) (lf 13355786375)) (node (lf 16040419471) (lf 8855365002464456196160) (lf 16040419471) (lf 16040419471)) (lf 102762974708232082422267924) (lf 1135041812513980628)) (node (node (lf 12013707411) (lf 819749700382408728) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 116009618112550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389369933) (lf 3326211)) (node (node (lf 12684894363) (lf 8855256897381701435422) (lf 12684894363) (lf 12684894363)) (node (lf 1441187619047702576) (lf 1153024868229808142) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449944167) (lf 3293515)) (node (node (lf 12282290311) (lf 954876382243618894) (lf 12282290311) (lf 12282290311)) (node (lf 1044953874296242312) (lf 1153024869840420902) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 9298240007368015970476) (lf 927848735823216664))) (node (node (node (lf 1138699) (lf 1008916278633300040) (lf 1138699) (lf 1138699)) (node (lf 16174817457) (lf 9298077857433082495048) (lf 16174817457) (lf 16174817457)) (lf 1777815) (lf 13872496543862660726840)) (node (node (lf 1220741) (lf 9297978751853001097240) (lf 1220741) (lf 1220741)) (node (lf 12416639129) (lf 1071972721200316458) (lf 12416639129) (lf 12416639129)) (lf 141302345441441) (lf 3522841)) (node (node (lf 10551960965571011592206) (lf 900806794946347038) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9445602263833815416992) (lf 140748629737510) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13282160193960349040712) (lf 3408225)) (node (node (lf 15637880997) (lf 7527136373262611120182) (lf 15637880997) (lf 15637880997)) (node (lf 7315496973) (lf 8781695110963702595632) (lf 7315496973) (lf 7315496973)) (lf 1958119) (lf 900809546275553310))))) (node (node (node (node (node (lf 155655) (lf 1008895937332641822) (lf 155655) (lf 155655)) (node (lf 15637880969) (lf 864791192066850870) (lf 15637880969) (lf 15637880969)) (node (lf 130305886822541) (lf 8707709977384637136946) (lf 130305886822541) (lf 130305886822541)) (lf 62129856946225)) (node (node (lf 9597722763) (lf 109964249989192) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9298086864632337252424) (lf 1466419) (lf 1466419)) (lf 1630359) (lf 16980599027)) (node (node (lf 2080579607) (lf 8855301930079440338968) (lf 2080579607) (lf 2080579607)) (node (lf 4228358187) (lf 140750105501756) (lf 4228358187) (lf 4228358187)) (lf 140752589619360) (lf 3522847)) (node (node (lf 88521357582479) (lf 8855355976573503766558) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 855777398426681386) (lf 1630403) (lf 1630403)) (lf 132506789388489) (lf 3195235))) (node (node (node (lf 7158066364012550996100) (lf 131952939393136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 927841586850152502) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583948877) (lf 1153029269363392572) (lf 7583948877) (lf 7583948877)) (lf 9445818464107210014896)) (node (node (lf 13758734477) (lf 113262784872526) (lf 13758734477) (lf 13758734477)) (node (lf 12685090981) (lf 9298113888429124780108) (lf 12685090981) (lf 12685090981)) (lf 14564368537) (lf 9335178535360133824700)) (node (node (lf 31337759285257) (lf 7822347312344609701912) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548461) (lf 140748226887688) (lf 1548461) (lf 1548461)) (lf 1925315) (lf 3178801)) (node (node (lf 303139) (lf 1134993975838441502) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 140749435043890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943787) (lf 3178869))) (node (node (node (lf 13221601413) (lf 1080963977066709046) (lf 13221601413) (lf 13221601413)) (node (lf 12819243175) (lf 8855337980866691924032) (lf 12819243175) (lf 12819243175)) (lf 1728595) (lf 66528306045013)) (node (node (lf 122893) (lf 138551552344184) (lf 122893) (lf 122893)) (node (lf 34638441930791) (lf 1135023662652391508) (lf 34638441930791) (lf 34638441930791)) (lf 1728667) (lf 17248952513)) (node (node (lf 7969822190145161560200) (lf 927836091842150430) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564855) (lf 1153025967607234572) (lf 1564855) (lf 1564855)) (lf 16443580645) (lf 3440961)) (node (node (lf 11611185285) (lf 954873083708735560) (lf 11611185285) (lf 11611185285)) (node (lf 7047028745) (lf 140753058922600) (lf 7047028745) (lf 7047028745)) (lf 132507057823917) (lf 3441021))) (node (node (node (lf 1122313) (lf 1008911876090257472) (lf 1122313) (lf 1122313)) (node (lf 1071953479747289230) (lf 9298113881832055013440) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 9003002018649834406036) (lf 2023667)) (node (node (lf 46730922074117) (lf 1080958478770372632) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524816023607) (lf 17181179999) (lf 66524816023607) (lf 66524816023607)) (lf 14832804045) (lf 3326217)) (node (node (lf 14832378005) (lf 7600923336363444011038) (lf 14832378005) (lf 14832378005)) (node (lf 141300197744825) (lf 7010609506107596963860) (lf 141300197744825) (lf 141300197744825)) (lf 16040927463) (lf 3490133)) (node (node (lf 15637733541) (lf 1008922876307046484) (lf 15637733541) (lf 15637733541)) (node (lf 99740291179273090748661770) (lf 1153024870108856362) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1648379043718709326) (lf 1080953530968047640)))) (node (node (node (node (lf 1204357) (lf 89620801847326) (lf 1204357) (lf 1204357)) (node (lf 1044936279761125512) (lf 7822320307239519846454) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1062970472097464460) (lf 7010609525898806263864) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7584194665)) (node (node (lf 11476787339) (lf 954875284275494988) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 1008916275747618888) (lf 16308953267) (lf 16308953267)) (lf 6510288981) (lf 2072701)) (node (node (lf 3691241495) (lf 7600959361861928157208) (lf 3691241495) (lf 3691241495)) (node (lf 4228276267) (lf 6493884492663606050824) (lf 4228276267) (lf 4228276267)) (lf 942183) (lf 3260709)) (node (node (lf 855771900802187406) (lf 8855364983772758523934) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 46734412128261) (lf 801737501433020464) (lf 46734412128261) (lf 46734412128261)) (lf 1080992019110461640) (lf 3260777))) (node (node (node (lf 1409392645) (lf 13087637624) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 954863184614424630) (lf 130304007577741) (lf 130304007577741)) (node (lf 647241) (lf 8781713131959281877052) (lf 647241) (lf 647241)) (lf 1153054011597586608)) (node (node (lf 2080497671) (lf 1080980471888609364) (lf 2080497671) (lf 2080497671)) (node (lf 16443187365) (lf 1080976068808933452) (lf 16443187365) (lf 16443187365)) (lf 1008925627771322520) (lf 17249034431)) (node (node (lf 84628054252196339615170568) (lf 8265096191712208519192) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564735) (lf 1153022668803866632) (lf 1564735) (lf 1564735)) (lf 8929278100447367282850) (lf 3359031)) (node (node (lf 1351843) (lf 954863188104085558) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 1062950677867495480) (lf 13893181639) (lf 13893181639)) (lf 68726792478797) (lf 3252619))) (node (node (node (lf 4764803079) (lf 100063611740214) (lf 4764803079) (lf 4764803079)) (node (lf 16040583345) (lf 7822338327135587500096) (lf 16040583345) (lf 16040583345)) (lf 1990867) (lf 139104664576213)) (node (node (lf 3288440841) (lf 7526983234382605828120) (lf 3288440841) (lf 3288440841)) (node (lf 105015777091735) (lf 1135039055815180400) (lf 105015777091735) (lf 105015777091735)) (lf 1126020867216195738) (lf 141304224555201)) (node (node (lf 253979) (lf 94568604172318) (lf 253979) (lf 253979)) (node (lf 35738356260921) (lf 855771899660582926) (lf 35738356260921) (lf 35738356260921)) (lf 15906676933) (lf 3178821)) (node (node (lf 1324114369164140578) (lf 1135017068803883080) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 119310502109321) (lf 140753864228980) (lf 119310502109321) (lf 119310502109321)) (lf 139104127590605) (lf 94568939978776))) (node (node (node (lf 10268778631) (lf 105564055994432) (lf 10268778631) (lf 10268778631)) (node (lf 7583834161) (lf 1080969471739166784) (lf 7583834161) (lf 7583834161)) (lf 729111) (lf 16577781943)) (node (node (lf 10268876947) (lf 7379517368183718068248) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058262908952) (lf 950357389318963242) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 1810637) (lf 3277077)) (node (node (lf 846764701211852940) (lf 864777997927317534) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 141300197695665) (lf 765702107344224292) (lf 141300197695665) (lf 141300197695665)) (lf 16040911015) (lf 3424599)) (node (node (lf 12416508041) (lf 1080987067414872160) (lf 12416508041) (lf 12416508041)) (node (lf 15772278987) (lf 9002839867066505691184) (lf 15772278987) (lf 15772278987)) (lf 16175194343) (lf 1135014318682636312)))) (node (node (node (node (lf 1204359) (lf 100067102187574) (lf 1204359) (lf 1204359)) (node (lf 1342130965958639626) (lf 9298059833138968330294) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405532717199) (lf 9003083065844430651448) (lf 131405532717199) (lf 131405532717199)) (lf 132507192107241)) (node (node (lf 7453250302387237781643) (lf 1080976073842098252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416606373) (lf 1135017065582624840) (lf 12416606373) (lf 12416606373)) (lf 6510288969) (lf 14020088513050675216444)) (node (node (lf 12282175639) (lf 900803496411463704) (lf 12282175639) (lf 12282175639)) (node (lf 11585104751532353863706) (lf 6493893499862860808200) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 1925349) (lf 3211559)) (node (node (lf 12953329823) (lf 8855392005370522796062) (lf 12953329823) (lf 12953329823)) (node (lf 117111747322053) (lf 882802294725836848) (lf 117111747322053) (lf 117111747322053)) (lf 7315742763) (lf 3195245))) (node (node (node (lf 4630683653) (lf 878307492667850806) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 9298167919530025418806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510190665) (lf 1153055657642852412) (lf 6510190665) (lf 6510190665)) (lf 16577880243)) (node (node (lf 13892706443) (lf 123156242038880) (lf 13892706443) (lf 13892706443)) (node (lf 16443023509) (lf 1008919574282502222) (lf 16443023509) (lf 16443023509)) (lf 761883) (lf 140754267586750)) (node (node (lf 101715094446217) (lf 8855446045267516456984) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309023) (lf 6493893502061884063756) (lf 4228309023) (lf 4228309023)) (lf 7047258149) (lf 3227961)) (node (node (lf 1351717) (lf 1135007173199233078) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1044938478381236284) (lf 1646665) (lf 1646665)) (lf 13429734148749317144652) (lf 3449251))) (node (node (node (lf 9597689991) (lf 900827140743299136) (lf 9597689991) (lf 9597689991)) (node (lf 16040419495) (lf 9298077853035035983936) (lf 16040419495) (lf 16040419495)) (lf 102762974726248130400632900) (lf 16980549861)) (node (node (lf 1204243) (lf 8855148807692109463576) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 950352989393338382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389402717) (lf 3260675)) (node (node (lf 10671579283) (lf 7527091324072197799966) (lf 10671579283) (lf 10671579283)) (node (lf 11806208975238779568176) (lf 1153018271159943182) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15369543845) (lf 3342661)) (node (node (lf 1368199) (lf 1080976072298594380) (lf 1368199) (lf 1368199)) (node (lf 1044945627757707400) (lf 1153024869706203172) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9298240007368016167116) (lf 900809545872900120))) (node (node (node (lf 110511187370117) (lf 927851487487967304) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686381) (lf 8265060189303468556360) (lf 16174686381) (lf 16174686381)) (lf 1777875) (lf 13872496543863466164280)) (node (node (lf 1253525) (lf 8264961083723387158552) (lf 1253525) (lf 1253525)) (node (lf 12416639129) (lf 950367284923760682) (lf 12416639129) (lf 12416639129)) (lf 778271) (lf 3408153)) (node (node (lf 990895282450497676) (lf 7822320294045380313118) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9445602264933595545760) (lf 1044925284241702948) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 66528037642341) (lf 3490139)) (node (node (lf 11879620745) (lf 1135039059036438640) (lf 11879620745) (lf 11879620745)) (node (lf 59928551710789) (lf 1153024870511509552) (lf 59928551710789) (lf 59928551710789)) (lf 1958123) (lf 878301993499017246)))) (node (node (node (node (lf 1335435) (lf 123156846370912) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 918834387595395126) (lf 97318390292645) (lf 97318390292645)) (node (lf 130855776862350) (lf 8707718990081450033212) (lf 130855776862350) (lf 130855776862350)) (lf 141303419347177)) (node (node (lf 112711552835723) (lf 1008919579315667022) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443220147) (lf 927853681478058060) (lf 16443220147) (lf 16443220147)) (lf 5973286937) (lf 141304224719085)) (node (node (lf 12282224791) (lf 8265060162915189489688) (lf 12282224791) (lf 12282224791)) (node (lf 1581245) (lf 846764700003172360) (lf 1581245) (lf 1581245)) (lf 1925351) (lf 3162411)) (node (node (lf 12953329817) (lf 1008893186003435550) (lf 12953329817) (lf 12953329817)) (node (lf 8412670172896167502018) (lf 140749300826160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906726091) (lf 3162479))) (node (node (node (lf 11074084997) (lf 918841538581725238) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 7527172407557188288576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 925773) (lf 1153055660595642472) (lf 925773) (lf 925773)) (lf 68727597867123)) (node (node (lf 13892837519) (lf 131952335061104) (lf 13892837519) (lf 13892837519)) (node (lf 1098981675118133396) (lf 1008922872817385556) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 2056413) (lf 17249050865)) (node (node (lf 7969714099905612644488) (lf 9298239960631389061144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575583) (lf 1153018271025725452) (lf 12953575583) (lf 12953575583)) (lf 7852564549) (lf 3522875)) (node (node (lf 1315106069256880132) (lf 1008911881190768704) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259986953) (lf 882809991307231294) (lf 57729259986953) (lf 57729259986953)) (lf 139104127639725) (lf 3219847))) (node (node (node (lf 10134610055) (lf 927848738507571264) (lf 10134610055) (lf 10134610055)) (node (lf 12819161231) (lf 927847084408291392) (lf 12819161231) (lf 12819161231)) (lf 119311307415701) (lf 2023543)) (node (node (lf 12013723795) (lf 900814493675225112) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 116009886548010) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305045) (lf 3350935)) (node (node (lf 10403094669) (lf 819742001653530654) (lf 10403094669) (lf 10403094669)) (node (lf 1441187619047669808) (lf 1153025967741452302) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7047274567) (lf 3342667)) (node (node (lf 127005875298439) (lf 1008919577772163150) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 7231916403891613597738) (lf 1663051) (lf 1663051)) (lf 9298226494919463764140) (lf 1008889885857439768))) (node (node (node (lf 1006739467) (lf 1008916280780783688) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 7822347338732888768584) (lf 12953460909) (lf 12953460909)) (lf 1728711) (lf 13872496542763149099064)) (node (node (lf 14295408773) (lf 7379562404179991855128) (lf 14295408773) (lf 14295408773)) (node (lf 1581241) (lf 1098994318964588586) (lf 1581241) (lf 1581241)) (lf 140752589652184) (lf 3359007)) (node (node (lf 10551960982613777399830) (lf 9298059819944828796958) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 792727003643379754) (lf 565315) (lf 565315)) (lf 13282196222757368004680) (lf 3440993)) (node (node (lf 15637717129) (lf 7600923349557583544374) (lf 15637717129) (lf 15637717129)) (node (lf 130305886871749) (lf 1153049059767681072) (lf 130305886871749) (lf 130305886871749)) (lf 1958095) (lf 900827138461597726))))))
set_option maxRecDepth 524288 in
private def p25593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x357a37fc4f706be1d0c3a387cd0f6e1bfc3da817f08e619f26c5c59b1a21362637f87cd0f6219f236cc0090ef21b6266cc4f719b1341632c8d049b0f041c0964d858892038c22d4d83886610f44de8d3f13751d9e1d78d1c82671e0c3b34129826611bc0944d818d96353a6bfcd270e8d118e2258462996f112c65b4d7d8e960d826bdc6bf1af317cc35c4d05889613a46824d7785d632ea65ec4f719791f0e33c82d985b21f0a65dc333020e0d6c65d8cd098b717fc62d4d6d99a61d126adc4a11ad9348e6ad86788207040c6914d7589d21a9a6b9c3e9099d35c62f986d29adf1b2417983769adb04b4658867885b31f143d942d785ae122416c4d6b8cda359a6b4c0f9022e129c0a04d678d86351a6b2c4490c8a116a233c65908cd358e18d835a9ac312ac695c11705ee34aa6afc17f1abb32ec1af4d5b98c61eca662c4f30932135c6624c85889632126acc34106e51cf63e2873c8e5f1f3439743638f6619e20a2c4e502a2044c2558c4707ba140c1b1836702ea05140b94cdb89d6336a2fbc5f71a211bee27987b10f721f343c186ff0df6060c6abc0cb026135561a08bc28ed71f343b584749a23199c335852e99af0cd466b8d109aa70a1c1644c838896320a6a8c63d0cf1353e25484fe9a9b182c33e4cd78dfe0c6c66b4d218dfe18f43e687b10cf11d2e3a6874a8f031e0418d8d209a9703dc6a4c4f1065605ca6a3c6850d6d351603581309a87196427486a2965f01ac5974d41860204f269fc5f11a7b0ebc69dc3e9083134e6190830106f934de3608d3589c6140a699c49d0af219f2698c1991a590cee0a8833a9a5f02240134d2d823e0d146234d2b81ee050267bc7430e921f343c186ff0f0233dc0bf4cd999b2041c3c2817f0e0f1d3438347318f6e1cc2694c77f1a4f1edc37c4d2589ca344a691c0f3004d32f665e817e9a4333841ad4d1f8e861d243e687830dfe1e040bf84b709f534762f884189a370d0c0c684cd0d6d34661a18c4699d333a437f4d178d1a1a2c2974d158e0a33841ae4d138896119a231c39708c534460878cd09a1f135c3a187c106ba184c34c4d0d97560d545ca4d0b8896118a684c4f106561a8a683c7830f011a8627886a09a0b03e42334d03828e04b2680c10719a133fe1a58cfd8be61aea67dc3b3091533e61a586b699eb334437f87cd0e8633d267bc46f09f533d618d835c99e717dc2fe852e99e318f46764cef8be61ad2676c68306361a5a675c4f10d4917ae2f585ef0a5d05160a2808700ae03ba674c7cd0ef50cee19d811f0319339e0d084e502e5332624a8449199133966248ce386b61e04670c7830e91337e27685c90d49337607b817299b703e40b94cd9893613ea66bc7cd0e860d6a077c0f501de009a66ac3af07b5334e3e287c299a313dc199814f02fd333e3b387830f921a5a3b2c7b70ec93336224848f08b6332e6328c489993116c09687638ec61f1437b4cc782260502662c69709f6317e62f87c299871a0c34b4cc18f061c1265fc7810f061ee265ec35b19771bfc3e68742837b00e40de4cb9894a13ac2324cb789ce0e5c2324cb585d612840984cb38cda1ada658c7b9195f1e0c37d4cad8a8a176a114c1b3011608a410e4cab8086009a654c5a1011608ac10e41cf858e158c0e747218b32329238ac051034e1c540e885090a1a06ec6508ca48e2b069c38a87170f7a1efc38487210376142c6524ca780be122a635c47908f631aa652c083042d328e37787a30e1d073e0d381ce9943104c38447558ef21d5264fc7190e11100620084ce8b6b180c2da4c9d86fe11541c945b58b2616d264dc03103713266252848a8373069c0dc41bf834e14dc0df4c978c2209c23c6c7af0f1917e62fc852e992b1c8c36a8c7a8f5315442ec44058f521efc3c543a7870a101c1d3439586fe14fc22a839487ff10141ff84ce8e571ef439546fd82621b8637086fc9927132420747ad8c9603ac36d87ac8e5b1cb43d787229923018c24547ab870a0e9a3cec7a30f551b7e36f879c8e331ef438a46d58daa1c62647c59d0b3e133a393c7150f7a1c9a0efc52f004e077c29780270cde323609082de99171c5c3df872099131cac3de873480970e14025855707451c7e1c2804b0aae0e92378c1a9039d1b6e36d86f088271ef438f440d882612f42064c8798ce05da375c7790dd532162528c8389d6119a3a9c6e90f5e1d4a640c08101311c363d7870c98ff14f401a81be98fb16a404a821c8bc3137c25185008bbb177428b85e098f706ac02881d098f31f3437f4c7798ee31e453c8429150531e621f843514e931de2218439085e2a7263ac04d0ac20742639c327038e03f41604c718c6a151c32e4c6f86be31b63da87b70e8d31ae27e86b5099210622d2c44b0946122a1eec151031505660ac802687af0f7423c83d68b4716942d184ce98d312b40a14c6782a605540134c658efa318e3e2876298c3056404b4c5f8f8a1df262ec3af07d2106a62dc3af083d31661d7841a98af138427f4c5589ee128408382eb0306314e09881478dfe1f3437a413d828e11f409e409381260872628c5470b1d313e2df85d10a5d313603c83d8989712841748678988b0cd462244b1891211ec03c80f70606050a235c44908d612c422d4c4989e6123c26984fa988f05440c64c45821e05fa044c089011a133a621c1a70379) (q (ReplayFast.packedGroup 6 0x3a1e1a085ff0d753a1624481929d0701ac2bc8df49d0307740134e7f9b8a237273ec1d5041539ee09580670411362e2c2858b0a5d359e73b83250d0a1b0c27886a50a9a359c6c586b89cf318f473bc6c30d0a13c419286a29ceb15342cd852e9ce717fc1354e718ef631e471a4dc5821e31243bd8c79029e3712736c4451cd939be12884189cd300347344e6d887e10d44ea8df113bd39ae65781309cd313bc04e8c869ccf065c4a74e65832e2502731c0b102f908463bf8d270ef61cbc084812d0262038c03382bd04220a1c0e582ca9cc30cf468b86b69cbf397c471849b13cd397e24a848f11c917ee62187570e2517e62fd85f89cbb153c1d14c39871a30e272dc00b018132962558ca49cb31a0c3ac4e578606050239fc3110e7e1f2a72ac7070f75394e68384fa9ca30c0c09e4e4f9c4205da628c56b18a139361d784188b8701bc08a813e8b77170c2dd4e4b88f6122409f4e49808e0e82723c48902813916265840e9c87154c1d24dcd9b9a116a720c1931c7f02cc05c80269c7b35241958ce09c7713bc71ccc6702e5383e70786a69c470cac71147418e82002271bc2b918e20b0271ac337029e36fa719c59b0bb538c602d820a9b571b046d54e2f8f1238b63b785e29c5712142104e298d0a1afc4df4e278d821a8a712cd2308b5388e34286a69c43011c1d14d9f9b3e1a4a70fc0bb07b9387604380a89c3713940ba4e198912063270bc4e51c2b12a42804ccd823e33323b1c76308b5384e15882ab02e5384608f866d06920b6a707c4c90821383619586850d45382e020807a9c1319b41a486bc9aa335446894cf98d0a33e2703c05700f533ee02f8cfa9b0b18f46c24e0588e619e2701c2f50f89380636587a309c636042e4832b19be1aa4264840f0812011c1d2463b8cd20a3c31d4dff811202a26fdc4a308cd27063608685137f19b41a386b6937b1b046db47a389461e8a4ddc52f0bdb0fbc2f684188eeb164c298857d0b6e1dd43c549b99bf626e44de8439137526f66fd89b9137e27046fe8479085e36d44de4dfd8d8a315a6fdc9bf138237e62728df78d8a353a6facde1196236426f9c03d00f527064e08443087e10d44dc89bb137a37c61f483af0bfe106268fc5ff0839046e08d8d1e9bc702746f14def9bc232c46254ded829e36726f5cd110d69366e31e8d9a9bd3168c20b83f29b230ba46c84de7894a119a6f2c685099d376e19586a69b070e3463249bf9bb626fc2208d831371378e1f6840a9bc3042417481309bbf15ec6eec5150f15376e4df84451381376602083a09baf1a0c3494dd58a9a17623cbc1210f2d374e3d5854f0aa61a9a632c4d30c8a312463284569ba31dec63c817c9b9f11646e6cc630efa13ea6e5c1cb04193726080865c9b8f04640134dc5866e05fa6e1c0670255347e14680e099ef154c1d14ccd869206321b1c4950c8a136c22d8cc918c611cc1b14ca589ca1402646c11901c131fe234804b05810c3618687588ec71d8c09547cd83aa09aa3e2c1d505bd076e0ed8c8c8f8718f462547bf8c8a312a3dec6850d691ede0ea82d68f6b07140e187aa8f5f00f402084648f4b017424547a389be13fa3cfc5ad0d251e5e08d80268f27135c3e1478789e6347a3c1c4f319ed1de62698ccc828b067c0a241bd8a8606f22dac5310b691dde0d48ca48e9b069c63f418189ee06020e6c1a903990a2e0d6828a83a306a40e842178356085a1c8c37f07210e4e1bf839288bb112422e41bb834e06ea22dc44908b5115e2248456830b13dc0c2417d89ee05f20c1c4f703051cfe3a6873e89731e0c25c47378f5e1cda28ac7bf0a291d463df87508ddb1efc376470b8f7e1c2a3bac7bf0f2d1d763db875c8edb1edc3da475f8f8a1d7a3acc7cd0ed91cee3e6873a8e831d043ac47738e821e923b8c7410f251d5e3a0875687cf1de41f343ad8ef20eb2372c7790dc91bbe3d186ee8edf1ef43cf45158f0e145225cc77709711db63b984b88ebf1dd425c44758ee211d23aec76f08e91d6e3b6847487cf1d741f347598ebe0f9a1d6c75b07591b763ac83ac80131b7400446d78dae00226e0c56103a706a40e94dbf821e05fe27b817e88c7129427384629b7b05440ca8dbb82260632625c6651895311627b8c449af71a146bd4d618342358268cc1971a3132e62258cb8872b00dc1ca472183561c821cfc385073d0e961c283a48c77113c31d40938366024a070c45101c111a6225846888cb112c23243f387120fca1d0c38507410e8e1c283a2843b06cc10e4293836a0a4a6dcc4a91b410cee0cb833a9ad70cf46b54ca9836632a263ec1b318f936de2548c569b6b0fa468e4db382a20d2408f81929b63126c37e8c489b5f0fa420746fd8dfa1e126d6c109059936ae3428cb29b531aa42dd86a49b4f19442f5446789d6112c08084668b7716ec68846a98b86195c3544da5875e122a6d1c73d0e01368627085009b3f04cc3e444fb89e613ea3e1c4990f861a5a6b4c2f71ad1367627b810702fd0d6663683589b37038c68946ff88de1bfa343c6890d0e14ba670c4cd0d4d1c1669481288df31be43db874706b50d5e3828ce106ad36062718d809b331afc3428cee9b2f1a141a58d7a9b1b17cc6c64d9588a2122a6c9c3470d793646332867c9b1f15cc33d4d05894e3412659c349196536361a586b888b3112422c4d5f89ee) (ReplayFast.packedGroup 6 0xd445c84f6986823be27b3c30106e53c1e2758f069ecb128c26f8d0a86f70d041bd4f63870a3c1a7b0c6451b3d38f627881010cb238f27afc4cd02e531362568385070e16346264f5d889a0e1c7aac66d1ea9369e1c283891b4d3c1e2538f069eb71a141c4844d09e205442674f5987120e1c68e4f5789d611927aac11709153d4e0e0827f04253d461758ee69e9f3c3c2eb859d0d69367e26d8d9f08b51a6e26f84648d2b11841d244b58d2a12d434d4f1b89ca3c6a681c33705d2340a1d3c0470a9e0e9a63ac1a918e93d3606c80290c621eb27a5c1a502e53d260f582de9e8f0a840b182349e8b016c02b82669e87026c0134e8184323a027a0c969071a258a650c7211942310a79fc72d05153cf62cb82169e77164c2db4f39838208d2186cc9f1e510c2e185830c9e6f03dc0d24f35809a3c92799c083042d3cc602681d29e5f058c15c4f2d8b32085a764c5370c16157476481ba9e57182c2ae857c9e5301447924f2780a20742792c56303a13c8e2e0852e9e430bd473e4f1f80a215840e84f1d80ae030278dc4ab0a053c6615d846105713c5e0158c429e2b00c46214f138a1214342db4f11833e05ba787c59b0bad3c361e8854900820e92785c4ef014e05da784c0410a920f441d14f0781f21192782c685064a1b0c6a14f03876e163a780c2c11dff03741494ceb8d0a33aa77cc2790d860c9477c4efd84fe0dd277dc70d18852fae1848bea885b22d443f842d113d3be617f83749def0c3c5c640938126133a011c023004a344277ac4df0946140a779c43d088a2482778c3d3040e0f52768c1971da13bbe24c84fa99ff11ec67f4eed8d721aec3358d169dd702ec05a80269dd31e442be4ddd9bba15f26cdc4eb1a153546688852f0bfa1ad265bc76d1a4e366a231c4a508c632dc31e80e31aa106b60d481ad05953b9e250812c9cff12847414d9b8942312c6cd812c9aa3199473f4d038cca128471a814f0e06340c3b680e31aa13b960ec85709dc70fc40134ee1883e107424384cb03253b7e2528cb69dbb167c1f94edb894a0f6a76cc0e1004d3b5e2b9867c9dab1b1c1a183789da7010c02384649da305440ba41599d8206440c7811d02b13b3e68886ba82f313ac6238ec102a211f408e818f02e211940438047004d05be0b784c102f117de35b85f70d713b3624d84fa9d97310c764c57d0ee21c4a5c7c15109de05ca5bfcb8f17260c245bf4ec78e0238d2762c47d090e0f62674cce91b7d372e2b98dca9b47368c1884dcd89a63732761c0a1004d32360e582cc82af055c6464ebf89e23afa760c119188d3afe1928ebd82a205ca75dc4ed0baa1a92372c6e50f21172e2e586a49d73132435c4e9382123a4a6e3c11d1b8d3ade249849d1221346e3648d1a9d6b09fc2ee4d1b9c32140c23d847d1a35386626084bf068638641a186b69a4719146914eb389c21412758c5b10d061a62283c4a90a0d3abe250806b1bc13ab603383d49d570e345e24ea9871a348e69184569d4f14942ed4ea586821aea25cc4b90f913a8e0a783371a07043c6818dbe9d4319947454e9d843a09743b4c68d0d791d8638686e88247036c091467b89323a721dcc44907721d843b48c630ed61b843d9812f077e19ea74fc5cb046d11ae053823e88bb041c6818d9c877701243d543b9889211ac22e83bb025e1bd4370876b0f760ee21ddc3bb078a1dac3d8867a9d3b124c250892e9d37136422d45698ad615a42454e999d32106a499c93309362afa74cc263083106ae0d581bc9d2f17242e580a89d2b04240964459871a1162749c10712bd3a4613f823e9d17124c32284db1c4939fe0848d5a9cdb12a42814e67866a043c3c3835a99730b5c150820881ff0e6407f8cb89ccb1b7c2db4da789da359e2e484089993191433c482b828e38d2414ccd30e01209e006807a904b023c013482184ae1af23d4c5a10f5100264dc81a3001120762fa862c81cf19b467e40099cda26e407380088e8318f43b68c4a8df71cbc37a4555887a11044e143e59b4e1ad2073c341064a13c436186850d4a1ae407382ff0c360dd2073c8271056359a057c389099d013e2aa865c801326e472f8e6d00120cf433680af009e239a057c66d13720cf4057804f13dd02be336833d015e013c4f440af8cda0cf40cb80af009e2532057c66d067a02bc02789f6815f19b419e804f020e134c22484f3104a20a44fa864518ca31243bd877d18f2318c669845b01ce03940a7868302fa1d6434980ad016202bc2ca83f70e81013e3638cfc8013065c00488e311ca39fc4644009832e00244a5894912a2399c65f8e648013397c27b81070012013c4f389f3136227244f8844909b60ba4332806b0c8a04c437a86f7195e1dac63187b908ae0ee61dc867a809f002472f804f0882271a027c04f0882273a027c1070882273437d89a88013041c27b8e5f076e3a2c40e882113de279c4f989b113e2112426d82e90cca191466480e701ca053c3418e350e021c0c631875f0eda349c3ae845707be19ec098804f0ece14d42af89df0afa0f943b880089d173a2c4f689af09ae3a3673884fa9d173a2c746843d08663a3e4ed8d3f13c93a36363810708660a142c6862d0be2278c4d686fb866e0ba437d87be9d1727dc4d989f5197f1efc65f8c4899d333a46244e6d9372068c2228e6d08862722744c6451bdd))) (q (q (ReplayFast.packedGroup 6 0x3ece6428fb29fab153432e4fd385d219943b6873118960b2431e828705790e3e2f8838e9fa30d046114fcf876a10827e6c57300ce36421b2c36517793f2e34286a49dd313ac2674e9b875e1d626f5c2c1038226c26a9c0bd004d0eb61d68ee8903b146414946ed89d611a21c7c767103a13241f785871bd50e063988d5280ab112474d84570ed603641c780550aca03a4376838099330a0c19e8c989f930b441054e259c4a06127e3c31f03820a340d982369f8b16f42974e319b220704718807a8237054c08d4fc186720dca740c26b1d0209a27dec58d1f77070479040e7867a1b1c0734fb986820dda712c31f050b0d0417f8284830b06147128d9f1f5f044c68c4f4984fe02a275fc32b1f5d3a361a48e409cf301140e080a89c4b06146cf833b1d1a10f449b8a33151a12841748ebf01c60cec519866502023ef455e8acb09b239e47124ebf867628cc332819702a23afc5658f75157a13ac7a1c31f02e53a3621e89371d1a2af408088b3116a065c1a181789d1b0cec519866505d222cc45a8197063e3a347de80fd159613c4768833f1be93a3619d8a330cca0ba418f84d9094222cc45a81971d7e05bc5658d230716065c0a883431a323b040c7847d090e04740438e8d004d37d60a88c47031e021c6fa4e8d80760f52723cf43137106160c28d9f887a29a23adc327137106167468d9f030a1d6c4ce4d41833e03dc6a0475b833e10dc7bd897a85f719b419e811705f6067c1d4813c8777153c1dd4185833e03dc18f8301027a391c0c28117067a0ea67a48372830b0c7c07b8f11033e0c0409e803b09ee0fd421e88b5116628cc332810f029e1a0c19b8f77157a112424986770e021d6c0c283a901563e040b980b1097a106c55a4f7781ee3dda33bccd318c61374249864508ae3ee433b4f77894e3e0c66d813f18cd367e6cf88d71f7625744ce8e8d0942137427d877d19a61a0c336833d05e60c7c406880b09ba1a3c1fa8fc1132e13ac0808c7f0c7a3ddc3494fc199a6318c26e868f0c8a359434980e31eef16b41468f769f77267446b8e8d09ba0fd418f84a109f632fc3bf89970eda13ac0808c4b0c7a0bfc63f4d9f887a24dc7468fbb05e60c7c25088b3116a0cf433686831f82038c07e80f102022af43228d9f0b5a076c4f780270382026c7484fc38bfe1af4264841c9f8319b419e82f3063e22cc45a868f07ea27bc14681c105823efe2a687699e1e1da42eb4fbb926e3eec7464fbd81c604047458abc9f7728cc1748665063e041c2508fbb1c6a0cdc381876d0e6219e4164863d050e0bfc15e4fbb81c604041b18abc8b47133c2d185ff07e53b0e0ea8cb8851b0bcc18f827f0382076c15c82371d220a340458ec298ff31fc6894fb987ee1a4a63fc4a518fd3a36746843d159539ce0ea82791ce53ece02584689d1b3ecc7464fb7835e0ae27d9cd6b1f653ed62538e569f67067c19283f501ee352c7bfc3011e2204f40a981551efd3a3674688d7133a13547d98d6b12b93ece25084fb1f621dfa746cd6b1f6624dc26a893709323a3447c4fb39ad610f45198e350e063ec63a08e769f5f13c4080865918fd3eb60e282c09f5731e46f64fa99a523b3271ccc0b064e38e27d3c2d908d93e9618d8cba9f47137418d8d0d1f4335b41ae4cd58952335237fc14f06661bfc7cd4f9f99e61af27cec31b1bde35b41b04d51864e139436086850d4a34242df85d10ca23542097c1c1021219943b68731025e312c16480e30c7a0a1c15f4f9b829e0ccc6af41478666041c6f6814719693dae27284a31ed53e6625082eb0cf92e0e5d58ba9060e2e0a7bbcf7712a1351e3608d469f2f160c2c48d169f2b17cc1a3826a9ef703dc7bd412398ce301c0b987970245302e050832701fa05ba603c155013605d25f4c2f5038208225f0cbe117d2302c1848c1e97c3301c5f2830517c1301e1878307180d3e4e1c3844d09153b1676287b504253e4678384a719ee395a7c7c11101c13e3623b84830281391e23d8e469f1712fc26681709f1306d40d882dc9f0f0f6c1ea8f858a921eaa7c1c0f71e0e13ac2538e570aa60e8c3d78ed3027a0aac0b74f8182aa054c07b8303027a3dfe01d81608cff054c0da82930a56319a33bc44909b21d7a236c67708da19fa72cc14f1cb13d862498f608f8b0d1c336811705fa1f120b0c161015207047bec2c1057218d414947f58fea1fdc013413f822a01c409f4f7b80f2394272bc0f9190534d607b8e5699f334d423d8cf899570cac6a480f1195605d27bcc10102e53dde2d8894c9eeb13741c68d229ea718f474ec4e51d393ade23c85009d630c9c6074e9d89460404689445989b211626fac11d01b6009a097c1090cca12843b68d270e621b7409782cd0ae6019c0e581c1041937be26e8eb0811f023c74e4d83894237ba24bc4971b0537862508df49b230bfc7a949338cf624ca632c48f18c91b762508d9087cf12846f0438387060f9a1c0c3810db90eb61c083ac8d2b154c34a4de389423ada0dec4ef1bc5069e0d381bc8d37128c34d4f1b83423c6a68dc19d1a353dce68a81809dc7107c20e83b51dc50a161428c998d8e0dd23acc44b193111c663c84f70d0633440a784710eb137a622584eb0123133c0488de8998f06546634f7185820ae431a865c9edf0e147b6c4eb1ed704042324d0d86363ac21a7cd0d069e) (ReplayFast.packedGroup 6 0xa241748a03024638a42914123803a0a241748a0305c621a4432817b03aa0d1c33686b703b60b7c25f84cd034a1d6c0b980fd024626e2144c381065613c400e886910ce218c432810709420fd47518ded0e061a14753876d1a4e1cc40c2812d0262038c7488a030cca305c36e82cd059218f42ba8577009a074414382890d4e1c5c15f81c1038a14542c885da9d23219443484f106563a9c0c28685068e3a42753c6851b531afc6d48d988d53132c0bb43e58d0a0cac27886bf0d520f946844ea3803a0cbc19b8d7b0d0a280c0c28e918cda1af42ff842714b539f632b8d698ca233ca1c0c01d14da35a41c08a029cab196c6414381803a26e419b8665020e00741fa83271c6a305c38183810c7a191453181011fae0afa6b4c01d14da05ec33683470d6e12fc2668d691bda1c0433b8a63137204041938f4a9ad3007453686b7099a12fc0bd89b9064e3d2c071810106c61b3a35bc6b71ae21af232ac6550ba21a9a350c6851b321afc2dd86a08b971a1435f85ca98331d541c9481d82aa133a114c66d04f617cc11486bd097e3d7a367c33314c51b3619989048a4313340bb45198f2e146206ec2eb1f4900761fa80dd033e00746b080f7063e3dfc67343258a3614842c7401d81ba0d341fa801d01ee0c0419286cd0a4710fc0c24325864a067c1be84f11e2204f40b98f8d007613346ff822f0d490bee28e8523036206bc2c7820a803b0c7c36780dd033e0fd407b83011a823c4417d8d59003a07dc40e401d807600747a4481d9ee2207415c4bc9822e0b7a3b4c111004d19de27b814f0d0619da3b1c25304151b3e06e819f01f213ac7b184a71e0e0fd43b183f50d9e03723b1c0ff027e0c7c66d83011ad23ddc33f81af1e311b3e0cf8f8281bb2fbc06e41c985fe30620b0c2ff04f205820b3c06b164d05860d183250d9e0df206ec2ff1ed2059c06e827513e503760b3893b069a38940b0831f0ec618f41fa89f301ba07247e0876902c62c0a3b4c8bd0c022f2206ec3f5069a38943008fe702ce1d8c18f893b0c7a27cc72a80dd039328dc75180e32009037663988bb117a180419e866d0ed2072415d82c11e8e037410c8fd89cab3f040e08f0105751d8e0b3834d1c4a058433d831f12762b0408388bd182e28dc13c866d067a1364300834d07ea3f0400481c11792038c0b187631606019c3b4854504252f260e0833d17923fec1604e4f808e05da6ebc4eb08d232147f48e4e9acb13ac2348c8502de3fa4710416185fe0fd40b0863d188313ac18f810118fd058616a816080cb02f4032469b8946349467b869a975f057c26741618202058228cc3b30eb10dde28c8ea6851b06bc0d9823482c30bfc1a68e2509d6059c1fa831f06ee22f445d893b02c22ebc60b828d146d305e6258e551c692f2613f8fc6975f0fd4275831f06ee27ca0b0c4eb063e0ddc63f865b0c02112c2ee85d70b3e16842ce84cf1fe205821bbc65918fd059e5f78166862f053c341831682cf40440b3831f0c7a3fb41bb834d07ea305c5d7816317912ebe1fa8fed06ee059c31e86452022305c17f831f0b62038c5d790151fca279a60bc2ff063e180434785dd1fce09fc0e082bb1dfe3f047a385a10bae1514790416797de059a60ac4931ac92fbe18f82ff03463ee21b4c2ff2025059e7f6836902ca058c808834d02ce2f260048b0383823a420b3cfed06ee40441b48bc905fe05942d8860109ba1a3c1fa85dd04fe2fbc1b5860107ea1a3c2d880e302ce405433687690aa2151473e416787ea1a3c3008fe70bba05940b38b0303823fac15d85451e423bfa5f7c27f05fe3fca5e4c16502c61804347834d07ea3fec15b8e9100110da68088fed06ee16c430080e309ba1a3c1fa8369182a2f2417f832304fe0dcc19e86b3202a2fbc60b860b08da1ecc6698dd6982b0bfc347831f06fa3ad46204369a0220bfc7f683770b621804071868f07ea3fec18f9013067a405460a83691ffd405680a86831ec228aa80ac2e90d063d84497501384f20dca808c1011fd92f262ee8bc89fc315142c7851f0bad0dde17f834d1c4a068c1bb83230d92306613f837c86ef0404808834d1c4a068c7f0831f0d920ddc19e89b32026306417488e6a02719144f45011869a38940d1831f05623ee27f0c31f069a38940d186d11fc1403e0eb820ca01b16c45e44fb98d923ee2805c2330bb93fb617f8feca013145c292865c9ff3124c25089309fdb3fb47fc827903461a3c18f837309ca05cc0aa815307ea05bc73cce79200f3dc471b82b9041614641688292a00b07041604ff39fe60dd2801c11b0cda3f625c5cbc1060e2e2a146c33d0cda0a32800c2211fb53ffe2d884dd1fe60dca7fec553008e1eaa7fdcfe71fa93fe616a8fec9cc7041c73142d583461782169c2d505a6122a7fbc4eb055e3eca7fac66d0d753fce197833d0d061a4c3e08c791bda38d447b4ff182b609d479c4fef845e17727f6c34d087e38927e3c66d1f8d3fae34785dd0bae1a342cf85a1099e056c79c4fe98a9a153c2344fe78a3214942eb416182c23f9619e8f8b84ea0dca0b0cc0b02aa054c0b0816e845319b435e868d1f16075411482649fc7068c368831f05fe3f8613e837c9cb313dc72c4fdf89261274544437b8d8e0dea1c7c6c7071d3f7633d8d65125d3a8e17484a11d453f6e04580a89fb3076c0134fd789d6)) (q (ReplayFast.packedGroup 6 0x13c443488651b860fd434287690c7a01e41818c690582120c08a81c3038237fc6434769803a048c6e183f109e20cac3b48a030cca341453184d9092601e471a87010e06318c3b684570cea0e2c2b983d680ab0b3416480b100a91da607b886910ca045c08d82f718d201dc0388e47190d0fc600e8a6d0246370c6d28a0307e2298c33b8ec687e312b472b86530c7a03dc72a80ff0896137443488650d0638d4214870114b6334c1d785f90d2616c4534876707de0fc420f8d1119f61da475a4da58246370c256801d10d2219408b80f702360bdc634807700e2319c013866d0eb626e404d8177097636923acc0f70eb23c1a75ac44b1b4b36942148a5a9b87007421c8a449abb13ac2538f910f5e050a690c10f05ce199471a8f9b0e0609b43b68ed71d891d6608b866d05ee1d641e58c6898b7153c1cf45cb865a172a62cc7d3146d0bf608b807905fa31a23e9c4dd19d9048e00e8123001e31646e18eb50872316c17389c10fa61f546a888dc98b73e8c3608685138234841378d5d1f3602ac058810f11e6316c4774d219ff223e468486651a4238d27d1c6851b021f643eb8be89f3f18f46374f8d8cae194429746ff84de1bfa7a9cd51137135a668486a50a9a35a27a5c1d504193c0631e86749d6b37ec62cc00f18b23ad421f893e9abb053c1998d5d03011bfe2bc86fe9d6b316400784e51bee10e448c4df98cda0d1c1684c599b86003c7808f4b18b219146fc8eb5126131666e1800f1ea631647c64c6f98de19e27a5cf4b1b86003c7a98f8d866610a4495826f1f453e1e18d833319da35b41ad4f7f8b520fca7afc26f06c13d4e6fc8f009e973d4c62ccf011b8613740a7833319da1f0463c8c5908e13d263d88c79188931661ef8c5903013c060078f01087210a44874f478eda3812780cdc3001e139421c8eb5041e245275ac26f06663e8a751c4e5041d3a463e3876d0f8231e433a847319a1370e0078dc3087e241a6e1c4e51bee003c21c88fe9b27128c6924bbf88aa2efa433cf87008e0f5234dc1c11371012e2518ed30d35003e66a800f10ce0ba421f84e506561b0434286a30ca2195c025842910bb1a1452e885d10be2fa2025c20f140a21b4435866d0095355e0e082731e4208dc10d8d8a90cf003c21f86c10d0a342431e84e506561a9408384a1182e355c098806b10ce36044e08a049aaf128437a86e118f21eec6f68679065e197c6a3486790ae21544338a46801f003c66ac2eb020e3e6c06a8146995f09bc54a4c6b8e8e0d7a628c66d1b251b5e336834719f90b463628cfc801f139400782d11bee10fc53842d18872292a007c00f05a213946fb8107029e10a436b86770e0205f40558c5b087e297236bc10709ba1a0c21484e51bee12a425083f514b229941d785b10dae1c043818cd30eda349c6f7869313720c6431e81c118a20b8c63982c11f0e038c6e14c51894204c4773806701c63354160857305ea1b7450046d7829e041c0be80ab18b50b4608384e5029e26e416882e908521b5c33b87011bda05f419780ab087227ec52085ff03aa09cc13542d384e63eea168c9b905a2083c16986450daf10e452142d3820e128460b82d30cee1bdc098806700d627ec2c8c2730b210b4e52186d714c90b46083842909422964520867700d61bdc098420f8d8a17c42828c6b09fd04860ea827b1f29012e2fc86b4801f3a747b58caf05d226e417183850c7a128c22584e5001e03fc6fb804b087e2812025c429024216c402541218d06053c26e81070d261f0463c817d016210fc025c4e51bee21ac0908a5c801f0c9c7b583851d3a194c32d81010946112c27283f5009633dc7108f190022003c3d78177052613343368d571f3e0b4c1688c51041d355e2f586c50d6932c61398fbb1e121642657ce9d1ed626e41c2863d0946112c25084e5029e1a0c60b8caf0b5a16c465880ff1bee21ac502812108522972658c3271ed63a7432d83f50096388411f82770872291a657c4dd020e1a4c3e087c918f232bc6ab817c824319b42728da5075e04843cb84ff18ce0fc426786ad083131660558c588daf12840358579026232c4236414d8cda0d1c35d414b81c63d82029c05302960534291c6d70dde03a2213c66505ce19e2091c01d02462414366814f0a460c9c21388f705ce043c748893b09e2172c49b826f1abd3a4600e8123120a109c714c8f7199f0b9c66b44278a460c9c00e812302f619b41a38ccf09e21a142e586bd126e17fc21389289b5315142c74ccf864e241449d86b709ba0c6c34184bf099a3d2c0718101125e3f743228cce8a47048c472438185ce043c65e412387020cac6d484f10246148c2e5833305d6041c7cd8cd104da1c0c097826f146536a6091833307020bac6d481071f3609bc4f74da98d0a128435f8d991a12197c31e86791f561ec25f4c32b09e236a2433c5bb07c9148e1c0812310ce148a4efc6a70c76313a433c2eb020e3e6c136814700ce16460ea8be88a471a141a38e290cda1af42ff89ef084e277a1c0c59102460bac1998107070214547cd826d0a45218e0808e548b23164409182eb003a05ec1448381068e19b435b84bf099a3d2a2c8c3330245148625f85208aef0b042a68f708aeb191434b452385d6041c7d28cd1146e04bc38145159f4a27ca1c0c31919750a2608380e31dce3eac37a4123803a) (ReplayFast.packedGroup 6 0x14c25982e70ac912ce199849900a613dc3838665021e38d439987b91f361c0c63c86310eda1cc43bd867d059a312427d85330ac2192c30a84b30f3a1d743c783bd0af91c1e0298565936e03dc31f8523887a2882202c49900a613dc37f83330a2a1c0c63c87070eda1cc43a1877b06be312427d84b309aa148c332810f0e661ee433e82cd08ea18c429986150aca0ef432584050af9148e51889b71442040431f45158666053c6228ded11f904363e2810c84530a1c188410d80a608a4086851505d60ccc29183550d9f23ac1a382731729148e29188ea8d9b07547ca4523864e210a28ac0e30932014c0a7833308ba24d42698c490f061dec3be877f06b60d7c63c8c630eda0c641368cd108b623ac239863d0cfa15cc17a81c117563f2415d410d8452014c28a82e305d624d408d814f0666134c3c18523063205bc475809b0c7e09cc086452382360d7413688eb064e07048038bb48a2b08a40298333029e046c28a893509a61e0c1ad835f063209b40b788eb0c7e026c17a810c8a2b0ccc6f68c790ef6312421e89ed0c7e2a9a114c10106663b141a682290da506b6455835a80a7014c07b85230106014c0d6851505ce007450d863f136114563668515199e28aa366c333029e0c6c3678cbd0e8e3ed43b6863d19f5148e3e280528a2b136c7c34471868e2eaa041cccf0105021633683470d6d014e04281ad00a60374714439b8c7e1452029c0dd01061264702877b18f21a840298c45063223d40a484eb1ef1021606e8084869f196c1cd8468810b0b0c39681ad01060212086ce79069d020e24c8e050efa334c3bd873b18f2135c0a783330636020a042c34d0fc61f7c366814f124e19ec49784db0c8a33b43e087c918f211c40998cd103023f7422b810b021a021401b8522924f0404114c34704511cb60d6834d0da61cb406e831b199e2ef419388dc8e5b0d340d686d31f7518fe053832702dd0dfe19388e6835b329449340838d0633b42388cd10626060418886990c7e165408580830e5a0a2a0c1c26f06b9014e32284db0926112427b866505ce0cd408784271a463a2c3d8837f006e31e4397876b188a060c0d680529a43136c62cc64519d9249e62c8d3518b203742f0892709b6191470a8db909c2140423c814f066633b469087c107d2106c63c80ab030138560a78eb51c29249e498814f06363ad449348f5999e23d275ac5ff1d69249e7d189269f0f19147c34fd79afe0d827e3c34720053e8e13780b106663dca70ac92b01620ccc67688290301316662c8e150d8a3eec7d14fc181120fca7ddc3331d893e8e7d182e705d623c27dcc26f06bd3a460718e8a9c2b139462c8fb905d6248418d86831c2a243424e85790bc2247426d86451d213ee662c8fa39f4a053c199831b0d9e32f43a3876d19f618f43228e9d1239345668a817e9b47368c6684fa199e631427b2c1d50cda0d1c16f4f478932381260ac4db182914661cb8f06837b0e5c76f81bd0a313b5e26d8cec9d8b0d1c5e14eb786361a0c7d086969d6b138475b8d3a9d233a4434b4eb184de02c47b94cc187363d9228cc0ff0a32040a399c665021e0b243998d0719823ac23dcc4270f621ee463c8d071d63311425b84fa9d5313bc05381749ccf1734053840e9c0b135c27d4deb8be631426bec7470eda11b23ddcd7d0f7534d63628eb29a4310d4221890e99f711bc70248ab915632f2396c72d042d316627c801c951b041c0be48ab8e8e11bc7a34843868e2ed237fc2e705d623f2367c3331ac51a8624c82e71ccd13667c0816e82470e346d2401d803a048c258c4ab09ca068428043f19f36041469a43e58606401202ac26f1475007609183f100aa18f47da84b1003a0b9c3e28a2a803b048c02a863d1f6a0f942588a8907e21bfc55e84d91582007466b8a2a89b322b445586a0803b12c409180550c7a3ed400e86cf07e22b0417b831b068e3ac44f344b180aa18f41f881230c8a136417182e7096228dc07b832b1bd5136602a86450c7a0f941f884b109b2043c21c887f10fa2a447cd86a104de2a3226cca11108a210c51b86850dfe2fa4519405587ca0fc4091812507ea316433282e7066a015426c849d18de19e413787b10f763b5c63c874b1b7e0d6c0a483191c9d13661738a8919ae34145484055866a0b9c332849309b23aa402a4c5989620f9421c8a1089631f1409143e587e2048c1fa8cfb1a420b9c75a8d2105c6048c1f88cfb05ce01e407b8c69020a12c4421884519a21c046698c5907ca10fc5194da58926136422b4d2199f60fc409183f51b4a3ad4087863d1f6a348445688ab19ae3e6c560826f0d422af2690c63d1f6a124c07b8079060634846344eb58c7a3ed44228843145601e43228a3701ee12c418184f10d0a0cac1f28c6905821a9c15e811103820ddc1494da59b4a048c09283f1076e33ec1998ec500aa09b41378ed71a0a335c4f98acb00f20c0c75a4ed7915a22ac55e8cd715823b1e3428be89b4b36941f84055821e199427b849309b219e43d887b318f21cbc631805503053b166d2807904da09bc18189b114663ad60e0858d0425395e31d82c10d4e15446794da59b4a11bc7cd4da586663692727cf071f2213ac07c8e4e9c8f2cfc59580c316ad370e0828c689b4b3e6c2398c6e99f7048c07b82fc8ed308947ed43f1803a048c1f8832b01ee)))) (q (q (ReplayFast.packedGroup 6 0x18f416082bd0d4e08cc02283771bfe2ec62288292972b15cc03c83d693ff1a1419584f10d7e2fa4352801f00223a5a42dc8611aa5170e682868510b621645278c490ef631e42e18c511cfa0bdc72b48379c6a20da430c43717291d660238dd28047008c0e284f902f63cda2e1ce3513f9008e0bd84f9038a06942358023087a020c2e187c51441170e24c8ce08047126427c8dd10ef61df463c8e3500461b4c49a875910c22824219866d068e170a430ccd309ae1a0c33b85b10d2618f47da8a010cda0d1c2198bb10d751d663e289fc804712646e8877b18f238d43be80230f8a2822011ce3519a61a0c714867713720c9c01182f71bd61d646a184bf099a21846ae8176804709dc19384d7140210cc7da84a71e0e39544ff863d0ca61a4c2d681c11c4a08fc11b82931c42086c08880231d3538a634189fd10b6216417b8deb0eb212fc2668a4f0c8a331418c81771372357604d80a11f8d1d6617b81170eb23572712c30303823c6270ac2e7066a0d7a6e8ce0509f6135452b4da18af23c026c4c5d5047902be22680ae88d711ac3e28d3c9aeb041c1758f9a9acb31242228ac4809f013c15c4d5f886629026a9c4411a9b11145234d47999e05da6a1c1b51f6d28961f4841c8d431754353446b944a071424c84f902f61a842354bab85ce126408783350f0e0d7c3328e7109f612dc30a8d89188911ae23581c51a7a111424c8d4314ca2eac6244d439a0a29c47028bab8ef631e45d54d3d838a13e40bd81a49a6731247a64d2f864e196466f4d25820e3d42632c68309ae381462fcc5f0d3128960bd84f9038a069407b8a2518ca0cac27785d5014e39147854c6588d611144d94a6789a6115a514c451089e0a4a512c1c508d628942228083147528962228a048f7309bc4d94733888a10cc51246a185ce0cd435087b90e660c6431e8287034a03dc632446b88d60cac5b1446b82f613e40e281a501ee12642358a671452338617383350d421ee439983190c7a0a1c632c3030579299e5338edf0882292a235c17b09f207140d28083093238143bd8c791c6a1264702877d19a61dec26b84ef0d0611ac500844918ca191472c838b0d260f7c2d68411014e26e2235c683093238143be8cd309ae3ed431e8cc50d260c642d689b9038209ec2354c6980f231a2533ca091b8a299a142c58d07a5071618f82850389329e1f48ca6816f02dc6a94ccf89de333a66fc4ef0baa33847854ccf8996056c2084bc18ea21e2a0e2c19f038a3bcc0e284f9199e337c6f6832f1df211145e04cdf8e061db421e8445156235ac73b87c31439333e083814f199e07141a6849909f238141cd877b065e0cdc63c817d015611147128e731439046e078811a99b30cf47394ccf838a0d3427c84451c4a10cc54e4c4185e631020e2c4450389155e27780a70ba608fc2ab84109993040423448a385c63d920e2cf69033e10cc2208499029e07141f485ff1a7a107448a8a950156041c6e88e04838b126455d892b1c0a071466448a1811e09920e2c14f067a1dec63c810702fa02ac05888a311420be413c81d505ae09ac18f828f19e6071410589e10a8a029c5814cc98ef631e40a78e3511f2398c5124cbd8bfe3fd2653c4ef072e3b7c0b1840a994b36d42428ca4945310cc2208a291a7e285a652c5f11d49116e277845a98a70cac6a1445b88ae116c1c580e30d531aa42054bc1869a38945584bbf8992314207dc30301f5045624181151a5d2ec62ff8a58975738d4502417f8cbe11cc332817f13fa0cbc35e85ff084a27fa5cac68510ae21545f44b638d0a1afc66f4a61866e2802518c54f0f5524d60c28a52924f00ac486c53d188520d641a8bb291fb0b9c17588f686b30d64699469580921a5247ac01d11c122ae3c1835c906b2e7c1aa8bbc8ee71dcc38e47e388ca33dc68947df9ca61d223cec1b503620b823c7c01d12191d7669b847b1a8d1cb60818c848e0f0a3c6c546ff865a301a367c6591ae9192e08086590656359471e463b8a9e153468545d98a9e17622e1c6bb0bfe29822b2c3370735145607b831f1e2112ce265817488e3041c629817c880b018c65343f18ca618ea1cdc4d719b10bee17a8f64853b015c013420989263322097c49d1ee9043624984db0c8a109c16c8cec80ab041c08788fc80a7082408684f900a604bc02a829d05ce26dc00e80f70c7e288214ec4ab07e10156086812f09560824029829d05c60b9c07d839b00a90a76136812f04120ccc0a7810d00a60c0c5d98bab0d8a1acc5d8829d06320c0c07d84ab01ee3dec2e18ce702de0bec6338f810c7e20d214ec35b197a1d1c2378473021e1db46a68a3a825f0824199810d09f2014c37f85150e0631e4693874306be0d6c1368319003a04bc6dc8d35195e127414e863f01c6361c137893e853b12744db88eb1d0627da097ca21124a04bc4ed4209821a358420282eb06660434029820906661b3a104c2e304da0d54336834703aa2ed416b82df053a0a7c14d847d16c634945e08f21041224d47868bbe880b0ccc1a382f517550e6e3628da10a0e3bd45108a1714620e8475540fb80ea03ec09e4289866a043c6af410d80a604341cd8a3705ce007414489f3155a24ec07b863e8737014c086839b05d61f1449d439b80a60434199828912760bdc238428980a60074556833305120e6a086c10d080a) (q (ReplayFast.packedGroup 6 0x18f42d682e304da1ee419381c10582058c11f419d92ba053c0bc80b5140a0c6c0ce88f9034203dc51984d70f060d6c1ae82e30f720c9c0e082b905820a1c31e873e833b053c0bc80b5140a0c6c3418d01020e3e943808d1505c61cf413687b906260c4419381c1042a0a1c797823482f328e405a8a0506361a0c0bc88f9096228cc662863d0c8a3b120bcc0b5140a1a3c029895d02a205e451686451dae1f246838133182a038c7a38a3309ca05cc19389b282f302d450282eb0d1e014c4ae831b108e21240808179065e17845198ce31e8d05160a7839a816b0d0413c814511f20cfc51980b512ba067450e843b05fe0c7c1b9433f83461b2418f8378833b02d44ae8ed1069a13e40c28a38816b2124423833f032e311c05a8dc7181626ca05ac33f032e2fa40ce8a33016a1cca0cec151108e212418f833f03390516423884918ba287477b8a331da205144ae4ef798ba10f450e4c5d9dee1464423884918b93bde77b8f6914753bde77b8a33069a339a77bca2d1472124c322819f108e212428a8dcd0146038c6a0831f1dc301bc71d4ed1803a28e2762cfb51459383e27685d51c1d0b5e0da81b105ad299e29a8a66800b158c2cc80048eef1c642098c7b0a1a1dda75ac19507b93ace011801c9bf715142eb4c7d869602fc35e84c9099a108424381928e0b38fc12c8ec08d9b075436685f31141168638284fa812731f42d08092822f067c08b475d92961d744a089c112951d761988dfb065e00243ae4e9b865e0b426e9c3331ba512ae0d08ce7095634dc0294ce78342358407b8e9b064e18fc26c8ce69d373a6c78d4eab93ea014c4a64ea594a625b400e8a6e9d371b244dc4e5181ee39423a9c75301313a5e7e084ce9d2b0d2c6234dd5a0123752695c1b10366099a2d1c6ad0b450ea60358146822f045c1808d2b1a8211ec1d44e8b986e19cc61645fb8bf60e42644c2ef191235921c9c0290a660f1422a8393178215fa744c53d1e2939e634284f102a2066469b86c108ee11ec23e86b501220f720cec19d09ca39e2742c0f7009d20de41b87c89d071b447594e1986860c7c0cb81511c3239e60b98ed119f303f467c4e7789ca06642814e73820e374a3efc4d709361f7c7154e71889e122a39fc6830e7e1a5a733c34b1b79398608f8ac69c4b0d147124d7382120ba409649df823e0bea3d7c19913bd173e74286bc8177054434284f11ae60fa423f8451089e106420d85f9017602d42e780270146103a052c7af0fc5027e04f80a5004d325664a87769cb33fa42348d13080e12947104c198b2e3cca3d6c53d006a30643a646318c6203643d64e57970e2ed4182830f17092e1e1828309170d3066388845518310c361868c429cab181479d4d658c620a2a392c2c51ac91c7638e8725000b074400282169ca70d2c2ff80bf1dc138f673e8baa9c570b9415e4e2985ca3a526a2c49f1a89389e1a18ef89c4b047c05f8e1d82a2064a6fac0fd014205da6e9c14f1a2937465e18ef7174d370e06c80e89b432ccc1e28c269b3b008400980a88023007c00880a88aa7154c7104d7999a637ba6b2c7190e563cc4287828a9abb137434c4bff8c1a18245ff4d3d89de0fa47334d0d8d0a1afc6594cf982c637d2670c5310ac20f1c307857c99731d4438b4cb7832e3292653c1130a2a350418f80f707ba00ec5c78e1c994b054427581011e8531a625082eb0cf1317678384a701f2067c275831f1f060c0428a8173073a050408ac4cd02a604525f4c151031d2eae34284e31c4d2e5633686bc958f06646234a67878a0e4215ec3311ac5013e02782bc8303053c19981808ecf02f43b34a0b89de175419686a693ff345c7d0443b89f205ec09281a51ed210ea4efc6c119f112de1a084b6926b123c533449189323f7a22cc49108b104fe256813e914b0ba465b43b9893e0ee2231c2e908c521862498e8890b70bd465c483d8cda39822ecc4dd1a1917162ec840a8877126c083817b09f206940a788610b8a329c62e885b015605f463c877b08751716011883d004624d40bd84f9034a10cc45388a5068212dc2f9827d19fa1a3431585c51a2124d60bd84f9034a008c363883c90c305ec27c81a5004624d442d8860926b10cc2208a8490c311142208a9290bb38ac35d485b8d8e32922d5c3eb0b5520f62228433157110462e68410906f341c702446b8dea349c63c877f08d51d9e1f48fce8ceb135c2698ac68bfb0bfc7d644b78d8e35e2235cecd096e367221dce051ac90bf624d8e0482ff1a146288e7d0bfa277a011c02302fe071423584f902f6069407b876705fa1d9c07b84990876135427d877b18f219d22e1c30318d110ee2568d0501ee170c624877b18f210ec6684767887a1f1468285c309a61d9a2e1c6850b86223c4468be88ecf03dc342832b093213ec3bd877f1ce231e43b68a0b107a20fc4d58cd117d20c0c0e08473143a3684160467599a20c0c03c8dc28b8728645d58aa288770c0c03c8105028505fe0e28023065613c42358d3d01ee170c0bf843b05ee19b408b8f890d0a21845f48377895a3d720bfc1c508d6008c278832b1a7a03dc2e1817f02ee0ddc21dc4f9087624d21bbc4cb0c0221843b3843310b905fe0e2849908d6008c278832b1a7a03dc2e184d509f61dec63c88370efe1db468286850eb2216c4ff814f02fe2e5433e867505c6) (ReplayFast.packedGroup 6 0x2272057c0af0962227a057c04f10be0e14783889d077222a42788f5b0d0a200c0578149066633a43e288408773229c1c28f07113a013c42f86450106200c0ca804f10be020c4018d2d10820c6c341866505ce1e4a1cdc3350615071624c87b8809f3da445488a7038a210433280250a560a4c1de87dd05d20e6c4018197194a2274748804e8737009429581c505263da41de87dd1152210419b814f07720e6c44f404f9ed214ac0e2802505260c7c02743bd863e0e1429583011e0e3a121dccf691152229c1c28f6b113a191429584e503460714420810f09ee0c7c3328025052612c436487dd1cda0ba443b83b901c6013e17f804e863b0c7458141c5877a227c17988a7063e071419e86e106e50ef619e83bc8dc309d440d45e9823e3e4a0e2c1c5032e200a2f3c4c5091514362f3850d0bd11b2e2e38fc48c83138c27f455f89de05d223ac0c516b905c625488a4809339240248170875b04241748ee71a523bba0bcc0690f5e05e20cec1090339083e17282e711d105e623a81a30abe11d41d680691372068432086e109f205e44738e011da105e64dc833509c613e43ae801d02f23604365820f1b3211ec62b89d1085e270a0bcc4f905a21b046db89cb00d610bc62a817913c11d763ae89f51b0227323aec10f05ca20ac6a246e1834202d446e8d81135201ac0a389b48c8326e427c8641003a1b844d58443137a26a2370c9b905ce043c1378f9a8c8309bc32089b48c8f35fc6a24641821e23a42fec2e51f350676035849f05ca0674098455f88ea0eb403489410abe068446485fd129a39fc4a745fd8fe61fc4763455f929e11d42af81a11191157e23a83ad00d2068c4a082e9094204943328dcd09f226e413786c10d0a1d747cf8d0888eb01a436084e30a090eb64e0806885a327d400e89d680d30eb44f98069136e19b41a382d113ee27e470988eb1cc225441de89b907c709bc6ba43bd83460c7c6b743ad80d226dc4fc83ad13be25421d6c3ad1372384c66a88ea875b0eb4363844513ed0eb603489b70cda3a1c21989e48617053c674406980d2254470988eb021227e41748e35066e1c0c69a8d271a8901a64fc8e1311d60ef44f98441139e01a44f6846313b501a670988eb077a27cc22082e90cca126c2798109106620c422484d3189236c43bd877f0f0a01a4397876b0eda349c3a58c4b0dba3b9c31e86470abe038c22a847513720cc4164835b06be0c2c137864107c60eb223ac197063e0bfc2fe8b8f02de28cc5d643bd8332384c47589f905d212843328109138a351473f806b0dc227dc6f08ae715ca0ef423a4ae58d8a2b92573c6c515cd384e7098e6712a1384e70b84b113e631243bd8c790f8a384a70bc4b113e6385c4edc43d13b5385e4f68e170a32273a70bc4b1088227ca709ce35136d331e27580f91f6a129c0ca81511c26331a6eecddd1e6934d67d589cf0e8634d44f98445087a10cc74789f69a6b273c4e28e171a6a0bac4fc4e17834626e269ac35f04de13946fb89f6822f0c7c08b44b9897237ba089c1131d6927162588e17139a385c4e289cb0d8a34d44e184f909ca00742818cff1285271670b88df138a250c76289b904de35d44e649c59c2e394c21a89c4993f327c63a4ddd993e3c5a502c645041228143d946418c8e19046ee4ed191c200744744ec58d923ae627285049c7b25344a78579128537364a68d81128534960d881af0415338e00c801f018234aa533cd4513910dee13e837a907b00b453345ef867a3fd42f7883c995b0cf416f4c9d81ee0c7c6a14c6b9a0238d446e43a1829e1172024c049074131760848d448f2334a471445db8b36186c2ed4401808e10046ff46e78e321e443738f310afe0ba40364bb3806e3272392c0d90e4928ee38c87a6947311545e24a33808e0e8c64287aa945b18846564a2580823972372c57f0dca01b250ecbcf178e19cc5d94689876e01ea044c5dd0bb613c434480888c63115401b8630942705443994a0599a63b5a4d9c0b31b8d25762498645057a31b421348a58212229247ccf91074121766f9807b007605c2424cdc709150d5e19982e706ae38d22e5c4f10b95211e17382bc8f7319146e644d99d7221721bcc31d1f1505e605580bb8bfe289205aca39016a12c451980bb12ba13641bc8a2c8177399c05ac0bb08f605e451d89b312ba02d40cc8d36816b02ec51c80b5140a28cc47c82eb0942199c335817914761a1432f847b09e2211c424832b08ce28b4624877f0eda19e431e87b90d4d26ce05a8a0511f2335451c47b9989e26ca05dcc5d12ba1ee451981791476211c424843d01751cce0ca8d4a81771ccc05d8a1c89b305e46828a3a86f302d450281791476008c1bc8a1309b131763dc8a33016a28140bc8a3b1472008c62e8c6b145a0de426cccd50656352426c88f898d7008c0bc864b1475317651c8a13145a02d450281791476335468288f89427008c1bc863f13650de605a8a0518921dfc69380e31a4a0de23dcc17914760cac42388490d0a1b0471e86b48e7f0cac5d5437981ee23e219fc101190506766938c6a82f305e405a8a05033a0ccc4ae81991466135c18d86831cce23e424d84fb0efa334c34b863d147219145168101190a1104509419d82f202d4502831b0d0606740cc8195146623e426b849b09f61df43c28cd30e961a5c34c835b06ba))) (q (q (ReplayFast.packedGroup 6 0xa723ffc477099d17962b18f290ee61792392c7250dc51fd6220844514f11fa62258ee88fcb2914524802312c51f7621f844514ed008600a801f0042021c64342178b323cd464582168fb70f0420841238c8a048a3ecc6211fdd14ae26d852a882300e420847d5894235ca318c53f0c61066e0cd8ca68f73379c75f45278042149a3d4c2270f511dae1808c9c8ebb14fc5d940538d1e014a04ac0951efd1c9e7ac80128da334ac74046ab82123f4a2fdc27f1c61077e16b81de82ff0ca40bf45e989e232aa2e7c2f51d8514ae2498d228a4f007c734451b820234ba27ac49b1b0d13661968cde8097137c02544b982023fda256c20b02720832255c14f09ae0c6c45544318a6e00d4765406d824e01b2215c4ef09d61eaa208c5430bf5102602383a7080e3b6c72e43d99de624dc21f891e864b09c439386f0850b2f343028bca843b26544d08645133d05862ff8c7c81630d2c2ff80bf09b231f435585ce809f070471b40258cca04243b54013850a3da401284f5050a0d3467382850346009402780130042006c3f68161043a36e44438d1b102201ec060806b01622c5210ec025050a200c45881a309ca231c293851b1132175c36488c10b620e147368c39110d058614281a309ca009402786d11a9e3a0c4188886804b0a141928fe3004a0584142832507b21b1c0bd804f0042006c06080b106822d7a012c16100460c9420480250a560a4c142852700421b1c5d38411065e0c146e88bbd06460872208cd550509102619280e705090c96192804f086a10cc45a4325850a102436488030a56146c32e81a309ca39b419282ff143910267b4828487b30cdc073884482c30f640b0804f0fe61044214880087b30584142827d063e065c76a4161850a0f6468d828507b2200c295851b101a20140b088150cba191420487ff064a15e43648c3e8813068c6dc87d482c30a140b083d9809e0f64404843110190f66142819706ef0d0c167c2ff063e404a142c75d050a102421587b9009e0f64167817b09560ddc2f444ab870a0e1c25484ab034212b43f48ead028d12b60a783331d6209bc00e831b1aea12b44de87da895736e400e889704de12ac6ba87da859f0f64142840908560b3c25484b91a5a36e469b87d590022034293852b0a36200c40a865d0bae2014322900c89730b3c142804f033210d440642cf87b21d74142840908561ee4295851b116a2024137811f1a5a065416784a5115a3d6c1a488bd0da6197470e8ff50c8a094460243d98eba0a14204842b0f72013c25c8385070e02c40c0870318f21db43a18435016a22d433282e7108e12a425588c50fd21b0434284a1028e3424033863d1b1e0f6225cc75d050a102421587b900260094010801b097202d43fa88450332399c6dc87d504de20fc1758f9d0fc912e63ae8285081210ac3dc83850cca0b9c3ee880d116a06646dc88970fb23dac26e84b9115d1fbe13782e706bd1f9600980250042006c3fa8f5b10a51f664068f5b11890a163ae842b0fb20a143f782cf094a22b43dc87e508120bac40d83331012343445e831b09b631643e5874b06c209b47de8822903710ac3ec82850fde0b3c25288ad0f721f9420482eb0bd2343445e831b09b60d6c6b68c588bd31ee43f2840905d6013c010801b1012069406080b105ea2d32167c7b90fca1024175804f0042006c33685e91f2620240d280c1066602c45a682cf169d1fbe204842b0f721d746268285108a1f9447e87ee897312e462c47ef89420e141c487ef117a13c46b3889309421fbc45e801d1eb620223f7c665070a211c3a3876d084e082431e88ad094a366a3eccc4d085512e616c8208895b11341c387ef095a3d52204c7b9081222e4027842b09721fb440d88b118921dec63c8d0110221e143a58f5b118e0c6c3ef8851023e228c1b08445118209b47de882e897312e462688c08813102425887ec8813102436087b9085610246c088c104de1a3c254804f0042006c73b8811018202c45ab842d84e605e2204c7b90856013c40d88b1118e136c20487c10f9631e43a58d01102206646968e2b10a1102627288c706361a0c1c283890d3216b420488328857013c21987d9085610b227ac82b009d12e621888b887c31a0c27a83e109711f6621587b90962210444388830fb220ec7ad83e30ffd20ee25887d9110e1284401888b10f603743228ed70ffe1f1c0cc8d2d0eda109c41d4841885e013a215c04f085e10aa3c9c6c50f2520ce21488989063108c44c442b88561ee444384f910621ffc00e88731b4e222c25880dd0fb120c60cc8d2d10760cc4362834b178510ae027842b086621fa215c04f085620c2366c3470cda09ec36646ed82021bb2418c8311126104441148318846013a415c4331171206e2528f6e9007128c7b747b98f7221b43eec435009d104627783850712029c2084285870a0e1c14247b98eba1ee4434428589520a123dcc6c5009e13946a7842f10ad1e4e67f8e768ebb10cc02746e1976a2e1c5d143bd829e398a1dcc323015f0d0477e404f914e1b8405787dd009e217c1c282eb077a200c7ad8199115234b442086651ed60ee2370c6e11eb602bc3ee804f10be229c175889f09360e1445484d71c0a1df43c28cd30e960af467688410c7a1914042889d097e3322370c8a710060ef605787dd009e335442f43b9940a) (ReplayFast.packedGroup 6 0x7a201bcaff05fe2bc41a6807515e6001c574844b0d222bec1198037024a002456f403780ea001c5748af30d222bec22583a715ee115401b8b010d1e03b437986db0eae1ce41ca82f107ea19cc805861f15f103665798aef060a0362074c44b0c622bdc05387b480eb03a403a800715d2131c25d81c105fe07940ff817715f22bac578800715d2120424182b705422bfc57782dd0ce60b144da40e98052206a06ccadf0c0e2bd203ac02915da2bcc0038ae903e20ab4036caf106aa1a6a014c07515a6001c57480d9056e2b6401481e103ea07e45758af115f201342b080e915ee0f1403686e30e32074c16282a315dd03a6026800715d20adc56c802908961c7c1db82a300da1c9457740d980ea001c574844b08fe11dc57f80d903c207d40fc8aeb15e22be4299867301d20f6c38f40e995f21584569804d000e2ba457b83c50afe1e2438c81d3058a0a8457740d9800e2ba406c81f515e1036603a8ad315b200a40038ae90896049c0f081f915d62be402685610a6619cc1c98af70e3e0edc3724075800e07dc5744007800e2bc4074820101b22b640038af1055201d40db82df046903660038af101d2036456b803505162be40dc87090e323c7c0f78aea81b3036457f80e900ea001c57881b708fe11dc0e68adf027208e41a8803b1de2381a11cc00715e2080407441cd800e2bc407480d915fe00d422580411c860edc100828b15f214dc57681b90e2608e43b88aeb1e5607321a8c2ab04690a7e0208a3081b300d41458af90a6e310c074800715e2036457b829f15d6080411cc28b15f2158407480410e261dc4384871900ea06dc2258aed1e4e2b5c11c83a5076e185414a42398a3a153c14e8238853f03a400381ef15e10a5629b85610af9036603a803505162be429b8c430e221d5438786ef0e121c64074800715e206dc22a875d076e08040f78aeb0ac23c9c56b829f1c0e00ec07580d915de0a5411a429f800e2bc407481ef04020a2c0db84ad15bd0a2e0748007040e2bc20f4c0cd15ad03a60748ad301aa2bb2074cad3005601d40038af1040607a40dc8af915d61c4c3b88ce101a22bec1178ad480eb001c578807503d22bac1018af905162b4c07485410056327c621428b80ea001c1008af081d303a403a850f15fe03a42258b010d3e3752074cafb15fe01d40038af116020dbc4dc82ab05622bcc56c80350e9a1c24387872b0dde03a418d817881d309b45788b0106de26e457f82ab05620a645778ad901b22bcc22580e9024a397c075830506be1d1c3a4876d1a0e31244f88c6f084e198414541f1898e12ec0bb4075800e2bc4576807503e20aac57f41f195da07c403a8247865601a20f8c0750a82001c57881bb0e121c3c39586ef05522b6401a81f1052a2bba0f8caf105522b64580836d13720c6406c8d651b8603ac65d87df0c8a253c4f8819915bd01d6579800715e20bfc4dc835115ea2c0403a86b315f901d603a8af90a6e2bcc0038af105fe26e40dd87130ee21b7c580860b0aba3b242bd82f50606091c0f8829e848f2bcc123829f863601a2123c49d15a21314223844b09761a3c3538179048e239c4f480b513de04246248db10ef60efc0124247876e112c2e48c5b07822bda0f8c68f0d3e16d457d407595e62c040038af100ea2bac10382ff15a626e4015835115ea1acc57e8f350e2e1c2c0dc4075800e07c45784007800e2bac14f824700ea142438587290899181e1b58b00889b2bb4303844d15ad181e06481f315a5113612f856d03621314227844d0902181c2a2852f0b361af2303caed15e60d541388afb0c0e073203ac24715da0a7c579835515f214dc0dd870b0e5201d464b8afa80eb188c03a8ade8c47112c01c803115ee0e9c56a4075848e2bb42258075074e01f60698ad480eb001c575862315a6016c1238aed053e2bcc57c853703761c443758355036206dc226844b08a22bdc3788ad5046a002403a802707f601f404c46f182c62b641e0824715da14dc0dd87110eaa001c57581b1089e1134764875d15fa2bfc2b78e748c47091c17181b700ce084a123c29f15e6001c5758247089e114431181d50525188e4018af4853f2b7c0b4862315a62b5414f800715d609240618ad68c470a7c00381eb15d5143e3118b00853f2b7c0b48aed000e2bac56a829f03e6203214fcad500622bb40dc87110eaa1c3c3778af90de2206c0b28ad90a1e2bdc1fd839515fe0a7c6e18aee8a1f001c575805b0a6e2b5401881b90e261dc436f81b1098e130c22684510082009c04b850f0082112c7218dd9074a2bfc1fa854f0ce62bec3088f130af5206e5768ad5101b033c56946f195f22bb456a8537006206e438587290e261dc40038aeb018a2b5c1308afd0c1615742bd82eb04e1143e1db8ec9039b098457e4007800e0b14577844f05862ec2003c5090e121c6400386f1039a158c0288afd04c62b5a284c50908962032003c44b000e1c5c385850f101b150c29e8af715f60e9c64d8ad48a1f001c38b870b0a13310c01a803115b22b5416fc16315bd001e57a82c70896001c395870905be37040e98af90a12310c01c802b15ee3c3456942df889600040268c43037e2b4c2a18af91e1a2bda003caf5058e1bc457a82c70a1e0b7c577828b000e073216fc48105c6120c0e582df1451200e1828aee853b00ec2268451010e)) (q (ReplayFast.packedGroup 6 0x26242218d210cd2063425488a5068e255a02ac44d003a01541998c23127a32ec17286e480ab11342f583331846053c1378d15068e01522f5c3330bb217ac3e5444d889a248465d833305ca308c372c34701691136199844d124a09bc739444d9846053c226826f0a1e0d1c47846e38dc625b421f89648dc71aec371801d14de1394372832f1a9e31dc19b8cbd140d1b965398c231bde1f0463c8ded1c6a0d1c47646e394a61aec2728d4f088628fa370ccd30db718f43e946c983462ef21b5c36b00d11aee0d28bbc8757247c46a8371803a24e21b5c9ef0b6227521b3cf4112c9009675783ab004a1bd21b2c36b06e20d9c1b2436b9752304c1b58c0e86e30dc461146a18b62262234dc1c105020832348c66505ce19f2346cf970b120d4435e442188423e3233fc56303a21dcc2f1467b8cca0b9c63746799afa0d82337c66505ce1eec33c46699aee25ca330c9c1016919361ad8c6d18d112ae19984aa8c770d5477142ad864e37d2010c5310559003600680208c6319b4656408f84b2023a311c02b037d149e00a85268113026c04445fb85fe17ea012c4a1004917be36385ee8bef06cc38242a78aba0a9a242c66f090a19a44dd43c5882a1792062c0c516310aae32d8cc085530aa41558d92871319b408f83490f3a0f121c3c79b0b6d0c861c38389064108e611c85f68c1717fc4954607868e314416b853e8bd71d2c0c145c9893e14122e2c3310a0916d62da82ba8b73096460f45b59b0a0ae22d5c2731e7116861218be686530ca475d45838ba63c8a2bfc38d12f915966118353182513162708dae861f0a042624191869605860b08ec100260c3a0b0c34b02c202fc2448190895b1aec25686bc8a8f1ef42df8d108a83093c5fb453f8bfe004c679453986622582287c335021e3452284ccb3099a3332282c2e50df238a2262c5c70b1218ba1b6c1d504ee0bd416987b70b061624147852f04360db2256c6850da50b6e33482da80db01b411b449d967e033459c447180d611c224ac66d1d0d11de19b8fd08843086c2d5437186e22ed21e2c5891f2e17ac5ca43218842004a11dc5c1043608ea0c6caa508ee2a9c0c68aa10642260c1e28a4f1e8e1dec63c8e3514320cf417989d300460de223bc32113060f147b48a4e888f067c5de43218642293c447888d08ee2a8c223831b1d8e2a9a23bc18d088a2a82190c1970642302c4e94321911e22341a18151032e063c4d98d18831b06345278321154e0c6c22343bf89ca0664282418d877e346c4c1418b831a062c137824d173d0efe4e983bf149e0c8c0d183bf149e072636481c886431b041908f1b12390c8623b8d1b1ad6260c5528a19182e18f41908baa88ef293c1e28e791305111e1e2898302a202c454c844708662a82223c3c513060d2c0cc8d3114320cc45da832713a50f1622383c50f8a28621dfc3bf15460f1436286d714310efe1e28a1906660efc4e08aa7089b041c1378cf4878b0f14223c91d19aa2a921e2c4b115422a9419a810f111e223424c8083088a1e1c5538aa31c2a1afc6cc85f304da16ec31543bf9ac224721cac49b0b410e4e00e89f086df11e423d857086db0d441324355870e0e2420c801286a317d400985ea861f38fc0ac42f185723df40b980170cfd0bb627686a083d31b8472b81e9060e2e0216fc6651f310b7669386ab01c61f52107c3330662257a01bc037041e26d2162c14f06661e0c1ad42b5823e3a32159c1511b8e387c2f442af9fae04c2156c6031e750a9e3018774853b0a7406680d516290a7658d80cb1695085e04082168537196c689428b926619ec2478495127108e6345868d19e63b3a118c561192907a672b8ba083a7308c0e98c0883cf06c40d9826483a70c3c5f341cd8c76175a0dbc14f0ac9050e31d86270a92151c6854127868e308a074c5310b2638bc2bd40d98b8a177203ec3331d6d01b6160869f0aed00de175820f11b900a638481b8800f001c574803700522bb40d781b7005201f45764037806e001c574806d054e2bc203acbc10af901b60368af915a6001c574803705c60acc56c812708ee120c0a182b515fe19cc0e088e880db2b4c0368ad50052033c576406d800e2ba456982e3006e1204241847704620acc0f3829b15b2050c57582dd15de049c16288dc806f00dc16f8074806f2bcc036831b006e001c34d8ae880db00dc579802915da001c574806d15b203640038ae9052e2bbc26282af15fe12ec353806900ea001c0748ae881b32b6403a800715d2112c1d38af701b20a5c1578aef0c622bfa06cc00715d200dc579802915da12042418af106aa03641518aef03a6079457582dd058a073450441d395b2036401b8af300522bb45788355090611dc5698143024e242c0e6c69f16010366579802915da2bc41aa807508960e9c57b803715b2120c23b8aff039a115429f89030472050a01bcad9000e2ba403a844b090611dc1a682ff15e203641518aff006e07340f48af708aa14fc0e982330472050c471423980ea001c57481af053a07fc0f28ad715f22bac3398f1f147619320e9cad9000e2ba406c82a3006e131425d81d283d3001c57482a315fe01d40148aed089e112c22887b5074e0fd457d85390c2616e43cc873705260b0c17641cd839a2bc20e9c6a7038201a20e6c02915da001c57481af00ea049c56981b7853a) (ReplayFast.packedGroup 6 0x1c2c0e88001188502460d8856f18ce1b2c396863301210a065128c2707820262118cc2d0a6e2fdc61a862d085a0edc79587890f16104c3858f2d0006310a0d5c22b17ce3c246138045186a185c21683b71e12309c04cc43d082101160d587090e32104c002823080230f0c117801103f215440f08c2d0bb630d43048c3517ba01143b480a917ce021c2cc83c516b900465eb8099185a14dc59983c3045e2c246ce801105020f5c023854f081210ac6ff83b10b3a1a1c2ef4281878e13e421683e10fba186c6138c350aba15f43c58751087a20f204cc3c3045e2c243ec8a2d09e2323c0ad8bbc8103009404c808103ee2f5c61982810a7a0c943c5870b03750a062aa8281085902060198099004a02046198bf70c2600ec3b48be70b2e0fe41db81ff185a14c41fd81e517b90fe621681ff0c5d02066198bf717ae026401283f9076e184c0408c271e1218bc27f843d13ad13fe6198bd717ee0fe41db823709fe15360668b5c89ff02046138f09185a10f4153854c87f330cc5eb83f90c5e10b621e87f487f33c2461383f908821042118c1f317b902660198099078630cc0fc8c2d045a011480080a917ce021c2cb8b5d03c208c45ee43fb8ac215f43b8871c87872fdc06a8b3286e3046c013409996660094019809901aa2fda04ccc3317ae026461380470a7a2ccc49387130dbe10f4222900106e216da04ccbd716660f0c040c3f9082100ce5a2842d07f62f5c0198c27085a3c246168b45004a13fc29b8b450062020404c8efb0dd1026621e809887f707dc27f403380662fdc1b2c0d3168900ce01981f7085900ce5a284ff168a0d940408bd70a860edc1fd80328a1f32845ae40338066143a2a6c25d186915061e0839086cb2d141b284ff81a62fda1b8c59717cd0d9621684ff144a309c2168b4506ca13fc1b88621185a020401983c10a6a143e3a9839089ff0d9421684ff168904de09c813702dd13fe1028625018e11de1288b5c86cb10b45a2802506e21fd2040c08100fe0d92216cb3307fb03445a243e18a9e38821b8c3fd07f630cc5128c2686cb16845ae4325876e08140f58c2d17ba183c14a427b83ee07e41b2413b8276233202ac56106490096012815100aa17cc1a58d8d0162004c13d81e71f2e18b21b2cda118590156012805503322ef202ac0551ca6009202ac055155210a455a4055887e1be2012c05506ca009209dc78f122d00960128df90275012e08482e50c8e0d6a012c13b1d4613946a78f1b004a012c1b88d7719760b9450f8429144d0dc61b8892d0852248a1b8c333029e00741c088f08097012c00e8a3f085e2932025ca49085e297a012cea30be63c6c5858b0709ca353c012827b19c60dc40258c1305d60b944af404b85c62c2c5838f1b09ca353c751802504f610b41ad874519a6004c2f98ea7009633bc23d84fe80970b8c751801309ca353c340868b1f2e30b431485ad009630dc74e8c5b184e0f843388477131628140c644779aba1bca025c2b10a9a1484025865c885b3a8c00985f3065e3a6c10783311af6079c23d865f12c208e4502814312b10dc678d84e51a9e233c21c88cc804b232c4b7895312ce00944b1413b8d7604ec0a786d7085a0ccc2238e3507021c0455588b71172334c4f88371159a03dc36d83e4888f286c00e8a34885b294400e8a6a82771aec5de899f130a1b5c403880912d6256c1b883310cca0b9c4d08a0518260d6c07b899502761d143708c8286e313c475343658d920154223842d06e2039c1b2847714690d9600e8364885b111c46a899f01ce17ac4ad43e1931215fc4cc4183840a2cca02ac0550a820f8435d8183085a143c3348cbb05ca1982334c10704de374a287c0550a820f8421686bb03062ef45d5863d1382143c438886f1ea5143e7598c1713f910b635d8183177a10b44e0850f04de248400e893c8a1f19a447d814f0a1d19a6759835711e110b6480801d1211060e5d5863d085a19a44e08183016a268c17583310cca19320c1c66909c61a143528bab0a9a18f4347826f17ee1a8c3de86b90cbe19ac333832f03061d1c3b68c69101e204462781788d4709cc71946698d1e1fec3fc8d5102f110b634788cb11ae09bc2168bf686e30dc448f45eb85d20bfc60945419e36111c02a854112962ef44f88eb313a9150634284f10d4a1a8c2a685eb177a1504759889111262aa437c85ff0a8d150634286a50d4615345358ac9116e22e42a3823904de15022f5c68509e21a94351854d1012201c2a3880710121a146b443e19ed201561f0844700a90f8602a83e11e361c144ce866912d50f8602a8f1b07c200745648a6b0bd62b321f0ca5115520ccc137814f1846143c3714055977a0f8402a81a3133a1c7e21f898487c301541f08bbc8e0b17741b58c3287c3068c1f08495955a007456643e1869a0f84554818515910f86583814f0e0a007426e8def07c21f0463c8e35156e125451a4705923e2aac37c849506cb0d9450d46f9886a2a6a1b2c33705d20d92379c97f071a266a375c6451f4d1b8e1a38a1a889b17644148d0080ab1aec3718055089a26944c388d70dd60cc405a89a305d61bc617a8c128dd7268c175835b0e8a334c3e98d210c7a3a744cb444d887e1132334c26f04e62fda226c44d065e0cc44ab8ff50bfe10d44c0444d9316233c35d84e51846060c3a2874719a6))))) (q (q (q (ReplayFast.packedGroup 6 0xa0436283c5040610540ae819902d21a3c258832709ca0c6446488e907c203641abc26f029e374c1998357020a3ac417d88f2882b05940cc8327063209bc22183fb05d63d7c3a28cd306e237bc6908943128a3b7c4a443fb86e2253a101c3c505020c9c18c820306b312c413783fb02a233344e288e911ba00dc1ac43fb89620f72101c3fb02a233341e284b1064e0c644e280371ebe080c3a385791a4e31744da43fb878a0a043628327063209bc1fd8db9138a0dc44a78e3d05d6080a1fdc3270d1e17741fd8b2507fb01ac4e243fb8b62251402989d8878b1b14258832711ce1b141938319078a06641fcc94d1aee27d21e2c2810d8a0c9c1e28151199a02d417285e113ea25744f443c585021a3c36283271d5503661f48daf01b2166c1e28c8e86b30cc4332835887eb0fd47af40bb84de053c1998f731d6202ac05d892c87eb35e43a243e191d23acc47043dd91d2014c46442d185a225321e3c8d700a624f21e2c47f1a750f0e1938068840709bc0358b1d1646080c58d4375820a0bea1b8c1071ba50d9619388e8855f18f463442a789ba063214ac0cd01a62c32140c32702f109ee0688b368463136c2ba422b89420bac08382ae844f026c63381631db1050e23d8142844b10a421e8a5a842f13c40a984ce83f324141748a0283e713bc3544015802a209a0f6c4f103bb07740b741e58b761ef2077c09d01de38ea0f0c5d10a8d07760bb8151034906ae2c9867e83271a1475d418380b21e920aac4bf192502662608e448127371c1ee40919b8e064a046c6390525022669d847918ad0136060804d19210206240801080eb12e43da404d80be0302022c413000900ce0ee8370805b04e45dc4021876e0e8a008c16b02b6133a001c003006600840fb8b3300220ff40fb8b3307ea101c0fc8c27185a07840fa827b0a6a00b441e8bdd18261d3c3aa8757009a1584373402197ae00cc010800300220fd403a8b3301022f9c0228b4500620224374870d188614dc1028c2c808b092c5ee8bd704a22d741028c2d0ac2011465c8c7a80eb008400180cb08ed00ce0018021186600cc616824b17ba15841228be70b2e325423b403380060084019807517b902060018245004101d661981f917ae09145f3825116ba1ddc3848927030500ce010824b000500860018011186a008401981f71666020461683fd0aba2ccc1fa8407184e3684304853500ea20f2040c00303f200ca022c53707ea101c61380390a8100ce5eb802100220fd40408c2d0a6e00cc5f38045168a02243b08f14808b0fd4022408197ae0084001801100662f9c61a820503da2ccc5ee82171e6a2d1438b84070e16069c6134033800600841218b5d1952031c5a240219866000c0408c2d006600840fb8b32804300cc61a801107ea00843ca8719011a31d45ee408d83c2000a019cc3500220fd4010879508261c64001803317ce1c845ae8249000a2f72044c031190100ce00883f500421e643868bd70c462ccc3c687950e32180c0d9803317ba0a54744890d1e52069c1db8b45006a2d74613808b16da015c1c280ef1c15020600181f9000630cc0c18bd70a7a30d4001808917ce0204015853d0492143a044c53d006602066ee8bdc80670904001cbf7010230b40198003078600441b28bf70c2a0fd42038c2703ca14d41e08bdd0ac215f43c4878b0e321d440e8800107210206040803397ae2fdc0198c2d000600441fa808880672f5c5fb8011000600cc1b286170ace0fd42038c2708220edc6d4403397ee30d43068003078600440198081185a02345f3859906ca101c61381e5078214d41fd8bdc811b30d401980810c5a000c1e18bf70c1a004458482270f5213b40fd89f518263a2c34e80928067000c5fb801107ea2f5c0198c2d0113034c5a28045880e1f6c613403397ae2fdc2a68bf7186a000c1e1801101a62d142038033184e01145f34033845609641038032800730cc0468c2d0a622fdc3088003078600441fa8099168a024461a81e517ba15840448be704ba11d2048cc33002202345fb8c2d0c220fd42c9855d012102666198c2d07ea02642988bf70c220fd40f28bdd0ac202245f381fb044a096c0194099986630b45fb8c350aba164c3088091804238b43ca408d800602060ff83c280072f5c5fb8003185a30cc309853d00220fd40408bdd0ac202340668c3516ba09745f380898b2e399438e408197ae2fdc0018c330786022412b823703de0334040803281130f0c5fb8c2d0c2614f400883f5186a3954153855d0f320edc1e0870d0f1a309c0f7890d0af6304c01a8e8b0d2a2db2001cc3317ee184c0088bd70a7a0fd40448bdd011a30d40668b5d04ba2f9c2cb85b70f2a1e64209870d1e7a000c486408d8a7a39543ca87990e321c347928001121902260f983c28103098c5ae403397ee15941ba89b8804b0e6c05a4011804a00cc0408b09012208bc008803b01520224616808d010e05548008be70132186c7f784f11bc902665ae8c350c1210542cc85e503d62f72044c6210a8a0222048c011012208cc5fb803b013102460088bf70076024404cc0a9010e1532048c01117ae2fdc01d822b01362f9c0d58c2d0c2a08c42cd8281076e02646138385074e153c215832517ba06c402d856f01221cb4297864f0bad0246584805b01221532192c5370ac20a543c4878b0e32) (q (ReplayFast.packedGroup 6 0x125624a89a089eb3ea427a45318936041c37e8ecc8a13050c05a43fb8a2e147c1fd4507864e3d9a281c813102a1104219897f071e264a273c5e70d79130677f82a10c72199c4108234896f1b1c0574477865e0b3a036c32700d911be05b8320884318f41f243298cd6199c6278685064e0ca417686b1084111262198a5c857706d40d782ba885b06d428e81af0a5a197415d43fd83820afa16dc28f05b50fee68b8b950b4e166c11b42118efe1db417486dd0ae608420fcc8fd03f1079635f81e481d3157407443f9864e3df213ec32718fd050e13e814287eb0ba4216421788a2085a1f2c32707c90f7619385aa878b0c9c36742bf864e0afa160c32705810aee19382ba85730c9c15c43c3864e350a108c32704210e361938d5685bb0c9c16e404f864e013a190c3210da10dfe1938f7686cb0c9c3554359864e16d2074c60301d10d5e193875886a30c9c2bb414d829a3dc21a7c0bf002638fa195c4a511490c9e195814c863f3b9c69983e6830310f4559410b8666053c34184d7091e312467482390ef61df43218c790e76334c668818106260c4434c810b1e7e306218cc3510c510b463228238855310cc5264281849a098c314414d85020534005832713e10a9e188846f0216322411c428188ee0534140832700d2135c733894f029e1f144da839b188a27ac3808fb519a633c2140c477029a0c9c474806909361f7c70289b50ef631e468089df129d091e31e823989ae20dc66141d5869236f20b4c2e719c905360a681d5078505361e18477029a0d2c0058dbd064e23940b4822b93be26c20b4c4a105d6002c18c86650662042415e8a050a0a19343a389e701c618f46938c8514cd05360a683c282ab0cc4173835a829b3d1c3c2874b0efa334c0a684771a42211c19389df135d05367a3877d19a6135c23b83190d0633b40a685ad064e18f41a5831f001604046418c8508f611f435b8c4702d205542aa41d5863211dc0ea822b04720c9c3418cc50c7a19147da8948847311dc04181d4845711dc0ea831901060c9c46486830fbe33144a0863d0c8a252419f847d05f50756005831904560754193814f06660e043e289b08457002c193894a83ab002c19380dd11c9059e22484db0ebd02ee1a380ba829b317c7a341438be60d040f386c70be612dc1a08cfd047212fc0a140bb8cda075445087cc814b139c1a74059803a24b2024c5ff0299006e0cc8508801708ac02c831f064e26e40bc801b1e3602ec18c800b014a3bd428389c513d627d4474806b071a012414040a58632006c05d8327063e26e40058f1b033227d4474826f07f5002e0bc84e51e3613e405281991dea141c00589c4814b007446482d105d60fd202cc327063e139400d8f1b04560c647518d4f014a3bd44e2817913720164005c05300160f74153894880171424005803702ce238c1ac88dc814b3a8c19384f9014a007402c40a582ca066400d84e51a9e0c9c18f8f1b0176250c12384a3055202944a788c913720bac597424780363c6c18f832709ca353c0cc82471286253c4648949054e26e2123c327048d0b666bf8846854f01ac287422b8176006c115831f06560c9c1b285071e360a9c1ab8a3e854f0a9c02982d912450a9e1538a7c86cb006c19380bb09ca140c23e8e9512890d66332818a86af3c6c15382d911c10a9e5598a5707522492115c31f065608ac0bd80bb003613e418c8f1b064e0a9c2608922854f3c6c15382d9937203744ec42a79566295c6bb8924845702ec0cc83271289080e71a80b4818b0314589415d96ca28e45e7404989ca06640a8800b00922c8205dc01b1e360c7c3ad82a702ba0c6416c820301762362101c15d054e080c18c835704560b6600d83be854f05741bf831900360efc1018db704560a9c217892d029e0ccc1c08df911e50a9e48a8917029e0ccc1c08df911dd08ae19388c882bb05743ad418b8c8a136c10482d9198505760c5844302b9062e0c5801b1b6e0c641958327054e0c9c00d8db71285062e0ae801b1cee11f40a881990315057600d8db7045605745238203085e2972101c01b01110576115820302b908ae00d82031b6e315c23d801b06320c9c4dc8ea30e4e08ac1b8826d0be618b435a8ce31f2d0a9e15380dd13990a9e6bb8a9684571e8c4a1806b02f210bc4c8850f1319080e0cc820300360c9c1fe8b26811317fc044422989b60a9a00dc01b08ed080e27281991b72002a0aec319064e0fe206cc73d068e08a43db401b8962006c1018364803713e4258801b01b2080c19384c081b3080c258832711d21b1418c83c5064e1b04258817906b205a4272815d01b20d5c19384b100362322101c327078a09bc00d86c10406019c18c853107f609bc175822b1ebe1d1c3b68d2707ce32d4082847319f6082431e8e9d05f62562298c26f0a620dc44d3453184de0bac1158f5f0e8e349c1f38cb506ea25821e3c3c7127d006e0cc84e5040612c400d405d9ed6005470540598852278a00dc00b076e0c9c4e2401580b201742d2400b82a2002c00d885c8017054442e80150016006402b80928a1f12841758d21140a1f242398e6a89ff17fc5df8418897312e448344c191ea232225cc2e9016911de18f875a88eb1bac1184203863e080c3ad444d914a1d1c423442d8cca36b220ac33507010f866b68f5e8503253c22689d88407) (ReplayFast.packedGroup 6 0x128c7b7831b029e0374199838111c21f3c46e8df90cda239c0de844311bd09d613a89e704fa2fbc4dc427d84ea279c0bc800b09ca12c4471831b04fa25240cc8151138a05cc696849f01c617144d7427d84ea279c0bc84b111c603744f54275887a1114220818d13d2271c2198d3f13b909a61758fb88477352c03441a38c2a068a10ec0a71b110846274865483bf2ffc6018615187907260e48bfb0c0a2ff20e4c60f0c1230020d1c60d0c2630ea0c2c96500462952095c3eb081d045e17c9012817714fc05d40c9897a12ca03dc68b07e101b67b482ff00f601b419181a31fc901ee08b80c900f601b419d82ff06720b5c408836c822f01ec036833b0192267c22289a2819301ec08b80c9159903fe27580a102c61f8a064c06d067209d403d8117117222dc064810709ee053c07f8ab7077a1c043818d27025610a4555412b8d060c8c19c82751172049410e8abf0516059c1ef85570392038c09580670b9d032608b807b00da0c8c17f80c91271045e03d811700da0c8c0c28445159d045e03684d7022e3b343bd8c7905fe0cf416b8323030a01ec13a8445118203fc1de8ab883930bfc19e82d70646053429381c700661e5c318411780da0cf4191818500f6045c222893c81ff046c2ff8b95097e1334156846e8193067c7f2407b80da0cec03d80c90aba087403d80c9064601b419e833b0aba03fc0cf88bb117a0bfc13f823b03820fec0e440c980da0cec07f807b00460c8c0c28445134901ee108806d06760c8c17f834d0cda0cf40c282d700f603240ef8809130a16c4341826918823efc3298443071a25e2134c2ff132a3d84071804f05a5077e03680ff042201ec191818505fe0cf416b866d1d66224c08d826918823efc329865b04fe070418e83fb0142026c0ef426985fe0c8c03680ff042219b419e807b033e3acc44982d704fe07040ed83fb1e4216440e48df3009d01ee17f806d067a0b5c19181850cda084407f833b069a126426b80231c0a1df4669856500f6310431e8fbf0ca6110c34186930b6220041c6897280f70d34036833b04220c8c0c280ff004615940cf84d7093238143be8cd305fe0cf416b866d0d0609d413485b10d2618f43228c73100a070479085910f6e076c1fd828f1b1601ea134c18d038a070479080e3009d08460368211043b029c19182ff0439084607f819f042208ee191806d030a0cf433680a705fe0c740ed81c10ba60d4407e8df30bf6163c13f856d10b5072616b81c88287191426d84ef18c6334c0a1421d8202029429083f10c0d0846191806d014e0bfc19e82d704ea08ec6f88013039307043db87071e41061617f8c988287305422b869301c60e2c2d68d4681ff01b4191857281930614554406d80da068c19181c8818b03fc66d40af9c8e031406480cf167101b61bf821100da13ac19182ff015e22e451a8acd133e22dc71a86830e02334c080821d155609f426e84290c7a194c32d8ab70d2617e42d685b115920a0c363862a815f084403680af118e11140a18ace815f084418b8e93093601b408082ff078613ac702877b18f202bc428895f06f210ec0a78ded077a09f40be832f144e09d432d80ab0bfe3f0c20e82690b523442057c49b1c0a1df466984d702020c8c17f80af036e1b1c4d1868303820b041fc863d02a61a4c78586a0862f0df410887ed0aaa0a0c2198441071e245a108c37f00da084418b895b06460bfc00e821d14350c5e108806d062e20241a0814313390d06080844312f23b7c38f431786fa01b4108831705fe040419b8e3506ca1c0a18bc32305fe0eac10ec1011e16054c0e083f8842301b4108821d0fee111428442118422087418b8499096d0c5e22289a50506140a10ec32300460bfc13a8d5884230df419182ff04ea02bc1a086c706e6008c22288d68297008c4b0406d8422052c1bf8acd157e136c1be8939146a0424145832305fe267c13a83b906f20cdc71a87010e061cf46318d2703820d6414384c1062e058c10a806c82970dfc10882ff043a28dc515895b003a286c053868303820c742d6814b06a10876283821105fe087419b85751c690876174866502120bfc10e8d5b1b06038c03385408a0f08441be893b11ee23541d5892f09b6029c32286831c6a1c04669879f063912de702877f0eda349c283421184220dfe0cb837884230df414582110cea13ec3bd8c7906fe28f471a89a686ff084419182ff06fe111425b89a289830d040e0827f05fe0c741a880e3098239ea1bfc37d04220a2c33a84fb0ef631e41bf857906f210ec21e8a1e8af30df4108828b0cea13ec3bd8c79036e0dfa2a0c04f1b210dfe71a88fa84230df414582ff06f2008c1bf896111b6266c624827f04210dfe1be828b06460bfc702877f0eda349c1bf8507088a12dc05a45078dba3f341f3437f86f20df401182ff11a6071407181c106a20c74053843d119d0df60cf85410a2a1dac053837d09d63d8c1bf437d84ea03dc0cf832305fe141c1be81c100da013c3b1457781b6122a2bac2dd0e050846332877f0e8208421bcc2ff06820de22b9c2ff1fc915be37d83f48acf1354269818c8acb06144c345418646028407a8f10871f1fac1c7892c81ff03e407f85408abb268400e8aac8aab24f422289388a9b04040b745478a7e1af22a0c13f18cd14f65f58c0c8a6b2fe459a80cf168d))) (q (q (ReplayFast.packedGroup 6 0x4fc1624009811e04644dc833d024a02ec00483688177023c08c89b90036126c6b580691c0a1dec63c80bb020e0ef40a780e702fa02ac66c89e281cf006c047811913720cf40118116817713ac073833b0fe22534221894300f6040413c84a5053602ea08cc197003604640a28cd500d220b441784451d8e27d208cc197011e04640f687850e9606dc13786cd129907b600d849b18923814220827500d2379c4a141b786be0bac4a741a18f0238120cbc333003604640db86cd011d04664ef808f811e26e40cb8331011e065c08c89b9003606843f887f30fbe01a42788ea7036f11144a641a185ca042400d849b08d61e1c098819b81aa0d7a08cc1510036126c08c87490336341c0894119811e26e40cb801b023205440588d9705ca0cc41af801b04de10cc4f0419b8d0a13c404789b9032e006c24d812509f21d1c3a48d271a0e38a462480e304ea07b422584010cb211a20cbc08f1372006c24d819700d238143bd8c791a0225040a880b1086626b20cbc01b032e10f44d5419780362d8c0bcc445016905060218190824f1ed47fe82c082331f7c034408f811e049c147801b08ee0512047c141024e006c24d808f023209d46248cbf0efe3ec403441198282006c24d8127011e04640bc84a50882250a0bcc4eb0282006c24d8127011e22943bf8f4702f1046600d849b1a32389c23e80691c0a32fc3bf827509d62292047c01b128234641a18e27091204645f48069011e381434181e90efa0a4c65b8cd30c6a09d43228b8b046105060a0812706ee253a0a0c9b5028209d400d81b702f33c1403441419b8a006a093c34d024a065c00481270282006c21d801b087a27620a0c197024a0d34004894f024f006c01189410882250c231843d1289045608084eb094e3c1c1808515033e1dac76983850282045405241139c0a01a2052c4eb064e3de203ec3270a99006e05281790962044c4dc801b0d8a049c0cd81a10c8a136c0fa88e7119209bc03e41f58336029408989b900361b14093817903ea03744a641f5814a05e40cd81a1022626e4175819d86360f84690419b814a044c4dc801b0d8a049c258817911d2253c4fa813d84de0b52093c4b109ca05e40058151033234b44e2817301c6049c4da831b06621724474412782f2068401bcc150eca1f1c690401b814a0efc00d8113137202940bc8037129e0684175812712ba2502093c17900160c6c37840378036044c4dc80a5096205e409380371f49049e08989b9014a05e400581268037044c4dc80a5096205e4005801b119204f4093c31b0666049a09ec0a50962044c4dc801b1192044c4dc80a5096223740bc803719ad006e25881790036066446e8ef504ea23a401b895c82272fbc05240a9864e05ba052c0a9014a26e4198819d136102a609e83270336065408980f70152021c0b7419b814a26e440f882303363b1c034831b11ca06744d882e502120d6c3a2874719a6349c6a289c913e2348413a84eb065506764ef813c83370c9c09e80a5137227bc137819b03ea067411541f582a206540898dbb049a2e4a0cec0a5137209bc472819d1392066c1ae874519a608ec034868503e908ee05289b90bb227544f88d2108c609d20fac0a5137209bc472819d13920424172819b06ba1d1c69387430e5e0c9c2788de713e209d4145866f0cca1f5416e863d0592038c22a86a7050e07b415f83a703ea2fc20cdc0a5137209bc193813d063601a42788685142627c447282eb08860d7c16b89c90e861d1c4d88de70e5e1db4693866518961f5416e810904ea18f4071845505921a9c0f6828706120e9c65482bf03ea2f7a09ec94b027a26c405289b90f8a09a209ec14f014a26e46228c790e8604f4034884713e104f60a780a51372311463c87430666207c4118ec713e21fbc4f740a9864e2e3c0b7813d015102960cd819f11ca065c4a5834d0012207c411810113e2007417c89d513623b7c05289c90bde110c4f7419b8336239411d89f083370bcc0cd894a85e7350428a813d01ee0c9c40f882313e2007477089d4858b028c077423b864e207c411823b12960cec65b8e191c4e26c413a86c700d20ba4332864509b61a0c750820901c61ecc5c78cd306d61a4a11dc34d064e00744ea82f91362046c19e82f30cda0dcc16280e3020203f413a823b1ad601a211dc01d13aa207c41183630476157c0ed8c66858b13bc193817302de13341628b95048a2e0a17cc14f09420ba419b8e3508ba1c0c07182ff06c90b5e0a8873304d2277c4a5426991ca207c41183331a0231e43a182d700d23b1c4f8826913dd0b5e47282d71a021c0439e83270666053c0bd834d0d060c6c1888313042a06941a38e5685af23944d882e505ae3e9403442d793620cd447282e5103e208c76389ef1f721d0c63c8c6a85ab0c6c1b840d981b21c02162c11b137219b419e89f1003a08ec05189d484770b8c40f8823003a275404e8fd8827b028c01d804713aa350478389b904ea04f417182f7136227c400e8665129628140a88195047504f607b813d032a0e4c4a5428f9ed201a2141cd0500d109fe26b831b0589068613a827f138a066413f81a109be250c6fb81a1129a09fc141843f12890a0e4a183971ed509fe22184a3034209f44a68dfd1d462514211894684fb06642f041a183420b544dc41a182f2014c0d084f9003a) (ReplayFast.packedGroup 6 0x1a140a882b1011e0ddc152863d01c61de44988461081909a60a882690abd0c2e08086590712375c1e241ad864e2ef2082c06d120e0f1c053830b127e0fe418d814f061624fc1c080b5127a04140d6863d0c8a3a744984105868e19b4185893f0d06053c1718e030f6e04141438da28703053c1c0893c87f30ccc48343c780da0c2c27c817b120e06941e3430b8d0a0c9c278830b0cae0bb4353430b8fce0c2c1fc80a705f21cfa1fcc30b0866182a185cf69127a13c448383270d0a1f9c1fc86c1014e126418586a7078a18f44988c490efe1db421383fa861724f41fc86c1014e008c34287e7054a0dc4325829b12621af419786c1014e13c43f3830b07f705fc05a43f9864e1f9c0f08cea87e303c41a743eb82a20ee619383b880070c9c00143559b3e294a004c35500110846108800881ff03fc004409f813e0022194c32900110f961fe8008844f089c0044193832600221f0c69b00110f7e658800887bb0f74004431f863e00220f0c1e100110c7618e8008861f0c3c00443bf9d760022156c2ad00110ee67548008809f013c0044317862e00221c9ce0f00110e3e69e8008871b282c00443898a3600220bfc17f00110e1626c800886ff155c004437d8c7e00221bdc59100110b4e169800886430c8400443799816002216bc2d700110b5616a800886ef3c2c00443738b8200221b8c5bf001108ce1198008838f071c004422d845a0022117c22f001102860508008843f087c004422384460022110c2210011086e10d800884330864004409b813600220e0c1c100110db62de800884ef09dc004436b8b9a002211fc23f00110cb62e9800885db174400442b78b8e002211ac23500110ac61768008854b175400440a780da2b241b5899d06da29a45098937094200240a88685065a0dc405385d514163c2c31e82b1054a0adc708823f016a09b41b9867a86e30dac4ce8151016208da1b5cac906d618f41b6800914d200745548371016a053c28d8abd09263d24213437186da13c400488b302fd0dae1b6868500120cb4176836a86db0db449b832715962b241b28a691cce267418d8333029e308c1c086e486db0c9c565800914d20db41b880b502120dcc18d81c1057a1d0c3a3872f0eda349c6a28ac90da60fd436e832517ad0dce1988a6886e32b2c1b68a6906363e944ce834906e20c9c3698c2286db29a417280b506da0dc6534833306e10db61938a6905ca02d418d836d06e3277c4ce436d824a05ec0d2884286d72b2400e8aa8843b08740044369864e05ca1aec34d1f5e0d741b2c4b10da50d76509834c81df028c077434d869a0d6e036896c869b399c1a689a31a0a265c258899d18921dfc3b6849909e2002407b880b02fe02d42108426869b12c41a686d286b30f94004435589e21bfa022c719008903160b68bae8027004c06240b7802602da04fc013013d0d0e0098eea8683004c4ff432980260ca20dec0130379089e009822683cb004c0f240ef802603ba019c01300650cf60098eec8677004c42440938026024a048c01301210ce6009868c8657004c242432380260e2218fc0130b05078600981e0863b004c1b642b380260aca15ac01305690c660098e40862f004c36543138026371a180c0130bed0bfe0098fa085f3004c73e417f802605fa179c0131d8d0bc60098cf885c3004c7cb42dd802617a216bc0131aa10b560098e38859f004c3cb415980260562162c0130bf1040e00981028537004c688428f8026345a146c013190d0a0e0098c6684f3004c29740278026009a13ac559063109ce4ca801d157d09a604e80a3047b004c6e38c4681db00d40764237847608dc2148433155108ee21a843f088a2a6a11bcab5087a2a720abc157069d08c674f8008845719b40d881b50692047c170416582ca058c0fa41f78ffe14020fac28d001107b611b8008836f301c0044141833204540a0819f89ca002c0cc8ebc804b0d1c0124197802606cc412417d82120ba418f4179863608e208cc273001104560a881990229045e2e580088027004c2ff835480db01b400441158016386a089c32d0011023e053800880d308f4004c327011e399c004401b8f0a1d2c4234009801223a4004811500d2044c4dc801b1e8e1e143a58117108e237208bc9df011d04560478a130012045c08a88e6822f1f3c7ad8ec6822b111400d41138036023c0048faf0fa21f3c70c86c7022d023e00d81130232023c3f887f3129e25040be87850e9605e40348847137204540cf8d410a2a09d47bd80fb00de250c0778497128905e6089808f129e05f43c2874b023225043f987f11d8e253409f89b9033e065a09fc3310fdd023e08c811301ee006c09f802302fa1dec63c808f00d235240a481971372311440c88171d8e05e20cbc4f101ee05bc3618d41060234e40fb803b05e1023e089801b023204fc04189b906021dac0cb827502fa1dec63c877d004603dc71a8677103226ac047837b1352110c05a41978036341408a8069010626e20bec01b18923d1c1418274827f006c4da814f066e33a413a843d0882276428c89cc82331f14089c01b001223a424c87cf0fa2232408c88dd1c6a111463c88e70ef63b1c08941198012232408c89b9003623a4011833d059d046600d88e900461f3c3e8805300d23b1c08bc44511cd039e13784aa8177154c0b7408f82de)) (q (ReplayFast.packedGroup 6 0xc9c0e9400d864e00320f4c32703d1085e193823e842b0c9c290420f864e116a100c327046907de193828c83db0c9c60d41eb864e30920f2c327177507461938bd2839f0c9c5ba41ab864e2f420d4c32703d905ce1938b6082df0c9c5b34169864e30aa0acc3271621052e1938b6882770c9c5bd4121864e2c7a088c327167903be1938b2881d30c9c5c240e5833e045420181f681870fb440e4087842e0c4a040c32701dd01fe19386850562194432b83290a8d01a676081b108ba056202ac32702de333c1bb40518be6079413b8ce2806319746e48f5680030004193827703da096407a85f3043618a4002c58905c20c62000c32704ee07b42f980050062094c0008bf5019a2d6a000c3270c02164c0288b5316aa158c33f85e3000210ec3d04051864e180402880cd17b1014602881aa80630c9c13b80f50be600c41e386b880630c9c2f9827703da03d401884c90b521af4230829a80630c9c36385f304ee09ac0eb81d91af6048414a81ed00620c9c2f9827701ea07b414a808b04d607640eb8055064e17cc35e866704ee07b407a821b08c5015619384bf099a11a40b94031864e022c10a80f5006200140b1815b00aa1a04170828f06fe071c0138091064e06940888f8f050e170c1ac8e4f0c7a01a41078c2101d23072034c069031a09cc7598cc5133501a6034849507fa052c185816880d312441148cc50d2e1f043e487c70e7604cc3b6831508ae053c1b3842712b5015604086bc80570c9c01540318d8a17cc13b862a805f037409d402b89c613da002c32700562fcc0028c2f01a6033406a8b4316b22cc45dc8087005e06642ff8f1c805f0c9c0158bf301a62d0c036802f04de111421f808f14a100be1938005185e00ac5f980cd16b203545988263005e07ec12e81ec805f0c9c608802b17e62ee40698b43186603345ac806d000a30bc5828c1f06a600bc30e8c2904c22f6c1638054805f0fec20b86ad002100ae1938005185e01a41938031168600ac5ed8005185e030c59881cf043e093c1938c1f03fe30a42b08be500fe01440d48777192a074439a87a70a16144c288871b17c20a841518b6b186200bc36c8297058e19cc32480e505dd073e1938005096a30ba034c25116b100c61938005185e09145f2802b17b608b45ea82510e2a2d62016c4b1020900ae1938005049630ba002c1c1064e00ac598800504020c9c0158b31000a1204193803100562cc40028bf3047e18341038bd5185200ec0168e07076e0c92016c327005900161938c1117aa07ac5b58035000a01a4193803104aa2f6c5ea87090e32073a002c32717aa07ac5b58035000a1c2403441cf839e16e2002c32708261c640188be503da09240028bda83d70c9c018802b16620c9c02b8197023207b2034c32703722f52015c32701aa2fcc0188bd504922f6c014824317c900a60158045005100c6193803117e603345ac4031864e01a4598803104422f945ac87210e461b540f583270a322d62034c067064e2d640658b3080630c9c5ac8b430062030c5984031864e08fc102832700d208fc120832717aa30a429b8b4300620c345ed45199e522f6a14bc297182112060f78bda87b312041ec41f782be058c0fb4515864e2eda149c2bf058218e41494295864e0a52284c3270a4d140e1308b7c89b3147429485d701e911fe0db81030a050ff626c8a6c87b311fc22783d8844b089452843fb87fa0fec05345079ada33b212dc25d04b50c6614d86bc809f0704027821286270c4c18c429385ea0a4a0bac0f7078503d60d781b303d902ee05b8fcf004d004e7da80f91e0e004c05d40ef81de05d407a816e86f7019c1bd450382de05cc769828289ef1b047e544e9834a2c9a26cc02312e1027608d809c814702dc31d409d82a20ad2019c0a3013a00ca260cb51018e2cea0c2c18514a1052e0a58a3c88d706d423544b78882357a107c20f12de0cdc50344b5848a01a2259c5a70b3607b2255c31b0359127e193810106ed125e26381830505106e04d802683e30c9c0f840bd876a02f420d417589de03bc0ba448585e2067a0bac28302e90b3e1678d95004d05f6084835f0cf61d0c3a387490e5e1db46938d07059219f4702853302f911de24d879105f9025604a8edd03d9012e198804a86170ccc29c421d864e0c2a07fc08f01fd044e089821c88bb06c422e446f836a18d413c442185d61932113c0a1044d00ce0d8803287bf0f7c7b543018382038c14382be81270c04049400b80160704210446d8236009a235c52d0cba0afa210c08f06d60a5613b823e838f02840e3823e84f709ec2108295162d09ee065827a88d303f40788026832f03c407e819688c70c5c13c84618b1218a21fcc55107f111760438061004d0a5606a829486c318f41b084b50c1e184c33c43618f8e1f2c3b6874b08da18541b04449850e0f9221dc70d1219108e14786bc884303340638b0e84f7035413d441d834e01143844401887a10fc05343fd88920fee222843514b50726139818c81c3038401341a38346072212dc25b01210fe62a5862887b315c413c40978432025a1e3c2e10c4d0e066658934820b04141e380a6820b0e0449f806d120e041446b8199033e34b4071893d016a0b9c7508101126105de1938176878f041446b8151016210cc4954381820a235c3d783d90226041446b87af014e) (ReplayFast.packedGroup 6 0x704156834b016201fc14a8095010d00ae019800b12f6054466681990111002e019800f001600ac54a802f0036020c549402f801600cc0158a95001e12c454980dd020900ae019800b11020b5c019800b1526002c019801b004600ac08284f1110203ea015c00f003600cc00584f10d0a340463c877b18922a4c5458023020201f432c8e590789002e08b802f0016006c0078051010600aa028c02f001e246466a8a96805f003c005801b022e00bc041843303ba17c444480230496045c005801b001e00bc041843d14f900be005801b086607741c7843d14f500ae00783330016006c0a2891680173a8c0ee800b09f205ec007802b00a210a453d84b1005d014675181dd001610a453e402b9d4605ec028802a806f08f405080a8806700cc222801b022a067c0cc8043032200cc222801b0f5e0664258800f11121f5c44285e1006d00ce15a800f01ca09bc0198331096223344be84a1027e19ec3a2863d19a61cfc74e897f1a4225da019c2b5006603944aa883902810396007826f01ca039c0878445003612c448b813d85ce3e6a073c0e5006623bc41c84b10036039c50b84f1142a008c07dc2411ca203ec16340e781ca00cc47784b10036039c00740e5801e09bc019813d01ca285209ec3e3001d039608485fc8067003c01980e5063609bc1ba8dd281cb277c09e88cd00da00cc00780e5033a1a3c30082d101ca003c175803304fe3d7c3a28cd31a4225dc1b08e9c84ff0c6c007413d80da00cc00780e5033a1a3c30083650091039607289df12f90396007803301ca12c409e891681cb00cc161800f00360ccc0a7831b0d0609fc0a28d0f18f21cec1538cd0806700cc4e082b480670ad4072897f006634b2072c2ef0c0204940bd80e485df1f1448c42d18da60122163c06f05050ad6222801a84971d9c04040e5801e2a5c48c897f195e35d204ec31b0005022600d84331c4a0772019c19912fd003e0198151016201b400784b7003500ce03680331496258c007801b011229243f28f470ef631e471a89fb1bd612fc2668369014a038c0e28a42811301b40078d53003500ce036800f003621541798d4c801f01b40448a3f0066258c25888ff001e2922044c06d0066258c25888ff0112292c524809d13f6039460b409d813a17fc69d848705f5083e26d8645041d022604e86c101110276036824b013a292a125c6c103250276036803312c612c447f81dd077a1c046698a490d06023c0e080e5182e27ec12586930b5a0272125c06d10aa136c52184a310c6040403dc07b042a0bfa072c06d0c7a191474e8a42806701b40cc85e1148629240cf80e3096223fc2728d2d13f60ba47508a4b04961a140728e7880372a3c0198a91003625e400e8a770547023c15281c1013b046410b403380da006c4bc814f148a1a3c18d8a8f003a037453b8913082a03dc508866d05ee0d1c0428bc90066085200dc06d148a0ad4548815102f621f404e811b1b662a3c163801b097e0ab41a1409d80da0ad45488a450546331c04e8a8e854728440368a45056a2a441518a8e856b01b4522887d14260bcc48980a7151e0bac250826f056a2844198813f0cca042433d87430e8e18f43978d2705920c043ea42b590fa05fe278817e8563028420d41d592fa06760ce801b12f205e621981dc821b19140bc401b833a006c6638dbd03aa1244197809d063604341688a0e821b0b9c0d0409d94220434544401b833a077400d809d056108ae08d81510569027611581510d1e0b1c25f809c856b0ab415a42c780da32cc6b88e08856310cc508401b80360a8e489810909421994173831b0662211c21085050e8618f4071827d8e5e1124164401b80363d1a0cec27d05460bac01b8977033a37e44ae8954833b09f4151803705d625dc0ce897a806f067c07181991a5a0ac401b8a0e8563067c071811505d612c46f18ea110f2121419782a986361412151c4b11bc624444668645033e06640718c1518c634b43d9842711dd09f615184b104fa2332151c27d03ba128c26f844d12aa37e421a897a83bb01b452081dd150212c448782a3150e2a1417582a912ea067c0cc80e31a5a2834750810114fd0aa60368a4105462a1c54281dd150212c406e890e85472a1403681dd150212c448782a312ea290400e8a7500160f8c54142a380da077454084b1121e290417588750f2604540cf84851506038c1978fb90e8e349c3ea8dab1419077615181dc813b0ab404e41dd950e01b452082a912ea054427c887506362a1424c82391c0a18f4322878514fe1d2c08084eb198e1bb40aa81dd141a011c08d82b4855301b452082a3150e020c54242a390ea0bcc2228a82854305447048de91b650a5e3608640807f00ec01f8216852b026c12bc219040102460a8809081c30a0c070420b8416095c0d440b3813602cc10c8c60844b01b4112843d0551042e18d810a851f041c6a2428d835e06cc0894273899605da0f9c32703e509a619384d884c70c9c23f4261864e20d207ac32701e9094e19384b280270c9c009424b864e13da124c3271f95071e19381c6826f0c9c09b4241864e337204ac327012908fe1938376846b0c9c1df4231864e09a20dbc327036d08b6193839284430c9c118421f864e2dfa0eec32703b907d619381f484230c9c10840c9864e03220a1c3270285064e193819283a7)))) (q (q (ReplayFast.packedGroup 6 0x62c000874702e2265a001c35b00aa269402e80b500061f7c08240cf85fa126c08482e50df9017602e8105000703fc1a6800280bb033c405805d000219b40908997037a0f7a090c35b13460bac02a89a500ba03fc1b18683031611d4331843105ea07040d540cf824a052202ec12501fe19b4067899700ba052207fc055134a0c6c1ad405d89460edc092805d00d6048407f811901dd052602a89a506b6069412384aa819f01ac1ad8055134a143c4d1409989f20c4a02ac05501321a1425880c5046a0c2a04cc05505e60b5c02a81a50616023c1528099077101560a480550d8203140828153019e05720a9c1490d3e1b04062810509e201540d2815302bb33542008aae82a7023c064840e829305242788e0c829318f402a81930ca2195c0a980a709c605740a4801d1129052617c814882bb22fc16b41538d0a314c0c98153117e13c429f814882a712642b384fb0efe1db421389bf016901563428055132e314c0af80a702d2261c26a8055132e268c24c8685042213c4405835b018a041427d816b1bb60dc414d815d02fe054a0aec0a7065e0bfc2ff815c82d7015432c899682d301541c4899680ab057c053868502d2023c152838d0c7a1de41c080e3071601520b4c169016a268c332835b05ce0cc44c3815f014e123c0b580c5020a31240be81090ef61dfc1368db10e5e1db403383f50dba07046e5416b82be029c34284f1101609240a48d0905da1944162815c82d3202c0bf415f90160b5a0aec425131d054e4d180b50cca0424175877b0efe1cbc3b68d2705921f5414380e3055e0f920a4c1e1049104e609a81f6824f180412340eb87060e1a06bc1c1042d033e27682a51c4503161238d0506ba029c07b80c5070a08fc1be82a50c7a333c011838b07022b0a062c0a7018a10f455740c5814e091c1ae830b1a0a159c2788499004613ec120877b029231e462280b505ee05d40bf407580ea03dc03a84f1018a04dc09c8369099a34141ab40c580ea010447c807109e20f0c0fb8d05024d01d603a8041018a0e8c67b8dd90422040470580170525031627880c50082379c3d586571c45031614f8de7144902ee05a810505ca0ba407340758f6a01d43dc406d85ce0a22003c21b000d01965968bed019e2d02031ca37159a24ec2b78e2880530ed40324011973e18545e34007835216742cf82530a4a14a428b820106e202840038f4503d60ac406b8451018a004426787e9085600a45e28b7916ca00e40d3870f0dde03ac32e815c805308042948253000e07ac0d4859d1e8a0ac4228859f06e2147c2928317099e1394123400780c606a42cf859d040200a40af81630142094c06287e908a2001c1d3845d15c22b8c56d841d15b9018e01482010a5206a42ce859f04a6099c062845103ae0ac2014c20100c605ac14e851f0a5214940d4831700c6080428b816b063e0dc403680291c960c347a7406d8a5208040b580a1032100a603184e50a3e14a429281a9062e0dc412985170052097c123833c8053080403181a902d6139428f85290a4a0c5c1b88253048e01b45bc8b8d179a00a45be4063840214940d4837102d216742cf806302b600443f48a291faa0afa031c20101420a54294851f0a4a06a418f83170b3e094c1b48153050602ec10085290a3e14940d4831f062e0dc41a08063201e3f8425483648683094c0eb826683d700ec7a282828177028405d823682d3149428f85170a520d020acc4d31b9d04ee23481f6822309740d440ef81de0354068811081df03bc0698158808b0794022813a8297052c0f5845502d10d966dc85e110cd0ace25f84cd06d10ab62788151055a06dc1594361811e0a9410b435586363192039c073000109f631e827c86a71f0c1f2434383823d2a194c3af00010c9e25480008647353c000431584ba0944100406d80da13a20c2c06d03090c4e0368ea4861b01b41b2430b80da0d52180c06d097107e603681f885ff01b425642fb80da2982042c06d01090bce036886a85df01b43fc42db80da21920d2c06d03490b460368a4c858f01b44b242c380da27f215ac06d14a10aa60368858854f01b452c427f80da2972131c06d1401092e0368a62848f01b4369423d80da29c20eec06d14d907560368a56833b01b4480417980da24120aac06d12dd04fe036896a821b01b44b440fb80da25c2073c06d14dd03960368a6a81bb01b453240c780da280a058c65304f102560ff82070582081c0ff8c71057102260638b56810f13ac131407f83820bd4160407987ae0002028c51d035e11aa019cbc707822f12017c079000100ae726800080370704109400f8692047c13b82f50382084c16d832280171a446368154800300ac0008793003605440588178800300ac00587fd00020bcc4bf4001805e002c466802b001e0c6c0ea8ea30036126c11c897d0c8a25dc275802f00162334007802b03aa3a8c00d849b063608e431e8c650b5a040464184791b6a3ecc000402f8016003c258801b1cce25f424c803312fe0c6c0178977048e3ed2019c00b1cce1ff4179802a805f12c400d800b1cce25f424c810d001d00ae005803312f600ac7338104805700cc54984a1001e00ac05a8331001625ec017819f0f5e038c1548a94805f003c0198a93094200ac05a82e70cca0cc4005897b02a2220400d87df02fa2a54136868509e2) (q (ReplayFast.packedGroup 6 0x311c04b8e1c80f3110c03c40cb81fa38741f880bb836a06cc0e980bb060e0c145f140bb836a06cc29e81d2816f000c20084451121028e59f80d11655019629a830500c9027e13b809782ca0d3a043c3270946086a030c7c50585006e181802f003501167518002807f027c12b403b88a2130c2638097004d00e617d8dbf04c5000606c80008067002421c8441085e023c54d84430006028400b85f501450026050808f0272002401d8019006500260048139011e000c200844511220ad401c826f040e07ec5cc8b710c12183c2088b9d17362e5c2a780751e1d00ee09c808f002218040b8803b036a06c40d781b301ea088430c821f007e011403081bb0a6e2e24098851480c3073c5b9830916dd0116384870b0e5209c418d804501d100fe44d843d117500ee00480a1013600e415881ef03f600ec0b88061002200fc23480e080c311f42438210807f0a4414c82750c320adc1b68317053603642b8403b82e2052404383a70be604b201cc08f014204e4004803301360a7401c817100f200ec23c8329010e03041d3828102c100ee03c80290812078c088812c8073023c0508139001200cc04d8011000610042228435056a2a6c1378329007201e45cc84090c1e2e6a01cc28303fa091c5b884f108220da45cb81031f0900ce00b80ff00e60a74030802902e2000c2228435080202dc54d4029800201e410681210f69002609c808f006600240b880730006100414e8445086a017c03080291535002601981390142023c008817100061004123844511220a0c00440338382349409c80a1042601cc158828300722ddc5b88615000600fc0194039842600bc0398d250272028404d808f0072000c2008445086a104415a8a9b123e09bc1948b91172e0b940a480bb143500e60508d25042601cc14182b1006632a4105812c806706a411080a501e20d42008ceb901962e7c06a80cd01a62c9c5a88b3b0076023c01c8bc70022050c0018233061e18b45bc8033064a140a01ccb9f01aa2c9c0ff82071e122de41308bc5034e150c01c87110eaa05341c881710801053621c84410569032e02a814d050a2f2c3078bc7040a2c9c065825116a10536221843f088a3ae421a814d15360ca411780c91cde13020a6c1ad011e13bc1f58b3b019213040db840b01a2090c5938b8d00ae064c18380c11d322f0a019c0210065051e0d484070401022e07f8183000100160028002807f32a40a1812d007e022c0d98073004e114404782830be6091c27885a2828700443178002828305c4001413989ca0c9c280413186122e92096c1a3022f18a40014105897a09ca073c3291a39037627286c506450316275810102ed02f619484fe817719b416740818272020205ac23f015202ce0a881a4814f17d4001409d822e000a04cc08f004101ee0ca83ea80bb0ca4108405584ee000a024c329083d00b63bd877f0e5e1db41fa8dcb05bd000e001834b005a19b4001811f1c0500b601680031b7a041405a82e502120124053849b02a2015413681c100ba1a1410e83610ace13ec3bf8d2701aa04c202ec02d000636f405a8049020a029c3ef8e5308662aea02ac049020a00b405383310fbe0b94220849b000605441af843d0e8e1d246938d071c52312427d80e309a201545628ab1024206f423240558d0a087411f818c8093000c0cc819f022a010c0c88003036a06cc1a581e8805b000c17981410616000c0a883b9011e08fc24f819901c60374053877902b218f41c5822d047a0714073402587da02ca001c00300aa00b40538025047a039c7a3877b18f2080c0168055004a091c02e804904fd01760168433014d0096001805d00aa0ccc461802d014e091c567802319aa2f0c08280f706fa004c0128ac480bb000c199802d00ba031404e405d805a029c0018145020900b6001802d00f602d419a80550962017408280bb159e12841d080e3066a043c3328d010e061cc416482870eda0d4a016c09900aa08f4073807b016a000c05e8337005a13843328ded0e061db4693828f064e340c10480dc817b039c03d84b1060101ee09682e300aa051c11e8003017a09fc04c84b1020a0ef43808c6302360bcc073866d068e076c04f820f00f6037205ec14709f20c4c1f48147025a0b8c02a823d02361a0c05e83e909c20bcc11e80e7013e131420585ad0a9e050c28480e302023d8406e4143827611a40e1839d029904b6001814701ce12c408281070942015411e84f90d061394189825304fe0ef421787010e060c9c6938501025a038c047814303e606f406e425389f20c4c001814f01ce12841f485ff1a3e106405584710651051e02a805d159e12c4082800306f6051a107c493041d09260d9825a8013002416e4159891e0562061c4ef018509061db84ae846b0edc1cf421b876e0e92000c3db000108461e9800083d70f5400041e1873200020dec397000106ae1e6800083270f2c000417d879200020b8c58d000105ae2c2800082d31604000415f8b0e00020aec58b0001054e1e8800082930f3c000407180e2000203bc07700010486252800081ff0ecc00040d98762000202ec4b10006017405a80bb19ad0176001833309620174082407b82020aac03d405d8006053c18d86831f4a340417180d8800703fc00180a7096204141ad805d016a268c3328055134a02ec272804b057a) (ReplayFast.packedGroup 6 0x6346e280608053000c26b84d503a9009e0538020804b000c00e81a500aa009421e84410866246c06080090191009600183ab003b007421780b2803b000c0548045003a00944c0401d8006011400e8a9f004b10e4059401d8006009402284f9003a02cc1d482d0804b000c25880a9008a13e446880591235008e7388278803701540a0801a802b005409f401980062acc011898a802b000c15a801d01c9000e01284b103820094014808f007e06cc02b80030042010418a824501ae0cb4043829b092e08fc00a81930032009c01d85768033000c00a802500ae0104047803f0042091406b832d010e06cc014829b003201340454015804a000c02b8041011e00fc010824501ae0cb401480150d11000e012808f09c2015c0f9803d007e10341968047043206cc0148003064e00ba001c4430005015e01f808f0032015c010840d0446030c1064057811e0c54122827a809b113c29f403f811e027a012c025011e013402b81a5007e070418a84c080af000c04780690382008418a8079048a09ec221805680f3023c1ee406989de000c047801900f207cc20581350191013600182a3024d00fe0108025011e069427780c9081500960268021004a023c1f5807b022a1acc01f404d811e0d2c02181f2804b070404783eb009a01ec08a802502a200fc05a8089007a01a4124824f040101a600c811900d102260478019015e0154127802100f100fe047808d0169009e01f8026809b05441f580cb047d006608c80030032013427784430645013602680190006023c04480d501a618345898b4903fe0c52044c4430146054c02b801103e6032c0d2404d8032023c24e80d30111006604780bb009a13bc04780190816005c12e827a809b13bc04780190816000c22181528033000c15180c50a8a023c0fa80290536130c1f683e901920414026801909fa049a00cc01908d1013604782a304f6032c09384fd0099000e02a808f0005032e0c48042818b023c06b4037864e0842001c037000503060738002816f180405b40b982be000a059c0dd0005003e007800281630fe400140a98f26000a052c3e10005026618e8002812f0ce400140818656000a03bc6011bf501d62f6800280e737ac001407185c2000a037c36d000501962f9800280bf0adc001401980320a6c0c1405b8696010a02bc4ef026e01c403b81750101011e25d84c3081500de1b580d6802b00640208015043500a6277808f06e604aa010c119002d007e0b48002802f016c0108265002e04b40f380b3043209ac65481c1041a010402b842b0275005e0e08007016600840f3801700e605ac05f40178002016c0108265043209ac0f380b30382001c00f8029006e13ac0f08017008e009a01bc17d0166007c0e08217006e0eec69d80c100be0a6c27340378166007c0f88105083200dc06040298382085c000805b0042099410c826b0166019411a802906d615ac78140658166016c010826b04ca0864000801f0382079c00384eb0202320c0bb84cb008e030420c856b0161011e22580378536101200fc479035600a422f801f015100a611a821b1a76396a00fc4a3094e0692000c05b0042099410c826b03ce02cc0e08007003e02e40a8823f006e061c0008029035601cc04c8234805302cc1b780be800308fc05981c100521eac11a80470082085c0bb81f109e2175c0328001017d019607781c1042e15a40be861f062e122c31b80648053112c2758c8302ee32a41588227018a04b2010c34b00b600840e080b3000e00a40658047011e1eaa014c1c1012e06cc05980411e1a086c3d583d9029200a2017c29b030604ea014c12d008202cc034829b092e1abc1ff402180b602cc0e08007052a13ac066802f0042023c0398f0900ea04840c9812d039a32a41338f4501823a8c74c81a509960292010c0cd008213ac0e08295016607d400b802700de3c240108028802b0a6c00a406f8382085c1b58003088606f2017c0cd008213ac07c802f03ea01bc0fb402f816601cc01740cd80b60332065c1c1042e032c10040cd89d602cc0e08007041a03340d48201028e01cc090817108ce0732066c4eb0382112c05980070366096413d808f00e601240b582790012058c0ad8a330c663a5a065cca904b209ea062c0df0ad211ba02dc1c100b6011c02080c38402095413d405b836202cc0e0842b0186080412a80c503ee016c13d40c583820a540d881d708d1030e05980730186058c00440c38166023c3d581c10362001c51981d9016102fe14d84228167153c2a4812c813f0464100407d80fa02cc062409982a2031204bc1a9074e0802046c043034901ce023809880d318b40ef8002805303fc03981d70051005e00b80f303ed007e05f801e8087394c00fc119013e023404b848302a2030c0b1804305e205b403482650be614a400f83f31bca09a2061c09f01770704100409f812e04740cb811903660bc404b8489090e120c23e827b007a086419d408d812e047408f80db0906027c0da8469011a030a04fc09f012e047405d802508d1027e0128151013e063c0658165012e047423440cb82a2027c0c78199012e1224243848308fa009407e827706760a34123409f812e061c11881b303d1025e6238e1d01fa03c404f80f101fa032c5638e1d012e03340d7834e819b090c05f8247022608da04bc0f101fa))) (q (q (ReplayFast.packedGroup 6 0x892003c001003a0054000801d01ca277c0038067000a18f4000800b003a360c06340078002007400a80070026092a003c0030002007407282b50016049404e81dd000e031c0fc80050c7a002c62587b10e5e19940978109028202940e583f505960c140c54007800200740078014800b000400e8005002a0704000801d000a003412582db013a0774005812501ca277c06381f910c21994035852b069605041c5800700be1562002c003000a0074000814c800b000c000809d003a089421e80c10992001404282c2800b002c24d8001013a00a427d877b18f2001400b834b00860504032802100aa0064096800700de08cc10a8318800f019402a800706320a6c05f868b012e0364772401980be02e40588558802f002c24d8001013a00a427d877b18f238d403280550016126c000809d005213ec3bf876d01f6005c0aa87bf0dda0432002c06500aa00040f38e3506960bba000c09d0002001400c8013003a002c092807d0202015427581a5102600cc16a401986360154000800b024a007408081c1002606940b981cf006a06e40328709002e07943b78f6d0a1a10bc09040138006054402a81c1000e0074005812500fa026c050810109d6112c0328e530696005c74b81e701223db4376807102ae11e423d865b1dca11ba002c0010016041c0028cd10e021cf4005831b0d063e94199814f06220b8c14381c102020ae2002c00302f6002c00e849519aa0602000c0030002001400e81811599000600180050016049400e822900260a2c00c801d00ca015400582e506361a0c15e833119ae012c2828745133e07040008cd3069607b467686990f5a074200cc0130fbe002a009c003002600140058125003a0a2c51a884b109a287c4278a2f05fa1dec02a81c118f20c6c1aa82391a0216b42d985af0c7a190c4af81c7042e06a414a800702a2024c1248163004210e4160814105c615640a58ce51bbe0cbc2ad80be80270bd421683470131001600f80130032070402a800b00a20bac25081a106aa0cbc2d6800700ca001408b40198036007c00c866500160424175831b057a0cc4025874302821cbc64680a48033000c00c801d005e286c4ad8e530852288a00fc0030036006400584a1003e159c27d802314420cc40e080550059008e21e801f8032004c00d800b05d6007451b81090cca009c198806b00aa07040a0820d03960b34397874303350066009801b00aa0bd402740138036002c00c8013003e01ac0a080550685004e00180e300160bac00e80130aba159c27a80448027004c00cc00301c6006c00582eb0942049400e8023004a010c197803b155a2b0451b80631c52072c37b8c6308b2006201dc0030016159c1d68522804b000c005801d0aba159c1d684f512c1008e00180e300160bac092801d06c6008c0d281c900a611dc4ac40238016038c175836309420074021832f063606842828a2a8037002c175801d00ce008c07181290036349c3a3802500760d8c4238a2a8077000c005806705d6008c071801b003a016c24a40258006002c03382eb0046038c00d801d003e004c24a401f80160bac07181291a4e1d1c00f8043065e358a011c023012a0b4c001800b00ce0094287818d003a10f4515402585b20f9a011c02300ce00944ef802780160bac00e8a3702120f9c3328d83066209f437a40258006002c17584a10ace13ec3bf876d00ce349c65a8cfb0c7a0f9c001807f0a45008e001806700160bac250801d004612542b384fb0a621dfc4cd876d1a4e36c41f38cfb12c218f403f40238016049400e81a500ce0bac029802305fa033c3bf876d1a4e32d42398cfb041218f403f89588047000c005801d00ce143c0e4401f8006002c00e801b06c6072200dc0030016159c1ca401982820292009c3450085003601d86ec8017000c005800d003210f40ce400d8032003404e8003001610f4492400d801610f4001800b0026248c7a387850e96211c4ef88f08017007c00d800b003a00643f08013000613ac225866d06920a846d98405008608540068ed308d9007e00180130036047c005801d003224e448f81790fc224bc011893b0c8a34843e481331b4a048c1c5801f085224a2011c01d003213c4011801b803a006400d8003003a006448f84dd127223dc33281f9001605e4502892f067e18f428382bc8017007400c893902f2002c090892f004e23dc0fc86650049009e0098027003a00643f0822a804f007400c800b024224bc49c84bf00e6006400e84f1127605e447b81f912b90096502801b813a24ea005c0130696007400c8179013a24ec12084eb00360c6c229848d1272009447b8331001607040b781d1006a06fc65180ec804b007400c80238fc208ac009401b8032007408082408033399c009c0250026000c00c8023003a006c4c28aab029e0c6c20a87c5005d006e21c801a8033000c00e809d0929004e0128027087a000c04e803d004603dc44d80190566004c0c68003013a0e6c0398a20804f000c012803d0046020c21e810b086606347838027153d00f601f8499004603dc020831b007a08e2022c43d13150106001809d131610dc00d403f800610f44c4403d8c7a0d62017c003003a111a011c01d005e005200fc05d065202e400f80750102008a017c003005e10f4163403b80ca0082017c003003a10f415481850026) (ReplayFast.packedGroup 3 0x2f4005c001000610d421f82d11302246c1f18a9e8013000c0008443017a08ea003c4c9005500160008003087e11142218139056a09bc05b823b00220014156898500062aac15a817f029e01b450d40058002110c09c81268003000c00e800b024a000400681a5000a01f40a6805500110016001800d00020014163843d000d0016003800b0936003c702877b18f2049400e800d034a00040a2814f077a1a0c1978a8d06f202ac056800500720a9c08d80a700aa0c82002c0050c7a001c00784d70016126c702877d19a61a4c279838102ce14ec2ca83f701d5003e003843d0006000404e81d4801b000c000801d1ca6)) (q (ReplayFast.packedGroup 2 0xc0028445087e002400381950962261415a8a1b021e09bc09e8aaa800f00040018005000e08ec72981a4800f0004001800508860664193829700160ca42ff80210056012401b81eb07de081c03b815d001a001c12c824d038206a2006c667053600c415d4007800e1af2004c001000a110c00481990962) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25593 : (runProg 6 (evenMask 217) (s25593,get4 s25593 0) p25593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h64 h78 h84 h87 h90 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4224,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1032 84),Z5666,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1976,Z7682,Z1976,Z1976⟩,Z2840⟩,⟨⟨(R u1 Z200 1),Z4606,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1240 84),Z5797,(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u107 Z2233 107),Z3105⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5013,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1451 90),(R Z6446 u64 64),(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R (R Z2483 u104 104) u111 111),Z3462⟩,⟨⟨(R Z748 u16 16),Z5285,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7321 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2660,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4351 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,Z5685,Z1124,Z1124⟩,⟨(R Z2048 u111 111),Z7773,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2879⟩,⟨⟨(R u78 Z290 78),Z4658,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1341 90),Z5823,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u43 Z2252 43),Z3205⟩,⟨⟨(R u107 Z558 107),Z5032,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1558 90),(R Z6772 u16 16),(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R u113 Z2513 113),Z3519⟩,⟨⟨(R u78 Z816 78),Z5305,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1779,(R Z7344 u16 16),Z1779,Z1779⟩,(R u113 Z2714 113),Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1175 87),Z5754,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R Z7851 u64 64),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,Z2949⟩,⟨⟨(R Z348 u72 72),(R Z4712 u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1359 90),Z5855,(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u109 Z2317 109),(R u127 Z3293 127)⟩,⟨⟨Z614,(R Z5210 u22 22),Z614,Z614⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z6991 u64 64),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,(R u49 Z2531 49),Z3613⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5469 u22 22),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u40 Z1849 40),(R Z7375 u16 16),(R u40 Z1849 40),(R u40 Z1849 40)⟩,Z2770,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4568,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1193 87),Z5772,(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2201,(R u43 Z3002 43)⟩,⟨⟨Z455,(R Z4958 u22 22),Z455,Z455⟩,⟨Z1412,(R Z6266 u16 16),Z1412,Z1412⟩,(R u109 Z2357 109),Z3339⟩,⟨⟨(R u78 Z705 78),Z5256,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7179 u16 16),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u49 Z2579 49),Z3707⟩,⟨⟨(R u84 Z1016 84),(R Z5490 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u45 Z1892 45),Z7584,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2786,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4236,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1036 84),Z5670,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1990 u104 104),(R Z7704 u64 64),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u40 Z2846 40)⟩,⟨⟨(R u65 Z225 65),Z4614,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 Z1267 29),Z5802,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u107 Z2240 107),(R u109 Z3139 109)⟩,⟨⟨(R u43 Z522 43),(R Z5018 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1471 29),(R Z6598 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2490 49),Z3488⟩,⟨⟨Z758,(R Z5289 u124 124),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7327 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u84 Z2667 84),Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4355 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z5691,Z1129,Z1129⟩,⟨(R u40 (R u8 Z2053 8) 40),Z7787,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,(R Z2889 u104 104)⟩,⟨⟨(R Z296 u72 72),Z4668,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 Z1345 90),Z5828,(R u90 Z1345 90),(R u90 Z1345 90)⟩,(R u107 Z2273 107),Z3210⟩,⟨⟨(R Z586 u16 16),Z5037,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1563 90),Z6820,(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u113 Z2517 113),Z3546⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5445 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z7353 u16 16),Z1784,Z1784⟩,(R u113 Z2726 113),Z3843⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1180 87),(R Z5758 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u45 (R u43 Z2103 43) 45),(R Z2970 u26 26)⟩,⟨⟨(R u8 Z359 8),(R Z4922 u22 22),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1383,(R Z5863 u124 124),Z1383,Z1383⟩,(R u109 Z2325 109),(R u127 Z3300 127)⟩,⟨⟨Z618,(R Z5216 u22 22),Z618,Z618⟩,⟨(R u127 Z1617 127),(R Z7035 u64 64),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u113 Z2551 113),Z3618⟩,⟨⟨(R u90 Z927 90),(R Z5476 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1866,(R Z7393 u16 16),Z1866,Z1866⟩,Z2774,Z3878⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4572,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1198 87),Z5779,(R u87 Z1198 87),(R u87 Z1198 87)⟩,Z2206,(R u107 Z3041 107)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4963 u22 22) u124 124),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1423,Z6298,Z1423,Z1423⟩,(R u109 Z2361 109),Z3375⟩,⟨⟨(R u78 Z711 78),Z5271,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1660,Z7260,Z1660,Z1660⟩,(R u113 Z2603 113),Z3715⟩,⟨⟨(R u84 Z1020 84),(R Z5495 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u109 Z1918 109),Z7608,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2812 u23 23) u63 63),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4244 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1040 84),Z5675,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1994,Z7737,Z1994,Z1994⟩,Z2853⟩,⟨⟨(R u65 Z233 65),Z4630,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1290 90),Z5809,(R u90 Z1290 90),(R u90 Z1290 90)⟩,(R u43 Z2244 43),Z3176⟩,⟨⟨(R u107 Z542 107),Z5023,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1489 29),Z6722,(R u29 Z1489 29),(R u29 Z1489 29)⟩,(R u49 Z2499 49),Z3495⟩,⟨⟨(R Z775 u111 111),(R Z5295 u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1754,(R Z7333 u16 16),Z1754,Z1754⟩,Z2681,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4361 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1138,Z5696,Z1138,Z1138⟩,⟨(R u40 Z2057 40),Z7792,(R u40 Z2057 40),(R u40 Z2057 40)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u8 Z309 8),(R Z4684 u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1349 90),Z5833,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u45 Z2297 45),(R u127 Z3242 127)⟩,⟨⟨(R Z590 u16 16),Z5043,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1573 29),Z6852,(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u49 Z2523 49),Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5449 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),(R Z7359 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2748,Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4504 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1184 87),Z5763,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u90 Z2979 90)⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4930,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1397,Z5903,Z1397,Z1397⟩,Z2329,Z3310⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5220 u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1627,(R (R Z7067 u16 16) u64 64),Z1627,Z1627⟩,(R u113 Z2555 113),Z3633⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5481 u22 22),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1879,Z7444,Z1879,Z1879⟩,Z2778,(R Z4064 u22 22)⟩⟩,⟨⟨⟨Z176,(R Z4580 u124 124),Z176,Z176⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z5784,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,(R u43 Z2218 43),Z3054⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4994,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1439 u20 20) u26 26),Z6410,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,(R u109 (R u78 Z2365 78) 109),Z3418⟩,⟨⟨(R u78 Z719 78),Z5275,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1670,(R Z7295 u16 16),Z1670,Z1670⟩,Z2626,Z3724⟩,⟨⟨(R u84 Z1024 84),(R (R Z5500 u22 22) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1931 109),Z7653,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u127 Z2821 127),(R Z4194 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4324 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1071 87),Z5681,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R (R Z2043 u104 104) u111 111),(R Z7768 u64 64),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,Z2868⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4640 u124 124),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1337 90),Z5817,(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u43 Z2248 43),(R Z3182 u64 64)⟩,⟨⟨(R u107 Z551 107),Z5027,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1519,(R Z6747 u64 64),Z1519,Z1519⟩,(R u113 Z2508 113),Z3501⟩,⟨⟨(R u78 Z807 78),(R Z5300 u124 124),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1772,(R Z7338 u16 16),Z1772,Z1772⟩,(R u49 Z2694 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4478,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,(R Z5702 u124 124),Z1144,Z1144⟩,⟨(R u40 (R u8 Z2062 8) 40),(R Z7829 u64 64),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u87 Z343 87),(R Z4700 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1354 90),(R Z5847 u124 124),(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u45 Z2312 45),(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨Z608,(R Z5048 u124 124),Z608,Z608⟩,⟨(R u87 Z1603 87),(R Z6900 u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2527 49),Z3586⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z5464 u22 22),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1840,(R Z7366 u16 16),Z1840,Z1840⟩,(R Z2760 u22 22),Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4558,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1188 87),Z5768,(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2177,(R u90 Z2991 90)⟩,⟨⟨(R u1 Z414 1),(R Z4934 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z6182,Z1408,Z1408⟩,(R u45 Z2334 45),Z3325⟩,⟨⟨(R u109 Z659 109),Z5252,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1647 u64 64),Z7141,(R Z1647 u64 64),(R Z1647 u64 64)⟩,Z2574,Z3644⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R Z5485 u22 22) u124 124),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1887,Z7503,Z1887,Z1887⟩,Z2782,Z4088⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4598,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5792,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,(R u107 Z2228 107),(R Z3075 u64 64)⟩,⟨⟨(R u78 Z498 78),Z4998,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u84 Z1444 84),Z6430,(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2435,Z3434⟩,⟨⟨(R u78 Z723 78),Z5280,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1675,(R (R Z7306 u16 16) u64 64),Z1675,Z1675⟩,Z2645,Z3756⟩,⟨⟨(R u84 Z1028 84),(R (R Z5506 u22 22) u124 124),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u40 Z1955 40),(R Z7666 u64 64),(R u40 Z1955 40),(R u40 Z1955 40)⟩,(R u87 Z2829 87),Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4228,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1033 84),Z5667,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1979,(R Z7686 u64 64),Z1979,Z1979⟩,Z2841⟩,⟨⟨(R u1 Z206 1),Z4608,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1242,Z5798,Z1242,Z1242⟩,(R u107 Z2234 107),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u90 Z505 90),Z5015,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6562,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,(R Z2484 u111 111),Z3463⟩,⟨⟨(R Z749 u16 16),Z5286,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7322 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u84 Z2661 84),Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4352 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,Z5688,Z1125,Z1125⟩,⟨(R u40 Z2050 40),(R Z7775 u64 64),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2881⟩,⟨⟨(R u78 Z291 78),Z4660,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1342 90),Z5824,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u107 Z2269 107),Z3207⟩,⟨⟨Z559,(R Z5033 u124 124),Z559,Z559⟩,⟨(R u78 Z1559 78),(R Z6774 u16 16),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2514 113),Z3521⟩,⟨⟨(R u78 Z819 78),(R Z5307 u124 124),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1780,(R Z7345 u16 16),Z1780,Z1780⟩,(R u113 Z2718 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4494,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1177 87),Z5755,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u40 (R u8 Z2068 8) 40),Z2952⟩,⟨⟨(R u8 Z354 8),Z4714,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1360,(R Z5857 u124 124),Z1360,Z1360⟩,(R u109 Z2322 109),(R u127 Z3294 127)⟩,⟨⟨Z615,(R Z5213 u22 22),Z615,Z615⟩,⟨(R u127 Z1608 127),Z7005,(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u49 Z2532 49),Z3614⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z5473 u22 22),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u40 Z1850 40),(R (R Z7376 u16 16) u64 64),(R u40 Z1850 40),(R u40 Z1850 40)⟩,Z2771,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4569,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1194 87),Z5774,(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2202,(R u43 Z3007 43)⟩,⟨⟨Z459,(R Z4960 u22 22),Z459,Z459⟩,⟨Z1413,(R Z6282 u16 16),Z1413,Z1413⟩,(R u109 Z2358 109),Z3351⟩,⟨⟨(R u78 Z708 78),Z5268,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1655,(R Z7180 u16 16),Z1655,Z1655⟩,(R u49 Z2588 49),Z3708⟩,⟨⟨(R u84 Z1017 84),(R (R Z5491 u22 22) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z1904 45),(R Z7587 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R Z2809 u23 23) u63 63),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4238,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1037 84),Z5672,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1991 u104 104),Z7708,(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2847⟩,⟨⟨(R u65 Z226 65),Z4616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1278 u26 26),Z5803,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R (R u107 Z2241 107) u111 111),(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u43 Z525 43),Z5019,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u29 Z1472 29),(R Z6599 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2491 49),Z3489⟩,⟨⟨(R Z772 u111 111),Z5290,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1731,(R Z7330 u16 16),Z1731,Z1731⟩,(R u84 Z2670 84),Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4356 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z5693,Z1131,Z1131⟩,⟨(R u40 Z2054 40),Z7789,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R Z2890 u104 104)⟩,⟨⟨Z300,Z4674,Z300,Z300⟩,⟨(R u90 Z1346 90),(R Z5829 u124 124),(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u107 Z2275 107),(R u127 Z3238 127)⟩,⟨⟨(R Z587 u16 16),Z5038,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z6828 u64 64),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R u113 Z2518 113),Z3553⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5446 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R Z7354 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2731,Z3847⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4501 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1181 87),Z5759,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u109 (R u107 Z2129 107) 109),(R Z2971 u26 26)⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4927,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1384,Z5864,Z1384,Z1384⟩,(R u109 Z2326 109),Z3304⟩,⟨⟨(R u45 Z631 45),(R Z5217 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z7056 u16 16),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,(R u113 Z2552 113),Z3619⟩,⟨⟨Z936,(R Z5477 u22 22),Z936,Z936⟩,⟨Z1867,(R (R Z7394 u16 16) u64 64),Z1867,Z1867⟩,Z2775,Z3879⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4574,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1199 87),(R Z5780 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2211 43),(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4964 u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1432,Z6350,Z1432,Z1432⟩,(R u109 (R u78 Z2362 78) 109),Z3378⟩,⟨⟨(R u78 Z712 78),Z5272,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1661,Z7261,Z1661,Z1661⟩,(R u113 Z2604 113),Z3716⟩,⟨⟨(R u84 Z1021 84),(R (R Z5496 u22 22) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u109 Z1924 109),(R Z7611 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u127 Z2815 127),(R Z4110 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1041 84),Z5676,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1995 u104 104),(R Z7740 u64 64),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u40 Z2856 40)⟩,⟨⟨(R u65 Z237 65),Z4632,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u93 93),(R Z5811 u124 124),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u43 Z2245 43),(R Z3179 u64 64)⟩,⟨⟨(R u107 Z545 107),Z5024,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1490 29),(R Z6730 u64 64),(R u29 Z1490 29),(R u29 Z1490 29)⟩,(R u49 Z2500 49),Z3496⟩,⟨⟨(R Z776 u111 111),Z5296,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1755,(R Z7334 u16 16),Z1755,Z1755⟩,(R u49 Z2682 49),Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4363 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,Z5698,Z1140,Z1140⟩,⟨(R u40 (R u8 Z2058 8) 40),(R Z7793 u64 64),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u87 Z340 87),Z4694,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1350 90),(R Z5835 u124 124),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u45 Z2298 45),(R u127 Z3246 127)⟩,⟨⟨(R Z591 u16 16),(R Z5044 u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1575 29),(R Z6855 u64 64),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u49 Z2524 49),Z3578⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5450 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z7361 u16 16) u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2751,Z3859⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4508,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1185 87),Z5764,(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2155,(R u90 Z2982 90)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4931,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1398,Z5978,Z1398,Z1398⟩,(R u45 Z2330 45),(R Z3316 u124 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5248,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1630,Z7073,Z1630,Z1630⟩,(R u113 Z2556 113),Z3635⟩,⟨⟨(R Z960 u20 20),(R Z5482 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1884 u104 104),Z7453,(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2779,Z4074⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4592,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z5786 u124 124),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,(R u43 Z2224 43),Z3067⟩,⟨⟨(R u78 Z492 78),Z4995,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1440 90),Z6414,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3420⟩,⟨⟨(R u78 Z720 78),Z5277,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1672,(R Z7296 u16 16),Z1672,Z1672⟩,Z2628,Z3733⟩,⟨⟨(R u84 Z1025 84),(R Z5501 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1939,Z7656,Z1939,Z1939⟩,(R u127 (R u87 Z2822 87) 127),(R Z4196 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4344 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1072 87),Z5682,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R (R Z2044 u104 104) u111 111),Z7769,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,Z2870⟩,⟨⟨(R u78 Z281 78),Z4642,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1338 90),Z5818,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u43 Z2249 43),(R Z3184 u64 64)⟩,⟨⟨(R u107 Z554 107),Z5029,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1523 29),(R Z6767 u16 16),(R u29 Z1523 29),(R u29 Z1523 29)⟩,(R u113 Z2509 113),Z3505⟩,⟨⟨Z809,Z5301,Z809,Z809⟩,⟨Z1774,(R Z7339 u16 16),Z1774,Z1774⟩,(R u113 Z2708 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4480,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,Z5703,Z1145,Z1145⟩,⟨(R u40 Z2063 40),Z7843,(R u40 Z2063 40),(R u40 Z2063 40)⟩,Z2942⟩,⟨⟨Z344,Z4702,Z344,Z344⟩,⟨(R u90 Z1355 90),Z5848,(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u109 Z2314 109),(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨Z610,Z5049,Z610,Z610⟩,⟨Z1604,(R (R Z6931 u16 16) u64 64),Z1604,Z1604⟩,(R u49 Z2528 49),Z3589⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5465 u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1841,(R Z7367 u16 16),Z1841,Z1841⟩,Z2762,Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4560,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1189 87),Z5769,(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2178,(R u90 Z2992 90)⟩,⟨⟨(R u65 Z434 65),Z4935,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R Z6234 u16 16),Z1409,Z1409⟩,(R u45 Z2335 45),Z3326⟩,⟨⟨(R u78 Z699 78),Z5253,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z7142,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2575,Z3649⟩,⟨⟨(R u84 Z970 84),(R Z5486 u22 22),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1888 u104 104),Z7535,(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2783,Z4092⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4600,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z5793 u124 124),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,(R u107 Z2229 107),Z3076⟩,⟨⟨(R u90 Z499 90),(R Z4999 u124 124),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1445,Z6434,Z1445,Z1445⟩,(R (R Z2458 u16 16) u64 64),Z3437⟩,⟨⟨Z724,Z5281,Z724,Z724⟩,⟨Z1676,(R Z7311 u16 16),Z1676,Z1676⟩,(R Z2650 u20 20),Z3758⟩,⟨⟨(R u84 Z1029 84),Z5663,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u40 Z1956 40),Z7678,(R u40 Z1956 40),(R u40 Z1956 40)⟩,(R u127 Z2830 127),Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4232,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1034 84),Z5668,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1986,(R Z7687 u64 64),Z1986,Z1986⟩,(R u40 Z2843 40)⟩,⟨⟨(R u1 Z207 1),(R Z4610 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1245 84),(R Z5799 u124 124),(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u107 Z2238 107),(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨Z512,Z5016,Z512,Z512⟩,⟨(R u29 Z1467 29),Z6586,(R u29 Z1467 29),(R u29 Z1467 29)⟩,(R (R Z2485 u104 104) u111 111),Z3465⟩,⟨⟨Z750,Z5287,Z750,Z750⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7323 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u84 Z2664 84),Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4353 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,Z5689,Z1127,Z1127⟩,⟨(R u40 Z2051 40),Z7777,(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R Z2887 u104 104)⟩,⟨⟨Z292,(R Z4662 u124 124),Z292,Z292⟩,⟨(R u90 Z1343 90),(R Z5825 u124 124),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u107 Z2270 107),Z3208⟩,⟨⟨Z565,Z5034,Z565,Z565⟩,⟨(R u78 Z1561 78),(R Z6775 u16 16),(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R u113 Z2515 113),Z3525⟩,⟨⟨(R Z828 u72 72),Z5308,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1781,(R Z7348 u16 16),Z1781,Z1781⟩,(R u113 Z2719 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1178 87),Z5756,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u40 (R u8 Z2069 8) 40),Z2958⟩,⟨⟨(R u8 Z356 8),Z4716,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1362,Z5858,Z1362,Z1362⟩,(R u109 Z2323 109),(R u127 Z3298 127)⟩,⟨⟨Z616,(R Z5214 u22 22),Z616,Z616⟩,⟨(R u87 Z1615 87),(R Z7008 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2549 113),Z3615⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5474 u22 22),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1853,(R (R Z7382 u16 16) u64 64),Z1853,Z1853⟩,Z2772,Z3875⟩⟩,⟨⟨⟨Z139,Z4570,Z139,Z139⟩,⟨(R u87 Z1196 87),Z5775,(R u87 Z1196 87),(R u87 Z1196 87)⟩,Z2203,(R u43 Z3009 43)⟩,⟨⟨Z463,(R Z4961 u22 22),Z463,Z463⟩,⟨Z1419,(R (R Z6289 u16 16) u64 64),Z1419,Z1419⟩,(R u109 (R u78 Z2359 78) 109),Z3357⟩,⟨⟨(R u78 Z709 78),Z5269,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1657,(R (R Z7187 u16 16) u64 64),Z1657,Z1657⟩,(R u49 Z2591 49),Z3710⟩,⟨⟨(R u84 Z1018 84),(R Z5492 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1905 45),Z7601,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R Z2810 u23 23),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4240,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1038 84),Z5673,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1992 u104 104),(R Z7711 u64 64),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u40 Z2850 40)⟩,⟨⟨(R u65 Z227 65),Z4626,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1283 90),Z5807,(R u90 Z1283 90),(R u90 Z1283 90)⟩,Z2242,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u43 Z530 43),Z5021,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 Z1473 29),Z6713,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2495 49),Z3491⟩,⟨⟨(R Z773 u111 111),Z5292,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1742,(R (R Z7331 u16 16) u64 64),Z1742,Z1742⟩,(R u84 Z2673 84),Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4358 u22 22) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,Z5694,Z1133,Z1133⟩,⟨(R u40 Z2055 40),(R Z7790 u64 64),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R Z2891 u104 104)⟩,⟨⟨(R u8 Z302 8),Z4676,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1347 90),Z5830,(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u107 Z2277 107),(R u127 Z3239 127)⟩,⟨⟨(R Z588 u16 16),(R Z5039 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u78 Z1565 78),(R Z6838 u64 64),(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u113 Z2519 113),Z3557⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5447 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1807,(R Z7355 u16 16),Z1807,Z1807⟩,Z2734,Z3848⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4502 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1182 87),Z5761,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u109 (R u107 Z2139 107) 109),(R Z2972 u26 26)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4928,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1385,(R Z5866 u124 124),Z1385,Z1385⟩,(R u109 Z2327 109),Z3305⟩,⟨⟨(R u45 Z633 45),(R Z5218 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1625,(R Z7058 u16 16),Z1625,Z1625⟩,(R u113 Z2553 113),Z3620⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R Z5478 u22 22) u124 124),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1877,(R (R Z7396 u16 16) u64 64),Z1877,Z1877⟩,Z2776,Z3881⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4576,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1201,Z5781,Z1201,Z1201⟩,(R u43 Z2213 43),(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4992,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1434 u20 20) u26 26),Z6402,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,(R u109 Z2363 109),Z3413⟩,⟨⟨(R u78 Z715 78),Z5273,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1664,(R Z7264 u64 64),Z1664,Z1664⟩,(R u113 Z2605 113),Z3718⟩,⟨⟨(R u84 Z1022 84),(R Z5497 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u109 Z1925 109),(R Z7642 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2816,(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4248,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R Z5677 u124 124),Z1042,Z1042⟩,⟨(R u40 Z2006 40),(R Z7765 u64 64),(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R u40 Z2859 40)⟩,⟨⟨(R u65 Z239 65),Z4634,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1334 90),Z5812,(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u43 Z2246 43),(R Z3180 u64 64)⟩,⟨⟨(R u107 Z547 107),Z5025,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1491 29),(R Z6732 u16 16),(R u29 Z1491 29),(R u29 Z1491 29)⟩,(R u49 Z2505 49),Z3498⟩,⟨⟨(R u78 Z804 78),Z5298,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1756,(R Z7335 u16 16),Z1756,Z1756⟩,(R u49 Z2687 49),Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4364 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,(R Z5699 u124 124),Z1142,Z1142⟩,⟨(R u40 (R u8 Z2059 8) 40),(R Z7795 u64 64),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,(R u113 Z2928 113)⟩,⟨⟨Z341,Z4696,Z341,Z341⟩,⟨(R u90 Z1351 90),Z5843,(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u45 Z2300 45),(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨Z602,Z5045,Z602,Z602⟩,⟨Z1578,(R Z6862 u64 64),Z1578,Z1578⟩,(R u49 Z2525 49),Z3581⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5451 u22 22) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R Z7362 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2756 u22 22),Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4554,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1186 87),(R Z5765 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2175,Z2989⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4932,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1399,Z6050,Z1399,Z1399⟩,(R u45 Z2331 45),Z3322⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5249,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1636,Z7086,Z1636,Z1636⟩,(R u113 Z2557 113),Z3639⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z5483 u22 22),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R Z1885 u104 104),Z7457,(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2780,Z4076⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4594,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1229 87),Z5789,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u43 Z2225 43),(R Z3073 u64 64)⟩,⟨⟨(R u78 Z496 78),Z4996,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6418,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3432⟩,⟨⟨(R u78 Z721 78),Z5278,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1673,(R Z7298 u16 16),Z1673,Z1673⟩,Z2633,Z3735⟩,⟨⟨(R u84 Z1026 84),(R (R Z5503 u22 22) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1943,Z7657,Z1943,Z1943⟩,(R u87 Z2823 87),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4349 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1093 u93 93),Z5683,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R (R Z2046 u104 104) u111 111),Z7771,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,Z2871⟩,⟨⟨(R u78 Z282 78),Z4652,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1339 90),Z5819,(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u43 Z2250 43),Z3189⟩,⟨⟨(R u107 Z556 107),Z5030,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1556 90),(R Z6769 u16 16),(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u113 Z2510 113),Z3506⟩,⟨⟨Z813,Z5303,Z813,Z813⟩,⟨Z1775,(R Z7340 u16 16),Z1775,Z1775⟩,(R u113 Z2712 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4482,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,(R Z5705 u124 124),Z1146,Z1146⟩,⟨(R u40 (R u8 Z2064 8) 40),(R Z7847 u64 64),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,Z2946⟩,⟨⟨(R u87 Z345 87),Z4704,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1356 90),Z5853,(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u109 Z2315 109),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z612,(R Z5051 u124 124),Z612,Z612⟩,⟨(R u127 Z1605 127),Z6973,(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u49 Z2529 49),Z3591⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5466 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u40 Z1843 40),(R (R Z7369 u16 16) u64 64),(R u40 Z1843 40),(R u40 Z1843 40)⟩,Z2764,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4562,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1190 87),Z5770,(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2179,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z4954 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z6238 u16 16),Z1410,Z1410⟩,(R u45 Z2337 45),Z3327⟩,⟨⟨(R u78 Z700 78),Z5254,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7144 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2576 49),Z3668⟩,⟨⟨(R u87 Z979 87),(R Z5488 u22 22),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1889 u104 104),(R Z7538 u64 64),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2784,Z4096⟩⟩,⟨⟨⟨Z194,Z4602,Z194,Z194⟩,⟨(R u87 Z1236 87),Z5794,(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u107 Z2230 107),(R Z3077 u64 64)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5000,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u84 Z1447 84),Z6438,(R u84 Z1447 84),(R u84 Z1447 84)⟩,Z2480,Z3439⟩,⟨⟨(R Z746 u16 16),(R Z5282 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1677,(R (R Z7319 u16 16) u64 64),Z1677,Z1677⟩,(R Z2651 u20 20),Z3759⟩,⟨⟨(R u84 Z1030 84),Z5664,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u40 Z1959 40),Z7679,(R u40 Z1959 40),(R u40 Z1959 40)⟩,(R u127 (R u87 Z2831 87) 127),Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4234,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1035 84),(R Z5669 u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1988,Z7701,Z1988,Z1988⟩,Z2844⟩,⟨⟨(R u65 Z221 65),(R Z4612 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5800,Z1254,Z1254⟩,(R u107 Z2239 107),(R u109 Z3137 109)⟩,⟨⟨(R u43 Z519 43),Z5017,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1468 29),(R Z6597 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2486 u104 104) u111 111),Z3467⟩,⟨⟨Z755,Z5288,Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7324 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2666,Z3767⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4354 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R Z5690 u124 124),Z1128,Z1128⟩,⟨(R u40 Z2052 40),(R Z7781 u64 64),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z2888⟩,⟨⟨(R u78 Z293 78),(R Z4664 u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1344 90),Z5826,(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u107 Z2272 107),Z3209⟩,⟨⟨Z579,Z5036,Z579,Z579⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z6778 u16 16) u64 64),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,(R u113 Z2516 113),Z3545⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5310 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R (R Z7352 u16 16) u64 64),Z1782,Z1782⟩,(R u113 Z2720 113),Z3842⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1179 87),Z5757,(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2102,Z2960⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z4724 u124 124),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1365,(R Z5860 u124 124),Z1365,Z1365⟩,(R u109 Z2324 109),(R u127 Z3299 127)⟩,⟨⟨Z617,(R Z5215 u22 22),Z617,Z617⟩,⟨(R u127 (R u87 Z1616 87) 127),(R Z7015 u64 64),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,(R u113 Z2550 113),Z3616⟩,⟨⟨(R u90 Z926 90),(R Z5475 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u40 Z1856 40),(R (R Z7391 u16 16) u64 64),(R u40 Z1856 40),(R u40 Z1856 40)⟩,Z2773,Z3876⟩⟩,⟨⟨⟨Z141,Z4571,Z141,Z141⟩,⟨(R u87 Z1197 87),Z5777,(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2204,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z474,(R Z4962 u22 22),Z474,Z474⟩,⟨Z1420,(R (R Z6291 u16 16) u64 64),Z1420,Z1420⟩,(R u109 Z2360 109),Z3359⟩,⟨⟨(R u78 Z710 78),Z5270,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1658,Z7257,Z1658,Z1658⟩,(R u113 Z2602 113),Z3713⟩,⟨⟨(R u84 Z1019 84),(R Z5494 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1913,(R Z7604 u64 64),Z1913,Z1913⟩,(R (R Z2811 u23 23) u63 63),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4242 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1039 84),Z5674,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1993 u104 104),Z7733,(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u40 Z2852 40)⟩,⟨⟨(R u65 Z232 65),Z4628,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1284 90),(R Z5808 u124 124),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u43 Z2243 43),Z3158⟩,⟨⟨(R u43 Z531 43),Z5022,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1477 29),Z6719,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2496 49),Z3493⟩,⟨⟨(R Z774 u111 111),Z5294,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1749,(R Z7332 u16 16),Z1749,Z1749⟩,(R Z2675 u124 124),Z3797⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4360 u22 22) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1137,(R Z5695 u124 124),Z1137,Z1137⟩,⟨(R u40 (R u8 Z2056 8) 40),Z7791,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,(R Z2892 u104 104)⟩,⟨⟨(R u8 Z305 8),Z4680,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1348 90),(R Z5832 u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R Z2294 u124 124),(R u127 Z3241 127)⟩,⟨⟨Z589,Z5042,Z589,Z589⟩,⟨Z1572,(R Z6847 u64 64),Z1572,Z1572⟩,(R u113 Z2521 113),Z3572⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5448 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),(R Z7358 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2742,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4503 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1183 87),Z5762,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 (R u107 Z2140 107) 109),Z2978⟩,⟨⟨(R u8 Z365 8),Z4929,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1392,(R Z5869 u124 124),Z1392,Z1392⟩,(R (R u109 Z2328 109) u111 111),Z3306⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5219 u22 22) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1626,(R Z7060 u16 16),Z1626,Z1626⟩,(R u113 Z2554 113),Z3632⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z5479 u22 22),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1878,(R (R Z7397 u16 16) u64 64),Z1878,Z1878⟩,Z2777,(R Z4062 u22 22)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4578 u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u8 Z1221 8),(R Z5783 u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u43 Z2214 43),(R u107 Z3045 107)⟩,⟨⟨(R u78 Z486 78),Z4993,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1437 u20 20) u26 26),Z6406,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,(R u109 (R u78 Z2364 78) 109),Z3417⟩,⟨⟨(R u78 Z718 78),(R Z5274 u124 124),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1669,(R Z7294 u16 16),Z1669,Z1669⟩,(R u113 Z2614 113),Z3719⟩,⟨⟨(R u84 Z1023 84),(R Z5499 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 Z1930 109),Z7650,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u127 Z2818 127),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4322 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5678,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2038,Z7766,Z2038,Z2038⟩,Z2867⟩,⟨⟨Z244,Z4636,Z244,Z244⟩,⟨(R u90 Z1335 90),(R Z5814 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u43 Z2247 43),(R Z3181 u64 64)⟩,⟨⟨(R u107 Z548 107),(R Z5026 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1492 29),Z6736,(R u29 Z1492 29),(R u29 Z1492 29)⟩,(R u113 Z2507 113),Z3500⟩,⟨⟨(R u78 Z806 78),Z5299,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1768,(R Z7336 u16 16),Z1768,Z1768⟩,(R u49 Z2688 49),Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4476,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,Z5700,Z1143,Z1143⟩,⟨(R u40 Z2060 40),(R Z7796 u64 64),(R u40 Z2060 40),(R u40 Z2060 40)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u87 Z342 87),(R Z4698 u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1353 90),(R Z5844 u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u45 Z2301 45),(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨Z605,Z5047,Z605,Z605⟩,⟨(R u29 Z1584 29),Z6889,(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u49 Z2526 49),Z3583⟩,⟨⟨Z883,(R Z5452 u22 22),Z883,Z883⟩,⟨Z1837,(R Z7365 u16 16),Z1837,Z1837⟩,(R Z2757 u22 22),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4556,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1187 87),Z5766,(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2176,(R u90 Z2990 90)⟩,⟨⟨Z406,Z4933,Z406,Z406⟩,⟨Z1407,Z6118,Z1407,Z1407⟩,(R u45 Z2332 45),Z3323⟩,⟨⟨(R u109 Z657 109),Z5250,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1646 u16 16),(R Z7117 u64 64),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u113 Z2558 113),Z3641⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z5484 u22 22),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R Z1886 u104 104),(R Z7460 u64 64),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2781,Z4086⟩⟩,⟨⟨⟨Z182,Z4596,Z182,Z182⟩,⟨(R u87 Z1231 87),Z5791,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u107 Z2226 107),(R Z3074 u64 64)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4997,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1442 90),Z6422,(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3433⟩,⟨⟨(R u78 Z722 78),Z5279,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1674,(R Z7302 u16 16),Z1674,Z1674⟩,Z2639,Z3739⟩,⟨⟨(R u84 Z1027 84),(R Z5504 u22 22),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1949,(R Z7659 u64 64),Z1949,Z1949⟩,(R u127 (R u87 Z2828 87) 127),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4350 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1122,(R Z5684 u124 124),Z1122,Z1122⟩,⟨(R (R Z2047 u104 104) u111 111),Z7772,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,Z2877⟩,⟨⟨Z283,Z4656,Z283,Z283⟩,⟨(R u90 Z1340 90),(R Z5820 u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R u43 Z2251 43),Z3195⟩,⟨⟨(R u107 Z557 107),Z5031,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z6770 u16 16),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R u113 Z2511 113),Z3517⟩,⟨⟨(R u78 Z815 78),(R Z5304 u124 124),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1778,(R (R Z7342 u16 16) u64 64),Z1778,Z1778⟩,(R u113 Z2713 113),Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4484,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1147,Z5753,Z1147,Z1147⟩,⟨(R u40 (R u8 Z2065 8) 40),(R Z7848 u64 64),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,Z2947⟩,⟨⟨(R u87 Z346 87),(R Z4710 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1358 90),(R Z5854 u124 124),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u109 Z2316 109),(R u127 Z3292 127)⟩,⟨⟨Z613,Z5052,Z613,Z613⟩,⟨(R u87 Z1606 87),(R Z6981 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2530 49),Z3596⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5468 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1847,(R Z7370 u16 16),Z1847,Z1847⟩,Z2769,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4564,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1191 87),(R Z5771 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2196,Z2999⟩,⟨⟨(R u65 Z446 65),(R Z4957 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z6242 u16 16),Z1411,Z1411⟩,(R u109 Z2356 109),Z3328⟩,⟨⟨(R u78 Z702 78),(R Z5255 u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7151 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2578 49),Z3670⟩,⟨⟨Z982,(R Z5489 u22 22),Z982,Z982⟩,⟨Z1890,Z7571,Z1890,Z1890⟩,Z2785,Z4101⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4604,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1238 84),Z5796,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u107 Z2232 107),(R Z3078 u64 64)⟩,⟨⟨(R u78 Z503 78),Z5012,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6442,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,(R (R Z2482 u104 104) u111 111),Z3460⟩,⟨⟨(R Z747 u16 16),Z5283,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7320 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2652 u20 20),Z3760⟩,⟨⟨(R u84 Z1031 84),Z5665,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1975,(R Z7681 u64 64),Z1975,Z1975⟩,(R u127 (R u87 Z2833 87) 127),Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25593 ok25593)
