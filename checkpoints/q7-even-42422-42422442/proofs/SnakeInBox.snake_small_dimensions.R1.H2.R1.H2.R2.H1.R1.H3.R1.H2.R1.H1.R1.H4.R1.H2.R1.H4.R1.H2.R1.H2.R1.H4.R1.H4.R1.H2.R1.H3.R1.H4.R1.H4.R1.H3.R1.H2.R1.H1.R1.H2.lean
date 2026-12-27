import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s28479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 131403519221927) (lf 1117005965339246616) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124497688531386436) (lf 950356289807319082) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057873101) (lf 1044925282094219300) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171595) (lf 10939072536) (lf 1171595) (lf 1171595)) (node (lf 16443187365) (lf 9298275992726942973982) (lf 16443187365) (lf 16443187365)) (node (lf 1080987069898653896) (lf 8707601867903835865096) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 7674701312056231444522) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677893641) (lf 900827140072210486) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 9298276001523035996206) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 8560226073697495678984) (lf 6510321749) (lf 6510321749)) (node (lf 136904835801273) (lf 936853181466918972) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31338833174565) (lf 900806791724777496) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 9298239982621621616704) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 828743699323617300) (lf 15906676901) (lf 15906676901)) (lf 3482023))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 918821190502776862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 1062965522348212272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666798638) (lf 801731997163995174) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 96217938911371) (lf 136352529055768) (lf 96217938911371) (lf 96217938911371)) (node (lf 65425170161703) (lf 1008908577555300392) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002017000365523092) (lf 6789167505832317108232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867123) (lf 801737494722134064) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1810581) (lf 1116999922454822970) (lf 1810581) (lf 1810581)) (node (lf 35738356211759) (lf 8855446061760190873654) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 6567779558648170446862) (lf 778319) (lf 778319)) (node (lf 2056379) (lf 1062977062656868412) (lf 2056379) (lf 2056379))) (node (node (lf 57727649128457) (lf 131948911853592) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 8855365009061525962828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 6494019616045590200356) (lf 15503777959) (lf 15503777959)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 7583834161) (lf 8855256897381701435422) (lf 7583834161) (lf 7583834161)) (node (lf 5436465229) (lf 116011631116356) (lf 5436465229) (lf 5436465229)) (node (lf 16040714415) (lf 8707718977986822127654) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219407) (lf 1116999920575774750) (lf 5436219407) (lf 5436219407)) (node (lf 1515577) (lf 1080976068271767592) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 801715504489578504) (lf 1777753) (lf 1777753)) (node (lf 16712114389) (lf 7674728336952530599984) (lf 16712114389) (lf 16712114389))) (node (node (lf 794655) (lf 1008916280780783688) (lf 794655) (lf 794655)) (node (lf 12953575599) (lf 8265060181606887161914) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 828740400788733966) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 9003056050843736145988) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7315218469) (lf 1080963973643681816) (lf 7315218469) (lf 7315218469)) (node (lf 99135754527527676485877828) (lf 9298276029010826690656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 792723702961012772) (lf 136905372803301) (lf 136905372803301)) (lf 3162419))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357227327522) (lf 9150485867354883948574) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7584096337) (lf 8781289765007005958152) (lf 7584096337) (lf 7584096337)) (node (lf 70926084186193) (lf 8781451913285289263146) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1243039678253408260) (lf 136352529055784) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16711622839) (lf 8264979110216524578862) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 1044909887320457224) (lf 761931) (lf 761931)) (node (lf 70926621139049) (lf 1044932977064640562) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 15369281669) (lf 1117009268907638868) (lf 15369281669) (lf 15369281669)) (node (lf 70922862583869) (lf 9298059838636526469184) (lf 70922862583869) (lf 70922862583869)) (node (lf 7315726437) (lf 8707800029585975410702) (lf 7315726437) (lf 7315726437)) (lf 70926889590849)) (node (node (lf 34637770743847) (lf 1116998268757737496) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560226109437932765320) (lf 116008409333780) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 936838887815741476) (lf 15906726091) (lf 15906726091)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015105904807) (lf 1117009263874179096) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758980293) (lf 950363986388828202) (lf 13758980293) (lf 13758980293)) (node (lf 139104396091597) (lf 1098968477622763556) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476787339) (lf 107214866432024) (lf 11476787339) (lf 11476787339)) (node (lf 134152768077988) (lf 1008901980485435432) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728707) (lf 6494001586253917896712) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 855777396279197738) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84628054252196339615170568) (lf 864793393975787578) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998078618) (lf 9150422830154240180278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369941) (lf 936823497874341896) (lf 8389369941) (lf 8389369941)) (node (lf 9187586568371679461560) (lf 1098982770468175932) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57727649128487) (lf 1008893184392282136) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 8855355999663247949896) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1062930883168141332) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408145))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 3288719401) (lf 1116979577059868702) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 116010825252920) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090831) (lf 8707691956389057855526) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124955783) (lf 819744752982736926) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107957927) (lf 1008911876090232872) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 7674611221371986198536) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724918087124272316500) (lf 855780690384879664) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86441664369572064459407374) (lf 927848738507571264) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 9298276005921082507318) (lf 34638576148511) (lf 34638576148511)) (node (lf 106390194929471084095537232) (lf 6272640660667535507470) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70926889607277) (lf 1071986461069115452) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 90068884532267569981440010) (lf 900815587817930776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893181639) (lf 9298167931624653324364) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 7010528450110397169700) (lf 66528037642281) (lf 66528037642281)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3408241) (lf 1006706695) (lf 1006706695)) (node (lf 7583703081) (lf 9297996769550045495326) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 1099008065611399276) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084202605) (lf 1044926381605847078) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 663601) (lf 102265520603176) (lf 663601) (lf 663601)) (node (lf 31339772715033) (lf 1080980466318344232) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288969) (lf 801715509052981256) (lf 6510288969) (lf 6510288969)) (node (lf 16443547861) (lf 8560226095687728234544) (lf 16443547861) (lf 16443547861))) (node (node (lf 794689) (lf 927853686511222860) (lf 794689) (lf 794689)) (node (lf 12819325111) (lf 8265096210403906191418) (lf 12819325111) (lf 12819325111)) (node (lf 1925351) (lf 936826793187835918) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703836) (lf 8781695128555888640080) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7315365937) (lf 918836583665713176) (lf 7315365937) (lf 7315365937)) (node (lf 128107132035271) (lf 950352988990685192) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063176) (lf 8560090981101837107236) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359031))) (node (node (node (lf 4899151881) (lf 3506553) (lf 4899151881) (lf 4899151881)) (node (lf 12282388627) (lf 8855355976573503766558) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 666607515668217864) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084153393) (lf 8560118005998136262698) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14295408773) (lf 900827139535339566) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 9150449847353957941294) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 74775381114888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 855781794325708850) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88858040197222780681601030) (lf 1135030262339436640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 70922862567481) (lf 9150503900445091135552) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852630117) (lf 9003074035555431710734) (lf 7852630117) (lf 7852630117)) (lf 70926621089889)) (node (node (lf 61027123585067) (lf 1080973869248479256) (lf 61027123585067) (lf 61027123585067)) (node (lf 1663051) (lf 950356289404665892) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 90168543903780) (lf 16040943787) (lf 16040943787)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 131404458746027) (lf 1135030259721961496) (lf 131404458746027) (lf 131404458746027)) (node (lf 15906513101) (lf 1062965521945559082) (lf 15906513101) (lf 15906513101)) (node (lf 1080994218402152652) (lf 7010528451209908797478) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1679499) (lf 109964249595928) (lf 1679499) (lf 1679499)) (node (lf 1499191) (lf 837769590141796392) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 7010510420318724866056) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 936842189572014122) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1269899) (lf 918836589504331834) (lf 1269899) (lf 1269899)) (node (lf 4362575931) (lf 7822284278442500816950) (lf 4362575931) (lf 4362575931)) (node (lf 16980386013) (lf 1044909888931430408) (lf 16980386013) (lf 16980386013)) (node (lf 8389615731) (lf 1062957271447273532) (lf 8389615731) (lf 8389615731))) (node (node (lf 31339370061861) (lf 95660598951960) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115941660810297348) (lf 8855365006862502707272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 6789149506826970382372) (lf 7449927719) (lf 7449927719)) (lf 3293461))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622121) (lf 7084333437505344225310) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071971074416656582) (lf 127557509644348) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194319) (lf 882796790993616934) (lf 16175194319) (lf 16175194319))) (node (node (lf 927837190347636870) (lf 878307491057238046) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 135802102669479) (lf 918844280247222312) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777815) (lf 6789194527430081380360) (lf 1777815) (lf 1777815)) (node (lf 16712114419) (lf 1062946276330930224) (lf 16712114419) (lf 16712114419))) (node (node (lf 104464276209814) (lf 1080971125838446656) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115691405495) (lf 8265006138411358617658) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101296848) (lf 765690006005432334) (lf 15101296848) (lf 15101296848)) (node (lf 68727329366077) (lf 134149009473596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1053944579064422562) (lf 1080959575597105176) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1646665) (lf 9150593980134220103758) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 8781415881189735350308) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 131954281685166) (lf 7822284265248361283614) (lf 131954281685166) (lf 131954281685166)) (node (lf 62127843418185) (lf 6124958618387998687240) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 7010555475006696325162) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 109962102112296) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 1135030259721961512) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973286937) (lf 8560117987306438590472) (lf 5973286937) (lf 5973286937)) (node (lf 16712130803) (lf 8707908134668730171440) (lf 16712130803) (lf 16712130803))) (node (node (lf 417827) (lf 1135019269370642508) (lf 417827) (lf 417827)) (node (lf 105015642808479) (lf 9150666026733141884986) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990891) (lf 1098956382189092878) (lf 1990891) (lf 1990891)) (node (lf 16577847487) (lf 8781713156148537688168) (lf 16577847487) (lf 16577847487))) (node (node (lf 26941189349415) (lf 1116994970222805016) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455598217) (lf 936823495659749384) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621465800) (lf 7674674287159932289060) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506487))) (node (node (node (lf 9195012228) (lf 3391869) (lf 9195012228) (lf 9195012228)) (node (lf 8929061901273685835922) (lf 9150512888952648220702) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178579145) (lf 6272631650169745866760) (lf 132505178579145) (lf 132505178579145)) (node (lf 111225898279995991998988336) (lf 855777391849996330) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3691241495) (lf 1008901984982138926) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 9150512897748741242926) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810587) (lf 8707718961494147710984) (lf 1810587) (lf 1810587)) (node (lf 113643749955258445950943288) (lf 1071957873766400056) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88859811120685952352403462) (lf 1135039060579942512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575985) (lf 9150512907644345892928) (lf 8657575985) (lf 8657575985)) (node (lf 7852564517) (lf 738671706776043540) (lf 7852564517) (lf 7852564517)) (lf 3162371)) (node (node (lf 61027123585039) (lf 954875276826345496) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772278987) (lf 90166329311268) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 855774097744314404) (lf 1941613) (lf 1941613)) (lf 3408201)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 783713199668396062) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 116010288382000) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 792724797909237798) (lf 1957999) (lf 1957999))) (node (node (lf 3154370575) (lf 123156241842200) (lf 3154370575) (lf 3154370575)) (node (lf 31339772698647) (lf 954863182198259752) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 8781397851398063046664) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395719213236274) (lf 8781713122063677227050) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12550660251) (lf 1008913531397734458) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 666610814203101198) (lf 16980353229) (lf 16980353229)) (node (lf 16980599019) (lf 1062963868517138492) (lf 16980599019) (lf 16980599019))) (node (node (lf 57728185999397) (lf 112155286634520) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111478853765) (lf 9150666034429723279432) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 8560036937906308562980) (lf 15638257863) (lf 15638257863)) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446959) (lf 9297942726354516951070) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071970524325265550) (lf 14161018940) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943791) (lf 1071947978161750054) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288457225) (lf 954870333990141982) (lf 3288457225) (lf 3288457225)) (node (lf 9076653869361651925158) (lf 1080973869248479272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023623) (lf 8560081958509419560968) (lf 2023623) (lf 2023623)) (node (lf 139104933028069) (lf 7231979457584931782704) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 253977) (lf 1135014321366990912) (lf 253977) (lf 253977)) (node (lf 106115691372719) (lf 7600959380553625829434) (lf 106115691372719) (lf 106115691372719)) (node (lf 942183) (lf 7674638246268285353998) (lf 942183) (lf 942183)) (node (lf 114852675792889672121417788) (lf 8707800055974254477374) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3288686629) (lf 900819985864507416) (lf 3288686629) (lf 3288686629)) (node (lf 44535120437257) (lf 9298239993616737894484) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205353373736) (lf 7010555471708161441828) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260715))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 16107700401) (lf 9298023791147809767454) (lf 16107700401) (lf 16107700401)) (node (lf 7583965261) (lf 639585917903945736) (lf 7583965261) (lf 7583965261)) (node (lf 62129856716849) (lf 9002803834970951778346) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 123158389325864) (lf 1220629) (lf 1220629)) (node (lf 11511308769138242404392) (lf 6863008546213539004462) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711885013) (lf 828737106817253384) (lf 16711885013) (lf 16711885013)) (node (lf 2023667) (lf 9003074054247129382960) (lf 2023667) (lf 2023667))) (node (node (lf 1466531) (lf 1117005970372755534) (lf 1466531) (lf 1466531)) (node (lf 7084410014100092207262) (lf 7822320312737077985344) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1990819) (lf 7674728318260832927758) (lf 1990819) (lf 1990819)) (node (lf 16510730430) (lf 1099005861018108008) (lf 16510730430) (lf 16510730430))) (node (node (lf 34637904994343) (lf 927847081589604376) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035209) (lf 116008006680590) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 9002839860469435924516) (lf 7315742763) (lf 7315742763)) (lf 3359035))) (node (node (node (lf 13422895238) (lf 3506557) (lf 13422895238) (lf 13422895238)) (node (lf 12013838485) (lf 9150593953745941037086) (lf 12013838485) (lf 12013838485)) (node (lf 1008921229322191048) (lf 7010501413119470108680) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107185) (lf 1062942977796046890) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 1135002774548742190) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276699) (lf 9150593962542034059310) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056395) (lf 8560172030501967134728) (lf 2056395) (lf 2056395)) (node (lf 136905775456441) (lf 1044936277210497080) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1035923583015338118) (lf 783713199668314136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115624272048) (lf 8855446067257749012544) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241477) (lf 765693304540315668) (lf 15638241477) (lf 15638241477)) (lf 3285391)) (node (node (lf 97318524510351) (lf 1135019264605519896) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710789) (lf 1062965521542905892) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194637) (lf 936838891037130788) (lf 7584194637) (lf 7584194637)) (lf 3391821))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 105015240155279) (lf 1135020364117164056) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124504285802504266) (lf 950357389318963242) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104127639757) (lf 8781713118765142343716) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269899) (lf 13086556184) (lf 1269899) (lf 1269899)) (node (lf 16443187349) (lf 864786790262095912) (lf 16443187349) (lf 16443187349)) (node (lf 1728595) (lf 8781388844198808289288) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 8560145027595900534826) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825410069) (lf 927848737836482614) (lf 3825410069) (lf 3825410069)) (node (lf 138001260109995) (lf 7084387493895012302902) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 8707800026287440527368) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 1044939574134423612) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 22542605918217) (lf 918821190502694936) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 9298276011418640646208) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 8707691946493453205524) (lf 16443547845) (lf 16443547845)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 954849988058611742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 1071972721602969648) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143398363182) (lf 8560090982201348735014) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 113810124955787) (lf 138549404860440) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 900825483422728232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974937) (lf 765686707470549000) (lf 974937) (lf 974937)) (node (lf 68727329415253) (lf 8707664940288851722288) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14765211796) (lf 1135009371618508858) (lf 14765211796) (lf 14765211796)) (node (lf 35738356211743) (lf 9150593966940080570422) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 738668408241160206) (lf 778271) (lf 778271)) (node (lf 16846315707) (lf 1071984262045827132) (lf 16846315707) (lf 16846315707))) (node (node (lf 57728185999369) (lf 136347495235608) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 8265096220299510841420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 6567806592340562624548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 925745) (lf 7084387480700872769566) (lf 925745) (lf 925745)) (node (lf 53331750412361) (lf 1062965524495695952) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 8560226090190170095654) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 401417) (lf 1135014319085289502) (lf 401417) (lf 401417)) (node (lf 35737953558569) (lf 1008919572671741992) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 7674647250169005228040) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 8560172052492199690288) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 532505) (lf 1080973874818842696) (lf 532505) (lf 532505)) (node (lf 12953575583) (lf 8265069188806141919290) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 8707691943194918322190) (lf 1990885) (lf 1990885)) (node (lf 139105000128748) (lf 1044942874280263748) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 7315365931) (lf 1116992771199516696) (lf 7315365931) (lf 7315365931)) (node (lf 99135164195684672269221896) (lf 9298276037806919712880) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 801730897652367396) (lf 132506789388489) (lf 132506789388489)) (lf 3195187))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920813158002606098) (lf 9298059819944828796958) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858317001) (lf 9002650693891923230728) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926084186161) (lf 801734200750653482) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1220755) (lf 138549404860456) (lf 1220755) (lf 1220755)) (node (lf 136902151184567) (lf 7600923345159537033262) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007709) (lf 1062924286098374664) (lf 1007709) (lf 1007709)) (node (lf 66528440295481) (lf 1062947375842558002) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125355399856260) (lf 1080987066810892384) (lf 125355399856260) (lf 125355399856260)) (node (lf 35738356228145) (lf 7822338327135587500096) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852597349) (lf 936826796409225230) (lf 7852597349) (lf 7852597349)) (lf 70926889525345)) (node (node (lf 25841409253391) (lf 1135012667535654936) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 1062965520469164052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 1044925280483246116) (lf 15906726059) (lf 15906726059)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 1135023662652096536) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480331) (lf 950367284923760682) (lf 15906480331) (lf 15906480331)) (node (lf 139104127590605) (lf 6494019617145101828134) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 105564055535640) (lf 13624270987) (lf 13624270987)) (node (lf 134152768077972) (lf 1080959575597105192) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990867) (lf 6567788562548890320904) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587504) (lf 8560226092389193351210) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3959676955) (lf 878307492936286266) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998013082) (lf 7379562420672666271798) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369933) (lf 8707908112678497615880) (lf 8389369933) (lf 8389369933)) (node (lf 1121531562716496056) (lf 104462195081276) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 31338833174537) (lf 1080950779503951896) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 9150503904843137646664) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 81372450881556) (lf 1892455) (lf 1892455)) (lf 3178773))) (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (node (lf 4362477615) (lf 1134993975837786142) (lf 4362477615) (lf 4362477615)) (node (lf 131405666967695) (lf 1062965522885083192) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090799) (lf 9002839861568947552294) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113811198828687) (lf 878301993499017246) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015777091751) (lf 1080969471201902632) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 8560054936911655288840) (lf 1777875) (lf 1777875)) (node (lf 13724936101522781798484) (lf 882802288551755824) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 105014032031887) (lf 1008911880586788928) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 7379562422871689527354) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709823844560) (lf 6567788565847425204238) (lf 123709823844560) (lf 123709823844560)) (node (lf 70926889558125) (lf 1099008059235991612) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 102816082649227) (lf 918829986595848216) (lf 102816082649227) (lf 102816082649227)) (node (lf 15503794375) (lf 9150666036628746534988) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 7674611236765148987428) (lf 62129453998121) (lf 62129453998121)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (node (lf 7583834161) (lf 7379562407478526738462) (lf 7583834161) (lf 7583834161)) (node (lf 6510223439) (lf 129756533096556) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946257) (lf 1062940780115361830) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023082331226120) (lf 107214866432040) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 66524279136297) (lf 1117009263874179112) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967257) (lf 828737102253850632) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618513108) (lf 8707800048277673082928) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 303139) (lf 1008918479804039244) (lf 303139) (lf 303139)) (node (lf 105015911243935) (lf 8855446063959214129210) (lf 105015911243935) (lf 105015911243935)) (node (lf 1990887) (lf 1044913185855340558) (lf 1990887) (lf 1990887)) (node (lf 139104597410012) (lf 1044949471350030416) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 7315365925) (lf 954865381221548056) (lf 7315365925) (lf 7315365925)) (node (lf 114912455614601) (lf 116007604027400) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664621465828) (lf 828752495416639524) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408183))) (node (node (node (lf 4899282953) (lf 3187075) (lf 4899282953) (lf 4899282953)) (node (lf 12550824083) (lf 9298077834343338311710) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 7674512142180183867400) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 8707691958588081111082) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1745045) (lf 918841538044854318) (lf 1745045) (lf 1745045)) (node (lf 34638710399027) (lf 9298023799943902789678) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810643) (lf 7231979435594699227144) (lf 1810643) (lf 1810643)) (node (lf 70926621024345) (lf 936849882932019256) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 88859811120685952419553314) (lf 1135030264486920288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575921) (lf 9298077853035035983936) (lf 4362575921) (lf 4362575921)) (node (lf 7315693637) (lf 1098956382994857998) (lf 7315693637) (lf 7315693637)) (lf 70926621089857)) (node (node (lf 61026049810447) (lf 1117002666804314136) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302231115) (lf 950360687451242532) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 7674701308757696561188) (lf 16846250155) (lf 16846250155)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 131403384971407) (lf 1117024657037197336) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832738501) (lf 1071972721200316458) (lf 14832738501) (lf 14832738501)) (node (lf 1135039063399416012) (lf 7674611237864660615206) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1679493) (lf 112163272884248) (lf 1679493) (lf 1679493)) (node (lf 34638441930803) (lf 864791188308672552) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632900) (lf 7674593206973476683784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 8707908131370195288106) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1532059) (lf 927848738104918074) (lf 1532059) (lf 1532059)) (node (lf 68723839311931) (lf 8265006136212335362102) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843421) (lf 9003074032256896827400) (lf 1843421) (lf 1843421)) (node (lf 8389615675) (lf 1098986069003108412) (lf 8389615675) (lf 8389615675))) (node (node (lf 26940786647049) (lf 100059182333976) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115943859833552900) (lf 8855392028460266979400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 747687702123823140) (lf 6912794663) (lf 6912794663)) (lf 3490073))) (node (node (node (lf 1122437) (lf 3211625) (lf 1122437) (lf 1122437)) (node (lf 3288719401) (lf 7527055295275178770462) (lf 3288719401) (lf 3288719401)) (node (lf 936862535504150670) (lf 129756532932668) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194287) (lf 936839987327369254) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837191354310794) (lf 900827138461597726) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015642841255) (lf 927851479636181032) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728711) (lf 792708305234821128) (lf 1728711) (lf 1728711)) (node (lf 139104664576213) (lf 1071953475719888944) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 104464276209806) (lf 1116998271643877440) (lf 104464276209806) (lf 104464276209806)) (node (lf 106115691405487) (lf 8855301948771138011194) (lf 106115691405487) (lf 106115691405487)) (node (lf 843877) (lf 7674611224670521081870) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 7674728344649111994430) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1053937981793255562) (lf 1116988373152940056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535120453701) (lf 9150666037728258162766) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 9002776810074652622884) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3391859) (lf 10134560903) (lf 10134560903)) (node (lf 16107577518) (lf 8265006123018195828766) (lf 16107577518) (lf 16107577518)) (node (lf 5436448841) (lf 6272532570977943535624) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913457) (lf 7674638261661448142890) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 109964249595944) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 1117024657037197352) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901657) (lf 8707691939896383438856) (lf 8120901657) (lf 8120901657)) (node (lf 2040055) (lf 8781695110963702595632) (lf 2040055) (lf 2040055))) (node (node (lf 1351843) (lf 954876383787122766) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 9298239979323086733370) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 78073915998222) (lf 1925315) (lf 1925315)) (node (lf 16779231470) (lf 9003074085033454960744) (lf 16779231470) (lf 16779231470))) (node (node (lf 34637904994347) (lf 1135009369000722456) (lf 34637904994347) (lf 34637904994347)) (node (lf 128106595131529) (lf 1062965519663857672) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621449416) (lf 8560118002699601379364) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3211577))) (node (node (node (lf 109960357789828) (lf 3416479) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416606373) (lf 9298086841542593069086) (lf 12416606373) (lf 12416606373)) (node (lf 132506252353741) (lf 6493992579054663139336) (lf 132506252353741) (lf 132506252353741)) (node (lf 111225898279994892218925104) (lf 882798990016872490) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10671546515) (lf 1008913530592428078) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 9298086850338686091310) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 9002866866674037407752) (lf 1728715) (lf 1728715)) (node (lf 113643749955258445950812216) (lf 1098979471933276216) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 127005875364007) (lf 1135043456478969976) (lf 127005875364007) (lf 127005875364007)) (node (lf 96718788228421268288241712) (lf 8265096213702441074752) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778560549) (lf 747678906030800916) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 91277957943850287122137102) (lf 1008918473160097816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893197963) (lf 950367284521107492) (lf 13893197963) (lf 13893197963)) (node (lf 8389501035) (lf 7674728330355460833316) (lf 8389501035) (lf 8389501035)) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 131404458745999) (lf 819741997224230942) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 950367285326413872) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 7674638259462424887334) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5301854223) (lf 123158389325848) (lf 5301854223) (lf 5301854223)) (node (lf 65424767508519) (lf 1008906378532012072) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 9002758780282980319240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 9003074050948594499626) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244535) (lf 8265060179407863906358) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 6125057700878335901710) (lf 1810637) (lf 1810637)) (node (lf 16980598971) (lf 1071971067906097212) (lf 16980598971) (lf 16980598971))) (node (node (lf 57727112224777) (lf 113254932480024) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 9298239987019668127816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 8707610890496253411364) (lf 15638257831) (lf 15638257831)) (lf 3490079))) (node (node (node (lf 1220741) (lf 3195245) (lf 1220741) (lf 1220741)) (node (lf 7583703087) (lf 6863008537417445982238) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 8590712892) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 1098969576328626214) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435940873) (lf 1008895937332641822) (lf 5435940873) (lf 5435940873)) (node (lf 9076626847213796245654) (lf 1117002666804314152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 8707655911099364409352) (lf 1630359) (lf 1630359)) (node (lf 139104933028053) (lf 8560145030894435418160) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 4362330137) (lf 918844288233209928) (lf 4362330137) (lf 4362330137)) (node (lf 106115691372703) (lf 8265042167208377647162) (lf 106115691372703) (lf 106115691372703)) (node (lf 942187) (lf 8707655914397899292686) (lf 942187) (lf 942187)) (node (lf 114852675792886373586534460) (lf 936853184688291902) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4094042155) (lf 918834384642424856) (lf 4094042155) (lf 4094042155)) (node (lf 57730333745221) (lf 9298276022413756923988) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803303) (lf 7674638258362913259556) (lf 136905372803303) (lf 136905372803303)) (lf 3375405))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 7822320294045380313118) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 7010402333927667777544) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186217) (lf 792727001495896106) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1243006692703223812) (lf 131952334995496) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308769138242404376) (lf 7084369475098456277038) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 15101272265) (lf 855758700152324104) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 1062946277673500720) (lf 2023655) (lf 2023655))) (node (node (lf 1351717) (lf 1135020368882270286) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 8560172033800502018062) (lf 1597603) (lf 1597603)) (node (lf 137455464202430) (lf 1071986462277091436) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 26941189316623) (lf 954868679756480536) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 1062965520066510862) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 828752499980042276) (lf 7449960491) (lf 7449960491)) (lf 3391803))) (node (node (node (lf 13422895236) (lf 3383707) (lf 13422895236) (lf 13422895236)) (node (lf 16443138213) (lf 9298167906335885885470) (lf 16443138213) (lf 16443138213)) (node (lf 1080978823360118984) (lf 7231862342004387381256) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192074449) (lf 1071950177185005610) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 12282159239) (lf 12282159239)) (node (lf 138001528610995) (lf 9298167915131978907694) (lf 138001528610995) (lf 138001528610995)) (node (lf 1663131) (lf 8781532959386884407304) (lf 1663131) (lf 1663131)) (node (lf 136905641238745) (lf 9003074058645175894072) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1035927981061849222) (lf 819741997224149016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953567416) (lf 9150593972437638709312) (lf 12953567416) (lf 12953567416)) (node (lf 15638241445) (lf 792714902304587796) (lf 15638241445) (lf 15638241445)) (lf 3318163)) (node (node (lf 131403519221931) (lf 954876376337989656) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162629) (lf 116009483632676) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 8707908128071660404772) (lf 8389501005) (lf 8389501005)) (lf 3457357))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 131404458762415) (lf 1008922871206674456) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124504285802504260) (lf 950360687853895722) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104396091621) (lf 9003074047650059616292) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1400971) (lf 107214061027352) (lf 1400971) (lf 1400971)) (node (lf 16443023509) (lf 900815587817930792) (lf 16443023509) (lf 16443023509)) (node (lf 696403) (lf 738665114269679624) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 8707718980185845383210) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410057) (lf 1008913531129298998) (lf 3825410057) (lf 3825410057)) (node (lf 855786745484361882) (lf 8264979114614571089974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 8781587002582412951560) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 1062953972912341052) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112241189) (lf 927828389891653656) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 7600977402648716738632) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 855765297222090772) (lf 16443547813) (lf 16443547813)) (lf 3178761))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 1008893184392364062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 116010288939056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503516619794991923246) (lf 828753594928267302) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 113811198697611) (lf 138551552344088) (lf 113811198697611) (lf 113811198697611)) (node (lf 93696104730989123407757334) (lf 918839882200645672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974919) (lf 7010528434717234380808) (lf 974919) (lf 974919)) (node (lf 68727597867093) (lf 828759092486406192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302559) (lf 1135014320964337722) (lf 1302559) (lf 1302559)) (node (lf 35738356146207) (lf 9298167919530025418806) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843297) (lf 8560027918612425900046) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 1099005860212703292) (lf 16846250171) (lf 16846250171))) (node (node (lf 89464347826477860678582280) (lf 138546786926616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 8855446073854818779212) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 6789167521225479897124) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 4362477609) (lf 7379535385880762466334) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434569) (lf 114357799903312) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 8707908129171172032550) (lf 1974385) (lf 1974385))) (node (node (lf 663561) (lf 95668450738216) (lf 663561) (lf 663561)) (node (lf 35737953558553) (lf 1080977167783411752) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 8560090965708674318344) (lf 5973385289) (lf 5973385289)) (node (lf 16980549861) (lf 8707746005082144538672) (lf 16980549861) (lf 16980549861))) (node (node (lf 794649) (lf 1117002671837872200) (lf 794649) (lf 794649)) (node (lf 105015911309487) (lf 8855364999165921312826) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876163) (lf 828740405352136718) (lf 1876163) (lf 1876163)) (node (lf 139105000128732) (lf 1098986069808808004) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 4094042149) (lf 864793387331960856) (lf 4094042149) (lf 4094042149)) (node (lf 99135754527527676485877768) (lf 116009886015530) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 7010564478907416199204) (lf 136904835899593) (lf 136904835899593)) (lf 3227955))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 11289920815357025861650) (lf 7600977379558972555294) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573325) (lf 6051198663690790535176) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722499121) (lf 828755793951522858) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295408787) (lf 878304193596047406) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 8265006131814288850990) (lf 16711688377) (lf 16711688377)) (node (lf 1007691) (lf 1071931485487333384) (lf 1007691) (lf 1007691)) (node (lf 70926621122665) (lf 97865125298226) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1368103) (lf 1080987068958376032) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 8265060184905422045248) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 8781695092272004923406) (lf 7047258181) (lf 7047258181)) (lf 70926889525313)) (node (node (lf 61026049810471) (lf 954873077803057176) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 116008409890836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 1062939679261163556) (lf 16846282987) (lf 16846282987)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 131403384971431) (lf 1080987063388209176) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432133) (lf 950373881993625642) (lf 14027432133) (lf 14027432133)) (node (lf 9298240007368016167116) (lf 6789167522324991524902) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476885643) (lf 107215269134360) (lf 11476885643) (lf 11476885643)) (node (lf 134152365310100) (lf 1116988373152940072) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728659) (lf 6789149491433807593480) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 8707800044979138199594) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302683) (lf 900822190994817082) (lf 1302683) (lf 1302683)) (node (lf 1126002723126591642) (lf 7527136373262611120182) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305045) (lf 8781695088973470040072) (lf 15101305045) (lf 15101305045)) (node (lf 1121530463204868280) (lf 936856480001851452) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 57728185999399) (lf 1116979577059786776) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943860034904130) (lf 9298077857433082495048) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 6272640672762163413028) (lf 7449944167) (lf 7449944167)) (lf 3195157))) (node (node (node (lf 2483200005) (lf 3228003) (lf 2483200005) (lf 2483200005)) (node (lf 401455) (lf 6715398556030482104350) (lf 401455) (lf 401455)) (node (lf 131405532717199) (lf 116011630624828) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 828753599491670054) (lf 16175194343) (lf 16175194343))) (node (node (lf 783713206178758790) (lf 878304192522305566) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505339063) (lf 1116998268757737512) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777863) (lf 8707628889501600137224) (lf 1777863) (lf 1777863)) (node (lf 13724936103172250566740) (lf 936845484885508144) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 105014031999119) (lf 1008913531800387648) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638307647519) (lf 7527136375461634375738) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709823844560) (lf 747675607495917582) (lf 123709823844560) (lf 123709823844560)) (node (lf 70926889558077) (lf 129750962896956) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 129205167055019) (lf 927837185984806936) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512007) (lf 9298276018015710412876) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 8560054952304818077732) (lf 66527500509225) (lf 66527500509225)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607919) (lf 7527136360068471586846) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583965263) (lf 134154579607668) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946225) (lf 6789194546121779052586) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 105564055535656) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 1080987063388209192) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288921) (lf 7010591485112017682440) (lf 6510288921) (lf 6510288921)) (node (lf 2023543) (lf 8781587024572645507120) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 1080976073842098252) (lf 319523) (lf 319523)) (node (lf 12819325103) (lf 9150593969139103825978) (lf 12819325103) (lf 12819325103)) (node (lf 1892547) (lf 1062927584633257998) (lf 1892547) (lf 1892547)) (node (lf 16846348527) (lf 8781713142954398154832) (lf 16846348527) (lf 16846348527))) (node (node (lf 1351139265865973802) (lf 1008908577555300376) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 128106595147913) (lf 936823494854443016) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 7010591500505180471332) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424567))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308986035) (lf 7822347315643144585246) (lf 16308986035) (lf 16308986035)) (node (lf 132506252353743) (lf 8707529810309797806088) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926083956785) (lf 9002839863767970807850) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14295408773) (lf 927848737299611694) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399019) (lf 8265060175009817395246) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810635) (lf 7674701293364533772296) (lf 1810635) (lf 1810635)) (node (lf 70926621024313) (lf 1044936275599523896) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 88859811084653856798556166) (lf 1117024662070427760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8657575997) (lf 8265069192104676802624) (lf 8657575997) (lf 8657575997)) (node (lf 7315693605) (lf 6272631656766815633428) (lf 7315693605) (lf 7315693605)) (lf 70926620958785)) (node (node (lf 61027123585063) (lf 1135017065582231576) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893214411) (lf 90165524004900) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 8560145024297365651492) (lf 15772246187) (lf 15772246187)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 105015105872015) (lf 1135039055815114776) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906480325) (lf 1098994318964588586) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598604) (lf 8560054953404329705510) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13691338884) (lf 113262784528408) (lf 13691338884) (lf 13691338884)) (node (lf 31339772796967) (lf 900819985864507432) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 8560036922513145774088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 9003056036550084984874) (lf 1990771) (lf 1990771))) (node (node (lf 10671579283) (lf 954870335869190202) (lf 10671579283) (lf 10671579283)) (node (lf 8389107771) (lf 8855301946572114755638) (lf 8389107771) (lf 8389107771)) (node (lf 14832804045) (lf 1062924287440945160) (lf 14832804045) (lf 14832804045)) (node (lf 2072827) (lf 107760730013756) (lf 2072827) (lf 2072827))) (node (node (lf 57727649128485) (lf 105557411561496) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 8855446071655795523656) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 7010510435711887654948) (lf 16040927463) (lf 16040927463)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688745) (lf 8264925058224903012382) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071971074416656526) (lf 134154579509308) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507191861423) (lf 1044926379994873894) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 927837191354310790) (lf 918841536971112478) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015642742935) (lf 954873077803057192) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023635) (lf 7231916385199915925512) (lf 2023635) (lf 2023635)) (node (lf 16980549875) (lf 1098975073886765104) (lf 16980549875) (lf 16980549875))) (node (node (lf 104464276177038) (lf 1116999922857476160) (lf 104464276177038) (lf 104464276177038)) (node (lf 106115691405471) (lf 9150449853951027707962) (lf 106115691405471) (lf 106115691405471)) (node (lf 876645) (lf 8707628892800135020558) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 8560172060188781084734) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1053944578863022218) (lf 837769590141796376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259987013) (lf 9298276019115222040654) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 765702105196740644) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3178869) (lf 11208302727) (lf 11208302727)) (node (lf 131954281685166) (lf 8855301933377975222302) (lf 131954281685166) (lf 131954281685166)) (node (lf 62128917192781) (lf 6493893499862860808200) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202577) (lf 8560081977201117233194) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12013756563) (lf 113262784528424) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 1135039055815114792) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272277) (lf 8781478916191355863048) (lf 15101272277) (lf 15101272277)) (node (lf 16712130791) (lf 1044931879163985968) (lf 16712130791) (lf 16712130791))) (node (node (lf 1368227) (lf 1008919579315667022) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 9298276008120105762874) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 7674701296663068655630) (lf 1925283) (lf 1925283)) (node (lf 16779231422) (lf 1062977063999078504) (lf 16779231422) (lf 16779231422))) (node (node (lf 26941189349391) (lf 900825483422728216) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668971721) (lf 950349690858405902) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 8707691955289546227748) (lf 1925227) (lf 1925227)) (lf 3277113))) (node (node (node (lf 109960357789828) (lf 3441021) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416606357) (lf 8265096195010743402526) (lf 12416606357) (lf 12416606357)) (node (lf 132506252353737) (lf 6789140484234552836104) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 936842186350624810) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 8265096203806836424750) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056403) (lf 855758704581525512) (lf 2056403) (lf 2056403)) (node (lf 113643749955258445145505848) (lf 101163660181560) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 819750800901554310) (lf 1135043458626453624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115691389105) (lf 9150539929242110165056) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906709733) (lf 6494019607249497178132) (lf 15906709733) (lf 15906709733)) (lf 3219847)) (node (node (lf 97318524510375) (lf 1080976068271767576) (lf 97318524510375) (lf 97318524510375)) (node (lf 8634004080183119200394) (lf 950373881590972452) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 8560226089090658467876) (lf 68727060930637) (lf 68727060930637)) (lf 3457353)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 864777994169024542) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028331806735) (lf 950373882396278832) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503521126143666995246) (lf 8560081975002093977638) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5301985295) (lf 131952334995480) (lf 5301985295) (lf 5301985295)) (node (lf 34638307680295) (lf 1080963973643681832) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 747672313524437000) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 1062942979138617386) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627467) (lf 1080971125435793466) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244527) (lf 9298086854736732602422) (lf 35738356244527) (lf 35738356244527)) (node (lf 2072797) (lf 6272631653468280750094) (lf 2072797) (lf 2072797)) (node (lf 2056435) (lf 1098992666072973372) (lf 2056435) (lf 2056435))) (node (node (lf 31339370061833) (lf 116553870016536) (lf 31339370061833) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 9298276015816687157320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 8781397866791225835556) (lf 16040911015) (lf 16040911015)) (lf 3178789))) (node (node (node (lf 1351813) (lf 3309933) (lf 1351813) (lf 1351813)) (node (lf 401449) (lf 7084369466302363254814) (lf 401449) (lf 401449)) (node (lf 44535523156041) (lf 104462195253310) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911023) (lf 91268055531558) (lf 16040911023) (lf 16040911023))) (node (node (lf 401423) (lf 1008913529518686238) (lf 401423) (lf 401423)) (node (lf 9076653869361651826838) (lf 1135017065582231592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 9002803816279254106120) (lf 2023575) (lf 2023575)) (node (lf 16980582645) (lf 8707718983484380266544) (lf 16980582645) (lf 16980582645))) (node (node (lf 6509813785) (lf 927851487487967304) (lf 6509813785) (lf 6509813785)) (node (lf 12953575607) (lf 8855337977568157040698) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 9002803819577788989454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 1062953974254895166) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7315267627) (lf 954863182198259736) (lf 7315267627) (lf 7315267627)) (node (lf 57729259970569) (lf 9150666047623862812768) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 8560081973902582349860) (lf 132506789404873) (lf 132506789404873)) (lf 3506477))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 63225878470707) (lf 8265042151815214858270) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510223433) (lf 7674485120582419595272) (lf 6510223433) (lf 6510223433)) (node (lf 62129722695761) (lf 8560090984400371990570) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981044251920580612) (lf 131954482479144) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308769138242289688) (lf 8264961095818015064110) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16711950553) (lf 882780298319200264) (lf 16711950553) (lf 16711950553)) (node (lf 2023607) (lf 1071953476928258096) (lf 2023607) (lf 2023607))) (node (node (lf 2751766533) (lf 1008922877850550356) (lf 2751766533) (lf 2751766533)) (node (lf 35738356260921) (lf 8855337980866691924032) (lf 35738356260921) (lf 35738356260921)) (node (lf 8929278100447367282850) (lf 8781532962685419290638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70926889590897) (lf 1099008060041363564) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 61026184060967) (lf 1008911876090232856) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769540) (lf 78073916186638) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 855774093315112996) (lf 16040960235) (lf 16040960235)) (lf 3244351))) (node (node (node (lf 1138699) (lf 89620801110040) (lf 1138699) (lf 1138699)) (node (lf 16443138197) (lf 9150666011339979096094) (lf 16443138197) (lf 16443138197)) (node (lf 1080987069898670284) (lf 7674584199774221926408) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192074417) (lf 1098971775351881770) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 819742003734659206) (lf 837769597188259894) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 9150666020136072118318) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 9002893888271801679880) (lf 2056347) (lf 2056347)) (node (lf 136905641238713) (lf 1062950675720011832) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8486322024707295297670) (lf 837756396002066456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953567408) (lf 9298167925027583557696) (lf 12953567408) (lf 12953567408)) (node (lf 16443613413) (lf 7010555462912068419604) (lf 16443613413) (lf 16443613413)) (lf 3326211)) (node (node (lf 105015240155303) (lf 1008919572671741976) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 950352991003951142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623630630988) (lf 8781695104366632828964) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490125))))) (node (node (node (node (node (lf 548883) (lf 3490127) (lf 548883) (lf 548883)) (node (lf 131403519221903) (lf 1080980466318344216) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432139) (lf 116009885728810) (lf 14027432139) (lf 14027432139)) (node (lf 132507057823949) (lf 1062939680603734052) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1663115) (lf 102265520603160) (lf 1663115) (lf 1663115)) (node (lf 101167016476820) (lf 927837185984806952) (lf 101167016476820) (lf 101167016476820)) (node (lf 1745107) (lf 6272640657369000624136) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 8781505956480817807402) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5973155865) (lf 1080971125167358006) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998078634) (lf 8855274924974350483510) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820749) (lf 9002947931467330224136) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521802424) (lf 1071961172301299772) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 26940786663433) (lf 954849988058529816) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 8265060189303468556360) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1044916484390223892) (lf 15369543845) (lf 15369543845)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 1080950779504033822) (lf 1450033) (lf 1450033)) (node (lf 131405666967755) (lf 1062965522482430002) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 8560118003799113007142) (lf 16175194347) (lf 16175194347))) (node (node (lf 96217938911367) (lf 107212987236382) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091763) (lf 927847081589604392) (lf 105015777091763) (lf 105015777091763)) (node (lf 581655) (lf 7231889363602151653384) (lf 581655) (lf 581655)) (node (lf 13724936103172250681444) (lf 8707691961886615994416) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 4228112399) (lf 918839888039215168) (lf 4228112399) (lf 4228112399)) (node (lf 34638576148527) (lf 9298239977124063477814) (lf 34638576148527) (lf 34638576148527)) (node (lf 8657838161) (lf 8707601871202370748430) (lf 8657838161) (lf 8657838161)) (node (lf 2072701) (lf 127551939608636) (lf 2072701) (lf 2072701))) (node (node (lf 3959808043) (lf 864786790262095896) (lf 3959808043) (lf 3959808043)) (node (lf 5302198343) (lf 9150593979034708475980) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 765702100633337892) (lf 66528037642313) (lf 66528037642313)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 62126769446953) (lf 8264979101420431556638) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465225) (lf 1062977069569114216) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 8781695105466144456742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5436219401) (lf 100066497314856) (lf 5436219401) (lf 5436219401)) (node (lf 66524816023607) (lf 1008922871206674472) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901717) (lf 9002812823478508863496) (lf 8120901717) (lf 8120901717)) (node (lf 16980549845) (lf 882802292578353200) (lf 16980549845) (lf 16980549845))) (node (node (lf 6510092313) (lf 1135017070347386952) (lf 6510092313) (lf 6510092313)) (node (lf 105015911309471) (lf 9298086856935755857978) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876131) (lf 882783596854083598) (lf 1876131) (lf 1876131)) (node (lf 139105000063196) (lf 8707908152260916215888) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 7315267621) (lf 900822184887795736) (lf 7315267621) (lf 7315267621)) (node (lf 99135754527527676485861384) (lf 950349690455752712) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 7674647265562168016932) (lf 136905372803273) (lf 136905372803273)) (lf 3277107))) (node (node (node (lf 2751668233) (lf 3473785) (lf 2751668233) (lf 2751668233)) (node (lf 12550856883) (lf 7822338308443889827870) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595533) (lf 6272559592575707807752) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084153425) (lf 7674674290458467172394) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1220741) (lf 864786796906020910) (lf 1220741) (lf 1220741)) (node (lf 136352328261814) (lf 8855301942174068244526) (lf 136352328261814) (lf 136352328261814)) (node (lf 614427) (lf 1098953083654209544) (lf 614427) (lf 614427)) (node (lf 70926621122617) (lf 8707718984583891894322) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 30239724216359) (lf 1117015865977405536) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575929) (lf 8855355995265201438784) (lf 4362575929) (lf 4362575929)) (node (lf 7047258149) (lf 1044913187466313742) (lf 7047258149) (lf 7047258149)) (lf 70926889394241)) (node (node (lf 34637770743823) (lf 1008916274136809496) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443753096) (lf 950352990869733412) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 1071946878650122276) (lf 16040943819) (lf 16040943819)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 105015105904783) (lf 1117015860944044056) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832771277) (lf 1044951123436044330) (lf 14832771277) (lf 14832771277)) (node (lf 1135039063399416036) (lf 765703200144965670) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 109962102112280) (lf 13624500363) (lf 13624500363)) (node (lf 134152767963284) (lf 1135002771930857512) (lf 134152767963284) (lf 134152767963284)) (node (lf 1744981) (lf 747672308961034248) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 8781587021274110623786) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269907) (lf 900827140340645946) (lf 1269907) (lf 1269907)) (node (lf 9224227823600260169882) (lf 7600923349557583544374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 9003056017858387312648) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 1044942872669356092) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241161) (lf 1134993975837704216) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 8265069196502723313736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 6494001601647080685604) (lf 7047274535) (lf 7047274535)) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 7583703087) (lf 6862972508620426952734) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 116012436029500) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058031) (lf 855775192826740774) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 927828394254614662) (lf 864780749256523806) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107859607) (lf 1135012667535654952) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023641) (lf 765686712033951752) (lf 2023641) (lf 2023641)) (node (lf 139104933028083) (lf 1044931877553012784) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87421510402190) (lf 1080969474624847936) (lf 87421510402190) (lf 87421510402190)) (node (lf 96111964126363120197550110) (lf 7822284280641524072506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101296856) (lf 6494019603950962294798) (lf 15101296856) (lf 15101296856)) (node (lf 70926889492541) (lf 130850474541116) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 837765199679471754) (lf 1008901980485435416) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893165191) (lf 8855446074954330406990) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820872) (lf 8707628904894762926116) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260711))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 12886352046) (lf 7600923336363444011038) (lf 12886352046) (lf 12886352046)) (node (lf 53331750395977) (lf 6051171642093026263048) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084202601) (lf 792726996932493354) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3422724115) (lf 107215269134376) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 1117015860944044072) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901705) (lf 7674674271766769500168) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 936845488106897456) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 1117004870861127756) (lf 352291) (lf 352291)) (node (lf 12819325087) (lf 9298167921729048674362) (lf 12819325087) (lf 12819325087)) (node (lf 1892515) (lf 1071934784022216718) (lf 1892515) (lf 1892515)) (node (lf 16846282943) (lf 1062963869859545168) (lf 16846282943) (lf 16846282943))) (node (node (lf 1433647) (lf 1080966172666970136) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 950373879711924232) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 7231952429390097743908) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473719))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 133603213631667) (lf 8265069173412979130398) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556937) (lf 6125057697579801018376) (lf 123709085556937) (lf 123709085556937)) (node (lf 111225898279995991999184976) (lf 828755798514925610) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3691192343) (lf 954870335063883822) (lf 3691192343) (lf 3691192343)) (node (lf 34638710399003) (lf 8265069182209072152622) (lf 34638710399003) (lf 34638710399003)) (node (lf 2056413) (lf 8560145008904202862600) (lf 2056413) (lf 2056413)) (node (lf 113643749955258445950943320) (lf 1062950674377441336) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88859811120682653817520134) (lf 1135039058432458864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 70922862534705) (lf 8855365002464456196160) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564549) (lf 6493992585651732906004) (lf 7852564549) (lf 7852564549)) (lf 70926084087873)) (node (node (lf 61026049777679) (lf 927853678659469336) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 116009483075620) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 8707718976887310499876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 131404458746023) (lf 1135043453861691416) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906611405) (lf 116009886285866) (lf 15906611405) (lf 15906611405)) (node (lf 1135039063399366860) (lf 8707628905994274553894) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1171471) (lf 116561319460888) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 927841584031383592) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 8707610875103090622472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 1044928580629102634) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579275) (lf 1008908582051905594) (lf 10671579275) (lf 10671579275)) (node (lf 8389140541) (lf 9150449851752004452406) (lf 8389140541) (lf 8389140541)) (node (lf 1810645) (lf 1098953084459974664) (lf 1810645) (lf 1810645)) (node (lf 16980599027) (lf 1044949469739221052) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338833158153) (lf 109955994943512) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 9298167929425630068808) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 7674593222366639472676) (lf 16577798375) (lf 16577798375)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 4362477615) (lf 9150368773764572102686) (lf 4362477615) (lf 4362477615)) (node (lf 1071971074416623758) (lf 8590614588) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040943823) (lf 1062940778772791334) (lf 16040943823) (lf 16040943823))) (node (node (lf 122889) (lf 927848736225869854) (lf 122889) (lf 122889)) (node (lf 7010591510958326464662) (lf 1008916274136809512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728663) (lf 7674638242969750470664) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 96765613670448) (lf 16443662549) (lf 16443662549))) (node (node (lf 855771350710796430) (lf 1135012670153392192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575611) (lf 9298023806540972556346) (lf 12953575611) (lf 12953575611)) (node (lf 876647) (lf 792711603769704462) (lf 876647) (lf 876647)) (node (lf 114852675792889672658288700) (lf 8560226103384309628990) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8633913991695749628042) (lf 864791188308672536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729796874309) (lf 8855446078252865290324) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 792723698397610020) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3195253) (lf 13355786375) (lf 13355786375)) (node (lf 131954281685166) (lf 9150449838557864919070) (lf 131954281685166) (lf 131954281685166)) (node (lf 6510223437) (lf 6789041405042750504968) (lf 6510223437) (lf 6510223437)) (node (lf 70926084202545) (lf 8707655929791062081578) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7748434236364146507923) (lf 123156241842216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511056563710617518104) (lf 1135043453861691432) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14564368585) (lf 9002839845076273135624) (lf 14564368585) (lf 14564368585)) (node (lf 16712130743) (lf 8781713125362212110384) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400995) (lf 1080977173353726030) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 7600959383852160712768) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 855762003116408846) (lf 1990851) (lf 1990851)) (node (lf 16779165886) (lf 1071984263253835880) (lf 16779165886) (lf 16779165886))) (node (node (lf 61026184060971) (lf 918839882200645656) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311039013001) (lf 950352989393338382) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 8781478931584518651940) (lf 7449976939) (lf 7449976939)) (lf 3309881))) (node (node (node (lf 109960357789828) (lf 3473789) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443187379) (lf 8855446048566051340318) (lf 16443187379) (lf 16443187379)) (node (lf 8855446076609906966728) (lf 738665109706276872) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107217) (lf 1044928579018129450) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 1116999921649516590) (lf 10671546503) (lf 10671546503)) (node (lf 105015911276715) (lf 8855446057362144362542) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 7674728314962298044424) (lf 1728667) (lf 1728667)) (node (lf 113643749955257345633878072) (lf 8707908139066776682552) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1035927981531652258) (lf 86864103194648) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115624272048) (lf 9298113881832055013440) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443580645) (lf 6789167512429386874900) (lf 16443580645) (lf 16443580645)) (lf 3252619)) (node (node (lf 105015240155307) (lf 1117004865827602456) (lf 105015240155307) (lf 105015240155307)) (node (lf 1679437) (lf 1044951123033391140) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 8707800041680603316260) (lf 8389533805) (lf 8389533805)) (lf 3490121)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 900806791724859422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100948774286038799349235726) (lf 1044951123838697520) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 8707655927592038826022) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 43433863667727) (lf 131954482479128) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307581975) (lf 1116992771199516712) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 6494019600652427411464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 1098971776157646890) (lf 2007157) (lf 2007157))) (node (node (lf 1269909) (lf 1116994973108994106) (lf 1269909) (lf 1269909)) (node (lf 35738356244511) (lf 8855392018564662329398) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 6493992582353198022670) (lf 794719) (lf 794719)) (node (lf 2056427) (lf 114357799878716) (lf 2056427) (lf 2056427))) (node (node (lf 57728186064937) (lf 123151745089560) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412634141899923931268) (lf 8265069198701746569292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 747687706687225892) (lf 16577781927) (lf 16577781927)) (lf 3195173))) (node (node (node (lf 1613957) (lf 3162479) (lf 1613957) (lf 1613957)) (node (lf 532529) (lf 8264961087021922041886) (lf 532529) (lf 532529)) (node (lf 53331750412365) (lf 1062965523690389572) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407143362735) (lf 8560145025396877279270) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 663567) (lf 1080971123556745246) (lf 663567) (lf 663567)) (node (lf 9076653868811560468630) (lf 1008918473160097832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004269683425430) (lf 792708309798223880) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16712114405) (lf 9002866888664269963312) (lf 16712114405) (lf 16712114405))) (node (node (lf 532511) (lf 954873085252239432) (lf 532511) (lf 532511)) (node (lf 106115691307167) (lf 9150485882748046737466) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892581) (lf 801718803024461838) (lf 1892581) (lf 1892581)) (node (lf 139104664527069) (lf 936856483223175236) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4093992997) (lf 1008906378532012056) (lf 4093992997) (lf 4093992997)) (node (lf 57729796874249) (lf 9298240000213807661152) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 8707655926492527198244) (lf 136904835915977) (lf 136904835915977)) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (node (lf 11289668611578869858322) (lf 8855337962174994251806) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7583965257) (lf 8559928836122088685576) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695729) (lf 8707664936990316838954) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243039678052057092) (lf 136350381572136) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526455) (lf 7084387489496965791790) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 936823494652952584) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 8707691962986127622194) (lf 2039929) (lf 2039929))) (node (node (lf 10773348921001831055364) (lf 1080980471888609364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592317) (lf 9150485886046581620800) (lf 4362592317) (lf 4362592317)) (node (lf 1876069) (lf 8560226076996030562318) (lf 1876069) (lf 1876069)) (lf 70926889590881)) (node (node (lf 61026184060943) (lf 1080969471201902616) (lf 61026184060943) (lf 61026184060943)) (node (lf 7969930299079227113608) (lf 950352989795991572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 882795691481989156) (lf 16846266603) (lf 16846266603)) (lf 3350935))) (node (node (node (lf 2885804043) (lf 107212987154456) (lf 2885804043) (lf 2885804043)) (node (lf 12416491669) (lf 9298239963929923944478) (lf 12416491669) (lf 12416491669)) (node (lf 1080987069898670280) (lf 8560027915313891016712) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 93467078787114) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410071) (lf 878304194132918326) (lf 3825410071) (lf 3825410071)) (node (lf 138001528610987) (lf 9298239972726016966702) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126020867216195738) (lf 882780302345797640) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 136905641107641) (lf 882809985133166652) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 26940786663461) (lf 864777994168942616) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953518256) (lf 9150666030031676768320) (lf 12953518256) (lf 12953518256)) (node (lf 15906676933) (lf 8707655917696434176020) (lf 15906676933) (lf 15906676933)) (lf 3449251)) (node (node (lf 97318524477583) (lf 1080977167783411736) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249052440094493458500) (lf 116009617293350) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139104396091627) (lf 9003056033251550101540) (lf 139104396091627) (lf 139104396091627)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p28479 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31ae0c28c9297a3102427f4bcd82b2037463e8cdf037e072c6548d0310b702142f181b48933104c27f43a3870212441c840278afa037463e8027006200b467b8c6b070612641d14859996e037463e8857838a337a42ac6fd199d20d633a85cc8e1b01840bd404380863e32382c705095e1c32409c85d10691fa62ee860e8237047408d80248faf21ec42f47d38bb634123e0c11b06111ed62c0860e8f2304b4056478d8bd613fa3c5c383074710541d1477b870215bc248839281bb054c7dc80dd196e160468181c919bd1aae43587c081bf1aac06f877b10b51d0e3a184ef0e951dde1c183a28eeb1c7434e47738b2a172a3b8c7e9108a2162354c05b02f11a9e0ba8177002a15240db462590d61ea22b4c7770f590d762ef85e109fd0b6e43687b481bb037416d8ced03fa054c7dc856918d6161468380dd1f5a15ec1f086a70f16333c68086e90abe14fc3bf8ca90ee633dc017838102a605dc0bc804700b6317403f86250eea33b41598cc3019e1a5c00486a906ba1dc2312c2910ad231ac2c28d0701ba3eb42bd83e10d4e1e2c6678d010dd2157c3b982db19da0acc312477f82a607d43bc81630a7e15047da477382a6053c0a88ca9198607d43bc81630a7e15040bb82670ee51de6005800d02f215240d9477585da337a3b9c1f503610b6e2b48fad19ee0a64683878b199e054c01e81630af616046808d030dd21dcc16d8cde8c4b330c34b86250d521f041aec86b10a90b6e63584910ade333c1ae87310d5a215c3ba87d31ec20b6a3b9c5811a0614fc06e8153052205dc0fa8ca90386337a312c0cf04bd0ed608983088537054c0b140dd81ba341c14cc58504c7054c7dc40dd9926054c06e82631f763402131ccdf04c61cb468442638f16333c0c6858f0dd2158c2b48c6b04c616d41d886a70d5a21543b987a90f16333c37485630ad231ac0c6858f04c616d41d886a70d5a21643bc87e90b620a6c14c879107760ed467b43bb870601142c3839e876b15a463583b10d4e1e2c667818d0ac62f445e68381071200bc1dd83b5072612a4409877f100618943c68d028c4b20fc322858f17a2160430885d50bba178c6828ca9194e02d431283eb083d1e462b48c6b07ee1e4467b8381005e0e4a3c8c78d082a340a3c6c65b1a111a9e247849119ee0e0c02285870741098e3c58ccf0dd2158c14b8ced04c6330c2b48c6b02a620cc3ba883b10ae1ab4353848f092214ec67b8383008a161c1d183f719be105468185fd0386191c6548d05010a0bdc0fb8f7281bb324c2b48c6b0f16333c7d68cf7070215bc01784911f7a3404374858f031a3efc356872701ba1ea43b987e310620e4c2d883f70c8a17d43098d0281bb333c0c6858f029a31ac0b583e7039e00143c886450b6220cc3ba878d1ec203723c8cc6b199e09441ad82d91ec21f5c06e877b8ef61e427dfc18d0b1e053442a88570ee61dd43d487d3106605ac16c85b1039e0d6c32282509f7b054c7ddc57b1f7300f40b14263829a15a4635878b199e033c34b829504c61f043b988551f5a33dc2b784910d521b9c684456982a601042b48d030b02058a7dbc7ab10da1f0a2b4c0410f16333c0a98279050a337c6618d070e62054434b856902c614fc2a0857b1a021ba435388550ee61ea43e08fb719263ee413082e905e232a404281b49f730a44149817703fa33b27dbc151031a0a541f3800504c53ed60bc801503653ece26b8faf8a2e127a3f3c85d0fcd1e2e0a98fad19ee3ebc0068027008231ac13982811986341c66f8151019e1a5c24880df0f161dcc3e0826505d20bc41758ca919da3ec60fb81ae9f5f3eb467b815302c609fc13982810a82157c2c08c6b1986341c66f8d03019e12440a886970e621aac42a87730f82099417482f105d632a467681f703613eb60a980450b0e058a3d0c85d0f413eae2f6808f03693ea63bb882d0a792ece2f481b28c2f143426a852c8c27184c2a08616816b053c02681e302d902ce0598015016929f653e809b1765297e52f8fa9171211045c84fa988b211345c24fa785a20b1c169899295930b2c16a89b694bf117c229844717411e4e372879290cf012c2c7816c8feb2b5456986a515911e4e32d872b17851e0e25581110f03023c27f45d38ba6287c53085a914bd042643388690f021e0c3fa8793078a129c0844cfb909e1fd2653cca703ca34141db8cfa994f32a41db8ca68ba7174c51485a7144d174e2d585ad14f917462e9853f0ba13e960c4817f18fd3e8e26e852e9f4311941f684329f3f04340974f9d829a052c0a78d8c9f3708347ccc5e90c853e5e17b82710aa206da7cac5eb03653e4e1868f918e4a1c8c2ae4f8f822e00921f3c58f02dd0f861f384ad07c13e361c184990b060e8a7c5c383081a161c07583a29f13073c04c8f888bcf179c2f284fe9f1325e404e89849f0f043c08880249f0b207c2dcc873101116de2dc85330b6d3e0e439881e87ff0fac1ff4f8187e610e2403c783100d3dfe1d483ed08c610ca7bec3a9086d3dee39087569ef311bc7bbc50f0a553dd61f684189ee717a40db4307835e06cc08985eb0bda13fa182c30709fa0c127b8c58d0bb6187a7b7c21902f93db62bb85c89ed7180c7b4c60b0ab93d9e08c81309ecb134c16686f29ec704340984f6198d6040c66744cd8a06147c22b84cd0a513d7e041808709fd) (q (ReplayFast.packedGroup 6 0x1c0a82dc119069604ca82cc03300e1415e2bb86cb0f6f152c2e546c38db61eda359c6c30d662f3a82ac715065d414e3a5904f0e8d414635a8bce87cf145c24380eb07cd413e2ff8ffca09b165c2e7474b8c0a1b143a5504b875212fa824c18f1b251f6e3ed8794a08f0f3425f504590f21ff641387fc901f203c43c47c7874e0ffc1e187c70ff1410e2bd85cca083059c71e503f8e0e1c2c35887aca07b0b2c36786f2a077143c81cc465083140de35e8706a06b16b437a50338e321c5c2ae503189e213f43a447f390ca1fca816c605205940be2888ff8a05b17fc2ae502b85961b3c37a50298b5a01ac1c583c6865f0d5419747ef8ffe1fba24ac4850929409e2ee8ffca04b0e2c7a1502382a60a220b1c28902c60a2a810c1a31909058e0208162a03f0ea47f04c9988be3b22407c827101d320e6868c83030a32623ffc87b0ffd21660ab88588a2b121c28a43c58b5a133c03583a7088e0f1280ec6330ead2136427884ca03712c425e8706a0331b4c3aa50178a321d1a80ac167054921c62358f7c8f7f213c3df42b9857221c23f0c80b0fc13f6680486f281db038c7ec40e581da0392809c119026d0ae64398860856f0adc25e82b8a0231b747f9500f89de13c4184500d890a1a9424b43e78d8e127a1a4c34907cd402e21580b2a01316e44305007821a401607c835502613ece2438fb28fb721cc3ed5003890a0e2c24947d780660252151c7d705451f2643d87c8a00318e47fe47d78fae1f227ffc1131fe93ff636c86db0ab93fee7ee8343097a1d527d7c4871f5d3fe623a8ff789b614aa7fac51d0245201642788049fe71c543aa4ff1866e0df27f7c34f1ecd2ece26785a70de909be7c8826e90ab04345d944c98992116c294426f868a0c24185826f10a93fb62cd85cc9fd71c5c3a24fe98b8215742ff87190e813f9e25e8fe5866a3d9a7e2c4871f891f3643287cc8dab1b54368855c81cb03940124fe38a3a1c6c3a24fe18c6210c27efc3430eaa13f40984fdd86863d8a7dfc71f0e3a15723bac48b0ee93eee0f58eb29f731c841a7875a9f6f121c24f4f8d8aea183a24dc4870935209641388249f07177433a80069a0f0d5c03dc6330eb101e603c800b00f51eb62e087ac906b16542ba88349a0b18e431e855c9a071ac435f855c99ef1c4c1898736999f0d0c661c2e506f532a628e874699271d4c5e7c6270c5a15725d9c33b01f204c242ec4df0b8e1c2a42cc5e30365215e28c86090e8d21560d6855c905b144c7d1480b90e621c2404c5130a5d1fc61e387d390121f1e43987f08f8b21944054347868e03e47b347c38e421b4c19b87548f7313743d447b78b2a1d4a3d7cf8310e11eb636985bb0aba1c7c31387528d731abc35c855c8f37209c3cd47a98a2214ba3c2c825104e21a208bc11702611c3626b85170939145628a839509391686042820d1765162e3d4886b0f0914ee2d0859f097d0f9e390832f8dba1d52149c5630dca16c20b4c1550b421c32001c0dd18fa000c42b40278aea172a003c5750c21000e7df8ced10b2330c1f388591986009c683869701ba31f42b88fbf19da073c0a58bcf065e32a40018c9302aa08040ff81691a0a317403f81a90f6e21743e2882d04c209941488293000e333c29e81c10b161634681817b1a023f34030805f0df21c0425f4003865e32a442c8cc3004e341c34b80dd18fa3efc67681cf02960a7413087c7108a1ebc3dc853b18ba081c68285db0b22000a29dc07f009a3eec0d4432f90b2330c0138d070d2e037463e8fbf19da073c0a581f903ea07ec62e8c931a0a0a74026859104c23edc0b8402781ba31f419780270abe15cc2b6856719ee340c68086831f1a178c20a8610865f0cbc68281fb1f190cbe42c8cc31f7e33b41f381cf01ba31f40a58169192614dc42c8cc31f7e33b414e85db195207e462e804d02e21eac43687c30a7609820b4c1f504021f4c65440279f7e33b442c8cc301ba31f40138169053a0a4c6498ccf03ea08046548d050b1a340437e8fcd0382340a0b4c58b1f7e33b40e788591986037463e814b065e34140fd8201040e32a46498c5d05e6163c026807f1a0206a42bb867d0f6e21743d68169030221542e5432f8a723efc67681cf10b2330c06e8c7d0296164464981f503fe32a462e82f300fe06a43db885d0f8a0982013c027065e340a1f3c2eb19bd0cbe06e8fb918f9009e013832f1a020f9c66f4fdb8c9e18720afc14b02bd1f763d6885d108618721f3cfbf19da216466180dd18fa052c0df8ca903f207d462e8c93009a0a740c283e71f6a057a197cfbf19da073c42c8cc301ba31f40a5868319be0bac0df8ca903f207d462e8c93009a0a740b887ad10ba1f741978258800705c400181a89f7f337c7ed8fbf19513f6e06e8c7d03ee215e42b8cb69fb300ec0124fd7881610c27eac08d09fd3f4e0fb85e303613ec60428fb09fa315f43a2432f86b60cba7e7c4df097d3f3634185750b36172a7e5c1ff0b361aa27e4c6bd1f8f1c543a24fc58a1a127a7e1c5130a612f360448bcc9f8314743a24fbf81ba06fc63e4fbb8a6e05c2197c127065d216606e8c7d10b2340c7dcc1cb19bd1fae40d87ea979b07e40d9485982b23e342f18859010a06ca42ccbcd05ee21640fd8f7a9f6b18943ce4f8d81ba31f465481bf19bd3d861ba81fd04a1329e205841709fd) (ReplayFast.packedGroup 6 0x44ec297913d895e12c47ef513b89e213bc1a1909722730d0c3aa51378c661a2a386c50f0e1944d638985f50e7144ce05581329493292409c89d28847027c2118128a263044c09150cd8a0e0e2c866512f828a263a896c6cf21dd44ae0d781b504261c7c3ad51298bf61ce2893c1b9038e071473c5125837e070475851238996131c2698a04a243141c24b43c987aa0f2425f45978b32165c25f511f941a04e453b50ff8aee43fa88ec1bf038a396a88dc609012944664df8139147d445e52381391399445628390a0892b0e2c24a5113904a147a3c2c6f30f0a147a888d111131a05045075111828a04e453c510f86123e54182510d8716432a885c46d0a61442609e8a80a1df131c86ec6a50a124282386c4730a610e6608990dc81d30e64074870ca0ff171c172885d0e0a12e435f83e521de0f72817d02f0a2211cc304907f10ad441e19680991aad441628c86090831440e35286f2a0c71b4c3aa90630eb11fb6172870480131fb400451018d7a1c1287fc5750e8514f629e87e2a1fb178c3da50878d0a14aa211d087084543ee8788742a1f302140d950f78c6a43d62338434a1e7015482c50f18d061c12649d04f192543be01c8776a1db438c28e87150e8e15f408983371ef60c2c7f985dd02ae12d47fe90eb870e13fa874c33721cf18cc7bd50e5868219043ac5027a1c61c5428e87470afa3fcc8138756a1c71c547e050e18bba157286fc3410ea9205e40b87eb071d18ee36e863b21a943763908308a1b7080432150d985aa16a437b41ad835a0c2a86bc51b09fd435619e8fbf0ea9434e3f687a6a1a318ec31b855c873f15fc1cf50cf813641e2866c49320e21012865c50707fe41c424950c9807e1272863c7210eb543161d48430a18720a43f983c0a09f181482744e987d613a2860c6d10d3942fe28e869f0e8942f601f839ca177160c1d050298a02130c227838b2051029e09b80a18142029c012426180b609827bac4671ee940fe369903ea1731c5485bc6d30ea542d62c38776a16713ac09150b19f0e42be28d8122a15b201441150ab807e1dda854c4b509fd429e1d4847ca14b177430850a387161f1a847c4b908710e961d2908e8fe30e2c28387f1092942867ec8496a13f040c379509d81d6127284dc03f073d203e4078732a133020404a5097897a04c283dc46b20f5425607c8f9e89cb100c2728732a1270a0c09150918dba0d543ad508f80ca0f8a842c1130e364212846c05100e5422e1a790898e421d52837c1130e4241ba843c8050f3142163a3874509fe15f42f08610a107104404a508189721c2a83fc4f9083200fc1d0507d9ebe0252314c3f10c5210c23e9c30309fd152e2bb8f6d078f152c3654269878e1f4c24940f581ea09a22f3c033012a0054039442d8bce10b41fa507b875210ca83cc3a7083d41de01c839c90a70fbc27f40fb81f6214a83ac4dd0a553e167c28492a0e70ff4838c7fb101941be3a9842709fd40a624a85b9103e147a428c4d50f51201e4038850a03f03ac3654fe981e60092134c26901ad3f6e2c1839e8deb042437a4fd38a2214c27d2c3ed08613e5e26e8f8b8a2614b27b7c5010ebe1a9428f8f85092d2b2625083bb051d21ee38a875690e715e41cf43c187821bba436c82910da21cc1c4869f094112963af86a51ec90f0625283c090e7169c3b486f690db1fcc41485a70ed20f0425286f490d71c543a946b38d661d4a433c057097d21962be857f0e06218e25c83dc90a703d4012484f8b763fa2084c4d102110c1e0ab8306908f131481448458b1a3f6a41fc03d1f1520ee0ac8f96907311ac80f46a782ae1a9a417c1571fa50b461688ac8904f061c7d24779831e219a294c1570ef109860aa8f6e82a30544130426582a2099212fc15104bd05b60a6816c82e305340b8416b829a05aa0d4c14f03510e3e1c0838e87230e041c8438d87020e321c9c3810725107e290841e892f121424b4493890a124a28fc51f0a5104a62918128884b148421244238a42108a210c52108411fde41387f6902b21b440a47e590da1f923cfc86d0f3d20ae436883a8ff7213c3fd47b3909e1eca414c86510c51a664398698902321cc40847f990e61fe2274c87b09d11f6643d87d88fbf1f7c423481b8fbe20e23f6c7df0fd91e1e40d87868fab21143ea478f908a1e3a29ec86b0a792066435883e8d33214c34c453d905214f240bc82f0a792056415853c89d3205c2744811903213a2254c81509511df640884a880131df4004506d8b1e05be0a6816e8993147c2644f658d9e3d9280ec71520391c36243870c8ef700bc3bd4bcd82ae2f32354c1550d5116860ab85a09f3716747cd4f9582ae3e527b9c1571ee50e6e1c1839a87430e0c1d0469d89161a7206bc48d01ad05ee0aa817a82fb05540be41af82ae06ba0bcc15502f105de0aa817682eb05540ba44a1890e128224ec48709390fd61c383f4873b0e0c1ce439f87060e7a0dbc157036d06c60ab81b0836b055c0da41b382ae06ca63ec0dd18f909c60ac8270a0d71c5480c5011867a40423bac6d90ee9216e0ab885a9f9705547e54fab82ae3eaa7bcc4db1ef140a62299028a0d3144c833c4db0a5d41962898ff8a0c71c7c38e862d0f5a340c3825061821a03e41a88136893f136428b848701d6127a82fc38b0785127e360849e9f9314747e4505d8b8e))) (q (q (ReplayFast.packedGroup 6 0x16740bc51a1882245128cfc0e302452e3e22b844108a62e3a8cec653233316342d95197809a07bc8c8519380aa009234cc6990ef946462c8816ca31728740a08aa8a31302040575187809a163c0b6518381123dca8bec44b08c22b12383c70b0e0e16ec681517b95522a9c21f8aa4a2f305b48b1c5b3222f206c3d850df80a202ba866d0c3144a05144bb50c3828204e44cf50278b3a1aa27f9c089041606ca7b4c5e31799397610981b28843186c2248420856b12f43a987550b3a085c15a817c9c93437c8b54b9197222e242218ba0970b1154224845b17092e4621f844f1721389e2ee860c9c4712042184e1187a615e401c83a09c1713148664df18aea15f43814ca9899e169c861411d8e2a04746544deb83f606ca08ec51d02393486138828c823b348481385530a8a1c543ab811d1c21372633c861091c323843b488d89b8b08a46e98d99031631fa114c2290302065c64a422999a2060c713411d8e2a348481383871fe612d427f85450eae08a48c38301023908a638a874523121c5442b8d21204e3fcc3a28013003608a436d84af20d64044208852b06f605ec13b83051ff6460403881151b8a246c39f8dc29b8b23646d1c1451105348638a8d210022007c04a851d082a1d1a690cff30db61c543ab906b1be2054c008801f02b208a47f986db0db212e425787150eae41ac6d180951ff6147442b8747082214ac1ee837d0ba6094c1038deb1b9237140938d209bd7237c8cc91909b9300440aa8159003201c448d4da382ae05640a98dc91dc2363e0df8e5c998b15fc2c18742991332240ca8189034231ba644ccc5033606146444cc5a2fa31ca645cb3f1cee378c0dc8eae967f2cfc0dd81c51b592cfe6de81bf1ca92c262f490f8953b146430587469237246c0cd81851915246e7118183198923f614788e581a609c2465c10100dd232609385d28e7f37141768da284b716043a142299fe61b6c808822902aa05ec00d9026845308a438a875704b63a042ee916306f908a683587150eae3fcc36d8e81232a17748c98a9d11fa096c36c84b9095e0c1411486330c821cfc464891b123e2d444908ffd1ed216ac362857f11ca2cfa464ca9d11962324813491b8c8218cc2ee86db0db212e425787150b5a16a459e891d12363ff47b486c50afe23963a283dd0a2211f239fce351b3206fc70a422984b60c1483587150eae3fcc36d8e81232a17748c98a9d11fa12bc39f88cb124223941148b090cf2382c70c81bf1b1d2c262a285dd0c22190c48e8519222e16a458489188e7f438c12d830520d61c543ab8ff30db63a048ca85dd153a23f425786c50e7e3ff4464891f1bd63846308867906f937ae42b86431236445c2d4891716131da47244a9d8e2a1d5c74085dd11fa3fcc36d901105d22c248cb918702f62a72584c5450a8e409a54ed18b1c220bac70748fd8e2a32a47f986db0e2a1d5c83591951fe61c543ab85dd232637ac14e816504b612bc835901106fa19e48b183050f5223f48c28b0922f6460c548ce97037e380247ec29d11fa0bcc1758e7f1b4e061454f8a9d0ed22a6a47ec8fd15213aee0c281891b6d23f647e88ff1612413c2d48b069bd73fcc36d87150eae41ac6f58e810bba45e48c991951e063aec0e28deca32b19d401351799bd63a0438a87570bba096c7f986db20d619e48b1919522f246728cad0ff0b0246528ced181053646567418ded037e3c0a8c3c1570bd2461c0da4e818e2a32a26f8d1810cfa0df26f5c7151952096c38a875706fa17748b183050cf23fcc2578e81232a19048c98ddd1be236a4178919d0cce37ac20887a908f9467648e891b204d466e4b385a71281458e0fd916322fd3a060c287150eae0df433c8ff3097a12bc8ca8641040e1ea409a8e811e03447c4d0813d144d3a067408f0b0cce466c7804e81837e3a243338e812337104423e51998b4e174c55b813d132d465e00c801b1ff9465638a875706fa394633c82529b7339446dc81bf1d51464e2c091790535464646d88dd1ed1463e8c791911bde07246ee5191838a071c782518f9b723af40e58ea8a31b160414d518b85e20bcc717518985020dea8c3c0211ff946168c282f305d639da8c2cf0305e23a0a88bc4650a55045688b81450229460e7938e351e060a748bd5181a1fe172a08ec7150eae0c24182811d0bd206cc0fd8ff0a2f745ec5824907920a1da4483517f83f617a40d8517d831e363a8bdc769160d45e600880131ff909862ce8260a2ef143426a852ea2eb115c23089f48d671acc3a351738eae1d6436d8fbea2e3140c28f516f8152028c012516d8d2610ac345516b8a9a154c32151698a82190a8b3c5170935459628b9130a2c70c14184811d0365458627784f10615145623f851508f90fce1f980248a2b135c28a515f89ae0f928aec5490b9143261a1837c9aeb00ec8644805993e04046ba46b38e2a413c35944a9883e20142544f8f81e604d409980f71f1d456e7fe8758a2b3145c7b180f3021a12c407b8133093a020401f8024a2af020405851559f7e40063aa90010ead42be08690aea2a70cd41be515189f210628a7c1190265453625884bb07c504560a0897c81e704540798130a2971bcc15c873aa29314748a3c10d02453da62ee8f689fcf1c847f38754a28b10ac23e514387d610828a0c4f90ead3fa607b8fe8a27f) (ReplayFast.packedGroup 6 0x201e0a0911e8fc30ae4251437386e61f84271461b8c3648244038670a413186c8a14ee7801600340564ee382ae02140124e579b7e444c72b4edf9dde39ac1788ede9c0b3a6c79581bf1c0934d652c813913c5349e6a68d27037e34d272fce5f1d0a3b9c1788f049cbf3b8c73c82eb1cbd3b8e17982ed1dc5481e73586e91d3548161c28489097d3d0e4e2813914853bfe0138575238d3afe10081fd0eb53ae62a085490b9d36161c585ad1e850dae0ac815505750d961b5836506be35f67558eb5092235ea1b5cd8506d63afc6be84911d7136166c28eff09223c22901c051006601d237bc7150c661d4a378c13f029229d2242c4850a0e2042251c6f109461bda3f8c4510b4e1fc2407c4c7101d22ae14782870d3609c2052c0a51f0122a645488ab004948060d58094a3ff0d2c7b340ed81da3fd28fec517022647ee0758122a3eb136c234852ca3e7142c1c5842ca32b144c8ca51a7827e263a8cac4d501d63eda24ac5070929034607b80d10049459e2d485a7132d44d609f8149131144ae1c4849aa24b142c89a50d9811244aa5c8c4d321b11fc626287f090cb15d44324b85970a2e427f3c34f1fcd444e0dc91248a0314048fa51058b2a465215ac05f056937ae2f48dea9f63055c7d8509d89aa47ca1f9c437086a0ebc1f944c98992116c411884d0ce53f6636d86d91f7e2f3c3ab442d8d4a3f64249408b89fe022c216503b851e0a1c34d86caa05f0e0c7efc51721393e2e35e874292a33a3476581bb1e3125364a689510bf225c27a4c5a91ea536668898878929f13648b3494d8bf617dc4a6493b8b92209c7a9450d91c20e0c2ab8545105a3d24470903b0a2624ec833850c927720b4882450d905a15142a685c90042049400d893b015e14346cc902f129e026c49e85a70bee3d4a4a7c5f71ad124ee286882d1b3223842a685451f16172481c8fdf12a2253c817893a9fbf23847ef903b8272229281cc383070e40ea49dc75d0a2640e449d919b8b4e3d6281cc383070e40e24a7c383070e40ec4a74fdf905a3f7c882c13911413f7e8178fde9f17136c2348f8aa05f0e0c24d86a50272225a7efc50d0eba17d46cc8f5c8a1b04e444f449b89aa143424d4f499b3a1b2a7a3c3831b3b1354286909c91bb16b446e4c95840a0dea641cc951906063c0cd8d9c9b3315142a988e10c1d203e352880e9ab73d1c764864d1e91238628e8e47002614c401088e1024613f4841874691c3391c4708fc90a8a153428e90670b9214c43d484af0706008400d812501d61c543a2828306f604e444f8d0d112e22441a08d99015a2214232809911260e2c6ad4e47828204e444d48e1802600842a281411c8e03ac88d874305060dfc04a902f11c139261bf86850a61391e28e80130042048c27e911b0e8d387627e87469bfb1c543a34d998e2a39243a94d0d9142169c4484c959a1a391c0c18dfc904f466c4b241f3991207cc4138d9903263252470c51d1136004c24480210036093446c8071012a241c479830700ce23842338919034e2554058809d18a536f627e8fc09a570bf427f4d2988a6382a49cc71b0e8d241e28e83870912044c38d84fe91c30e0c1c391048f9b1c541c384890a3a043427f47bf870e0e147f041f3991232e46de81831c39025e2ae809703e61d8c3b787bf0f9a3f2449a47cd8aba3f2408e8343028223023dfc97512721b4c3df84b1114a04f47ef88c28f7f0b94369848900460e1400d84bf0f320b941bd833d01f91e661a1837a893b145c24e4797a3de0c320f9c55d012e259c0f9892d0eca3f244b541f38aba07cc04b896705ca008c1bd87c3067a09c20f9c55d012e259c3e1855d012e259c66183410aba2464010801b11e606dc46c91a7067a0d0c48288bd015a059c04c8d2d1a520bc46954097870e0e14010801b0ed61da43ae892d12d604741a18341117a23cc3cb809703e6186c4aa80ad08711e5e3b4876b125a1d744b5811d068223cc1a188bd0c3202640f9c7690ed624b43ae896b023a0cdc48c8343117a042c3229011120e03c41a088f3063204a43cc87bf03e60dfc3b4875d12d61dac496811d068622f43229011120e03c419b891902160c6409487970f9a1b3c1a088f30dbe0b04152816711c107ce11381f302ce236204bc387070a025c04f843912a947e609c88bca3ef02140da4e279c4e18342ef8752a3eb130c28f480f8a12203c24b427b84f60c128f9c50d093947c61a690888e7716542f2855c8e6b090c8f844e38e6a138c39d51f18bee19c27b7c4cb1edd397604485e91cb947be04288590666216a8f6c00b23d7005404a478b807e15fc3c551e988a62d6a8f3c62f0c5615728f2c315022923e647c88fb0ab9478e0d781b1001a4752539c09d14e547860428858a3bf05640ab830c8ef305343bc4fb59f6a057a8eec05500e1476e2a481b2a3b309fc09151d7807a46328eac5410535474e04281aea3a30aac8e7c59b02ed099634b8264a39b15ec8e5c0370535472640c8830a38f152430851c58d0609628e1c0550b3a05ea8e0c3d900e946fe19c8376a37b166c0bd51bb80aa014411051b994a20e2c52551b78b3601540bd51b58b3a05da8d9c05b02e946c6140837e95c7026c5714f71883a3dc28d7c05502f146b602a8174a357166c0bc503785ca40da8d4cfb5232d469e0bc801b0ab946960259190a347)) (q (ReplayFast.packedGroup 6 0x3a68bb851722620d6c092809f0bea0fdc285842d01d230f416086df21862bd42d4869f1eaa3ecc2e84c3d8e4e184a5dbc6dd0eb12bd6092811521861c4c2d487e10e652b267d5808514eb13fc45dc71f03690dde1bb9243137d21f62be857f094120762a185510c1903a61ad8125013e17d4216872707ee03a21bbc2cd05aa2a6a074c5171f6e1adc36481230222043c27e9165024a184c04a800b0022004c01e8d7501d20a1c25784b1090209c419e83770eb60af475f90d1015a297c6b081271e711ffe6c1810119a51f2e2d490c28d670c544e6442d86b6049432281a50a2614c429784af024613f421685130246044427e852f095e14c489883f7012a00f43aa875306820dd47b986770bf63cb472b81bb1d3910b61bf867f0ea5069621681a5013e1acc3e58145131e1474265850308ae147c40e87ff10f9204634f91208f9f0dd477a47cb81b205140759223130d1e562f181b08d6703644c484d30f2a1b3c16687cb14f622f445d90e30d661a7c88a8a748f970b3436780d921de03ac53a4795947e1e548088a7a8f2b28fc1a480d9148e1c4c07584a714e9027e0a08af5013d129e2fd880e813f050404f4425810a025204fc523085a1f2c4df8349067a1b7480889cd00f61d643aa8a11021626bc30c86310e1e142c19589fd187a0fac04f88110f2a200409484a708491f2e21687cb069244623e5c7cb22320b7c81a47cba2320b7c5db8f84834b10b45648f4f1aae26240d287cb1ffe29ea3e5c989034a044c16683f7066e48e464983990c6618c425a8a3514de02cc917809d0a2e351453a82770d4a35aa0d2c8bd117606944348a7a8f6741443a941a5948e142c9208a25034a28d41a09028834b019c07782cd09a61b3c0b38233054a1f2c3e787c90b721ecc42f81a51eca427c2d6869f220e29d2920c319064e40a451a51079f6629726abcf4f15922bd6216924115ea0cdc6ab923895eb2bd48768337248e48e257ac2cd02260fdc19b923919260e643198631096a02cc9178517220e2bd457786a5013635ac13b8d44a49315f43654d578c6618c44d780b3065a3e246ab52478c6618c457d80b3220d49069208139113622644348a10a48b39fc72d81c51b69490609c89cd0652042c92052438596267a920c7130a160c548948f0b10de0d043ec82f5135d450e1d784388d67147435990e29e9f2b242168f4f147e450c1988267201e44c28a1c98905be450a904c51709fd450e7c282d514493d3e5649143137e10b41fb920905be0cf436e92310eb219e433f917f0c623d3c22089fc976f0b0416a8bb6a06b3e1416a9034a47f17c4705523d8d4a382a8a1cac9085a446416f83f724123e1416a90c2a06b40445684f85867a1b7491887591dea45fc33c8f3d9cde070c77e4bb7867a1b74918875900f62a245508679065617ec79e4ac99f0a10b48a18141099605144c08503089e147c40e87ff176e1b3c4c08821105240d41fb8ac9207a25da564c69f0d4a261c28b8ac8a06b0b0481a523b8a2e12828a1c42d02820514265850308ae147c40e87ff24762ede4c7851d10fb21f443f9143176d48ee91d9213103d48ee34f86a51f66261a91cc3371ef5450e30c86330c6225e44c28f89228548de89489caa06b40d44bb5235834e39fa919c3ab0b451ace38a86b2a4630cf41bc51298e2644a2917c3370e423dec90b84ff0c4e18c41fa40f5821e03d2916c4ef066e1d5c8b0922b8c662c22914c33706f53e169138f84a40f481c749522785be489284fc6a5213e4032912c33d06f544a618a9128a4130b7c1989208a4331a94909520984ce0c1414391f3810a428601e80949e9f3c7c74881c31e9d40a6126837c9f0b05040a2897a99270cdc8444bb78e2a414c3a94b278bf6100a434c51d21c61c543a586b519261d1a24bc33706f110b6403842d16f205144ef442d90aa10b424b8a0d16422e5426982cd10d2036442a8b210d9e03ac90c8bb7177e141c90490a090d3215459086cf021a45245df91f3176e145c091449790d2125c5934869892e0434091851710d1125e7c280d92052125a7c2c4cb0a06452424b8f850d4a133224bc14513d110b624b8a0d085a2edc075896312ca0d0c8ac442d90aa2c8436782cd09a6141c21680d9243242849048bbea43f42647cf442d90aa2c8436782cd0a0e134c4b18965021a0fdc8a48123177e13bc2168389021a0d0c7ee80f3026612c425d84bd01ee02043ad8025228a488224bd21f164e487c24b869f1f6621a290fc4970d4a1a7c87184cc81a304340688f62899b051450a449790aa125c266921e81a304cc04080d0a43f04340918b2781d621a60a28a06899b145c50384cd163d125e265850310d2452406c84970b72207c908486990aa487c50a8b27099b3d9443488250999488e22b8f6ea43f132c90f9210a44300cc1ef521f903e115c90950a787c6429c1f0521d828229521f3c3e70f160f82906c4af21113cfe1c58f3e890b015403a43f9901616e428584c70d4a124c1fc84849f0b113c1c58f850a3d201e403920ca43710d421c83a90901486606c80eb21de2eda90bc7210f020c2a271c5fb09c548560348ab89f6f48547db43f987f21cca90ac4d71591484e40587f90a1617ec272521188ae45c2907c153050d48364c5814514ed482e1a0811c87cf135c1f342f5834e0bd2904c69f21c5) (ReplayFast.packedGroup 6 0xfe44ef85f508b22f744ea44a98bea116412187f9109219ca1fcd0650272278c1fc89c51aea12a25eecbdd247a276a5eec3f71529148e22983eb219d12a609c89d508a6133c1fc89c50a26148c09289a70132442c1a489d9016626dc1f583a717ba1b3c07884a88ff31fe42fd92132432100434f912b13b50fe683281390a262754229910b13b20fac04d83a7083e20041fc917713b53d668fe89c49e9f12d43a94d75869a439a271c31709c513963fc880b09c9186e22c823b0c352a56075851309aa35d454a4f458afe15d41ee4f398dba0d4c03d440388b217e42014edf8dba1d4a6c2c1b91bd11e063c083068de71b3c16386f28f67027c09c87b29ac315d42e447b3824a44d44ee474b8a1644a2123c51d0e8e413c3a5423984722bdc1238a88847308c411c8acc8d9303ac36447378d4a1cda37bc71520a61bda3a5c7150a3a1d2c3d98fc08d931b247d7453b8a7605ea636c5450a9a172a5c9c5450a9a1722425c42521320892377c5470a9e172a337c00b0129129e04082348947480c23580ae87f3148c085871307f108d602880ac81d30d0403d409f87ee1b7c07484a7013e144c11a864502722e4c3d484af0982136c29881a50876404487187150d3e1d1c3a985f10c32459c2e8866f109620a425186ef0f961b3c1cd89b8987b01ac4ce4b9381d2129c04f8139046a191428983f70dbe282c83389ed217a17441cd4b91808a42d21cdc5a7204908d628983f70dbe04e41cd87a9095e136c0d28b91140e08d44f44b918a62280e38a87470cee1d4a423c38b13950e6e2898a1514164194885853113da280c21d83eb01360e9c20f88030fe6211c4d24235934217446c241a5998a0e6a04fc0e906b6049404f81a50272284408e8375046a482c4d74235933e16a432286df046a1c5476a8b498d8646024dec1130a3a3ffc13a89bc963f15042a485ca854717e433941a5894e04e41bf81a50a3a448c8769011023a1c544e690bf0e8e26fc18c882f01e20ddc3678ef51cde1bcc17882a2960f0f642e848fd91fa0a2257ac081015921f628b84a11f6621f484d4ac7a3f2226a0d2c0e90349129e8bb84a6953305d40bb805f0a752a5e09c89a4952b13547e28fdb213927ee08f84fe8b07160c84d49bd8e360c3418491ef0e8d203e32080a48fff071470344e18bc606d2253c0e9034a101636390e2880310042708404885b31b43ff41a582722842074c0e9094e10b40d2880e90e70cdc906852e8f9726f416a82cd1531069628986a5034a17d432286df0f96419c2e88af5103b04e44ce480f894e10b46b047f7879e21ca253c0e9085a129c3fb8513034a191436f90670ba240a47ac47f78a2606942fa86450e4e0fdc36f881d20ae0a0c833837b1dfa3d548b3833d0b4e16a41668a948deb131c80644a78a1603a406c81a5085a17d437a87130fee129c19b827507311fde8918b49139a2a84806900917211bd64078733140a2b1c43a88291721129e253842d224603a40d285f501b2142c3fb8efb06ee1bd41a4900d101e16e43898861139a2e4455047f781d21f2e0d2864507ee30f2387c1130e420c2a37aca0505aa2b1a253c42d01d206942fa86450e4e0fdc36f881d20ae3edc13e82830dea0cf419b834106ee129c0d88ede8deb03a40d285f50dbe0fdc393842d0c8a207482b828304fa3edc1cc84a723ee397a253c9cd154216a416a8ef6885b03ac0744429885213fa1e2c5750b92152430641a581b21c9c1ad81250dbe069428980eb085a0b041e28f39094e1a943fa82df140e2c7c367853120ce10ec37a8b92894f10b4075835b024a069425383c50a260fdc36f827f20ce38242e890bd1eb23d1403c8d1703360ef455c46f58b5a01b437a43c586b604940d285130a5e12bc83280eb2216142c649870f0d4a04e491b89fb13ca267443c87f707891c3e1ad8125034a419403c84a707ee345c07380b7213235aa216c0eb094e036439383f7085a184c1bd833d066e1c3c3e586a5140e17ec1668efc8f970fdc39386130f9510b6253835b024a0694289853106fe1a14343842d0f961ba479387311ea91f2e2fd8f5c894f0d6c09281a501b21c9c1fb86df01d60a0c1bd833d066e129c40e842d0e1e0b344e787130f951c3e7a78713160d129e1bd833d0a2614bc26084af0a6210ec1bf90670a16442c33f86850ea610b43878a97094e26f64ce82cb13792a5e16682d5152a2a6454b806921453d3e2538b1e8f97129c503442d8bf63bf2074c3f7085a1f2c07485f50a261c9c36f861320ce174481a4ebf80a201c2074c7cb0a2644c421686df01d2048c27e82df0a6214bc83384af0ba21d543a9837502221c9c1fb861321423d3a074c0e90f96144c091811107ee428414740e98f96144c89880e9085a1c9c1fb86df103a048c27e81111d7e0b7c14090571f0a17d481ad0671eaa40a609c91669f6f15042a886ca9f0b144c298852f20ce12bc3a98f4f1ee70dd43aa4f4f87ee0df41a08f73236a11ec03c842b03e62a2c04c85fb1a4d3ce626384d3140d3afe3e580e90532144c36f87270246043c898903b050e150c91282709b073bdc6ea819b19a531b6081810518d91f2e1ad8125013e17d4074842d0e4e0fdc3e58d610c263d726b0c6a5027228126abd16122611f2e39386df103a415c3e58f549a8b160c855481d903a492257ac5a91ea9)))) (q (q (q (ReplayFast.packedGroup 6 0x3eac2f18fd5036910061c58400a543006400f80b0861f05640ab830e89cb141c2fa8bdd0d4a13944304bab96fe08ec5744a3b846e2bf2516c23f047a090c55543218a162c9a18fc31f064228ec18e8a2c86430c6c1908a2e9673043445888af1f0d1e165ba838b16bd0c8e3c28a29175616ac5c5431f863e0c8a56fc53f16712b6e0aa8157044110a656f8a3106522b6a095c12b08511e0608982ff0f013f3e2e685cb0dae3f3a889d2a1224e444c72752a19b6e37940de8da6a53f3bd46f481811c794a6e94d8a34a53b19f4944529b827226ba949c9af06864a4a94cc00f04e10cee19a833b04e14a5e94b86ed0dce3c9294bcf310dd23c9a94ac1970316364a5a4c71516914a4e09c8a3484d30e2c1344035806a3afa045c7150a3a04343d484ab095e12c43a9808b1f3d4a36289928c854b07441524423874e108a948c4af0a5d4a3e1a1810d22764a3609180d181ce03428b8c7af22e14a2e827867910d50bd6389831505e9214e429855ca5131eb438e90b6a50b1c6c0899284a50f04346535285994e24e2941cf2d1bd24a060e08e7ea4ff181c2ae527d8d7e15d438248178702205a93dc1b3066606d2149c65b052549e63698758987b082c2cd86a88d5b15bc3564ab5987a019c55a4c3d987a27923b8c57907411ab624883a30ee21ab21e4c68707921742157c4b1055e017e0b4817b00be12fa93bc683004d49d6496896b0ec2259a939d27324ea2be43b08ae4a4eb1d9c3af8ae8a4e72c0457d876d15d546a68d4815ea4e32d6c2238b6c8e6b1d7c39a526f802a003403842ad855a1be41a082e6a4db0ac48db526b87b601e2934c70107aa17422b8c571005a057a933c56702bd49960c0815ea4c313f409b4a2993464984567814302722ab489f8a28a4c70cfc8995261828a268a92fc343023949760289156a4b7033c06d50a7a4a6429c2405135a26a25fc0a089dca4b333a41de8f14a4af00840098094a4ab007c0088094a4a7137c26e8480a4a300c43f285f9071d0fc61f88438a49f09141248ae6a49b005c00e80b09eb7194c32f8f5aa487490c592524ba4961da43af8ad4a4972b4c3b18ad6a48f02240db52438ebe1d745904b518ec62d42920c089035d04a608580f1065204a291ec5610b1e0efc32e85b2a46f15943bc922f871e48963f287aaa44715cc7e244038e42100a90bc10d23f7145c8fd50fb8d7a43ea3cbc1130f2d483e08690a2a41b0b7c1bd43af886210d41d780aca3f301340ed816ca3bf043409951d58e2a14443a245eb8bd606c249cc51d12712cf636782cb1679459636e875aa2871c843a9512b877a0e3a84fd09f16b6117c5bc51298bda06ca887c1130122443a891caeb0ec62b9a2e2c5c50b7e3efa890c019003e02b239cc5050ec61ce2432c4df10c91256262849490db133c436507f89be41fa842c51d210909a62628268a1ab1b7486a47c7887a1f1a88ac6d301d1423e8478758a20f01e40015081895a4202578c09b01322bc2863c34d218d440e31990b6956b01a455a50f780d22aea87ac6bd1fc543ae5c1876316fd439e7bf82072051433e1f69142a197006c0108385015a10ca1a2c5790d1909be172837882e70d140b9826e848f1c5428e82470e8e007c008911aa157170c85550bf86562c0a85ac72102260c2c3c08b09096a431a855c5bd0ab9428e24490eaa143112c5ab509f88ba11845ae4f2b9e5639f40de8eb4a0af16146f0505382b2483a828c3ed086926d616989b48e731c4c2fb8738a07b0fb487a4f3d9e7a3bd281dc3ed21ed3f5e2088fd682e705cc11150358fca20ca151c243054540ae05c8d4081eb038c07a502987da118c86250258dba0cf43ac4fe187da119c7f04d019a0237d40c18e42a02b169c26447758eea2f3a806c5a920553f6638a885690233f643aa428782b2054c143828901b22042804c11323bd35863c0808d03651b0e014856d02bd0c963618d611eda1d02115c241045626c2191c32306493f6e3ef87b0908f211c4e44fc58f3e057a7d9c187234903960728fb29f0b05640ab830487870e9c21e83c29eb30d347bd4b4580b605ea59ec0f1065a405259cc5490c1d1126224845b08862d12224cb3908922cf267dc5550c1d1ce618a873899ef01440124bdd898e440a56cc6a5078126b626386a5207921de0f581a890a300f404291d50365212604d8af290031a9467b4325864a2b623fcc51322611ece02d80ac8deb142437a47898a1233da3c2c785171216b456047858b52169c55847358a0a132c3c243c188a2141c1c585a70781100e20184fe8ce719cc318863315dd19ce5d7864115ed12a61228acc8783133c1e040cb8d9e452a04fc09f01961eca1cdc0990735032e09f80ca8737026c4d640cb8272144c065906713a9032e09c867301961c54445888d0a26091c4ed83b10e2a0fdc36f89df0e8a1d1c0d2857d09520e6a339c851019512a636185c88783124c40685b919f621841e040cb827e032a201c721242e0c2c1fac5ed07e90ffe22083fe87f30e246ce43a58a26442a065c1390a26278c1fc89df0ce6100c4ed86a5098e136c22c82430ff212a440087891092169439a861917ba47d44ec809b2196107c06583890749100e339813913c60fe44ef84590a1604e43fc88490e6a18645ee84030ff621dc3a58f5897bb0fa41f589d908d24312339c13913c6) (ReplayFast.packedGroup 6 0x230600d80fd00ee00840578013003601cc5c988c1114221fc44f809b0ed634346b348c18276230445f80690ed6169c68848cf836e233c48180210036202425784b11a0e23b24acc1391181254e0a481b6919f06dc0a488ce926b39fc75b81bd1e59244e075923a919f06dc0a1889a916301c41ef41b7836e254c49641b7919e223403380fd126a0b5400d801300e222c42a68545036e401c49885cb05ce16a466848b1916204e444648d989ae40ba24dd09d050a126a441c145125906de44680130042006c0db81391162202425784b11a0e02c409741b782722ce207ec91311b2254c03b88d9089620b417483830026154c010854d003603f403989591122220c03588d5036e02c40bc8885013a08cc62e8c5318a2315423f81e50d0e31824acc14511b103f636984df240a03f4172895881fb008c00d90250eb20d0c07e49598da6137c902895b0aa61534321895786820dea46cc6d3105a244c17480130aa6155c011855b070a15342a2801b125a226c5638343227249e427e895704e2256426f8e1d12b6259404b8071120a153400d88d902f6019c64e8cf5053a33224adc4df0706004c1c285c7257e0f8a4acc82d0da6244c4968077158e0d0c93c913909fa255c482889b0026008400d80731282111c03488d5016223cc04e832718b5235688a88d492af008400d82e301f20af409b8219016125560a2814110fd254e0a2888c927b05144524929828224b2481c13f1205244e0a48143105a226a481c14310fd23b60588f9e91c3019c67448d588fe000a45bc383070e146c20c48958da6341a03bc8ed00ee20b44ac407791da238444a807712520e0c169893d116e254c48987cd12b6401c48186cf1b3a23524a9c8ed12931c842898113214524f644a8077027624a2476c89500ee23b449448e1912a01dc49488e111db051c4aa48e1912a01dc494882d12b21d844ad87cd027622da46ac95317ba1a94430880b0f111b3608c90a280ef01dc470895a80ef4c144ac807712aa1d7c476893d0582326c4a988d501b243bc3668c9291ab326c46a930512b2254c35287270aae151436588ed0226154c2a681230a36252491689570c1a172c2fa8f48993701dc4aa88ed205e2254258813d1fca22da49ed22911db24f445b921711d924f644a8077027a2552476c8e112b64c144ac89530d4a155c2a286cb244e240c0118271112a004c2a6801b11aa05ec0388067198e326c14e8167027233cc476833f116d01de470895b260a25641c18d9d12a61a942ab85450d96144c009854d00362254833893d11aa173c03b85ad00da343a983cf631f3e0cfc8ab48e191c2497c45b530585ca4c143cc88b6a60b20b40a089549c3b13d425f46238bc63fca310c4f11c3914de31085370c45158e0ff86a88747158c1de83a2a607010414d4ad98eba2b62980c4b110114bfe14087028fdf32cc337c0bd18b1107e040866f22ad0f0e1d3838b07d60f0c3f7841e93234bfc4c8806915094bfe033806b1351096e140825b0535058e8118162a5fb3adc0c48e3ca5f731dc0c38d92a5f30b941bf4d81a5f236040828c68a5f3040c0808cca864b1c5419252f7815640ea96fc50725bd416e27f840720f93ebe289887289b313647d744c78156416a065c4c70d4a032a97ac207040a477a58ac80909562c52979c1f924814bc61ec8480a25700ac89545ef8c4e17ba66ac6d309be17143854c5799aa32840f58c56a5df4a5464747d18c660d5c68387d10ead4bb670c8d3703c6393a975d1b5153213d485b52e9832a3652973c21723694b9633a90a4a12f0aac8da47d189fa425a2cfc177236a167c3ac479b8fa21e6c09452e382ee46d436d886aa43f043490f92e18076048a96fc38b0f8d4b7628984111bf94b6e1c5807919f14b6621d8fc2a5af15d433a860ea5ab15941db8651071e40d42d74dc98bba37221d7c3af01654b4e5738af70eda1d9c57e90b915fd4b465478a830ece2a223fbc40d0fed4b3e2bc909aa59b163c0c6804d03c63562965c20123454b2625f82b10a75445e2c79116a58f16342d988310c4a07943bc52c58b1e063c88bc5b3222e02d25e8c03f17a241f2961c8190c3d458e0c79162a58340a404a51638b1e0ef4015856b246e1de42fc9162874700bc1d142ad8cfa0ab295fc05300e10ab61568224a2f306142c7804d22f14af61e98078a5770f440394265819e0992003c683000d488e9118832a5731b9495bc58f1ab14ad62a88614a5670ec40394f5f8c26184428e87191ebd037e248802f019e1a5c06f43738bee0dca848d00509fa42421bcc34106f12c9e1f58b26a5631b4c9448702a55f014482c51418da642223e9c3010fa54436369908aa11f450484744cf899e1a94886528789d612fa590c6410ead2c5628e871501164a1c3a34a4181d63eba4e0c9c11482050c58a4a419642290409c89c0a55b137c3854b21938244fc0a28b20a51b043419a928c87cb137c1f252ab951205144c8512b8aca44aa954c1190e420d3c18545398a7205ba6b2c4ad097612cc2cb83cd0b99357e73b8e3503c6352a6aecd5d1b2e063c6804d5d82b6066c6804d5982da445c2d84c61888e318433f8d591abd31866b28d5d077a31826accc5d077a3562953c5750c194a967978e7f03ca38f23adc35701561d6c27c84fd087212ec09b50eba1d61d7c3b48b80a547)) (q (ReplayFast.packedGroup 6 0xa442468271020e02f4600410789ee12dc09784eb0956081429781070cfa0cdc12b4107982e0b0425a84ab181e1c2c07fc6ed2221011e6038165052e302c01887a30faa06041b3853305b20b5c5ef8105020e03fc01d8bc909ee12dc27584ab008e303c75f8079025e0f6429690cc808f1e943f5879d0c4a0b045e2848320da1b8c023804f009a01cc3be8bd7076216e4492838f050e0e42299c3670d990a5e3d3881b0f4a1e1c0c08487007e14cc6068297181e38443b88bc9076200a4025810500dd14ce01f84870fee10346078d45073a163c60a83b10dd216d214bc4870f16304401f858f0cba16cc2d883b10dd242ec60a4165890e0594243825e800b121c002825f8ae615b4605878b1821001600287ab0f3e121c0b2d2650062302c3c58151922a301a002cc09052e060424380050d561e740a8906d02de303c2999265006200a46058e11179105460c084870002012c9329267179215cc6078e11181500166038c09052e12d416084b702ca0af40c084f709ea122c246830b04e2300c175825f02a2001429c492580661224246808119ed246648a8bf903862f9a48ac1cb037e3042485c4ab09fd241e0c189058b22465c7ed861e920711742308b8891f7121c90448f78036008405648f5898a400a479c45908c22e1a477c38b17750d6636e835885ff0bfc69548eb91d63b4c32d8ed691d719243278ed09093026442448e9a1a242e21c1c8f300460e9401188f3070623ac23288858a1e14c21c1c8f311ea008c1c18013003623ec3dc85110f5223dc8fa84d5064a221447488ef0b4e0e2c039806919f123ee47988f5004623ec48188f70a263d1c8fa88ef15b223a2481c82d11e723cc0a2888491ff1a0c30948ed8cfe4512356c02f0d590abe25e82ae88530c7c21448d9805648da3adc57324a115be285875a81bf15bc06f45ef8e3e17ba469c6691eb50e4e2b98392919f085c84b48ad8bba4b5a1fac3871159023e04783f49187023c89447bf8f7e008a45cd039004521b610586a90a923fca0b9cadb02e5116e22d886c8c7718ec81242a388b20a8a45ac7692029186e04e861a915b432c011439380620e4a3bbc51b0a2e1dda454c05525950e7e01f878b082a457c1cf42198432409a449cddb1ba61b946ec48899ba6063c6c8486190c222246dd81891be922260c2817f1d9121867218e1b032a365a098c4ff096e04c23dbd175141a11644f9475b88822c9a379c21323051b3608182d68a1b296452886a514ad138e2a187b6868f19043ad433586ae44ca03bc50d12d5008e01180771c8d06de04f894a80ef252403b40fd895e21aa03bc02301fa04e44444023836e03f419a888909a601dc48c8023021a144c907834712160b4c38a9005124a3d1c47f8761122a1b3c86e80d902450d1e01180fd00ee0cd489f8918866b008c7f3894900ee008c483896b036e226c36f892d24ea0b4c19a89050d9e0d1c4ae86a517ba218440588a109c6252a1a3c5170e421b3219ac347004501de01188a901fa22d419a914f068e224c010801b0162004c0398525036e1b7c03b854d0a8a22b412681ff0b9e368c379847f08960a6c68048ad8026006c03986df0a9a15140bd85cf1b460a6c0f9489391b2233c19a81b700ee004c4838145114a225c4568893087e3dbc06c9131084a4582456c907114a42bc06c844b1edd22a601180fd10fe234a252c4a51f7121fe84584a5897a3fba011c1b711da03f445680770046004c00d8021117a21fc48388c3094a0d2445444a58a0a1d7c265844b0a3e20844148383094a3d9445c869f122523b607e8949115906de47681b71136050c48141b7905a06da481c1b7105a23b449688ed01fa24643e181b692031b4c8a148ed836e233c0a281490f86223246ec4df07c5234e0a4890a919f03f445ac1451111229e36991f091431c841c384890226435a0dbc0fd1242252445040fd836e03f445388a192ce051445048a7836e03f445081b701fa229c4ac450d8d4a25720dbc1b70a1a1e263869256836f06dc286ce470f1106de3c4850d036d1bce37985a711b91bce37989429167257c3528970913f1474009848911651e26467889f01fa004c244878911861474459cfd90e2a41f23c4c87f028a22f438688b50e4e21fc1c180130aae151400d87891e8e22cc03988b90d960e2c03486a519f9233e44f81b70042006c864824d016223061a191de917f39d472981c51b55229e0db801b117e202244fc1b7113e44fc45348bf89624c1a453c0fd113e3d1c2ab8545117e22e445388c30d961d74352906911662e4c8cd48a7917e03f444f851320ce2e4c28990671166169c298887f1e8e22e41c188a700da4b6c96e88b4913f227c458c8bd028a21fa44fc1b71fba12f41a1875922d64bd41be44438a3a424a0dbc1b712a6050c44d906908850ae615c88008f130e0c00983850036136c23a88b085730ae45ee46f38b52234a221c1b7119e1bcc2218965028e227a221c7890aae156c2a285530a9a025c07e8b9300ee226c4488d0d088611fc7a547898aae156c2a285530a9a025c07e8b930f12051c413478986223c9a379c8cf036e03f44608945128622443b586f30f9a04ec45946f3912225142698f47128e24fc09d86a50f1222cc43a900710521bcc48048c1919e06dc010801b118223b4058835726023d8a476d3011f3d) (ReplayFast.packedGroup 6 0xd5c1a380ab097a04d2715c71f248d37d66fa8fb89c3b34dc7dd8e4e9c231d643ab84bd24c137d61a784bd20253766203840f09fd36fe2c692d4927f0e1c49f4d058c82008c6824daf9f7e42da6d1d0d10165112603589ec88430274210444588922d2c2248b3b089211145a14da189be1c0a6ccc4f9216d365e27792909b0b47c42578f769af305fc6f04b2186822c825dcc5fb0bf22ee26bbc6d321c9359e6f88e269ab3486c23e4d2b89f213ec1844d0f9d7206d24a9c6511d5d20464a98810865f0d544a9832e99fb180493f4ba38af616143844b63a3c2314a533c4390045213e427870493e3299c5d1814513e1299e5338d0f16c5299e67e913f14cd343e0a189f09a1b18cc1ab875699fb04e44f84bdf97be265a67cc2150d5133de0c28c8c811f023c17f4cf582ae0564199830499e7234422e88d699af412463b4cd1830a3892664cce91bd2066c7934c5d9cca078c6a04c5b99ae063c71548bf917e31740df8c5a98bb31746f04cc7996606fc64f4911922e24342278910993735ec0dc8d7898cf12b425785a283bf39ec0ef8d3098c31c5c13846ad8dca1ab262ec8bf037636ea62dce7503723ab2629d24518a6361475b4c53a23a06ec6e04c51870a0e1c21880228887188422187428f83444c3e08c51037607246d74c519b7e070c6d047c1a226449c0e58e5684d709ac3e04c47810a30fe42d88bb0e8d30ae1729100982f021493d48f58a0e23d2423c847138d30563ca85eb0e8d304e31a802323cd30460ed8e0e981f02847c7440188a21002606c51112161ea2081cc0d0202040c6504c0d98ce04146bb46d78996147a15ec6d720360af21e3c53f078d302e36992ac81fb03f43d44c0980d2287a603d06908f5301604f8a2894470504544481d903a288a4d0cacd028a2682560c46108ae2b02601c4611b3130060a08a2a97fb48544d04be797ce2b3c08e924a97cf04749258ad10eba2b3250dc9930272286a5f1c53f0a92456a5efc999071626725eec4f90e9e10e234ec26d0d392f5e89a8bd7028a04e45294bd7828644d2214d20b21da06c218fc31f08522f5c193832d14852f5e85f8a3c85872a4c7d382c2979f39b473786e51cd10b0e16782c313852f2626f86d320b90d4607c8351014d2f168198fc0953f084c028842b016302240584a93952626547d389a295272a7c54982cd15592a7e1628fa7153d2e4e29f91c68d5f1abc34e4ae995d22b9457b876b15f11e463b28afa80b301643c84b898d723f02574cae915ce1db457e4ae98ed21dbc5744b27964e1dac3ae8aea964f2ba43b28b0095b7137c1ef4acba2461d9c3b78afe958f008c8aa864292931d8c4a44abb8e3a1c7c682915a93cb46cc6a9495b864e28d24accce719d21cac6714297852e1742179cf0b05e63b924a9c71d0e3e2f3c8ad42f385e639fa4a4c45522e244924a2c58f0ace35623eac7d5191d250e2fa8b78927f0e1401188f70c6210e23d7c7af0e6524562b085d70b62472430e48d9809a163c0ed8d588fab1f5471a426184c238f23fbc1e303d638e23eac19b1b251df61a580a68e83083c92046e3841649020b5c1dd02d51b361e890768b7316e462345cd97c631242488c3e8b7331243748c2a8b6b2fbc0ca8c308a73062429c42ab8556169610a91b282d716440b54047a06a16ca002c00517ce0a642da8c150b4a00145f38041182a2f2425984b509563eb413f829b181630142bd8c0f0e120f8c37481a3008d16960028be70b4a3ef460745a597be00145f38fad1816124425984ab0b6a16941f18bc918160ef4243810113c916d62da8c05000a2f9c27b84f5096a13ac25585b9050a30548e591cd0a7e160413c8c0f0e12301c3a48c1118060c34374873115ae2d540c6831105d62ff45c18c0900aa46bc19c817a8b732f7c2da8c05000a2f9c24384b50956472c8e68fad0b0a303c6058c150e1212443748acb031a43cc5fe45b5800a2f9c1408c1504fe2f7c8e58fad0b0209cc6058c11180e300c39880de8a73163c8fc45338ace06142c785b2890713dc85943918aea1a042e642dd83ba3eca12fc59504bd0b5e3cf9266852f15e41ef4151876201e2002c2d7052e1a7c0a884f5096a13ac3a98755040a00143a0867904a1001627a84b50eaa1d4c0a8820505ae09440028c0502a20a5c27a84b50eaa1d4c60b869f095619e433e8c11181e1c0c467872b0dca2b5c0c28bfc85b30ef446c42d782a2001460284f5096a3dca14bcc15000a301427b84eb21250a5627584ab210d097e24584890aea4382002c00502a330040e28c06800b00145fe81550916122412f8c130b3a22a45e48029032e0a541ad81510bba15742af85750afa057c6078c150f461ba43ea810505b90a566038367000a2ff412f8c1311522f242ce81550582122c24484b3096a12ac14a85dd0aba15d42be857f181e30543848c0b07c61ba41de8b5e852b00145fe825f182622a45e481971822301c27a84eb182e1d1c3978aae850f19e42ee864284bf18640b2c4f51e9d041e3748a28808f0ef455d4005890e097c0b287a50f0e06042558297181600c40238295180605646038005124a2f240258107020a03140378c0d07620ef46078687122a104430987a90901041e02382951806056400289251792030c60040058302059414b8c0b00622f5c8d48c13000a011c14a8c030916))) (q (q (ReplayFast.packedGroup 6 0xec8468ce922ae016c71e812b19d23c5432286870cfe3ec47938f2f1cfe49642b28fba8257030c75b40e58146191407780e510aa3ce41aa909521223c2c31886f31cfe074c11c8f1f11da04aa11cc239063a2d042208b4284732bb4220867283a72b945b28b6d03a611047d38eb681cb03bc05180e51a0e225425e8fdd11c222544ee8b1316f60b3442f40e581de0394051412b9ede3ada072c0a901ca04ac60a814302fb26fc8d99041133d04ae0548d531f3e477c60a84bb097a04ac096c63117ba1d4a095c143013a27f2072cae501ca3adc13080c3017a39fc6748d53248e1bcc02885491e5e05f40ee8e3c81cb2b945988b13064e3c2c0728b1315ca46cc8208aa881cb354c04e80b716da33a43188fb121e64a92054c10d118244ec091803b2131028e07780a3021a144c091803b101212c409784db212e02ac8468ce9227a030c5dc40a3974e03bc191810d066a028c0728b7881470c8c05180a881cb08e45dc40a381461b4c2408c3924a6412c08683350646305407291df228a49e2072c12d1c4d028e19180a301533c7c3db8c0902862d92051c323200e02a405188e116c902a68ef8f63228a39b2051c323021a0cd460a9007090210ec61c8e270146238409580a901c904ae38a851d025513960a18a0e81cb24ac4968b1316f62df44ee86cf059a134c4a1850b2296139434f80e516e5389e24083a9021a354c0978bdd056a38f40ed81e31d6e3ec473f4c1595ca050c4d74c0988b23c7a5dcc2571d6d2e9e23e8f1f174e2e942208bae974f11f478f845921750c8e92f8c04834b060c71e40ef81de0c8c0d24b1b93aa01ac4ca49b393662604035897695c702644c849b380ce30224d5c9ab01322b8a4d5ca4f013a28c2470c2c310bf0b9c77a41a597ae144c83291771f4642f478a885f034a41da42fd177217a3c5409f81432145128e28e86f6864b032405e80c31e3e354c67480510102128a191c323105a03bc1918325222a1b4c08a90c3135644641948f0b10be21742e384df06ea3c9c97592fc90bf430c03c8ce9027201ac4f3432581de0c8c1928989222a28943e788e0864703bc42f89b3074a202425780e90166354c09c8f89064529be1a0837c93670e942899069101245dc85e84af0a623c5407490a30166354c05e8eb70cfe1d641ba80791dea0414674485f81de1f2442f49ab8c8a409479c86310166026c6a9485f9312217c192d0251e7218c451a8a6f01660c9242fca2500ce33a43e7824d047a3ada3e7ca25147e28d48d69040878b049c785809925250c9604e8d52834b04e43c240ef878a03bc5eb81a5064a04ec077908a864b2f5c19281a48f0b275c04f89e0864b04fc3c289d6834b0c94288917720ce069478a814320ed0c96288917720ce069485943239356027c4d942a585c60dea077c3c5054a03ba130c1d103aa075c13042a58a224044905811d20d220b41928f271e920c8c2e9809f145206240c687cf1d6d03be1e282a51f92438c34f851d1bfa0474808920b10be27cc5d38aed163603bc3ca8e7e90bf147404f8c148f932ee404f9110854b14746fe920b1c4d03be0778319059a3d943678ef510be0dd43e482a51d6d305660a8e7f217f2d340d38af89c4f28d4523879524690f161e28c058c262ea47964bb9827227ca1e2d069101220b425789f51e5a0f147138bb90b0230125dcc3c51771359e36992531acd42ee23e8b9f089a3c7a859cf152147260c4c3838b13011f8635287e0a1172f5c8bb90a320d242f484550a3a13a1e168bb851320d242f47d18f15013e1e1284ec13913ad425e52f847b1e3d422e83b8f14a10f29342fa8a58980b3c9c03c85d3199230125dcc3231e4d27d68bb9069217a27d478a4a6b9d6e29a60618ce893eb29ac4fa8bb9071617ec5cd49f593ea04e45344a6b8bee41242fc813914d541b677a8de9253e065c4548ce8975341b45df85f91751250e4a18b64a0f3150c2a8860ea0ef46e4526506183f24182836c5f70bf62e9282ec543256941268248a150bf627d2824c5f70bf227e281cd0390bee17e45b55039970217ec5b350278bf6382a551c06900ce2a8a3bec09d0ef9098679782611aa5026e04c809b0ce5406e2ed804b0b22079480ac7dd02d9404e27e8752a00b1ba475750038ed61d845df500193720e2c4dd4cfd8ba23aba11bc237151526d616389b497571a7c91f4a3b99fa106215cc50905710fce51d8baa86b731441f942c386b60b0a400c50910013dc63288f70855f12dc1574fef831e48f27edc74121b11a76391869c8d5f1b443574fc1840e402a272c75d09c90ab693682ac85731d8415c40cb8a12032a016c02d24453eee0c792c68f2f1c6c3cb48018ec220027dcc56722f13dc60f58f709abb01946ae44cf887a133a578c41d03de2412538c357157528de5788a37013a29c2187cfe9061d1df61f5877c9f674a2c34287be9de30e141c38a6695772aec8004d419de239940f58d408efb10f483c44a9849612a2187c11906960c3c3be4fa78cfe3c7a429cf9110a53dde0d89112843b05540ab821c8a430d7430743c3898a10f41e144e98a4213a2383c6d50e0d3dbe122823715113d6e78b8de1030a38ca7a7c3f108f53d2e2328fa494f329e43b38a809e934b8c71e4a3b849628ea1b1cf0b06c63bd2736c4bd0eb1395e1ab8e43868e03cc0118c0e868f) (ReplayFast.packedGroup 6 0x1448ab9029240505b6772877b0d2e14f208dc3d900f1033e08d91d7019d000641888330c4a1f940b68001071d046e08d82af1e3e033c75b80091bd205cc793866b18a6168472e841523c238f46a98f15039e0edc7dc4173819e046c2ee82af001230e42ba85950cea314c4568e5d0816105c42d815705fe1c6c56387451efe10cc7b683850d71046e1578f1f019e29ac0048c51023600dc8c6411b9e5e3adc1fb8c391bd2314c20a8f15006215cc08d8f27032a0edc1c790352339046e20b840b10b60bfc8f0803302363afc111411b8aea055c8f08055236e30f4019885b023605ca157c0a3019d07767d68f14819f077475b8a6b019e0abc152c0371d7d07761cf80cf14d600247968f270ac23adc32f803707ee30e4207840d080e3c540ee8935010a168472e8b090bd238f46a98211036a062429c88d902261eac82d87e50e460c0c152828104fe3cc43bd8d8a854b3c2c71e8ee5053a054c77a82b7252e27042c28c1283bb3cb479385611d6e197c797868b0bae0eac71e8189126a0a943ad81dd050209fc7988a2d09420b943fa41dd810a3cbc75b8e3d03ba3c9c0c48c391dea0d8c6a9822311b2241417f86df252e106c0da82851f6e126c28a43639d6e083c1bf836315550eae01b91dc873f29ac8e680ce855f0abc78f4335842e2b1a051c411001101be92c912b206a19ca004c0a30012164c03742b19f7238f2157c0c11aa5074e34092f080df475c6f482af1e4e159c664806f1e3e33a40e98c3924ae495415883e1007e15fc1cf877720fa0eac2ef90330c290ac61df85250092092447986791e2a3cbc2c685b310661f9422b912a855f01bc78f8ce903a630e434188ff000e14741ae811f1b1604048ba406f9bd2074c2928685055e120423e86130a3a01bc6e4857d1f8d01be674802907620ea461c83350c2614740378f27056215f46628f310e8a3c5427c921b0102025401d8d8b074715c486983a28563184c28e8c390c220d7408690cc80df30e42ba92e5000e3cbc1ae83f1023e3f2c6c58e3d254a040402591a50b1601ba0e9d1d719d23adc1588ce91d6e37a40c980290a4a074c79385670c460ec40af856703261e9c40d80b9233a354c2548f2e8c4737a42b38ce91d6e064c24086771e5e092492c919d1062189405c8c531aa6188c16e8e3c83a715d434081d2801300242c9c03307af49bc04a43cba57e01d41e583d7259108e601991c0819f3cb43798de88093115c4814009814633a411c803d0f2a3ef47938593031e068c14c8fad053638f477a8f311e2a14fc3bf827304fe0e0401585631cfe3b946c58d53029e01fc06783a3009200222c9cce90a4a3cb42c983b11f7a3c9c2b0803d084a025473f80811aa61edc71e92c503c6458c78a87c90cba3c7a3e4c587007a1ddc04a8111107e048a3dbc03d012a005414d853f02f605e40fe8201176d164e1dd8f151f7a3c9c2b0803d084a025473f80810bb2354c2c9879f81763c7a2c9c48108f2191433f859308363cbc418858d03d64b0a3cac239007a109449a475b8a3a24e462342399e5a028c6f482390de7071c75b42b1818e3c7a11ccde919d23cb461c81c11cfe021411c8cc90306065c71e8ef50b3607d48e891d3060e05dc154900e84733cb46f481c11cfe02146f58f2f0ada33a4292823907620ac478f8425007600fc6c58f150de63c9c01686728de7109401f8f15076202146f58f2f0d0e11f420d82530bae073c0fc81f51aa638f448391970eb61eaa158c1c11cfe10ec15880bb1aa50ac60428deb179a07e42f690c5083d08e6796856d0a4a08e478f8425090200ec01f8d8b1e2a00b42c94239810a37ac7978f2d0876192c11c82b11e2a4b3c3448ab8856308e479683fb15610abe6f48ce9187233240c181970d0e38f477a847d09023f2c2cd9269055e0ea425f82b1153208040fe908e8ce7191c8cc45938c8a1a1c33f8f271e5e0ef48cc44a98cee451219ac613210a45fc3ca80a509c10c961db838e84f7165482142498afe426a11cc3bf07723c9c9678f1483a718442f18c5281df33a46f48cc9030615d47f68e3c80bf1be402f40a381de028c11c824904f6074c8eb8c530226144c970920083a73cb475b81d3126909ee13d831d8d0a3f0a13dc5131ff201e46748f2d12720c741928e3d03fa07d41828e7f066a3eb413d8f1509363cc455a8491078b09e46c54335838237a2192c183031e37a47de8f26863b33a418e8e7f038237a47de8fad1e4e4964191cabd0bf62ac218ec1cf0c8a07d40fc81fb1c7a354c79785d7232e24143d5841d0f3e3c7c3438f2722c63c547d686c31bd1092607780a3049208e2152cc39126a098604283068493144c7fc807919d2442c20f80b71aa508e661c8239210a184c796894d049209645168eb6849333d494689f4847330e412990851d6e184c5168f2d22a627d20e9c1c71bd200f4900417d8e421d5c8448427095e14aa077c0a310fe03ba027c593009e05b2077c0a301de05f41928eb682fb35d4127929b03a605f419882a50f9105f694d81d3078a354c09c817c83a7074c198920c83a7289451f87cf02ce33a471e80b713c903be07780a2825712a45bc8249155103be61c9085180903961ab86331c21028e05180ef021a03944048fc30a26419425884d508da048c7b18f9f217a00ec8468ce903a6080c09541d38246)) (q (ReplayFast.packedGroup 6 0x364c063814d0b2218746f18843108224542b48fa910561bac37086e502d6013c2fe829d053e1ca434c4393881e101c206814b222602140ab81c71866338c7888033006215cc1c982dd014601547c3839fa0b6033e39088ba8147033c8d480a28727444c04281c718661034788840f080e0fdc03280a3018e3c841c783b124050e3e2b98031071e40d42994363805a444c2128033064b31dc0e38ce283bb02f469140ef817a3532063c3d9240500b601680ef018e3ac47598ead0c9630648898085044a0774149c51b060d077675885d72226082c0ee8e18844b089475640c781de0a4c0638de0852703bc0e382ae81df030c004802d080e103c7598db71d620a4c69b856d005203bc8d48e1881df00240168407081e030c759829305ba03ba16bc20905fe474a077cc1922260214183820901de0b5a16ec38514cd0b5e183820902ae2aea149ceb10c92175c60c9113010a01941498e1882bf1e840af429383ba0c1a032c6e31fe60d8c08c878c805b0024032802d1b6e3ac47598eaf005215b416b858d0ce60a4c1d883bd064a3ad216bc2d7106500b68898265005a00ac6f28de30ac2109401f8ddf077a4674418862505ba21b4051402da226071c7908567038e109401d803f1b123c441de802d23390d8e10587b2864b160c75542b78a4e2ea2157c0c71e31089605d8d3682e7031c05c8d4880cb002403280c31b6e3ac475980290ada05cc11242659e52071c6f34225a35234da0b9ceb11d66175c3249113084a05cc0eec591039e1f748d24173a3a61294773416d82ae3e4445d40a38146364a032c0650186057605b8d368297198c32b8f2881df15047bd81b4819f34dc0e38d4c814738640e38e3680cb444c61e80c31c3100ae05c8d228013052c8eb802b019e052c33c8009187237a4051906d00ca33a44548e3d030a3c9c2ba8d65106a44141ed86f9097e02d601992be80cb37a42ee867900ca060c66480ef1c7a16547e58f7f21b5028e0a5802b019e00240518ce902ba39fc4548e3d1bd205cc6a981dd1e4e163c0b692250169077633c91c5115a482c12941738cf2081c12940a38146031478f415d829600ac06781fb23c1028e051814b8056033c0048f2d02e63c9c2b083f700c239fc0a785d902ba37a40ee82991f5a3cc478a8381044a33a44548e3d0b1e052a112cfad1e2a063c0d1912b1c7a3bd43f188cf04fe09cc3558d8b1dca0bcc13241dd82ba37a401e80611cfe17642b083f703ba33a44548e3d1f5a163c78a822504a6191433f8f1f076e445c15742259f5a3c5414c8f31115238f40308e7f039e4abc1028d5300fe02d43d582db0fca06a43bd83c505e507760ae8de907ee089471e82b71e3e3fbc41987e52256077215bc0611cfe0fdc2068f1505b2078c6a980f7840e19fc2158fc104aa455c07b8fdc844b080410c8d5301763e9c12941738056033c7968fbd1bd20576940806183f62c22023c047225500ae01591d700563cbc0048de900c23c9c0ae8e3d082210540b68f1f1e2a1fac32883b7106e14ca0b6c56707ee104420a8f1f1e2a00c4192415d9e5e0184793858d1bd2159c01580cf00120fdc0ae8e7f0822105478f8f150ca200c41db838f0fc61fac40c88371ee216cc6a98173199105760ae802a80c337a40158f2f019e00241fb86830aea089471e8061254a104420a84171e3e3c5415b8ce91aca3e94037929f255e354c20e853102d90ade2b980310306012c1dc922f23210a8638d8113194d08967e58d5308223c7c05d90f319d105b656284611585057606781f523c101be1298259255e0dd41124061819e00ac34180091872178c7c6928510b500ae79780cf00120fdc79685d70056018473f814f038237a47de829923963c9c7988fad0abe163478a838100de43cc0a58e3c80df3c541c08f2d1e5e3c9c79883f721e638f4952806f009a4abc6a940619e5a175c1fb8061239a472c3bf8fad1e4e15042af85851c7a3c542c68bcd1e6205341c08d53009a07bc037814b831a3bd413f827302da362a037c14d0c8e16342eb9191256e1eac41588150d4217f2030cf2d0bae30e46f4856d010a146c18381f903ea354c71e806f1e4e191c0c282b700c23c52037cde90a36021461c830703ea38f42c881f91aa601340fb8f0b039e15b42eb83f7186e30ec037815d02363c7c325841d0c3e210c42085690fce20ac0b885fd053e0a8414e814b257a3c520a5c14b07020e4c1c78815098a1a8c1d987110d3101be2b685d700c23c5415b840d0c963c7a030c031235100ae7978f2d0bae00241fb8ce900c20d8c73f814f1f7a3c9c2b0858d1f5a3c5492c806f0056205c0d182991dea3cc413986971dc90d8e6748f2d0bae033c00483f70efe38f47de8f270ac2191c0c7806f056f30e415b406199d23cbc79685d7019e00241fb8c391bd215b40e08e7f00c238f40c183631e4e191c03782b7881a0adc78f8af11aa50d8e79781831e5a070473f80290ada0d8c8d48d5286c7055c0678009187207e45e688c30a9215442a982b704a61a1c28d8a3a856f07e404282b680c33cb46f481c11cfe02142b68ce91e5e033c00483f7187207d40308f2719920adc037cce900de3c52030cf2d038239fc04280cf03ea06cc2a985490a82055c61c8fcb239e354c294817901f601847e786870f3d0ade2098306855f3afc6a9417383fe) (ReplayFast.packedGroup 6 0x4ac565823b046616d20efcb9b0ece2e520e8c19d228a064e73a81d11c65046e016802b0012046c24d841b0326144c01e815323e628b483488090a7a0df47e184ab095a12c43a7833d06824b9c23d842b084e13fc0ce806307063e1a0c9c3a10ada126c11981df0a71046e88985e9023628b4289837d10e60d047bb411ba22617a434b86a10cc619b420d8de51e32046c23e8ce30c82064c7bb833717cd1a8634b856d046629bc29c4699818234b40bf8d228d2f04ac1d086738ede43aa337c641180e3f0a2e2cae70ec22bfa2ccc75d16f905f628991130bd216547cc8f77022605f43a88fc30a5e12ac837417d8e4205f485490888b0f444c2f48ff11eed077e1be821b042e077a299c6630cda3c62266d2ff0e15126e2bd877288ef41a42e4422f845e2c9a20dc6630cd23c82016c02b005a18c4011862d0c4e18cc58487c11f7a0c9438282e5079708fc116823d150501162c3804487671b4c5e4828110b90dbe7cf8bd686c744345eb432582a6340a0a5cfe91f3d04de7f48136805b00ac004802d0c662c243e0814b1f7a1a4a0a5c633029618cc238863106fa0d0c059832482971c340a5432580f20ada016c00900560d8c01686310c6600f417f85870b0a107c04a837f04e609fc937832485ff18c4011815306de0dfa016c00900560d8c319814b0a263fe403c83b3077618c43198009079600b4140827f04e60b9c17f9095047e26aa1e5c6310c66107a1b7c27305021dd20efc0bd1a96062469641d58b3a46ba0cec19d1a620744696419d83aa3042016c19d03be00b41b786ed15590ece2ca857b0b9d0d8e1b1802a82e708441be40a382e6028a1b1d22b222508c633d8fc2829749cc0a582310765052e119836280570f2c23b850f001200ac0a5841b1f4612a47bc8eb11d66192428a8cfc88ef106c0a58009005611dc97c8f8b1d623acc32485b51f7a126c1408eb50e5613345df449b9d5e126c75244778836052c004802b09523ac4759864909420dfc7de8eaf0f26160a1e5c0090056052c20d83cb105a3ac47c584768937068c0c68cb30756386223bc47705ca0dfc23bceb30c9242dc24d84770a660a0475a872b177e28540a38b808a6742dc27c86d31d66054c66a870b0a6612b4711447789f2054c2bd85c51f7e0eec2cc8eab1c4611dc7568b8507f62e922dacaab159a1d9c56a45339d5e1b7c0a98cd50a660eec23b8d7b1d563ab401783fb1b7d126e49889710ece25921e5c41b02963ac40048eb30c9200ac24d8eaf0a2a0f2c752837f0dda19bc56945158f263ad48d885150b6a19be3768b7f059e284a311c3cb06fd187e3c991b11d6916d61408ea489433a041d0c4a107422ef43b38bc28b1703ec15d458385023ad21e2c3b306c72aa41d98aaf0ebe2ab212dc5912029052e20d8583145a0b94004802b06c6106c2c1851b02962024257827f0789052e0a5803d04b608f42b6458386fe106c51643a18eda400a022c045093e0e8220dc41b005515c61a092788adb492c5664533850a1c121a9c353176d0d8e299836300560024345814b007a109429e80711d7e46ec0c889b1028a2bda29ed06900f114e657e8af70ebe2bfa299c363239a00aa16bcaab1702277c5ae806d05ad145656a8aab0ec22b4a254c6210e860a147fa44a1a1d62de224dcfbd0055037e16b8ce718d2037c660441b9f7a1a2a1e5c2810e850f16809812287670994567876715ad0e4e61a8c2d09222f821b1c02b033e0ada192c2ff017219ba17fcd4d1a8e34646a88d3f05bb1cac06f42d799c61cac673419f807a42620cec19f19c20674776419f8342067c66542b7818619ba02fc59b0e02017a132c7610eda2b42111ca23143108265b38b7f08ae3e5c5bc41dfa056332a0c8c1df03ae07546a7402d99c202e46a5402ba22600b40158db7041209941118e191d7606047578ea503223ab4957829f817e34da0c8cc190321099614f8208844743cc104c02b196600ac8898db7005a060c70c819b1d5e30f40ae4191810a00cc149851b257e49ac203823907b2015c02884bf04461be417f8d0e82bf379415b8de0805700b4015815f0322364c75d8de30412348c08d80c11bc108260288239019237820c8d0f30055057e016819502fe4abc0af8d2d1c6a046c0608e3282bf00b49578191032a057c6a585b51dda07740608f1683bb015401983ca82bf444c8db859b235e08245db40a398b2030466f406580ca31dc0d08de280cb06540c98ce080570194051802b18ed028e032802d032619ba032c02d009e21b4889404fa5f6064c0bf8c8e805b0024016804f1d623acc6598649053e01943478ead014634dc828841d1589028e0328c51053e00cc60c82652225019614f80331d623acc6db856d1832444c0428157081a101c20782931d5600c403282dd0146015416b8f8703b901966db8031039e3ac4324856d0bae3064889808500ca38642c8861d02be210a14fc033084a444a0b5c3b108f5013e0169113009e31441b1832507262fbc6f0829f02d50e4e889802d009e0d8c1928c51038e30cc0a6829f80660996042815700a2146c1498f87041e07767bd8ac882d70304691414d9e3203046a6404f84ca00241b1814b005a0e4c63b804f03b9031e2c887dd232d013e889808517de0a4c0e78de5081a377c2b583810bae2fc45f6840f080e0fdc1078065231e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63c63b447f9e523c846f28e7919c638dc2b38fba855b0bfc004802b055a11fa1ddc84914710ab605691ed055a126c8128175048a230482c91ed204a05d491c83bb06ea088c1e68427031a12fe0c78cca87774aac1dd84bf024e28ba25fc757077613bc27e871d024e048c4728a33147217ec72f44a189da13ec9708094893711cc6a642ada3da0ab223fc24f005511de1228473029a11dc02685350ac2096c7914477848a11cc0a6804d256e3c8c670901b1ced11ce69181c11a6111ae0f28c8e886305144ca44279bc633840c18e3488373c3c66e818f1c610f0e20d83c31c72078473d441b9ce23c1c0f28e2e880705945db8759095e2a621f9d20308d649721e6ce351b26066471243c383da07a470743bb9e0638bc0c78cda876710e446e847885ff00ac17f8085049e0b5e0fb81d59aea05f645d8756815b1a1c322817d1e523c646f280ad1cf2176c0ea824d23da46ac71b81e505ae353420e890720b2338a16bd1ed049a0ab60548af483ab39e42ed86871e3230cc32281d5039e47b416b8e370766353420e8af1120e06046718eef006601d41e683db016a0ab425f43b3839e4abc67181830096096a16bcf39237907563438f1903aa38dc0f2927325a2171c0c1807919c507567e5859b235e353405d8ce2815b05f46f286871e323ca43228085084a47b40198ce303aa093429490f923a6230c71b85d5015a060c5788d4c83ab338c3438f19049e07e405d8d4c82fb1a1c0ea82d702fa09348f6820d1dbe1d5c7fd91cf15ea0914192c527252505f616b81d50d0e31441279255041a42dc0b287530eae12bc25c86d9040610dc0be90ab0bde13b427d907d17a2488216bc2d705ff0934058d23923a502b605880ad086212ec7f242d783aa093c0fb875683ab1a1c0ea85c30b7a495416b4245848a38e470781eb1a590b5e6288fbe83ab495427c868718a24a74390871f23ee0b5c12681d5041a10d40be42d78e421c7c8fb868718a24a7427c824f041a05f421884350972080c3ac4245848a1fdc0f28d4e848b39ec0f78d308427377c0e08e72841b39d40e08de082fb2e3c0be41d5a3da13e42779157010202b421884bb243d05f60ca845d088e2e7a0a6cd930382383a015c045005a00aa047c71721fe1cea016c5111bf900ae0a68045005a002401585131f46023a0b9c2111575023e75881731d5e196c28a85131832444c2f48085011e024c1228b08811f444c6db8eb102e63abc32d8513183205f47cd808f1c32073c106821307623ee469b417da226190458441738b2a05cc2898c19222617a4042817d0c8207540498245836a044c6c2872120b507562898c071d5a14ac26d8a5e82e715ec23b414d808a20b4015804503aa1a4c236847308ea00b475780090c6630647588513011e0eec8bb8eab04623ad41408ea50dda05cc514408fa2260534089808f080508c6372872b046223bc5d6420d839e444c6db820d042645dc85e8e191a6e3aac7dc83bd0bce32ca118c6e50e562e720efcbad173a2eec1e18bb483ab00ac118804482e706340d18e1903aa32ca022c17325f20114004802b005a05cc1228e810da60bfc7588eaf0cb616d401e84cd09be01e414d86bf19660b5c03581de808b0024015802d02e60bfc31880230c5a189c75782451d620ecc19280451d6a1c14755872b00f232cc13f83bd0d5a35ea1b1c04d256d0bfe01581731f7a09168898245042202142f49141036909160a687c306c605320f3c099136505ce01680090056079c0b982450c4605cc1228eb10936187c7574173848a444c0b982fe8707060c65942ff8b0e091675884a10cb63abc24d8eb10942196c7578e810cc23ab48898db7048a19041068e1908fe0f64659818307890916584911283cf00ac3198009005600b40f385871d6209147578e810c620e0c69b82ff07e63ad217fc58505fd0fce372872b160202745da43839d5e45b41f9837f14520a043728eb4848b00ac0f38fbd0b0d08de0628cb283cf00ac319802d0056002412283831d5e1a4c740863124e60f1420d8e4f07e634dc97681e7013a3aa411b88cf0dda3a921f9c21924ba0fca20dc3c524e6106c69b809d046e1bb437285831d49106e10c8a9f07e738640c78cb2870719ec7568631018a32cc05f925d1a6d09160a68db712720f143188349236a21fc70c80b3030a34dc75780bf0cf63ab211bcbb516e21d9c5d84195970e2e2c3af8b8c829b444c2f48f76805b3a04016411b823605fc0c48de28237364c0ca8e34805b00ac004802d0236053428d8fa3029a024c0488237145a229c31c81b5045e444a11bc093029a2c248898383045f3ef414d82e50d7e1c120a6c14d14de024c121823f125e277c09c8e5714a905360a688b901262c248898153045e44fc404853d1f860df41bf84ad096209fc80588cf00c642c2117c22f07e608b42e2414d829a29bc34b414d9612444c0a6849b0835053611685388237046c416814c84130824119924e841308dc555414d801200ac016811b0da61b7c0a6911302a6109c320863d0c72008c23e83250a6608241a08ac70af61c0c26f807914be235478b81a117f9082629985b5048a2e041048f190e563c720a6c009005600b408d86df02ae17a4213820d0422084c320863d158e11f4299826f0b6a09140a68b8104121cac7198f1d02fe415a213d2f90707) (ReplayFast.packedGroup 6 0x60c67141e19c72379c0c18ce48353039478c865b1e2d039633086671e41037e4b789630ece24ba06ec0dd1e36192478c40dd8caa198479440b1810a07dc3ab8f7b1175011e0158259008900d693c83c4805700d40aa802b008e11c445b804501ca093405886890b3a22a48da83e1072e4352058c02b008e11c401a8155116e0114072824d0b8616f486a91ce806b00ac0238471008a039412680090126146c01a8fbd05ae0a647d6868907c23dd420c807100c2497427c83ad1ff60f74257875506ea444494b8eeb03c20c9201ac02b008a03941268091006a37ac05840358056011c238804501ca0934048820d01ba045c11a8035215d0376015814d01ba14d42c78561008e11c4344820d116e0ec402280e5049a024432283e10836097420483970b6620c431287790bde20e431680b325423efc7fd40dd8056011c2388009041a0114072824d0122146c33e902901ba106c1e9925d0832091427c83250ead03760158047008a19f481485c308e2002410688b701ca093406e8811064a0d0c059824481bb4a841914047808a0394126802b0a36011c06e82ad1f5a409433f84190dba0cf427c875481bb00ac02280e5008e093406f80dd23a606a4198910f05520dea06ec0910012024c242824d0836037433f821907f5037629a8561049a0fdc322868908ce103406e807d093644ac1de87e30fd6206441e847f097e066c1ba8de51bce07c411885f3108911fe542809d156508c66f28da70bb217f206fc04501ca011c126867d204a473a023c04501ca093401580930a361914004804702a63ef414c8fad05363dd42a08545251e43e40598079219a3eb423f80df03c2357c0d1823088ff3eb406f89910461011e02280e5049a00ac04880470cfa19fc03086310a6a083423f9203022d11fe12e841b077e2adc2258ab2808f0114072824d00560244322923923a611fc343840d00f2011a23fc091041a031420d920308d5011e1fb841b008e0a4c5ff8bef185a30c41de838e88d7045c106404787ee0974023841a85af137c7d68863099903960228587005601140728471116e1a242e1824f05ae055c0fb8aba85af00ac02280e508e21a241278fbd0126083406282d71d7e045a1e6cca308d63392023c535029a01f42b0858f077a011a16ec3cd05ba3bb40c08de281cb00ac022824f01ca1a2423380230122024c23f815503fa07fc5eb810d026d11fe0158079008a093c0e780e50d1210340498645013611fc12e856b82a614ce72b8bd688ff01141278009078a112644a8bd681371d6c3a18299013601f220dcbcb0526150a1fdc20d064702ec24d40e581ca00ac28d80450d0e093c19184190af2080c93c904d0eb10c8e27c8d0d17ad0bfe6f381c11cf50b5e0228fbd0056024416b854285b32ac403489988463323c6718ce119ba31646658ca30ad61bb49664213801201e410982311e1e38c420d8f1300964ae2118c23117be0b647908e791c6e35341de92c485b301a4191423184620b64790818f1c6d0b6639585fb1e4a0b6471d423180ce1122109c009191e338c6708cdd18b2339c02686e504624adc06f870481bb016c8ab409b8a6a053404d847f077a338a04dd1630a6631da03ec2131e2100ae322802b001201f433f867d1d02026c311824d01b9065631c867a81bb3eb4030803d23da0254117829b010214fc2af817900e2065478b80dd1e3238cc73a8d491e1a078c8b1419587c206547398e310836351c0f18426832b18e40ca82ff07f639e46a68e37258a338a33dcf0f077e337231cc3b7077233821b1c2e10e090bfe79083fb1e1d078662e8e2481bf3eb413f827301bd026e004802b00fa3a04311824d23da468c33f8061041a093433e864501360784318841f0bde0bfc05a41e1806602540408117817e126a05ac14d0a6a158424d85ef06c5026e030814d0a6a097416e818500660dd405a8da71bba025408b81e10102149c24d809b1469188e015858700f9187e6a581851a4515862b085671bc914d629a8f208bdf053424d81e30176328a2ebd09517ad171678b8de10336337a2c3c633049d150e63b8ce30a67070465142dd85ba0f32294d1ed01022bd404a803b229108361068f1880fb3a0403e44bf897e378c63b81a31b9512fe25f81970332338225fceed0336332a23bce711bba070478242dd831a06146e542ad82ee05d429f800b053501f603e802b001200f421291ed012a007404082ad049a0a6c11788c10a7e150c0bc8245204a48e4138842700e200f411782dc884f2a3417fca890ebe2a3a16ecfad053200247de80df04fe444494b8eed097e3892156c07d007a025404080e58056093c0728bd681bf106c06f82ad031e3c847928d8705ba3b82156ce371c7635cc16e8e2083e3379c69181f11bb9097629487d4835305d40bb801523b505c63a991430bd502b67bd85eb0ead01f6004802b015a1a2432282ff055a073c126925724aa47b41a98d75084e126c28a8f9d029a11dc02680332576025403a801d00fa0ec429982130a6a15841c0858f1f72379c6d385d70c3a210c42085691f520b6c0b88695035209742c1c2711b8514561a981fd17c605ea23bc49b029a013429483c50dbe11dc79089451bc9109e0ff92af040649e41e284270a2a05360a68e368a6b378c0e08e768a673c846f28fb91c6d14a62138515830a)) (q (ReplayFast.packedGroup 6 0xc9619292d1078a0674242846b05520fcc06183cc864b005c30485ff0c0a495c92a90b904673ff41924117802e013408d868118a215d41e98467022e08cc242ce191c9e07947594117a4e616ec08b928888cf005c026811b0d02314402786090bfe00cc92a91ed00ea42ac36c886a87a701341e9821f08ce0d5c8c58485027e2892242c767180111ae85b871d08761a4462885c719e61eb2233c0170c12495c92a84a2886b3ab46bc8e328237046c70c8ebb1d5d0f4e026804f04af4abc110404f84ae013c70c404d809a093a12dc8d70eda237a026c259009a080c12d901d0069096e00b8683255e0972026c245009a096c03ed2d315d242e403e425b802e096c96888c51f65096e00b86850d060f4c7ad825b083a099630f8d2c84b7005c34186851eb6149c4788aef1f6610d46cc927282fb05f412d876b0ede2b3a12dcacd0eda2b4a026c259048a005c32286830d0a01346968d311a9e348c6a48d4b0b22176c2b3818504b6119c46b86450c3a3ecc4218265102616c2233c76d089614dc8e485b084b711ac554404d802e1a143418645048a119c242825b1c723c8c6f38f1b009a159c7dc92b708ba114c1328609157d096e3228245093238cc73a804d04b51266322841d09322b0c81d8871157e114c55b4499883a1db422e85371086204c2b485b7232e38d2242c645048a2aa42358e331cea013478d825b8bb6096a235c45708962a9481e8aa688cf005c341868507f702fc7ad43d39c723c8c0c28de6875b2e645cd875f17290e5e2cd9180844b168491c90250d4d06460c88e1c80cb01946db8cb303363aba051c0a3044a32ca1c1c6dd25c50ade29385c482bb1fbc15b815c80a7014c433419d833a4bb2192c86b07890c8e37c8701257e411c03c4297830205fc7524257809e0e0c6db423588ce14e2109cbe703c30d0412941a9a39647342c2870481bf08d406f417d95562aa43b48aac808f011c2da414da172081483541278812126208bc5590aaa23e4473876711e1037606283cc814b07dc1bd407d95961e445724047808e1d943b78ad0808f2aa43b18aae808b057c12b402b915240948d64017808a00ac03e801704b2024c11780450012005c7de8117008e06a407b802b04b2037446080a5028a04e4888875d14f502be03092391f6202ba08bc045001200ac03e801704b2054c0498299053608bc3a18545251e045c50a8a0d0ebe284a08bc145223d03762548017802e00ac02280dd03ea01848e9923904a9037600b90f30a8600ac0228253002e01140ff83fa814b44443b4875d1421005e022802b002e094a023c0a5022d005e02280dd002e011c1728c9481bb005c2b88046802f011c022807d0122037400b41179e4219247914017808a00240158047002e0c8c29a81170352193c32d856104263ca208bc045001200ac02380170646126c29a814d1d0215b412e82dd030a0d04460806f1bba19040938a7d14fe1d7c53b4017808e011403e8091002e037603081f7015f48e40be4017808e0114004802b002e02bc102820717ce126c2b080bf041902be06e8b070a8607841fd820317cd005e004807d008a00ac02385d121ce31b43778e81012215b41a08abb002e081c24d84cd160e0a5a00bc34108ee05342719239204a1d6408b89c1097a4abc14e8fdd0a8602bc0c180170b05084e1028be6822f126c08b84cd160e083203ec3ad008a01f4109820103fe3bc40a991ed0a29084e03e803d0056084c240847d012a0ea4407421380fa073c14c8fad007a244c14d855f0e8600247de81a923e647b404a807101020f8410940a58c9e196c794407d875a0114192802b08fa12041d4807d040207fc6ac80a509410c96022807d075a07d40ff846a82bf08040fe927881cb00cc242408f95121d8c547407d875a011c192802b011e01f205ace651dde07046e5407d80fa01148f6800901ba0184103849b20b2083405d854280fb011c192802b00fa023e6bb847c80fb01f402291ed0056002405a806120b2023a05ad1ed20b201f40048045064a00ac047809b83ee49e2047c20d011e2b04566408f8a8605340c1815e80fb01148f6925724aa0024192802b0a3a1d0c3a387190d761d6c35c8d4520b2023c106807d01ca165406e408f890216fc853407d8a3a1d1c38c87430d721d6c0e786df041a01f4047820704ba02d203ec75b00fa1d0c04d85430dfa16fc1dc81f115710c96023802b00120114192839704a6120423e83a907a60d045f343d387a603dc0308561829a126c2668b070a6a196c0c28de4899b02dc2a143d3814a1f5c0f0439780560f4c1cb446788362be43b18b0088371da43ae8afa87a7002419280dd008a0184023802b040a47b45f3820d029a19846f2818320b2150a192c0470056011419283d304a50fee05b849a87a711f41a08b210c8213bc27e92e110950c9619283ad80560e5e1298044864b00ac7408009008e01141a0925524ae15b455d8541064a053414b8535030a057a192c061010a48e40da4297841a0a5c1038116852f08341a08759022e12bc25c92af052d0c8e957820304ba2f9a16bc67305ae2dec3b28bc085af1dac2cc40b5816a0832154ce331cea079478d4235846a1d943b78968846b24ac3b189368463117c47941f183e24bbc71241f183e2060c94a8dca83e331dc0c08cca83c307843248de51c6e) (ReplayFast.packedGroup 6 0x45cc30391ec809b00d4026800b040207f4047404d801600d41008ef102aa013402a8514809b00d4126800b0402013400b811b0c26475c20a841107c2064c10985c500fa06541d6419382be002a08dc035049a002c100804d002e475c10b82130236105420883e103a1046e01a804d002e475c1268217042612fc00582df172647b40bd4035809a002c0aa8017006a29bc8eb811b21e6019208dc3c502fa18cc7788220806b002c879804d0016005c10481930d22087c8eb841100ca046c01a8f39220605a427c8bdd076611e43c586c11791046e10481931de2046a10fd1150325085e0268c2a841318cc0c94207a3ae01920c9c01723ae064c0edc01704ae028a026c00b002e013434186750d02028c1a991b6809b005c005859b004e15d40aa804d1de236ba037c0a3082201ba026c5750bba01320e9c411090107462e282b700fa06545ca419d85c649f20c9c00b24161c5415a819302ca0d4c85c886b02fa2d24257806500aa14ea0c9c7152416002c00b85dd042e0134835875521fe05f436e91c300c9016602c8b64829b152430a412b870621aa08dc00b02aa088400b4059848a113c21f8b56809b16740aa86410669002e00b804d00b218cc318812b0016181c20f400b809a016431886330256497400b86770cea455c040800b223602cc9508679052e046c8f087bf0c5a17747df8ffd22724b4410f81928257013400b80590cea19e414b811b0c6647843188677033a2a24543844b117d045e171923080b3074402c8259022d01660268059115a005a08bc1d100b210f4023405983a2005c8eb8059169205f412c811a80b3005c8eb81d1009a053402c811b04ba09448d083f304122b3470c8db71d5a3abc22b845d071e2b0420a8eaa80b3005c0e8814d20d61b4c8eb8715009a17742ca883509be04ac32183a903a6020402c904b03b6097c08b820683a747848eb8251033a013c927803304b504ae00b804d03a205340e985950aea475c2ee86410046099402784350066096c293812a84cb081c16b41d3a3ae10448a2847d03a61904027825084bb074400b91d7029a046c1038715009a1774320863d00462e22128d1e1033a2a2c544876f150505360a68250840f233446d876f11ad05ce320802302ae05ca0edc6fd0e024a1c3a2419383263ab20ecc51d021e13fa0e8c1d1040e094a0e8c207009a005c12e81d103b20a5c0ed841506fe099482c803307b6006412f832284cb076c02780a304ca0fcc4d042658bba165441a8643085e2b6a0edd10507e6046c2b641d983a2097400b804d0bba1c5492f851908521d148eb88bf06fe149c0ec910507e6046c56641d98dfa0fcc08d8f0083a3074412e804d002e44141f9829702362f9c1a18f0083a30974103804d002e1b4c3e1827b04ca0fcc08d8a8b159a2b040a08ead1c66289c0e881d903b60d0c89c8e2b1aa9099636985dd254e099441a427b8bba16043068c2b0da609ec132c4df206d097600b8411002e0134103825d04ca451414b811b07422a345458769151109962ca802684bb005c208825d002e01342ee8c2b064a183212ec6d3040e005c02685dd0aea1654321842b07223dfc1ea90370c19081e00b804d0bba482c1a086410c7a11ac5378207115a183c24c825d04260fec132425d802e2194460807904ba433224cd20b002e104430944858da63682235c5dd02a616045634135826a2f5a233cf1719be0ef478643f387e619b43338eae887b0a5c08d43f39d5a19a478b43db80f2416426f83d380ae0f721d0d1e10339013600b804d074248e442d43a1802e01341e9808f07420224107885887430f4c00b804d07420174369914310b50e86778815710d61b6436d8f6b07410f4e00b804d010a21646ba84e0879b3da477885e302ae3ff48b99143105d0e8642d85e307410f0e28d9130874318442be8fe2864b0b9493e42dd86620ce40d842d78d722f12154c0850fad0a7e0409082809b013414bd1d7002d09165ad843d16d9087e0648236811f49e443d805c80fb199c32a8f2280df356403784ed09f23f42037c6110bc2356202ec2d70741013603e806f009a005c122821f011e067402e83c284af10446b3405d86862bd4059805d1fae47b2111c34304450916026806f00fa087c122817f24f10916122834324be0f0c2134245802e24fc122822d0909091646284270443413c435421f809a01bc03e821f02ff0d0c866408f95122a2c047876921722a3203ec06f00fa094c0268571042503768be845d21ce2ae203ec06f009a01f4126803301ba0914901925d01024b0203ec04d00de005c342807d01bb0934955407d81ba0aa2037c06f009e00cc08d807d002e4afc12b822104b60c8c5ff817f17dd088608d804f0dde2c1c1108435124a2f640608c1884af0134037837e8443009c2e883db0b2d045e5ff8bef030230a2037c07d002e01bc2ba81171f1a15242aa85531b5e49da08bc07d04a6482c026406f84ba01bc16e407d809a01f4027825700664afc08b8fdd094d045e00b807d02361a0421a8699053d01f600b804d0d061a14126825d05ba3d6c1ba83c30a4e23c40198c5110221d6430384af097247b47a28074809b045c0268047217205f2026c04d022e01f4957804e80fb0674110807c84b7046c0278c191c3236dc1918296822f01341e98117064908ce119825b1199))) (q (q (ReplayFast.packedGroup 6 0x24742808713062a076c40f42658a0a0fd4284826512da257c48e88b30a021c4c3d742658a1212644b082651241126628284cb0a3e207c40587390932243a244c6e91db10aae1c383f5004225c42a985450c1e14244ba80230486495c45b8463128e169c15540218026008429b43878aae15141fa80130aa6156c010854d012e0e1c24489710a6f14ec04a44898a12008c009838500421d7c4b68fe101290e1e2a6855b0aae15142a9809707ea14240118387070a259c4ae896b00ee259441c8fe10f7e25044a5843b204d119e16f827087eb1c5424483870a3a13fc3e6846707ea004c00d853712522ce20dbc50912ce06dc45e446780460e9428887150e8e154c2a287cd0c22008c2ab855b070a15147a58fa11a0a119a1fac89f24be482c2a985451d02184420883f48ac3008c00980211f86119404a453b80460e147f045098a761424446882d0292226a29dc82d0a75157e1db8cee8a7714240a188828a73072c6e04509905a333c29c42ab828a225c44888a50a120aaa29cce4711610996261826489c3138449a8e5b03863b6a29bc13f029222f228ac36d001513b65978b2b07162cb2273c3ef06ba10621ccc72102260e64186834d0f01129e43a8800861f18247c541ab83560c3a113c227094e12fa271c1c9037a39dc73e86e91cc9138649a81bb03923a72266d283099a381c0e18db4899b06fc0e58e9c899311342238b5c898b39140c18d0a83cb07946c681eb1a3507960f781e51a390c861908ec91da2192c7694321864219743288ed686430c8476544bf9ab619643328f50894f194c3358f4c8947195c3318f50894335746808c6b18f901661b58058885b070c68e4103820610b40e18d808937474c3e04499848622d2240cae3136511ae2888fd320ce11ea118cfeb11f90126024823088cf448447b8da288bb019c883444f82260c2a118c231172a114c5d242c9813e26ea036c2c900da059c03c8ccd191a1a9c97391b318ad10fe7168c9d032e367a21ec65d1d5d0fce6268c4109222f921c7c28f01a60a22191c323071d0cb61f98a4707e62b841968b04886b0604642442f9c023be40cb8d1088532a5c5154427967a02643cd4397a2ee261a1c8c391028a0e5a1c8c3911421107e27e90928807050489743fb80163c9a1f9c3f3147e0cac56e43f38652256a1d9cee905e23a221d6c72f1a250e865a5875d16990e3e1c78b22872f04e453d43918282263a1c7c32324850e0e8f0841886d7117485043539e760bb4748433588962dba197c15920450c96192875f0ed22d4a192cb5116a90c8e4e087630ed22ca20cec33f03390c863238ecc85eb311c62942e3a36a473c34542cfa52e3bd20e8c4a503a24aa2134c50704d108be01e822e842f0b3c10b41d9891a0762124c415049102ae0488f5e814302ac01180a0835b1c940d642d780163ada168c92f0ed224ca15bc1450292278a15acd7f1d8a124476c42ab8bee132214bc143142107360d385fb039a1eec3de87d90ffa0bd42738320850f05144f0427b82862732132c76304c904a6194810b013204a417a42658a0a300c39c40af810a02ba12fc4ab060e17ac3c1425d8ec2027a12dce4b03063452094c7db0251095e0a1898084a31d745b34245898a4b7a11ac13f130508ce268806908a6417a112c75d1665046e284811a84470dac8c9858a843f025483e8081096e3e7a10bc2d105922c5a03ec7e100f908567f48f62842715048ae4209943a04e44ca4207a13a29320edc80b00f9042622f85a700d204245d941d19cba453a0cec0f3181d06560498e568323064454a4193827e050c4c541919b3a103430b414d827e25f2095c74b208a15ba08dc50b13e102fe1688a9281471e144bf408f8286469a03ec5090e6d01be0a1813f12ed01360a1813f13190116033806b13d5005e87b89a280130024005c00b008a005c0ff824f0016005c02281ff043240948d94045802e4abc005801700b60554022804d0d5246cc8d5853f0a9a01bc14b8065008e0cbc57a406f8016005c026821902550136005801704320d4c0058017042a05545a2853f0a9a2aea022c00b002e0dfc155837c806b06542334017801643cc01a800b002e0134022807d011e3f3420182530d0a01bc8f091d7049e0dd405f842714521bb46a0408f80fa01140268035002e023c05191e123ae1a040c88065084d023e03e8045009a00d4005823500ba08940c8407d808a00d4005801700fa023c34286830806475c1278343017e433208bc53f029902fe2e280c5017e3162047c07d006a094a03ec0451de2013401a800b02aa005c04784032512081c8f0819104464b42022c04d006a002c00b91b5008a3944882807d0cee028a03ec05d040e0cf45f34045806a002c2ce8179003646d400b8155022e19e4143807d0089045e0058035236a045c2eb408f809a076a03ec19d0c7501be6a58ce101763c5a026c00b02aa005c0378fb3002e01bc2ff86090c0a013401a800b00fa475c92b91ed235605e4032859d046501f600b806f0c1200d400591ed202205d2037c03504a6005c01a804d00160e5c0378207236a40440be406f80de005a026c0350016005c026860923da05e42ce812a809b00d4005801702aa41ac09592e30e2a17742ce8643119e0acc0bc927d0d5e006c4744035801600d41008ef103fa055400b804d0a2a) (ReplayFast.packedGroup 6 0x1bdc0e281cb18411bde61981c71831070648c8005186607045f743ad92b21bdc1d68d168def1cb43988d148de71bb437382cb05aa40047a0469d8b0e1a72378c1c5189d1b863708eca8ddf039c07180248dd7371428486eb0302063c0d18d908dd706046e28c75031a31ba371cc75038a32c236dc6e30dd61b6c63946eb838e072463b46e3997632040e28ce28dc3072c6dd46db839632ca36cce411bde060c678407f8bb601fc43b46d58102016c01246bb983e13fa0d5c59503551ae60c492e88d67050c50246af8a4e04aa353c0a102951a8e22b91e88d331a8c34c909e8d47115c22c812a8d331a6419a902908c22d9a19ac4c706691a660958b652052131a2e4c579218d131e230844d16d912fe3788a5102822dca25dc1f903ee477a211c9d50292279a1b9c3bd108e069c4d443218c66172218dc76506e508ae2f481b4836717a40d942278b021fa2094c321044e197c25f410b801630e2078c0f11316042c38a851d0252022c3a381d188223f0a094c0f11316042c92f81288217107c078898b0216277c0e88357069e26c411589cf034e474c12a8e4e825304a44ef41d18216277c20f80f11316227480381d1086a27044e7861320920c6c782410b883e03c44c5889d227e0d0c21a810a883f03c44c5841f142a0c5418b89cf1fce277a20fc0f11316497c4ef831110fe273a094c1490255042e30990490c8503c608580f1244e2702078c42314260504095810b01e2285428991771012281c43984af0d4a273c18a8329025226c41a0837b0eaa107c7844423828220b409540f181e2042e09f89de81e340444e080f121da273c085811d0632482c4d8889d21c63a042be86b5028204ac83489e91fa603f421d86190b32108c4ff41cd862a073222ec621175636f20e6c22d03990cce0058ef482571a64351896302560ccc88f84c723fe390c21a8a0d096212ec019803f08fa110456683df08b904ae351869906822d2c88f86a7177e1a8c18a800b0d32258c0869263086a2ebc0958ba48d331a9c5df86a315ee1abc53b8fe71696474c18a86988d5f04e450646ad83363a0a355c0d122911a9e351925f223d1a8e5bc814314191a867f189390afa42940b290848d33069c0db4697800a1a5c0dd81b917dd1a5e60c81bf17d119ee4e88315142d19ce5e083151699119e089810f08cd19b601d811f194e41f2133c2670511198e4cf8a9b059a2b3a00bc045002d198677786e91e41195e33086571da119860dd81c91d25194613f86508cb7194414290e28913122432d81c31e564014752465b9cb239343748e548caf070c72a46518a3a048c8eb82630b0a40c2324c085052647b2321c00b1e59190609089fa8c7b3c646f081c71d5906ae2f4855c8027004c0d5463b802645ba0cec0130339088e00982228443004c110416d802605b20a5c013029504de00981368c73004c6d7462380261c1a30fc01310a518360098a708c0b004c42745fd80261b521a8c01306a1029e00980a68be7004c40845ef80262aea2ecc0132059175e0098fe88b93004c95845c580264a722e1c013251116fe009928e848f004c12345bd80261bda2dbc01310d1034600980d081db004c07640fb802603ea2dac01322b116ae0098f8e8b3b004c831459b802642c22ccc01321a1165e00990328b17004c81f45878026340a2c1c0130f5915e60098ffc8ae3004c7df456f80263e1a2b6c0131f2115a60098f928abb004c2ae4025802600922b0c3eb11ea0e2c2fd90728ab7459c4f585ab1345155e0dd920689133b442448ea68aa7151c67d454d98e236340c58da4832f060401d854c8303072c0cb8cd30302325a0cbc197030638a22a6c0130a9a154c0c58dd503863b8c6d245538026366c0e18ee31b1915360098c8103863b8c638454597464c0a29dcc75199606fc0e58ca123c2360a29bc5371bf606fc74945378396070c6d645098a12066466845099b2606346e5442f885e14240cc819b19b114268108dda887f06ec63842e382ee045c17144358122024c10ac0130429100e21f8403031610d2201ccd90306376a036c37f21f614241bf8799105a00240368315080514263cc882d022914160098adf0c1e15542ee8dae80db4a4c19e83750632002403685c7181501b603683a18d662842036c3a1062a2c14550806d16750e865928ad100da2e5a192c32507422d3a24ccbf509fd110628284990882112c5d24505889a11642308b9e89332ebc22b8ba082633eac3a088bb02610fd636e815502b20d5407c82be870f1c848044385921614b2155c52712d1099600582f283b717dc72f41b7801639fa04bc513228d01de29f916880e713bc8a840238e3617aa010ca911e4d006e47e816325320a6a009c3f5012e008403b85090026154c2a68545003640bc7a3802304ca226c26b81b7128214ec039860f0b92209c0348d0a812f2554011d21700ed00862b083f5004224f44b5402180460e14010875f0eba15840ed8964804301dc28485530aae156c2a68545004225b47a3809683b73f8492b407783b6154c2a283f50c1e01dc45c925683b71e2403bc3f503b60994284896700ee155c2a286cb0046154c2a692570a76183c45b8463127509964b58023070a17dc2fd89651fc2252a0edc5530a8a0fd4010860f05560e1c284802324ae22dc450843b08c609942fb896d12be)) (q (ReplayFast.packedGroup 6 0x417408b91ed000e0a3c1bf88ff21e209340bc837b23da00ec04a801d05120cec82c804320b2043a10fd1ed000e14747f187450e2e18148eb828f04620a2401d885506fe0dec03886830566010c087d0cd2222371437286ed18b5010e20190cc800f0dfc114851d000e048c08784f71ffe1cf483e803d244e22aa003c22906f647bc2be8dc90e7a147401d811f050a001c2f085ff06ba30340858005037e42642848d5917e9001e0218285007608a41bd91ef0e7a14742be80070c22093434291ed20fa087c7e984ab0966121c08580050ade0f740df807504fa2fcc5f58bf7178e1e5c1b990cd05aa4442114c57d0c2a08a47db85df0bc2485c47d8595822645dc29dc54b001108a62ee85e30c26045c416849f06fe0dec47f824d0d0a47b48eb908102f241fc31491570a7612f4114453b86f620b438584b1045301e47cf8595219a08a40cc819b0a75165603c90cd08061284641852703ca4a4a2b7c4ab096a042c002870b037606fc34191d717d1158630a851706b90bee88888070b52433217cc2fb05f2329a2a6c0810122486a0edc8070722076c08a447f88fa11fa2a5d1e5072114f68ef8435213114de64b8c8f0386321a29ac6ab022912568f685130929142621d84411efa012206ec12b01ba1422294c12b028a03c2284cac10256116455f41079852041c61a401b836a15042a8801a89f712dc259848d0e31120625684b100c511de05a818b00f20f6412f8509031a1ce2239c73108ed07c66938473039610b20c5c0b503e20604235854d0316070c6cd447f88820836106847f0386072c6d5447f9d1a06fc6fb446b98e2070c640442d885a349a21cc581260510a60cd8ca0857739a477681bf23ae374a082c2f5020a046c21480af057602d2214c2f502360dd419883f18cde094a198c7591b2e1d5a17ac809095e12b41be8fc320d2144c08d847b05ea1f0430990e310d615f485242f585ea305c108820f07e10416160810506fd0bf674c8f29037e380a17ad1d302261ca216cc0d1012d0aee30981e783ce03f2082c2c1020a046c309851110120dec23584ab095a078c0f38439040614a20f3c613214a15f48ea41e389f213ec3368122820b0b0408d86df020a41a41bd85d103ee0aea082c2c1020a144c40481e706f5041608d86df099a49548f686ed0dce144c40490691f8645dc25684b108f6487c57a825f020a078c164ce050386072c6d941e38a963db431080ed0b2a3e02082c5e70a8604140f180b71a4d078e6fe904882371c3408d837b06fe093428988091f861a1c34281e303ce02d415dc4cd0dda097e29b853483cf1ca417e825e83c7046c1bf870d049a3f0c343868523da1c941d280b30a7a419414c826323e60b3c29f817903ce2f3c38881c31322350c0f18e2883cf2024258811b06fe1c3412685131f861a1c8f682630a7e05e42579255007a15bc091827905760a648bb9065217a1c9436f85250f96079c16a86f305960b244bd41e7a2ee046c1bf880909621c3412685131f8647b4131853f02f212bc92a803d0ade048c13c82bb0532196c832853d074a1c9450d81e7059a269208dc74f22ee41943868725074a144c7e1853d0662046c12686870d0a079c059874308520eec03585ad18bd046e08d82d9047a01ac2d68cb90d023ef436d42d9885219444de87431b7a0bd42f886810e521d443728c8a823710ec08d847f075a01ac0348ab505b2266c352856088ff1a04393811706fa0b7c1a085f102ee47848eb81f31916314c3728750866345dc29e8fc3074a1c943a790650e1a1d5439381e706fa12041d68681022e1dac18a877321d20cc4059817723ae1bc40f9847e8ed7338467486e519cd12061be8ab50d4a0d040598991090208b469e41e7849a1a1405983ad1322079c55a86a51aa235a43978d6a8eab3f0c392874f20ca1d54342876e8eab4194392874f0ed61d542f8876e8ed73f8c3b54773948a04e44e347559f861c943a790650eaa1a043b7c7430ed51d5639290650eaa1dae4f6813914c51d568bb853d0a261c943a790650e1a19446de82f502461ca401d8c8b21321b943aa474f8a2620247e184af14061d3a3aac755047a1d9c0cd8cc68ecf347c05b8c728eab1d444cb8139143d1d4640e8d29133204e4510474f901212bc8bb85130e1a0a0436f8fb70e9e424c14187f909fa04440da8f730f811d3e82e92488e97178c2c08614859f0b3c94b8eed0dca3bca3a0c8c30bd63f540d746eb83ea1baa39dc01d001e025239cc1991b361cde0e18d8c8e631cc40e181bf1bdd1cc66d481cb1d09008e28e80230e8d1cae609868a892b15bc0914401892a41c42004729824600ec21243ef87de15721b4c36900151a762ac869c8a8b09fc2a2401382ae004a302c32f0c0905f65f3817c8dab055436a41ab82ae06aa14fc03d053d075631981d4848b030c12243ff901a1fec1c5850707fd0b2616489c28e4b144c3869301243d085e6638c72817f02fc161821715251bc63788c548e3f001438f81bb0386308238fcc19037a30ca0f4cc8303d231e4677871d830a32420f4c1ed03d2321a10bc21713c10eee1dd884914e50e6e7c4839b12f11c6603180248e23334c0e18ca08e0f2a8c58d40b5816a1c1c6d281cb1cd51c1e0df81c31ba91c063808d3506222922380c317062a3d0a37bc6f717d22fe40e48bee8def) (ReplayFast.packedGroup 6 0x171c131830d093e0dac1bcc07906e711c42c9436b87b601e42e384df007201c400c878b0d1207ec31589190bfa014a1b4cd95031e31e2186c00b1bd10bfe05a86851dd637440df8e6685870bfc17e40038582000a156c6890e0a1ac4609400384c609340018121017e3e8c224400380061cec4559131055a12ec18642ad80061cec45587f90559000e0018263049a0b0c0488093215e12ec07186a70032055482c818b118e0dac46642c38e1a0ab61268bd682c71a1c382411781221a9c5eb4003849a000c0ab81f50bc6045c05f41358cf20f3208bc6790d0643c493e8059a10217f42d185868007093405f824d06621a0c87886c10f16420493e81170d0a19e47cb83db07ca000c02c86151fae0ab202cc6010c52016208bc369026a47b4198811702f61cec8eb86850d06093416190f124fa3e5c2c3816306e60484455830d17ad0dce2ef873b06ba19b408988aa826b19e4341824d0e1a180430382c30bfa43c431190810b0e12c42d181ff03fa04d21b4c6850cf21a0c198824d0a8e054c2aa855920a60cbc30a870d082a407c1ed83e121023f5c1828369085e231c1b5c2c511010cc61268331003e00440a9815721f602fc88d80b48677147449c8c3e866314742de430d8696458213ec24d04f90c2651e814116250c16156800380f21c1c00142f59c02367c0c78c84855b0dac938427d88622aa2112c1f30cf207ec12f82250336061429b422582e208940c7846b18ed08966c681c302ed077e0c681a318dd05de66b819b030a323a0b8cd9b1bf6063c640410580c60962072c7610449018e072810504fe018c0a9803d0929041603181e1105a04140bb817100661b6c834801682ef03941ba833100c60fc433f8fc282e3018c0f084250f81018e0b880e500c6098c7bc850f0e1a078489f882d06ea02bc198852f0a6211cc7e0926903e2232412f417180c6098c0f08faf06fa01de1a0849a80c7221423285471ef2143c38681e101ca44fc416806306ea02bc198852f1f8201dc25584af096208041e48079090205c412f8473119207c20b8c03d04fe166a031c88508ca151c7bc850f01ca44fc0b8803d00f209fc16f852f06fa12b4258834101660ab4031859a82e315040f087c10237305c1be40e9882214c2072c27d06f60d041bf882d01d214fc2a0817103c20cf4072825302363f0c0bb84771451039601e80e90b0a47541bf80e522ee0d040f0913f105a144c40490691f8612b417a907d2132179c5ee847b023628dc00b83ad03bd0bd6386825285670b3c14a81c3179e3a543738e9682e3324c0b88379036107860e8800681d30784386800701d20e9408d8c93227e20b451b80b323a6098c0f841e183c20dfa14ac2951e7a3bec3728ef6852b0a547ae86e91ea90a5637686e71ea507860f0837a82e3324c8bf8759068205c2145c5e90bba1f0213ec4af101108c638680f08453034409142238122052a10fc0510049058e2458487096612d433c82950ade168c2ec86ca81cb120c21c80e504f2120a083c2f109d9039607284f709ea0c3418481f710a1039610f800504460a1411481c30082058c6148fbd1862039425a84ab050a1c2408340e5834606345e580e517fd08a625a84ab02c63ef438484f509d61d2410f8005184e16e46198c4905e22d543968c4a8447058c14c828a843f00f40a9877f010a47dc9798541239613ea0b1c4eb09ee4762020cfad008102962bd81628083120c02080a5096612ac7de83d707c502962418fbd0956087c238827f09d608a40a9809104f213d4142874904620294020846f091a12cc25a84b707c62494111801b1f3e125c5eb40a584b202944284231843e11bc0a984f709ea12cc25b84ab061a3ef41f189251f3e152c08542298822087e25984ab07be47341ee417f912605fc70486ed1bfd05fe37486e71c01043e0058f30808b314c45f86671915001e92a8007008a0dd4087803b01a210940bf86130d0a3f0c29d8275060905fe022811d000d043e0228007021e04761ba811c821f001c02283750c2609348f08d57000e011430986851f86002482e873b23ae043c1729249242e152a087c2df1a4101162c9810f0242047c003909323ae0df48f7869706ba0114004803b213205fc10f857521c6185210fc1e3191606840cd8766808b001c087812123ae20b417a837d20d214c48f782df043e1a045148065008a078a10fc37d23de0bd45c98eff23da322c0bd8c891451078e10b81c5043d043e087885b1ffe078a110cbfb038a30920f1c10f10b6184c87491e0821f164c087417995a20c54550410f8e76001c8eb869705ca05e42be810f20ba492430a92170a2e16541ae410f82f2495400391d70d2e0b9416f810f0e7a452436389bd03c6314c1be9111219a045411485270ed2088445f867701e108a64c489bf084e0d044d742218ed2088407841e38a3a0bd4834853103c630344f589f7141210ec22e4179a3da001c16f91d7021e0a340bc851d137a31843a24179851a0b9416f82c1022e41740bd827110fa1fe40bc81f31f0648e20bcc9a5132626744cc89a3133e1b3c35284570e69043e8eb804382f2043c0218101043f10fc639417982f2087c0808c9a843f331c0dcc1b9194505e66b8810118ed043e0e281bf1009010e6b781bb1ad9001e003804321c6184a021c0430a263922021d1d7043e)))) (q (q (q (ReplayFast.packedGroup 6 0x28b41868047008a085c033841e85770aec6768f33077a3cda15dc2bb19d60efc79a42bb8772157a158cfab14e90ab637b829284fb02141cf426b9a563eaa12dc54104c5093e5e981c9179507ee72981c31d5907e60fd81f883fb1f041318fbd0b0a07f20edc53d03b509360dd8cac840b080432b81c90386197472942018402199421e42019e2e197c75641ff9d623c843298f2883fb12240fd84e30aae19820fccf2b03f23b620fdcf2b039206ec74d41f9838639620fbc51b0705035627880d50602119c18391bf04e107d642d8303194d077e27e84f709e20c0495141dd9ec6477c43f84bd1fb507160a28149132906666e2819903bd070619a84c7025506b66ec8478834b044c28d861e831f29e43b6876114f5004e08c834b04d6004c185417382e61d4a0c1c0030e5503ee07d82be82ff093c001825882c31444074414f81e227843ae89e2826b054c0ab87c0821f0dac1b440bf8c7a1b840e481c51bed02c62648b6f08be2d5a02cc63b20f5005e2be85f30a41000e00191d70161000e00b80b100061c348f94003802e093402c824d17ae000c2a0801703f207ec6fa91f680b341845eb40179e7205841268059002e1c940a780bf0665016605880030af616147d681cf105a2f240af800b00f2016200bc17f0162000c2bd858502c23eb4126810f1ff204d417380bf059e005c665410f81623eb4001858512260584126810e82ff02c47d680030b0a244c0b0824d0a26043e005810f031e3c546c58491097d05860bf8183049a02c400181610ad5060e07a80b102fe054c126803d030505fe058824d0e4a12a40bf8700831f02c40a9824d01ce14ca0c1cbd7021a0d420bfc34d0e1d05de17e82c30386072c6d841718e3622ea058c0b1049a1f445eb415b8a8611ac0e581bf195902c612686331e7220b417380bf01620c7405a414f849a22541734135806e01e4038847509b60f4a08bc5870e0902ee010817705ea06fc1b7409b869a044c0d685c880ff0c4418b8b4708962d3a02fc2b102e2063c23540599e5a0fec78a8e3d22c633a2017c311062e248a001c003049a02fc173802f0d0a01647e1833280b3093400180bf05ce0cc41318059005e04d417f82bb0cf2073c02f92551eb21834380405f80be19e432283f70e1a10541e2807f1b4a375c6e7814f0bb616341c083b70aca187442188130fce3ea42d7838d0d2a05fc247924880ff06140df819b1c1a43cc650405f9cde06fc6ed40598d0600be1e682630169000e001802f105a02ec08b805900fe026c0ad86830b8e01e402f415b839606fc0ad81830cf2080412f81851c2d060e0df824d030607fc0b490f305b61a1421b83e50609060e1b980790b2611c418686888303137c187405982b60ccc0df81a502ae07ec0fa818300b21a240c085c700f101660ab86830bc6016487841a582b60bfc05a843b0d060c3421482ba822f02ec416827c817720b401780bb034a056c04d81170016133400586df0c8a1a0c33c8f2f07f616342b3830d0b6233a441980291f89026e0fd809a834b056c342867f034a02c426641a5822e002a05dc82d005e056c00180bb0d0a1a1c0d280b50382097c03f8185037e072c16d81dd1c2d069605d86870d0a20b4017815b0006055c0c1807f06f20b6a0c1c6870d0a0ab41e440bb805e056c00181a50396081405d81fd0d12017c0fb81f50db20d8412d405f839606fc0ad80b5123232b402f81831c2d07f60df868306be0dbc1b0837303fa1ab4652437386e638540c18caa86e7066c0c28c8686df3a5c0cd8cae86bf07dc0fa835f06d70dac71f818319dd0dae0cd871c840b072c0df80790b8e0c34102430f8e0648cc2c3430d8b2610541ed42058d1207ec1028e9d06c23a1216dc1cb056207d4262819b030a325a158c1cb037e056c12f819b19590696416802f00060ccc03fc00b0c8a042c03f80790762171c1fd81cf255e43cc1588d5280ff056c6648ce900be0692017c82d005e01fc13e811786220c5c08b814915a1045e35e8fe302922a8203fc263061900be1268263061a00bc073807f0d061a1408b801902aa155403884a105ea0dac16d861517ae145497b830485b743d4187891106221a8c4934117805e047c03f824d0d06039c07182db095604841ae84b1022e0c3c84c836e822f045c30a42db85b612d42fe85df024219b216dc2db0e150dae26f83e50972420416dc2830e0501fe017800304c60c3416d867d0d0e171c03c836b02ae07dc03f83d71b990dae1eb840280ff00bc13a828301ce098c18682db0b8e127c3b885bb0d0e01fc28d8073083243041f7407f84c60c3401782db0b8e01e434380e301ce47b4012808500fe100a16dc2db07e202ec34442db81ce01e403884df00320ab414187030da2304c1b98688855b01e41b982ac844b03445eb418f831e1cda017c26306d602ec186849f07ae00ba05dc2010cfa089203fc31924aa17ca017c3f10dbe093421386830cf210b493c81fd0406128464180bb18ca31fc6278c711ee2210416d878b00fe0f8463d8311005e1a8c6df40bb894210bc05d8d24885f063c05d8d1a885b07dc0fa8368884f0fc41e68403841a11ac2398203017610b21f8c6850cfe1a1c1e6825f08d6063c1eb847303fa1cdc0b843d7863249e21e6c15703ee17ca1b4c3691bd90f26343868508761bac17f436b80f2) (ReplayFast.packedGroup 6 0x3e543248af50232376415481218186338a08fc40d007e4262083c0c7020e4abc6714107855e03f60628eb081ab02e467140c181823c62063c0c501de3ac2062c17f00c6190a056c085019e190204ec5c9036902663a5870d21f90126245869702ae178c2ae40438bfe180c00382590132180c0868007015a178c28e809909ee177c301907d006600f408f8043007e043402485dd0bfe03f40e9847d07520272056c7b917ad027600385e3163e322c5eb80f10ab6136c1f140998a3a048c01d85e10092180c2ee85ff213203f46ac40878966177414f80411e9d01267e9804880eb047c1c240498092178430180070bba43142f185ff0a82098c2208259117d01268eb86030bfe177c2f085e30092147403a8099023e021c320409980ea180c2ff85dd0bbe178400385e303b2012445f82490baa154428e80990e8a101435e82130d42059476f875310f60d7445582711ec204341ac8515039e080c04e8dab1d1e3a2c7098d330c9e0614063409d837e37cc0838dc68133180c2ff85e30092017a043c499037e001203ac6030bfe01240058f1e80bf37e478f81bf1d210166293820c80570acc14a86ed03862f3a000c58f000216ca00fc28716f50076015801f0f82021400e800f03aa0d5c5eb402b803e1f0458480851f2a230c8e98165015a190417b828c803f003c0bf401da5b21c342898ff922ee42f48f687250e86003c090801f0006016457a801d13e2017c106846d0055017e0428425060e00ec1c983f30e5e173202cc51300060164106852b010a12ac18340598e4a1c348f6800315ea144c23683bb03e202141838bd917b6072c5ea401d8e1a144c00791ed0e4a04842fd801d08da462400f80030cfe00ac0428165060d00ae0f884cd13561d8451b401f8a261c3439d87c10dee0214212830700760a3414782a703a9007628980bf041a310c0018260801f0074042801f0dee003c212851b052600ac08f90e9056100ae00e800f084a007c28d86f7010a0a3401591f70562154406a402b803a003c1e18424801f0074042801f001e00ec147828d054e0df200fc0af003b00ac3e080630d0e08343a184cd00160b24396801f0556007200fc7c100561a1c1068033018a056a00ec02b0f82000c343867d0e86018c266800b05921cb400e8095003e01642eb8fdc80b301640f890cf077501661d783ed0165007e01587c100061a1c33e874300c6133400582c90e5a007404a8025071e0dd421a8390803b05dc1068015001a007400f808123560d6c0f8841d15e607940f781eb0396385a015c12102da1f0412f80030e861334031800b00560b2400a800d003a007c04080870dca1cb40f88b0115ae026404e8a81176a016403a8b9d00d6056a015c16d099a1d0c12f81210016066c16486e50e5a2b5c02f851b21e600ac0e58185037e385a015c0330f82000c580802b034e2d5419b90b480571f0456b8003160225cc266800b005636340c68167016a2ca41ba83490585017e0ad87c1099a002c12f81a3016a017c1ba8003244e167a02fc05f04bd066e0b687c124aa025401f803b0b120a3c1ba85f282db02bc042868b161243a41154121824205b40cd869282db0aec00d4163856e0a5c5be401b80361c12090c1210576058a090c19b0f821bdc03f85890242137426f868b010a08ac584862f022618d40b681ac8243066c3e0807f0b12021437b813504ce00ec08f8121012a376418382b10e46060a133c7c1057a1cec146819b00fe0a3c04282a705120aa44a7828f05ca1b6c4168bd71ece45341334289851e0a3404282e105110af63e080850dee04d419082928337006c0cd82bb85ca05fa153c2a705ee0a2613885510369066e7de87c1010a04d40cd822b0b85066e7de819b051a1f042e0813505ee17ca133c70706ca2ad20cdcfbd0f8216ec2e0808502da1bdc09a801b0df2047c0908641056217b434e855c80373ef4147819b0f821bdc042801b023e048413382b080373ef40cd87c10b761704042816d0dee0a3c197801b051209b42ae85ed0c81066e19785c4833306640cd426f800644da0cdcdc5033633dc63a419b8336222210fc0330102087a114c01700b9089647586690945057e0af8f571eaa193476a415f91a63b6c323865f1db9043e75689531d65037e6bf8d7b039635ba03fc40d007e109203dc5e30c1d011e0aa82bb021e234200bc047002e406427e84ef00f6057c8ec859c80f7005c0a9815e808f005c023822f02bd011e80c84fd09de048c416906b01be089200bd01909ea13bc835882d0da6450493c82290016011c33c807b0c6219dc3a0801702a60b6c03f88be802f45048358229105a4064005804709ea13bc369807b0e8249e433b86310cf222b427e80170e0612c42f9826f0b022cfc45f8f6306c60c7c1718db90d720dc48bd4047a03249e42f2906b105a1ed40234229a4f241ac15e82290aa50af693c906b115a406427e84f509de005c3f6426f8c0e17ca114c67904dd057e80c92790bca45048fb882d001641ac8a087c108e60d8466182db0452057c5988b370e5e1cb43b18e0516661afc2f9415fa28241ac16d831514b20cac1948aeb163217bc0af82e10d7e0af2114d01909fa13bc11442db92120c5449b42c3842a152a023c6d32282002c2828df10962011c7ee854a808f184c8a0885b082249e4456800b02fe)) (q (ReplayFast.packedGroup 6 0x863b182b6800f00840238063000e0dd43878061247100ae07e8011805601640088de880b303cc3ff402b85ae03cc76d4023859e00ac011402180420dea011c2950236008c036404780420df2013c05f1a6d008e37482b28043018c19b80068023071c0004009a3a61332003c00923ae002400380110042003c629800b018200441be402190b60022008c00910b600240038011012602442088415008e008400186830a76008c1f080c70b7e055405d88d0804741649578019029500860088009000e011c0498adf0aa6094c0ce895705ca009c17d8020802300240038047004600442df854b0015004600c85470a9e055400885550ab2154c45188e30cf2000c341807111f20664033837503d1008e011800b062a1d7c02c891f05ca1e6408a405980160c5402c40238016008c18a891700b316fc08a40238012001c023800b12d216fc53d81390741002603b80231d0200240a9803d00b20dd4139853d0a96099408a40598f320474004c0771d02133400580a50046002403b84cd00b2002c74083750a96477c7b180f71cd901de0118e811f62474c8fb80030a8215241bd84bb05ca172c2a582fb07f50136026824d197501360e181c9193d008e1bf82e5026a3a040048023009a13843e081f9001602a439685bf221219ea026c37d0682474a011c37d050201da004c0090eb60134011812b015e0b941bf8009004604ac02680af05ca3ec41bd4009818a3a0400480f509990296060837a8013008c095804d1d0202bc06281a900120e84081828504f2029438240c5809a008c09582e5088602be5e086730bee0002026c023009a02bc062812b09c2002c32d8fbd02f216a432b40c5815e01340a980230256196c01e8fbd05320314139837503b5031616782b30b5205e2057c0dd009b013436f8023025602bc8fb828b163e02d6112815e815f02bc026c04d0dbe008c09584cd00161d74062832512d205e41a085bf08e629ec19483a106460b5416f80b4818b003c3a186210a3a1b148f6847f24aa1d1c27c85970c7e1534076404d9d02008c095804d09361b7c8e984cd0eba002c20d832512d216fc53d832b08e60dd419e80b5164a0b2c0bc406d83863a7a026c02304a6478c05481fc80470024062806d0006008c02691e30952054c07f8179059600f47de829902360dd429e854a823700ac79e40c5804601b400184a9018a08bc33940c5a3c606dc11790be81530a041318fbd0a82046c27081f900161b9432b406d86fe008c1be834102a616dc14082e523c613840fc8fbd00161cb432b86e51781008e026802305ca01b43e0800306ea00742398283065a42bc054406d82ae474c00191f7010a15042a4855105160cec0c185cf0d1e0f541e780c50039008e011806d06fe000c8e9406d8f82000c036837a81ff2c9418a8b048047013401187c1016a133400180f5001e47b42c9866302ea062a07ac37b001603061a1854a804700741bf800300463eac060404da41a0ce4099801d02c20134906813302c203d416f8855016a133407f825e82c30ce416f806c81eb0ce416f801d10aa03d40b0804d9f56008c02682dc82c31334005854b001e18847fa91ed0b2643348d5819682670b7c42a811d8952098c2bd85850e0a44442a582ce81e7072429c40dd84b647da02fcd3b038634ba023c65b001f003c090837f008e18241298121001e255a023c5191bf9003e0908063001e05dc0238c53020e22fc02286ae808f003c0bb811d02420b944de80930a320dd41298ff5212609d43a18411082a05b435592f524c603cc09992af00120f9c02f8047088a0bac17681610e7e0dcc06e400f823a048428c86092126003a0bbc12105ca2d2208ec12105ca13f4310810d10ae10440f0811d100e2d24022416d85f6433408a816d230a0fec00c81550e7e416448d416d8a6a0bec8c283fb1b1e1cfa08ec11d024105860b082eb05e23a1c32a8e8882c31cfc0df8e630caa398202fc05f094205f2090c1610242182c7ec851908221c543a286b502da002c0bf88bf06da149c0e08699125616620b6cfd904b2314a0b0c161024101d604b8411081601d2090c17f0f81042e04880930d4d041e20887c081e703cc0aa86d50b5503f6629885b1aea2d8a077c1df03e90356110810a818f21645b1805f0d0600841df83b719fd0316365901f093903060d8804d8bd606bc7db808d11f500de0268761011d000632180c51d6203bc08380c51d6204d40008f29085600dc04b80d10186086c92e8ce2806f041c0008f2908560314758808121be0482000c1070002338c06280c31d6100060628eb101de18640638001006e054c10f8081033e480c81490df249a0cfc10a400182da38dc07e8051018a3ac406a8e7903ae031c01b80c10c32423411c83b107a23c840ff8f110aca00041fb819e82db0eac06340fd818a035406380fd075638da07ecd4d1d6239e40eb85db0182031c30c859123f21ec48e687df03fe187206ac0c7018a3ac40a980bd0796353410781768183031407e8d4d1d6203540638eb101fa35341d580791c6e062479083d9018103f6063816d19c603f401e81a1030e3c8471b805b237a03d436a416d854a031e06380c50f823ac409a810702da083c0bb8120815b025420380ac82ef014410f82a9006603cc8c48463211905b6063810701021f047588c332482) (ReplayFast.packedGroup 6 0x196021805f0f82019458484a480cb1f04021805f06960772009c10d010a0a4c0498012809f010c37b87c1010a04d401982a90526013c089805f0027175c1a58013014e034418180d6809f1f04154851b00861bdc042804b8562043402f40438dee1f040428513060e14bc25780cf23e208ac3a9403b9d820ef47644029815e00a201ac5731f6900a601480350afe105403f80c9005200d41248415009500d606480290822013c043803500de3aac03a804b0052021c7578db7196601942088613008618442be8eb5011a025401d83a31af50236040815c810f10442ba868100ff18440218612809f00a4208803d0b02025402786810c22021c055404f8052104401e80950b0200d40378c1900ea02ac025c475017100a60148c190186093a014c0290002012c046815d01863ef4014819f0192047c037811100e9012e014803d019202148f9851b018a044c1cf40298db6030c3e0802910da0572014c0c90f8201fc0e2807500de1b6c70c804f010a1bdc014803b015900a603a80691af6012c6db80290f820004361879d0f4618943c780e124b6036c6be8ea1019a15dc34d81ab1d6616448d2816f039e07b4148883b231d071636d8e190096013c0008db700521f0404283b1038a025401d8d7b0d861e943c388ca838b0324088c46f05ad023665981bd194500d601a81c501862f2c046840f0822000436d81bd007a328c062811304f903160428111056102365e5808d00021b6c0de91f3194502363098043018a184442d8581011907160e2870d074a1c948f6918902b907160058a68836b47d403a40b980160b5c674802b0172067c6a9406f996601bc757406d80da1c940e240c9819206d20e2c1c50396050c4cf406f877a3aaa036c06f00d906d611b8eac819303240618cde82230444089825b036900d61f0803500e907d60bc831502c107be09c810283d70ea403a40c18bee03020f4c4db00e907967fb807483c70d3c16c41818b8e2f2436984df25d6018435f81810a9218e200fd06500e9001e003801e83c3001c10341c5800e0712072c00701c902c600380b0829f001c0a741df800e0c220edc0071a69076600382b68147001c05141d7800e421a0eac0070a19074e003903883a3001c49741cb800e2aa20e3c007115d070e003892a8383001c44541bf800e2c620dcc007149906de0038b688363001c58641af800e2d920d6c00713b106a60038a4e8347001c58741a1800e2db20cec00713b5066e0038b108333001c5b94197800e2dd20c8c007170106360038b7c8317001c5bb4189800e2e0a0c3c00716d506160038a1c8307001c557417f800e275a0bec00713c105e600389e282ef001c4ee4175800e26da0b9c007132905b60038b3482c7001c5814161800e27120afc0071661051e0038ae48277001c5734133800e269a093c00714ad04860038a52823b001c52a411b800e28f208ac00714a1040e0038a4281ff001c51840f7800e296207ac00712fd03ce0038b7a81db001c59b40dd800e2cca04ec0071625023610b81e3037231da00ec00702fe3f6406e84fd013a3eb420a87c1081a023431390b70d1a3ae41ca8fb70039023627e84f709e2358404686330689027620a8134811b13f427b84f11ac20234319809c805f001c01782da81bb3eb406e8415015e1f0404280ce81bb001c20a81271f5a05fc37b40c7800e058a060c317000102be003817e8153431403a40a5800e09445b4407d86aa0b842ce4075800e01d407f872501da108a03ac07501da03c203ac0ed00ea01f4052834f05b2001c21140a581ee260203ac07501da271a03ec075070e243203ac00700fa191403a82e901fe0304054882d012e00ec05280af01ba395c081825523a60c440638ea481bb01d40a1888e815f01d416380ae818f09fc3e040a5814a03fc06080a9162a02ee3228612814b030405481d101fe0304054807506222c5400085f701e501f603e8075028626e203ec075027e03d403a80a50dbe1d94322900713020b4c06e80a901760d245228713032201f452d40bb80ea0c4c1a48a44814b02ec0639007014a01d2063c82d200e298205dc0bb105a031a081c24b00e903d607a905501ff01d412b80f7827e01d207ac0ed13d903ce0a189ec818f031c4f540ed828601d206ec14700e9031e09d8074818b1c6c089851d024600ec83e40c1829201d60038075015205144ea40bb828202a203ac00700ea292c09c89d480eb20b403a408b862a000203ac007011606445ac8b5f012e03644ea8513200e2c2c166912d00e9022e0038b5f0e4a2d74289875d00eb2d846fe871500ea022a057c2c513d502a60038b5b0286279a052c14914b901f62e9807c80ef001c1734071a0ba15f42b0924880db001c1044063822615a2030cbc90c5a189c2c3405d846227e2010c00700c2008402e806302421c548eb901680c7001c030805d00421c5454e90170c06018c2bc817323c1018e003815302ae0482010c51500da018401091110ed2001c036921d0043001c010851d0e2a1d14036806105a23a042be810d214a018a036c0210a3a1c5474087450afa429400380210a3a1c543a28e810afa24ac3a980430af1018e0b2875306ba15e2030cfc90041017e0038bd680b30fac2104047800e011a010c529000e0084003800b06da2df41148bd7000e0d3c023c3151661))) (q (q (ReplayFast.packedGroup 6 0xed4050409b813602820b4c72500f1037e32280de81b7191406d4165889e02820b1c2e90455058617491f6819f1914067415fa2620282066c645019905761cc80a082b721fc05040c98c8a0322063c645018d056625280a081ab191406a414d85d2491a0a5d10d014104f632290fc8277225403c413780f235d40504131a3fa028208ed1f10141044e174885a82230d24050410b8ada0282083c64504a5038e3438078814f1a1403c40938c5601e2048c68f00f101b6341807880bf044c050404d84da0282013c04d015e104409a8027032a017a026c04d015e104409a8027012201b404b80e3021502460538093012202bc2088135256601440a5804d08221c3403c80a10116003c047404d8226009c390804d23e103a62fb808e816b0c54047406d8052003c050806d062a03dc09c80e8811717dc045404d896a3762013c0af004e041c042811c804f21442088027009a01b405081130e3e1c846ec404d804e013438f8029016a04440538dd900d2044c07441118e3e00a46ec8113021a044205ac027009a00a409880a700d21c8407440278822024408e91cd016a024408e91cd082206cc020802708564972013c411012206cc09a8093029604dc38680a708ca01e42d38243105a28dc0134137812206cc20881318016138208ec11d020d04661a58119043a04da097c143046904a64c4813f02ed043e094810f0cd61964791408f811e076a08fc34f0141026605780988007000c03c40fd835a04e40d44099996203f408f8ccb001e336400580990376328208fccb1023e332a096c72503b5018e03180a0823f072466940ad815a01e2068cf6309622024005811f01a104a60878f170ca63c6a08fc15902ae3e1405082f3023e0bb41758e62823f05640ab8f8501420ecc1794117983a30843258c22820b0e9403c4103820a000c09583a5016607c41cd806902b600cc8f592b280e3003c03840b5816a1a2c03c40f18d2601e2076c70d0055039628981e4817b04a434680788143028408f40b1817a01e2050c82d022e03c4096812f02da028428980b103d214ba058c0790162058c16686cf01ca042409c80d9012e040a072c0e5001e03b2097c0b1025a028439281ee825b0514058412b815a079208fc0b1028a0282078c0f1022f050c05840f1a00e040c09c80b0818b0fb408f40398072031206bc70d00f102c60b080d7016201e40b085250e4a1c344be89c9105a091c4e8825d13a502c6058888702c203c4050800f105a0b648bb89d313a20c641aa89cb0d4a26d418b811681e305240b040dd848e01e206bc149014309ec0af407981e2050c03c408983d2202203cc0790256037400780cf01ae022c0c84079811204b4049851b00f207441118079021a07448cf80a0825b04ac06e800f03220c5409d8253045a069c727408980f204ac0e8851b021a02440498089029504ae03c80f1028a0384095411f83d610ca08ec8590559045e120831a811302240984111801e152a080c5f1040903f6371802881d3003c0fa404d809a00a204dc3870135021e2758086808f003c02340e1870e078a03ec3f500f901ee007807a81bf003c11340db801e1ed206bc00f03a503560078f8c819f003c30940cd801e154a064c00f15bd031e0079078818b0ec41ce407587ba01d2061c3df00e902f62e380748173135c03a40b789be01d2058c14d02c102b623a807481571a7c8ea40a788de01d2046c201000101fe09f81390145010632b80011d5e06f473b401184863262002d1cd096601040028925086601d4008823f037602c4617401189ee13d460d8c1d076e1aea007c65b015e147400787470f8202140b8400f8022196c123851d00fe311c00781e680ff0044123851d0e361d142be80e900fd004632d8247015e14740058c53188e004406a871b0e8a15f4150807e810f13cc7d684188057002c015403b87c201d4043808d007632da046c3b7077e32d2043c3e100ea3b2465c83b91d8501e6078819302720472037c003003a230c0fb406d862200a2032c1fb12a10186234807480a704e40a18127037203dc0d484cf0229008601080c3016e34f2010cc63017a32f200dc6bd00161d0c8eb80af01f9005e0a281ac8017002c12380208017145400581450035002e0058017008f01940234017802e014c43f818f0241014e092805e805f07640c6401b802e05e40bb875f02f90066093813d02f9005e010801720b20064029401780c2008424f801b05c2002c00b85c7090a0a04036826f03020e1c017406d815e1e2c0f9816911b9005e030802100360b8400b86d3001601b403c806f06da070c0a281c080f3475c057802103e605a497386910822021a036c06100ea01ac03683ad018d01b6030802100360b8437e86ff050209bc97580af03e50186036802080a71b4c03c905909be01840b28052810f11e42d2812c80df19d42e1401b804201bc005802f0042162c04385c30df619d400d40878042017c043862d216e13f4277858b18ce12c4097812300b6020437740878e0a1afc08b86270c7101be1c389010c5a1b4c313869d0b06045a032c311062e2d3a023c0470319013e6b180bd1d9d01263e085df0bc215242a0804909fd012e37b87c1010a010c027851d00ca012a027c04f0db600a402186f70f82021403288bb1f56031c0618641062a0c5c06f810102c1) (ReplayFast.packedGroup 6 0x6c201cc005035d00de2288002806b1154001403388b2000a018c671000500ae2d3800280531d740014027800a061a012c00502fd007e00289f8803700144c140158476000a006c0050006033c0604003802a051400285930036000c00a800d0052011c09c814b0241003600d8003001a066400ed21700250036247801b000603cc006801501ba0f1c00e8377039601dc0338098803b006c001801301e603e41aa909503961b74006801500ce0b5404c827705020afc2b186a9003a082c2be87c0801b000c00f801b001a03cc0138012801b009400f801b0006072c11e80af002a019c0068151197d009e002801b01ba000c00f818d035e17ec0138199001a401c0ad809d06ee011c065402781d6145c00d8003003e13648a38012804b1b4c05b80b10e05008e78f814d06a5007e0a280148037050c00ac005003e0054011813b026601f40ba814b064e05fc00d845701ba07340bc4023802a04348fd80050036007c0bf8503001a115c0be84cb0a3e208441480dd02f206740118175135a05ca00fc14900370054001800d003e006c01289bf0276052c4d7818f133e059c71e91ad25d633a403580b6804b007c03e8014803f007c011d0070029007e001801f01ba284200fc015003e047c0018a0f137e1b3c1bb8177002a043415c91fb1409007e0018a0f137e1b3c1bb817711320054068801f057216d4502401f82b6005600181290292050407a4003800a003429281690a26000c83a8023002a028c06e801f088e3c7c01381370626009450b4027804600340018169002a007c223810501660e6c6b14025801a05a4292801501ba263c04f805c802b0014289800320ea05a4292800d00fe144c001907502d2050c09384d3004a008c289800320ea05a40f484d50029009628980030a59008e002800302d204140068023004a299400f845300d2185c6848a6d00723cfa012c13900470014289800320ea05a40828525001a26144f7809f1401000e0b481050a4a00340118003004a261404f882d1401000e0028023000605a4082813f14c9008e002800302d204bc01180ad02d220b4012898d01ba263c2678396804b050c0014023827e000e002816903c205a408280fd004a001405680230a4605a43be80ff000603d4034800d093e0454122838b197e1b347634025815a008c291816901ea134400a84d500d21ea407b850b07f21f1a011c00502d214940068023027220b4051402390061fcc05683a702d203d411991770229008617784e8802b00140dc81150a0e0e2c1ff8493001e0752006c0050016144c29784ab1f8604ac0b4810502a200a400a80e3014e000c010800d007a0c1c0814021800a002c0a88029001e20b48bb8513012a020c0428123020609fc142802300a60db40be4015800a002c289812b105a14bc0078025004e12ac396831500be048c0738095002a0204959802100e20a140214027825a002a012c00f001620b40b48036803b055402d817b043233e42b8916480270484004c005001606bc04f80f2800b02bc0138005001203c4002802a802305040a280f4800b090c008845f004e001405f803d00ca02140078009017a058c5848e5d014203a47654011804e002400280bd001e004401f8013010a2c2472e8163014203a400980270012001405e808502c6004401f805f1cba031458482110b4210242098135011a090c0078ecb1842387c75e817109fe1134751874d053a03ec58e83170345004e0138009000a090c0094011804e002400282430022004e02080650202199c76d4011800a009c1218009007600cc03980bd026a02145848e5d02c608440b68011004a034c2cd4011804e002401d805701da002c76a8edb0cba013a002c2430012009c20a803b000a044c8f0801300ae007401382430012105401d801300aa014400291e1039e003c09e845f002236ec7608d3910c2386c0188035230d004e01382430012105401d8033000a021406680130049007603a84af0239004e24680050226105c077815c800b009c0048045004e090c00484150076102c20b80c7019a032400780db01be160400284e7021e060408680b4801302bc0048013004e3f0c121802700160b5c7678461008d0026009800901ae002c013804901220074049816109c10126004802ba3ae01e200ec0d70016009c0488b0909c1002606b800b00da000c7de800880270124009851b01ae00ac8eb80d7005615ec00e800b004e138420c8091161206ac026821104d5012600980d70016009c0368fbd00de1332009c013009202bc03d802700c6012c2bd80870356146c026815c80c7021403d8243004e045c025857b01360a4a024c049015e3ef43e04049815e15d406680c9021603542058417082a117c013805f00c60594024890b02de473425980c28027009c12180af183a004c45f806502a615ec06380c90301004e009807b8aea01ea009c1570486009c0578c1d001e3b2c2fb8013011d03b60f4807481430464050407981da01e2096c12d00f105ae322816a800b1914002401f803e01e20c8c64508f904ae095807880df01bc03c401b803601e2023c2e9008d038607080a0831f0ba41d04181834a02820b8c7d30141004e00980a080fb01f403c401d803a01e2052c645014900ae015807882df0be4050400985d2002203dc64500f5053e322814e82db)) (q (ReplayFast.packedGroup 5 0x17c05580f6804f002404b8b15200e036400d80eb0032009c0c4801f032d009e00c802702f201ac0ce4027803201a402b819b059a1b3c0384021801e006409380f5038e002407b806f0e26008400e806b0035008600c850b1fbe1b248ca86b707121a7c2cc80330e6621e443a87fd00aa00841fe4025827205f2004c0091012005e0f480051f85002600c800b000200240c680130342070c3558357028e01742f88e80801300640058001002e00240a28179003200cc0a2810d0a06147409180d106ae05f409986d7215a0162004c0190a0600cc004800b03be050409386d709962084414806303090026004900700220482004c141001100861f4807c803f012403b401d8272045200dc06101c9006600e801b004e007c58a801b0031007e040801b803605240a180468037006c00e8143162a007a00dc13f0286006a00ec02102860072010c025008e20b40128047008200840189177008900c604b80d9003a1bd43e284a701c100960a4801c8043007409f801a800701cc001401d80320094021882d007e0094803801d059a00ea00ec82d00f200fc04b9177200e0364022912d0075006601c81450049000600e80190092000400980f300e63bf4803837680030064024872700b63bf41b38000803b142c01a801d0dae208c426881f00320124039806524261ba477e401d8292001a00cc00d0e4e0074018801302620064010850b006a1b5c90c881e80331c9c00e80310032004a010c1410229007600e805100f6020a00ec00d00fe008400e86a501e6130c029401d80fe0034003801d0332132c029c31500d9007628582c11482145c07580b9006e007436b805310410086389850b00923cc4399886f10f2209401080352422140436b84c11482065a03dc1cf009d00c6024810d23f600c403d814909ca1a94359407b80fe01ea018c07f009204348fd803101e60664352807b80b63d72018c051009200cc285807b10462134018861902b1020e18a82d680f71b5c0034021828e0084090813902ed00861a38357006601ec0d08f3b188a0082040c025008704e4021407f815e0a04039804a80fb018405440038116000a002c003000a05aa03dc003000a064202cc059000501e600280a5000501de200800280eb053c0014073800a033c00140718212000a037c00503ae000a036c949000501ae56c800280cf00145c840658546000a031d00d0005017e1e0800280bb186c001405b800a02ec00140578fe2000a02acca90005014e22d800280a3090c001404f820e000a026c5f9000501262fa8002808f00144f94045800a27c2021c0050371010600289f6807f00140db403b800a) (ReplayFast.packedGroup 4 0x3c008800b0a26000400280170a59000600480010016485c003800d00050046044800a801b013400c4007800e282a000c1430001002e000800702920a5a004c08f000f003400040038016025a000c001000e003c001802e800320b400040078022013c00c8007000220b40088147002a01cc004818d0092127c0cc86d30096019c01e829b003201cc762838b016e012c35f85450569004600086d30239002e00c80d900ee006a004cfc90001001e0ad80108003001c09280010012002c0168012801705040034009800e050400c80010be2002401b8007024a004c8ea869f1c1645dc09c819c8013000400381410a3a001c0928009036a004a000c019003a001c0008525013e04e403a40018032001c092800b00020e4200ec025000f0074003801d003e03d40a28012803f00640058001001e063426580330a061b5c41088290012007c0df80630305007e00c8347006604448488355212a18dc2158022803b002400d801f004e007409380f50a26044408d82cd0d9e01c406c815e803f45dc00c80090a2606d40108127032e025c58a80d9003e0622010c513036a00a401580690042045458a818a805703d458a817880430064015803700ae09a406c869f012e475407b401d8032009c09380f5004213540f4801d00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28479 : (runProg 6 (evenMask 217) (s28479,get4 s28479 0) p28479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h72 h76 h78 h84 h90 h94 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1181,(R Z5039 u76 76),Z1181,Z1181⟩,⟨(R Z1966 u6 6),Z6402,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2763,(R Z7482 u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4058 u76 76) u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1348 90),Z5310,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2101 u72 72),Z6789,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2878,Z7606,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z576 16),Z4480,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1509,Z5584,Z1509,Z1509⟩,⟨(R u45 Z2330 45),Z6869,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3098,(R Z7770 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z991,(R Z4928 u76 76),Z991,Z991⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5784,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7248 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,(R Z5200 u84 84),Z1197,Z1197⟩,⟨Z2020,Z6478,Z2020,Z2020⟩,⟨(R Z2811 u63 63),(R Z7513 u94 94),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z340,(R Z4112 u76 76),Z340,Z340⟩,⟨Z1378,(R Z5368 u84 84),Z1378,Z1378⟩,⟨Z2206,Z6808,Z2206,Z2206⟩,⟨Z2947,(R Z7634 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4544,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1577,Z5698,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7071,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7787 u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z1008,(R (R Z4948 u76 76) u84 84),Z1008,Z1008⟩,⟨Z1781,Z5819,Z1781,Z1781⟩,⟨(R u113 Z2617 113),Z7411,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1216 22),Z5254,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u8 Z2053 8),(R Z6650 u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u127 Z2833 127),Z7542,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u8 Z363 8),Z4244,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1413,(R Z5393 u84 84),Z1413,Z1413⟩,⟨Z2242,(R Z6830 u94 94),Z2242,Z2242⟩,⟨(R u90 Z2988 90),Z7667,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4604,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u127 Z1607 127),Z5727,(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u113 Z2507 113),(R Z7128 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3205 u128 128),Z7825,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u22 Z1102 22),(R Z4998 u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1858,Z5866,Z1858,Z1858⟩,⟨Z2665,(R Z7433 u128 128),Z2665,Z2665⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1276 u26 26),Z5282,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2069 8),Z6745,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2854,Z7585,Z2854,Z2854⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4304 u84 84),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),Z5537,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2299 45),(R Z6851 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3057,(R Z7700 u94 94),Z3057,Z3057⟩⟩,⟨⟨(R u90 Z929 90),Z4684,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1629,Z5759,Z1629,Z1629⟩,⟨(R u49 Z2523 49),Z7159,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3277⟩,⟨⟨Z1159,(R Z5018 u76 76),Z1159,Z1159⟩,⟨Z1886,(R Z6198 u94 94),Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R Z7455 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1185,(R Z5044 u76 76),Z1185,Z1185⟩,⟨(R u70 Z1976 70),Z6418,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2774,(R Z7488 u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),(R Z4080 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5335 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6794,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2887 u128 128),(R Z7611 u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z589,Z4514,Z589,Z589⟩,⟨(R Z1515 u94 94),Z5660,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2335 45),(R Z6873 u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3102,(R Z7774 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z996,(R Z4932 u76 76),Z996,Z996⟩,⟨Z1731,Z5792,Z1731,Z1731⟩,⟨Z2574,(R Z7261 u94 94),Z2574,Z2574⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1202 22),(R Z5205 u84 84),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2026,(R Z6534 u94 94),Z2026,Z2026⟩,⟨Z2816,Z7527,Z2816,Z2816⟩⟩,⟨⟨Z344,Z4206,Z344,Z344⟩,⟨Z1388,(R Z5377 u84 84),Z1388,Z1388⟩,⟨(R u43 Z2225 43),Z6812,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2970 u26 26),(R Z7652 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z750,Z4564,Z750,Z750⟩,⟨Z1584,Z5705,Z1584,Z1584⟩,⟨Z2456,Z7082,Z2456,Z2456⟩,⟨Z3160,(R Z7791 u94 94),Z3160,Z3160⟩⟩,⟨⟨Z1068,(R Z4970 u76 76),Z1068,Z1068⟩,⟨(R u107 Z1815 107),Z5830,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,Z7415,Z2646,Z2646⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1220 8),Z5266,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2057,Z6694,Z2057,Z2057⟩,⟨Z2842,(R Z7560 u128 128),Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4270 u84 84),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1421,(R Z5404 u84 84),Z1421,Z1421⟩,⟨(R u43 Z2247 43),(R Z6838 u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2992 90),Z7673,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4624,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u127 Z1611 127),Z5738,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2511 113),(R Z7139 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3209 u94 94),Z7834,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u22 Z1110 22),(R Z5004 u76 76),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1869,Z5978,Z1869,Z1869⟩,⟨Z2675,Z7439,Z2675,Z2675⟩,Z3572⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3863,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1283 90),Z5288,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2080,(R Z6755 u94 94),Z2080,Z2080⟩,⟨Z2858,Z7592,Z2858,Z2858⟩⟩,⟨⟨(R u78 Z503 78),Z4388,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1466,Z5548,Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R (R Z6855 u94 94) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,(R Z7711 u128 128),Z3067,Z3067⟩⟩,⟨⟨Z957,Z4702,Z957,Z957⟩,⟨Z1638,Z5765,Z1638,Z1638⟩,⟨(R u49 Z2527 49),Z7168,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3281⟩,⟨⟨Z1163,(R Z5025 u76 76),Z1163,Z1163⟩,⟨Z1890,Z6302,Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R (R Z7460 u94 94) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1189,(R Z5049 u76 76),Z1189,Z1189⟩,⟨(R u70 Z1985 70),Z6434,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2783 u86 86),Z7493,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4088 u76 76),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1360,(R Z5352 u84 84),Z1360,Z1360⟩,⟨Z2175,Z6798,Z2175,Z2175⟩,⟨(R Z2891 u128 128),(R Z7622 u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4522,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u22 Z1521 22),Z5666,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2358 109),(R Z6877 u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3111 45),(R Z7778 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1000,(R (R Z4938 u76 76) u84 84),Z1000,Z1000⟩,⟨Z1755,Z5798,Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z7401,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1206,Z5225,Z1206,Z1206⟩,⟨(R Z2043 u111 111),(R Z6582 u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2821 127),(R Z7532 u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4216,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1395,(R Z5382 u84 84),Z1395,Z1395⟩,⟨(R u107 Z2230 107),Z6819,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2976 90),(R Z7656 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4576,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1599,Z5712,Z1599,Z1599⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z7098 u94 94),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨Z3176,(R (R Z7796 u94 94) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R Z1090 u86 86),(R Z4975 u76 76),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1837,Z5844,Z1837,Z1837⟩,⟨Z2650,Z7420,Z2650,Z2650⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1249 u84 84) u86 86),Z5271,(R (R Z1249 u84 84) u86 86),(R (R Z1249 u84 84) u86 86)⟩,⟨Z2061,Z6734,Z2061,Z2061⟩,⟨Z2846,Z7570,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),(R Z4278 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1431,(R Z5410 u84 84),Z1431,Z1431⟩,⟨(R u43 Z2251 43),Z6843,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3028 107),Z7678,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4644,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1615,Z5747,Z1615,Z1615⟩,⟨(R u113 Z2515 113),(R Z7143 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u127 Z3255 127),Z7843,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1149,(R Z5009 u76 76),Z1149,Z1149⟩,⟨Z1876,Z6007,Z1876,Z1876⟩,⟨(R Z2679 u84 84),Z7447,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3578⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3874,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1306,Z5295,Z1306,Z1306⟩,⟨Z2087,Z6780,Z2087,Z2087⟩,⟨Z2864,(R Z7597 u94 94),Z2864,Z2864⟩⟩,⟨⟨(R u43 Z531 43),Z4402,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,Z5569,Z1471,Z1471⟩,⟨(R u109 Z2317 109),Z6859,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3074,(R Z7738 u94 94),Z3074,Z3074⟩⟩,⟨⟨Z962,Z4716,Z962,Z962⟩,⟨(R u16 Z1645 16),Z5771,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2531 49),(R Z7193 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3317⟩,⟨⟨Z1168,(R Z5030 u76 76),Z1168,Z1168⟩,⟨(R u109 Z1930 109),(R Z6315 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z7467 u128 128),Z2734,Z2734⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,(R Z5194 u84 84),Z1193,Z1193⟩,⟨Z1990,(R Z6458 u94 94),Z1990,Z1990⟩,⟨Z2787,(R Z7503 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z308 8),(R Z4102 u76 76),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1368,(R Z5357 u84 84),Z1368,Z1368⟩,⟨Z2201,Z6803,Z2201,Z2201⟩,⟨Z2916,Z7627,Z2916,Z2916⟩⟩,⟨⟨(R u109 Z660 109),Z4536,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1572,Z5670,Z1572,Z1572⟩,⟨(R u109 Z2363 109),(R Z7044 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3139 109),(R Z7783 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1004,(R (R Z4944 u76 76) u84 84),Z1004,Z1004⟩,⟨Z1772,Z5811,Z1772,Z1772⟩,⟨(R u113 Z2604 113),Z7406,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1210,Z5233,Z1210,Z1210⟩,⟨(R Z2048 u111 111),(R (R Z6598 u94 94) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2828 127),(R Z7536 u94 94),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u8 Z359 8),Z4232,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1408,(R Z5386 u84 84),Z1408,Z1408⟩,⟨(R u107 Z2238 107),Z6824,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2983,Z7660,Z2983,Z2983⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4584,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1603,Z5718,Z1603,Z1603⟩,⟨(R u49 Z2496 49),Z7112,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3182,Z7804,Z3182,Z3182⟩⟩,⟨⟨(R u22 Z1096 22),(R Z4993 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1850,Z5858,Z1850,Z1850⟩,⟨Z2654,Z7426,Z2654,Z2654⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z5275,(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2065 8),(R Z6739 u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2850,Z7576,Z2850,Z2850⟩⟩,⟨⟨Z459,(R Z4296 u84 84),Z459,Z459⟩,⟨(R Z1435 u26 26),Z5521,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2271 107),(R Z6847 u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7683,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4664,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1619,Z5755,Z1619,Z1619⟩,⟨(R u113 Z2519 113),Z7152,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z7848 u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1153,(R Z5014 u76 76),Z1153,Z1153⟩,⟨Z1882,(R Z6134 u94 94),Z1882,Z1882⟩,⟨(R u49 Z2688 49),Z7451,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3589⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3878,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1341 90),Z5304,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2097 u72 72),Z6785,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2870,(R Z7601 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z557 107),Z4414,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1504,Z5578,Z1504,Z1504⟩,⟨(R u109 Z2325 109),Z6864,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3087,(R Z7762 u128 128),Z3087,Z3087⟩⟩,⟨⟨(R Z985 u84 84),(R Z4923 u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1673 u94 94) u128 128),Z5779,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2551 113),(R Z7218 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3324⟩,⟨⟨Z1177,(R Z5034 u76 76),Z1177,Z1177⟩,⟨Z1949,Z6334,Z1949,Z1949⟩,⟨(R u22 Z2750 22),(R Z7478 u128 128),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1182,(R Z5040 u76 76),Z1182,Z1182⟩,⟨(R Z1967 u6 6),Z6406,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2768,Z7483,Z2768,Z2768⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4060 u76 76) u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u90 Z1349 90),(R Z5330 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2102,Z6790,Z2102,Z2102⟩,⟨Z2879,Z7607,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z577 16),Z4488,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1510,Z5653,Z1510,Z1510⟩,⟨(R u45 Z2331 45),Z6870,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3099 u128 128),(R Z7771 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z992,(R Z4929 u76 76),Z992,Z992⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5786,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),Z7253,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1199,(R Z5202 u84 84),Z1199,Z1199⟩,⟨Z2021,Z6482,Z2021,Z2021⟩,⟨(R Z2812 u63 63),Z7517,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z341,(R Z4114 u76 76),Z341,Z341⟩,⟨Z1383,(R Z5373 u84 84),Z1383,Z1383⟩,⟨(R u43 Z2213 43),(R Z6809 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2952,Z7639,Z2952,Z2952⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4546,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1578,Z5699,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7073 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3150 109),(R Z7788 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1009,(R (R Z4949 u76 76) u84 84),Z1009,Z1009⟩,⟨Z1782,Z5823,Z1782,Z1782⟩,⟨Z2626,Z7412,Z2626,Z2626⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5258,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2054,Z6658,Z2054,Z2054⟩,⟨Z2836,Z7552,Z2836,Z2836⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4248,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1418,(R Z5398 u84 84),Z1418,Z1418⟩,⟨(R u43 Z2243 43),Z6833,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2989,Z7668,Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4608,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u127 Z1608 127),Z5733,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2508 113),Z7133,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7826 u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u22 Z1104 22),(R Z4999 u76 76),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1859,Z5869,Z1859,Z1859⟩,⟨Z2666,(R Z7435 u94 94),Z2666,Z2666⟩,Z3555⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨(R Z1278 u26 26),Z5283,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2076,Z6746,Z2076,Z2076⟩,⟨Z2855,(R Z7587 u128 128),Z2855,Z2855⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4306 u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1446,Z5544,Z1446,Z1446⟩,⟨(R u45 Z2300 45),(R Z6852 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3061,(R Z7701 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4694,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1630,Z5762,Z1630,Z1630⟩,⟨(R u49 Z2524 49),(R Z7162 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3278⟩,⟨⟨Z1160,(R Z5019 u76 76),Z1160,Z1160⟩,⟨Z1887,Z6218,Z1887,Z1887⟩,⟨(R u113 Z2714 113),(R Z7456 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1186,(R Z5045 u76 76),Z1186,Z1186⟩,⟨(R u70 Z1979 70),Z6422,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2777,Z7489,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),(R Z4082 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5336 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6795,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2888 u128 128),Z7618,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4516,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1516 u94 94),Z5663,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2337 45),Z6874,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3103 u128 128),(R (R Z7775 u94 94) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z997,(R Z4933 u76 76),Z997,Z997⟩,⟨Z1742,Z5793,Z1742,Z1742⟩,⟨Z2575,(R (R Z7264 u94 94) u128 128),Z2575,Z2575⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1203 22),(R Z5206 u84 84),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2032,Z6554,Z2032,Z2032⟩,⟨Z2817,Z7529,Z2817,Z2817⟩⟩,⟨⟨Z346,Z4208,Z346,Z346⟩,⟨Z1391,(R Z5378 u84 84),Z1391,Z1391⟩,⟨(R u107 Z2226 107),Z6813,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2971 u26 26),(R Z7653 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z764,Z4570,Z764,Z764⟩,⟨Z1586,Z5708,Z1586,Z1586⟩,⟨(R (R Z2482 u111 111) u128 128),Z7084,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3169,(R Z7792 u94 94),Z3169,Z3169⟩⟩,⟨⟨Z1082,(R Z4971 u76 76),Z1082,Z1082⟩,⟨(R u107 Z1818 107),Z5832,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,Z7417,Z2647,Z2647⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1221 8),Z5268,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2058 8),(R Z6698 u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2843,(R Z7563 u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z4272 u84 84),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1422,(R Z5405 u84 84),Z1422,Z1422⟩,⟨(R u43 Z2248 43),(R Z6839 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2993,Z7674,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4632,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1612,Z5743,Z1612,Z1612⟩,⟨(R u113 Z2512 113),(R Z7140 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7836 u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u22 Z1113 22),(R Z5006 u76 76),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1870,(R Z5994 u94 94),Z1870,Z1870⟩,⟨(R Z2676 u84 84),(R Z7444 u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3574⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3866,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1286 90),Z5290,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2081,Z6758,Z2081,Z2081⟩,⟨Z2859,Z7593,Z2859,Z2859⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4392,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1467,Z5549,Z1467,Z1467⟩,⟨(R u109 Z2314 109),Z6856,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3069,(R Z7735 u94 94),Z3069,Z3069⟩⟩,⟨⟨Z958,Z4704,Z958,Z958⟩,⟨(R u16 Z1639 16),Z5766,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2528 49),(R Z7172 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3282⟩,⟨⟨Z1164,(R Z5026 u76 76),Z1164,Z1164⟩,⟨(R u45 Z1892 45),Z6310,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),Z7462,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1190,(R Z5051 u76 76),Z1190,Z1190⟩,⟨(R u70 Z1987 70),Z6438,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2784 u86 86),Z7495,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4092 u76 76),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1361,(R Z5353 u84 84),Z1361,Z1361⟩,⟨Z2176,Z6800,Z2176,Z2176⟩,⟨(R Z2892 u128 128),Z7623,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4528,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,Z5667,Z1523,Z1523⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6879,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u45 Z3115 45),(R Z7780 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1001,(R (R Z4940 u76 76) u84 84),Z1001,Z1001⟩,⟨Z1756,Z5803,Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R Z7402 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3794,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u8 Z1207 8),Z5227,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2044 u111 111),(R Z6586 u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2822 127),(R Z7533 u94 94),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z350 u72 72),Z4220,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1397,(R Z5383 u84 84),Z1397,Z1397⟩,⟨(R u107 Z2232 107),(R Z6820 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2978,(R Z7657 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4578,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1600,Z5713,Z1600,Z1600⟩,⟨(R u49 Z2490 49),Z7101,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3179,Z7797,Z3179,Z3179⟩⟩,⟨⟨(R Z1091 u86 86),(R Z4976 u76 76),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1838,Z5847,Z1838,Z1838⟩,⟨Z2651,Z7421,Z2651,Z2651⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3835,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u86 86),Z5272,(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R (R Z1250 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2062 8),Z6735,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2847,Z7572,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z440 65),(R Z4280 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1432,(R Z5412 u84 84),Z1432,Z1432⟩,⟨(R u43 Z2252 43),Z6844,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7679,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4652,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1616 127),Z5748,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u113 Z2516 113),(R (R Z7144 u94 94) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),Z7844,(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1150,(R Z5010 u76 76),Z1150,Z1150⟩,⟨Z1879,Z6014,Z1879,Z1879⟩,⟨(R Z2680 u84 84),Z7448,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3582⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3875,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1335 90),Z5296,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2089,Z6781,Z2089,Z2089⟩,⟨Z2866,(R Z7598 u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u107 Z551 107),Z4404,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,Z5570,Z1477,Z1477⟩,⟨(R u109 Z2322 109),Z6861,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3075,(R Z7739 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z980,Z4722,Z980,Z980⟩,⟨Z1647,Z5774,Z1647,Z1647⟩,⟨(R u49 Z2532 49),(R Z7206 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3318⟩,⟨⟨Z1173,(R Z5031 u76 76),Z1173,Z1173⟩,⟨(R u109 Z1931 109),Z6322,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u22 Z2743 22),Z7468,(R u22 Z2743 22),(R u22 Z2743 22)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1194,(R Z5196 u84 84),Z1194,Z1194⟩,⟨Z1996,Z6466,Z1996,Z1996⟩,⟨Z2797,Z7506,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z309 8),(R Z4104 u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1369,(R Z5358 u84 84),Z1369,Z1369⟩,⟨Z2202,Z6804,Z2202,Z2202⟩,⟨(R u113 Z2928 113),Z7628,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4538,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1573,Z5682,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7068,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3141 109),(R Z7784 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1005,(R (R Z4945 u76 76) u84 84),Z1005,Z1005⟩,⟨Z1778,Z5812,Z1778,Z1778⟩,⟨(R u113 Z2605 113),Z7407,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3811,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u8 Z1211 8),Z5247,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2049,(R (R Z6599 u94 94) u128 128),Z2049,Z2049⟩,⟨(R u127 Z2830 127),(R Z7537 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u8 Z360 8),Z4234,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1410,(R Z5387 u84 84),Z1410,Z1410⟩,⟨(R u107 Z2239 107),Z6825,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2984,Z7662,Z2984,Z2984⟩⟩,⟨⟨(R u16 Z783 16),Z4592,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1604,Z5720,Z1604,Z1604⟩,⟨(R u49 Z2499 49),Z7114,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3184,(R Z7807 u128 128),Z3184,Z3184⟩⟩,⟨⟨(R u22 Z1097 22),(R Z4994 u76 76),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1851,Z5860,Z1851,Z1851⟩,⟨Z2659,Z7428,Z2659,Z2659⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,Z5279,Z1254,Z1254⟩,⟨Z2066,Z6740,Z2066,Z2066⟩,⟨Z2851,(R Z7577 u128 128),Z2851,Z2851⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4298 u84 84),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1436 u26 26),Z5522,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u107 Z2273 107),(R Z6848 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7684 u128 128),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z883,Z4668,Z883,Z883⟩,⟨Z1625,Z5756,Z1625,Z1625⟩,⟨(R u113 Z2520 113),Z7153,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7850 u128 128),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z1154,(R Z5015 u76 76),Z1154,Z1154⟩,⟨Z1883,Z6154,Z1883,Z1883⟩,⟨(R u49 Z2694 49),(R Z7452 u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3881,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1342 90),Z5305,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2098 u72 72),Z6786,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2872,(R Z7602 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z558 107),Z4416,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1505,Z5579,Z1505,Z1505⟩,⟨(R u109 Z2326 109),Z6866,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3092,Z7764,Z3092,Z3092⟩⟩,⟨⟨(R Z986 u84 84),(R Z4925 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),Z5780,(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2552 113),(R Z7229 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3326⟩,⟨⟨Z1178,(R Z5036 u76 76),Z1178,Z1178⟩,⟨Z1955,(R Z6346 u128 128),Z1955,Z1955⟩,⟨(R u22 Z2754 22),Z7479,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1183,(R Z5042 u76 76),Z1183,Z1183⟩,⟨(R Z1969 u6 6),Z6410,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2771,Z7484,Z2771,Z2771⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4068 u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1353 90),(R Z5331 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6792 u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,Z7608,Z2882,Z2882⟩⟩,⟨⟨(R u16 Z582 16),Z4496,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1513 u94 94),Z5658,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2332 45),Z6871,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3100 u128 128),(R Z7772 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z993,(R Z4930 u76 76),Z993,Z993⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5789,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7257 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,(R Z5203 u84 84),Z1200,Z1200⟩,⟨Z2022,(R Z6490 u128 128),Z2022,Z2022⟩,⟨(R Z2813 u63 63),(R Z7522 u94 94),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z342,(R Z4116 u76 76),Z342,Z342⟩,⟨Z1385,(R Z5374 u84 84),Z1385,Z1385⟩,⟨(R u43 Z2222 43),Z6810,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2958,(R Z7643 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨Z1580,Z5700,Z1580,Z1580⟩,⟨Z2435,Z7077,Z2435,Z2435⟩,⟨(R u109 Z3151 109),(R Z7789 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1014,(R (R Z4950 u76 76) u84 84),Z1014,Z1014⟩,⟨Z1784,Z5828,Z1784,Z1784⟩,⟨Z2628,Z7413,Z2628,Z2628⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1218 8),Z5259,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2055,(R Z6669 u128 128),Z2055,Z2055⟩,⟨Z2840,Z7557,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4258 u84 84),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1419,(R Z5399 u84 84),Z1419,Z1419⟩,⟨(R u43 Z2244 43),Z6834,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2990 90),Z7669,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4612,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1609,Z5734,Z1609,Z1609⟩,⟨(R u113 Z2509 113),(R Z7136 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7832 u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u22 Z1106 22),(R Z5002 u76 76),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1862,Z5903,Z1862,Z1862⟩,⟨Z2668,Z7436,Z2668,Z2668⟩,Z3557⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z1279 u26 26),Z5285,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2077,Z6749,Z2077,Z2077⟩,⟨Z2856,(R Z7588 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z492 78),Z4380,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1452 90),Z5546,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2309 45),(R Z6853 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3063,(R (R Z7704 u94 94) u128 128),Z3063,Z3063⟩⟩,⟨⟨Z936,Z4696,Z936,Z936⟩,⟨(R u16 Z1633 16),Z5763,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2525 49),Z7164,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3279⟩,⟨⟨Z1161,(R Z5023 u76 76),Z1161,Z1161⟩,⟨Z1888,(R Z6230 u128 128),Z1888,Z1888⟩,⟨(R u113 Z2718 113),(R Z7457 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1187,(R Z5047 u76 76),Z1187,Z1187⟩,⟨(R u70 Z1982 70),Z6426,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2781,Z7491,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z237 65),(R Z4084 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5337 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6796,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,Z7619,Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4518,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1517 u94 94),Z5664,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2356 109),Z6875,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3104 u128 128),(R Z7776 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z998,(R Z4934 u76 76),Z998,Z998⟩,⟨Z1752,Z5794,Z1752,Z1752⟩,⟨(R u49 Z2576 49),Z7398,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z5223,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2038,(R Z6574 u94 94),Z2038,Z2038⟩,⟨(R u127 Z2818 127),(R Z7530 u128 128),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z347 u72 72),Z4212,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1393,(R Z5379 u84 84),Z1393,Z1393⟩,⟨(R u107 Z2228 107),Z6814,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2972 u26 26),(R Z7654 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z767,Z4572,Z767,Z767⟩,⟨Z1589,Z5709,Z1589,Z1589⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7086 u94 94),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3171,(R (R Z7793 u94 94) u128 128),Z3171,Z3171⟩⟩,⟨⟨Z1083,(R Z4972 u76 76),Z1083,Z1083⟩,⟨(R u107 Z1819 107),Z5835,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z7418,Z2648,Z2648⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1236,Z5269,Z1236,Z1236⟩,⟨(R u8 Z2059 8),(R Z6710 u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2844,Z7568,Z2844,Z2844⟩⟩,⟨⟨Z406,(R Z4274 u84 84),Z406,Z406⟩,⟨Z1423,(R Z5408 u84 84),Z1423,Z1423⟩,⟨(R u43 Z2249 43),Z6840,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2999,Z7675,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4636,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1613 127),Z5744,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2513 113),(R Z7141 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u127 Z3248 127),Z7837,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),(R Z5007 u76 76),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨Z1873,Z6005,Z1873,Z1873⟩,⟨(R Z2677 u84 84),Z7445,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3575⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨(R u90 Z1287 90),Z5292,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2083,Z6760,Z2083,Z2083⟩,⟨Z2860,Z7595,Z2860,Z2860⟩⟩,⟨⟨(R u90 Z505 90),Z4396,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1468,Z5561,Z1468,Z1468⟩,⟨(R u109 Z2315 109),Z6857,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3070,(R Z7736 u94 94),Z3070,Z3070⟩⟩,⟨⟨Z959,Z4712,Z959,Z959⟩,⟨(R u16 Z1641 16),Z5769,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2529 49),Z7189,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3283⟩,⟨⟨Z1166,(R Z5027 u76 76),Z1166,Z1166⟩,⟨(R u109 Z1918 109),(R Z6313 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),Z7463,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1191,(R Z5052 u76 76),Z1191,Z1191⟩,⟨(R u70 Z1988 70),Z6442,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2785 u86 86),Z7496,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R Z4096 u76 76),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1362,(R Z5354 u84 84),Z1362,Z1362⟩,⟨Z2177,Z6801,Z2177,Z2177⟩,⟨Z2893,Z7625,Z2893,Z2893⟩⟩,⟨⟨(R u109 Z657 109),Z4532,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u22 Z1528 22),Z5668,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2360 109),(R Z6880 u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R Z7781 u94 94) u128 128),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z1002,(R (R Z4942 u76 76) u84 84),Z1002,Z1002⟩,⟨Z1768,Z5807,Z1768,Z1768⟩,⟨(R u113 Z2602 113),Z7403,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1208,Z5230,Z1208,Z1208⟩,⟨(R Z2046 u111 111),(R Z6594 u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2823,(R Z7534 u94 94),Z2823,Z2823⟩⟩,⟨⟨(R Z351 u72 72),Z4224,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1403,(R Z5384 u84 84),Z1403,Z1403⟩,⟨(R u107 Z2233 107),Z6822,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2979 90),(R Z7658 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4580,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1601,Z5714,Z1601,Z1601⟩,⟨(R u49 Z2491 49),Z7103,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3180,Z7798,Z3180,Z3180⟩⟩,⟨⟨(R Z1093 u86 86),(R Z4991 u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1840,Z5850,Z1840,Z1840⟩,⟨Z2652,(R Z7422 u128 128),Z2652,Z2652⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1251 u72 72) u86 86),Z5273,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2063,Z6736,Z2063,Z2063⟩,⟨Z2848,Z7573,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z449 65),(R Z4288 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1433,(R Z5413 u84 84),Z1433,Z1433⟩,⟨(R u107 Z2269 107),Z6845,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3033 107),(R Z7681 u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1617 127),Z5750,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2517 113),Z7146,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z7845 u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1151,(R Z5012 u76 76),Z1151,Z1151⟩,⟨Z1880,Z6110,Z1880,Z1880⟩,⟨Z2681,Z7449,Z2681,Z2681⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3876,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1336 90),Z5298,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2092,Z6783,Z2092,Z2092⟩,⟨Z2867,(R Z7599 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z554 107),Z4408,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1490,Z5572,Z1490,Z1490⟩,⟨(R u109 Z2323 109),(R Z6862 u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3077,(R (R Z7740 u94 94) u128 128),Z3077,Z3077⟩⟩,⟨⟨(R Z983 u84 84),Z4724,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1656,Z5776,Z1656,Z1656⟩,⟨(R u113 Z2549 113),Z7215,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3320⟩,⟨⟨Z1175,(R Z5032 u76 76),Z1175,Z1175⟩,⟨Z1939,Z6326,Z1939,Z1939⟩,⟨Z2748,Z7474,Z2748,Z2748⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1195,(R Z5198 u84 84),Z1195,Z1195⟩,⟨Z2006,Z6470,Z2006,Z2006⟩,⟨(R Z2809 u63 63),Z7507,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4106 u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1371,(R Z5359 u84 84),Z1371,Z1371⟩,⟨Z2203,(R Z6805 u128 128),Z2203,Z2203⟩,⟨Z2942,(R Z7629 u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z664 109),Z4540,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1574,Z5691,Z1574,Z1574⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7069,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7785 u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z1006,(R (R Z4946 u76 76) u84 84),Z1006,Z1006⟩,⟨Z1779,Z5814,Z1779,Z1779⟩,⟨(R u113 Z2614 113),Z7408,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3816,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5248,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2050,(R Z6625 u128 128),Z2050,Z2050⟩,⟨(R u127 Z2831 127),(R (R Z7538 u94 94) u128 128),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4236,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1411,(R Z5388 u84 84),Z1411,Z1411⟩,⟨(R u107 Z2240 107),Z6827,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2985 90),Z7663,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u16 Z784 16),Z4596,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u127 Z1605 127),Z5721,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2505 49),Z7116,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3189,(R Z7814 u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u22 Z1099 22),(R Z4996 u76 76),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1853,Z5863,Z1853,Z1853⟩,⟨Z2660,Z7429,Z2660,Z2660⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1267,Z5280,Z1267,Z1267⟩,⟨(R u8 Z2067 8),Z6742,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2852,Z7583,Z2852,Z2852⟩⟩,⟨⟨(R Z483 u26 26),(R Z4300 u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1439 u26 26),Z5527,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2274 107),(R Z6849 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7686 u128 128),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u22 Z895 22),Z4676,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1626,Z5757,Z1626,Z1626⟩,⟨(R u113 Z2521 113),Z7155,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3275,(R Z7851 u128 128),Z3275,Z3275⟩⟩,⟨⟨Z1155,(R Z5016 u76 76),Z1155,Z1155⟩,⟨Z1884,(R Z6165 u128 128),Z1884,Z1884⟩,⟨(R u113 Z2708 113),(R Z7453 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3609⟩⟩,⟨⟨⟨Z194,(R Z4054 u76 76),Z194,Z194⟩,⟨(R u90 Z1343 90),Z5307,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2099 u72 72),Z6787,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2873,(R Z7603 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R Z559 u76 76),Z4470,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1506,Z5581,Z1506,Z1506⟩,⟨(R u109 Z2327 109),Z6867,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3093,(R Z7765 u128 128),Z3093,Z3093⟩⟩,⟨⟨Z988,(R Z4926 u76 76),Z988,Z988⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z5781,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2553 113),Z7230,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3327⟩,⟨⟨Z1179,(R Z5037 u76 76),Z1179,Z1179⟩,⟨Z1964,Z6350,Z1964,Z1964⟩,⟨Z2755,Z7480,Z2755,Z2755⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1184,(R Z5043 u76 76),Z1184,Z1184⟩,⟨(R u70 Z1973 70),(R Z6414 u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2772,(R Z7485 u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4078 u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5333 u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6793,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,Z7609,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z584 16),Z4500,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1514 u94 94),Z5659,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2334 45),Z6872,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3101 u128 128),(R Z7773 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z995,(R Z4931 u76 76),Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5791,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7260 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1201,(R Z5204 u84 84),Z1201,Z1201⟩,⟨Z2025,Z6518,Z2025,Z2025⟩,⟨(R u127 Z2815 127),Z7526,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z343,(R Z4192 u84 84),Z343,Z343⟩,⟨Z1387,(R Z5375 u84 84),Z1387,Z1387⟩,⟨(R u43 Z2223 43),Z6811,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2968 u26 26),Z7648,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u16 Z732 16),Z4558,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1583,Z5703,Z1583,Z1583⟩,⟨(R u16 Z2455 16),Z7078,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3158,(R (R Z7790 u94 94) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u22 Z1044 22),(R Z4969 u76 76),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u43 Z1789 43),Z5829,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,(R Z7414 u94 94),Z2645,Z2645⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z1219,Z5263,Z1219,Z1219⟩,⟨(R u8 Z2056 8),Z6674,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2841,Z7558,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z372 8),(R Z4266 u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1420,(R Z5403 u84 84),Z1420,Z1420⟩,⟨(R u43 Z2245 43),Z6837,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2991 90),(R Z7672 u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u16 Z796 16),Z4616,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1610,Z5736,Z1610,Z1610⟩,⟨(R u113 Z2510 113),(R Z7138 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7833,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u22 Z1108 22),(R Z5003 u76 76),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1863,Z5970,Z1863,Z1863⟩,⟨Z2671,Z7438,Z2671,Z2671⟩,Z3559⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3862,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u90 Z1281 90),Z5286,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2078,Z6751,Z2078,Z2078⟩,⟨Z2857,Z7591,Z2857,Z2857⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4382,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5547,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2310 45),(R Z6854 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3065,Z7708,Z3065,Z3065⟩⟩,⟨⟨Z941,Z4700,Z941,Z941⟩,⟨(R u16 Z1637 16),Z5764,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2526 49),(R Z7166 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3280⟩,⟨⟨Z1162,(R Z5024 u76 76),Z1162,Z1162⟩,⟨Z1889,Z6298,Z1889,Z1889⟩,⟨(R u113 Z2719 113),(R Z7458 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1188,(R Z5048 u76 76),Z1188,Z1188⟩,⟨(R u70 Z1984 70),Z6430,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2782 u86 86),(R Z7492 u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4086 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5338 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2155,(R Z6797 u94 94),Z2155,Z2155⟩,⟨(R Z2890 u128 128),Z7620,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4520,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1518,Z5665,Z1518,Z1518⟩,⟨(R u109 Z2357 109),Z6876,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,(R Z7777 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z999,(R Z4935 u76 76),Z999,Z999⟩,⟨Z1754,Z5797,Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z7399,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1205 22),Z5224,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2041,(R Z6578 u94 94),Z2041,Z2041⟩,⟨Z2820,(R Z7531 u94 94),Z2820,Z2820⟩⟩,⟨⟨(R Z348 u72 72),Z4214,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1394,(R Z5380 u84 84),Z1394,Z1394⟩,⟨(R u107 Z2229 107),(R Z6817 u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2973,(R Z7655 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4574,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1593,Z5711,Z1593,Z1593⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z7095,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨Z3173,(R (R Z7795 u94 94) u128 128),Z3173,Z3173⟩⟩,⟨⟨(R Z1089 u86 86),(R Z4974 u76 76),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u107 Z1828 107),Z5843,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2649,Z7419,Z2649,Z2649⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),Z5270,(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨Z2060,Z6733,Z2060,Z2060⟩,⟨Z2845,(R Z7569 u94 94),Z2845,Z2845⟩⟩,⟨⟨(R u1 Z414 1),(R Z4276 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R Z5409 u84 84),Z1430,Z1430⟩,⟨(R u43 Z2250 43),Z6842,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3009 43),(R Z7677 u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4640,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1614 127),Z5745,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2514 113),(R Z7142 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u127 Z3252 127),(R Z7839 u128 128),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1148,(R Z5008 u76 76),Z1148,Z1148⟩,⟨Z1875,Z6006,Z1875,Z1875⟩,⟨(R Z2678 u84 84),Z7446,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3577⟩⟩,⟨⟨⟨Z165,Z3873,Z165,Z165⟩,⟨Z1293,Z5293,Z1293,Z1293⟩,⟨Z2086,Z6779,Z2086,Z2086⟩,⟨Z2861,(R Z7596 u128 128),Z2861,Z2861⟩⟩,⟨⟨(R u43 Z522 43),Z4400,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1469,Z5567,Z1469,Z1469⟩,⟨(R u109 Z2316 109),Z6858,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3073,(R Z7737 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z960,Z4714,Z960,Z960⟩,⟨Z1643,Z5770,Z1643,Z1643⟩,⟨(R u49 Z2530 49),Z7190,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3284⟩,⟨⟨Z1167,(R Z5029 u76 76),Z1167,Z1167⟩,⟨(R u109 Z1924 109),(R Z6314 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,Z7464,Z2731,Z2731⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1192,(R Z5054 u76 76),Z1192,Z1192⟩,⟨(R u70 Z1989 70),(R Z6446 u128 128),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2786 u86 86),Z7497,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z300,(R Z4100 u76 76),Z300,Z300⟩,⟨Z1365,(R Z5356 u84 84),Z1365,Z1365⟩,⟨Z2178,Z6802,Z2178,Z2178⟩,⟨(R u49 Z2902 49),(R Z7626 u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z659 109),Z4534,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u22 Z1534 22),Z5669,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6883 u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3137 109),(R Z7782 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1003,(R (R Z4943 u76 76) u84 84),Z1003,Z1003⟩,⟨Z1769,Z5809,Z1769,Z1769⟩,⟨(R u113 Z2603 113),Z7405,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1209 8),Z5232,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2047 u111 111),(R (R Z6597 u94 94) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2827 127),(R Z7535 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4228,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1407,(R Z5385 u84 84),Z1407,Z1407⟩,⟨(R u107 Z2234 107),Z6823,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2982 90),(R (R Z7659 u94 94) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z776 u111 111),Z4582,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 Z1602 127),Z5715,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2495 49),(R Z7109 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3181,Z7803,Z3181,Z3181⟩⟩,⟨⟨Z1094,(R Z4992 u76 76),Z1094,Z1094⟩,⟨Z1849,Z5853,Z1849,Z1849⟩,⟨Z2653,(R Z7425 u94 94),Z2653,Z2653⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5274,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u8 Z2064 8),Z6738,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2849,Z7574,Z2849,Z2849⟩⟩,⟨⟨Z455,(R Z4294 u84 84),Z455,Z455⟩,⟨(R Z1434 u26 26),(R Z5415 u84 84),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2270 107),Z6846,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3035 107),Z7682,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4660,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1618 127),Z5754,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u113 Z2518 113),(R Z7151 u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z7847 u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1152,(R Z5013 u76 76),Z1152,Z1152⟩,⟨Z1881,Z6118,Z1881,Z1881⟩,⟨(R u49 Z2682 49),Z7450,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3586⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3877,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1337 90),Z5303,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2096,(R Z6784 u94 94),Z2096,Z2096⟩,⟨Z2869,(R Z7600 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z556 107),Z4412,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1503,Z5577,Z1503,Z1503⟩,⟨(R u109 Z2324 109),Z6863,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3078,Z7759,Z3078,Z3078⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4921 u76 76) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5777,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2550 113),Z7217,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3322⟩,⟨⟨Z1176,(R Z5033 u76 76),Z1176,Z1176⟩,⟨Z1943,Z6330,Z1943,Z1943⟩,⟨(R u22 Z2749 22),Z7475,(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1196,(R Z5199 u84 84),Z1196,Z1196⟩,⟨Z2018,Z6474,Z2018,Z2018⟩,⟨Z2810,Z7508,Z2810,Z2810⟩⟩,⟨⟨Z320,(R Z4108 u76 76),Z320,Z320⟩,⟨Z1377,(R Z5360 u84 84),Z1377,Z1377⟩,⟨Z2204,Z6806,Z2204,Z2204⟩,⟨Z2946,(R Z7632 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4542,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1575,Z5694,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7070,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7786 u94 94) u128 128),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z1007,(R (R Z4947 u76 76) u84 84),Z1007,Z1007⟩,⟨Z1780,Z5818,Z1780,Z1780⟩,⟨(R u113 Z2616 113),(R Z7410 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5253,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2051,Z6638,Z2051,Z2051⟩,⟨Z2832,Z7541,Z2832,Z2832⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4240,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1412,(R Z5392 u84 84),Z1412,Z1412⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6828 u128 128),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u90 Z2987 90),Z7665,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4600,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1606,Z5722,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z7119 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3201,(R Z7822 u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u22 Z1100 22),(R Z4997 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1856,Z5864,Z1856,Z1856⟩,⟨Z2662,Z7430,Z2662,Z2662⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1275 u26 26),Z5281,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2068 8),Z6743,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2853,Z7584,Z2853,Z2853⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4302 u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),Z5532,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2276 107),(R Z6850 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,Z7693,Z3052,Z3052⟩⟩,⟨⟨(R Z907 u26 26),Z4680,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u16 Z1628 16),Z5758,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2522,Z7158,Z2522,Z2522⟩,Z3276⟩,⟨⟨Z1158,(R Z5017 u76 76),Z1158,Z1158⟩,⟨Z1885,Z6182,Z1885,Z1885⟩,⟨(R u113 Z2712 113),(R Z7454 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4056 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1347 90),Z5308,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2100 u72 72),Z6788,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2876,(R (R Z7604 u94 94) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u16 Z571 16),Z4472,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1507,Z5582,Z1507,Z1507⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6868 u128 128),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3094,(R Z7769 u94 94),Z3094,Z3094⟩⟩,⟨⟨Z990,(R Z4927 u76 76),Z990,Z990⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z5783,(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2554 113),Z7234,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3333⟩,⟨⟨Z1180,(R Z5038 u76 76),Z1180,Z1180⟩,⟨(R Z1965 u6 6),(R Z6366 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2762,Z7481,Z2762,Z2762⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28479 ok28479)
