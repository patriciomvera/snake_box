import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s25363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841536568459288) (lf 57349) (lf 57349)) (node (lf 33538124898317) (lf 123156577386536) (lf 33538124898317) (lf 33538124898317)) (node (lf 5167996939) (lf 129753378816036) (lf 5167996939) (lf 5167996939)) (lf 17114718415)) (node (node (lf 7379454317793767399556) (lf 107214598504502) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879653521) (lf 139651399532616) (lf 11879653521) (lf 11879653521)) (node (lf 679955) (lf 17181802604) (lf 679955) (lf 679955)) (lf 13872496542763149099064)) (node (node (lf 12282159251) (lf 12214992950) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 1008922873085821012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810587) (lf 1153025969620500522) (lf 1810587) (lf 1810587)) (lf 3522847)) (node (node (lf 1026915284316102818) (lf 7379562404179991855128) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197728433) (lf 15570108428) (lf 141300197728433) (lf 141300197728433)) (lf 16443580645) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 1144021518340046878) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846773498580123812) (lf 102266124582956) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928551661581) (lf 107763548586026) (lf 59928551661581) (lf 59928551661581)) (lf 17248886993)) (node (node (lf 1215988393071165446) (lf 109964249989192) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 93696104703966975552176150) (lf 15033401440) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974937) (lf 9002776810074652622884) (lf 974937) (lf 974937)) (lf 14020088513050138345532)) (node (node (lf 972878684850667656) (lf 105562780926016) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 1004403883784994864) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1153025970023153712) (lf 1843421) (lf 1843421)) (lf 3227955)) (node (node (lf 26940786663461) (lf 94568603549726) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 1044926379994693644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 3178861))) (node (node (node (lf 2617319431) (lf 12483584058) (lf 2617319431) (lf 2617319431)) (node (lf 16040583339) (lf 102266795671606) (lf 16040583339) (lf 16040583339)) (node (lf 8191291231262545068174) (lf 17181327410) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528306159701)) (node (node (lf 114908697059465) (lf 1144037463741677664) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136297) (lf 1144014369366966326) (lf 66524279136297) (lf 66524279136297)) (node (lf 1630359) (lf 1153022670682914852) (lf 1630359) (lf 1630359)) (lf 17249067201)) (node (node (lf 12617728148) (lf 139647641436284) (lf 12617728148) (lf 12617728148)) (node (lf 106115691372703) (lf 130851011411976) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 1153052358839484472) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567)) (node (node (lf 57728186064937) (lf 7084369466302363254814) (lf 57728186064937) (lf 57728186064937)) (node (lf 6912860231) (lf 1062950674377408524) (lf 6912860231) (lf 6912860231)) (lf 1049465172316979368) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 15033172035) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686289) (lf 12483231802) (lf 11879686289) (lf 11879686289)) (node (lf 114912858284177) (lf 129755123646526) (lf 114912858284177) (lf 114912858284177)) (lf 8121147495)) (node (node (lf 14295408787) (lf 774706006990356510) (lf 14295408787) (lf 14295408787)) (node (lf 105565532782744) (lf 7600959383852160712768) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564368537) (lf 8560226090190170095654) (lf 14564368537) (lf 14564368537)) (lf 3244301)) (node (node (lf 999903581552427150) (lf 100065759117336) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 1153022668803866632) (lf 1581121) (lf 1581121)) (lf 1990891) (lf 3457359)) (node (node (lf 8560118009301034107016) (lf 927828392710619166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877828) (lf 7231952417295469838350) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68726792233005) (lf 107213927612460)))) (node (node (node (node (lf 1204357) (lf 1144021517937393688) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 6863008542915004121128) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 96768163708966) (lf 13758980235) (lf 13758980235)) (lf 17114718439)) (node (node (lf 2885804043) (lf 878307492936286266) (lf 2885804043) (lf 2885804043)) (node (lf 11289920815357025861650) (lf 13691224140) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1744981) (lf 6789149506826970382372) (lf 1744981) (lf 1744981)) (lf 8389615675)) (node (node (lf 6715326495144419672198) (lf 13691387980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738222026797) (lf 139646433460344) (lf 35738222026797) (lf 35738222026797)) (node (lf 1663131) (lf 1153055656434892842) (lf 1663131) (lf 1663131)) (lf 3326245)) (node (node (lf 1368103) (lf 8265060162915189489688) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 2097164) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906676933) (lf 3490145))) (node (node (node (lf 2483101701) (lf 11544059948) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877965025444) (lf 116559775957036) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 990906280989769924) (lf 17181261866) (lf 990906280989769924) (lf 990906280989769924)) (lf 1153052362330144944)) (node (node (lf 113809185431691) (lf 954875282128011340) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802102669479) (lf 17046683772) (lf 135802102669479) (lf 135802102669479)) (node (lf 679959) (lf 6936768495413189017636) (lf 679959) (lf 679959)) (lf 14093884496544902398014)) (node (node (lf 2080595979) (lf 954873081829687368) (lf 2080595979) (lf 2080595979)) (node (lf 35738356211743) (lf 747672307484426248) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 1153055656837546032) (lf 794719) (lf 794719)) (lf 3506487)) (node (node (lf 31339370061863) (lf 100066161770526) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840344261) (lf 855777391849848844) (lf 125907840344261) (lf 125907840344261)) (lf 1908841) (lf 3285391))) (node (node (node (lf 9597689991) (lf 13423108168) (lf 9597689991) (lf 9597689991)) (node (lf 855780697633505422) (lf 113261912113206) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1712209) (lf 127555697705016) (lf 1712209) (lf 1712209)) (lf 66528306045013)) (node (node (lf 936845489248256136) (lf 711652313672171544) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 66524816023577) (lf 7822284280641524072506) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288981) (lf 1153025969217847332) (lf 6510288981) (lf 6510288981)) (lf 3162371)) (node (node (lf 120958896783508) (lf 8264852997332330070040) (lf 120958896783508) (lf 120958896783508)) (node (lf 140200686117023) (lf 8560027915313891016712) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564942040) (lf 9002866895261339729980) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293509)) (node (node (lf 92919941079177) (lf 7084387480700872769566) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 1071971067906097164) (lf 15503794375) (lf 15503794375)) (lf 7449960491) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 983107) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450153) (lf 112163071557696) (lf 1450153) (lf 1450153)) (node (lf 123709085556937) (lf 114362363281476) (lf 123709085556937) (lf 123709085556937)) (lf 8523800631)) (node (node (lf 14295408773) (lf 11275468840) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115755) (lf 9371846814931498893376) (lf 34638576115755) (lf 34638576115755)) (node (lf 761939) (lf 6789194546121779052586) (lf 761939) (lf 761939)) (lf 3227925)) (node (node (lf 352291) (lf 112160387203096) (lf 352291) (lf 352291)) (node (lf 35738222010417) (lf 9529573388) (lf 35738222010417) (lf 35738222010417)) (lf 1990819) (lf 3375445)) (node (node (lf 12550774955) (lf 1008893186271871006) (lf 12550774955) (lf 12550774955)) (node (lf 114912455598217) (lf 8781695092272004923406) (lf 114912455598217) (lf 114912455598217)) (lf 15906676941) (lf 1597584)))) (node (node (node (node (lf 1204359) (lf 10603749406) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 837761897721184296) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634004080183119200394) (lf 129753513033766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040927409)) (node (node (lf 13624270987) (lf 900827140743299136) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 13825409102) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 1153012775078117412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816699)) (node (node (lf 10330573028832560988180) (lf 1179768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1423172670715281452) (lf 16376389748) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510321749) (lf 7674674293757002055728) (lf 6510321749) (lf 6510321749)) (lf 3326247)) (node (node (lf 12282306727) (lf 1008889887468552216) (lf 12282306727) (lf 12282306727)) (node (lf 581699) (lf 846766893925957644) (lf 581699) (lf 581699)) (lf 15369543845) (lf 3195235))) (node (node (node (lf 4630814725) (lf 94568939716652) (lf 4630814725) (lf 4630814725)) (node (lf 12819243175) (lf 139649520484396) (lf 12819243175) (lf 12819243175)) (node (lf 1062970472298815684) (lf 107763951239216) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 7852679219)) (node (node (lf 10671497359) (lf 112163273277516) (lf 10671497359) (lf 10671497359)) (node (lf 9076626847213796245654) (lf 837769594571014198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 9002803831672416895012) (lf 974871) (lf 974871)) (lf 141304358985967)) (node (node (lf 1302683) (lf 112159850725452) (lf 1302683) (lf 1302683)) (node (lf 69823216705591) (lf 78074452492296) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 8707718987882426777656) (lf 1843423) (lf 1843423)) (lf 3195197)) (node (node (lf 57727112241161) (lf 112160789856286) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 828759092217905164) (lf 117111747289221) (lf 117111747289221)) (lf 13282196222757368004648) (lf 3309941))) (node (node (node (lf 13355835527) (lf 13825761358) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176731336846) (lf 12214829110) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750395977) (lf 104466221613116) (lf 53331750395977) (lf 53331750395977)) (lf 134706416615636)) (node (node (lf 12013707411) (lf 900803498022076440) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719529) (lf 8265060181606887161914) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288969) (lf 8781713118765142343716) (lf 6510288969) (lf 6510288969)) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 94568200896536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 6789149491433807593480) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 1153055658179723332) (lf 1892581) (lf 1892581)) (lf 3408201)) (node (node (lf 97318121808009) (lf 837756400431480862) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 140753863868428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943819) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 1015875) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751766697) (lf 12885884992) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085556881) (lf 134154378182736) (lf 123709085556881) (lf 123709085556881)) (lf 17114783927)) (node (node (lf 3691192343) (lf 92368641392680) (lf 3691192343) (lf 3691192343)) (node (lf 138001528627387) (lf 8265096218100487585864) (lf 138001528627387) (lf 138001528627387)) (node (lf 680011) (lf 9002803834970951778346) (lf 680011) (lf 680011)) (lf 3424537)) (node (node (lf 1400995) (lf 10201530392) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 11006148620) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315726437) (lf 3490133)) (node (node (lf 1417261) (lf 1144001175227432990) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 1153018271562596372) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1957999) (lf 112163273441356)))) (node (node (node (node (lf 1335435) (lf 1008913529518686238) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 1008898683561574440) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551710789) (lf 96768432144426) (lf 59928551710789) (lf 59928551710789)) (lf 15906709713)) (node (node (lf 1206988890263601156) (lf 107215269625920) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 34638441930803) (lf 14228062292) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834406036) (lf 6936741473815424745508) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329366077)) (node (node (lf 119309428007049) (lf 1144014370574942262) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559227) (lf 1004399484933111844) (lf 12953559227) (lf 12953559227)) (node (lf 8389369941) (lf 1153022671488221232) (lf 8389369941) (lf 8389369941)) (lf 3178801)) (node (node (lf 15503646887) (lf 92369580261406) (lf 15503646887) (lf 15503646887)) (node (lf 1613893) (lf 1098968476816801804) (lf 1613893) (lf 1613893)) (lf 7449927719) (lf 3211625))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 11074183301) (lf 11074183301)) (node (lf 16040468623) (lf 837764096744439852) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929465414) (lf 134152230699056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577880243)) (node (node (lf 10671480967) (lf 116561319788628) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558569) (lf 1008906380142968886) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777815) (lf 7674674287159932289060) (lf 1777815) (lf 1777815)) (lf 9445881521099197104318)) (node (node (lf 10671579275) (lf 1144030863249358932) (lf 10671579275) (lf 10671579275)) (node (lf 12953575611) (lf 104462731952136) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 8560226100085774745656) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 31338833158153) (lf 10604183582) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 1062946276330831884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257833) (lf 3424633))) (node (node (node (lf 40134926082057) (lf 14227767363) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369129474381414440) (lf 112162668904506) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123709085573325) (lf 17181409340) (lf 123709085573325) (lf 123709085573325)) (lf 16443539668)) (node (node (lf 46730922074117) (lf 83572548370456) (lf 46730922074117) (lf 46730922074117)) (node (lf 864792845495894168) (lf 1008908579166224442) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973286937) (lf 8560081975002093977638) (lf 5973286937) (lf 5973286937)) (lf 3211529)) (node (node (lf 105014031999119) (lf 7600833261072361553944) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325175) (lf 6789194527430081380360) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 9003074085033454960744) (lf 1876131) (lf 1876131)) (lf 3244363)) (node (node (lf 6789194545579406164104) (lf 9371810767442782191646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874309) (lf 8781388847497343172622) (lf 57729796874309) (lf 57729796874309)) (lf 9224444023324234301610) (lf 3506559))) (node (node (node (lf 6198790635083801870468) (lf 900827140072210486) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12953460909) (lf 116561655005256) (lf 12953460909) (lf 12953460909)) (node (lf 14027399313) (lf 134155988795496) (lf 14027399313) (lf 14027399313)) (lf 13872496543863466164312)) (node (node (lf 10671562903) (lf 900814493138354220) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393259) (lf 9371954907919625748556) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007643) (lf 1153022671085568042) (lf 1007643) (lf 1007643)) (lf 3408159)) (node (node (lf 10773348921001831055364) (lf 819738703387082776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197744829) (lf 12348489740) (lf 141300197744829) (lf 141300197744829)) (lf 7852630117) (lf 3490135)) (node (node (lf 59926672416811) (lf 105564391079976) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 101166076067876) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1958123) (lf 139651064135806))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870333587488792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 11275272232) (lf 59927477723179) (lf 59927477723179)) (node (lf 99740291179273090748661770) (lf 130852890460196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2089199)) (node (node (lf 1138699) (lf 107214598537270) (lf 1138699) (lf 1138699)) (node (lf 12953460881) (lf 116561923440716) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 17181818990) (lf 1745107) (lf 1745107)) (lf 2056315)) (node (node (lf 10671546503) (lf 12483428410) (lf 10671546503) (lf 10671546503)) (node (lf 9224218816401005428890) (lf 123153624793184) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 8560226092389193351210) (lf 1728715) (lf 1728715)) (lf 3195173)) (node (node (lf 8412490009117514285188) (lf 7600959361861928157208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695665) (lf 15838576652) (lf 141300197695665) (lf 141300197695665)) (lf 15638241477) (lf 3375457))) (node (node (node (lf 1089541) (lf 13087604776) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 105564659515436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 127554758180906) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17248886961)) (node (node (lf 1216014782356905990) (lf 109964250021960) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 93696104730989123407757334) (lf 139653010145376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 1153014974101405732) (lf 729111) (lf 729111)) (lf 14020088509751603462204)) (node (node (lf 972878684850651272) (lf 105562780958784) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244535) (lf 140752455172156) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 1153029268558086192) (lf 14832804045) (lf 14832804045)) (lf 3309875)) (node (node (lf 31338833174565) (lf 6862963501421172195358) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 792726996127137804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927) (lf 3342701))) (node (node (node (lf 4764803079) (lf 13087752250) (lf 4764803079) (lf 4764803079)) (node (lf 16040419471) (lf 105565330604086) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297806) (lf 103366441533496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727329415253)) (node (node (lf 96766755192968) (lf 13087244408) (lf 96766755192968) (lf 96766755192968)) (node (lf 66524279136281) (lf 7379562422871689527354) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023575) (lf 8707709969688055742500) (lf 2023575) (lf 2023575)) (lf 141304358772929)) (node (node (lf 14765211796) (lf 86871619387416) (lf 14765211796) (lf 14765211796)) (node (lf 140200686117047) (lf 6125057697579801018376) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 1153055657374416952) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178821)) (node (node (lf 57727649128457) (lf 8264961087021922041886) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302181895) (lf 1062952873400696844) (lf 5302181895) (lf 5302181895)) (lf 7449976939) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (node (lf 1450157) (lf 12483264570) (lf 1450157) (lf 1450157)) (node (lf 15101206735) (lf 130854635290686) (lf 15101206735) (lf 15101206735)) (lf 8121147447)) (node (node (lf 10268876933) (lf 10604380190) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 7822320312737077985344) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 8781695105466144456742) (lf 15101272265) (lf 15101272265)) (lf 3326221)) (node (node (lf 8191210140077751713934) (lf 102264782405656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356260921) (lf 8560226073697495678984) (lf 35738356260921) (lf 35738356260921)) (lf 1925315) (lf 3178833)) (node (node (lf 1400875) (lf 9371873817837565493278) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 8560117990604973473806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13429720636300764741676) (lf 1179683)))) (node (node (node (node (lf 1335429) (lf 774708756708950046) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 819747499211669544) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 101166210285606) (lf 15772278987) (lf 15772278987)) (lf 17248936173)) (node (node (lf 5033287691) (lf 900827140340645946) (lf 5033287691) (lf 5033287691)) (node (lf 133603213631667) (lf 139651667968076) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 7674593222366639472676) (lf 64327135043605) (lf 64327135043605)) (lf 8523833403)) (node (node (lf 1253401) (lf 13825605710) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 12348710968) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056347) (lf 8707664940288851722288) (lf 2056347) (lf 2056347)) (lf 3162407)) (node (node (lf 10847144912192706764834) (lf 8265096191712208519192) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1153027620231119024) (lf 765702099425329164) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676901) (lf 3514795))) (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (node (lf 11879669927) (lf 123156845821996) (lf 11879669927) (lf 11879669927)) (node (lf 1062963875027697860) (lf 101166881374256) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1071986469257216176)) (node (node (lf 87420906365063) (lf 954875284275494988) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010591510958326464662) (lf 7084387493895012302902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778263) (lf 7010555471708161441828) (lf 778263) (lf 778263)) (lf 14093884496544365527102)) (node (node (lf 3959676955) (lf 109960827437128) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956087) (lf 792708304429219848) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 1153055656971763762) (lf 778319) (lf 778319)) (lf 3277113)) (node (node (lf 26940786663433) (lf 102265185058846) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 1062942977795899404) (lf 125908377215173) (lf 125908377215173)) (lf 66527500755017) (lf 3342703))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731369638) (lf 116560447045686) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523156041) (lf 129754720993336) (lf 44535523156041) (lf 44535523156041)) (lf 68727329300565)) (node (node (lf 114361021636744) (lf 774702708455473176) (lf 114361021636744) (lf 114361021636744)) (node (lf 66524279021593) (lf 9371810782835944980538) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385289) (lf 8560226089090658467876) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 14765490324) (lf 711652312061558808) (lf 14765490324) (lf 14765490324)) (node (lf 12819325111) (lf 8781388844198808289288) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564942032) (lf 1153035866433257532) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342661)) (node (node (lf 101716168335497) (lf 7600896314765679738910) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 1071984262045827084) (lf 13490512007) (lf 13490512007)) (lf 15906726091) (lf 3441021))) (node (node (node (lf 84122371432581) (lf 1597560) (lf 84122371432581) (lf 84122371432581)) (node (lf 12953460881) (lf 113262583201856) (lf 12953460881) (lf 12953460881)) (node (lf 14027432137) (lf 129755526299716) (lf 14027432137) (lf 14027432137)) (lf 17114783987)) (node (node (lf 954846693886673028) (lf 864783497096069160) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665754) (lf 9371900858127027437632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761931) (lf 6936768498711723900970) (lf 761931) (lf 761931)) (lf 3293461)) (node (node (lf 417827) (lf 113259898847256) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 828740400519954444) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1597603) (lf 3391829)) (node (node (lf 11611234443) (lf 9371954882630858309662) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 91269397528596) (lf 128106595131529) (lf 128106595131529)) (lf 15906676909) (lf 107214598701110)))) (node (node (node (node (lf 1335431) (lf 13087522846) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 9371810772940340330536) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 130853024677926) (lf 1679437) (lf 1679437)) (lf 17248936145)) (node (node (lf 11476885643) (lf 918841539252813888) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 13825441870) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311307415701) (lf 6494019616045590200356) (lf 119311307415701) (lf 119311307415701)) (lf 16846315707)) (node (node (lf 84628054252196339615170568) (lf 1179772) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1423205656265465914) (lf 2097235) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321741) (lf 8560118009296671146032) (lf 6510321741) (lf 6510321741)) (lf 3162411)) (node (node (lf 15503532199) (lf 9371954879332323426328) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 855774093314916364) (lf 1614019) (lf 1614019)) (lf 7449944167) (lf 3228003))) (node (node (node (lf 10000343173) (lf 107213927415852) (lf 10000343173) (lf 10000343173)) (node (lf 11879637135) (lf 6863008545114027376684) (lf 11879637135) (lf 11879637135)) (node (lf 44535523106831) (lf 127555160834096) (lf 44535523106831) (lf 44535523106831)) (lf 16577896691)) (node (node (lf 113810124972175) (lf 1144026468625399884) (lf 113810124972175) (lf 113810124972175)) (node (lf 9076653869361651826838) (lf 9371783759039157452854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 1153018272636338212) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304358953199)) (node (node (lf 1269907) (lf 1144026465202847820) (lf 1269907) (lf 1269907)) (node (lf 69823216705567) (lf 91268592222216) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 9002866893062316474424) (lf 1827023) (lf 1827023)) (lf 3244349)) (node (node (lf 31339370061861) (lf 113260301500446) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167502018) (lf 846773490995822604) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282128667113555558440) (lf 3252619))) (node (node (node (lf 11208417415) (lf 13826023502) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176328683662) (lf 139650191573046) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1513254010252525640) (lf 114361826410556) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 16443654372)) (node (node (lf 12013723795) (lf 918817896531591192) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 918836586618650682) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120967257) (lf 9003074047650059616292) (lf 8120967257) (lf 8120967257)) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 6715389545532692463640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325179) (lf 8560036922513145774088) (lf 17114325179) (lf 17114325179)) (node (lf 1925349) (lf 8707908152260916215888) (lf 1925349) (lf 1925349)) (lf 3424585)) (node (node (lf 128104984289445) (lf 9371783745845017919518) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 90169483231246) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 3408255))) (node (node (node (lf 110511187435657) (lf 1597564) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390276241) (lf 12885917760) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027432081) (lf 17181573200) (lf 14027432081) (lf 14027432081)) (lf 16577781943)) (node (node (lf 2080563219) (lf 92368641425448) (lf 2080563219) (lf 2080563219)) (node (lf 103916399648939) (lf 1144024264971616328) (lf 103916399648939) (lf 103916399648939)) (node (lf 679963) (lf 1153018273038991402) (lf 679963) (lf 679963)) (lf 3490073)) (node (node (lf 1466531) (lf 10201563160) (lf 1466531) (lf 1466531)) (node (lf 1441187618913452080) (lf 11140382732) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7852597349) (lf 3359063)) (node (node (lf 26941055131685) (lf 94569274638376) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 91270471270436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1648386740300103782) (lf 123158389719136)))) (node (node (node (node (lf 1597579) (lf 107212987891742) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 1144006672785539112) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162629) (lf 97867943788586) (lf 59928820162629) (lf 59928820162629)) (lf 17248919761)) (node (node (lf 1171471) (lf 918844288233209928) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 14228095060) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 7010528450110397169700) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088513050675347548)) (node (node (lf 828746454143238280) (lf 927843787484020794) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685107373) (lf 1004403882979688484) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 8707709976285125509168) (lf 8389369933) (lf 8389369933)) (lf 3211569)) (node (node (lf 127005875298439) (lf 7084306415907579953182) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 140748494503948) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375) (lf 3228009))) (node (node (node (lf 13221666949) (lf 12214362166) (lf 13221666949) (lf 13221666949)) (node (lf 11476983951) (lf 927836089292013612) (lf 11476983951) (lf 11476983951)) (node (lf 100948774286038799349235726) (lf 17181311024) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846315699)) (node (node (lf 13892837519) (lf 1144030866671910996) (lf 13892837519) (lf 13892837519)) (node (lf 35737953558553) (lf 1008906380411404342) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 8560118002699601379364) (lf 2023635) (lf 2023635)) (lf 9445881518900173848766)) (node (node (lf 12550660251) (lf 123154967003232) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 114358336749576) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 8707908139066776682552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)) (node (node (lf 57728185999397) (lf 10604216350) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 1098975073886666764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241481) (lf 3449251))) (node (node (node (lf 9740061028098481635332) (lf 14228676692) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 167129056116776) (lf 113262180548666) (lf 167129056116776) (lf 167129056116776)) (node (lf 14027448525) (lf 107764890763326) (lf 14027448525) (lf 14027448525)) (lf 2023543)) (node (node (lf 1243006692703223812) (lf 83572548403224) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105565532897448) (lf 1008908579434659898) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901657) (lf 1153018272770555942) (lf 8120901657) (lf 8120901657)) (lf 3293449)) (node (node (lf 999886538786652302) (lf 7822194189957278826520) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200551833759) (lf 8560081958509419560968) (lf 140200551833759) (lf 140200551833759)) (lf 1925351) (lf 3391821)) (node (node (lf 8560118009301034123428) (lf 7600959365160463040542) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120437257) (lf 8560036925811680657422) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 3539327))) (node (node (node (lf 7379382255801213173892) (lf 918841538581725238) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686289) (lf 123158724870216) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 17181769832) (lf 15101206673) (lf 15101206673)) (lf 13872496543863466164280)) (node (node (lf 10268893319) (lf 918828891647868972) (lf 10268893319) (lf 10268893319)) (node (lf 7010609527555859234970) (lf 112158508515404) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608356753915930) (lf 8707709972986590625834) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440927)) (node (node (lf 10773348923200854310916) (lf 9371765728147973521432) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744825) (lf 12616957964) (lf 141300197744825) (lf 141300197744825)) (lf 7315693637) (lf 3359067)) (node (node (lf 33538124898341) (lf 109962437656616) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 103365099356196) (lf 1663051) (lf 1663051)) (lf 17114718439) (lf 774708756306296856))))) (node (node (node (node (node (lf 1106053) (lf 107212585238552) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 11275305000) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 17181212708) (lf 13893214411) (lf 13893214411)) (lf 1958095)) (node (node (lf 1006739467) (lf 1144021519950659638) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 17181868148) (lf 1728707) (lf 1728707)) (lf 8523849851)) (node (node (lf 12282224791) (lf 12886081600) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 1144037459111116896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 8781695107665167712298) (lf 1728667) (lf 1728667)) (lf 3227941)) (node (node (lf 1026913085091496068) (lf 7822320290746845429784) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 869299194305118384) (lf 15972810764) (lf 869299194305118384) (lf 869299194305118384)) (lf 15638241445) (lf 3408225))) (node (node (node (lf 872488965) (lf 1008913530189774888) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 109962706092076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344237589254090412032012) (lf 129753781469226) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15638077617)) (node (node (lf 87420906365067) (lf 1144024269602144328) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107957927) (lf 1015928) (lf 101717107957927) (lf 101717107957927)) (node (lf 680007) (lf 6567833613938326896676) (lf 680007) (lf 680007)) (lf 2089087)) (node (node (lf 1269787) (lf 1144019868133081152) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 140750642372676) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810645) (lf 9003074054247129382960) (lf 1810645) (lf 1810645)) (lf 3359031)) (node (node (lf 22542605918217) (lf 7600833264370896437278) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 828755793682972684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15503777959) (lf 3162479))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 16040386703) (lf 109963377180726) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 104465953177656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727597867109)) (node (node (lf 114358941237384) (lf 139651063988344) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953443865) (lf 7527136375461634375738) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002143725928598) (lf 1153024869706203172) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17248821441)) (node (node (lf 120958896783508) (lf 6862900447727854010392) (lf 120958896783508) (lf 120958896783508)) (node (lf 12953575583) (lf 6493992579054663139336) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005191888) (lf 7674701321951836094524) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195205)) (node (node (lf 57728185999369) (lf 819742001921966110) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217785703672605851654) (lf 140750105313292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742763) (lf 3375485))) (node (node (node (lf 110510650499207) (lf 983075) (lf 110510650499207) (lf 110510650499207)) (node (lf 12953460905) (lf 139650460008506) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573265) (lf 134153170223166) (lf 123709085573265) (lf 123709085573265)) (lf 8523800691)) (node (node (lf 14295441557) (lf 86871083253790) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399027) (lf 900825486644019264) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272217) (lf 1153051258119880742) (lf 15101272217) (lf 15101272217)) (lf 3162383)) (node (node (lf 303139) (lf 105563317338136) (lf 303139) (lf 303139)) (node (lf 35738356260913) (lf 8781695088973470040072) (lf 35738356260913) (lf 35738356260913)) (lf 1925283) (lf 3244369)) (node (node (lf 10994736873683535806474) (lf 8265096195010743402526) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877768) (lf 8707691943194918322190) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726093) (lf 1335440)))) (node (node (node (node (lf 1597573) (lf 10603487262) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 9371765736944066543656) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 107763280150566) (lf 13893197963) (lf 13893197963)) (lf 16040960209)) (node (node (lf 5033517067) (lf 954870335869190202) (lf 5033517067) (lf 5033517067)) (node (lf 837769598262853778) (lf 116562057658446) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632900) (lf 8560036937906308562980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114816755)) (node (node (lf 31337759285257) (lf 14228258900) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860077) (lf 13959323728) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956932425629850) (lf 7010591507102250238000) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211559)) (node (node (lf 10847144904496058220550) (lf 954846691940007960) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1153027620096901296) (lf 792723697592205324) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16443547845) (lf 3539297))) (node (node (node (lf 2483200005) (lf 837764099630121004) (lf 2483200005) (lf 2483200005)) (node (lf 12819243179) (lf 11543707692) (lf 12819243179) (lf 12819243179)) (node (lf 1062970472298815690) (lf 103365904662576) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1153052362329948336)) (node (node (lf 9731956871) (lf 1008918479804039244) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 7600896327959819272246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 8560081973902582349860) (lf 974919) (lf 974919)) (lf 14093884494345342271550)) (node (node (lf 3959644179) (lf 109960827469896) (lf 3959644179) (lf 3959644179)) (node (lf 69823350956063) (lf 828737101985054728) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 7010609525898806263864) (lf 1040479) (lf 1040479)) (lf 3359035)) (node (node (lf 57727649128487) (lf 105563719991326) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111478853765) (lf 1098971775351734284) (lf 117111478853765) (lf 117111478853765)) (lf 66527500738633) (lf 3482023))) (node (node (node (lf 10134610055) (lf 13690830883) (lf 10134610055) (lf 10134610055)) (node (lf 1071953479747289230) (lf 123157516910646) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412365) (lf 134152767569976) (lf 53331750412365) (lf 53331750412365)) (lf 13724918087124272316500)) (node (node (lf 3422724115) (lf 10201727000) (lf 3422724115) (lf 3422724115)) (node (lf 11511056563710617518104) (lf 900822188109135930) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8120901717) (lf 8781587017975575740452) (lf 8120901717) (lf 8120901717)) (lf 3252619)) (node (node (lf 1302559) (lf 92369177608216) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 1153011673687425032) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564909264) (lf 1153055657642852412) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293511)) (node (node (lf 128104447402121) (lf 7822257243650597011486) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503843527) (lf 1071986461069115404) (lf 15503843527) (lf 15503843527)) (lf 15906726059) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 1015843) (lf 92918464454789) (lf 92918464454789)) (node (lf 1581233) (lf 116561118134336) (lf 1581233) (lf 1581233)) (node (lf 114912724066449) (lf 134153572876356) (lf 114912724066449) (lf 114912724066449)) (lf 16577880247)) (node (node (lf 1237015) (lf 927833891879370792) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 105561438748736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007709) (lf 7010555475006696325162) (lf 1007709) (lf 1007709)) (lf 3375385)) (node (node (lf 1351843) (lf 116558433779736) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 1071934784021839884) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 8929278100447367282850) (lf 3424597)) (node (node (lf 15772115115) (lf 86869741076510) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035209) (lf 93468420816916) (lf 128107132035209) (lf 128107132035209)) (lf 15906480301) (lf 107215269789760)))) (node (node (node (node (lf 1597575) (lf 918841536971112478) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 8265060171711282511912) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388921925) (lf 134151559610406) (lf 44535388921925) (lf 44535388921925)) (lf 17248936113)) (node (node (lf 13624500363) (lf 954870336271843392) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 139651802185806) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406084) (lf 6567806592340562624548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846250171)) (node (node (lf 10330573028832560988168) (lf 17046831230) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1423205656064114732) (lf 2097375) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 8389402717) (lf 8707691961886615994416) (lf 8389402717) (lf 8389402717)) (lf 3195179)) (node (node (lf 100616656707719) (lf 83571206193176) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 1062939679260966924) (lf 1630403) (lf 1630403)) (lf 7047274567) (lf 3309923))) (node (node (node (lf 11074084997) (lf 1144021519279570988) (lf 11074084997) (lf 11074084997)) (node (lf 16040468647) (lf 819749698234925100) (lf 16040468647) (lf 16040468647)) (node (lf 61028331806735) (lf 129754184122416) (lf 61028331806735) (lf 61028331806735)) (lf 16846332147)) (node (node (lf 13892722831) (lf 1008922877850550356) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 9371810780636921724982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 8707664933691781955620) (lf 1777863) (lf 1777863)) (lf 9445881521099734106334)) (node (node (lf 1269899) (lf 954876380364570702) (lf 1269899) (lf 1269899)) (node (lf 69823216672799) (lf 93467615510536) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 1153025970560024632) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 26940786647049) (lf 116558836432926) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 855780690384781324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 108807751456828358694338600) (lf 3375481))) (node (node (node (lf 13356032135) (lf 14227767331) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076936) (lf 129754989428796) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443654356)) (node (node (lf 7748434236364146507923) (lf 927825095786348568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107875993) (lf 927843785873408058) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288921) (lf 1153051257985663012) (lf 6510288921) (lf 6510288921)) (lf 3547567)) (node (node (lf 10551960982613777367054) (lf 6862963498122637312024) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866527) (lf 8781397851398063046664) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990885) (lf 8781695128555888640080) (lf 1990885) (lf 1990885)) (lf 3457353)) (node (node (lf 101716168319113) (lf 7822284265248361283614) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 6789140487533087719438) (lf 57729796874311) (lf 57729796874311)) (lf 16846250155) (lf 3441023))) (node (node (node (lf 110512261177481) (lf 17046986878) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686313) (lf 139650862661696) (lf 11879686313) (lf 11879686313)) (node (lf 15101206729) (lf 129757942218856) (lf 15101206729) (lf 15101206729)) (lf 1144050111280365750)) (node (node (lf 3691241495) (lf 1144006673993547816) (lf 3691241495) (lf 3691241495)) (node (lf 138001394393267) (lf 954875279242330188) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007691) (lf 8707664936990316838954) (lf 1007691) (lf 1007691)) (lf 3522841)) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 11408850956) (lf 106115691421881) (lf 106115691421881)) (lf 7047258181) (lf 3424599)) (node (node (lf 33538393350187) (lf 100066832859176) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262138234951729288) (lf 93469494558756) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1648378493627318350) (lf 13087408248)))) (node (node (node (node (lf 1335443) (lf 89620801880094) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 1144006672785571880) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 101166478721066) (lf 44535388872717) (lf 44535388872717)) (lf 17248919729)) (node (node (lf 43432789794827) (lf 927851487487967304) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638441930791) (lf 139652204838996) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 8707628904894762926116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020088513050675347516)) (node (node (lf 972861642219094152) (lf 102264246075450) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 1004399485067329574) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1153024870511509552) (lf 15101305045) (lf 15101305045)) (lf 3162419)) (node (node (lf 8486322021408760414342) (lf 8264898036627138740254) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 792724797103849484) (lf 55531042086981) (lf 55531042086981)) (lf 15638257863) (lf 3309929))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (node (lf 16040419495) (lf 9371900847131911159852) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717199) (lf 101167015591986) (lf 131405532717199) (lf 131405532717199)) (lf 2007157)) (node (node (lf 7600770206283894702214) (lf 123158389522528) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524816023607) (lf 9371954895824997842998) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728663) (lf 8707691955289546227748) (lf 1728663) (lf 1728663)) (lf 9408965512754617893054)) (node (node (lf 12684845205) (lf 9664692344) (lf 12684845205) (lf 12684845205)) (node (lf 140200686117051) (lf 127552476479496) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 8781695115361749106744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506497)) (node (node (lf 57727112224777) (lf 139648580960286) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 140749299908620) (lf 1630279) (lf 1630279)) (lf 15638241449) (lf 3506553))) (node (node (node (lf 9740205152082650513412) (lf 15033172003) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879686313) (lf 116560715481146) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 114361960628286) (lf 114912858316945) (lf 114912858316945)) (lf 8121147507)) (node (node (lf 1243039678052057092) (lf 1143997877900525592) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105565532897432) (lf 1144016568390189114) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272277) (lf 8560118003799113007142) (lf 15101272277) (lf 15101272277)) (lf 3326217)) (node (node (lf 999903581552459926) (lf 774702706844860440) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 1153018270757289992) (lf 17114325151) (lf 17114325151)) (lf 1990887) (lf 3457357)) (node (node (lf 8560081976655523119240) (lf 9371846796239801221150) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 6789167509130851991566) (lf 57729259970569) (lf 57729259970569)) (lf 68726792478797) (lf 107212585435160))) (node (node (node (lf 7379454317793297612932) (lf 954870335600754742) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751733905) (lf 13422755912) (lf 106114751733905) (lf 106114751733905)) (node (lf 696403) (lf 130857722298476) (lf 696403) (lf 696403)) (lf 13872496543863466033208)) (node (node (lf 12282175639) (lf 94567664648236) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 1144027563506466894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810635) (lf 1153024870108856362) (lf 1810635) (lf 1810635)) (lf 3473695)) (node (node (lf 125905692598437) (lf 8264979098121896673304) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171377) (lf 12751192076) (lf 106115557171377) (lf 106115557171377)) (lf 7315693605) (lf 3391835)) (node (node (lf 24741897609229) (lf 112161460944936) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 104464611000356) (lf 5302231115) (lf 5302231115)) (lf 16040911055) (lf 10939990040))))) (node (node (node (node (node (lf 1138821) (lf 107212585271320) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 139649252048936) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772262603) (lf 93469628776486) (lf 15772262603) (lf 15772262603)) (lf 17114718443)) (node (node (lf 2885787659) (lf 864793393975787578) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 13691191372) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728659) (lf 6494001601647080685604) (lf 1728659) (lf 1728659)) (lf 8389615723)) (node (node (lf 12282159239) (lf 13422952520) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 1144037459111149664) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 9003074050948594499626) (lf 2056395) (lf 2056395)) (lf 3309861)) (node (node (lf 1026915284114751620) (lf 9371846792941266337816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9445602264933595545776) (lf 16375513100) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16443613413) (lf 3440993))) (node (node (node (lf 1409359877) (lf 107213659013160) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877965025450) (lf 112161729380396) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8707854109071898132676) (lf 134151828045866) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17248690353)) (node (node (lf 9731956875) (lf 927853686511222860) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 17046683768) (lf 101717107859607) (lf 101717107859607)) (node (lf 974931) (lf 6789194542823244169252) (lf 974931) (lf 974931)) (lf 14093884496544902529118)) (node (node (lf 2080595987) (lf 927851484065415240) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956091) (lf 9126903816) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810637) (lf 1153051258790969392) (lf 1810637) (lf 1810637)) (lf 3424567)) (node (node (lf 57727112241189) (lf 9371720695450234617886) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 846770192460890124) (lf 117111747322053) (lf 117111747322053)) (lf 9076870068535266164902) (lf 3211631))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (node (lf 16040583311) (lf 112162400469046) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 114361557975096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867093)) (node (node (lf 114361021636750) (lf 139651063988348) (lf 114361021636750) (lf 114361021636750)) (node (lf 66524816023593) (lf 7600923351756606799930) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 8707718976887310499876) (lf 1777753) (lf 1777753)) (lf 141304291655872)) (node (node (lf 14765490330) (lf 7822131139562495524888) (lf 14765490330) (lf 14765490330)) (node (lf 17114341567) (lf 6789140484234552836104) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 8707718990081450033212) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227973)) (node (node (lf 97318121824421) (lf 9371765731446508404766) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 140750239547404) (lf 13893181639) (lf 13893181639)) (lf 7449960523) (lf 3391869))) (node (node (node (lf 92919001325703) (lf 1335416) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879653521) (lf 109964048269376) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 17181425726) (lf 14027448465) (lf 14027448465)) (lf 8523800679)) (node (node (lf 117108257235077) (lf 1144001176435408926) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638710399003) (lf 900825486912454720) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564270233) (lf 6567833617236861780010) (lf 14564270233) (lf 14564270233)) (lf 3178773)) (node (node (lf 319523) (lf 109961363914776) (lf 319523) (lf 319523)) (node (lf 35738356228145) (lf 1153049057083326472) (lf 35738356228145) (lf 35738356228145)) (lf 1990851) (lf 3342673)) (node (node (lf 10994736881380117200906) (lf 1008893186003435550) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455614601) (lf 8707908115977032499214) (lf 114912455614601) (lf 114912455614601)) (lf 15906726061) (lf 1179715)))) (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (node (lf 59927477755949) (lf 7084387486198430908456) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772246155) (lf 127554489745446) (lf 15772246155) (lf 15772246155)) (lf 17248936169)) (node (node (lf 11476787339) (lf 107214866972730) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 123159127523406) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762089264516544363790356) (lf 8781397866791225835556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816747)) (node (node (lf 10330573011789929414664) (lf 15033565280) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723839311917) (lf 16376291444) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810525) (lf 7231952435987167510576) (lf 1810525) (lf 1810525)) (lf 3260711)) (node (node (lf 88859811120682653817520134) (lf 9371900836136794882072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 828752495148040204) (lf 565315) (lf 565315)) (lf 16443547813) (lf 3162467))) (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 11879669903) (lf 11543740460) (lf 11879669903) (lf 11879669903)) (node (lf 1062970472097464516) (lf 104465416306736) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1153052362061512880)) (node (node (lf 113809185431687) (lf 112163273244748) (lf 113809185431687) (lf 113809185431687)) (node (lf 9076653869361651925142) (lf 8264979114614571089974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 8707655926492527198244) (lf 581655) (lf 581655)) (lf 115457101795695841518534718)) (node (node (lf 3959644171) (lf 1144024266179592264) (lf 3959644171) (lf 3959644171)) (node (lf 34638576148511) (lf 1044909887320064008) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 9002857885863061717048) (lf 778271) (lf 778271)) (lf 3391803)) (node (node (lf 57728185999399) (lf 109961766567966) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 140748897206284) (lf 125908377247941) (lf 125908377247941)) (lf 66527500509225) (lf 3178869))) (node (node (node (lf 11208351879) (lf 13691805772) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731369614) (lf 12214796342) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412361) (lf 17181376568) (lf 53331750412361) (lf 53331750412361)) (lf 13724936101522781798484)) (node (node (lf 10134659219) (lf 864774701003046936) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242404392) (lf 900822188377571386) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973385241) (lf 8781695104366632828964) (lf 5973385241) (lf 5973385241)) (lf 3293443)) (node (node (lf 10551960965571011592206) (lf 6862945483724127797272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866551) (lf 6494001586253917896712) (lf 140200551866551) (lf 140200551866551)) (node (lf 106994141370981130044981282) (lf 1153055657777070142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375433)) (node (node (lf 101716705222821) (lf 8264979101420431556638) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893165191) (lf 140753326931980) (lf 13893165191) (lf 13893165191)) (lf 16846282987) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 1335420) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450129) (lf 123158187999296) (lf 1450129) (lf 1450129)) (node (lf 15101206733) (lf 17181474884) (lf 15101206733) (lf 15101206733)) (lf 17114783975)) (node (node (lf 2080579607) (lf 954855489643642920) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559979) (lf 9371873840927309676616) (lf 105016045559979) (lf 105016045559979)) (node (lf 761883) (lf 8707655929791062081578) (lf 761883) (lf 761883)) (lf 3408153)) (node (node (lf 1368227) (lf 123155503644696) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 9932275724) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1876069) (lf 3473749)) (node (node (lf 8633913990596238000266) (lf 1144001175227400222) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 129752305074196) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1067481769849749676) (lf 109964250185800)))) (node (node (node (node (lf 1204363) (lf 954870333990141982) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 954855488033030184) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162635) (lf 17181229094) (lf 59928820162635) (lf 59928820162635)) (lf 17248919785)) (node (node (lf 909820593553129611) (lf 107215269593152) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 6789167521225479897124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144052310303654074)) (node (node (lf 101715094446217) (lf 100065222819894) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557187757) (lf 1004393987374891044) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241820749) (lf 9002839867066505691184) (lf 6241820749) (lf 6241820749)) (lf 3244331)) (node (node (lf 12282290311) (lf 1143997876692549656) (lf 12282290311) (lf 12282290311)) (node (lf 1663171) (lf 1071946878649925644) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 3178857))) (node (node (node (lf 13221568645) (lf 12214255651) (lf 13221568645) (lf 13221568645)) (node (lf 12819243151) (lf 9371765739143089799212) (lf 12819243151) (lf 12819243151)) (node (lf 61028197556239) (lf 130853695766576) (lf 61028197556239) (lf 61028197556239)) (lf 16443662515)) (node (node (lf 10671480971) (lf 116561319755860) (lf 10671480971) (lf 10671480971)) (node (lf 1515577) (lf 8265060179407863906358) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 7010591500505180471332) (lf 2023641) (lf 2023641)) (lf 9445881521099733975230)) (node (node (lf 1532059) (lf 116557897236564) (lf 1532059) (lf 1532059)) (node (lf 106115691405495) (lf 96766150443016) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826975) (lf 8560172056890246201400) (lf 1826975) (lf 1826975)) (lf 3375425)) (node (node (lf 57727649128485) (lf 123155906297886) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 1044931877552914444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257865) (lf 3408249))) (node (node (node (lf 1122313) (lf 14228414548) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 109963645616186) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791060552) (lf 134153036005436) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 134706416615636)) (node (node (lf 1220629) (lf 954846693550620696) (lf 1220629) (lf 1220629)) (node (lf 106115288604825) (lf 954865383637680186) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120901705) (lf 6789194543922755797030) (lf 8120901705) (lf 8120901705)) (lf 3178761)) (node (node (lf 86441664369572064459407374) (lf 7379472332187444281368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 1153012773199069192) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 8781713156148537688168) (lf 1876163) (lf 1876163)) (lf 3539273)) (node (node (lf 128104447385737) (lf 864777998195752990) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 8560027918612425900046) (lf 57729259986953) (lf 57729259986953)) (lf 15772246187) (lf 3473791))) (node (node (node (lf 110512261243017) (lf 17047249022) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766673) (lf 112163608428616) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 130857453863016) (lf 123709085524113) (lf 123709085524113)) (lf 66528306077753)) (node (node (lf 10268893331) (lf 11543904300) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 1008918475039309900) (lf 103916399583387) (lf 103916399583387)) (node (lf 614427) (lf 8707691958588081111082) (lf 614427) (lf 614427)) (lf 3359007)) (node (node (lf 88255274378863047984037892) (lf 8264961083723387158552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691421873) (lf 11811553292) (lf 106115691421873) (lf 106115691421873)) (lf 7047258149) (lf 3473751)) (node (node (lf 26941055131661) (lf 102265856147496) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769480) (lf 96768029491236) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17114718443) (lf 13087408252)))) (node (node (node (node (lf 1597587) (lf 107212987924510) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 100067101294636) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 103365502009386) (lf 59928820162573) (lf 59928820162573)) (lf 15906513073)) (node (node (lf 43432789794823) (lf 1008916280780783688) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407855638) (lf 15033368672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729171) (lf 8781415881189735350308) (lf 729171) (lf 729171)) (lf 14020088513050675216444)) (node (node (lf 972878684850667668) (lf 900825488254632000) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565801365676) (lf 1004403883113906214) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101305037) (lf 8707718983484380266544) (lf 15101305037) (lf 15101305037)) (lf 3195187)) (node (node (lf 1384489) (lf 756691606870229022) (lf 1384489) (lf 1384489)) (node (lf 46734412128261) (lf 828753594659684364) (lf 46734412128261) (lf 46734412128261)) (lf 15638257831) (lf 3342697))) (node (node (node (lf 1006706695) (lf 12482723875) (lf 1006706695) (lf 1006706695)) (node (lf 12819193999) (lf 1144008871808794668) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297862) (lf 129754318340146) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727597867123)) (node (node (lf 97316511015049) (lf 123158389555296) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772715033) (lf 100063880609846) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023623) (lf 9002839860469435924516) (lf 2023623) (lf 2023623)) (lf 17249067233)) (node (node (lf 14832607381) (lf 139647641436280) (lf 14832607381) (lf 14832607381)) (node (lf 12953575607) (lf 129751499767816) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 9003056044246666379320) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522881)) (node (node (lf 31339370061833) (lf 6863008537417445982238) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 855785088431357964) (lf 5302198343) (lf 5302198343)) (lf 15638012073) (lf 3539321))) (node (node (node (lf 79791760605869319544422404) (lf 15033720928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12953460909) (lf 123157785346106) (lf 12953460909) (lf 12953460909)) (node (lf 14027448521) (lf 127556100358206) (lf 14027448521) (lf 14027448521)) (lf 8523817079)) (node (node (lf 10268876947) (lf 756691608480841758) (lf 10268876947) (lf 10268876947)) (node (lf 101717040758936) (lf 1144016568390221882) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564368585) (lf 1153022670817132582) (lf 14564368585) (lf 14564368585)) (lf 3195149)) (node (node (lf 999903581552459918) (lf 9371720692151699734552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371810785588751548574) (lf 8707691939896383438856) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1892547) (lf 3359055)) (node (node (lf 8560118009301034123400) (lf 918821193455861790) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 8560054940210190172174) (lf 57729796874249) (lf 57729796874249)) (lf 68726792429645) (lf 107212988088350))) (node (node (node (lf 7379454317793767399558) (lf 1008913531129298998) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953460905) (lf 13422788680) (lf 12953460905) (lf 12953460905)) (node (lf 680003) (lf 134156257230956) (lf 680003) (lf 680003)) (lf 13872496543862660726840)) (node (node (lf 10671546515) (lf 1144008873016803372) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 1008922872817385556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056413) (lf 8707718980185845383210) (lf 2056413) (lf 2056413)) (lf 3490079)) (node (node (lf 774711505958748292) (lf 837753101896597528) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 141300197728441) (lf 13153894412) (lf 141300197728441) (lf 141300197728441)) (lf 15906709733) (lf 3440987)) (node (node (lf 59926403964965) (lf 116559507521576) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181279307) (lf 127554355527716) (lf 7181279307) (lf 7181279307)) (lf 1958119) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p25363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xccc17bc52d05ed3a0e26d8e829d1339ac33e4deb8a5a37aa743c537020a04ec0b14e858ce214d41a786910c061af272ac5290a2a1a1472a46f78dee1f3c0a884f90d513a0e0888db10cf90ab63e487b685570aac26182ac9d0303bc6e742f785ee054273fc0e501fa138408f4e7d89fe140417f4e7b88fa191c2484def8a6e37ba73cc30b06d936ce1a78db29cef197c1938dea9ceb05446e083709ce736fc1b74e7180e635f2737c5310d8a394a736cd7f028539ae6bc87b69cd301ac03080209ccf197c6ea4dc78a52134c28a8dc69b37120c6cd4e65868e0e12397c7c90e5d398e23e839b09191c963e887249cc31edc33e4df58a4a37d2303c6071cb5397e1a38c669c0f381c08d4e5d9bf61ed23b9c7d10ee612ca72dc66b0cde15b2711c5351c620d2426186b68e830ca43a08e229b33120c6cc4de789f237ca2a2c53108ea138c2a247418dee0c2c6f3473f8e821cfa6fbc7370dda0db408883071bed38063c4830b1c011d863d687609cb311cc2164e578a52198c34583311cab1aa46fe853e9ca711ec2a54d6f8a6e0d546b746958a623942145c695051537c619b831907090d06098834085170d2c17f8301051637c2728c10506ae3592727c0b70041393623384449c971a146f94e498a6e0cec6b74e118e6e1cf43e8878b0dee1e2470881509c8f37b4077878d02a21c063a087009c8b147c23885469c870a7c393c7bb0e4d39063c38e3f8f761bc271ec5210931372e1b6868b02561cdc3e88dca9c7703840104dc39b860542700ce0106d938e63e487c70d4138de39b873d0fa21e2c37b878902a213bc29f4de9865637a46fc4dbf9b7e1f3a6dcc3511b7138d6300843e9c6703c41978e2e9c6314d41a48d649c17382c37b4e2f89aa14a409582fd02a138b6347868d0ad938ae29484510a7938a629a869106aa1af224cc4830931389e2938148892b0e9c24a4e258a4e117420284289c4703d46ed4e21988a0da46174e1f80ae045270ec1051ac9386e24184949c331e2c3c44e1781a20a3217ec2fd022138560778dda9c2714d41ae80818c061aea03fc07f000a0202708c4a30a7d383e344830b0d3d38362fb85fb0ad938262968e089c171f443c14dcb8a5a372a1a0c537068204140ae4e098a7e1e0c3e88dcb8dee1f3c6e54e0780c201ac6bf4de58a5a37926c1c1031b05381609c80a502b5373e267847d1b9d380e6b3836d0f1238063c5873c9ba337443b54dff8d0a359c6f98dfd8f0637ee3e887ce9bf314b4334832b0d5137de06b81449beb03940a24df38a5a19a419a86a89be307b42b64def869a04146b74ded89aa14fa6f5c6a91bd31f3c6f3c7d10e6e0db26f2c5151b7637543e384a10f921e1429f4de38cd20cac6ea4de181c6037c0104ddf9aee1a7a6eec7c90f8d376e2978325025605426ecc7710f161f3434f47518ed61f243a8476d8f761db26ebc47d099212446bd8d669bab14b43428dbb0d52374e3e38dd18f921f4a6e7c491022237363b587c90ddd372e0a884b10d51372607c811e9b8f1a7c29f8d779aee1f1a37fc78b0dfd37163c4878b0f79370e1b68dc18dee36fe3e887369b7b03f433882ae9b771a1434f4db981f235ba6cac5311b2936de26f8525092d36d629183a7092d169616484db0229168e2d285a3098936ce34886710d6d01560b785a500a936c63de86f38f161bca6d7c55d0ca536b62b0865282f305940bc4dab81d636a629281468e931e043a4417b82ca05ea6d3c333135936961e5802087470e3c24583a29b470c9419189a8810b021404c4d5d89be131202ac05503391e6e3d9879a8dbf1f0c36f46c98d92000a374c6e90f661cca3d8c16d1ab91c763e0871c8deb045436ac6d50de9193e32780dd0da21ec238bc7210f661c5a0c2c16d0b0a06123d1c58b0f4305b40c243bb87260eea365c5c502d21b2a389c58f030305b40c046cb810e10842f187a10d961c4c0f246d38da61e8a385c7c10e1518de0b6803d0b220612148c7a10bc5066e2b68021033615b40108673030f041c159400982da163c31b818700120a4238ac7c30e2936860b681869b3f0e4c01e8591076d1bae1c9803d0b220ee20c5c16703151b4636886ea9b3b05b42c281808e3f1f0438944318e1a1f0c38f442b886213f42154d9b89be366629284988e8f1ecc3a3417f82da05fa6cbc16d007a16440c147058f661c12016c57d005a05ea3c9c5d7012a07ba366c6cd0f26153a6cac51d09ba151a6c9c169008a06326c8c7d10ded363e25986fb0f761dd26c6c173026604dc1494d8b8082165c0c64d89812a14326c3c7b90f761cea6c2c27b018d1d563d6875488ef14c427184770a8d360e0558d80969306b40d08b489b0304c40ad46958d2a1a4c2b643f9827200821f9c3f9096a0fca2e8c16d0b22061a2e7c5d10b9e14326bfc133026a00826bec4e7024135ee3c28d798f921daa6bbc7c90f0910961fe8424895712c425586a89aeb1a4435c4d738a6a19c434886bd04860c026b8c6910c760a4a17ec6f70fa21bb217bc6a902471bfc3c587d88237048c25c811a81270bdc04981ee85f70bf428582fa9adf04ec0ae4d6d90d6219c2b64d6b89b60b0c33e4d69865235826b3c5290992144429f4d65826205726b1c97114e20aec5274d6181ea054229dc4d50a75357e2b285531abb00e40c34d5b81a20a420bbc16502ed) (q (ReplayFast.packedGroup 6 0x356a793c6f10d353c9629680f10cd21d343ec86a69e47181421f4f218a42051a78fc4c302b93c7623a852109c6151a78dc10506ae05726e6cdcd09213c660828d809e2f04ac7514f15809201ea789c6910d6d3c463ea80f10eb13c3e34286a69e1b12c433e4f0b806e10aa784c4f90d513c1e3768de79b2237ec6b0cde71ac13bc632f86850eb21d343ea87cb0f7a3bc2782c6850cbe1a9a781cdf31cba35aa780c03300f51d463a8848c9dff396c35a4efd8d163abe32f86a88b9f18f4757443d8b9e10f42084e9f85863a7a77dc39b1dd53be620484289def03c416181149deb197c72a45b18b621de43cc4ef3806e0ed23e0c1070f813bc635386790d3617c42d485db0c553bbe05a84429c770a04065806300da38ea776c6850d353bae28886471ace35ee6bd848c9c7710142938e251afe10b406381430bd202a471d83b89dd3149c7364ee79bfa14fa772c75d0edd3b8e2478d790f0a14f2770c5211cd93b7e07f80209dbb0c8476dc65f1db31a143544ed78972360276ac7590faa1aba769c057021d3aee2c683b69cc3026c06246599cd6123232ac6590aaa19526e7c4cf0c8e14642488dcf1af212c47304eb58a42151a751c68b065e0bda749c09b029d3a3e28886470a7a35ec248400380061dea72bc3d70ee537366e6810e9c9b06441284e3783220aca0c3c195030d38460c881de8dcf1b243734dd78ba607ba6c5c6471ad5174601e85d088730ff421c4b5580760eda5a4c0b106991f462ed842c8f93064415547c3806600dc24b47c18202008227bc52b09ed1eee28a8eb48f7314a471b47ad8a5238423d5c4e71d751ea60958e8e8f4b04ac751479f8a22375a3cac2bd1d251e462698e568d970814365478f88be2d52299c5331c991e2e0d58b4882cb06c46c5402d82ca00b20a9c52f02a5150e2948542850f05ac143428982d60a220c6c167031907960b481e483cf05a40f343a1871e0e821d2c38f074910ee295843a892311f4248448d88fa12322a0c5290a811aa629686a882af14bc0ab414f8a5e053a0aac52f02a91aae29686aa8d4f14b435346af8a5a1aba21cc52b08711d363c5874c8ef31f0c3bc47458f861d12398c7c30e611c0e3e187028ebb1eb43ae47598f761d623c0c7bb0f711dd63e487748eb71f243ad47778fa21dda396c7d10e591cd639a87aa8eff1cd43cf47678e6a1d9a3a5c7350e950f163c083c48db71e0436d472b8f521caa2a7c7c10a9d1b263e086c88efb1f043d246e58f821b922a7c78f0a9d1dee3ca854e8ef31e442a744fb8efe13ea3bbc77b09f51dd63be84fa89671ddc25947598eea12ca3a6c7790965100e3ac8402878b1d341e24ed18cbe3a2e345812b1d15063e0b3818e9d9f03d40a8c52f02a114f6294853c892b137c29184949d9b04c4743c0f902b91ab629686ac9ad7198c6b54d698a5e35a2722c5311c89385e0b98e169b6f120c6db4d838a6e360a6c0c5371b0135d629a8d749ae305cc6b843b387260eca1dcc3930771024e0b8809281ab121c06a418382da060a0cec16f0339152e298854a8a9314c42a445478a62151a24ec4830939125e24184968937120c24d4411872e10421dac39307690ede1c983b6888314cc220454d8a6215321e8c39507a107be0b881ee888714cc221443f8a6610fa222c5330889111e29984468d7b14d435e46b58a6a1ad235cc5350d710a4e0b98292852b05cc14a428d82e60a32147c173051d356e0b98d5a82c314dc0b0415b8a6e056a0aec53702b91ade29a86b68d7714d435d446989c611a21a6c34d1d0d1e4e0b887929ca714842988e529d9700dc2144ec981ae050a0b1c53702c5020629a83210101394629b8e509acb14dc6b24ec781ae3b16293814289ef053c27b843a9d870044075453b89aa14a408a8e410a753b0626a8d670dea1e32717c0ef1c5d3afe058813b06a2057e29b815e9d7b397433e4e1d8a6a0d6c70e4e058a2a1a1432f8eb49bdb149407481428f1314cc1e384c48ed714dc70244698a62147c23485468de31dc43e646ef8a5237b43c487870f161eec3de86f11d4d02ae3b584b10f921bbc08940a5814a02ac0104ea789b60b2c02c85af1d4d14fe294853e9d7711e4039811d09820fda75ac4d31d693ae616086630cf93ade156869e9d1f03bc7474db189b60b2c02c85af022a36c433f4eb58f8e1a7a759c7b70cf13ac629780ef02a13abe06b84989b7f36fc1b54ead8e6e0dba3a9c7bb0ea53aae26c81149d531bc43dd873b06d93a9e74d81149cef14b43458e768f9f19fc3da87b38fa214b43e786a88e431ecc3904ea58d1614b419886690d51382670484a309420bda751c4d30d160ccc7044ea185823a7e331867e9d3b1d7c3a7448f88fa123a73ac52f1ce93a6e258867e87cb0efc1f24e9187360f82391c26f018d1bde196865f058e14bc07784db1d221bda367c7230007000c3c086ce9c8f14bc7234e9981de044274bc07308f203226b0c52f066a35826d9c5351b653a5608d8e35823a03f416d4b55878e38d23b8c78b0ee12d2e5b28b4b034e2d523afc7d10ebd232e47c8059119536e62988db8892b120c24a4db5890636d2749c32b06d93a463e887370f6a1bb41b8867f03860452747c6890cbe3a2a6e1c52f1b851f1e33e82ad855a1f1a6e0c32501de0db46e08dda9d1b377439c4d73869e04ec6b98e869d17) (ReplayFast.packedGroup 6 0x3f7c7f88fdd152d3fc633182d7056e3f1c5508a631c6625ca7efc9b51f8a26ea7e0c65519093ed61a383889e6304ac19782fd81ea0bf47674e238a32191c6eccdd90921385e79886c30a42152425b83471f152eee16b8f31069204c40af8e31098603fc07580391f82262c06b82d1056e2eec70b8a291f8a287a70bc2d105ae2464798898b02620d240af8e31098603fc07580391f823fc47cf8e231776385c32a80d7056e2eb41bf8fb49f8b198c7e34fb59f6a290452586471a56353c1748d089f6b198c7e380b11219388e1c1837d1c4613fc7f94f9f83de090c34786bc977702c44894705977607f467846e18e0a1b824c5c2d1149e24645308aa51e620b5c06b82b70d1225c454c898b01e2133c28c8349026238c40af84b9098603fc07580391f8228b41868fb50f9a3f147f9837f0222152471f8f9f153d3f162938a871f8717843504fb5953225c426780f101ae0adc7da498b931625c454c89b90a3204ac1978e33153e1484361854b0a8a3f0c37d81509f8729f44b884cf0eda123c488839b08e22a1a7e0c271063a08840a384ff04861af2798c91901ae0b5c16882b71e623f027dec5bf08f20fca798cfc505a2246416b80d7056e3ef454d8a631f86133423e8aa914a225cc2968ea501e21f4c3ea8d790f0238fc3ac867f02260ef42d4805707ae29fc23484e315120fd428b8f309f87198c32f8ac09f7b035c16b82d1056e3ef432f8fc71fbe3f0c26d896c9f870adc06b8fbd0cbe3f1c5258fc312d93f7e15b80d70cbe3f1c7ff4fc585a2246416b80d7056e16747ef8a410cc6298c7e28fff923229727efc2d105ae035c15b859d1ffe2a6c550847d0a52144452886631fbe03c4554868b06623a9473e87d30faa11246bc87811c7e1d64247867f02260f5c1cc85a900ae0fcc53f4fff85a20b5c06b859d056e3ef432f8fff0a2a3f6452582b701ae0b4416b859d1f7a3ffc28a87909fff197c5268ea50faa1e0433e8ffd8c8e2a5a5d6cbad1ffe3ff4675821317453ffe0f98209040e2e9a7fec1fb03fa2eca5d6cbad19522e341008c92975b2eb45c5820d19313fee0f9820b040e33ea7fcc1fb03fe346a5d6c1f703ea2e42084c1f304122eb2067c0cf02113b0e0028ec29fef00e47fac58f1b413a8e07a8ea29fe704c40a34ff1800e005c0754e818a223a027eec96d149626d47198a5c8b3b134c2ce4fd781de0bf47584ed5877e3b5257fc4ed0a7d262e07a80f11295167626684db1315166e2ce859b098926364c684d515fd3e8632f8ea29e0f19a473ecfa10a792c062888f2c92330ce47838fd705ae0c6409b80d705a20adc7e88383028e143c29085271cfa0344075803316022a6c48c8aa096033f7458084d30a7e1e1c71f896d14963f9e07881109fbb13346e785191fba3f7a7f2c0d101d53c1e15b82d105ae035c7eb8f07063204dc06b82b70676057407681470a1e3f9454c84cf1fce0444720853e9fdf31441bd8c589e0f25c45278aa7153226e407a84cf1e0e04427f6c65f1f8d3fae1cd848e9fb71bc46dd4af58a32146c57a4ebd8d0a3af4354491992322a244898ee3019611e453f4919899a3f64747865f0cc6112406589189603262c7ed8b009fd3386429e4fe78a422a7a7f2c2d712e13f8e33e8fe19b8a14f27efcfd912e53f7632f866312f53f6e7ed84db1fb22a5a7edc65f0cc62af27ecc6471e593f5e18c82d11fab0cf43488fa31ab618e47e9c6c10d6d3f4618c826507113f3e231854a9f9b13bc27682f69f9714842a44fc983d20c027e0c97114c2293c5538a9901e23a942678fc09f8f13347e2c6470a323cb27e1c0f11d4a3f063ea8e3f02213efe0788e829f7b2a7426686470a323cb47ddc66314a53ee61cd8c6c9f6f11bc2a54fb58de604427d9c54906ea12e40ae4fb19ad63ebe72e8ea49f5b293c3238a509c8719a472187d48e2b1c5438d4fab8d3e0c1c0a24fa9878e117c1fb4fa7865203d43dc836c9f4b01dc16a80fd1af93e8e09b82fe875b0eb40748db69f431ecc3c14f9f8f0e359a7cec6470cf93e6e003807a9c23099470846cd811e0082201c6cd08053e6605d84469f2f0d0c7cac6711f153e4e30186b89bcf379c3c14f91872e14327c7c6850c8e3c0a3cdc5b30f361cca7c6c2d104fe0e1a7c5c6030d753dbe7b7853e9f131b047c3c33d1f0b180c6ba4f839b163e066e28d669eff19a47bec3351ca93dee288853c9ef3180421f4f779c16359a7bac3070d3d3dce0cb80209ee338b435a4f6f865e04ac7b6c7831b223b3a7b5c7290e4e1bfc3ea8d609ed304ac199868b1c113d9e32f867c9ecb04dc0a44f63868e1ada7b0c64714591d263a483a085ff1a4417f4f5f84ca27ca7aec3431c5a1ada795c12b1e553d6e0da8d189eb31d2c3844f5787a2131278bc0f51e2d3b963e2869a884b145c2128ee5091939ae73586789eab1a243bb4f538b1a0eca7a8ce190a7d18d631a86529e9f1a4435e4f4d878e10fa7a5c0fb02393d26039811a9e8f0ff43bb4f458986047a7a1c50908593d061df84389dc71444264845107363b8a712c40501c6149c7128f3f877216242164f3d816e02e40104ea18b5e3a82148c54f05213cee30285329e7301c408d4f3781f21dac6c18de09d2713e474945918b220eea79ac32f1e6704ac7674f318732123a797c3210d6d3cb674484909e570ccc7584f298c76))) (q (ReplayFast.packedGroup 6 0x14543d4853f14821e1c71f901b1c9d0c4e269866306261b044b98f7d12e90c4e07a866306fe134c15b83610d823efc55483351ed63c5c7f7829f14c6406418980d70e6618ec17e87210c62049c1444fbf81ea134c28a853f0f061e1c6c88dfb1c7e3cd47258e4f203629927bfc83b12320b5c1688971149e13547df86c1154a3dfc553501b81ae4066292898a9f7f406c41d891905ae25c415b82d11f7e293c80c80d706ea050280dcc6705a2293c488832f0f2e298280cc4d51c660bf45308321066a3e1455350058a2a14f27dfc9110256298418c83392011393e26d81109077116426e851d0d8a15222e7c4db1ad6173c088463b8cc63efa31cc28f0c7618e435b410381fe20ec6b2813102be03a40818e4ea00314946414f298ca6163424b4f2589fe1404180491984ca1164487891906fe052c7944c83826e051a48cc90f19061bb46c8900105a22934792891915453c9630186bb1aea130c52f8f351c6226da641c2d712de0adc1688a4d01e22a7c26d811500ae044406b890f2002218c42f8459200a12645518c830c0a2a3c80c8f25154140661de83bf14f6137c23c85bf07ed3c9626d868516263c9280bc6850cfa397435344998c061262802c2d712de0b4452680f1056e2a7c26d811101ae4004431885f08b217c48028aa309331aec35c84b70cde13fc24b84990b1a38b2802c90f123340041688a4d10c6217c6338335123226da800c2d1149a2a7c3318345068e0ce44db8aa31e2e297a7e8c40d00413e0626f8db487ab0f543b9491984fa0d1448c4f718d820d241c4414b8a4a03a40a54f2990c6217c5868063015a030a052c0ff01493b0621d8761096535861808f2905f52c366bf8da8814b02941fcc0ff02c2057c08183f8923303fc7c780b10206057c061813900da008242cc0a7015a008241dc5250cc115d609a81330a7701b4031802082830504280814a88b3116429d8f81152e0b445268a9f1542191c48c85751546195441bc6c119091b46344869e8aeb146432386851ad63c0c3db89b71bba36ec34d8307202e400454285e1145514ee7c082d109aa14ec5278aa50aea2a9c33486d11caa0b44527832106623f4453046d18a762a641688a4f154a15d45538dff137204c448c837f028115d636086d10a76244454c82d1149e3e0426a89190aea26e47bd87831b223cd4530833d0f2f0c64804477b88da032a368c53b1222112413e886710d61b4453e844f08a22a4454385b98c021014317843f0b7216f425f8f708da3112413e868780ea032a303c6b70c0e1ae2330c1310285197622f86010c5d15d609890048a773e0426a82d10aea292c32e87870f0235ac29d8e9e8cbb2a6c28a8f810c8b135429f453b8aea14ec53c827f153614547c082d1149603c426a82b70a7e1e1c71f811500ae400c486453b8aea2a6c322863f0a2a3e041688a4b01e2198c42c885509aa0adc2d5865d1506114429e87830f0a1e1c3ad8e3f0903114428a84d50a5214ec088802707ae0f743b984f10902108c2ee877b0da2037232ec4d50a520adc29f87830f0e38fc08a83d707be24343b98473161915d67c084d505a20adc0cf85111ace1e143c38d791bba1e046b086471b1619f424684910d0220dc41d84b10cba198406c857507b20f7429d45758aea16cc3cb87990a9e1d1434383a10bba1a6a6b0cd670f0e1e043c18dfb1b2211f47c084d50a520b4415b8a510cc603c474f8773203a3b0425b84b9203226ec79a8d6114c62aa4348833d1fa53b061de85a90a223b0453f83d520354076288901d14fe407e23c8912a03b112480dc3d70a753b061fb80571d8140667248e3114c63a9455450178262389a7c0c45905ae0b4415b897112de25b44b089730b3a198c3238f810cf94056224844d08a225ac4b386010b7e18ba809c68b1cf9404609d815ea01f12e426083f49eef3ddc767500d8416326a805c9b1089a26ca804c27d07113ef603a8fbc9603197c58050078cd23952802cf1f02853d667ac83a0a00711e40655001863a04c40a04fff8cfa0ab435140ff81fe35927f8c13102893f760f482fa9f6f03c407789a89dbf040c76f4fb38162057a5ddc51f1775261626684d713093e8619c83889f1f0d1405881609e3f140427f83491e3e3a8e1a486b69d130d2425b86b69d03191c7444e178c0618a26c7c51f1f6d2eee238854a8a8b02ec0af445992320b5c15b85211f663a047ee86631fe213347c7845906fe1b0c0a2812517761ed42a2867c977736446fd8ea51e6a26f22a2c6471b1d116615b82d712323ecc7408fdd1fe23e3c22c86550a2e14842a28549096e2eec1ba8143024a142c35b8e1707363a8c3238aa9137603d47d04ea3899a198c7444e17935e29fc54086471c2d11667c785210caa11641bf814a9b1f26ec7518aa888b3133423e86631f6614842a585451ffe14bc07a8c850c8e2a2453f845915263cd41df8d8e9fff3edc4d84e899d1212327c7cfb30a42262c32a8a630c8e3e3c3618c849f1f26ac53189631f1e29927f8c90d1fbf14847374fdd8a4239bc4884fc18a16050a740c2d11d02292a7d9c521026205141bf8fb29d0324641688bbb06fe3eb47e04e178666353a5ddc5210295262e09b83190289246670b8bbb05a224644d482d105ae246452580d7056e29344b08fad1d01246616b898b17760b4448c80d7056e) (q (ReplayFast.packedGroup 6 0x3262379c45905bd198602682de8bf7328466981f9196116e66598b9b04223352279c2e9185113c66808d2103ee2f1a274cfe10cfd124e0d88c8686f707440bf41dd83ba0dec68581f319690dee0fc81ff1949077667a8ce704163252089c58b0301020628e84dd0a91013602682d702260dec04089430ffe1ff4081845882270b5c02680811286124c4ba8f1f01020b5c0268943092625d41a4883b123225cc28a897105a2258433184d30ffe1ff422c82b704fe044c2de84e90a7a1e1c3c0867d0c7a385c2c48e1b03ba3a22274c5b91edd124e02682d705a225844b88663107624644b9868509261e0c6fd86a904ca0adc26987870f0219fc2d483210d4e17c43c28ddd0a2a18a42ed86a1060e0e22249c04d05ae25cc41d89190a2a25c41eac4d30a7d0a86275853c83bb13fc70d813d896e384a089c1130d721aec3378e2c822717dc2fd8e5b1c5a3a8a026c08108b20b440268393022620e44d482a11201044e0268399072620ec48c84d501021164078813d101e238c13e83d50f0e1d4c08983a7135e11cc71d80cb1366015c1df844f07c5044e040813d11c609f408989af031301d480141139076246409e8081136226e426a804d01e20adc16888e307aa1e1c3c08e9f0b5238fc3c18dfb0ebe1c9413e8f6b0a520f4c228818901ae044c02b83d70ee613c406580c308ce026c21d89b28313367c13e82d101023dac40784590a4a0e4c15b901913563a944de86c109260a8c0c481dd00da018c7364493901e0c8424c43d584fa0b440408f6b1076246422c849309d226c41ea85131c563efa274c80f07260ec41d38ec5135e13a46bf449381020e4c41d891908b2124c1ea83a709e614544dd44e980c613a2279c9af101e14f4224844f1c7626ca1eac9b10a2614f4228900b09e626ba09ec459009a0e4c09e886712220a860988ded1b0602941ba8b0c827b1164026813d01e2149441d891909aa0adc2e787870a7e198406b811107aa145431d82a114fd04f609885250972124c6b283750289033e25c83451ac90136040883b1232116416b82d1056e149459284971c3603a4070863d009a240448888e30cc604c46d583070632244c3dd8902809b11642928b251c36125c41d891901020b5c168827d0de604f47f980cf00c601340614fa98a2614f209ec63d056e0c1c1ba8319027a3ecc7d446f388b214945928e1b0c7a020441d891905a20adc379830706ea0c646b28fa9937626ac4dc8f6b0f771a243dd46f385a211640408fcd01e209f42928b251c3618f424b80e901ae20ec48c84d5056e3ea43318d6b0f7a3864379811300ae3e3c409880f161a13a47de89ae9f5321ac43389b91b062c32592c08108b212e45928fa913712c961688459010212e47e684df0a4a20ec48c84d50a520adc80488e3120e35940988e311c920dd41bd8145122a240c06b8ea5164a1f52804c66301e2116425c85251076246426a80810a520adc13e8fbf1f1e204c407900902962c340a38063026e26ac27487830f0e37ec3c08ea51ad626f431e849d0d82035c5924ec18a2638aa274c5290186032c04d80af089226cc29e83bf09d213ac76050098cc6149426a8529056e0c1c1bf8319137626ac28a86890f7618f424e80d7164a1e1c3e5853d0d42112422885db085626c2592c66301e21e0471f8e9f02260f741eb8b250eb13f367d489a89f7f137c25c89af1f53359409883751b510f5633180f109aa14a43768e3f0daa1e1c3df853f0a863a7c27483d49f0f1e742d94f7f83d236827bec03909393dae4dc866313511cce01c803d092d020641d891908b20adc7bf84d30e6603d47b5851501023df429f87830f0e364471f8e4f01ae379c79a901914c93df6040883b12323dfc39982d70c5f379c4ba43138a4a386a040c83b12323dac28a8f7f0e6603d4331831309a614a422c8489056e09fc317853d0f061e1c6c887251c7e05ac7be80811c9e045427f80dd06423e4a7bec2b71efe20ec48c8f6b09a61ccc28a82d7062609fc317853d0f06364479a8f8712c53dbe80a89688c5f112433184d30a7e1e1c3c0867f0b52180c31745b98ffa1ffc2dc896b089e259c46683a71f79020633180f50f061c940b587871c7e364426985290912173c7278115096e020406e45b988b616e27b5c83b12323dfc39982d712e6379c554886f10e60c4c2698459056e3dbc53f8f6b0a7e150c31d8449089e2a4c71d89129ed721bc43980f51ed53dbe15b8459107624647bf83130e660b5c4b98de7155221bc43980f509a60a8431d853f1ed71e0c3c38d911c7e3cd47278a6301ae0cf424c4de781ea198c26983351f9a1b9e6f3853e89e716fc03a8fa881bb009c758815509e604a4093803f0eb203741c886e69b6b3dbc4b147339076246416b82d112c205347db8f7f09a61ccc5238db50f0e14fc28a8a509b6b0b5c16889611076246426982b71c7e045402b890104fa1e5e23980ca8e6720ec48c82d705a225840a68fb706263dfc2698459056e144c29f87830f0a1e1c6c88ddd1c7e240472780d70e6620ec48c851305a240243cb8307063a29445208a1f0d123f0a399c32106ea3ac409287218a4a051231dc5150a262a222e7c7811c7e173a150c4df092a36d431e80d70c7505ae0b3816b05410c4e41d89191efe134c0a6845905ae0b4415b831312c23edc3608a5114a6) (ReplayFast.packedGroup 6 0x3a2a80bc329064a2aca4dfc9bf202e274a837c30b1b8141ae6c88dfb20d537ce1968dc309f237aa17ec0f102220bf437684f91bf637ca836c3091b8139d607080e900411ece32f832d06e239d439b84f90f6541ae19690699d5e13e4758506789b60b2433f42ad855a1a6a832c60306b20942831c4630c0a151c25a8444a0c332bc77b8cee9f930d4c3488d069a4b198c32f8ab49a2329cc3238a6c84bb09740c887c103d60922683c13706363f2232cc4cd0cb133c65a284e11d7641422fdc5fb19e2082c0f98d0699e334940ff8cf0883b2ec420e8d10a0bf154c2ad85c081ab03dc06a4f45896e3d1271ac4e700e638d47a44fc189fe3f02158c17302de0ac281bc32d064e26aa1fac073206e0fd280bc325202d0eee1fb83f10b060eea82ec3530c063d3a82dc4e7023a047c03b82daa0b311f428b87748ea3135c28d839b0c8e1a063a883e08cf719ec25086809e9b18147a646598cb21a027aac12b1ea9039e5a2905101ce3aea82bc0fd00e20b540904f27899a3c9a71bc3590ce203f416a8e36903b207440f8020a0ab03ec034811ca0a703940a1505181ca3662826c32706164132827c65f065a3752351c51b09a614f43c28ddd0c8e3a3c06b86a2a09b197c28b86471ba9412e28d904987363a02823c6f1091906261378188a08b11942a384b509721104284815a9fd7145c7f5501786460c9c4e34ff98cbe405a580c4d316013e7e0478f9e9df7134477d409189fa02424e4c32b13913bde0f98ff8931b16744c64eeb89923baa74fc4db1d3d39662938e58878b136c77b439187220f12821c6851bf10dee01a837a930b136c4c24ef98a4e3be23c7c5350f1d392607c8e48a083148423b449789ba125a7e8c68b064e3aba704c685065a38221e7c44508860f3c7e846b98cde19ac7168e0d0d7135762418d5c887b364429786891bb604ac25487768123024421e503f8cbe1f1c6dd502f8726159c2ab8525205d40ee1fe8ce69c4309dc81d43659c420d8c1b28c2a9f6704c47d9503d8262340281dc31d044d40e613580caa04f149c0a34dd984ee08a26b6c31d204d195e32b831d04ee0e140a083391bb1195e32b8f3904fa3764685c31906720e1232bc5570ac60e4c5a285670abe40dc6b685571ee6159c32b8d590506342a6acc85b0c8e21ca685c8230aae00346d085630bde32fc685882b10e6213c2f08d58a06f157c2ab878b0b813dce1c983970a4e11cc2144dd99ee6035c1c98b450ac6159c2af85571086216c439830d0d1214646b68647099a37627f4cfe90f99388e2648e229ee73dcc18e882a9ee709ac2b1801b0abe005481c903703de3dcc81d838507120b4c16b8117033a185c2498822a07709ac11f80c70186045c30d838ca07309ac00685571b421e847b982d700e20e3430d80caa06f09ac110882a9ee700342ab8277063a089c11487a105ae01c47b983848d47146c3519035860e0502647c7d31bba1a6a5a2c52516892d4e26e851d1c352d2e5a98b4b036206f46475033868e0e2a818c3930ace155c270902f8ca6386a816c6970a193c9e3238f26a0570e4c1cb842e99c7155c2b385630abe35b25b2c65f20252d6e236842896a72d9467181a5199d1e2e23c90208927124c5ad878b191a06d45a943f587260e5427383f4a01f403c6be50298666054635484b102a1409e13b838ca04b05d441d821503f5408e4538cf7041633a2453c1f303fe345244ec33f0711226e44d844d08a2227244dc8a7089e226a5a2c4e1168940861c9839500e6139c1f8501b88ce406a80ecbb1178207e45d2501b872e0e547bc4b5b89262d6c65681a519b1405608282b2914b22cc452839b117510361648e4e815302a420684409e4f14647938490892f147424b500983220d2c159469d8d3a13b43514ff38a421522747c4d31d1d3ebe27684f91c8d17e626d8faf1d3d0c0e2ff85f90ad9059e0b98171060505960b381649f9b05c40f7856300413dce11f80c29d1304ac75841cd839a3f3202ec05d0db61c1a590c5a103392c7e2cf819c963b012c024824c963707ac7b94b199d122762555c33315552c5e58b8b211632068c58e4b1796362c5c0d98b1e963706a40d08b1a8d9715ec3654fe18c6203341434fcd8b3e3efe025819c9ef717140f24f6f8a221e927b5c03f00b93c5e3348f169e3f14547b449bf865a0cac19389be8dc31b8404c4ea38a223da24e4c335066227220c6c04103193a261978aca9c570a740c54e138e36096a0c7c041031d36ae022818c9a7f113473e418d8b320632690c4c91ef5345e2d9877f0e2115262728548997f32fc69f81b71a2d342e0e081bb19611c561f48d9e8b93172412d871503c934061a28fb299eb13947224ce7877e113c21d48a9915622a401045fd84d60e121e6c5fd079a10fa66ac523080a116c2f483af084d0fae1f58583006e0ee2669c4d1089e14f2662c4d1200932d6268854281cf138403580e7023932960728c958a4a050a614cbb31952085c68d4b4f806e160c1f583b6968b039424b4b4385060e22249c493036e06b40e18b428927124c0de81a7169d2c965928c291a39124e2498b44985332cc1098bbc964b2c94662820917892c96103820d17352466019807c9077246441d8ba703fe2e4241dc205107524665e18cc303fa33ea0fdc1fb0402084c64e41fb975607ec5ca483b842e)))) (q (q (ReplayFast.packedGroup 6 0x3ea4226816b0f6a37ec725896b0c5a25d20b5c47902d50e4623c82830f0e1e040b5ceb90d0e253206dc63d0c8e366c4b6404381ea198c14b84d30a2614a483f82c30dce1e0c3c287871b221d6c3c08e3f1e6a3a7c6b583c50086036c0b583d70ee62c2c589837f028105ae57986c1189e2b3c80c86f281b715cc1e282c30cc61c940b584d30a52362c31f80db0b560f5c240847f0ee5036e53c901914ad010e83f87870f0235ac31e8e9f0ae638fc1e28783058603d4331829709a614a41e98d9b0de6036c141847918562c2c62381c30ee611342ca804307223e1a06dc4d3058641fc3c3866301ea1e0c392816b1b22144c373891309a60b0c71f8e99078a3cd43c080f50cc614a46c58a5d01ba2a7419080da88171e3c32e8507081616ec77f49a589a6144c2098d6b0f6a1edc3de8dfb1bba38647d4844d134a18b44e58ea51b11272e4e98935134d18b636086010f1e18b432e49a5939624d44d241898a2614fa06dc6c11f0902a606d89bb01b602a42698513031226bc228853d0f0a377441b8dd9935624d44d04189863204dc4d78efb0e4226d206dc0a901b6062241bc31d0281062628989610312149484a89750f4a262c4b1431189a6144c4b6909f12cd06264b689671df625ca06dc0a903123764141907f0f06364406d9019062242548504311a0fe1e146ee87831b22134c2899095106e1bbc188865f1e56395434289f706420b441c28307063a1a842f08a20862329945038e89126a0b441908a31063a0e1206dd07f0f06364428980db212a428483d8a050dde29fa06dd07f0f061d7c6c885131dda0c4479580db14f22974377907b13fd3bb632a83430d8219c477686bb190a112423385f10c8e2a347a08a789bb3062405486b5212a03bc80c89031da2245241bc0ef14ae3b4454046b59226425418880db12190c4654e8efb1501062683f87831b220624292898b0621126618e8dd8862303bc41e883914823a2476883210932294a0c4c83714a23bec52540a98622250c18889a90d6a120c1d684df1b3636dc1c983ab1eba238c23c863d0a26104c32980a909a626f4805865f0a7a1e1c3c0867d03120b2c4cc4f5d9eba194a35ac8e313760a0c35a908b936a26f4323868502820c1c6e346b586861b0433886bb0712180418e85df882626d480586a313410c462ef86b5062242946cd8db720320e4c1d58513215502a6336856901513dd64b1896d12ea04ac34483330bef10643e98eda862311e414183d320fe1e0c6c8908b09be366c6db9019205e18f41d586531eba4284269831114ca41fc3c28ddd0a2604ac3448f750bed422e83f87831b22422c55690a72143428455450a786861b043388fc10d6d422e83f87831b2211e41e98aad1dda3cbc79583111e9b191c52e4f2f94ca422c54e4eed8caa0d0c36086710d76321463986010c8e11345464aad8632050235ac5df08f20f4c41b8d9b1b6e40641d589610a2641fc3c18d910d6a2ac47a686530c6a3a24360866b1e5d1ad683f87831b2218f418886530c6a18cc7768ab30d821ad46398601089a2ab241bca5112c2195470f88371c3e0c4452945df8a2624042ef85251b3636dc1c983ab1316429c855c6531eba25d4854cf6912c5429e489863d07a6194c7ae8915062341fc3c28ddd0f063644289831084bb064412e82b29ebb19b42b4855d0d823d722efc9010bbe42968528972882b10543b8848ca14b42944b1908b12d942967e9897501b625b2851c5bf1c21177e48085df122542867958a628bbf41fc3c18d9107a6177c851864714ba3cac74490a106423e52851d07f0f0a37743c18d910a26425485083119e560c42850c939211629922efcfe905c641fc3c28ddd07a6144c84983118d0a177c18850939fa624527f4c64712190c463c28ddd09a6144c342869b0bc20c427e9c6c11b651ae635c8f8a9ddb3cac7448a5306423f4a70fc647149536264e88eed1345177e2ef869a9aeb11447f489358d1224d22fbc0ef20fe1e0c3c38d911c7e3ac40a7832101360e1406482b71c3d126636084988bcf179c2b6439d8a6a1b0419e86911aea362428685f70c02104206dc51309a614fc3c28ddd2126036c77d839ca13f191c6bd509d9db61a146e98934a1373abc76d868b13a142661998efca12f0cfc1c24b1b84a22c6c1274935861a3f0a3cdc44d12690e7628984d30a7e1e146ee87831bf614a43238eeb1db61a146dd839d08320b9c188c7870f021e146ee87831bf6197c3428dbb0cfa19e435383110596164c3cd509586863e563608f948c5b16ec316840b0bdd424e3238eed8bc23bb206dc64701b51a8e2f086a29f6b1b047da4f13867a3c4a7a6cab1138a1e94560445f88be3d32848c6c1067a0e1a374cfa51c69036e34284d30a2614a429f8eeb2116371c3c2839f1af2377420c8e7b0d36049c2f083110dd2036a847c0e5028110666ee8d790a361334323848d083241626bdc451073635ec29e508da0aa35fa054c3c70f1202a43e04d898a6a1a446c48300a117146c269853f08fa3bac32387851bba1e0c297851b02561a243bb841988321a6a844c63d210f13848285085867e17f2708c2d11c21420e2858148a1033ebc354507f8a26191283ec333202541ee168827d1be141e674c90779c821912804c4b70972402283ac0e519e21f0c08e5073826e0c6c0a3507181de) (q (ReplayFast.packedGroup 6 0x313c6dac2c314a136b632f868b06661f3a6d4c67d0f6a36446fd8f091d61366601c839c9b1303441494d618a4a010c6238af301021b0c6ae8972876f0fa43e183b69abb03bc5318ed11551342e1358d0a9a870f2c6ae4d358b9a07ba031c063032a0762647c16d02e20882623c04315412d0e0cb82b4960f1484579c31919052bc62668e7a959f25d41618a52941b1b1413c838c9397178462549a584be425a157c4b709720aba4c3c5e11e4d25ae2a98dac8c231a143084967931e0e6c4c346b58d6a312a3c7c6630cbe283235dcd3b197a06f45af46b597de043459f44bb897625ba353c2ab0566040414946738ce21aea316c689079e3b92308cc8f1db5183e0c882488b6f161c2d3c589093912ee1618a4c80870d840a680430d8a02042908e6f0caa3fa464243cf8a5e3d521e4c4cd09ae2bc2173c6c108fd02b607e8a4c8087010c0c389b7015a26ea057c049014e39d2056c0ad128602bc06b82c30cc63f1c09b831905cd02be4a183cf11c6198c06b82c31f8e134c14186850a2626ac4078813079226d419880e9161a02bc73e43cf91c60a5c14189bd0cc20a2e3609032815b02b414588e301ae26a4141865f026e0c646f882b71f8e0b9e6d489b4815f104c2248451201602bc4d7428b937a3f4c2db40ad851626a447182830d0a197c26985130a52035c4d583c9015a26d473d8e23066e1da41738dfb213502b6409880f0d0a144c20980e901c22c341e78dd9097614f473e8783064237ec05644bb8892169c80543cf9026203c20987c50f9a37ec70c86a71f5217c4224900b016a0f3a1e4c51308260c746ec87cd1c323ea422483c920150a2e4d488e30506134c4de867107ae0c7428984131bb226f43e686c10686386435d8fa90c02402a0c3c043030e12ec14545bb889a3ea225dc4bb01ae0bf414b85b70c5d12ee06b82fd0975102e360840a8977134c2898db485fb03d483f82c31c82393a145c96f0086061c14580d709b60b0c25d8f8905fa2c1a2dbc3191fa912ee0c380430516035c16180f51c9e1bb46c88f3515b50e762c58da0851725bc06b8413051612ec09b83190586136c7fe84830a4a0e7455182fd866a0bf225dc663058603d4741428b81ae0b0c26d8f3114bd061e02184bb030e0a2c4b0441783d2358219ec3190d820cf45a1433789a6144c20b428b808612ec0c385b712e604dc18c84d30a26035c2dd865f066e0adc1688fc70ffe1ff44a6896d0a4a14fc3c387810cfe19f42d7863d0516259a056c6a7015a065c2f88250855b0ab433e4337866e0c642fe88cc8bff112406545bb9fa625d2057c0af00ca03222dbc1870a2642a484a8974882f11f47478e7b1e4e105c3b684fa8b4f02bc6c243c9816a031a1c3c2830d820e2a0c3c187070e294426980d720fe1e1c71f8e99056e0c6419b85fd12250e1e0c384d301ae41fc3c38e3f1d320b2c15b83870632134c4fa827f2122294c32f8e55064217f4480438789a6035c83f87871c7e3a6415b8319066e17f43c28d790a2639ec077810f00ae0b2c1c385a704da0f222d3c9ff21461ad21e4c4d301ae41fc3c38e3f1d320adc18c83370bfa0b2c2d388e885170f242dd85b70515169e07484d301ae41fc3c38e3f1d320adc32f87831bf61a1435385f1066e03bc08780570322384412581d90b7a3dfa1c3c319066e17f48494187830e294407783871da2298a1c3d0951551061e26980d720fe1e1c71f8e9905960adc3c28ddd0f0636440778513030e0e1c7688a40870f29044fa8a531d1224d413f86c10642287c18e8386830f41fc3c28d7909a6144c06b8e7b01de1e1c71f8e9905960adc3c18dfb0b4e197c8408ed10d0a0c8435385f1108621044fb8a5d04da064407480e10556092c1288293011e19b40c380208b4f134c06b907f0f0e38fc74c82cb0b4e1b041a186710d761adc34185ff1f1a2d0c47445ff856e0c1c6e3838b0cee184463d45a781de134c06b907f0f0e38fc08780571d320b2c3c28ddd0f0636442898f2f14ca21d443b8a0701d203840958e89126a09fc0a783211462026c18e8b1b1c22183c7c644bb92de12ec7c480430c5a2a821e4c4df1c360eac1458673079206642ff85a68c5b12ec4878319067217f415b80d71546197c7e39001152d12ee25d862d0d823e5c55d45f78b1e1e822cac12b0d1217da25dc3910d820d1c7c586711499010e02189b70b2a010c25d878e8e43119c22144bb92de2a84161813706320a5c20987210d823c4c25d839d0a4a1bcc32a8ffd1a851c8609b831915461a1478187211ff9102e300840a8f7f0edc24e478f92de2a8452f878f0f520d1c551478f852e198419782c31a6a1b043d48aa28b2b010c2ca89b68d0f1494286465d83d2093a2cac0430b2a2a82316c0ef14be3b4455145df8cbe41c22caca4d106e050418c909508fd120623386051ddd11fe28d8a5f154628ac199909c87af0d0c360838887232a8c3d48a5e862314940b5cf291b31036e3df867c8153023c12840438152010c4a1816b1376134c4d780db1d8105ae47189bb106e11e4141816b106e11e41418413211618b42ef416b9b36406431e89a481b720dc28987850f0e37743c08dd91b1640644da40438152010c06d883712e6134c0b58fa908a2259a0b5c7851bba144c1888951203224d44b140db919a25cc41b84790506134c20980db0722) (ReplayFast.packedGroup 6 0x5224b3c6c711bb184c3a8c6710cb30d3c7a740ad815a243a308c589076512ee27380e5075a41545a2839311b90ed612b836a815b016c32c88d1076a12ec15b82bd015a39c225dc05b00e6139c20985d70976035c0718aa1152e0f1c28d8af11f8e11f454787690cb60ff41e7905d14bd12ee02d80430f550ed6468805b0826184425d82b7058e280479c80e3154229ec32a8a97076a3ff47dc44bb80b61d4406b8aa10caa2a5c7fe8fc70976198c4b38a4c8ea31d444c2ca970c8e2a823a8c3c900b62a5c3a884ba8f8f198c7ff44bb8a2e29ec500839b09751d464ab8aa114f63e1c52646118826138482886110c7a2a8453d8a4d0ea2135c33182bd0f8e1d724b3c2d51899257e13d8c4692b70c6c0a04461858e0c2412b8dbe878f0f1c23083ba92b30d2c68347ab9c6a16fc3d5495785aa3ce246ecd7f194923460218a6e8cb3196402186c71bb11966021805b14de175c32c476f8a360c3c7e1475d8a36383a3aac6551ac1196632c875194be1b6609b8ca48cb3104c30884e120a218f45508aa3149a146c1858de28c23138429280fd20e9175e5a2852509c2039482890310b1a194c2b483ad211a329225dc5af0cb1016e021805b097510961fd877480b7016c048897288230c2c1928e0f1d1a0db204fc5d70821016e02d80912082233204ec32d1db502663c08f0c80b7146c7c4809111ba3e344c2861111ae234446a839b0c8e0ff41df844b084a12343a887690ede16bc3af87550eba10ec1f18423013a027c01285e101321b6402d461188263bb423d895f107e18442f0895712b625641cd8647089631a47a98c7092bf14bc7ba48dd8a363e2404885211e5e3e344c2896711ae2374468839b0c8e0cb44af49678a423cc24afcedb1ba21232308c51b12be0cb43428edb0c221f4c3238ddd12b60c3c350495f930a146c4af8967131e0c3c3238f97a08e1a727c6c0911dde23327c4c09112c93e1e331904a907f14848394091907e02447c2c6bf1e530d4c7c24da589ba38f217ac3951b49024641f8b6701220b2409b80ef09b6148417a8f291f0e0cb48358df69f0f38445544f29859214846d48aa9028a035c6e78a9c85eb3bbc48989150fc63b02048cb67059203bc1838f1301220b7448a8eef155219547088c4c812303bc5b382c9060e3c4c41f831b08263ca455486551efe0c847088915026e1484298847b04de3134587854705c212dc25c8191056a0bd4179850d049202441254f7f8e7228c2794ceef1229398e1618a429b9b015c6e64b67907e2d9c09b8f2096cf3c747948307120a104c77786551a22398c15b82cb13f229b4533828116cd398e68884db14ea197c33e87b71af2398c5394f138cbe37ca36cc6df0db120fe789883f14c60b240778dc11bb61bec71f8e4f01ae40d27b1c67106b21af27aec67106b23e2a6d4c2c909b6197c1968da89e6302d4831483f9e2620fc164906f1e613d5635f8f8a9e633bb4481483f859241bc41f8ec114c93b4e06b8ed29e5f1afc7e74f2d832209a48324e638a3640fc5758e6315d1097652a812b108a03bc758814f0642026c12e4b6796ce3ee2789cf131e533bb44824f1381de3c0e52a8ed114e93bfe1868a549ddf11ec6ca4acb8d0a1a245654eed8d7e394a393c663057a19f22d2c51b126910c616487811c7e1c9c74f8d6b081a169414f82a30c620334144843102c93b9627f90829c73191c34f47398a360c3c2f0836d1b861ce427c8e389a5b180c35e44bb92de3b9425d804305ba36dc5268eed008629bc19480ef15423bbc7e4835314560c3c6964eef8a360c1c18d836d1b8628ac39c84f90bc238e2776c85d008629bc5518ec115413b964b78db7008629bc42e8aa11d823a145514ec1859203bc26d852f0cbe0cb434286a91d721f543ec87b50dda1bfc33e85a50222191c06e4eb99b2237ec834407580ea0fda741c7610edd36de0218e828e4318043904daf8ab2350e2b48652992b19c430181910d7a1a3435347c18aa236ba319c4df1b6e366c1d5902f0ca615a431983ad192a04d46bf87c11a853a0e5378aa112de297c73dc2c920dd0b9e2ab85670ca5010e0218e5d05cd36b654e8a7914ba135c6d64e6d8ace158c1cb902c9cbb1b147f94e118c8e2a7231ac66308ff133479642e7954218d432a8d61154218d4021847f05a60adc28d82e70282035c54b8a4d099a198c7ec49879cba3ae220cc52f02561a2420c459581ae050223fc63505ce11fc19c86c1070a09e40a080d715462a5c5158685130d11fe36086350a5e11fc1908aa3152e165452f447f8d820b9c1c2827908fd0b9e17386351bb319545508d619ffa3212336c2b3055619b414942e795420c7418c82e6988f01cc80146359542010c2098c471ac22d1427090510b1a194c31a86331ec5358602180e52032423c18e847e988f03942708265075a41545a284e120a2163407285252062194c2b48e6c84cb03945a28cf1211e00dc1bf811a80ef03945a282d7023601dc01b8cf08087010c6b08265188d164601e85909abb0ed401d814096cf0ed41d98d9f006e160c0f042659aba099414188da84cb35741328fdf0a421b1478e854b00fe18944798b67125909961328d5d92e637643628d5d06323e826eccdd9212a1bca5b3c5af00b22d9a27dc75909f537666ec86a51aba0c64362838c9bb32aa4361838b0686))) (q (q (ReplayFast.packedGroup 6 0x3c3471b896c81bb2a6c023c517099a016c746853f0f0a037477d8419008e295a1d9c3211a59037628b84cd1d1a14fc3c387530f06364402d816714c6376c79a84af14a203740238a7e81bb13342288ee307360f8c06b83e100ae16bc08d82d51409016e74684d30a2614fc3c18dfb01ba0ecc02d809d076e292c39c8a9c87672a6c06ece8d0a26134c29f87870f021e146bc85390caa0d841d9864715e23bec0648c8501ae03743638727148a416c261905c893f294474286c715520cb41a58c6687673a3428984d30a7e1e3439f87831bf614e4209804714fe3b8c1cd80d7093e294474283b2893f40d432c43b386c21b1c5548c6f0cbe0cb435683b31aba17c42c48583060e0dbc1f3c2550c510f2e32f832d0d0a37aa023c0430a26134c29f87831b22011c06e83cb14ba0c94744896c8797010c02380dd0caa144c269853f0f0636443c281670c8e3bac20c839906c2258c1648c4d05c23ef4481416792e6385453140dd8caa144c269853f0f0e38fc3c18d9106c214bc0b38a9b00b60b741db8c4d1c3e21544b68663065203c41e280dd05f90ede15e8a4a80b7144c269853f0f0637ec04e865500b63a1470841678caa0d840b3864701920b74626834f857a0b244b040c98a72191c64289670191059e32a82e30a26134c29f878706c205340b382dd069e31344b98fad1f6e198c1948430869f0af4164897882cf144c269853f0f0625cc8358e851551016e1b085390f363212023c0470086144c269853f0f0a37743c18d9100b6059c54d8a5d1e6a387c70741678086144c269853f0f0a35e41b0816715e2035c3d5851309a614fc3c284191205059e021851309a614fc3c18d9102ce0a265318f351f59059e021851309a614fc3c28d7906c21244489812981ae1eaa02dc0470caa010c28984d30a7e1e3439f8fa500b63c3454d8a5d024f0c9473c405b81fa139c021851309a614fc3c28d7906c214e402d864715e210646428b11161e035c36386e9023a19c43c484c507ce31c4226891a80b7407c07e80430a26134c29f87870f021e146bc87831b220d8448986e900e639c406b82b7091e0e6453183f31bb616a474d404785c6010c02d84790252049c48680430a26134c29f87870f0a35e43c187251b221654023412988f2195428984d30a7e1e0c6fd83610a72259c6d98c85015a24dc04e8e10815b191c489405b85c6139c32a8361082602b402d890d00e61eac07183bb0196130414082db1ce1016e021851309a614fc3c28d790f061c946c88787008e035c81a805a815b02b427f813709ce010c28984d30a7e1e3439f836108263e940948f0d0c021ba4039878b01c604fc1dd8167018a032c1e58de1011e0954792832106e104a627386550086144c269853f0f061d7c1b084130192244c374807301c60eda064c5390c8e3bac6388c8508361b1c63f8671069e182c7a740ad826e0b8c021851309a614fc3c387851af21e0c3928d91019211e40568127028a035c023890c824f010c183831b0cb2292c2248a510d46287a056c0c908f2010c28984d30a7e1e0c6fd80ad01ae049c54d809d153a23746d941278086144c269853f0f0a35e4578891281930b8c27380430a26134c29f87870f0a35e43c1875f0e4a36441b08413093e24e406b80e3008e243403983c707762a3426083bd089a0ff421d8e7101360b6c13480c8808f14bc23e849115e2123c320838f073e29444368663057a0ca407a8d69053e1d640aa812702520a2402386ce9273127c09b86550086051418386591496016e32c851309a614fc3c28ddd00b6294232cc4d3057a3e9a24fc4e70086144c269853f0f061d7c1b085390826127c05680e30c0201cc1e383bb097e0ef4546844d087231cc2f886590d8d180628984d30a7e1e0c6fd83610a722a6c04e860118e61e6e74286c68c031e6c49c86010ea1127e27380430a26134c29f87851af21e0c3af8413015a035c0718af1122601cc1dbc3c707762a4c1de844d07fa398421d40ad826e050a02dc6470d3a3bac20d8c708087016c05684e51c6a03942098b450a42151c71e858d076e047407e811b056e18f47468ff300863b848298141024a04dc183852f0d7e118c6928a730a362b2c34f87c50f961e0433e849f09ae1ddc1fe8ae09dc313940728413168a14842a38e3d0b1a0edc1c983ad09ca047407d8ee09c6b3a3471a804314d93cbe192832914813b8632985691dc11ce619480f50e723f245144f13968a33c4072803702353c3616389fe9d1b016c05684e50a42151c23d8e8d1e1a0af44804f0d9e1a016c05684e50a42151c23a847b1c6a104c48680e520ea03b40a083071e253c36746805b015a3fcc27285210a8e11d435f8e3508262a745a28cf101ca414c83a8037024a04dc07681410236405c18382b71b853a3602d80ad09ca14842a3847508f638d420980fd20ea2432555c335155538d60218e3500b602b427285210a8e11ec4824e3580b602b427285210a8e11ec02d80ad1d1a139429085471c6a0b1c15e8f0d1fe6145c244862712261954323904f06d30da461c4f0d89ca281c52990571229341e1cd8d069d1b016c05684e50a42151c23d8e35099a016c05684e50a42151c23a8913120e412c32f89149c6b02b402d8dd98d7e3fca6dfc30b1205358618381469a0f133428b848c98d30a147d1498f8636) (ReplayFast.packedGroup 6 0x152428c864715e237547078da901ae0c1c4b181371c4d152642a8ec112d912be4268ec112d1100e0188915006221d443b804715160d8425786c71546134c20c87871c7e100c4ba81330caa38446424403859203bc83784031c9d12be0188047151633d41448975153a0b248378dcf0807299409b8ec687ff032c05780c6876f072c15a43b39d863c021d2c4e505eb11bc2a3428988de3652099cca509c203945a2813502660ec40108e691e95059e1fd83ce80cb0e9c26f82f500ca0fc2045c5191c1d00c61d2803114a20af4194808b1542134c32c85cb0b6e0a141d98a9b1ace1e0c6c8816705110ece1d2803114a20af40458aa10652134c2db82850cb20ffc5318167860e0d4c7d1408b874a011c544851f07661afc2a54031808e0e9429783b715423a14531812b064a00c432a8a9b1ace1e0c6c881671bb6054c2588aa11ace1e1c3c087850a2211f4269867110da21c41ac8e3718ce34b46328a050d061ac43208649058e1dd4631867f0116171c21b859308051046202872087ff0c9409583070282035c072897305923f5a018c047074a2a24291867106b234b42858d6106c20e940238a891d0a298c1928031079b0b246e043b78ce20d647aa43b388e2244a1d2c047074a0edc1d9856f079a0ffc18586890a92293470f8dc687ff297c52e8a4109a6191c2e543cd8a460f3418586891cf615244b08a4d2112371a1e6ca5f1482134c20c86590f060c1c6c88d69024a051a1d9c3b7079a19541ff83b287d718ac1f5842a87ff39ec192812b0b1e191c7fe896d0a2a1eb471b8f0d024d0ece1e68655074a0edc3388a5f14ba134c28a84190c8e1e146bc8ddd0922035c1ff83b30b1d0ffe27f86830a163eaa1e6c3cd1cf60c2c1928047074a0edc20883610063148c33886a506b234b43018c510a0e1a3463184af006211cc84388cc879b0e941db83ff14be210442180470822148c33886a506b234b43018c670a0e1a34631803118ca125452b83cd06b2113c2ec8c5d0d32186c63043ff874a0edc52f84d308321e1c71f88411086011c20885230ce20ecc341850707fe371c31e849514ae17641e6ca5b19aa116c1e68e2c8bb30d8422785d908e6240a2ecc4af18a510465428a590c7604ac1928e7b0f5a049c1638600876f0e9402384110ade176432a86170c8e387c52e83b70e81185e35f8c848bb3365423889030a9224022b7ca59148e152615e87408823011c1d2865b0822147c2b7864714ba39ec4b686bf0a9115be1d2856f0cb619542c7c35918c9104652c8a830a32191c31984108adf0c8479786711ea90e9602385d91f0a1ba4352835320ba319c338866b0d66318c0188c650c8e0e944c28e1f076e134c36743a586a6319463386b30ce212dc34885231c360e4c1d783a5057a19dc41c8c5f1cb6185c0f643a58ce20d4c1b08c45210e0b72018c6550ca612242b785e9075e163c2c08c6118b62ff462f85c30062164c2f983a50e8a1e9a374ca8509a60d4c82e8671148e0af4367c6590b6e0c1c634465b8d7e02022ecc691008e0ca432d863d1d0a291c70f883d1072148c82e84b70cd619bc70d83af1c1a17642b6465b9f0a0ca47428a4d09a6145420c905d0f0a1e1c32d8d790f0219f415b82c912c23d1406b8af101ca292a319c2c7059218064fe8e3712d116de33180f50b6d17662f281ed880e07b42ec45b7853e1ca470c86ff0b6d172e39387b50f7a364470c85b79ad2169e277853e895f0c7c24fc5ed0859106628a853e880314540f2c4d31fc506263018f6281bb1afc6c740998ce22d0a02dc0991b85011e0f2805b008e298c55483250cbe1a2c7458eaf09461f6470c80dd03122a82023c1e500b6011c28d80dd07c204ac192830b0d12010c3d287ad1b8e049c31e82c9210e25d21f0ca5f14ca134c32f832d1ca907961f081e512250ffe183852506423cbc1b186711a5a142c6fa814512c6035c74c43e180b6011c20980dd03ca298c550812b064a134c289853f0f5a1e0c6c881671bb63cd40a984e101da294404d9057140a0b1c1b882551d2e039a0f2c51b1d1a134c29f87830f0a36443968ddd07c204ac192830b0d1210f46ed8f351c1e169417582ed07fe1004079863f050e1c5c0f243e18a363a34269853f0f0e38fc02d804707c20c1c0a080d701ca258c1648e9887c3016c28d8e8d09a614fc3c6873f0f0e38fc0238659148219c41f082b7059239fc4b143e186da0ecc2858ca512c63a6406b8fc080b7016c28d83e108323a34269853f0f0637ec04e891488330f8402d851b008e106474684d30a7e1e0c6fd809d14a6149483982bd065203d47bf441987c20d840238eef0d8e2c5402d851b08263a34269853f0f061e143c38dfb1bba38fc04e81370a4a41cc6f68ca5146225d418785e105923a64640869d01ae16dc31e86330f7d0f861f083072002011a1f0ce8d0cb2016c28d84d30a7e1e1c71f87851bba1a4429a80470906104c74283e1026e149465290730bb614344b0869d0b960b2474c863d0bde035c2d343e186c204dc2928ca520e60b744b08a1f0592272a06ec5391d19026639d84a30131016e171804706c23a3429c84d30a2614fc3c187871b22127c331832901ea19647678307024a37d42188972808f016c02380dd0a363a34269853f0f061e346c88dfb0e7e027452e8a9d064a3cd40938e891496)) (q (ReplayFast.packedGroup 6 0x197c52383ff1515097623e85151af6178420a8a5681cf289c6bd8a2480ef01dc41b84d3025101de5a2908709c2329484780771e2633c41328d9f0b1a1f04073850b060e0dd415b82d306fa001403585c109861adc702819d0926281a0b3c83709a618f432390870253145452e8a29150635d453c40c980e20322062c527168a421c8188133075e350a028c063006204a42938167026e1b644228847204e3b146888a6d060e035c06f8e8f095e388c224876d0d0a1f2c53a869d0a6a176c215842d0a06101c20484051bc239a453580fb018a113c0288a6709ce0ea472d84c482cf04a4293851500c600c4422884714aa04cc3448d1114da11f412e80d7095e18b40b3876884bb145426981410c920c1c23686cf14cd061e29384731cb210a42ed83991f2d04a628a84d300c600c409486d914d234445368d7b14ce139c03987ab01ae038c74783c7089a29aa094c51509a6018c018852f030e29a452a8d1114da35ec095868914ce04a419b41878a2a421c270863d14d2175c0738a671e2603f422882b71486198c0f2406d8632409a031c03100c623440368137030e0c648138a84830f00c4537806380da00c4031818704b90bf676d8dd1095d061e09b8319204e05340c3896884bb018c0cac03112c9018e0368063006204dc18c90270a2a19143c387810f0637ec269814d067a0a0c0c38a8b0cbe392c5238df1056e194c33e80d70c8e4064541406380da145432287871c7e03bc26981370062018c5348ec508e6035c329810f0596015c4fc80c98502032a031c031108e211428a86450f0e38fc3c087851bba1e0c6c880ef09a604dc06485251bda41cc51185e10286035c17e8653021e290c15b82cb00ae27e4140806304ba2c32031c063032a36842de81de819319546888a6d1ad60324521406d8d6601b44b741018a4e14247658d7e80db0404359806d076225a23cdc5091cb10ffe360834307150ec629384d312c61a241d8896d0c8e0ffc06b8e230c5a0c1c3a0c509028d0ffe28a8740876309ac1d8847307fd1e2642c80c287ff1ff43ff83fe87631ff43ff8ec508e60a0c1d880cb0092031a39cc5db203a08141088ce88d671acc080806d150a297c344812b09b614bc39c8ffd152e11f428c875501ae12bc79387690bb61ddc3bdc3fb1cb11d5628c874188e6192239cc86310be11cc14180cb018e01241d880af1d890ec629385091afe0ec421446b38a2a19143c38e3f0f0a37743c18d9101de040403687390eaa04ac3448e891e56053c190809b0586145426d87410d66015c08780d71d8a050428483070d42176c72c47558e720b2c28a86450f0e38fc26d80ef14b2210442189f704fa11cc1f08ed301951ce626d865301ae03bc28a86450f0e38fc08a80570f06364439c812b029e026c359474195163e54523473989b603bc71f811500ae29647628125029e026c23980c4820300c44b2803114de03bc01885150c8a1e0c6c88739056e0b2c7318a551e0627e47448321008e06240c881011ae20aaa39cc03114aa136c07785150c8a1e1c71f811500ae194c06b87831b2204ac0a7809b01860504130831e80db00c40a6818700d91ba619083070709097618386a11d26030a036c03112ca01b416e8db709a600c473186e90caa3444626406d806225946db84d3006203bc83f87830f0a1e1c6c88ddd1c7e01b432981150dd2035c02b86551a223134170814105020c1c0618e931b8d01b607782b70596211c52a8f0313f204ac2d28671029e288c12e809b04c201b406146e98a4a41fc3c38e3f0f0636443c280ef0ca6045406b80570dd2288c0a18125029e026c13d80c28dd337743ad851b1dfe178449a86e88c5b3a3c79384490fa1105649a862d082a1f32390c5151c8d1ba6292851b0d3a1a8431e84f5093a366c1cc8ac308a2108a156c65f0d0a0ab2367c6470a2a134c711869f01ae1f343248e1908923312359c26b01851ac6344830d0d3d196e135877a855b3a040f2841b0559192629381411d8a0c1c32446538a2a41e2324c50908521a7c1cc90468c83221c4448ac507c2283a319c4cd1f39185e82085211dde11c45dd8ec50a12396421485e90c3a0ee401b80ca8c03135c75045d995fe3aba2e5cf3f0851171e2388d948a9f153c3d745b7832241922d3c5190b1f191c707456f88e610aa02dc05b06d900862ab802087c311cc1f0440388e6031a1f0c2811d8a15d4065428981ae3f1a093c44b1e81011e0c8867106b20aca018c03106c2049c554832d05121b1c5508c671bce29440238a9b0a221e941a58a62808f049c0188aa905122a841e58973008e2a24439886f0266244a1e5c4d3065a197c077906b1f5e0e963c185a705ed0a2602381271512147c14483a512e50a260938047151211a453f84d70062147c554832d059203bc8358ed114c604dc6fb412780620d84201809d0fb2386414486c70a921d5404e87d91c32152442e8ec112de049c15b82bd1cfe2932093c09d0fb238642a4885d1d8225bc3ed873f0796049c18383e1026e37d22a4c4d308310a262018047051213942a482f58a3e0bd22a4c4e5013a1f4c6bc8549056e0b1c15e89fd148e3e9407e811f01ae3c4c2578a828a9302743ed873f0fa635e41e58127060e296429081371bea051454180d7095f14645784289813a1f4c6ee8d79065a197c02384af0512) (ReplayFast.packedGroup 6 0xe8242ac3231cf1213679a8e0b0a9120fe3238dc682a70cb46fd8d9102a51bce37982dc84cb09944df4755868e1d5203ac47900e90f2626983c88fa3132c7f547cf89ce41522e7c2c30b9d1efe28a8e088f73052c58647b5825637ec6c8868b205113e62f6842e82a7054c0aa84f909551ebe09b831b1c4d13de2f681e904c60c6c11342a18f060a843af84f68f570d4c7a747a7865a1cdc39e87b91bf6386457f84aa8f37089c3d18220882f0ce420b479984222e423bdce41021d1de634286a08ee32c243988abe8ed3386420c473589aa0aec7d346ed8dda38fc6c887870e691d563608f928e8b386437f87358c8a13bc758473189aa03bc19a86690dce3ebc27782f68e23135432946d5954a25c436a8a4e8dfb03bc0aa46d989aa106236ac51509aa1b9a246c42109191b3e73189648d67144454146b1859225d21d2cfaf01de134c32f8eb907491a8e7b48aa88cf718f48438d108cf3379c554465d890a3e4222ec5150d41101605a845d080a110a32dc137131d1036077840c8c931a2428a84190c8335dc350462d9c3e294230bc5ed0f350fbe26f83ee8c0316fc1f745d98a4e142421745d78e8a1e622c6c7310e1916267cf824a85431bf46c887610f060a8421d453588ce3de21fbc3f70449140e5b18ccb034a3382133c2670f11129673584908247048c0ab448d81ae123a234c09b1c9910b64b282cb13f110468208410882b0af41648976882311c481385090b950e1e1c3836c880f085c61a43ff85ba31121fdcfd71d3213bc83b43f7848618aa1f2c7350e210f8e3bc8e1287b3010c50a43cf869619721e3c63704510eee7a8873c8763197c3e743af807205fa1d4c2e118890e6616382c912990e1e26987370e7a37ec70c85d886cf05cc0b782b4866f010c54242b18186032c04d8449087509961969016831b06ac0c6425d86c60d9c6164099820e02620cacd911bb5059e1b28c50818b02d479d4051806229cc0b38051018a0652028ccf500a107962f6827b0451061e1df844b07c5059e0188a6900a214e402141298b12161c70d40db8d8e313a062c0db018901d625f84b70b7e01d206dc1290062398c06d412981de00c40288167030e036c165825d0d0a11ec6ca883f0c2e19546888a6d13f2288c06b8b8705023c9c1088c3881b701440b380dd1b1e11ec6ca80ef0062079432f84db02521b5468880da830f059c0288e45097212dc06e846908f6365426d80ef006214bc0c382b705960ac412e87a911122b245618a0f08fa146432382811c763bc41df8ac684bb037423d8d9509b62bac50986170a32191c14080d71b9a032a0c3c05108d2104c077803103ca1ea432f8ac9158636c40c3864083cb2bac30b818781ae373a0b3c03100a22d9c534412988e6149c088811501ae015c76280cb0a12187421640c5806229ca03bc47907ed018e197872080a3018c02880770252031403681670cae217c52f8a9703ca1a2423e851901ae3c9c25785db0ed21dec1e741679ffa01b415b82d3152e133452f8a4d0d12198c1448754825300c402888d1150901de0188a6f00a3014403b806d00c604a4039865a80db04dc036412980c6014403b80c50252061c32b81671d1e035c0a081e5060e212442086890d9d059e323852709a611240b380d704ba295c2278e2514b50976257876908fa145434483cf07f618b20b3c51502cd061e23986470a2a134c0b381172071059e76281410a120c1c0c3412980c6014403b80c50a2a134c094885710b6059c29e87870ea6079453c828308e638940658a8d00ae01c41f285af13fd07967038ec482cf29e442d88570892113c54682831c4a032c7628061020104a615b82d305ae031452e8a79149627fc09580f5065e16bc3008dad0f6a1ef46c88e1902ae334c04d84111519039e1a1838680ef0144269806300ee035c07280e30252059c2738073078e079412e806300a201dc07280e30252059c03984e7078e145426980e683cb1454269864701cf2a0c546844d01cd059e02881290632018c03b80d70a2a0cdc0b384af0ed235e46fd87b703ca099418c851509a635ec19e85fd1dba2a020b3c0510252018c03b80e50a2a134c0b3433780a204a4031807701ca1454269864702cf29e4541845101cf14f43c18dfb01cd04a6031807701c6039406b805109a604a42738073078e059c323825d9d1e12bc2248d7907761edc2608e71056e0b4c33e8663148e113452441678a2a29745418a8d089a0ff429e87830f0a1d7c1e78ddd094a169421d8a29013609dc061412980c601dc07280d700a214540b38129095e1da46bc8dfb0f6e079412e8a590d12388c1838265850617f41c683210d823b6c545425d8a2a134c2978d7b14ae04ac344833683cb134c15b82d30cfa198c5238d7b148904a628a84d3025229e4541831d08a214f43c18dfb04ba0adc16981e50cc6292a0b3c06300ee0394028851509a6191c0948a7915060c74228853d0f061e1c6fd878102ce09766b685fd0d820c8476d8a9c82cf191c16982d71c3e18044ff407780a22ab403b40e786320cf454e8edb1c960c8452582d30bf901de028806300ee0a0c623407780a2018c0b38077106e1454269825d0a7a1e146ee80e70d461ac452c425d850620dc28a84d301ce097453b8a590d120c3434f87cd0f961dc43c0848d07b219ec33c82b70cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x308c6108c070ae20f742cb85b4959331d41ee8c6a94d729ac612820118a929ae10c8205183d299e6428c7b0cee313a522c96b0bdd215e2d185cf8b9e08441028c188b9f30940fb8c348b472ddc5c181f916e910c63318430832f065c2d1449b9b2e126a254c0f10b9d0bde25484a705ed1be63e986f90d1612ac6ed48519e02050a424c03d1ef916de617838118a1135e0588f1888730cb42db42b1877e0ff4158427d84fa01c4061408b81f2360404584d701c6037c21c886310be3cf221ccac90872135c06f80e301f2360443b88751e7910e621c8a6b10a211244248a4510ae40843f44a4581f2360405887e490af318c26b485189ae039406f80e301f2360442b84d701be038c07c8d811d9a34843c18dfb064239441a88a4510a23a9442148518a2213243528a671e7a1a2c420443989ae037c071843901f221446c04a6b89ae037c071843901f23604535885190a6214479e4a6b889e135c07280df01c603e46c08a6b1a42215e42d88571e7929ae76680f91b02135c07180df1592026c3c1875f19ce13ac27a844f09a20c847288a67148a3c1c43b4a679ca23cf45228f0710e9135e46b84d69093212c424844d14ee317448345c78a22145454d44d78872022c07c8d8101363b3419084d714d629bc5388845108e31fc63885c714cd31c6269844f18e2339c3af87610f061f5c29e84ed1d5d31fe26b8ac914e9135e21c808b01f2360404d8ecd064204c45648e5106a202c482d891509ae24444858907089e31c467387610fae3f444814c7189a6197c27a84eb1cf9135e54f8a7b149a197c15e814309ae143c2938525150a2a848248a9690ab0af442a45c781f2360472880b70172378482d408b811624a423d8912811724a422485211fe6139407c8d8101363b3419082f508c611d43629075011631fc63882b71b92035c17e85c7150d31fe494847b1bb22452045ca6d1532022c5414c71925211d4766832118e229f4639c4cd151931c627280f90a420bd4494847520ea118c2248d8101363b34190813109962a345438ec90b8d2a36323865f1d7910e607c80bb1b01022e638851b151a29e41df84d701162a74342865f0872375473e830b00862a5c52e8db9136910e6190832d1d9a26d2045c4131bb22a5c7d487830f0a1e1c3af8ddd0f0210e404587270be229743a88a4a98e3146c3238a8d14f20ff41df803116223b3407c8d810642026c21d875f0ec21e0c3eb8cd31db63ff46ec8e108b8f2a645488a7d077e0ff42e3408b8eba022c5414c6f806a046a634c0b11b01318e07c8d8101c6037c79e47b381de0b243d94c5f82561c8262ec52702623cdc0a14c5b826612ec678442f8a4e1d042174c539e4a320a281c17302de0aaa180c13b0d220d54180417582ea322c0d8850282eb05d40de8502989314643238e668b6f1a141878e731d5d16260c885b70c061622622c30b061e28e261ec30b154930a64dd830b13550a26331828897ff26bc1cd89b497fb03e46c047899cd21e225ddcb1113752e466ac886a96cf081464940ad922202b44864b6382de05c41264b15954a0c2c5304b118c8e26d2586cb0d1ff63bdc6754b0d9952330c0fc8c989613074c6ce45d7868619c46de8d710d6d16d62eb85b495ff08741bd429385e60a4a3b4c7690f992bc63628d8e95d70d141c24ae189a211442d28d771f512b2e2698ef48c9b0eec1b7454f8a9e19323e8c51509aa0eec3e84245848a0d32564c35d1d9924a62728eb48f5b134c7738fd08f4f1cdc3d387ad1bf6128478448ef820a359246bc3451d9901a607d80691af9044607882c30221222615d8de88bd3197c1648dea86cb17a42b6425d889a3ea4444878282cf059c1b2825d188521b619c81ee8c9f235c477805912510ee62c183b88743106c1ed83a08a9b13942a64453886a114a318c631019a193a41dc5ed0855014e02a819d00a613120fdc83b03f608641018b8a850f18c414341798aee05e2285c10510da142c0b147d185762152236c2bb1fcd019623683ad1f020e9c77c80e100ca39d22a2c3450a89171e3e88e83087510462388411204e0504284803b085110462e38410958f0b4c84244c188ca1302562c0e5203113ce63384f318812b0e0d281b519b524de003893691a30ce44684937811e1e6a0ecc16d02de0b5c0ec44e989a613a246ec8dd126d2ab600d8019001e1ee2540c4cd09a62a5a534c65f1f7529266228c1d05d230f2522c83d10723cf2010c16d00421e82521ca530582281a513c3450715285607c8f8e923704ac07a832f02ad1e8e3d1823f04411e8e01c87a3047e089a3ccc91b0f3102a605481ee942706a471545d58baa07ba32ec53702621972507c0e3028127e64fc8dfd1fa127e626985429397191c6d449bf89b60b2433e498f8d8602024b3c2d31cfd061601a818492c3012c0e4807c9273329c65d81ad191124de5fb8bf903822ffa49ac13102bd246e48d8935040e08245e1493592362ee41098c289237085410b820b17651e6648d8799171a08646144799841e1e6248dccaf172a083466148dd91ba06dc0d98c4891bb30cc0dd8c2a8b47168c7ab434f86c20d3c6b142a38cd20a8a468c25f062e0e12444c52b0a263d1a443c36100a1198633082dc90e304c418c814690db19c435e44c18166411427e85010882056e260815a8ae300942b8842107ba) (q (ReplayFast.packedGroup 6 0x413440b44298a420e4c1cb846f08510bde776847b0a620b8c29584850a160ff42908e6d1b2a17cc09281310a86231445b82f71035150e0288817103e4134410450b85c614c424285211ee639b4457805102622052275cf731001109e6e98778817b212c43180bd10a613442dd87830ebe40ec04d8d910a260ff442387e9084e13ac44083230a163ccc40d450b97fa20143e888c289d713ac78c881a89d710f4461442789a216ec3c1875f2076026c3c38e3f0f021e146ee85130a56109c6c08bfd0972041481784eb0d120c2c34f8647107a1f4440144eb89a2201c44183a308fa22e2213c4d10b761e0c6fd8fd10ebe049c2f8903b01361e3439f80511042207c42a883d0a16204a05ec84f10a6211c43186dd089e13e42ec80bd0fc1094e1ac867104d2162205ec30905c6158c00d84f903de214c22784d10a861e3439f84eb017a0954213836f1eba0c8c3f540bd90a6180c00d8015049e094c05e44eb86120c841ac836d0fea0af43f544278c4e187421342538c06157c00a835d09d6142c127825304d20672275c5270cba1a0c22784d10a861e146ee87830ebe026c67384eb0fee1a842ed902a8bb30b8c27c86c70e160c2418f8563003613e40f78527072612145918cfd1a9639b42ec8bc50c3e07dc68e470b906627e441a46dd9ee6213a1f8c473107501e603c83f08db7137c8174497892e3fdc5a9450b86b6142a36bc4dd205d1b2634f8ddd1d6513e62938393072e13e2300c393072a138c23a8600827b04f47e54699899235ea340c393072e149c5ad45b38b6632ac64d81f717250bde28b82f68be71a2c34488c685ef0c9c37c82f70ee917ae162906c8bcf04ac7bb442787260e5c29384268b9f0b2432f8632855b0cac80341d78c8e145426982ac830b075c0c241fba04a07ea2dac4492042226a2d9c5b3041207f467645b3976a07cc5d445a3971e2e940ff8bc085f70c6417d421d843a1c4a2d0c5eb0bcd165e5d88b8f03e62e922c9c31d141910ee1df839b07fa061c74e843a89671a2c7578dfd07a9128620c84a11db1074e1df847d07361dcc259874f0ec2074a09cc4d5200d014e29b80b11d7e34047c7826b0492141409c84b90986014c2ad85a103de093a124c0b11d7e3404135824904a204e46eb45858366336a2b8c2c109d1125615d82bd12b910c6218873a8917068c689440d808620ba1eec0d708190e8e07886631d3e395c1e2438f86ba3eca1bdc26f0162100a158c0b31b010aa63da8eac83cf23840f388fa854f0c2c73b4297852e2892152c4cd0c8e1f1a14bd04111ed0a2e1648a2c84630d1449a41e7808623f20e9c18700ae0ac20e8c7331fe9073e265839b08960efc34041c996b22d440d08b46838f09b4145419786860aca0c7ccdd036e335a0b2c0591d5504361a2810280bf09b47d04041854e0aa40cb40098082017c102800916e100be4b485e112e50026004805f040a063c5bf400980be08140208b710012017c1028b8100be08142ed81f11612168a004c04100be08145b8800907ba043402f820503f22ddc57f8b268013017c10281f916ee017c08681c7039215ec10285c50bb607c4004817f15fe06045c3800500722c9c2a88b6f005e1d0c385871f0efa05945b98231046a08cc0ce8b7d170a2da478c85930be602245c481e707020c9c6d341c980be08140208b70838f017c1028041038e00ac5b881c9040a074459341c9840a07e45bb41c780be08140fc8b77038e165c02f8205052e01040e385970b260a920e3c05f040a07e45bb81cf00be081414b8041038e073c5e9823317e5071e0cf81d300be08140208d9306f61e7436d81c916e6071c5b841c9833e017c0fc804117ee30240e48f6b166d0dee0cf857b0b650a965f9823518050a5e0e38b7283a715ec68b41cf833e05a402f820503f201045938b7703a22dc20b4c59707ba15ec68b8164821b176c535405f821a30741bd8c2100be01045fa85db03e200240b481cf10ad05a6613857b07a605fc0c08005007200d45ba85510b0a2fb459a84211846122c01787430e3a309c0b481b1180e067414b82a51fc2306a0b4c9fd092a27fa086c37b00be01045fa81f1056e05a40bf8181007200d42c28bed166a403c61181c5021a25320b4c04117ea176c004804117ea05a460f820f1832074c6118c270d3219dc5524169833e0dec610857b00822fd42ed81f102d200245848aff038e309c6118b350cee16d45ba402f805e0e8a1bdc04117ea063e0f885d080bf01045fa81f100be1744610405f8bb601045fa805f02d2063c0e781d318462cd41ee8c1d0012309c33b8a7c831f05a40208bf503e2063c5848c22831f01045fa81f1075e017c59a804117ea07c46cb8c2107ba2fb45ba842102fe1c4c613848b14f229dc291884882d3176c42b405f8bb6017c42b40cd806a05fa02fc04117ea07c41bd404183fe085c5ba400983e21c4c7fb8ff5033e008c01e80350efe173c62e8b09038e073c2b88c2517de31ac5648c750d6a30440b48087071e165c020805f0dae1c2c364818f019a0a5c0048c3e8ae308145f68c211846307460383dd0ae20434020874b0dba017a3bfc19f03e22dbc2d18b8316fe2c9c58481c7039e15ec5c08b7316f20f742cb8041021a017c36e877f0b6529ae5358b7b16ea080c5c14c5d967e081459a4c2f9b1236340a145b5984a) (ReplayFast.packedGroup 6 0x2fcc6728cdb041604f2011c37f00460df40cf8c05034a068461a857d177a2fc45ae8217006e01fc0168d2307a61c1c210874880df0034002837506fa067c29b80f91d0e047c037850509260f4408c811c82f70c740bd8345049105ee0c5803d04da06040cf831d144e0de40bc80ff03de154c2ad85cd023e05ec5f98c090366302a0bdc17b17ee06a45fc417b804606040cf81a50342068c0e48d15176200dc03f857d042e343c1e983ed02f610747ac418b807a067c18e81688303062c0c08939035206bc656418b8316063c0d981bb19b1062e6448c87038232320c0c1a1034e122a07fc17101fe05e47e6801501720fe20aec5370a1a12f40ae417982e2001c00d808f07f105a60c0817f0aa6001c0f7403d807a0d1407f8231011e0c7405c8fcd045e01340b481db006a077a0b4c31d068a08c404780ff03de1584149831d0f260d14118808f0baa00f40b4804d05561e4c058808f0baa16a429b808b0262359425e87550b7e143429381b5122205e40c541b5948e25a45458a590bf22a1a0c5ca311442287c2fc895082f3240c487891315c2241a0b4c5370262359429084bd0a1900f618e8231011e07bc2e6834501fe02e47e685d5045e090c46b81b706fe1d5401e85a9036a253450389f7140617e44fa403d93e605a463b8c7d007a30da0b4c37f13e6008c1b08307039e05a42db8c09185630cc2cc829d03161c3438787030e5605e41678bf70cee1c4c61c416984222e0401ec21104162dc401e803516fe2dcc0b48b26839f008c6308c11186a312c63a8599053a284c386870f0e061cac0bc82cd180200d435a41b791ae08c41a2822f07160d0416f411f81f201bc2e0411d823e13141bf82d30c0e19d2037c4e700de04720dac1050cd904f61b08c1318122fac5b98bf3182200b42e1857d0e121c0c369871b0bc609642098421036e06d46068c0f169e2cca05ecd6f098638a203cc35100f201b405e807904ba338c09e81cf203240bc06b84df113621cc26985150a7a1e1c71f87ff09a6194c08882b7059620f46f8827f1045073e05e80790632003400f8294827b0f3c12e813d19c502f61e7807919c6214c56283ef05c6195c22c83f51ab202f445f88b5115a209444f851b0b5e073a05ec079158a338c1e782e30cae11641fa83c91ab20b4c15b83ef0b6a02f43c387810cfa198c32f833d11090b8e1f78079158a0f3c18c8ce310a61fdc3f9890d05ca0b8a1f7c06d00f10f3e583807886a30d44671825d00a21fb21a8c25d0062338a172c44d0fe10b8e2ca8e8e84bb204c03c83511f661fa202fc31900bd07ee13183ce80f301e442141d79bf6410a0e9c47b1251060e362847b0a9901e603c8ce2819f0b4c073407980f20b8c06781d303ae09742b385570dae1944578800d003e060c0fd829581d605020fdc5670aae1944006856300360c740f785ef172236842fd840c83071484362854b1ca600342b1801b0aae09e413f861f0c4a07bc0c181fb06fa299a0fdc1fb0fc1097643181d7819e074c09581d704ba0fbc28a87a51012018c442425d85c6007c2b3829500f2158c00d86c11882097419082e509e6316418e81ee84bb397c03c41d7819e074c03c885303ae2c4c84a84d3025617cc12e83ef0a2a1e944598f730ff1075e36081d70f0615241f7c807118e0ccc1d241d78d821ed443b41d3819e01e4429801f03ae074c16986570ff21b041f741d3890a0e4c5a28b910fd2134c1c98b451ee61e2c14181d310fa21ec43c85111af5074e33180f50a56216c42781d31095121672e886287df0b4c2eb41d780f239741c98b45019e075c03c8e5d07262d140678f730f160f2443185b5213237f405e41d78fe63dbc48640cf902601e442983ef019e09b41a081310a6e0b8c24281d70a1639b429284ea8a170d0471883490d8212e41c5902f0de5075e7b88341026214dc17184851cda17cc28785250a4e16741a28385056e142c32f81d7110622fc45883311a7d075e0eb887f116a0cc454641d78a860cc443e81d710f5150e32f8a8d1cfa1134455450b918e22144608809116622ec33182c3089a191c20040cf80f21b140678fca89d70c1c5c8883d10c61ffc439866305861eea1f7c8d700f102f67d48d21115501e64298847017a338c1f7807909d60e4c3fb86890616371c31e864709c62432275cf730f16142c2758e1d00a2205426985130b761e146ee881f0b1e1b6c40b44eb9ee6134c2758a8b0b761e0c6c88e151ca22082285c9f9089a213a275c4eb101211344fc4079817a01e428580bc87df02f41f780790a173c743c587f280f3218c820807887df338c05e884710a6142c1f7883c89c7137c18943ef87de1b6c27143ef857a198c2698393001a007c1ca801b002a3dcc23c85430e761cf43c08e190cfe359c2dd85a907de22a22a1c4791ee6134c2a185bb109d150e15e88550cc60e4c3c387811c7e19fc2d483f300ae0f14403450b99c602f44238393168a1e2c3f584e389c61cf470c8d671219138e42a87f688eb191c3644079872600341ca801509c6180423a807888530c8c2f342f7903204f602188ac817b211c42980bd05ee10a409e8dd90fba1fd43fb8e7b0fbd04f635f813c88531b5c21487f50a42159c17185630d2e197429c800d003e006c00a850b1162010c40e450b8a42159c17185630d2e197401888151042))) (q (ReplayFast.packedGroup 6 0x3c7cd40eb8016007407545018a023d0a2cecedf1b01166e47688d500b2249a2ccc0290dc205da2cbc4fd0e81163e08b81408b1712144dc4415882a264415d8ab887b30f6450c458995f2010c582458791b2010c4694585927e010c499458395ee010c58145818a361de22bdc9891292010c4c844758cbe1a1423a457995da01444eb457784122fea2b6c0cb0c361e620d5c1ab192105fe066817f0072046a0d3c6f1034d0bce17987c88ac33fbc621455f91d6016448f4383870631622aac6850d122b72204c6470b5e1b2203bc07300ed001e00384088327064c0d444098812172a218c32b0f2a03c4218454f86da361c4df454d977626e21e4c361039908560b6821482f70df41e4402b805605ea01bc3af006d014e1a2805284330e5410c413b8d2204ea0bbc02902ed058e1ab81628747136c1d142a58a320a921f0cf7307c10246085809080a7135c029454b8b0e29120bac05702e9150e19986f88a4700c4471449780622322242c2c912850d964cb8e7712fd092621a8248859f0af44d441ed8ba2125a08fc26f0c060d4c1a8866b090a047c348852308e60d940f6862b059e396a10cc5570ace0862223c395072e111a1d3c3a7085514ce13980c288cf01e42338202893f11cc24f451f858a41ba225c4d908d90a561a582948877132c225843a898b147c262452b80f2216228ec34b18a10aa619682a88a1b1144748421984320e5c7cc80788a172a8c7528a4c81471b94051450597fe26c21ddc2bb077512467ed8490860b19c41ad901482770d5409d830489e70c8c70141b1981230cc0d88b368947377c20c419589460652236c2bb1d5211b2262c46f093d126e0778df282431bd43ab40fb81f60482127c0b50f26093a091c12b0d160ccc091434384e2399211ac327061610fa0cbc0fd05a619c40cb83430d8208d433941a3834606021b2c5e506c90fc66e2872683cb0fc431b81e4888f111c03c43bb865613541b6888909da0eea17fc26d05fd10fe34285e90a2a13546f284191caa1e0c3c286650cce37ec6ee86ab0ef215e42e1854e87df147473743d1812a14321e7c5591b5e0f3a10ac171175a0884414420f88a232d20e7c3d119ee168c0fe8cbc82b718140598467088614cc284815a839b01bc4b881cf14e106fe50089fb08a227f20dcc2d71e7106ce1cb83ee8353086412541a3835206cc0e681a31a32068466f41a3834616120d4ccc1196606fc0d48b4d039a32420d9c1b916c206cc5ae41b983723d6a101c395072e10fc03c41f5961a085410181f5041e3272101ccaf0406324a10acb0d1ff608548304493872a0e5c03c84671e45101e04780c687df0e542038078860729741f78a988433181403c83028387070c0d681ab165d070e59481c3174108065958b9d03622eda0fbc2010926126c0fb82188937124c67d820d1755124e107821103f22e9a220ca07129a28044cc83a5140500d60bf80350185101e2338440856713142498ca681a319b415980d11e890a3e147849a87df26d454e87a5152d00b61f7802d180208245c143ef97ee101c5bb41db83b60fba118c39d043708c410d41d183a2386a0f9c1f304122eba252c4a519650fbe1f784f3042e2d9a279cb8d03fe2e8a24dc49b1955131681184c489d72e640fb8ca0898b325c0fc8cbc897b166c2e044a599e607f45de44a19a4e085c5de449b9a3e07fc6764495973632cc0fb8ca2851f0a3c66381f319fd0a3e0fc900c84173434698820b196d005e147828d0ac2005c0f74493914e33a2245c2550b72082c1048bce890b182433787aa88b302047f980ea88a700e46c485550f4110b6035811a883b198c83342918af20a4220dcf6d0a91048e21f84410be2026c09186ae881b0a0c3cb43fb826237b21fcc5130ddd0fd61958f0687df076c6578cef03fa2ee21f6c5190d0a0b2432f86471d6e18ca1f2c36f0e6e1cf46fd8e1909410f6e7398eda84bb097424a8a3487a3168c1028217192d0f3e5a98b551b490f261bf8c3a835f0d540d743a18d7a185435b41778aee06f40bb421f8b16087c3d84399931a167426484cf13210d460b7817104950bfe3608e1685cb353c699837f1a91018e0958062808f0b4402342e3825218a4167c5830b02386a11ac23507150b361648972853b368c79789aa833315b40cc86a6852b064415a4163820a02c40b14293804e18c212ec2c9092a254a12cca2d0c8e28a20bdc41b02f509262cc8dab07ca17d210cc1f51785080610082191746080c5d94219843208146754201977233bc1008d1a84631ce480e81f719ed086e39c8d1483b7076c104821103ee32720edc1db172a07cc5d541db83f2082c5c541cf858a280a0e4c4830d0d070629385ca83771e0471f8ea6836f25a44a1804312e105ee0bd83db0e8e1d9422941b58b2e06d465381f7192d06d610481fd19d106be09d82fe834f191c683419b81ae3b8a0c7c32d0f4d03e674280f88317086c0b4411189b604420bdc57b074101963408064827b144c34c409f806a258204cc3590131025604a809e823f406c03c411d96c62c6a08cc503033503fe26684a481f30d6464a40bb89aa0fea037c399085900f61968aaa806f1c4c24d402d841608445b84023807a0c740cf8169063a05ec1ba817906fa07bc2e98251017617342b0855b0aa6092407f85d506fe00f40b8806f0046) (q (ReplayFast.packedGroup 6 0xffa03fc02b009611ec4948d9502aa1b145528025208214840de831f04f636140e28eb51e622bd46c28049013609ec18389b9065a015c03c807f025606943e287790bb607f411f8247044a061431541fd897212dc1b381fd00663f9448c83b7055d07f60a1857507920ea20e2c5ed0a0207fa0dec02b02aa012c23d89290d8a26e41968521004a0c6c516826f037a358c16e80c1863604dc0a1803301820bbc6868bbf04220824698821f196d06f6025847b1252365475a90410a42009425c84b7026e031c0a1804900663f9414a8918834b1a142968d911bf63b6425884a702ae1ddc4f083fd13bd040676285090202002c0e0415582aa012a0bac68b05d901fe56b8acd15a610ec56a404b922200ae015804b00f724a42728521004a421c5a287c307d211bc75d404b8056139411680251e3a195417a8ef3006215340ba402b8d8a00ac028822d004a0c1c242847b1d6a3654263854d1ece1edc6ee89bb03fa3fe46dd869d0be2146c2ed8a8304de0faa015c1a5045a197c35285210d8a00941838f1d00fe0c7c13a802b0d0a00c40de848509ba1f0c6ca8deb00f63c543098321009609420dec685038a0cb40de41a58a42009429881371e3a2144117848309ba365417a862708c6184c0d28b1c845f009409b85211e3a0ecc0a1422d811605542908025036b3c7400940c1846206d2009c131002600544284013826221442d18005002601242ce40a3926a0304051422b9b6a25ca10ec9090086238a102c6cf1ac500f601e8b19156900f601e82048437090c8084205939227020f6c943006225c20d2c2f907a105de0f8831e8053090c11c821a804b00940bb80290111049e04d86fc819714b43348f11208500a6014802502ee2442014c1a5011600a401286bf019611ec48a40cb81962452014c02502ee00a40d28f1d004a1b14183820508de118c30d8621060e049c18d8def069e0b7446683ed121a07b40f0890911ee23a42f086ba824f1a14183831f03e2233426d82c912060c9c7e883b10fa61f5c3ed89090fc61f9c483890b0b5616bc2d68ddd0ec21cfc3ae8581024e0dac31f85c307c508163428d9501460c840e2cc490bd225b2014c6bf00522aa20aac47b1d6a12e46344029834a00940bb82cd1e3a1afc3628307005211bc231861b00f2055418d83651cee10c434a8ab082ab0b3418f8a2f1bde0b740aa81ed079e0acc177810282ab0b340aa4029859a0c1c0e2831b005107fe2f6842b028600ec37583b907ed07166ca82cd063e37bc16e8154837b1a140de8327189217a44a341bd928a0fb44e641a5804a148c0bbc47b019505d62828c6c82ab19540568c4c807f13343238519092100ae1668365005227c41e68ade805339dc531402580521b1453880250c4e05d4313892900521afc362830700560a048208eb50af2365402884c7133627644ea803f040900ae01480250c3a1b14117826904c6288c0aa8f1d0abe00aa0aac627125200a436288ce8053009431386bf005205540bac23701450556494809b04aa09a4137893f127a1a141e4830702aa0dcc39b8d9102ea0cb447241758dfa23920aac94b065a0dbc39b8d911bf612ac0aa40298d8a1afc12a8627004a09a4131823701461874117826f0051028e2908d650972151a014c9290a7200a447a88e70b0a23fc163842b1b2e0b840e74029860e00a4471402584d20092043c5191c7101be2908ed70a8d00a63d9832d07b6236a012c6270c46187430a86bf004a01bc29089291e3a00a42a384b91b02028c0438263167627cc5a08b3f1662170c004824904562cca051c26316762d0459f8b31086a28ec57e89e100120cb41168b38810f2cec5a08b3d166210d42d78aef13061bdc4ed402980521112037c6270d8a1afc30e8623004a09bc183806f1b2a021a037c26f07e6098c6cb8921144624a4170806f168e2d7c10b8b2c807f16bc0ff82cb130100ae0048b3e8053110c25a84fd0a8d009631386230c3a185412a86bf0d8a098c0d28025043a09bc0148d9707e60ebc49480a3007e0b1c170802a807f0c1c49480a31b4a193c29085470972360401f40a39256016446c403f8b5e24bc24b83ed125900ae69c8d3d17c634ec0158d36804b069413186270c46187430a82550d7e0094137803f005101762c388c8807f14844948f1d0a8e12d422288cb02ea05dc2cd84351696355c667822b00b900960d282630c4e095435f802504de00a64f985210a8e12e46c088f311e223d421c88de804b189c311861d0c2a14e40de80a3007e2d2c1158c9f00520092051c6c5037a071431380a3197100fe362826304de06f40e281a50c4e095435f853907be3c7401f8bd5014724a4170403f807e10d449688f9125624bc22a843901461d8a102c51908e907fe5718ae915ca2b9c0fec5190c8e133481f41a584de02220bacd53199605d40ff822b1a0505de5eb8be7034a07fc5ed822b17bd02263628904805300a40ff81fd1799021e475892112462494486891f0cbe1a142658519081101760ff8d04805333441028b96804b021c0448025199a35542cc8bc8804b00fc0128b97179600a40de83df00ba05da012c089004a021437186d30ece115c6ab8ccf0afa107c2e285e288af0f7c2cc8457083e3342043cbe916da2f640438598851b154414642e3896e0b8a146c55b0bdd034e069828c8b47) (ReplayFast.packedGroup 6 0xbe4034831d004225ec4bc8acb06420c4a013c03b0a4a122414288e301e20b0c331831d004209e41c283210dda1d1405d83c50f7a1ca406b80271d3e35ac14f81450ae604943908630850b01a44a1806905f218ba12fc31d0042097a13ac31d06723f7414284f704ea0b3212fc25f15d509c619084190f06364456589c71d120ce455942538f0637ec10dcaa51372293c7258aa68077097c18e802115d600ea0daca9f130a297c526896f1f622a8a01dc31d00d20be4010803b070a0ce410d82c705fe06d44f3421b87320b2c10d42319552294439889ba8077409c2f684f90282323c2178ec3007635fa110c25313d901a6110831d00420b7c118827106860af40348351153e022c17f435180420c741108271068601a4165835101162a9c4dc8f6914c10d46010831d04e20d0c1c2832101160d941a84069a04e17b427c8c8f1afe10bc11480690dd50d9618e890d122a165417e4343863a423a15ec021063a0d0c118c25f05be0c740108385068e0d141778295057a08c21a8ca510cf226ea118c0ad046223a215ed0871e2637d46d782e705790d3e4d482c1137103ee1a289ba80cf019c07d433b88d60e9a122c305048a1d4219bc02113490c4e13c838485bf008446842cd8b1227aa165c5130d650a564db8337153d090e5328a611bce2902110c31d141d008602682cd0041087616589d08043013410e802114090876010824305a226641218279063a0c4c110802104860b4414a821d04f20c741778292852b09e418e83d6848701340108279063a088416f8e5d05de26647da8293043b14544fb8f69140d008601089bb056e08747ef883701ae067c0108243069e0c7413c83d703ca25cc1108a63052a38bc1998aa885972b7c4bf8adb0e622ac2010c21d106e035c13c831d1fbe067c11082b7069e0b4c1eb81e500420b2c19d854d137a26d458089b885973f7c06b835106ca15ec2c48333152e31cc165436581ae1c444ba833306c9008618e8279191e20dc110852502962ab407081470a12008424c833f09020e2403c861b10b236121b2c96d18e625c21a8c2c70e22258a1a7c21d033e090c16f433b93ce27ac7f689e4848709e418e8c8f106e067c50780df022e1e6c06189370486119c3c4421d843a24f410e89bb05f208744a0865f04422474199868b02561aa43ec86ff1e2e245c1698eb111b506d60da8b0485f30c7417ac2791f69087617a819f04f20c7417782f904390c4e362889c843b087448842ff866e26da17cc2f907ae238c28a8f6912290be617c8fb5137214547b48aa685f30be447142bd81ca0eb415e42f98a2a3da42a487831b223cd47da8a5285eb088448142c795b20b1c4e742ef8bda0f1c2174107820e2532171c2e3137638cc55042e393a22b6c3988ade859b0d0446b82de85972a7c38889b8820f26643888a008043038416886370bee00842298313020e12dc19f8b42858f010c56842bf8a7617fa15ec7cf1afd04e61988138855f0b4c50541ab94120b4c4a741a183420abc56181aa83430abc5a681a116ad0abe5ae8ac319650a6e19d81e918a50a562c189e885270f644ce422186720c5c0f48f2504be013401cc65b0f3600e4110427b81ae1c4213ac0f5066a390c72542658a4a21c2129c7711329093e27b898884931354077877b0c89091e0318a52818321cc0608aa884730a0c1c64237873e123a102c451198905ee0bd82048463240c48a891112023a942698986845f313c620829b182d08b63d180c282d712dc335816a8437245448081bd1205086656082bf143908161c18c2c840302f410d8300831f09bc0c741018a2a0402060c26d018107fe1a7820480ef139c03b41fd9d0a094a0f9c56b04310476223811c8387070c1004109821213aa0e7cbad1a6a1e620a8c32d02a1071672783c51ace0a4a0e0c9c50bbe2afa0decee71d49061e2658186836b3c5c55c418781ea19a423e852d030e3b520cac9ef13ba271c0ca86630b5e15c20d3c48b094216e20d2c4a503e612520cac9dd089e278a0c7c605049e12020c3c0f508fa04ac26583bf0eb213ec37d84371235054639b818f1b2237ec27784ed02a1061628a84a282ab14543b486d082430c8c15e836c823f12dc08f40bf84da02fa080c6410a910306301834706a202fe36086030eaa0d1c7c586b909fe0b8a055c5bd05fd008e11d802281470b7410281ce81130b741a781ce81031364090818680df0cb44714013802602047298655015a321201ec2650079004e00986c500de01ec00986c5045a26b203dc05114e101be009808880973b140808509000a0702015ca8b137a010c5534025832a1f12009c02b0d7e004c2728f1d00f60bd4545802515522a7455380310116274c4ee81a70b4d009601586bf154e00ac35f8031137a36e4009c6bf00561484362802500ae012c009806f208211ec75a8d95098e0c7c13d8d85038a2a2c05185210262050c06b8a9d154e146c358864712ea11fc05584ae80df009403786bf005626f40188aa680df14840da40138d7e00ac362801300de028e4de807f80a22a9a037c6bf00562452009c31b026e012c35f802b0a421b140128f1d1bde004c16e834f08f6028c777806f064202fc0608143147e28f451b825901ae146431a404b80561afc554402b82aa012c01586a50d8a11ec49489b9065a06f403f835f1ac6)))) (q (q (ReplayFast.packedGroup 6 0x18c04589a1060e03fc32c8a23063228bc4268a2081f728bc0af806301160c1c07f8145145a288c269831912ce288412c815480c7063407d8a3112a2288451681c11446018c84a8a1e80c728bc07d8a3101fe018c0da41c182be06341b0831e831b23dc07d818d038228c20c6c18d12a2057c18c80ff00a2288c18387351d0a28d20afca2f03be28a40af8b45072623dc414814a83bf3d8407f85950f3d052e0a58c5a83b3134c1f8854882bf25440af8a2c838704dc813415f8386057c07d81df11ee01445a481d9134d070e0e18a2303bf057c84a818c838728840e180ff09aa28bc14581d083b338744d041d19c0210620e1c1c3064a28820e1c32102be23bc4d041c1871e26820dac9a101fe135471884b9145e10647c1878714521494254418d81f628c20afca2f145a03fc26a84190f0e38fc0a080d70222287a07dc0fb11ed043e13f8df081f7057c4d080ff145e14547b48a2101f6043c514852513160144516415182a20db207dc10f145203944a8818d01f603fc1d28a2c831b057c4d040fb82be26840c6810f1452039406b80ff065a0ccc51181b512aa09ac51780c30a2a03ea0dac10f14521494579418d82be063419081b502e605c4405832d0666288c17d882c831b043c51480e101d2063405a41b5821e28a407480e1016906360878a2901ca057c07f87fb10160e94418415f91ee31a40878a2901fe23dc51781b509aa04c4082818d02be0c848038a1e831b05340ac818c836b04c40878a29194a25420cac1310a8a01e4086418d934220ac41480a587f6029208ac4d316c9043e0c681951bde06d40878a2301fe1324288853f0f0637ec08a8953208628ba08ac18d032a37bc08a41b5811606564d0810f144600c4516411581fe043c5118a1f0992144429f878d0e7e1e1c71f87831bf61c941958669022a1ab20c6c0ff0992144429f87831bf6043c5118a211fa228b2091c68b0cd2048a092c6ff01ea04ac0ab84330e99048e07a812b084a048a087c0ff0a2228b447b8283145e0f54025c65f0f061e143c38dfb1bba1e0402582b70c65012e3428edb0dd2021a003c52708e6103400380611bc2012a07fca2b002628bc0c68a23052e28b40ca86470a32049406b810f0cbe0bf47f680ff06420adc2d78f5f070904960928a2a831b0634516410f821e28c20c6c10f146206d41648a2b145e06544e5818d1fda31cc06b8321065607044d188ef1465070629080131ec906d64a88031011626820c6ca2f064e0c2c0da410f94560634511810f028b28b401889a0821f37642908a2f0026043c0988e1d052e051412e80d7038228e451a8c450646112c4ae41c1945e06542578fc50eda28cc3e585a6831b28ac517898f0d86195412c8c84822b135480380f105760eec1518ea506e2045418a858d031906d65178c49032b28a40ca84dd11ee39142608079052e0f4c00983cf0363360c3dc4195832a28a204ec09d1b521f5431e8e3f07ba36920cacd95032a11c447b41958a72079c1f780511341049e009908e824b004c0a0410f80260d5410041078a42004c20840a3877e113c26880ef054232d2044c089014503f65538151137103ee02b8248819b03340898d9d03ee030c11d81b1038608341088c5480fb044c42b404f96ee2dec1038b70809311cc141840d0676031c785804900f900ee2e881d08067301464082171711009e3428184804300ec0138277004200cc18e838d106e1b04647804f02b60d046c1822100f21ee479b81b4809f009c18e804f006600ec14a404f8c2e409a019c02704ee0084027831d071a20dc2fe86c10b2e035c190803312e62aa407e80fa80670c7401380210bfa0d1428a831d004e00842fe8321106e035c13b8c8f071a1b04019810709aa043c4de881313721a1417e865f1cfa049c4da4107824a145418e8027004217f4190883701ae09dc647838d0d82013c019897512e21ffc4a1810712c6134c32f907d024f2ab407082be824b145418e8027004217f4190883701ae09dc1c686c1009e00cc83d9073044208642928107021e26f417e89b4820f25d417e896c81fb043c1d2850f0a26127c57d404f8066009c13b8021037201c40ec831d071a195c064827d0c42186c0ef8e21009e023c6f040338076009c13b8033063a40f41778294806700ec013827700420c7441b8d0b207a42142fe82f50b2e1e8c06b822d00660c842408d85089211e407e8219020e0874115897305c60704093410789a6145480287831bf63b6c5678107032a1c444ba40fd906e0c7406f812481a303f406882aa84430c5c14d4219954e1b544dc40bb88a202ea0ccc4d52009049e56f89f115820864719410f89aa1bb432280ef021e1e0c02b8d91024e030a092c02704ee00841c2827d024a030a05ac0b50a550496647879b03d608fc12084471cd102ee32f84d309d213b41d840698a060662013c027063a0cda01dc0210b25009e010859304be009c54f803b00d2009c11088d909aa094c20c403b804e2a7c0138aa5004e293c03480271f9225c453080631371009e12f82f9004e01a418e803b157a270c55d89770f52010c5578ab7026e105c3d7403b804e26dc013893b0076009c17c8391058609d201dc2f9004e01a44a4899300863c5c127897c804f009c4d480270076134c17c831d01760c8413883a5158102ee01083128077) (q (ReplayFast.packedGroup 6 0x259c32a80cf142a018c063823b021216cc2a6801114c20ccc553401181ea38441998f4c800b0a0c0cf802100c6005c066801700220014141802100c60ce41c4858f0ad90046141819f004205fc0084017863200160058021000a006402a8077002e00341bf802106ea0a0c0cf806300fa068408b806100d635fc06a81a7024a094430680c680fb08ec11e840300fa167c0b9407d9f7e030a007c00d0d7215442a98603015207bc007819c80ef0154002801906fe008414181a500c501560108283033e018c0b4807c80330a0c0cf80210032014e0b48122803300641418021164a018a00cc2830042018c3cc82830042186c00c84071a6900661418021175a018a002c283033e00840bf8005002308e40bc8384800b0a0c00580050236030c07180df0169001600681c7033e0084029801900aa001403b817f0016060c141806300c201ac7df8b2118b61f040608629000e18ac1bc80f5052a112400887d91c3234846628a788023086c0088cbf041615347a6832f1c3d00460cf834f14860b0484c8a40800b00340cf800b05062c7c002800f00221e2200cc00d0042067c0bf8283030203dc273905f09c2002c031801903b615fc00385ee8033067c0bf818109ce417c0f7808f0032031a07bc021033e05fc1418181162e002c6238019001a417c141802100c6031c81c80a700d61e240f7848701ee076c2bf84bc82f30de40108063175a1e642e6861b080e21b20b9c28d0c5105c60f48062821b00340058a4114a60ccc08689a882df298c35189ba827f0c640098a5f15460ccc19889b70682293209dc071019218640f0402386320084098893502f204ec09f802280f3008403180790632004c7a481b902bb27ec50089fd15c227da0a2c21f18de0e72084c1090e0a32c209dc793047e17540ae4119801a360c3b58e74803318840d1400b8032002c422401d86420e1a005c00b0232210400e88750276203c09587bf10dd04ee08c8841003a21d4193800b01161ff426a813b03a221ba09dc08b030d007608c8841001604ec407801d011620e43fe87d110dd046608c880f027700c4433411990de002c0b881730276022c43a87fd0d0a135420c87831bf637e441c8b490fc903ae27b8062803b19c40b7817306b6041415a400b8232217c0058019101e219c02887e480170074005808b028a03ac22c86271b29061e43382c90ff905b611181f500c5046642f8013042900660c3819706f20e040b8816f0032182c1254019801a159400e8187032e0dfc00580190ab215a41bc811907020084031817102da05cc15981dd051e0a6441c4197801a159400e818703660df400580190ab215a41bb8119032e20e20d9c16d0042018c0b881a4832f05bc0b9822e830f0084031817102da09b45d641458a42004c7f84125801a05c436641238226057a088c26b039d03ee0068013036a05040718d7e81eb01e4539808b1376221c55240bb8636018a059cee31862035c12b895b00c501e605982b705ae0b4c5528a0514a2060c5508283011626ec023807914c601b419e8a89188e2aa453f83350b5e02ea060c00d0042001c1464079801a21bc0a58a9b011626ec0608aa100f210a453982831f6901e619780791551030604589bb065e14844948cf51bb211dc2328a89155229fc54985170d16061a059c00d008e2b1c528886f0296022c4dd85fd1a160c841a38a63155201e472e8aa080f33a943ec87d50fa619a434580f5153611f429785c7099239f43ac8449024a0ef40918a92808f022c4dd80131542011c4b38a51154a379c0604047954a0c6453180131542171c04589bb15023da429f8aa90f06364479a819714a1007e00681b900e2037c071826680371a2c843802100c60c3476d87d31bba021c5258f171369005607882c3038900360f98493001a1fb4249886b00621f7a006c00d01661b5c07d81df1ee61fca006c0b307262d143ff87e9016640bc26f884b10d600543c3802100c602cc00681bb1ee638fc292839305ce127406b8111109e208c41e8ae120f6210a00ac00d0a9221aa006c0b3205e137c451800d041e22c47b987f6801b02cc81784df11460e4c5a28807097221ac006801f003600543c1878700f2220c1a0881d0376209c1688145008e231a0a2c7b52012223a03cc0b3205e0e4c5a28807097201e40068397003e0e5400d80150fee0ac429a881d0e62231a07fc30d02a903ee059902f097214942b1856704ca38c434b865c816703ec03c839703ee02cc07f81451132225c44a88930c8e04f422f8890828b2e4405980ff040e07cc10b80790c0a080c22481450f0a37743ad839708be06cc108869b09ea1a1421182011149085e45780311029084605981f700f218141cb845f040e159c2ab865104221b1c100c201116e04f44504211872635442108bd0840f03fc45888b9016601e41cb845f11462e4409e4201816606cc2698203089214f43c387810f0a37743ae8727040204f4446875110f90806445875110f106ce2888515117102ce3f980791ee6077c05981b283ef07dc1008f73207a077a100c7f303ef21cc2498079072e117c07f87ef0fea243477d87f081f701e423180fa83cf04c40da41df85ee22f20e0c26100c506d60098f20831b3f24031415f83ee089c03141458596150207fc07908b603ee302820280c728b40af80fb143e) (ReplayFast.packedGroup 6 0x2264d48013136e0c1c01089ad017626ec4d585150fa2250c04489b1012a002c04c89b50093012447140998026359c4db4097802626dc28a83072086378c3ec863d1c32421c6b389b4811300844d689bb002626dc4d480bb13561f444a18413011200dc3c181d7137900de00989b71362144c4d48307006e00844d680bb137626ac3e88943011202563c28ddd0da2023e31e90870a99022600989b7137608144d780cb11c500de0448319006d02264d880890bc226ea044c9ad1352004c4db830713720b3c4dd817700d20a9409b8ca5136900de4d58013136e26c4289800b137626e42698ae10b4a26bc3e68e190a7a402c4718283006d021600989b7000a01d44de8019137101d684a800500df19840e3406980d20064269830714e626ec554897305923e9c1e68a511d0a298a034c06903da2592034c069135a01444824069806215243c6873f060e0b241b9801900de1e1c71f87810f0614a403480bb04ae26644718e8520ba0b744d4807516160e8c4d74069806215243c6873f060e0b241b6832106e6095400c806f0f0e38fc3c084d3053a26ac3388155031218f42a6868f0d1a0214170899900d23a9c4d783ab09c5021634684ff0c06002c0c88f2d0496023c7e08c2f013200b2037ca75006226f200cc4d300260c1c352865f00321b1c03780630d0a106456581010f061e1c3c6832d0bb637ec3c0873f1286162c787906706e617c42d483e68107104c4a189bb135616943e287cd1bf6386477e8199064203d480540198632008435284d3060e020c4dd89ab0c92178400c88e281070c6432f808314c641c44b940838632008435283070a2a1a143d281010bc20064481406f8d4a26b44b28051008a0e92031c9bb155225cc1e58aa4808b24540378904801b02c40634001801600340988ca50a4a0dec6c1815b0a6e05340a18119097204140ac8109000207241788045032a05da022c00b001a14940988143023205646c1802d029a056c1bd8ca5097204140848001015e025a000c479001600b40418525012a103c04480a7004207040618919033e044403180a30e2a027c0ff8045000233a45d88d150d96343a000c25b0e321c6c37286df000101165f08be516d61b2c5ee4001814200040228085173d04460cf80210c1a186c12681cb03fe350467c85c91a31029e01d8177014e0a0c0ed40898a4a0c6405d80a700760222084c00b001a149409881430232056439140a78252029a081c013082a29ba07bc23112e501e6098902680c701e4031405383e2014a01dc1f1007500e601c80628043008403140f583e2063a072c1fb00c50366262806281ab079403140d183e205a202ac05500c5033e0f883ae819b07c40fe40cb92be018a060c11d00c502fe0f88792815f07ac03140a984c6018a053c1f10bdd0296114806281470894031409382fa018a001c3fd099e11f428d830b0d0a14b48218de301961f4c325864307820f0c6bc8ddd20b21604096812f0bba000c06c823680fb272c04e890c80f30b64299827303aa089201ac95900c5003e4b1830d12e5001e0038035001d003600680a480ef00340a5406d801a06c2034c00d00d101ae00680be80c3003435c4055801a1682025c00d04cd01260068132806f0034205402d801a39d200bc00d0205003e036800f1fbe007c81e802d136e297c09f80ef213204ac3ec86ff04d6005c0ab4035a07a00660038019005b003c002802100c601b400f802d006a0a0c0d283790b66250c1998962806b007c01085d10ade0084005821f07c2044a016c02100da1e4c135802d1a6a3962016c0a70805007e036802100c6409c09a8111028236642e8842e8033001c036800f0042018c00f89bb13561a14186883f136a09ac0058065135e0084031806d13560c3428a80190ef21f143e68dfb1c323c1466985f1080a26ca00cc00d001600142ed8403081a0064024401f801601b4007865f1fbe1cc41d290710642290453185150a9209ac3c1804b1bf60c0c78280650be2295c20286ef14b627dc23480a2803302bc1f0400f95523f7c551800f000a25d2007c00f0a2a19143c18d9101de01b4532812b029e0a0c00bc09b080500462698e1101fe2992007d03d1379001e5458a891fbe2a14003903d1361001e28a80070c8a3da4135804b150629646859019056e09ea003c969000b001416b8010800b0014005800d050604cc003400583060a0c00280190022311c00780f505a60adc0108063002e3924149801f0f1e27fc32381bf0801007e1578a1b142e37fc4cf40178116005a007c019000a27fc19e801100160a0c00c865505a60014085802100c603d400f800f1405007e18689f6801f1b043238d29056e00840318d4d06ea0b9400786391a1234ac17481f9054a06aa00cc00d09c20a0c0108063001600dc0a59087194a152c4b5809303b5004600f801901c609ac008401f80aa09ac62380131a1600140108063003e051409d815d01e9007e00c800b04d6038c06f802100c602d400f803500590156006826b0032002c0728007988e001a00cc141001a046c030842d00163ba40028078802f0a544fb89fd15c227ea008c385071a00840bc839d1abe05fc0af827d011e21b2002c283000a0b4c19f838b002e1884008401780420014169819f050605fc46e4011800a0b4c141819f004205fc19f8df101a2))) (q (q (ReplayFast.packedGroup 6 0x165400d8a86804b005c0f3812713622a1c4b4809d1511008e0f389b880370bf401f83631fd9005e5788017020e241200bc1071222008c00d80170592197c0f380250936238a012c30f1225008e06e8914803711bc4948107119900662ae855104d2064a00bc0130b2e036200ac02d02910046008804f041a15da008c04f185a084c5fb40098ce20ad2003c3251b9500060038013153e001c0098001136e00240188a6e8003004c003890f0012004c003808b01623604082810301da25bc1bd800102b62a1454b8a8f0e4611e453d839b0102015c02c80c305022802004c01107020de40038013001225bc0108aa1060e1b0454f8aa30d0a0c6409f8eaf14be1f4c6ee85a5010e2a1454b85270f52009c0118d650b6612e401d4011860e00540bd800700260054026837d06320044010890f002e01d409f401789e2062c0124015802a001c0e3813e802b319c008c00700260d144db8321001225bc18c8a5f1d121c041a3833f0fb6142a004c013000e00144874007802a00244828009002a004475f8006802301ec01340098632001e004804b000e002c36080168013012c00480051205002600889110022012c002897109aa008455283070012192200bc1c71eba01ac37940098bb617840048a87017e3962008c04b00220014003806f01ce0dfc7ae4011800e012c00880270682022c1a48e310cc2008c06980170456292200bc04b0022009c00383490046134c010830700121922008c913009604ac26980070042002c18386890a9219243c185db00121cb40f186c105da0c84019806101560342003c04b008e0044553891509a600845548307000e17843244011808e012c00880490036011c00b804b0022012484c80190fb2259c70c85c707a9011e00b804b00220c1c5308a6314ca006434289671e9a371a00bc04b00220124121804b00220124034801700373c7c55240178096016c023804b0022012402d806921321f4c6ee83070d16005c28a869f0c7a006a034c01702562a9c554841b14a5016e0258011009203dc10c801914ca091c4ba40118096022c1a0801114c22a945538a4f027225c2008c04b0682008418384d314d200445318a650d0a395408083210111004602580210016016c55481950021016e025834109a6008402d84b30f220434528862d01fd016e025800b032a171a025c01514aa012c013801514e20c1c5398689107e29b400080968097005452a8a71029a134c00a830714e601a433d8154804b33241048bc6802f0cbc1998a52802b005c0138015004a012c194832d149e3a14553404b804a02ec00a8aa50a2a005c013836100160c1c02d8a990992359c701864d0f060adc12a825712223644501808d00e23ce406f80e30095023615b897103fe1bf41a5809b05e6183a02dc361002a2a9401280bb060e04dc28a886910ca122402d864d0a7e095c3c68a03194a1cfc4b8836d087e07fc0668aa680b7002c26884d514fa12ec4b84025802a2a9428a8017004e0d84183817714c20c943448c5f12e2016c54c90870c7a0614012869e80b71a2409583250a2a13246b384290c9205543c18d910e5a10f46ed82eb05da023407982870e2e3dea014caa715323a8c5304017802e0e3c00a8910803b244c46687d11201005e00b808b002a0d840098307003a05dc014808510ca21a44b88a61154e1b1c2aa8a990db20c9c70183e51bca192472a87830f0e0b141e482550c86192c2ed84ad0cce37ec3a986ab0be2170c2d882910c5214342df8a7c8053007400b808b002a1224432886912e2298411a8aa6803b00545524017802a2a9c0458015060e25c41dd8a4f1692244200ac09906c20c1c00b8015004e014448183251b8204ac70188cd00b642244864015802a005c00e8099060e00a4000838f14a629942798a9c8053026418381051c3a35941908e0300022a7200ac08b003a233448a80151c3a240200ac01712060264269830701e21f44191866308da04842a78e0301ae1cdc39d873d0c7a24346cd87250f0238fc70c8907053e10742d68014802f00740188027011600a44668913122a1b643c387811d0a005c4808d8b121900a604580bb01320d840098b490cc2036c6278355017a182c0148934803b02641b080130d4a007401880270116027c5a4866101b5027e018802701160c1c46683bb1ca2240200ec099060e007404f808b004e40dc0a8401d81320c1c1dd83cb1cee009c5208105003a359204fc099060e39dc4b1409986c20b2404c8131011607fc0b188cc813300c401340178016000400b835d1229025e0058195120902260118008810b132426a896c806f28141628972804f01240098037011205dc18389b7137626e4042808f004e3a144de402789a6009a044c0bb137626ac3448085002626dc18389b9011e371a042c049002602144db4037802626dc01b8049010b01a44dc4049810a238a01bc00b013200dc02488e30112025a04cc089135a26a400989b7137a19a41958099136a132472a89ba813326a404489ad0656004c4db8307210e18f46f289ba811302244dd8013136e02644da84c9063226ac2a680fe8133026418c89aa813326ec00989b7060e1a2484389b90c7a371a04bc9b5135a26a404c81371376025c4de803708e63b1406480d713320ae47e289b8812f025c4d4409982ee022204ac4490191) (ReplayFast.packedGroup 6 0x79c01540038032007400180090002006c4b889b9154e001c1968a9f0e8a3ebc10c81c30fb21f3454386ab20fe17c43c1815301362a943b780e48037006c44380030012009a00dc00306c2014400d89b50a4a007409b8001028d006e00c800306c201444a18009137a359c3c387810b9e26ea00cc01d026e000c00483610002002c0e98077204e0064019829500a226d44d88023135e311c03984e705023a5406b801b1375008e2a6813c8033074c54f826f0016000403b8a99003a04dc8138a870046280c623801914fa0e6c05940118282033c00840238002007409b902703a6000c0048281188e0a544dc800b000201dc1658a87154e2a6453e8ee30992035c3738957149d007600180090002002c01681d300ee00744dc8029153d00760018009005a002c000802303a600cc81b8077003a221c4db89b50a22025408a402d805a00240018033937a0d8403f402d8006001c00e802d12de26dc2ef8a9e805b0074001802d128600dc4da8511006500de001880d1022122411a89ba805b0074001800902561efc031402380060d84011802d128601444b8402d806e00241b08001001601dc0168051005100de0118037000626dc4438a9e806f002400381d312e900b6011801d00060024000800b137a26644a18007206e01dc4db89b5005a035406581411362066c4d7402d9372118477e4027937a001c4db4023804600740018009006e26f44cc8007206e009c0164037800600dc004832518be17ac0168007140d00de085803720da26ea011c01d0006002400080d5004600b4003802a805b28044db851f1541008e00080d5005a042c00e800300120d8429c803b064a03bc37680510882008c53e403b933226c44d783f9137100b6820801d00060024000802d136e26f44cc9037004e03544d8851300671eb44dc4027858a00244de868b0612009c2f480fc805b4104000800b1c2a36443c1802d01aa01942f58a011ace27fa016ce151b221e0c1b0802d00a241fc543402da082000c14a4023858a059200ec361000626ac0288a6080070024000800b011604c4036807902b63afc0018085059600740118685005a296452d844d07ea3c6c520402d8012000c0118001061614e41b086c718b1008e001800902b63afc00e8001001601b403c82cb011602140988a63037a3c6c528401d81160004005806d010a01e45328a95153a2a2c2dd87851af237745548001001601b403c82cb01160214185868908ba05042468b7a8007002400181e71545000e75f80010116056c03c800b00da04c40038a5f10ba21844b78a97150a2a3c55080031e362932004c001005a007401d80091692198401940098076008c004801d154204dc54f802d12de0b2400082950a4e052406b8dcf152e047c82e401d8012008c54f802d12de0b240008a5f15420074185803d0a4a19544c28d2f1c3a198201ec00900462a7c016896f05922a8400e8001001600ec70e806d1fe229341448a9680770024011890e805b008c004808b136e00c454f40238012376400b81e7036e3bb40f388e31dda005c1b089110122242200ec96f136e41bc52f40098046022c00e8661004600046b98361003a008c04582e106b6041409880010312064427f868d007e002200ec02d0076240c0218321004600740828161060a00f4045804100020c2c32485db046608ec0af401d805a008c045803b003a240a021c03d005a00ec6df803d0046022c02084190f1a1cfc1b683610046022c0ff80f90399010626a84d312e100fe6c48148807b00b4489403b8046022c01689130002008c0d7803b0a4a091482e866b1ab605aa01dc023005a417432a800106020d8433881ff02e20c3c0568d2e80671a441aa8d6f02ce130c1d0402d871e008a012c2d1021d008e0118025006200b401d80331522417425f80c5122100ee01880010066070c01d8001150e3ca40c683530bc211341878d470c36351201dc329149d00ce14e8031001600045308a4f1222317c214897100ee2a62016c023004a00c4016830b1d0a2982016c67120ba0094018800114c20d641928c50804b26e401180250002180c1a98e850f563e8c4d484b70cd6356c0ec83111621009601185490f1a1cfc3c28ddd09a614544d58c291c1e2154324808f1352176c242836d06e60c8430181890a0e009472c88e2804b15243c6873f04aa21544d487851bba169c4da800b000226c42d288e31dca03a407080b50181008e4dd80311549006630885910031001e01280071ca6079c00b8539004624c2012c025000e394c4884025800e394c0f38ff3002e14e402e807d11c5008e4dd8043127900663cc80a480271a4c0548191003206a402a809302d9001e00985211906079c0038025005a29840118025000e40dc01685430e5e04ac0098c3d02ea078c55282a904aa1ed43e285810bb6057a011c025000e008c016c5390086250c29c8043059200b415389ba805b14e402189aa800f0094352836112523c740e9862108c6189c09381e7000e00b401e835f0caa02b4632402d89ca0b54005806701f5001e09380070caa004c056836918ad001e00981270d4a0d84003835f05b6059a003c4e50a7200b42a6804314c22c54003402d8caa004c2988539189a315c61c8b0f18f230a40208043182a30f40d68a10804f0c241da4025802e009454480131506)) (q (ReplayFast.packedGroup 4 0xc23d8a7100a200344d64005800e0a0c0008005071a013402f8001050600840298b24800b40f400486c10002007c7ef800500420a5431d816f002600444ba897112c6003c01784272131004e0028021137226f404189b080231b040048001003e3f7c14a863b02de008432287851bba004453285a5151500463608001003e3f7c14a863b0c8a1e0c6fd800902de3da43428a611d5e0c842fe804d00210026685828300110046141801100410026026802100020042003c00711c6000c482834101160004136866115d5001e4898003120a09b40108001000e243c28a80090d82244448a8f691bce240c480802500210026001890504da0084000805f071a0e2448182b706420c342b0400784da00043628e5d071a0e2419f8660800700041b080090006001c00c89151226004c00b8015008a03ac187851c802b000c0038019001224544898013002e04dc29380010016022c1a688cd0db21e1c3c089110cbe26fc05680b9016e005200bc515002d004e00380031226145400489150026005e48187ad1221004e00189091222000c004891512261a140038019000200c42a488e30f0a37743b780a906ae002c01a81710026005a00cc009000e000c48884d3122a24041568912802f0d5c0b88f250071001e0038003121d001e0048017000e) (ReplayFast.packedGroup 1 0x5000e000c000800b04de00245378a7109a601444d6806d00f2135c75f800d071e3ecc1658d2514aa112453a832120250026003826f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25363 : (runProg 6 (evenMask 217) (s25363,get4 s25363 0) p25363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h78 h80 h87 h90 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s25363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4092,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1103,(R (R Z5347 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u45 Z1899 45),(R (R Z7303 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u120 Z2821 120)⟩,⟨⟨Z193,(R Z4504 u124 124),Z193,Z193⟩,⟨(R u120 Z1246 120),(R (R Z5624 u26 26) u90 90),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4826 u8 8) u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1516,(R Z5855 u126 126),Z1516,Z1516⟩,⟨(R u109 Z2317 109),(R Z7611 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3467⟩,⟨⟨(R Z931 u90 90),Z5012,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1666,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1666,Z1666⟩,(R u113 Z2550 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4252,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1142 u70 70),(R (R Z5432 u26 26) u90 90),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1962,(R (R Z7325 u16 16) u80 80),Z1962,Z1962⟩,(R u120 Z2883 120)⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4612 u124 124),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1384,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1384,Z1384⟩,⟨(R u43 Z2213 43),Z7421,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z616 u80 80),(R (R Z4865 u8 8) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1572,Z6456,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7666 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3557⟩,⟨⟨Z990,(R (R Z5209 u26 26) u90 90),Z990,Z990⟩,⟨Z1754,(R Z6954 u70 70),Z1754,Z1754⟩,(R u113 Z2614 113),Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4426 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1189 87),(R (R Z5587 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2044,Z2044⟩,Z2949⟩,⟨⟨Z386,Z4708,Z386,Z386⟩,⟨Z1422,(R Z5707 u126 126),Z1422,Z1422⟩,⟨(R u107 Z2239 107),(R Z7452 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u120 Z3299 120)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4903 u8 8) u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1604,(R (R Z6776 u16 16) u80 80),Z1604,Z1604⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7767 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3620⟩,⟨⟨Z1007,Z5248,Z1007,Z1007⟩,⟨(R u43 Z1801 43),(R Z6997 u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R Z2678 u124 124),Z3866⟩⟩,⟨⟨⟨Z172,(R (R Z4451 u26 26) u90 90),Z172,Z172⟩,⟨(R u87 Z1230 87),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2082,(R (R Z7373 u16 16) u80 80),Z2082,Z2082⟩,(R u43 Z3007 43)⟩,⟨⟨(R u78 Z492 78),(R Z4769 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5754,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),Z7552,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3375⟩,⟨⟨(R Z775 u80 80),(R (R Z4979 u26 26) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1625,(R Z6847 u64 64),Z1625,Z1625⟩,(R u113 Z2515 113),Z3684⟩,⟨⟨Z1041,(R Z5295 u124 124),Z1041,Z1041⟩,⟨Z1858,Z7130,Z1858,Z1858⟩,Z2754,(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,Z5352,Z1107,Z1107⟩,⟨(R u109 Z1925 109),(R (R Z7308 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u87 Z2831 87)⟩,⟨⟨(R u1 Z206 1),Z4516,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1279 u26 26),(R (R (R Z5630 u26 26) u90 90) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2155,Z7401,Z2155,Z2155⟩,(R u45 Z3115 45)⟩,⟨⟨Z559,(R (R (R Z4830 u8 8) u26 26) u90 90),Z559,Z559⟩,⟨Z1521,(R (R Z5872 u124 124) u126 126),Z1521,Z1521⟩,⟨(R u109 Z2326 109),(R Z7632 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3496⟩,⟨⟨Z936,Z5031,Z936,Z936⟩,⟨(R Z1675 u80 80),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R u113 Z2554 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4318 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u70 70),(R (R Z5437 u26 26) u90 90),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1991 u70 70),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u120 Z2888 120)⟩,⟨⟨Z330,Z4626,Z330,Z330⟩,⟨Z1395,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1395,Z1395⟩,⟨(R u43 Z2218 43),Z7425,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 Z633 45),(R Z4870 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1578,(R Z6717 u70 70),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7687 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3578⟩,⟨⟨Z994,(R (R Z5235 u26 26) u90 90),Z994,Z994⟩,⟨Z1769,(R Z6963 u70 70),Z1769,Z1769⟩,Z2628,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4434 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1195 87),(R (R Z5591 u26 26) u90 90),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2049,(R (R Z7357 u16 16) u80 80),Z2049,Z2049⟩,Z2960⟩,⟨⟨(R Z404 u80 80),(R Z4734 u8 8),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1432,Z5711,Z1432,Z1432⟩,⟨(R u43 Z2243 43),(R Z7467 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3317⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4932,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1608,Z6788,Z1608,Z1608⟩,⟨(R Z2484 u80 80),Z7774,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3639⟩,⟨⟨Z1018,Z5258,Z1018,Z1018⟩,⟨(R u107 Z1818 107),(R Z7024 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2694 49),Z3875⟩⟩,⟨⟨⟨Z176,(R (R (R Z4459 u26 26) u90 90) u124 124),Z176,Z176⟩,⟨(R u120 (R u87 Z1234 87) 120),(R (R Z5609 u26 26) u90 90),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨Z2086,(R (R Z7377 u16 16) u80 80),Z2086,Z2086⟩,(R u43 Z3018 43)⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4786 u8 8) u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1477,Z5760,Z1477,Z1477⟩,⟨(R u45 Z2298 45),Z7568,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3415⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4983 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1636,(R (R (R Z6885 u16 16) u70 70) u80 80),Z1636,Z1636⟩,(R u113 Z2519 113),Z3707⟩,⟨⟨(R u87 Z1070 87),(R Z5305 u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1876,Z7164,Z1876,Z1876⟩,(R u120 Z2772 120),(R (R (R Z4000 u8 8) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4203 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,(R Z5370 u124 124),Z1111,Z1111⟩,⟨Z1939,(R (R Z7316 u16 16) u80 80),Z1939,Z1939⟩,(R u120 Z2873 120)⟩,⟨⟨(R u65 Z233 65),Z4556,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z5635 u26 26) u90 90) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2178,(R Z7410 u64 64),Z2178,Z2178⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z588 u16 16),(R (R (R (R Z4835 u8 8) u26 26) u90 90) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z6288 u16 16) u80 80),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2330 45),Z7646,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3506⟩,⟨⟨(R u87 Z967 87),(R Z5048 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6937 u70 70),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2558 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4358 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1179 87),(R (R Z5442 u26 26) u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1995 u70 70),(R (R Z7336 u16 16) u80 80),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u87 Z334 87),(R Z4644 u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1410,(R Z5661 u126 126),Z1410,Z1410⟩,⟨(R u43 Z2224 43),Z7432,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3239⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4881 u8 8) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1585,(R (R Z6732 u16 16) u80 80),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7744,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3599⟩,⟨⟨Z999,(R (R Z5239 u26 26) u90 90),Z999,Z999⟩,⟨Z1775,(R Z6972 u70 70),Z1775,Z1775⟩,(R Z2650 u56 56),Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4442 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1199 87),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2060,(R (R Z7362 u16 16) u80 80),Z2060,Z2060⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z4742 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1444,Z5727,Z1444,Z1444⟩,⟨(R u43 Z2247 43),Z7483,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3326⟩,⟨⟨(R Z747 u16 16),(R (R Z4953 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1612 87),Z6796,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2506 113),(R Z7832 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3653⟩,⟨⟨Z1027,(R Z5266 u126 126),Z1027,Z1027⟩,⟨Z1833,(R (R Z7036 u64 64) u70 70),Z1833,Z1833⟩,(R u113 Z2719 113),Z3881⟩⟩,⟨⟨⟨Z184,(R (R (R Z4463 u26 26) u90 90) u126 126),Z184,Z184⟩,⟨Z1238,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1238,Z1238⟩,⟨Z2090,(R (R Z7386 u16 16) u80 80),Z2090,Z2090⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z522 43),(R (R Z4796 u8 8) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1496,Z5802,Z1496,Z1496⟩,⟨(R u45 Z2306 45),Z7576,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z6917 u16 16) u70 70) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2523 49),Z3713⟩,⟨⟨Z1095,(R Z5312 u126 126),Z1095,Z1095⟩,⟨Z1885,(R Z7237 u64 64),Z1885,Z1885⟩,Z2787,(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4236,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,(R Z5409 u124 124),Z1115,Z1115⟩,⟨Z1949,(R (R Z7320 u16 16) u80 80),Z1949,Z1949⟩,(R u120 Z2878 120)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4584 u126 126),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1361,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1361,Z1361⟩,⟨Z2204,Z7414,Z2204,Z2204⟩,Z3176⟩,⟨⟨Z611,(R Z4848 u8 8),Z611,Z611⟩,⟨(R u78 Z1548 78),Z6304,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2335 45),(R Z7651 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3545⟩,⟨⟨(R u87 Z980 87),(R (R Z5195 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1731,(R Z6944 u70 70),Z1731,Z1731⟩,(R u49 Z2588 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4422 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1184 87),(R Z5461 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2017,(R (R Z7341 u16 16) u80 80),Z2017,Z2017⟩,(R u113 Z2934 113)⟩,⟨⟨(R u87 Z343 87),(R Z4688 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1418,(R Z5699 u124 124),Z1418,Z1418⟩,⟨(R u107 Z2230 107),Z7447,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3261⟩,⟨⟨(R u109 Z659 109),(R Z4893 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1600 87),(R (R Z6771 u16 16) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2435,Z7754,Z2435,Z2435⟩,Z3615⟩,⟨⟨Z1003,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1003,Z1003⟩,⟨Z1781,(R Z6978 u70 70),Z1781,Z1781⟩,(R u120 Z2661 120),Z3860⟩⟩,⟨⟨⟨Z161,(R (R Z4447 u26 26) u90 90),Z161,Z161⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5600 u26 26) u90 90),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2077,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2077,Z2077⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨Z474,(R (R Z4748 u8 8) u124 124),Z474,Z474⟩,⟨(R Z1460 u90 90),(R Z5744 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2251 43),Z7507,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3352⟩,⟨⟨Z767,Z4959,Z767,Z767⟩,⟨(R u87 Z1616 87),Z6819,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2510 113),Z7844,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3665⟩,⟨⟨Z1036,Z5276,Z1036,Z1036⟩,⟨Z1849,Z7079,Z1849,Z1849⟩,Z2731,Z3885⟩⟩,⟨⟨⟨Z188,Z4480,Z188,Z188⟩,⟨(R u120 Z1242 120),(R (R Z5619 u26 26) u90 90),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2094 120),(R (R Z7390 u16 16) u80 80),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 Z545 107),(R Z4804 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1501,Z5831,Z1501,Z1501⟩,⟨(R u45 Z2311 45),(R Z7596 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3462⟩,⟨⟨(R Z907 u26 26),(R Z5000 u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1655,(R (R (R Z6922 u16 16) u70 70) u80 80),Z1655,Z1655⟩,(R u49 Z2527 49),Z3722⟩,⟨⟨Z1099,(R (R Z5342 u26 26) u90 90),Z1099,Z1099⟩,⟨Z1889,(R (R Z7297 u16 16) u80 80),Z1889,Z1889⟩,(R u120 (R u87 Z2817 87) 120),(R Z4048 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4100,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1104,Z1104⟩,⟨Z1913,(R (R Z7304 u16 16) u80 80),Z1913,Z1913⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨Z194,(R Z4508 u126 126),Z194,Z194⟩,⟨(R u120 Z1247 120),(R (R Z5626 u26 26) u90 90),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3105⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4827 u8 8) u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1517,(R (R Z5866 u124 124) u126 126),Z1517,Z1517⟩,⟨(R u109 Z2322 109),Z7618,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3489⟩,⟨⟨Z932,Z5022,Z932,Z932⟩,⟨Z1669,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1669,Z1669⟩,(R u113 Z2551 113),Z3758⟩⟩,⟨⟨⟨Z35,(R (R Z4264 u26 26) u90 90),Z35,Z35⟩,⟨Z1143,(R (R Z5433 u26 26) u90 90),Z1143,Z1143⟩,⟨Z1964,(R (R Z7327 u16 16) u80 80),Z1964,Z1964⟩,(R u120 Z2884 120)⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R Z4616 u126 126),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1385,(R (R Z5646 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u43 Z2214 43),(R Z7422 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z617 u80 80),(R (R Z4866 u8 8) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1573,(R Z6600 u64 64),Z1573,Z1573⟩,⟨(R u109 Z2360 109),(R Z7672 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3560⟩,⟨⟨Z991,Z5211,Z991,Z991⟩,⟨Z1755,(R Z6959 u70 70),Z1755,Z1755⟩,(R u113 Z2616 113),Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4428 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1190 87),(R (R Z5588 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,(R (R Z7353 u16 16) u80 80),Z2046,Z2046⟩,Z2952⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4724 u124 124) u126 126),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1423,Z5708,Z1423,Z1423⟩,⟨(R u107 Z2240 107),Z7457,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3300⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4924 u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1605,Z6779,Z1605,Z1605⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7768 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3632⟩,⟨⟨Z1008,Z5253,Z1008,Z1008⟩,⟨(R u43 Z1802 43),(R Z7005 u70 70),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2682 49),Z3868⟩⟩,⟨⟨⟨Z173,(R (R Z4452 u26 26) u90 90),Z173,Z173⟩,⟨(R u120 (R u87 Z1231 87) 120),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨(R u120 Z2083 120),(R (R Z7374 u16 16) u80 80),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z496 78),(R (R (R Z4771 u8 8) u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1466,Z5755,Z1466,Z1466⟩,⟨(R u107 Z2273 107),Z7558,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3380⟩,⟨⟨Z776,(R (R Z4980 u26 26) u90 90),Z776,Z776⟩,⟨Z1626,Z6869,Z1626,Z1626⟩,(R u113 Z2516 113),Z3689⟩,⟨⟨Z1042,Z5297,Z1042,Z1042⟩,⟨Z1859,Z7132,Z1859,Z1859⟩,(R Z2757 u56 56),(R (R (R Z3997 u8 8) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4194,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5360 u124 124),Z1108,Z1108⟩,⟨(R u109 Z1930 109),(R (R Z7310 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2868 120)⟩,⟨⟨(R u1 Z207 1),Z4520,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1293,(R (R Z5631 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2175,Z7405,Z2175,Z2175⟩,(R u45 Z3121 45)⟩,⟨⟨Z565,(R (R (R Z4831 u8 8) u26 26) u90 90),Z565,Z565⟩,⟨Z1523,(R (R Z6253 u16 16) u80 80),Z1523,Z1523⟩,⟨(R u109 Z2327 109),Z7639,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3498⟩,⟨⟨(R Z958 u23 23),Z5042,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1676 u80 80),(R Z6933 u70 70),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R u113 Z2555 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4320 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1175 87),(R (R Z5438 u26 26) u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1992 u70 70),(R (R Z7333 u16 16) u80 80),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u120 Z2889 120)⟩,⟨⟨Z331,Z4628,Z331,Z331⟩,⟨Z1407,Z5653,Z1407,Z1407⟩,⟨(R u43 Z2221 43),Z7426,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u45 Z634 45),(R (R Z4873 u8 8) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1579,(R Z6719 u70 70),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7732 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3585⟩,⟨⟨Z995,(R (R Z5236 u26 26) u90 90),Z995,Z995⟩,⟨Z1771,(R Z6967 u70 70),Z1771,Z1771⟩,Z2636,Z3825⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4436 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1196 87),(R (R Z5592 u26 26) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2050,(R (R Z7358 u16 16) u80 80),Z2050,Z2050⟩,Z2963⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4736 u8 8),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1433,Z5716,Z1433,Z1433⟩,⟨(R u43 Z2244 43),Z7474,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3318⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4934 u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u87 Z1609 87),Z6790,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2485 u80 80),(R Z7786 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3641⟩,⟨⟨Z1023,Z5261,Z1023,Z1023⟩,⟨(R u107 Z1819 107),(R Z7028 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2713 113),Z3876⟩⟩,⟨⟨⟨Z178,(R (R (R Z4460 u26 26) u90 90) u124 124),Z178,Z178⟩,⟨(R u87 Z1235 87),(R (R Z5610 u26 26) u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u120 Z2087 120),(R (R Z7379 u16 16) u80 80),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z509 u90 90),(R Z4789 u8 8),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1489,Z5778,Z1489,Z1489⟩,⟨(R u45 Z2299 45),Z7569,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4984 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1647 u64 64),(R Z6891 u70 70),(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u113 Z2520 113),Z3708⟩,⟨⟨(R u87 Z1071 87),Z5306,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1879,(R (R Z7174 u16 16) u80 80),Z1879,Z1879⟩,(R u120 Z2773 120),(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4204 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,Z5381,Z1112,Z1112⟩,⟨Z1943,(R (R Z7317 u16 16) u80 80),Z1943,Z1943⟩,(R u120 Z2874 120)⟩,⟨⟨(R u65 Z237 65),Z4560,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1305 u90 90),(R (R (R Z5636 u26 26) u90 90) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2196,Z7411,Z2196,Z2196⟩,(R u109 Z3150 109)⟩,⟨⟨Z589,(R (R (R (R Z4836 u8 8) u26 26) u90 90) u126 126),Z589,Z589⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R (R Z6289 u16 16) u64 64) u80 80),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2331 45),Z7647,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3517⟩,⟨⟨(R u87 Z969 87),Z5050,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6938 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2576 49),Z3769⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4360 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1180 87),Z5443,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2003,(R (R Z7338 u16 16) u80 80),Z2003,Z2003⟩,(R u113 Z2921 113)⟩,⟨⟨Z335,Z4648,Z335,Z335⟩,⟨Z1411,Z5662,Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R Z7433 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3242⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4882 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1588,(R (R Z6765 u16 16) u80 80),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7746,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3601⟩,⟨⟨Z1000,(R (R Z5240 u26 26) u90 90),Z1000,Z1000⟩,⟨Z1778,(R Z6973 u70 70),Z1778,Z1778⟩,(R Z2651 u56 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4444 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1200 87),(R (R Z5597 u26 26) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R (R Z2072 u8 8) u56 56),(R (R Z7364 u16 16) u80 80),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z446 65),(R Z4743 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1445,(R Z5729 u124 124),Z1445,Z1445⟩,⟨(R u43 Z2248 43),Z7484,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3328⟩,⟨⟨(R Z748 u16 16),Z4954,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1613 87),Z6801,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2507 113),Z7833,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3654⟩,⟨⟨Z1028,Z5267,Z1028,Z1028⟩,⟨Z1837,(R (R Z7053 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2720 113),Z3882⟩⟩,⟨⟨⟨Z185,(R (R (R Z4464 u26 26) u90 90) u126 126),Z185,Z185⟩,⟨Z1239,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1239,Z1239⟩,⟨(R u120 Z2091 120),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z525 43),(R (R Z4797 u8 8) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1497,(R Z5816 u126 126),Z1497,Z1497⟩,⟨(R u45 Z2308 45),(R Z7577 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z6918 u16 16) u70 70) u80 80),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u49 Z2524 49),Z3716⟩,⟨⟨Z1096,(R (R Z5314 u26 26) u90 90),Z1096,Z1096⟩,⟨Z1886,(R (R Z7293 u16 16) u80 80),Z1886,Z1886⟩,(R (R Z2809 u23 23) u56 56),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4244 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,(R Z5416 u124 124),Z1126,Z1126⟩,⟨Z1955,(R (R Z7321 u16 16) u80 80),Z1955,Z1955⟩,(R u120 Z2880 120)⟩,⟨⟨Z300,Z4592,Z300,Z300⟩,⟨Z1362,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1362,Z1362⟩,⟨Z2205,Z7415,Z2205,Z2205⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z612 u80 80),(R Z4852 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u78 Z1553 78),Z6312,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2337 45),Z7656,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3546⟩,⟨⟨Z982,Z5198,Z982,Z982⟩,⟨Z1742,(R (R Z6945 u64 64) u70 70),Z1742,Z1742⟩,(R u113 Z2603 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4423 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1186 87),(R Z5491 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2018,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2018,Z2018⟩,(R u113 Z2937 113)⟩,⟨⟨(R u87 Z346 87),Z4692,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1419,(R Z5700 u126 126),Z1419,Z1419⟩,⟨(R u107 Z2233 107),Z7448,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3262⟩,⟨⟨(R u109 Z660 109),(R (R Z4896 u8 8) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1601,(R (R Z6773 u16 16) u80 80),Z1601,Z1601⟩,⟨(R Z2456 u64 64),Z7759,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3616⟩,⟨⟨Z1004,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1004,Z1004⟩,⟨Z1782,(R Z6980 u70 70),Z1782,Z1782⟩,(R u120 Z2666 120),Z3861⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4448 u26 26) u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R Z5601 u26 26) u90 90),(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R (R Z1224 u8 8) u23 23) u56 56)⟩,⟨(R u120 Z2078 120),(R (R Z7370 u16 16) u80 80),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z2999⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4749 u8 8) u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5745 u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2252 43),(R Z7511 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3357⟩,⟨⟨(R Z772 u80 80),Z4960,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1617,Z6824,Z1617,Z1617⟩,(R u113 Z2511 113),Z3672⟩,⟨⟨Z1037,Z5278,Z1037,Z1037⟩,⟨Z1850,Z7090,Z1850,Z1850⟩,Z2734,Z3886⟩⟩,⟨⟨⟨Z189,Z4484,Z189,Z189⟩,⟨(R u120 Z1243 120),(R (R Z5620 u26 26) u90 90),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2095 120),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 Z547 107),(R Z4805 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1513,(R (R Z5835 u124 124) u126 126),Z1513,Z1513⟩,⟨(R u45 Z2312 45),Z7601,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3463⟩,⟨⟨(R Z908 u26 26),Z5001,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1658,(R (R (R Z6923 u16 16) u70 70) u80 80),Z1658,Z1658⟩,(R u49 Z2528 49),Z3733⟩,⟨⟨Z1100,(R (R Z5343 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1890,(R (R Z7298 u16 16) u80 80),Z1890,Z1890⟩,(R u120 Z2818 120),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4112 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1105,Z1105⟩,⟨(R u109 Z1918 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R u1 Z195 1),Z4512,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R (R Z5627 u26 26) u90 90),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4828 u8 8) u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,(R Z5867 u124 124),Z1518,Z1518⟩,⟨(R u109 Z2324 109),Z7624,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3491⟩,⟨⟨(R Z933 u90 90),Z5023,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1672 u80 80),(R (R (R Z6929 u16 16) u70 70) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R u113 Z2552 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4296,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1144 u70 70),(R (R Z5434 u26 26) u90 90),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1965,(R (R Z7328 u16 16) u80 80),Z1965,Z1965⟩,(R u120 Z2885 120)⟩,⟨⟨Z328,Z4620,Z328,Z328⟩,⟨Z1388,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1388,Z1388⟩,⟨(R u43 Z2216 43),Z7423,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3211⟩,⟨⟨Z618,(R Z4867 u8 8),Z618,Z618⟩,⟨Z1575,(R Z6649 u64 64),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7683,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3572⟩,⟨⟨Z992,Z5215,Z992,Z992⟩,⟨Z1756,(R Z6961 u70 70),Z1756,Z1756⟩,(R u113 Z2617 113),Z3818⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4430 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1193 87),(R (R Z5589 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,(R (R Z7354 u16 16) u80 80),Z2047,Z2047⟩,Z2957⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4728 u124 124),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1430,Z5709,Z1430,Z1430⟩,⟨(R u107 Z2241 107),(R Z7460 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4926,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u87 Z1606 87),Z6781,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2482,Z7770,Z2482,Z2482⟩,Z3633⟩,⟨⟨Z1009,(R Z5256 u126 126),Z1009,Z1009⟩,⟨Z1807,(R (R Z7008 u64 64) u70 70),Z1807,Z1807⟩,(R u49 Z2688 49),Z3873⟩⟩,⟨⟨⟨Z174,(R (R (R Z4457 u26 26) u90 90) u124 124),Z174,Z174⟩,⟨(R u87 Z1232 87),(R (R Z5607 u26 26) u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2084,(R (R Z7375 u16 16) u80 80),Z2084,Z2084⟩,(R u43 Z3011 43)⟩,⟨⟨(R u78 Z498 78),(R (R Z4781 u8 8) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1467,(R Z5758 u124 124),Z1467,Z1467⟩,⟨(R u107 Z2275 107),(R Z7563 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4981 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1627,Z6875,Z1627,Z1627⟩,(R u113 Z2517 113),Z3691⟩,⟨⟨(R Z1065 u23 23),Z5298,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1862,Z7133,Z1862,Z1862⟩,(R u120 Z2763 120),(R (R (R Z3998 u8 8) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4201 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,Z5362,Z1109,Z1109⟩,⟨(R u109 Z1931 109),(R (R Z7313 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2869 120)⟩,⟨⟨(R u1 Z213 1),Z4532,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1301 u90 90),(R (R Z5632 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2176,Z7406,Z2176,Z2176⟩,(R u109 Z3143 109)⟩,⟨⟨Z579,(R (R (R Z4832 u8 8) u26 26) u90 90),Z579,Z579⟩,⟨Z1528,(R (R Z6269 u16 16) u80 80),Z1528,Z1528⟩,⟨(R u109 Z2328 109),Z7644,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3500⟩,⟨⟨(R Z959 u23 23),(R Z5044 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1677 u80 80),(R Z6934 u70 70),(R Z1677 u80 80),(R Z1677 u80 80)⟩,(R u113 Z2556 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4326,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1176 87),(R (R (R Z5440 u26 26) u90 90) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1993 u70 70),(R (R Z7334 u16 16) u80 80),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u120 Z2890 120)⟩,⟨⟨(R u87 Z332 87),Z4632,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1408,Z5656,Z1408,Z1408⟩,⟨(R u43 Z2222 43),Z7429,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z637 45),(R (R Z4874 u8 8) u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1582,(R Z6721 u70 70),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7733,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3589⟩,⟨⟨Z996,(R (R Z5237 u26 26) u90 90),Z996,Z996⟩,⟨Z1772,(R Z6969 u70 70),Z1772,Z1772⟩,Z2642,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4437 u26 26) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1197 87),(R (R Z5593 u26 26) u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2051,(R (R Z7360 u16 16) u80 80),Z2051,Z2051⟩,(R Z2970 u26 26)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1434 u26 26),(R Z5722 u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2245 43),Z7476,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3322⟩,⟨⟨Z724,(R (R Z4939 u26 26) u90 90),Z724,Z724⟩,⟨Z1610,(R Z6792 u64 64),Z1610,Z1610⟩,⟨(R Z2486 u80 80),(R Z7796 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3649⟩,⟨⟨Z1025,Z5262,Z1025,Z1025⟩,⟨(R u107 Z1827 107),(R Z7031 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2714 113),Z3878⟩⟩,⟨⟨⟨Z179,(R (R (R Z4461 u26 26) u90 90) u126 126),Z179,Z179⟩,⟨(R u120 (R u87 Z1236 87) 120),(R (R Z5611 u26 26) u90 90),(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨Z2088,(R (R Z7381 u16 16) u80 80),Z2088,Z2088⟩,(R u107 Z3041 107)⟩,⟨⟨Z512,(R Z4792 u8 8),Z512,Z512⟩,⟨Z1490,(R (R Z5786 u124 124) u126 126),Z1490,Z1490⟩,⟨(R u45 Z2300 45),Z7570,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4985 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6898 u70 70),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2521 113),Z3710⟩,⟨⟨(R u87 Z1083 87),(R (R Z5310 u124 124) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1882,(R (R Z7175 u16 16) u80 80),Z1882,Z1882⟩,(R u120 Z2776 120),(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4224,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,Z5392,Z1113,Z1113⟩,⟨Z1944,(R (R Z7318 u16 16) u80 80),Z1944,Z1944⟩,(R u120 Z2875 120)⟩,⟨⟨(R u65 Z239 65),Z4568,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,(R (R Z5637 u26 26) u90 90),Z1306,Z1306⟩,⟨Z2202,Z7412,Z2202,Z2202⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4837 u8 8) u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (R Z6292 u16 16) u64 64) u80 80),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2332 45),Z7648,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3519⟩,⟨⟨Z970,(R (R Z5054 u124 124) u126 126),Z970,Z970⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6942 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2578 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4368,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1181 87),(R Z5451 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2006,(R (R Z7339 u16 16) u80 80),Z2006,Z2006⟩,(R u113 Z2924 113)⟩,⟨⟨(R u87 Z336 87),Z4676,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1412,Z5671,Z1412,Z1412⟩,⟨(R u107 Z2228 107),Z7440,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3258⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4883 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1591,(R (R Z6766 u16 16) u80 80),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7747 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3613⟩,⟨⟨Z1001,(R (R Z5241 u26 26) u90 90),Z1001,Z1001⟩,⟨Z1779,(R Z6974 u70 70),Z1779,Z1779⟩,Z2652,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4445 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,(R (R Z5598 u26 26) u90 90),Z1201,Z1201⟩,⟨(R (R Z2074 u8 8) u56 56),(R (R Z7366 u16 16) u80 80),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨Z455,(R Z4744 u8 8),Z455,Z455⟩,⟨Z1447,(R Z5735 u124 124),Z1447,Z1447⟩,⟨(R u43 Z2249 43),(R Z7485 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3339⟩,⟨⟨(R Z749 u16 16),Z4955,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1614,Z6803,Z1614,Z1614⟩,⟨(R u113 Z2508 113),Z7834,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3656⟩,⟨⟨Z1029,Z5271,Z1029,Z1029⟩,⟨Z1843,Z7072,Z1843,Z1843⟩,(R u113 Z2725 113),Z3883⟩⟩,⟨⟨⟨Z186,(R (R Z4466 u26 26) u90 90),Z186,Z186⟩,⟨(R u120 Z1240 120),(R (R Z5616 u26 26) u90 90),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u120 Z2092 120),(R (R Z7388 u16 16) u80 80),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u43 Z531 43),(R Z4798 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1499,(R Z5825 u124 124),Z1499,Z1499⟩,⟨(R u45 Z2309 45),Z7584,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3439⟩,⟨⟨Z883,(R (R Z4990 u26 26) u90 90),Z883,Z883⟩,⟨Z1652,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1652,Z1652⟩,(R u49 Z2525 49),Z3719⟩,⟨⟨Z1097,(R (R Z5340 u26 26) u90 90),Z1097,Z1097⟩,⟨Z1887,(R (R Z7294 u16 16) u80 80),Z1887,Z1887⟩,(R (R Z2810 u23 23) u56 56),(R (R Z4040 u8 8) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4246 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,(R Z5417 u126 126),Z1132,Z1132⟩,⟨Z1956,(R (R Z7322 u16 16) u80 80),Z1956,Z1956⟩,(R u120 Z2881 120)⟩,⟨⟨Z315,Z4596,Z315,Z315⟩,⟨Z1365,(R (R Z5642 u26 26) u90 90),Z1365,Z1365⟩,⟨Z2206,Z7419,Z2206,Z2206⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z613 u80 80),(R (R Z4857 u8 8) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u78 Z1559 78),Z6356,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2356 109),(R Z7659 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3553⟩,⟨⟨Z986,Z5203,Z986,Z986⟩,⟨Z1748,(R Z6947 u70 70),Z1748,Z1748⟩,(R u113 Z2604 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4424 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1187 87),Z5498,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2038,(R (R Z7343 u16 16) u80 80),Z2038,Z2038⟩,Z2946⟩,⟨⟨Z348,(R Z4700 u124 124),Z348,Z348⟩,⟨Z1420,Z5701,Z1420,Z1420⟩,⟨(R u107 Z2234 107),Z7449,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3263⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4901 u8 8) u124 124) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1602,(R (R Z6774 u16 16) u80 80),Z1602,Z1602⟩,⟨(R Z2457 u16 16),Z7760,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3618⟩,⟨⟨Z1005,(R (R Z5246 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1784,(R (R Z6981 u64 64) u70 70),Z1784,Z1784⟩,(R u120 Z2667 120),Z3863⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4449 u26 26) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1228 87),(R (R Z5602 u26 26) u90 90),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2079,(R (R Z7371 u16 16) u80 80),Z2079,Z2079⟩,(R u43 Z3002 43)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4750 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5751 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2269 107),Z7526,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3359⟩,⟨⟨(R Z773 u80 80),(R Z4963 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1618 87),(R Z6828 u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2512 113),Z3675⟩,⟨⟨Z1038,Z5284,Z1038,Z1038⟩,⟨Z1853,Z7097,Z1853,Z1853⟩,Z2742,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z191,Z4492,Z191,Z191⟩,⟨Z1244,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1244,Z1244⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7392 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R Z4810 u8 8) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1514,(R Z5851 u124 124),Z1514,Z1514⟩,⟨(R u109 Z2315 109),(R Z7604 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3464⟩,⟨⟨Z922,Z5007,Z922,Z922⟩,⟨Z1662,(R (R (R Z6924 u16 16) u70 70) u80 80),Z1662,Z1662⟩,(R u49 Z2529 49),Z3735⟩,⟨⟨Z1101,(R (R Z5344 u26 26) u90 90),Z1101,Z1101⟩,⟨(R u45 Z1892 45),(R (R Z7299 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2819 120),(R (R Z4070 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4116 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1106,(R (R Z5351 u26 26) u90 90),Z1106,Z1106⟩,⟨(R u109 Z1924 109),(R (R Z7307 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u1 Z200 1),Z4514,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1278 u26 26),(R (R (R Z5629 u26 26) u90 90) u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7399,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4829 u8 8) u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1519,(R Z5868 u126 126),Z1519,Z1519⟩,⟨(R u109 Z2325 109),Z7628,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3495⟩,⟨⟨(R Z934 u90 90),Z5028,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1673,(R (R (R Z6930 u16 16) u70 70) u80 80),Z1673,Z1673⟩,(R u113 Z2553 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4308 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1145 u70 70),(R (R Z5435 u26 26) u90 90),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1990,(R (R Z7330 u16 16) u80 80),Z1990,Z1990⟩,(R u120 Z2886 120)⟩,⟨⟨(R u87 Z329 87),Z4624,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1394,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1394,Z1394⟩,⟨(R u43 Z2217 43),Z7424,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 Z631 45),(R Z4869 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1576,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7684 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3575⟩,⟨⟨Z993,Z5221,Z993,Z993⟩,⟨Z1768,(R Z6962 u70 70),Z1768,Z1768⟩,Z2626,Z3820⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4432 u26 26) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1194 87),(R (R Z5590 u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2048,(R (R Z7356 u16 16) u80 80),Z2048,Z2048⟩,Z2958⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4732 u126 126),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1431,Z5710,Z1431,Z1431⟩,⟨Z2242,Z7464,Z2242,Z2242⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4931,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u87 Z1607 87),Z6783,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2483 u80 80),Z7772,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3635⟩,⟨⟨Z1016,Z5257,Z1016,Z1016⟩,⟨(R u107 Z1815 107),(R (R Z7015 u64 64) u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2693 49),Z3874⟩⟩,⟨⟨⟨Z175,(R (R (R Z4458 u26 26) u90 90) u124 124),Z175,Z175⟩,⟨(R u87 Z1233 87),(R (R Z5608 u26 26) u90 90),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u120 Z2085 120),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u43 Z3016 43)⟩,⟨⟨Z500,(R Z4783 u8 8),Z500,Z500⟩,⟨Z1469,(R Z5759 u126 126),Z1469,Z1469⟩,⟨(R u107 Z2277 107),Z7567,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4982 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1630,(R Z6877 u64 64),Z1630,Z1630⟩,(R u113 Z2518 113),Z3696⟩,⟨⟨(R Z1068 u23 23),(R Z5304 u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1870,Z7163,Z1870,Z1870⟩,(R u120 Z2764 120),(R (R (R Z3999 u8 8) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4202 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1110,Z5363,Z1110,Z1110⟩,⟨(R u109 Z1936 109),(R (R Z7315 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u120 Z2871 120)⟩,⟨⟨(R u65 Z232 65),(R Z4548 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1302 u90 90),(R (R Z5633 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2177,Z7408,Z2177,Z2177⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4833 u8 8) u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1534,(R (R Z6286 u16 16) u80 80),Z1534,Z1534⟩,⟨Z2329,Z7645,Z2329,Z2329⟩,Z3503⟩,⟨⟨Z960,Z5046,Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6936 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2557 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4340,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1177 87),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1994 u70 70),(R (R Z7335 u16 16) u80 80),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u120 Z2891 120)⟩,⟨⟨Z333,(R Z4640 u124 124),Z333,Z333⟩,⟨Z1409,Z5658,Z1409,Z1409⟩,⟨(R u43 Z2223 43),Z7430,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3237⟩,⟨⟨(R u45 Z638 45),(R Z4875 u8 8),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1584,(R Z6726 u70 70),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7739,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3591⟩,⟨⟨Z998,(R (R Z5238 u26 26) u90 90),Z998,Z998⟩,⟨Z1774,(R (R Z6970 u64 64) u70 70),Z1774,Z1774⟩,Z2648,Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4440 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1198 87),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2054,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2054,Z2054⟩,(R Z2971 u26 26)⟩,⟨⟨(R u65 Z434 65),(R Z4741 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1435 u26 26),(R Z5723 u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2246 43),Z7480,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3325⟩,⟨⟨(R Z746 u16 16),Z4941,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1611,Z6794,Z1611,Z1611⟩,⟨(R u49 Z2505 49),(R Z7817 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3652⟩,⟨⟨Z1026,Z5263,Z1026,Z1026⟩,⟨(R u107 Z1828 107),(R (R Z7033 u64 64) u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2718 113),Z3880⟩⟩,⟨⟨⟨Z182,(R (R (R Z4462 u26 26) u90 90) u126 126),Z182,Z182⟩,⟨(R u120 (R u87 Z1237 87) 120),(R (R Z5612 u26 26) u90 90),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨(R u120 Z2089 120),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z519 43),(R Z4793 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1494,Z5801,Z1494,Z1494⟩,⟨(R u45 Z2301 45),Z7574,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4986 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z6901 u16 16) u70 70) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2522,Z3712⟩,⟨⟨Z1093,(R Z5311 u124 124),Z1093,Z1093⟩,⟨Z1884,(R (R Z7184 u16 16) u80 80),Z1884,Z1884⟩,(R Z2785 u126 126),(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4232,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5405 u124 124),Z1114,Z1114⟩,⟨Z1946,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1946,Z1946⟩,(R u120 Z2877 120)⟩,⟨⟨(R Z244 u70 70),(R Z4580 u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1360,(R (R Z5638 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2203,Z7413,Z2203,Z2203⟩,(R Z3153 u126 126)⟩,⟨⟨Z605,(R (R Z4847 u8 8) u126 126),Z605,Z605⟩,⟨Z1547,Z6296,Z1547,Z1547⟩,⟨(R u45 Z2334 45),Z7650,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3521⟩,⟨⟨(R u87 Z979 87),(R Z5056 u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6943 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2579 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4421 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1182 87),Z5453,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2012,(R (R Z7340 u16 16) u80 80),Z2012,Z2012⟩,(R u113 Z2928 113)⟩,⟨⟨(R u87 Z340 87),(R Z4684 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1413,Z5682,Z1413,Z1413⟩,⟨(R u107 Z2229 107),Z7445,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3260⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4892 u8 8) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1599,(R (R Z6767 u16 16) u80 80),Z1599,Z1599⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7749,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3614⟩,⟨⟨Z1002,(R (R Z5242 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1780,(R Z6977 u70 70),Z1780,Z1780⟩,(R u120 Z2660 120),Z3859⟩⟩,⟨⟨⟨Z141,(R (R Z4446 u26 26) u90 90),Z141,Z141⟩,⟨Z1212,(R (R Z5599 u26 26) u90 90),Z1212,Z1212⟩,⟨(R (R Z2075 u8 8) u56 56),(R (R Z7368 u16 16) u80 80),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z459,(R Z4745 u8 8),Z459,Z459⟩,⟨Z1456,(R Z5740 u124 124),Z1456,Z1456⟩,⟨(R u43 Z2250 43),Z7502,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3351⟩,⟨⟨Z750,Z4957,Z750,Z750⟩,⟨(R u87 Z1615 87),(R Z6805 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2509 113),Z7843,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3660⟩,⟨⟨Z1031,(R Z5275 u126 126),Z1031,Z1031⟩,⟨Z1847,Z7077,Z1847,Z1847⟩,(R u113 Z2726 113),Z3884⟩⟩,⟨⟨⟨Z187,(R (R Z4468 u26 26) u90 90),Z187,Z187⟩,⟨Z1241,(R (R Z5617 u26 26) u90 90),Z1241,Z1241⟩,⟨Z2093,(R (R Z7389 u16 16) u80 80),Z2093,Z2093⟩,Z3067⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4800 u8 8) u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1500,(R Z5830 u126 126),Z1500,Z1500⟩,⟨(R u45 Z2310 45),Z7593,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3460⟩,⟨⟨Z906,Z4997,Z906,Z906⟩,⟨Z1653,(R (R (R Z6920 u16 16) u70 70) u80 80),Z1653,Z1653⟩,(R u49 Z2526 49),Z3721⟩,⟨⟨Z1098,(R (R Z5341 u26 26) u90 90),Z1098,Z1098⟩,⟨Z1888,(R (R Z7295 u16 16) u80 80),Z1888,Z1888⟩,(R u120 Z2815 120),(R (R Z4044 u8 8) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4248 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,(R (R Z5431 u26 26) u90 90),Z1139,Z1139⟩,⟨Z1959,(R (R Z7323 u16 16) u80 80),Z1959,Z1959⟩,(R u120 Z2882 120)⟩,⟨⟨Z318,Z4604,Z318,Z318⟩,⟨Z1383,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1383,Z1383⟩,⟨(R u43 Z2210 43),Z7420,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z614 u80 80),(R Z4859 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6364,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2357 109),Z7663,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3555⟩,⟨⟨Z989,(R Z5205 u124 124),Z989,Z989⟩,⟨Z1749,(R Z6949 u70 70),Z1749,Z1749⟩,(R u113 Z2605 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4425 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1188 87),(R Z5507 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,(R (R Z7349 u16 16) u80 80),Z2043,Z2043⟩,Z2947⟩,⟨⟨Z385,(R Z4704 u126 126),Z385,Z385⟩,⟨Z1421,(R (R Z5705 u124 124) u126 126),Z1421,Z1421⟩,⟨(R u107 Z2238 107),Z7451,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u78 Z716 78),(R (R Z4902 u8 8) u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u87 Z1603 87),(R (R Z6775 u16 16) u80 80),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7761,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3619⟩,⟨⟨Z1006,Z5247,Z1006,Z1006⟩,⟨(R u43 Z1789 43),(R Z6993 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2673 120),Z3864⟩⟩,⟨⟨⟨Z165,(R (R Z4450 u26 26) u90 90),Z165,Z165⟩,⟨(R u87 Z1229 87),(R (R Z5603 u26 26) u90 90),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u120 Z2081 120),(R (R Z7372 u16 16) u80 80),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u78 Z486 78),(R Z4768 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5752 u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),(R Z7530 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3373⟩,⟨⟨(R Z774 u80 80),Z4965,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1621,Z6844,Z1621,Z1621⟩,(R u113 Z2513 113),Z3680⟩,⟨⟨Z1040,(R Z5289 u124 124),Z1040,Z1040⟩,⟨Z1856,Z7102,Z1856,Z1856⟩,Z2751,(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z192,Z4496,Z192,Z192⟩,⟨(R u120 Z1245 120),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7393 u16 16) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 Z551 107),(R Z4812 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1515,(R Z5854 u124 124),Z1515,Z1515⟩,⟨(R u109 Z2316 109),Z7608,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3465⟩,⟨⟨(R Z930 u90 90),(R Z5010 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1664,(R (R (R Z6925 u16 16) u70 70) u80 80),Z1664,Z1664⟩,(R u113 Z2549 113),Z3737⟩,⟨⟨Z1102,(R (R Z5346 u26 26) u90 90),Z1102,Z1102⟩,⟨(R u45 Z1898 45),(R (R Z7302 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u120 (R u87 Z2820 87) 120),(R (R Z4072 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25363 ok25363)
