import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 1004417075240370184) (lf 57349)) (node (lf 31338833158153) (lf 14228676692) (lf 9445588740936546369574) (lf 31338833158153)) (node (lf 140750441922744) (lf 837753101628162072) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925349) (lf 1144008871808794668) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111943) (lf 3178821) (lf 765686707470549000) (lf 110512261111943)) (node (lf 61026049777679) (lf 116561319690324) (lf 1044939574134423612) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 783713204634501150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541313192) (lf 12483231802) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 114358941237384) (lf 3228021) (lf 828755793682972684) (lf 114358941237384)) (node (lf 135802505339063) (lf 94567664648236) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858284177) (lf 1008893186271871006) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577380161132323242064) (lf 900819988549009462) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14765211796) (lf 10940039198) (lf 6789149506826970382372) (lf 14765211796)) (node (lf 11658900736126696767532) (lf 9664659568) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8120967257) (lf 95669054717996) (lf 8120967257) (lf 8120967257)) (node (lf 115457138711704186634616894) (lf 7600977402648716738632) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3473695) (lf 1062953972912513086) (lf 1597587)) (node (lf 128104447385737) (lf 1008913531129298998) (lf 882798990016872490) (lf 128104447385737)) (node (lf 117111478853765) (lf 918817895189413912) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 8264961095818015064110) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3408207) (lf 882780298319200264) (lf 2885787659)) (node (lf 105015105904783) (lf 139651063988348) (lf 1099005860212703292) (lf 105015105904783)) (node (lf 100344827939109294114947140) (lf 7084369466302363254814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 13422690376) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268876933) (lf 3441021) (lf 114354578489356) (lf 10268876933)) (node (lf 35737953558569) (lf 14228258900) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990867) (lf 783718702461075496) (lf 1990867) (lf 1990867)) (node (lf 134706416615636) (lf 7527136375461634375738) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6509813785) (lf 13087604776) (lf 828752495416639524) (lf 6509813785)) (node (lf 34638576148511) (lf 711652312061558808) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 116559775957036) (lf 1810635) (lf 1810635)) (node (lf 70927023841393) (lf 1008916275747618888) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 882780298318807048) (lf 11074183301)) (node (lf 129205167055019) (lf 1008913531800387648) (lf 8560118010396182773810) (lf 129205167055019)) (node (lf 13893165191) (lf 83571206193176) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 918829989012013102) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 3391835) (lf 8781587002582412951560) (lf 43433863667727)) (node (lf 864786797510852752) (lf 756691608480841758) (lf 8560226106682844512324) (lf 864786797510852752)) (node (lf 100949364644900102929465414) (lf 7379562407478526738462) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856929871) (lf 139651802185806) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282224791) (lf 107214061830190) (lf 1153055653616320524) (lf 12282224791)) (node (lf 101717107875993) (lf 102264246075450) (lf 101717107875993) (lf 101717107875993)) (node (lf 9003002018649834406036) (lf 7379535391378320605224) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926621139049) (lf 9371900854828492554298) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 10773348923201055662114) (lf 107213927350316) (lf 8560226089090658467876) (lf 10773348923201055662114)) (node (lf 106115691372703) (lf 7527046284777389129752) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369933) (lf 8264979109117012951084) (lf 8389369933) (lf 8389369933)) (node (lf 70926621089857) (lf 112158508449868) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11208417415) (lf 3309881) (lf 6789140484234552836104) (lf 11208417415)) (node (lf 59927477723149) (lf 1144024267454660680) (lf 8707718987882426777656) (lf 59927477723149)) (node (lf 128107132035271) (lf 7600833264370896437278) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 102266795671606) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3260777) (lf 765702099425329164) (lf 96217938911371)) (node (lf 1089971177395601554) (lf 819747500822282280) (lf 9445795929609149972560) (lf 1089971177395601554)) (node (lf 1712209) (lf 7822338308443889827870) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 7084387493895012302902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 972878684850667668) (lf 774708756306296856) (lf 1152999578522845198) (lf 972878684850667668)) (node (lf 138001528610995) (lf 112159850627148) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728711) (lf 9371864816135868874792) (lf 1728711) (lf 1728711)) (node (lf 17114816755) (lf 918839885153534016) (lf 17114816755) (lf 17114816755))) (node (node (lf 88859811120685952352403462) (lf 107214061666350) (lf 7010564480006927826982) (lf 88859811120685952352403462)) (node (lf 9371810785588751548590) (lf 116558433779736) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 8657838161) (lf 918828890037256236) (lf 8657838161) (lf 8657838161)) (node (lf 3293443) (lf 116556554960980) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 1098994317085540366) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1597552) (lf 9445777892120896274470) (lf 11342766245)) (node (lf 1630403) (lf 864774699660869656) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 105564793733166) (lf 1925351) (lf 1925351))) (node (node (lf 92919001391241) (lf 3293509) (lf 8707628889501600137224) (lf 92919001391241)) (node (lf 11745452199) (lf 123158389456992) (lf 936856480001851452) (lf 11745452199)) (node (lf 13893214411) (lf 102265185058846) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 112163071557696) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3375481) (lf 1044928579017981964) (lf 12013707411)) (node (lf 105015642841239) (lf 837765197866680366) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 1144001175227334686) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852679219) (lf 8265096208204882935862) (lf 7852679219) (lf 7852679219))) (node (node (lf 1802388) (lf 900827138461597726) (lf 8560036937906308562980) (lf 1802388)) (node (lf 1564735) (lf 139647641436280) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 7527055302971760164908) (lf 8120901657) (lf 8120901657)) (node (lf 141304358985919) (lf 918844283468480584) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1071984262045827155) (lf 1409359877)) (node (lf 8560118005452542083208) (lf 878307492936286266) (lf 1071950177185005610) (lf 8560118005452542083208)) (node (lf 8412670172896167502018) (lf 927825093638864920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 7822257252446690033710) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3211601) (lf 1071931485487333384) (lf 11476885643)) (node (lf 131403384938639) (lf 10201727000) (lf 1153051255569743932) (lf 131403384938639)) (node (lf 121510062301381) (lf 8264961087021922041886) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630956) (lf 113263388508236) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954846693886673028) (lf 3359103) (lf 140746078781452) (lf 954846693886673028)) (node (lf 66524279136297) (lf 1179772) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327672045589) (lf 109962437656616) (lf 64327672045589) (lf 64327672045589)) (node (lf 134706416615636) (lf 9371810782835944980538) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 158336117096472) (lf 107213658914856) (lf 9002839860469435924516) (lf 158336117096472)) (node (lf 69823216705567) (lf 6715371531134182948888) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 11543740460) (lf 2056403) (lf 2056403)) (node (lf 70927023808609) (lf 109959485259848) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1105927) (lf 3326251) (lf 1152996279987568648) (lf 1105927)) (node (lf 8633913990596238000266) (lf 1144019869408149568) (lf 8707718984583891894322) (lf 8633913990596238000266)) (node (lf 40136939708425) (lf 92369580261406) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 927837189072076846) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598986) (lf 3375457) (lf 8781695088973470040072) (lf 9961593105864873598986)) (node (lf 105564794585232) (lf 819742003264143390) (lf 8781695121958818873412) (lf 105564794585232)) (node (lf 100949364644899552838074382) (lf 8265006123018195828766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856700463) (lf 14228095060) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1677893641) (lf 107215269789760) (lf 738668408241160206) (lf 1677893641)) (node (lf 105565532897432) (lf 105562780860480) (lf 105565532897432) (lf 105565532897432)) (node (lf 729159) (lf 9371783751342576058408) (lf 729159) (lf 729159)) (node (lf 70926621024313) (lf 9371954898024021098554) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 774711505958748292) (lf 1144008874291871788) (lf 9003056033251550101540) (lf 774711505958748292)) (node (lf 140200686117023) (lf 774702706844860440) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 9371783753541599313964) (lf 14832804045) (lf 14832804045)) (node (lf 17249059040) (lf 954876378217087054) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 7674584199774221926408) (lf 40134926082057)) (node (lf 130303739125925) (lf 954875284275494988) (lf 9002893914660080746552) (lf 130303739125925)) (node (lf 128107132035269) (lf 774706005648179230) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 113261912113206) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955783) (lf 3244397) (lf 882795691481792524) (lf 113810124955783)) (node (lf 34638441930803) (lf 927833891879370792) (lf 9445795942803289505896) (lf 34638441930803)) (node (lf 53331750412361) (lf 918821193724297246) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372022478413690945710) (lf 837769593765707830) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 878301993096364056) (lf 9003074035555431710734) (lf 1269787)) (node (lf 138001260109995) (lf 1008919575893114958) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 8265096200508301541416) (lf 2023647) (lf 2023647)) (node (lf 16846250171) (lf 927847084676726848) (lf 16846250171) (lf 16846250171))) (node (node (lf 6715398561535624495238) (lf 12483584058) (lf 8560118003799113007142) (lf 6715398561535624495238)) (node (lf 1581121) (lf 10201563160) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191888) (lf 927836089292013612) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3547567) (lf 123153356292192) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 1062950674377629752) (lf 1597573)) (node (lf 11342766217) (lf 1597564) (lf 8707664936990316838954) (lf 11342766217)) (node (lf 97926090784102505085681668) (lf 8265042148516679974936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 116559910174766) (lf 1990891) (lf 1990891))) (node (node (lf 6198790635083801870468) (lf 3424585) (lf 7010591485112017682440) (lf 6198790635083801870468)) (node (lf 12819226791) (lf 1144037463741677664) (lf 1098986069003108412) (lf 12819226791)) (node (lf 8634004080183119200394) (lf 113260301500446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 12885819456) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3473785) (lf 1062947375842476044) (lf 1220629)) (node (lf 105015642742935) (lf 95667176276014) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322190992) (lf 94569274638376) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16846315699) (lf 1008906380142968886) (lf 16846315699) (lf 16846315699))) (node (node (lf 86441664369572064459407374) (lf 107212987826206) (lf 6789167521225479897124) (lf 86441664369572064459407374)) (node (lf 69823350956091) (lf 6715326495137909162008) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272265) (lf 783720901215895596) (lf 15101272265) (lf 15101272265)) (node (lf 140204578824383) (lf 927851482454802504) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 1099008066416705644) (lf 2483134469)) (node (lf 90068884532267570048622626) (lf 1008913531397734458) (lf 9445588743135569625130) (lf 90068884532267570048622626)) (node (lf 8412670172895966150788) (lf 954846691940007960) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 9371810776238875213870) (lf 6778560549) (lf 6778560549))) (node (node (lf 1207006482449645572) (lf 3424597) (lf 8560145008904202862600) (lf 1207006482449645572)) (node (lf 11745468561) (lf 900803498022076440) (lf 9002893917958615629886) (lf 11745468561)) (node (lf 8707854109071898132676) (lf 9371765731446508404766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 13691191372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691241495) (lf 3473791) (lf 1062963868517138444) (lf 3691241495)) (node (lf 66524816023577) (lf 927841588460765238) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762974726248130400632852) (lf 123156577386536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 8265042167208377647162) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 11544059948) (lf 936838887815741476) (lf 352291)) (node (lf 69823216607263) (lf 8264898033328603856920) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 819749697698054188) (lf 2056347) (lf 2056347)) (node (lf 70927023611969) (lf 927853681478058060) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 7674485120582419595272) (lf 4764852231)) (node (lf 24741897609229) (lf 927851487487967304) (lf 9445795913116475555890) (lf 24741897609229)) (node (lf 57729259970569) (lf 756691606870229022) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1008901982364893230) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 3490145) (lf 9003074032256896827400) (lf 96216999387275)) (node (lf 11289920815357227327522) (lf 918821195066474526) (lf 9003074065242245660740) (lf 11289920815357227327522)) (node (lf 114912858267791) (lf 7527172388865490616350) (lf 114912858267791) (lf 114912858267791)) (node (lf 110621361574202983892762670) (lf 15033401440) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 84628054252196339615170568) (lf 123156242235488) (lf 765690006005432334) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 927851484065415240) (lf 1531963) (lf 1531963)) (node (lf 974919) (lf 7822320299542938452008) (lf 974919) (lf 974919)) (node (lf 113643749955258445950812216) (lf 102262903865402) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1026915284114751620) (lf 900827139535339566) (lf 9445795905419894161444) (lf 1026915284114751620)) (node (lf 105015911243935) (lf 7084333434206809341976) (lf 105015911243935) (lf 105015911243935)) (node (lf 778319) (lf 7822320301741961707564) (lf 778319) (lf 778319)) (node (lf 141304291655872) (lf 113258020077646) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 79791760605869319544422404) (lf 3211583) (lf 6272640657369000624136) (lf 79791760605869319544422404)) (node (lf 34637770743847) (lf 112163273277516) (lf 8781695115361749106744) (lf 34637770743847)) (node (lf 128106595131529) (lf 6862972508620426952734) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 12214796342) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 1071946878649925644) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 92368641425448) (lf 9445831973799331790956) (lf 93696104730989123407855638)) (node (lf 62127843418185) (lf 927828392710619166) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084202601) (lf 7600923349557583544374) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1269899) (lf 918841536568459288) (lf 8707691946493453205524) (lf 1269899)) (node (lf 1126004372998013082) (lf 1008922874427998292) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023575) (lf 1008898683024703528) (lf 2023575) (lf 2023575)) (node (lf 68727329366077) (lf 954868682440998976) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8486322024707295297670) (lf 13422362659) (lf 855775192826740774) (lf 8486322024707295297670)) (node (lf 4362575929) (lf 8264961083723387158552) (lf 4362575929) (lf 4362575929)) (node (lf 1153045214564909264) (lf 954857687324721196) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260681) (lf 1144037459111116896) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 140746078969916) (lf 1597575)) (node (lf 11342749833) (lf 878307492667850806) (lf 8560118005998136262698) (lf 11342749833)) (node (lf 117111747322053) (lf 7600977376260437671960) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 11677958190) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399558) (lf 3391821) (lf 8781478916191355863048) (lf 7379454317793767399558)) (node (lf 16040583343) (lf 10939760760) (lf 1071971067906097212) (lf 16040583343)) (node (lf 59928820162629) (lf 10604183582) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 112163608428616) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243039678052057092) (lf 3219847) (lf 1098979471933243404) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 12886081600) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 942163) (lf 6862972514117985091624) (lf 942163) (lf 942163)) (node (lf 68727597867093) (lf 1144014369366868022) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 999903581552459918) (lf 1144003926154002462) (lf 8560054952304818077732) (lf 999903581552459918)) (node (lf 35738356146207) (lf 7600770210677578252312) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007691) (lf 105564659515436) (lf 1007691) (lf 1007691)) (node (lf 9445881518900173848766) (lf 954873079682203720) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 738665108095467528) (lf 4630814725)) (node (lf 102816082665643) (lf 900827140743299136) (lf 9445777894319919530026) (lf 102816082665643)) (node (lf 13893181639) (lf 9371954879332323426328) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 900815591039369262) (lf 15638241445) (lf 15638241445))) (node (node (lf 1207006484530044932) (lf 3359063) (lf 8707745983091911983112) (lf 1207006484530044932)) (node (lf 12953428137) (lf 83572548304920) (lf 9003074061943710777406) (lf 12953428137)) (node (lf 1062970472097464516) (lf 7600896314765679738910) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307833036972) (lf 123159127523406) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12282175639) (lf 107212988088350) (lf 1153049056546455564) (lf 12282175639)) (node (lf 11511308765289750265880) (lf 100065222819894) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 134705007206597) (lf 139649252048936) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783975) (lf 7822338323837052616762) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400995) (lf 918828887084204067) (lf 1153011673150750756) (lf 1400995)) (node (lf 106115691405487) (lf 94568200896536) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321741) (lf 7084387488397454164012) (lf 6510321741) (lf 6510321741)) (node (lf 70926889525345) (lf 1008918474770874444) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 7674512142180183867400) (lf 13355786375)) (node (lf 59926403964941) (lf 109964249923656) (lf 1062950674377441336) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 6862963501421172195358) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 1144009971320356910) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431687) (lf 3309923) (lf 765690004797243404) (lf 113809185431687)) (node (lf 133602945163411) (lf 86871083286558) (lf 8781695128555888640080) (lf 133602945163411)) (node (lf 8191291231262545068174) (lf 900806794946347038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452463) (lf 17046683760) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280490633) (lf 13087408252) (lf 882783596854083598) (lf 119307280490633)) (node (lf 34638576115755) (lf 109960827469896) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 9371846801737359360040) (lf 1827033) (lf 1827033)) (node (lf 2056315) (lf 900825486107148352) (lf 2056315) (lf 2056315))) (node (node (lf 88858040197222780681601030) (lf 1008913530592428078) (lf 8560054953404329705510) (lf 88858040197222780681601030)) (node (lf 140200551833775) (lf 105563317338136) (lf 140200551833775) (lf 140200551833775)) (node (lf 1827023) (lf 9371846803936382615596) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 1144027563506499662) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92918464454791) (lf 3408193) (lf 8560036922513145774088) (lf 92918464454791)) (node (lf 61027123585067) (lf 113262784806990) (lf 9445795916415010439224) (lf 61027123585067)) (node (lf 8560262142083443769540) (lf 7600842271570151194654) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 109963645616186) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731956873) (lf 3482023) (lf 91263491948556) (lf 9731956873)) (node (lf 101717107957927) (lf 900814493138354220) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858317001) (lf 954849990743326750) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695761) (lf 864791192335286326) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550660251) (lf 107212585271320) (lf 1153002877057728532) (lf 12550660251)) (node (lf 68723839311931) (lf 123154966904928) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973385289) (lf 92367030714408) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792886373586534460) (lf 9371954901322555981888) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727112241189) (lf 13691805772) (lf 1071947978161750054) (lf 57727112241189)) (node (lf 11806492703664705601592) (lf 7084387477402337886232) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876647) (lf 94566053969964) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 139646433460336) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 122606552645644) (lf 90117)) (node (lf 57728185999397) (lf 15033720928) (lf 8560226090190170095654) (lf 57728185999397)) (node (lf 565315) (lf 837753101896597528) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1144008871808827436) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3195205) (lf 7231889363602151653384) (lf 84122371432581)) (node (lf 61027123585039) (lf 116561319755860) (lf 1062953972912341052) (lf 61027123585039)) (node (lf 8560262142083443753096) (lf 783713204902936606) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108407095464) (lf 12483264570) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1204243) (lf 3277173) (lf 93462515236876) (lf 1204243)) (node (lf 101717107859607) (lf 94567664681004) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573265) (lf 9371954882630858309662) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577380161132323209296) (lf 900819989085880374) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14765211796) (lf 13087522846) (lf 747687702123823140) (lf 14765211796)) (node (lf 11658900736126696767532) (lf 9664692336) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 6510288921) (lf 6862972516317008347180) (lf 6510288921) (lf 6510288921)) (node (lf 115457138711704186097745982) (lf 8265060189303468556360) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 1098994320306765886) (lf 7158066364012550996100)) (node (lf 12416524425) (lf 100066497790006) (lf 936842186350624810) (lf 12416524425)) (node (lf 125908377247941) (lf 9371864807339775852568) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 7084387489496965791790) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3440975) (lf 936823494652952584) (lf 2885804043)) (node (lf 131403384971407) (lf 711652313672171544) (lf 1153049056546455612) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 7379517371482252951582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 13422755912) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295441557) (lf 3473789) (lf 127550328635404) (lf 14295441557)) (node (lf 35737953558553) (lf 15033565280) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728659) (lf 100066832859176) (lf 1728659) (lf 1728659)) (node (lf 16443654372) (lf 7822284280641524072506) (lf 16443654372) (lf 16443654372))) (node (node (lf 6510092319) (lf 900812289282998307) (lf 7010591500505180471332) (lf 6510092319)) (node (lf 69823216705591) (lf 711652312329994264) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 123156845821996) (lf 2056413) (lf 2056413)) (node (lf 70927023841377) (lf 9371954905720602493000) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 936823494652559368) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 107215269527616) (lf 882803388063383602) (lf 6862972516324592599178)) (node (lf 8486430125394151096454) (lf 1143997876692516888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 9371864819434403758126) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879698046982) (lf 3440987) (lf 9002947931467330224136) (lf 9961448981879698046982)) (node (lf 105564794618024) (lf 774706006990356510) (lf 8707800059272789360708) (lf 105564794618024)) (node (lf 100948774286038799349235726) (lf 7527136360068471586846) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856897103) (lf 123159530176596) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12282159239) (lf 1335440) (lf 6125057700878335901710) (lf 12282159239)) (node (lf 106115288604825) (lf 1144016569598197818) (lf 106115288604825) (lf 106115288604825)) (node (lf 9003002017000365523092) (lf 7822257249148155150376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926621122665) (lf 1008908578629353530) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 88255274378863047984037892) (lf 94568939716652) (lf 8707800041680603316260) (lf 88255274378863047984037892)) (node (lf 140200686117047) (lf 7600833261072361553944) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 837764096207568940) (lf 15101305045) (lf 15101305045)) (node (lf 70926620958785) (lf 112158508515404) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 738665109706276872) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 1144024269602144328) (lf 9002866893062316474424) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 7822194193255813709854) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642343) (lf 105565330604086) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113810124955787) (lf 3309929) (lf 828752495148040204) (lf 113810124955787)) (node (lf 1089973376418857106) (lf 837761899331797032) (lf 9445831958406169002064) (lf 1089973376418857106)) (node (lf 44535523156041) (lf 8265060166213724373022) (lf 44535523156041) (lf 44535523156041)) (node (lf 1076488969238724782) (lf 7527109351664846848054) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7969822186296669536392) (lf 878297595049787416) (lf 8707908115977032499214) (lf 7969822186296669536392)) (node (lf 105015911211163) (lf 112159850692684) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 8265069178910537269288) (lf 2023635) (lf 2023635)) (node (lf 17114816747) (lf 918839885421969472) (lf 17114816747) (lf 17114816747))) (node (node (lf 100617059377319) (lf 1144021519413788718) (lf 828753594928267302) (lf 100617059377319)) (node (lf 9371810785588751483038) (lf 123155503644696) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 106390194929471084095537232) (lf 918828890305691692) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3318163) (lf 1144030862041284692) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 122606552842276) (lf 1106053)) (node (lf 101716168335525) (lf 1335416) (lf 9003074048749571244070) (lf 101716168335525)) (node (lf 1663171) (lf 7527172385566955733016) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 109962840309806) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3342661) (lf 9445498652451324379144) (lf 110511187435657)) (node (lf 12819226795) (lf 123158389522528) (lf 1044942872669356092) (lf 12819226795)) (node (lf 15772262603) (lf 105563719991326) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 113262583201856) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 3408249) (lf 1062942977795899404) (lf 12013723795)) (node (lf 135802505322675) (lf 864786795630952494) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085524113) (lf 86869741076510) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577896691) (lf 954863184077553718) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 918841536971112478) (lf 8707610890496253411364) (lf 1302559)) (node (lf 35738356244535) (lf 139647641436284) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272277) (lf 7600842279266732589100) (lf 15101272277) (lf 15101272277)) (node (lf 141304358953151) (lf 7822347338732888768584) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 1099005860212703315) (lf 2483101701)) (node (lf 1400875) (lf 900827140340645946) (lf 1153014971685634090) (lf 1400875)) (node (lf 7822338331541218279556) (lf 927825094444171288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 8264979110216524578862) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3244369) (lf 1098953083654209544) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 819738704729260056) (lf 1153052355081388092) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 819742001116659742) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 116561923440716) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 3383707) (lf 1062953972912341004) (lf 1237015)) (node (lf 66524279136281) (lf 17046831230) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327135043605) (lf 112161460944936) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443539668) (lf 7527172404258653405242) (lf 16443539668) (lf 16443539668))) (node (node (lf 158336117375000) (lf 107213658980392) (lf 9445561718239270469668) (lf 158336117375000)) (node (lf 34638307647519) (lf 7084306412609045069848) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728667) (lf 139649520484396) (lf 1728667) (lf 1728667)) (node (lf 70927023808577) (lf 1144024264971616328) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 6051171642093026263048) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 1144021520621748288) (lf 9445588747533616136242) (lf 8633913991695749628042)) (node (lf 57729259986953) (lf 7379454321087469649950) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 8265096203806836424750) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593105864873598982) (lf 3408225) (lf 9003056017858387312648) (lf 9961593105864873598982)) (node (lf 105564660367504) (lf 837756401773658142) (lf 9003056050843736145988) (lf 105564660367504)) (node (lf 131405666967755) (lf 864777997927317534) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438324303) (lf 139652204838996) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3825410069) (lf 109964250185800) (lf 8560027918612425900046) (lf 3825410069)) (node (lf 101717040758936) (lf 105562780926016) (lf 101717040758936) (lf 101717040758936)) (node (lf 974937) (lf 864783495485456424) (lf 974937) (lf 974937)) (node (lf 70926620893241) (lf 102262635364410) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 1026915284316102818) (lf 11678277678) (lf 9445777891021384646692) (lf 1026915284316102818)) (node (lf 105015911309487) (lf 774702707113295896) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810645) (lf 7527136367765052981292) (lf 1810645) (lf 1810645)) (node (lf 17249059008) (lf 1008919573745631310) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 9740061028098481635332) (lf 3244349) (lf 8560027915313891016712) (lf 9740061028098481635332)) (node (lf 15906218149) (lf 1008918479804039244) (lf 9445615772429915291704) (lf 15906218149)) (node (lf 114912455598217) (lf 9371720695450234617886) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 116560447045686) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198697607) (lf 3309933) (lf 936838887815544844) (lf 113811198697607)) (node (lf 31339772796967) (lf 954855489643642920) (lf 9003083092232709718120) (lf 31339772796967)) (node (lf 62127843434569) (lf 9371864810638310735902) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 9371783759039157452854) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3959676955) (lf 878304192119652376) (lf 9445831922122285285390) (lf 3959676955)) (node (lf 855786745484361882) (lf 113259362254926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826967) (lf 954855487496159272) (lf 1826967) (lf 1826967)) (node (lf 1144052310303654074) (lf 8265096213702441074752) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 8486322024707362447522) (lf 13087752250) (lf 8707691956389057855526) (lf 8486322024707362447522)) (node (lf 35738356260921) (lf 139648178307096) (lf 35738356260921) (lf 35738356260921)) (node (lf 1013431976714764496) (lf 927836089560449068) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178761) (lf 123153624727648) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 1098994319904112696) (lf 1138823)) (node (lf 15637749927) (lf 17046986878) (lf 9445534699940041080874) (lf 15637749927)) (node (lf 97926681079912863791333380) (lf 900803496411463704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 123156980039726) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7674674271766769500168) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 13087211632) (lf 1153029265336860732) (lf 11745419407)) (node (lf 1679437) (lf 116558836432926) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 12885884992) (lf 15906726059) (lf 15906726059))) (node (node (lf 46730922074131) (lf 3506553) (lf 101159096745996) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 95667176308782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322158224) (lf 7527046293573482151976) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9224480056519836713138) (lf 1008906380411404342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014032031887) (lf 107212987891742) (lf 765702100633337892) (lf 105014032031887)) (node (lf 35738356211759) (lf 6862900447727854010392) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272217) (lf 9371729710346070769708) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099734106334) (lf 927851482723237960) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 1153051255569743955) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 107214866874426) (lf 9445615764733333897258) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 9371900836136794882072) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 7600959373956556062766) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 3473749) (lf 8707718961494147710984) (lf 9887797121270128132100)) (node (lf 12953444521) (lf 918817896531591192) (lf 8707908142365311565886) (lf 12953444521)) (node (lf 990906280989769924) (lf 7084387480700872769566) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307833233612) (lf 13691224140) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268893331) (lf 3506559) (lf 1153035862406725644) (lf 10268893331)) (node (lf 66524279021593) (lf 1008906381753581622) (lf 66524279021593) (lf 66524279021593)) (node (lf 102762974708232082422267924) (lf 11275206696) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800631) (lf 900822188109135930) (lf 8523800631) (lf 8523800631))) (node (node (lf 417827) (lf 13087637548) (lf 1044925280483246116) (lf 417827)) (node (lf 96111964126363120197550110) (lf 756688307798474776) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956932425629850) (lf 819749698234925100) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889590897) (lf 927853681746493516) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 8707502788712033533960) (lf 9597689991)) (node (lf 59926403964965) (lf 954873085252239432) (lf 855785088431390776) (lf 59926403964965)) (node (lf 57729796874249) (lf 756691607138664478) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 9371954891426951331886) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431691) (lf 3514795) (lf 9445795890026731372552) (lf 113809185431691)) (node (lf 11289920813158002606098) (lf 1008893187614048286) (lf 9445795923012080205892) (lf 11289920813158002606098)) (node (lf 131405666967695) (lf 7600959365160463040542) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 139653010145376) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84122774184073) (lf 123158389719136) (lf 8560117990604973473806) (lf 84122774184073)) (node (lf 34638710399027) (lf 1008916277358231624) (lf 34638710399027) (lf 34638710399027)) (node (lf 581655) (lf 8265042157312772997160) (lf 581655) (lf 581655)) (node (lf 113643491687329514818043960) (lf 7600959383852160712768) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1368103) (lf 918841538044854318) (lf 9445831934216913190948) (lf 1368103)) (node (lf 140200551866543) (lf 8264925054926368129048) (lf 140200551866543) (lf 140200551866543)) (node (lf 1040479) (lf 900814490990870572) (lf 1040479) (lf 1040479)) (node (lf 17248813248) (lf 1144027563506401358) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 9740205152083657170950) (lf 3277119) (lf 6789149491433807593480) (lf 9740205152083657170950)) (node (lf 25841409253391) (lf 1144026468625399884) (lf 9003056044246666379320) (lf 25841409253391)) (node (lf 128107668971721) (lf 7084333437505344225310) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 12214829110) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600842271574581174410) (lf 3408241) (lf 1153011673150554124) (lf 7600842271574581174410)) (node (lf 93696104703966975552176150) (lf 1144006673993547816) (lf 9445831974898843418734) (lf 93696104703966975552176150)) (node (lf 62128917192781) (lf 927828392979054622) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 7822284278442500816950) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1532059) (lf 954870333587488792) (lf 882786895388966932) (lf 1532059)) (node (lf 1126002723126591642) (lf 116557897138260) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002143725928598) (lf 1008898683561574440) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 114852675792889672658419804) (lf 1008911877164236864) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1384489) (lf 13423108168) (lf 882796790993616934) (lf 1384489)) (node (lf 70922862567481) (lf 819738703118647320) (lf 70922862567481) (lf 70922862567481)) (node (lf 843877) (lf 1008900882584829996) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 1144037459111149664) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 140751649374268) (lf 1204363)) (node (lf 15637749925) (lf 900827140072210486) (lf 8707691958588081111082) (lf 15637749925)) (node (lf 125907840344261) (lf 8265060162915189489688) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 139649654702126) (lf 1597603) (lf 1597603))) (node (node (lf 7379454317793767399556) (lf 3457357) (lf 9002839845076273135624) (lf 7379454317793767399556)) (node (lf 16040452239) (lf 13087244408) (lf 1153035862406725692) (lf 16040452239)) (node (lf 44535388872717) (lf 10604216350) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 113263120072776) (lf 16846250155) (lf 16846250155))) (node (node (lf 1243039678253408260) (lf 3375485) (lf 1153022668266995724) (lf 1243039678253408260)) (node (lf 9076653869361651826838) (lf 13422952520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679955) (lf 7084333443002902364200) (lf 679955) (lf 679955)) (node (lf 13724936103172250681444) (lf 100063880609846) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 999903581552427150) (lf 1144021518340046878) (lf 8707628904894762926116) (lf 999903581552427150)) (node (lf 69823350956079) (lf 7822131139562495524888) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584825608356753915930) (lf 109962706092076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9408965512754617893054) (lf 954873080487510088) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3260711) (lf 765686706262343688) (lf 10000343173)) (node (lf 102815948431499) (lf 918841539252813888) (lf 9003074050948594499626) (lf 102815948431499)) (node (lf 15503794375) (lf 83570937692184) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 900815591307804718) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3424599) (lf 8781532959386884407304) (lf 1171471)) (node (lf 11611218065) (lf 83572548370456) (lf 9445795919713545322558) (lf 11611218065)) (node (lf 1062970472298815684) (lf 8264979101420431556638) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1067481769849749676) (lf 13825343566) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546515) (lf 92368640737315) (lf 1071986461069115404) (lf 10671546515)) (node (lf 11511308769138242289688) (lf 900822189719748666) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 134704470204565) (lf 7084369471799921393704) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 8265096210403906191418) (lf 17114783927) (lf 17114783927))) (node (node (lf 1466531) (lf 918828892922937388) (lf 8560145024297365651492) (lf 1466531)) (node (lf 106115691405471) (lf 6862963498122637312024) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389402717) (lf 7379535393577343860780) (lf 8389402717) (lf 8389402717)) (node (lf 70926889525313) (lf 1008918475039309900) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10134610055) (lf 3522871) (lf 8707529810309797806088) (lf 10134610055)) (node (lf 33538124849165) (lf 109962102505544) (lf 1098979471933276216) (lf 33538124849165)) (node (lf 99135754527527676485861384) (lf 7084324430306089467934) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 95665834098734) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938927759) (lf 3178857) (lf 78069352218636) (lf 96217938927759)) (node (lf 133603213598867) (lf 1144001176435408926) (lf 9003056057440805912656) (lf 133603213598867)) (node (lf 8781650092566125297806) (lf 900806795214782494) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407143362735) (lf 1015928) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 119309428007061) (lf 139648916652158) (lf 1044913185855340558) (lf 119309428007061)) (node (lf 94905178124558541550600218) (lf 1144024266179592264) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777863) (lf 8265060171711282511912) (lf 1777863) (lf 1777863)) (node (lf 8523849851) (lf 900825486644019264) (lf 8523849851) (lf 8523849851))) (node (node (lf 88859811120685952419553314) (lf 107214061568046) (lf 8707628905994274553894) (lf 88859811120685952419553314)) (node (lf 140200551833759) (lf 109961363914776) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 7600977387255553949740) (lf 2089183) (lf 2089183)) (node (lf 3219847) (lf 1008922872817385556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110510650499207) (lf 3440961) (lf 8707610875103090622472) (lf 110510650499207)) (node (lf 61026049810447) (lf 113262784872526) (lf 9445804923614265196600) (lf 61026049810447)) (node (lf 7969930299079227113608) (lf 7822203200455068467230) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542568) (lf 116560715481146) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114908697059465) (lf 3506545) (lf 1044926379994693644) (lf 114908697059465)) (node (lf 101717107957911) (lf 918828891647868972) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573325) (lf 9371900839435329765406) (lf 123709085573325) (lf 123709085573325)) (node (lf 70926084153425) (lf 9371810780636921724982) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12550627475) (lf 1144003925751349272) (lf 8707800032884510294036) (lf 12550627475)) (node (lf 68723570860077) (lf 123154966970464) (lf 68723570860077) (lf 68723570860077)) (node (lf 8120901717) (lf 92367299149864) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 105561170247744) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174537) (lf 13825761358) (lf 1153012772662378534) (lf 31338833174537)) (node (lf 12953575609) (lf 7379535382582227583000) (lf 12953575609) (lf 12953575609)) (node (lf 942183) (lf 94566322405420) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 116007604027400) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 14965768204) (lf 90119)) (node (lf 57727112224777) (lf 15033983072) (lf 8707800042780114944038) (lf 57727112224777)) (node (lf 581699) (lf 8265006119719660945432) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 100067235512366) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370117) (lf 3227973) (lf 7674611221371986198536) (lf 110511187370117)) (node (lf 11142112669538808283150) (lf 116561319788628) (lf 1071961172301299772) (lf 11142112669538808283150)) (node (lf 1663051) (lf 9371729702649489375262) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 139650460008506) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 3309941) (lf 855777391849848844) (lf 3422724115)) (node (lf 135802102669479) (lf 1144008873016803372) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 86869472575518) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577380161132188991568) (lf 8265060179407863906358) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1802394) (lf 878307491057238046) (lf 7231871364596804927524) (lf 1802394)) (node (lf 1423205656064114732) (lf 139647641436272) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 8120901705) (lf 7084333445201925619756) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711701987074490430) (lf 918844282663174216) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1089541) (lf 3244321) (lf 1098994320709419076) (lf 1089541)) (node (lf 15637881001) (lf 107214598438966) (lf 1044928579018129450) (lf 15637881001)) (node (lf 117111747289221) (lf 7822347312344609701912) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 7379535394676855488558) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3457359) (lf 1044909887320457224) (lf 11476787339)) (node (lf 105015105872015) (lf 756688309945958424) (lf 1071986461069115452) (lf 105015105872015)) (node (lf 114912724082885) (lf 7527091324072197799966) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 13422788680) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235077) (lf 3506557) (lf 129749620326412) (lf 117108257235077)) (node (lf 66524816023607) (lf 1179760) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 102265856147496) (lf 1744981) (lf 1744981)) (node (lf 16443654356) (lf 8265006138411358617658) (lf 16443654356) (lf 16443654356))) (node (node (lf 6510092313) (lf 900812289283219496) (lf 8560118002699601379364) (lf 6510092313)) (node (lf 34638576082975) (lf 9371657641756916432920) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810587) (lf 11543642156) (lf 1810587) (lf 1810587)) (node (lf 70927023841345) (lf 109959216758856) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 1044909887320064008) (lf 13221798021)) (node (lf 8633913991695816810658) (lf 107215269593152) (lf 1062947375842558002) (lf 8633913991695816810658)) (node (lf 1646665) (lf 1143997876692549656) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 8265069182209072152622) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593097067773902854) (lf 3490139) (lf 9445669789237164769288) (lf 9961593097067773902854)) (node (lf 95669055717520) (lf 783713206245113886) (lf 9445669822222513602628) (lf 95669055717520)) (node (lf 100949364644900102929465358) (lf 7600923336363444011038) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 14227996756) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253401) (lf 1597584) (lf 6272631653468280750094) (lf 1253401)) (node (lf 864792845495894168) (lf 918839886764146752) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 729171) (lf 8264979106917989695528) (lf 729171) (lf 729171)) (node (lf 70926621122617) (lf 1008908579166224442) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10773348921001831055364) (lf 94568939749420) (lf 9445669804630327558180) (lf 10773348921001831055364)) (node (lf 106115691307167) (lf 8264916047727113371672) (lf 106115691307167) (lf 106115691307167)) (node (lf 15101305037) (lf 837764096744439852) (lf 15101305037) (lf 15101305037)) (node (lf 70926084087873) (lf 1144026463994839116) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7010501413119470108680) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 927853686511222860) (lf 8560172056890246201400) (lf 11611234469)) (node (lf 128106595147913) (lf 774706004842872862) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642341) (lf 109963377180726) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113811198697611) (lf 3342697) (lf 90163980304396) (lf 113811198697611)) (node (lf 8929061901273685835922) (lf 900812294115098664) (lf 8781713156148537688168) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 918821192918990878) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696787118) (lf 7822257256844736544822) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 972878684850667656) (lf 10939990040) (lf 8781695092272004923406) (lf 972878684850667656)) (node (lf 138001528610987) (lf 112159850725452) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 927833889731887144) (lf 1728663) (lf 1728663)) (node (lf 17114816699) (lf 8265069192104676802624) (lf 17114816699) (lf 17114816699))) (node (node (lf 127005875314855) (lf 12215148598) (lf 7010591501604692099110) (lf 127005875314855)) (node (lf 9371810785588483047582) (lf 10201464856) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345474257) (lf 9371864818334892130348) (lf 141302345474257) (lf 141302345474257)) (node (lf 3482023) (lf 116556555026516) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 1062972118612672548) (lf 1138821)) (node (lf 92919941079177) (lf 1597560) (lf 9445795906519405789222) (lf 92919941079177)) (node (lf 1613893) (lf 7600959361861928157208) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 112161863598126) (lf 1892547) (lf 1892547))) (node (node (lf 110512261177481) (lf 3342663) (lf 7674647250169005228040) (lf 110512261177481)) (node (lf 11745452175) (lf 123158389555296) (lf 1062957271447273532) (lf 11745452175)) (node (lf 13758980235) (lf 109961766567966) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 116561118134336) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013756563) (lf 3424633) (lf 1071950177184858124) (lf 12013756563)) (node (lf 100617327796375) (lf 1008901983707070510) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229322191048) (lf 1144001175227400222) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443662515) (lf 954863184882860086) (lf 16443662515) (lf 16443662515))) (node (node (lf 4228112407) (lf 954870333990141982) (lf 8781397866791225835556) (lf 4228112407)) (node (lf 35738356244527) (lf 6346391613663047041048) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564368585) (lf 8264925065921484406828) (lf 14564368585) (lf 14564368585)) (node (lf 141304358887615) (lf 8265069196502723313736) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 1099008059235991635) (lf 4630585349)) (node (lf 32438747504683) (lf 918841538850160698) (lf 8560145027595900534826) (lf 32438747504683)) (node (lf 8412634141899923931268) (lf 8265096191712208519192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 9371783754641110941742) (lf 7852564549) (lf 7852564549))) (node (node (lf 909820593553129611) (lf 3375445) (lf 1152996279987961864) (lf 909820593553129611)) (node (lf 11745468585) (lf 837753103238774808) (lf 1153055653616320572) (lf 11745468585)) (node (lf 130306960662733) (lf 819742001653530654) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824868412175078228012) (lf 123158993305676) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080579607) (lf 3408255) (lf 1062957271447273484) (lf 2080579607)) (node (lf 35737953443865) (lf 837769595913191478) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632900) (lf 113260972589096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 7600959380553625829434) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 107213659013160) (lf 855774093315112996) (lf 303139)) (node (lf 69823216672815) (lf 7379454317788934766616) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 7379517379178834346028) (lf 2056395) (lf 2056395)) (node (lf 70927023743073) (lf 8265069198701746569292) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 6789041405042750504968) (lf 2617319431)) (node (lf 1417261) (lf 918844288233209928) (lf 8707800049377184710706) (lf 1417261)) (node (lf 57729796874309) (lf 7527028273677414498334) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1008901981559586862) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370723245044522893318) (lf 3440993) (lf 9445777875628221857800) (lf 81605370723245044522893318)) (node (lf 1466419) (lf 864777999537930270) (lf 9445777908613570691140) (lf 1466419)) (node (lf 114912858300559) (lf 864777998195752990) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 15033303136) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759285257) (lf 112163273441356) (lf 8707601871202370748430) (lf 31337759285257)) (node (lf 864792845495894168) (lf 105562780958784) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 680007) (lf 7527172394363048755240) (lf 680007) (lf 680007)) (node (lf 113643749955258445950943320) (lf 102262903799866) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8412490009117514285188) (lf 13087653934) (lf 8781713118765142343716) (lf 8412490009117514285188)) (node (lf 105015911309471) (lf 9371720692151699734552) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810637) (lf 7527172396562072010796) (lf 1810637) (lf 1810637)) (node (lf 141304291655872) (lf 1008919574550937678) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 9740205143286557491204) (lf 3277117) (lf 8707601867903835865096) (lf 9740205143286557491204)) (node (lf 129753983303844) (lf 112163273179212) (lf 8560226100085774745656) (lf 129753983303844)) (node (lf 128107668906181) (lf 95668115193886) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 123157516910646) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198828687) (lf 3285391) (lf 1044925280483049484) (lf 113811198828687)) (node (lf 34638441930791) (lf 1008898685172187176) (lf 9445831971600308535400) (lf 34638441930791)) (node (lf 62128917192783) (lf 7822347315643144585246) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084202605) (lf 7379562420672666271798) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1302683) (lf 900809545872900120) (lf 6789167512429386874900) (lf 1302683)) (node (lf 1126004372998078634) (lf 113259362320462) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 954855488301465640) (lf 2023623) (lf 2023623)) (node (lf 70926889558077) (lf 954868681635692608) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8486285992611741450374) (lf 12886237248) (lf 9002839861568947552294) (lf 8486285992611741450374)) (node (lf 4362592317) (lf 7084369463003828371480) (lf 4362592317) (lf 4362592317)) (node (lf 1153045214564942040) (lf 954857686519414828) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211529) (lf 1144037459111051360) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 129756532932668) (lf 1204359)) (node (lf 128104447402121) (lf 17047249022) (lf 828755793951522858) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 900803496679899160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 11677859886) (lf 1925283) (lf 1925283))) (node (node (lf 7379454313395251101828) (lf 3490121) (lf 8560117987306438590472) (lf 7379454313395251101828)) (node (lf 16040452263) (lf 13087244400) (lf 1044949469739221052) (lf 16040452263)) (node (lf 59928551710789) (lf 123155906297886) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 12885917760) (lf 16846282987) (lf 16846282987))) (node (node (lf 1243006692703223812) (lf 3539321) (lf 1044936275599491084) (lf 1243006692703223812)) (node (lf 9076653869361651925158) (lf 12214992950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008921229187940496) (lf 774711502937882664) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 9371954895824997842998) (lf 2007157) (lf 2007157))) (node (node (lf 999886538786652302) (lf 89620801880094) (lf 7010528450110397169700) (lf 999886538786652302)) (node (lf 35738356211743) (lf 7379409281792660979736) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564270233) (lf 100067101294636) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099733975230) (lf 9371873840927309676616) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 1153051261945249900) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 107214866939962) (lf 8707800044979138199594) (lf 90068884532266470469812234)) (node (lf 5302198343) (lf 1008889887468552216) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 8265042160611307880494) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006484530044938) (lf 3490133) (lf 9445588724443871952904) (lf 1207006484530044938)) (node (lf 11745435793) (lf 927825095786348568) (lf 9003056047545201262654) (lf 11745435793)) (node (lf 1062963875027697860) (lf 7379535385880762466334) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307833233580) (lf 139651667968076) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671562903) (lf 3539327) (lf 1062977062656868364) (lf 10671562903)) (node (lf 11511056563710617518104) (lf 100065222721590) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 119311307415701) (lf 11275272232) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783987) (lf 900822188377571386) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351843) (lf 837764099630121004) (lf 1062939679261163556) (lf 1351843)) (node (lf 96114251527134608856891438) (lf 756688308335345688) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1810525) (lf 819749698503360556) (lf 1810525) (lf 1810525)) (node (lf 70926889590881) (lf 9371873843126332932172) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10134560903) (lf 3227955) (lf 6272559592575707807752) (lf 10134560903)) (node (lf 33538124898317) (lf 1008916280780783688) (lf 882806686598266936) (lf 33538124898317)) (node (lf 99135754527527676485877828) (lf 6420241643651337650206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 95665565597742) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 3162467) (lf 9445831918823750402056) (lf 87420906365063)) (node (lf 102816619585683) (lf 86871083188254) (lf 9445831951809099235396) (lf 102816619585683)) (node (lf 131405532717199) (lf 7822320294045380313118) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485231) (lf 983152) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715094462613) (lf 13087408240) (lf 8707691943194918322190) (lf 101715094462613)) (node (lf 34638710399019) (lf 109960827371592) (lf 34638710399019) (lf 34638710399019)) (node (lf 103367511432038938879508502) (lf 900812291967615016) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643749955258445145505848) (lf 7822320312737077985344) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 30239724216359) (lf 954870335063883822) (lf 765703200144965670) (lf 30239724216359)) (node (lf 140200551866527) (lf 100065759117336) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 900814491527741484) (lf 778271) (lf 778271)) (node (lf 3162371) (lf 113258020143182) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083657170948) (lf 3350935) (lf 747672308961034248) (lf 9740205152083657170948)) (node (lf 61026049810471) (lf 954876383787122766) (lf 9445777902016500924472) (lf 61026049810471)) (node (lf 119311039013001) (lf 7379481342685233922078) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751456828358694338600) (lf 139650191573046) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600842271574581174406) (lf 3441009) (lf 765703198936973324) (lf 7600842271574581174406)) (node (lf 93696104730989123407757334) (lf 11543904300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62128917192777) (lf 8265096195010743402526) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202577) (lf 8265006136212335362102) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10671579283) (lf 107212585173016) (lf 1044916484390223892) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 116557897236564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 1008898683830009896) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 1008911877701107776) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31338833174565) (lf 13422362691) (lf 1044926379994873894) (lf 31338833174565)) (node (lf 8657575997) (lf 819738703387082776) (lf 8657575997) (lf 8657575997)) (node (lf 876645) (lf 1008900882853265452) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 8322482288) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3408159) (lf 140746079068220) (lf 1335435)) (node (lf 101716168319113) (lf 918841538581725238) (lf 9445561721537805353002) (lf 101716168319113)) (node (lf 112713432342661) (lf 918817894384107544) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 6863008546213539004462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3490125) (lf 9445561702846107680776) (lf 1138699)) (node (lf 96218744414351) (lf 139648916504696) (lf 1062977062656868412) (lf 96218744414351)) (node (lf 59928820162573) (lf 139648580960286) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 116561655005256) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876947) (lf 3391869) (lf 104457765879820) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 13691387980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 8264925063722461151272) (lf 1745107) (lf 1745107)) (node (lf 13724936101522781798484) (lf 1144014369366966326) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8191210140077751713934) (lf 11275624488) (lf 8781415881189735350308) (lf 8191210140077751713934)) (node (lf 69823350956063) (lf 8264852997332330070040) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827037) (lf 112161729380396) (lf 1827037) (lf 1827037)) (node (lf 2105473) (lf 9371900862525073948744) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 828737101985054728) (lf 11074084997)) (node (lf 129205167038635) (lf 954870336271843392) (lf 9445795908718429044778) (lf 129205167038635)) (node (lf 13490512007) (lf 83571206127640) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 7600977388355065577518) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794827) (lf 3490135) (lf 8560226073697495678984) (lf 43432789794827)) (node (lf 12953428113) (lf 83572548403224) (lf 9445804926912800079934) (lf 12953428113)) (node (lf 1695823) (lf 837756400431480862) (lf 1695823) (lf 1695823)) (node (lf 130307430383788) (lf 13825409102) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12282159251) (lf 92368640958504) (lf 1099008059235991564) (lf 12282159251)) (node (lf 106115288719529) (lf 1008908580776837178) (lf 106115288719529) (lf 106115288719529)) (node (lf 9003002018649834406084) (lf 8264961092519480180776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 954865383100809274) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 918841537910636588) (lf 8707718976887310499876) (lf 1351717)) (node (lf 140200686117051) (lf 7084324427007554584600) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 7527109346167288709164) (lf 6241820749) (lf 6241820749)) (node (lf 70926889394241) (lf 9371954907919625748556) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 6125057697579801018376) (lf 11208351879)) (node (lf 59927477723173) (lf 109964249989192) (lf 1153022668267028536) (lf 59927477723173)) (node (lf 128106595147973) (lf 7379472335485979164702) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1144009971320422446) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 3211625) (lf 1062927584632881164) (lf 113810124972175)) (node (lf 837769598262853778) (lf 783718703803252776) (lf 9445777915210640457808) (lf 837769598262853778)) (node (lf 8781650092566125265038) (lf 9371846796239801221150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 17046683768) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 828746454143238280) (lf 139651064135806) (lf 1062927584633257998) (lf 828746454143238280)) (node (lf 105015911276715) (lf 927853683088670796) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023641) (lf 918826690477129768) (lf 2023641) (lf 2023641)) (node (lf 8389615675) (lf 8265060184905422045248) (lf 8389615675) (lf 8389615675))) (node (node (lf 88859811084653856798556166) (lf 107214061633582) (lf 8781415882289246978086) (lf 88859811084653856798556166)) (node (lf 140200551768223) (lf 112160387203096) (lf 140200551768223) (lf 140200551768223)) (node (lf 1826975) (lf 8265060173910305767468) (lf 1826975) (lf 1826975)) (node (lf 3252619) (lf 9371954912317672259668) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325703) (lf 3506497) (lf 9445480638052814864392) (lf 92919001325703)) (node (lf 34637770711055) (lf 113262784905294) (lf 9445831945212029468728) (lf 34637770711055)) (node (lf 8560226109437932765320) (lf 8264925058224903012382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 123157785346106) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940559) (lf 3178869) (lf 1062940778772611084) (lf 14026940559)) (node (lf 135802102669491) (lf 927836090902626348) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858316945) (lf 1008893185466564638) (lf 114912858316945) (lf 114912858316945)) (node (lf 111225898279995991999184976) (lf 7600959378354602573878) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12550627467) (lf 1144021517937393688) (lf 9445795896623801139220) (lf 12550627467)) (node (lf 68723839311917) (lf 123154967003232) (lf 68723839311917) (lf 68723839311917)) (node (lf 5973385241) (lf 1144006672785473576) (lf 5973385241) (lf 5973385241)) (node (lf 70927023726655) (lf 105561438683200) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 57728185999399) (lf 13826023502) (lf 8560145025396877279270) (lf 57728185999399)) (node (lf 17248559295) (lf 7822257240352062128152) (lf 17248559295) (lf 17248559295)) (node (lf 106994141370981130044981282) (lf 1144008871808729132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 122604673794056) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 129757338238988) (lf 155655)) (node (lf 57728185999369) (lf 1335408) (lf 8707908129171172032550) (lf 57728185999369)) (node (lf 1614019) (lf 864774699392434200) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 102266258800686) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111941) (lf 3260741) (lf 8560054936911655288840) (lf 110512261111941)) (node (lf 11142328850567594852366) (lf 1144030866671910996) (lf 1153025966801928252) (lf 11142328850567594852366)) (node (lf 5302231115) (lf 100066161770526) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 109964048269376) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 3252619) (lf 936842186350477324) (lf 10403094675)) (node (lf 105015642841255) (lf 11678122030) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912724066449) (lf 86869741010974) (lf 114912724066449) (lf 114912724066449)) (node (lf 1990771) (lf 927841586313281590) (lf 1990771) (lf 1990771))) (node (node (lf 14765211796) (lf 900809546275553310) (lf 7674593222366639472676) (lf 14765211796)) (node (lf 1423205656265465900) (lf 9664692344) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 5973286937) (lf 7379481350381815316524) (lf 5973286937) (lf 5973286937)) (node (lf 141304358985975) (lf 918844283200045128) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 872488965) (lf 3277089) (lf 1062977069569114216) (lf 872488965)) (node (lf 15637749897) (lf 1144021519950659638) (lf 1062942977796046890) (lf 15637749897)) (node (lf 125907840311429) (lf 8265069170114444247064) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 7600896323561772761134) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3490127) (lf 1062924286098374664) (lf 13624270987)) (node (lf 131404458746023) (lf 783709907710230552) (lf 1099008059235991612) (lf 131404458746023)) (node (lf 130305886871749) (lf 7822239229252087496734) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 139651399532616) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295408773) (lf 3539325) (lf 130849266171916) (lf 14295408773)) (node (lf 31339772715033) (lf 1179768) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327403610133) (lf 105564391079976) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706416615636) (lf 864793390553235514) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 158333969612824) (lf 900827139132686376) (lf 8707691955289546227748) (lf 158333969612824)) (node (lf 69823216705583) (lf 92369177608216) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826971) (lf 11543707692) (lf 1826971) (lf 1826971)) (node (lf 70927023808625) (lf 109959485194312) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 882795696851320965) (lf 3309867) (lf 1062924286097981448) (lf 882795696851320965)) (node (lf 8633859947400709554314) (lf 107215269625920) (lf 1153019369732145202) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 6420223629252828135454) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 927837188266770478) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961593105863866925062) (lf 3318163) (lf 8707908112678497615880) (lf 9961593105863866925062)) (node (lf 105564794618000) (lf 10604380190) (lf 8707908145663846449220) (lf 105564794618000)) (node (lf 100949364644900102929432590) (lf 7822284265248361283614) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574767) (lf 14228062292) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1677910025) (lf 107214598701110) (lf 6789140487533087719438) (lf 1677910025)) (node (lf 105565532897448) (lf 1008911879311720512) (lf 105565532897448) (lf 105565532897448)) (node (lf 778329) (lf 837761897184313384) (lf 778329) (lf 778329)) (node (lf 66528306077753) (lf 1008908579434659898) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773348923200854310916) (lf 107213927448620) (lf 8707908128071660404772) (lf 10773348923200854310916)) (node (lf 140200686117039) (lf 774702706307989528) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843421) (lf 837764097012875308) (lf 1843421) (lf 1843421)) (node (lf 141304358772929) (lf 1144026463994871884) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122313) (lf 3522875) (lf 7231862342004387381256) (lf 1122313)) (node (lf 15906218155) (lf 954875282128011340) (lf 8707746009480191049784) (lf 15906218155)) (node (lf 119311039013061) (lf 774706005379743774) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129454227529) (lf 112162400469046) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96217938911367) (lf 3178861) (lf 855774093314916364) (lf 96217938911367)) (node (lf 1499191) (lf 918826692624613416) (lf 9003074085033454960744) (lf 1499191)) (node (lf 62127843434573) (lf 918821193455861790) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144045712428351662) (lf 8264979114614571089974) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 972878684850651272) (lf 13087473688) (lf 9003056021156922195982) (lf 972878684850651272)) (node (lf 102816351084699) (lf 1144026465202847820) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 9371873823335123632168) (lf 1827015) (lf 1827015)) (node (lf 16846315707) (lf 927847084408291392) (lf 16846315707) (lf 16846315707))) (node (node (lf 100617059360903) (lf 13087719478) (lf 7674674288259443916838) (lf 100617059360903)) (node (lf 9371806279240076607646) (lf 10201530392) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 141302345441489) (lf 927836088755142700) (lf 141302345441489) (lf 141302345441489)) (node (lf 3514795) (lf 1144030862041382996) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1044936275599712312) (lf 1204357)) (node (lf 12416524455) (lf 1335420) (lf 9445831935316424818726) (lf 12416524455)) (node (lf 46734412161093) (lf 7822320290746845429784) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 113261375242286) (lf 1892515) (lf 1892515))) (node (node (lf 110512261243017) (lf 3408201) (lf 828737102253850632) (lf 110512261243017)) (node (lf 16040452267) (lf 1144037461594194016) (lf 1071964470836232252) (lf 16040452267)) (node (lf 13893197963) (lf 112160789856286) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 123158187999296) (lf 16846266603) (lf 16846266603))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 1153014971685486604) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 95667176210478) (lf 135801968418983) (lf 135801968418983)) (node (lf 941365585509941392) (lf 1144001175227432990) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577880243) (lf 1008906379606097974) (lf 16577880243) (lf 16577880243))) (node (node (lf 4228112399) (lf 1008913529518686238) (lf 9445480653445977653284) (lf 4228112399)) (node (lf 35738356244511) (lf 86871619387416) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 783720900679024684) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889919) (lf 927851481917931592) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1099008065611399276) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 954870335869190202) (lf 8707718980185845383210) (lf 90067113590792198824411146)) (node (lf 8412670170696942895236) (lf 954846691403137048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 8265006131814288850990) (lf 7852564517) (lf 7852564517))) (node (node (lf 1206988890263601156) (lf 3391829) (lf 7674701293364533772296) (lf 1206988890263601156)) (node (lf 12953444525) (lf 864774701003046936) (lf 8707746012778725933118) (lf 12953444525)) (node (lf 130306960629957) (lf 819742001921966110) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 13691125836) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691192343) (lf 3441023) (lf 1153029265336860684) (lf 3691192343)) (node (lf 66524816023593) (lf 918834389206007862) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762089264516544363790356) (lf 116559507521576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523817079) (lf 7822320309438543102010) (lf 8523817079) (lf 8523817079))) (node (node (lf 319523) (lf 783720904101576748) (lf 882795691481989156) (lf 319523)) (node (lf 69823216672799) (lf 7600815246673852039192) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 7527091331768779194412) (lf 1663131) (lf 1663131)) (node (lf 70927023743041) (lf 927853680941187148) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 639585917903945736) (lf 2617368583)) (node (lf 33538124898341) (lf 927851485340483656) (lf 8707908135768241799218) (lf 33538124898341)) (node (lf 44535120437257) (lf 756691606333358110) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1008901982096457774) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365067) (lf 3473761) (lf 8781713103371979554824) (lf 87420906365067)) (node (lf 11289668611578869858322) (lf 900806796556959774) (lf 8781713136357328388164) (lf 11289668611578869858322)) (node (lf 131405666967751) (lf 9371810767442782191646) (lf 131405666967751) (lf 131405666967751)) (node (lf 110620845065368920025317422) (lf 15033368672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3825410057) (lf 113262785069134) (lf 747675607495917582) (lf 3825410057)) (node (lf 105565532782744) (lf 918844284810657864) (lf 105565532782744) (lf 105565532782744)) (node (lf 974931) (lf 7600959370658021179432) (lf 974931) (lf 974931)) (node (lf 113643749955258445950943288) (lf 1144016568390123578) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1026913085091496068) (lf 878307492130979886) (lf 9003074047650059616292) (lf 1026913085091496068)) (node (lf 140200551866551) (lf 95667712540696) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 7600959372857044434988) (lf 794719) (lf 794719)) (node (lf 141304291655872) (lf 9371954909019137376334) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 9740205152082650513412) (lf 3162431) (lf 9445471630853560107016) (lf 9740205152082650513412)) (node (lf 1433647) (lf 112163273244748) (lf 8707908139066776682552) (lf 1433647)) (node (lf 119310502109321) (lf 6715398556030482104350) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 12214730806) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6420178585566483398790) (lf 3342703) (lf 1062939679260966924) (lf 6420178585566483398790)) (node (lf 34638307680295) (lf 92368641327144) (lf 9003083094431732973676) (lf 34638307680295)) (node (lf 53331750395977) (lf 927828392173748254) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 7527136373262611120182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269907) (lf 900827138058944536) (lf 828743699323617300) (lf 1269907)) (node (lf 1126004372998078618) (lf 113259362353230) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630359) (lf 9371900844932887904296) (lf 1630359) (lf 1630359)) (node (lf 70926889492541) (lf 954868682172563520) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8486322021408760414342) (lf 13087801408) (lf 9445561719338782097446) (lf 8486322021408760414342)) (node (lf 4362592313) (lf 7379517368183718068248) (lf 4362592313) (lf 4362592313)) (node (lf 1153045214564942032) (lf 954857687056285740) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227913) (lf 123153624793184) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 129757338239036) (lf 1335431)) (node (lf 12416524453) (lf 878304194132918326) (lf 7231952432688632627242) (lf 12416524453)) (node (lf 97926681115943859833552900) (lf 9371846792941266337816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 11677925422) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793297612932) (lf 3375437) (lf 8707691939896383438856) (lf 7379454317793297612932)) (node (lf 12819226767) (lf 139651063988336) (lf 1062963868517138492) (lf 12819226767)) (node (lf 42336231399437) (lf 10604118046) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 139650862661696) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981044251920580612) (lf 3187075) (lf 1062950674377408524) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 12483428410) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696403) (lf 95668786282536) (lf 696403) (lf 696403)) (node (lf 66528306159701) (lf 100063880544310) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 999903581552459926) (lf 107212987924510) (lf 7674611236765148987428) (lf 999903581552459926)) (node (lf 69823350956087) (lf 7526983234382605828120) (lf 69823350956087) (lf 69823350956087)) (node (lf 778333) (lf 102266124582956) (lf 778333) (lf 778333)) (node (lf 9445881521099197104318) (lf 8265096218100487585864) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 1153055659991761012) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 107214866972730) (lf 8707908131370195288106) (lf 90068884532267569981440010)) (node (lf 98531217785703672605851654) (lf 1008889887736987672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 900815590502498350) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270128132100) (lf 3539285) (lf 7674728314962298044424) (lf 9887797121270128132100)) (node (lf 12953444497) (lf 1008889889079164952) (lf 9445777905315035807806) (lf 12953444497)) (node (lf 1062970472298815690) (lf 7527109338470707314718) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1067481769849749676) (lf 116562057658446) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893319) (lf 107212585435160) (lf 1099005860212703244) (lf 10268893319)) (node (lf 11511308769138242404392) (lf 100065222787126) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 134704738771093) (lf 11275305000) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880247) (lf 9371846811632964010042) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368227) (lf 878307491996762156) (lf 1071946878650122276) (lf 1368227)) (node (lf 106115691405495) (lf 6420241640352802766872) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 9371765739143089799212) (lf 6510321749) (lf 6510321749)) (node (lf 70926889590849) (lf 1008918474234003532) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 666607515668217864) (lf 11208302727)) (node (lf 59927477723179) (lf 109962102440008) (lf 1044936275599523896) (lf 59927477723179)) (node (lf 99135164195684672269221896) (lf 94568603549726) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 95665834033198) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 3195235) (lf 738668406630367244) (lf 96216999387271)) (node (lf 133603213631667) (lf 86871083253790) (lf 8707908152260916215888) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 900806794409476126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 1015920) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 101715094446217) (lf 13087408248) (lf 9002839848374808018958) (lf 101715094446217)) (node (lf 33539064487979) (lf 109960827437128) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777875) (lf 900812292772921384) (lf 1777875) (lf 1777875)) (node (lf 113643749955257345633878072) (lf 8265042170506912530496) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 30239724199943) (lf 1008901984982138926) (lf 7010528451209908797478) (lf 30239724199943)) (node (lf 105015642808479) (lf 102264782405656) (lf 105015642808479) (lf 105015642808479)) (node (lf 1843423) (lf 900814491796176940) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 1144027563506466894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 84122371432583) (lf 3375425) (lf 7674593206973476683784) (lf 84122371432583)) (node (lf 34637770743823) (lf 113260637323342) (lf 9003074058645175894072) (lf 34637770743823)) (node (lf 128107132035209) (lf 7527055295275178770462) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 105565599039546) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7600842271574514024582) (lf 3457393) (lf 828753594659684364) (lf 7600842271574514024582)) (node (lf 105015777091763) (lf 837764098355052588) (lf 105015777091763) (lf 105015777091763)) (node (lf 12396716465226540220488) (lf 954849989938020382) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 70926084186217) (lf 864791192066850870) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671579275) (lf 107212585238552) (lf 1062930883168141332) (lf 10671579275)) (node (lf 35738222026797) (lf 1144030863249358932) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510288981) (lf 9371954888128416448552) (lf 6510288981) (lf 6510288981)) (node (lf 114852675792889672121417788) (lf 1008911877969543232) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 22542605918217) (lf 13423370312) (lf 1062940778772791334) (lf 22542605918217)) (node (lf 8657575993) (lf 9371765728147973521432) (lf 8657575993) (lf 8657575993)) (node (lf 942181) (lf 9371954890327439704108) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 139646433427568) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597579) (lf 3440927) (lf 140752454680636) (lf 1597579)) (node (lf 128105521160357) (lf 954870335600754742) (lf 855777391849996330) (lf 128105521160357)) (node (lf 125908377215173) (lf 918817894920978456) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 7084369475098456277038) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3359055) (lf 855758700152324104) (lf 1006739467)) (node (lf 131403384971431) (lf 139651063988344) (lf 1071984262045827132) (lf 131403384971431)) (node (lf 59928551661581) (lf 6863008537417445982238) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 123158724870216) (lf 1941613) (lf 1941613))) (node (node (lf 14295408787) (lf 3416479) (lf 107756703416332) (lf 14295408787)) (node (lf 1515577) (lf 13825605710) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 783718701655769128) (lf 1728707) (lf 1728707)) (node (lf 13724936103172250566740) (lf 7379562422871689527354) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 4362330137) (lf 11274838056) (lf 9445498667844487168036) (lf 4362330137)) (node (lf 34638576148527) (lf 711652311524687896) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810643) (lf 113261241024556) (lf 1810643) (lf 1810643)) (node (lf 70927023841401) (lf 1008916275210747976) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 74770817318920) (lf 13221568645)) (node (lf 102816082649227) (lf 1008911880586788928) (lf 9445831937515448074282) (lf 102816082649227)) (node (lf 15503843527) (lf 1143997876692451352) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 8265060175009817395246) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794823) (lf 3359067) (lf 8707800026287440527368) (lf 43432789794823)) (node (lf 12953395345) (lf 1143997877900525592) (lf 9445831948510564352062) (lf 12953395345)) (node (lf 61028331806735) (lf 9371783745845017919518) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 13825441870) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 107213659177000) (lf 1153051255569743884) (lf 10671546503)) (node (lf 106115288719513) (lf 102264245977146) (lf 106115288719513) (lf 106115288719513)) (node (lf 8117540287063797563540) (lf 819747499211669544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050111280365750) (lf 954865383906115642) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10773096719422698307588) (lf 954870334929666092) (lf 9445588739837034741796) (lf 10773096719422698307588)) (node (lf 106115691372719) (lf 7379472332187444281368) (lf 106115691372719) (lf 106115691372719)) (node (lf 8389369941) (lf 7600896322462261133356) (lf 8389369941) (lf 8389369941)) (node (lf 70926621089889) (lf 112158240014412) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13355835527) (lf 3277113) (lf 6272631650169745866760) (lf 13355835527)) (node (lf 59926403915789) (lf 109964250021960) (lf 8560145035292481929272) (lf 59926403915789)) (node (lf 110514274869385) (lf 7527046288075924013086) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1144009971320455214) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198713999) (lf 3228009) (lf 747687700647411724) (lf 113811198713999)) (node (lf 1089973376620322978) (lf 11275468840) (lf 9003074071839315427408) (lf 1089973376620322978)) (node (lf 8781650092016033906830) (lf 7600977379558972555294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 17046683772) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 972861642219094152) (lf 878288798956634136) (lf 1071934784022216718) (lf 972861642219094152)) (node (lf 105015911276699) (lf 1008918476381487180) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777815) (lf 918826691282436136) (lf 1777815) (lf 1777815)) (node (lf 8523833403) (lf 918839884616663104) (lf 8523833403) (lf 8523833403))) (node (node (lf 88859811120682653817520134) (lf 95668451377198) (lf 9445498668943998795814) (lf 88859811120682653817520134)) (node (lf 7084410014100092207262) (lf 113259898847256) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843297) (lf 918828889500385324) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 116556286525524) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370119) (lf 3547567) (lf 6789167505832317108232) (lf 110511187370119)) (node (lf 61027123585063) (lf 1008922877850550356) (lf 882809985133166652) (lf 61027123585063)) (node (lf 8560262138234951729288) (lf 783713204097630238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 12483166266) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940553) (lf 3195253) (lf 1153012772662198284) (lf 14026940553)) (node (lf 105015777091751) (lf 94567664582700) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 1008893186003435550) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577380161132323242088) (lf 8265042165009354391606) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1261716) (lf 878297595452440606) (lf 6272640672762163413028) (lf 1261716)) (node (lf 1423172670715281452) (lf 1144037460319125600) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510288969) (lf 92367299215400) (lf 6510288969) (lf 6510288969)) (node (lf 115457138711704186634747998) (lf 105561438748736) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 57727112241161) (lf 14228414548) (lf 9002866883166711824422) (lf 57727112241161)) (node (lf 17248559289) (lf 8264979098121896673304) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 94566322470956) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 950373879711924232) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p38787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f49bb871f022e20d43eb888111b6105c338886189261a8435c90be822f424c0fe864d035e076c241826f000e416484982c307d20cdc97c8861022e1f8c408537783fa19340d788fd11fe1f5c3ed883510ba076c19b826f07d20b0a9bac10d26bb06d431c81ca9203245c4204887a14618b42019093218a4d3c3b687450e3e240448187dd0fbe21ac4438387082e098412a8493217e4d74842536ba5f20ce26e5c10d036a01046e590bf0c7e07426e5d0430d3e01040868d13036a074431c86450c8642dc25a849f2186424c85e87471d6123560f6880d8026091a25dc55f063512d625d85a1096904360da824d04d6099485f90a32086421434480a11b96235485b84070c8a073c0f98209042e086c15c9077212642f4326810d20b24dac9ba842f0a7220329bac621080e149429d90c30ee21d1c38f88ff12021f6c3ee88dd11d219d43568445092610b2406c407101a10c29b5c1b102060424846835705d608d4422890710aa0b3a406c0230b9a123425b4539802a10f409485950901043685e8621080e1a2482190a3049a0444017880d26d642340868493085a10c42c68539090210f49b9d325030d043638680a10d1206c405b87f70ffa1f5c3f1884111d608d4356835106f20b8c3948e89021a17240c3536ba1861dc482c802f01421a241268fff26d61ab49b8c0b726df23ac9b6c8c70ff94dae2038493085a10c49b4c58d26bf172c2a0480d805e101c05081b106ae041411a88410fae1fdc40680b70232124c2928430a6b71fec442c90711092356821803304d642fc24f86290806428c13290851b96028434481b1049a06d446a81cf0c06190c86187710d5a239c47487d70fba21044428235082e0d441ab852b211a4d7c82c48d5a08600cc13590bf093e099484280a1049a06d4104821b20ee42f432688d50fae4d6a46ad0bf208618a420180a10d1206c4851884111aa08d42fe835106ae1c1c84682e326cf0424086817e9b97028434481b1049a06d40078025008a010485b9059080618a424f80b70fee1fec3eb87dd1082221411a841706a20d5c295908d218636be38682e29a27085c0da89b9216e344c0e58709808241648218025001e003420181b50c02180c30f86390c7e190c85e90bf2186127c2958417110222143eb87dd106a23543fd8709210a36260508259016d1c26123826f051e0a3414490c120a241dc343864b009e06bc2fe81e10e120b9c170908c9a27085c4ddc1b5039126e60da80450c8a0732120cd89137609d4140908520a20904052824284831a648608693217e1a7434d86851ffe40041208d8926ce41dc13f90af06ba0d8c84685b31372372c6d749b993720bac0ea90931a26085c1129069217a18ac37586ab038223a46eec9071059372e1db83cd1b96317c0d185c71bb94d9e34c869d048236249b390c10d2642fc30489bb00ba07b410990bd0dd6377a9b3d0c12002414426d82831bb642bc36680c11bca0f5462f53658c5600d40e353638d3a02ac12453618e1a0b8c00781d0a6bf0424171535d8d261aea9adc7f7016d4d6682890c1014a1a6412346bd8b86162c2f546b98d72180435e481b8362013c13981dc81eb24ac40d40f381e6004c07a5355a6b24d5427884e316d54d669aa8b5509ce2d425d4c32f064a0cc45d4534fa14643141f99092a5d74d3c9755357837605bc0b982e2a69f4d3c97386ed25d94bae9a792eaa5af13c433492d6a6ab2d745b084eb169d4d4e026864d03b9345668a866d1ba94d466bd8d790e3235aa9a7d34f0dee1bac979534fa5de1bc4978534d8cf2086c319826ca697134c07e80f2a69315642ab8171268f02ac2d94c4b8e1a18d43904893814a1a4c12547e7921a243c43d46838d06312c66c866b19ad1f9648889130fca1f9c449881708b2154c0a8534592224d0e47c8892a683175c2c8850b0bd542ee6468c990cd2325a841c0d52671314662882752182113485d4c51a10a113484146838d0631443348c4e8d0719b43378d048d031a0c2ff8680a67f175c28e858b0ae54cf60948180a677175c27d848909b14ce60b68194a62b176498a5337853e4cca99ac46d08ba15ca999c6990dc54cc61ae82e50c22092a3b4c69b048d1d9e3b487670c394c26984819d265f05dc01144838c9a077a23ec4830ab611f2996c4070a761904218532b836a4ca632281d0a64f1a5c34a85b2a64b05bc0b88022a64716540b2532191964c7e48f88aea63b247c465531b836a06dc114478f8bb615cc3c785b2914f1f9c45353178b22175c27f9313262e16843c685e8a633176421c848909f2136298bc5d709fe4c5621c84dca62710e42eb84ff09b14c463b28796a61f175c28285c50bd14c363b2871105c51b9e34c824a8dcb1b9c30486e491531cec1f141678486091c0b9869b0d3a16ca0aec1670abe05721b6c883123222a21b5c36d0b620daa985c64b0d161b3a984c13b02ea0672983c6350cf14c160bc8196a607100c27a84f308254c065068a0b0c394bfe2c4832b0ea1332e37986ef25392e865a58b7b03462b5a2cbc59719963dd40d08c068b2f2e8467f819f1869151e28b85470b2e14c297ec16d032d4bee5f38e93064639c25d0c1a503462e8297cd0590296424a97bc04103a14bd60d8827906aa08c2874c10905c1419e0d681c2a083419c018802b2081419e874802720cd) (ReplayFast.packedGroup 6 0x19340fc8917106a2ef29f4c10d20d200d40d6862f038e20a4416882f122e241c47688350ff6203c08c85250a5642dc9f386010c6e42f432681f9177b2ef40ed827121094f9e0869069035a3ffc8008431085e124c99a90bd03f2120c00280b720854f969f181bb021a41a40d682df05ba1c340818109218641643178035038e20bc476880f022a05141a453e3a1464f86086906904b6410a9efc28d21824144327804f03c14f761388355046208bc2fc800503c12ef60dd810d20d206b45de824b00360294172905105ce013c0ef4bbd821a41a40d6826f051a2ef29edc3fb052e0b222fbc6eb0bed4f6621e8022a7af1c1c3088603021a41a40d6862f006a071c41788ed120620b448387fb0e361dc485f86b30d6a124c1339043210a4f5605080b6a7a71db486253d1880614ac20a53cf920e20b40e353c5821a41a40d693c4a79b06ec00a82e0a7971b8c0c584bd01994f260dd86090c2207c400a82e4a78f430485792f58d164bd29e2c85503854f0e0869069035a4ede0df908d821a41a442ac03120851f760d6862f038117de34386a888db210441a8231045e17e400281dc88bb20b448382d190d60dfa085c0a1021a41a485781ad021608bc1aa90a2821720a40869069006242bc0d68fff200221143ee8855276e41dc0e381bf0bee187c313863103e607d485e90b721261a0433d90a308ba11b4305860f0ca60d542b9810b211a0bbc168410b85f6042c17053c18c6e0d1c1a782fb05fa056c9dfd3350ae6195433f53bd8c6a1f5a9ddc58d0ae51f7e08690690c3e18bc3ef53b98cae04349dc9068a76f4edc85e8657105204348348031277306b40e381bf0c3e07cc33d53b79052043483493b580624ece0d68627038d4ec603181eea65b010c99653af8e1a43a246fc90711bd4eb634686b482f705f40bd8022a75706c441a884103ba001411947db906e1f6c42193a88ff324643fc53a9a74a08ca9d3c7711c314e960509042a74724ac48453a1908a20e440d539f8d1643029ced2f906691f563ea8008a737363c0f18db0a7331f6c3fc80aea72f0d441bf49f9a08642fc20390b7096a127c4fc53958ca24dea3ecc7d900114e4e31f86b4a72304541bf814507d20d229c7d0bf0ee20e129c6c26f035e0bb40ed81d90c9e013c86082a320a14e2e34d85b2a713100c316852b082d4bde0da92f6a70f12bc25385b290a7245c429481986aa0dfa3f4c7e910314e062499380839f06d431c81cea70b06d40e753838cae19ea9c0c5250a5610c485b537f80be15ca9bec40708614dee3c686e0a6f3194433e5377a16e12d424f8e0ca6eb01740f6536b83d207ac009860904954d8632b90bca6b3190c0e5c1b503954ca60848dae9b97245c41a4d13836a011432281ce98a3194433d4bbd83ba013c8284905892602da41cc7dd1071209e476882691ff1a3c34885b291ab410c85f8407216e12d424f89d29023006c11d82e283a306d4321870d03a2003c17047dfa1861f5e38687228e1320dc08bc9191085043608b82090219090610481b5051209040e685ff0c022352120c00b001a07b4304824683930a24122410d821a26e485b81b503961c240e44117822e428a08dc2711022421208bc11b215e045c8618643021a06d4120835106a64d848464241836a043483b811b215e1f7c84288111a26424c1f582ed022e430c32181af208623fc120828f051a4304828864f009e078441a87d710d20dfc13090bf0d261ad247fc10d022e430c32188e1836a00340e84241836a190c123869304812046137827f04fa4d623efc10d1a26424c08d90af07d641dc0d7827106aa410c050825506fe08bc48088688237043408d90bf21461f7c8428257102201148218887a16e12d424f8d9c9023045c8618643021a1f8e0da81d08fbf045c861811b2146190c83b810d036a0a2c120c1d1217e06d40068045048e410c85b84b50d32127c13082412181046e08d90a28e3f4be408a411b8236045c8618643021a06d47ff90010e3e4214349828b048a091c1b18365015616cc2e686ba8e3f0954821411b9b96043468992f902ba2ee208bd077035e372c82c810d1a26424c0da811705da42bc851811b217a086c31c89b9039a42dc012852b2086221c1fe82c304de0a2c14c908521821a2c12a80a1015e08cc311c9010fed046e0868d1321260bb485790a31b96046c3b8876d217e431431f83fd0d6a1a4c842909320864be40ae825507e22ef208dc10d1a26424c3a386231b9641640fe864d0fbe19d422288e10e3e24143f18811023523f620380450c8a10b208dc10d1a26372c82c9043005e4be408d48e18a4a14ac85b8861880e0114322842e8fbf043468990930e8e188c6e59059036a23743ed88ff0e3e14ac47e4117a0ee372c82c810d1a26424c08b81f3043642f431187470c9a2184292852b216e101c0228645085e111433a88e10fbe217c6284861a0ee04340da886111fb42dc022932890c3372c82c8037081a100c08b821b217a19340868d1321261d1c31181f3035e21843eb883503b6314442e885f0fb61f7c44188ff11c2105438f88fd0ce131469b5909291fb043468990930e8e23f485f86a31b4d23f631f86b50d1a1a4c62848618806188c44088db11fa105c33888610e3d045e6e59059021a344c84989b9216e100c31680370a564dd485e87470c9a)) (q (ReplayFast.packedGroup 6 0x2c43780ef0766063c82845398252120e2e58184886342bc0869069035a2224085c9170216410a1b4d3e320020e1417b811905f6011c98283ff218a0cfc1f490a305f241dc85782e706a206ec08d8369210a10c429c8843123221c41d983b5031e1df4828829b218110c65db8c55034236342e385ee86d306ec1c282f920ee0bdc857811b27c6400408c82fb008e4c141ff90c505fa0da43ca8483031e414414682d71b261a64218448398aa31ac14784318efa430216bc0a5277d0b069f1804707d2428c1c282f920ee0bdc85782e702320d440869069035a416401a837f10d621a44838917105a22249b281c7210a42fc30f836706d2099c3499390808f0e1417c907705ee42bc08c82d505ae0bf417d82e703760b049f18887210a0434851835120d206b42188829105a245c483883510d6011c86184830236360414793de8907099c9c74047821a41a40d68fff2002120c85e81f90c9a076c0ef811b0092099c11d89f90046011c3208722886304348349059006a06b47ff90010861221e086906920b200d485181ad1ffe40041278889122e20a4218c1c727d618bc85e848321850b06851838505f241dc17b90af05ce043483481ad058210c41268267210a410c1388889122e042a218c2c12146046408690691ffe400421890b7110e421412790011ffe04641608431216e221c842838505f241dc17b90af21460b9c0869069035a222448b8829211a4fac85e82252781221e31e836706d21a4c9b34431a1460e1417c907705ee42bc173810d20d206b431880390862421412788871052245c444c83510824f72443c10d27d241a229cc10d20d2093c0d692f5045e4304051829b20a110c60dd838505f241dc17b82e727c642bc08d8d81021a41a401c8631035a0a3c14690c120a2193c02781e1106a245c41481c303e6040416542c1a1460e1417c907705ee42bc08c82d505fa0bec17381bb021a41a40d690bf04ba4fdc414882d122e241c41a88410ff64f7482190850862221c08d810d20d2410c01890a3217e09741738407008614e49f38129047e02941a08101058114e6851810d20d242fc12e853b27ea430a218c10d20d206ec08c838505f60bdc16a82f920ee42fc9fb8829122e20d48218031035a0b9c851825d108242bc9ee90851062231c444862b05fa3ffc800823b11aa09f482884310a4a2ef485b8407008614d49bf80228863043483481ad070a0b9c851825d27ee20a448b884105f241dc17b90af106a4f748428119047606ec16a9043105a241c3fd93770926127c85b8407008610c421580230c6e14e29bbc10d20d200c405c48d5821a41a40d6838505ce428c85f825d27ee20a448b884105f241dc17b90af106a4f748428119047208ec0dd82fb05aa410c0188831118e222441689070ff60bf446a93a726ee4f9e0869069035a010c011804927ce078431b864d21794e9e0869069006242fc31590a30a4a2ef485b853b274e430a9fbd0a3021a41a412e862b035a1f7a5dec403093e105a241c63509050e160869069070a42fc5de93c584ba428a5ded0a3021a41a48218031070a42fc5de93ef218618bc08c8351035a1dc49e253f58ee236a29e7c90110510e1608c93cf02e60e129f7c1bb0e1a0b829e7cbbd270f06ec38882e0870b06ec08690691ffe40041c28493270e42dc821863100724fbc9f893cea7e7231c44453f1821a41a412d90a2a79f043483481ad016e4f3c3fd53ef813a028404f908520a2099c34993bf851a091a1c2c11906a2043483481ad277e093413390a306e24214821803101424fbc9cf82350d0a1a2c86093f1217a4fac416890710d60e149e9c6b30bfe18ec37090c30f1a4f4a9f8c6330d654fbe086906900621ff642388c70ffa02ba9f6cdcb10514e7e0869069035a09bc14c939f04614fae08693b320d14fa60d681c6815b02b49f2c5a103094f5e0dd860305c14f160e3882d120e21ac1c253bf977a06ec17086030c221aea5ded3e317794ef61289042a72304348348fff200218c485b9367a70e1ada5dec10920b2046416d810306a2428c5de90bf26ce21548615367821a41a401a81ad0c5e071c416882f120e23b4435880f27212ef60849059020606ec5de814506920d2c1fd820f05660ae48579077023636025dec10d20d206b49b2882f11da203c01a811490ab18ec3914483844a120a08cd3e302320fa41ff90a3218a215485e8225177a0bec17e93bd2186043483481ad1ffe4004317876d070e21ac483882d038e00e43409335216d2ef60dd936705b9215608c83ff218a428c9f181bb10aa0b7c16e870d0212430c82c874327ad215608690690c4e046485183fb215e4f8c0dd81ad05ce0be483b864d03f24f144148917106a210442a81df27ba013c84280a520a121560869069035a20d442081db27ba09bc13f90850dce4302241c727069e172c2c793bf0a7d04669f282f920ee0bdc85782e727c606ec0869069035a04641718daf218618bc24187df90aa071a241c611021a41a40d68829122e20d43ef90bd0c9a07e424181db009e09bc1389051210a029412547df8c16180c112867a82334f9417c907705ee42bc17e82fb05ce4f8c0869069035a003c010810302120b6482c803527d2430c5de87290a4a046440788ed105e1f7c0e34bbd821a41a40d686010c3e18d40e390bd1052) (q (ReplayFast.packedGroup 6 0xe16346826c85bf0fcc19d87450e92430c85e863518a1074e1269093021a41a40fa93c31052245c42081ad2752043483481ad212607d412693c31052245c23683511056246442e883506c20e0c82882970d0a17e434581db21820b9c68f81d307c21b841f483fd0ca20cec86287492179074e12690a321264f0c416890710d620ac48c885d0f1a43149a7833b0f660e1a085c0472126043483490a3049a06ec0d682df03a6080c85e86570be60e1482890af014609dc08541d38232051412693c3105220ac48b8919108221740e9843105220a549e344318376043483481ad0bea07ac00a805d0c16196c172905121820d44051868b04f608da16fc10d20d2428c12681ad03e60ab49e18829122e210416f865b0e36430482883f78d1609ec1f2c0a304650b7e08c8145214607cc126810d20d24f0c415891910ba074c41489171002210415682b9037606b480081f1002a012402e806320a2028c16f90af07ca09ec860890306a208d434286890dc21b8c85f878d09b24314244843087cb028c0869069035a08bc11983510d0a1a2c1ef93cb21810b7e051838904ee0f920e9c04721260b9c183833507d642ba08cc1bb03a641dc16f805d05260fdc08c9085049a011c84990a3278620b4483886b0e3607c418390af07d6206238dc05d0bea0fdc02393c3105e23b44078829122e210430581e50cb64304345871b0376043483481ad05ca0d449d282348beb0fdc9e18829122e21040dd81ed03d2196c18393c68be70a4c32b821326e90fde02390930376043483481f304064d840f642df83a641dc16f8119210a06ec800905107ee09bc13b827b215e4304183865b070a07c40f982b90426018c37086e3217a13643c684892146011c84990c507e610c485f876f0dee3df2218c24d008e424c9e1882d120e21ac1f993d3070d0fde08c90850146074c83b82df049a06ec0869069035a428c1fb83e505220c1c9e18829122e21044008233045e1a2c1a890c10cb61b8c1c281f1097a0ae402480cd03160f7a1f2c24d021a41a40d683e487ef011c849810d20d2428c0e990770232421412681ad03e6080c85e8657070a0f96857810b86aa08bc085884083a70464842824d008e424c086906903ea0d840e990510707013c13981ad070607742f985f903824f3c4344383835a20d441b8917123220a442181c10bea21a21b0c10d20d207d412681ad215e0bb48518889122e20a49db41d3808e424c086906903ea21c41f28119210a10c486090011ffe0b7c0e9835f218a0a5c16f824d008e424c0869069269e21bc85e86510dc2043483480472126093443790bd052e0b7c08c81bb208609b40188633070620ac48c885d066e1d1433d90c305761c3430e8019003e28641ed80ee86bf0a5c3c683f70dc21b941f185ff09aa0d841af85b304da1acc2e287ce8863011c849810d20d207d412681ad0d1609d432787db03b50fde14b843087cb0a5c43881d305be011c08682e707ee0f9443690c108634e543c682290dca0374218486d808e424c08c908504ea21b45e883f1214521b60239093064638221f2c871008e424c086906903ea046484283e50f1a428c86083f104ea346c15d8b0a8fbb016c2b943f7a18a21c417380472126043483481f5049a06ec1fb88d525f227e41a890a30fba4ebc86147dd8fba1db4417838111da21b24fcc109120706ec16e48d5a1260fdc086906903ea2eac15d8aae910f0d7c0c983de90e30ae415e80472126043483481f515bd21be0d686270e92070419b882b1232217216fc2df208521a6051827304651df68618771070d1c7e023909307e20dfa38ec2750e391c6e08181090e351c7632793aa8e3704348349059006a1c7a218c3fd05910e160dd8291060e07aa16fc68502324214126810d20d206b401880a105be42fc34690a321820e0c4148917108208d411992f506a209bc13a90af20ee0c1c9e44383849a011c849810d20d206b40e381bf0c4e07d485e93b920ed0b7e08681190d3e09b2160c5c30a8104661268047212606ec0869069035a099c85190bf208618ac01881c71052245c41a811905aa0b0482c8383000e0b7a1c1c10d20d206b43158031038e20bc4768903105a241c3fd81bb0c06184430b87070e1a092c861800d013a1dc438e9381016d001e0dd881105ce410c85180472126043483481ad049a099c85f862b0062071c4148917106a0b5441788ed101e20ac48c885d0376092c37386010c12430400390af07d60e0c0f982030cf642f21c1c047273a424a003c2e720b204348348031008e424c0d6830720ee07d432781df000e1c7a1b4c1bb060e0b94998860b002607c21b3c1ad03ea09fc0ed42d5821a41a4144828b20ee42bc0fa938c8583042412690a304ce42fc8218119021a41a40d6862b0062011c84981c7105e23b448181bb05c636bc301860b0c221c1c86187710e3a1c6c2928747025242f4006824b055a19ea08cc10d20d206b43158031008e424c0e3882d120e21ac1a8835d215e0fac1bf4047a00204641c282fb05ee0be416a90af20ee011c19f930505820da415782bd070609c413e908520a20d9c11d80ef001614e21c1c04706d20af415782c127c640041c282f702320bec98283ff218a0cfc1f490a305f241dc85782d505ce0d44218908506ce099c11d90bf0ede0e0c4348539122e) (ReplayFast.packedGroup 6 0x1dd21f2c13526090e1e2eb86bc870705dc0cb41c38072070a1c0c58d0b9614fa1bfc06f106a245c3f543698cbe19742b943678d321b821afc76506731cec3ca430d836e197c9d8430b91a6205a184c6330cf50c1e12686b485ab18ec35a41158c161c8a085c6110e45011e176864f06cd001e0869069208600c40858115000e011c0d682d506a20d749f89085037e0284414882d122e241c42087fb10d64e7c11a86850d121a2c85f90c1120a428c9e986b7070217fc9bd934e85ab428c9f0810b278620a448b8835060e0b5484243078216045400381bb021a41a40d6828b0486091400d80a50c221a64172836920a2430417390770502013c0ec42d5a086028408590a327c24f0c41689070ff604348348031015d0b4605485b283930a2c3498244821704540239093021a41a40fa820320ee042c85e4115a7c6045416881c907d20d448578007008e424c0dd810d20d240040b990a306fe21ac483882d278607d41019077217a0c342f99051033a063c62b42d18392045416a81f307d20d449e1882d120e0b4485142d5800e344402390930376043483481f5040641dc85e865703de005417086030cf507268578007008e424c1f78d988237196c34c880d03e104568578007008e424c0dd810d200204540f9811b0452428c1f593e1278620a448b8835060e36e44db8355210a0b540e482431b0a4f24009800d014a0e94186930918b50c1e0f981bb27c24f0c416890710d6011c84983eb021a046c1148007060e42fc0e9881921090c1e0f993e1278620b4483886b060e42141aa871e860f0acc023810d023608a485e80070376072412186992792029486082e720a21bac141939a83a71a4c0e4411b83e6084c83b90a30376001c08d804721260bb40869069035a4f849e18829122e20d444481db210a193c9c690c10d32091208ad0af022a011c849810d20d2080c85e80071ffe40040e990bf0c661ad435c86110d221a3c2e693570b6504560869069022a42149de8306822b001c0239093037604348348307022a0b5412286932086097c85f41158376001c9b18115008e043483488371232235c5d392f902120d8417190c30c221c1c388870f0c5e09144cf810d20d206b48008289051a0a3c83b90c109b6193c696879b0bfa1b2c69c4307800e344208ac115217e011c00381bb02ba042417182dd8c06184435a41c78c66046632b82130cf50456857810d20d206b43158115217a074c08c885f11da20bc0e381c083a70434834862b000e011c84981bb035a07cc0fa90770cae17cc82881c703a6421434480a304ee08cc4228907105a1f7a0e9c2890486004c0f64119822a42f40e3810d20d218ac0a290af008e424c0dd81ad038220a448b88351082074c842868902320b9c17690770cae084c2f981eb20a209bc1f241d3828a42bc0038047212606ec80082d504860914009800d0036007c05286110d320b9482890c105ce04e414183352612360c1c78c54838f04349e2906882330fbc19a4115821a41a49e280472126043483482030c5605140d681c11056246442e815d008e424c0869069040606ec084836105ba430c17387470671042e0dd83070cae084c14881ea800f046412680472126043483481ad2146042c8428267217e410c3158031038e20a44168917120e20d4474886b05aa074c8608687000e430c3b885f70d521ab485e86ed0926127c86290b7022a0d441c3804721263ffc80083e907d642bc185835f026a0c241ef435f8c6e101c99a8429085a163c02181628617194c387830b0f161cfa08ac10d20d2042c8428267217e18ac0d6824d008e424c85190430062071c4168907000e430c3b8886b07e20e02003c70d021a41a40d6824d008e424c851810b210a099c85f862b208600c40e3882f11da203c08c8145037604541af83eb215e0d7400341158e1a043483481ad049a042c8428267217e18ac8218031038e20bc476880f023205140dd8351000f0d8482c8007022a040c172436183764ca21afc10b210a043483481ad049a428c13390bf0c56410c018845d038d074e08590850d32011c849810d20d206b412690a304ce42fc31590430062071c4148917106a0b54416890710d640040e990c506be42bc1f5877d049a428c085908504ce42fc821810d20d206b43158031038e20b4483886b272e1c340239093021642140869069035a093413390bf0c56410c01881c71052245c41a82d503762044125435f8d3206ec1ae878d04961b8437280a50156196426c41d3821a41a40d68047212618ac01881c7105a241c43583f308d9042e0239093021a41a408c8145049a3ffc800810b20ee07d41b0838327864144414882b052e245c48c885d03a60ae41148431218219441af90c5269e0cd419d82e70e8a221c861871b0d0a1a2437086e3217e1e4426a85f50b651c6e0858047021a074c114824d20ee424c83481f5278620a448b843121820d7c8628119028a20ac48c885d269e0cec3a290c30c6a1c3419a82e70ca2210411581bb035a410c13680a10d1a08d430e835100420b922fac6350d661724625446d8ede0e1a218c68b0e390d7e0e982b9008e424c085907706c20b7e3c687ca83a70934851804721260434834810b20ee07d49e1882b123221741b0838320a208ac08c81451ffe40040e9827521820b7c86283fd06be)))) (q (q (ReplayFast.packedGroup 6 0x223244ac8d311291fbe48387ee9183246446047d992321f62441c919110520ae48c882a913723e444d4555921e155245ec90f121922ee48f88ba9133247c44c484b923e212a43ac92b1179218e4958862909f24ac427443790ea10da462c87511dd230e43a88e4911721d44454809918e20223f9c8c70fe521ce476887290bf23b442f47d5922e1f52400c917100117f646c85fc9183235c2fe459b9186166a45fc8c50b3522f645f859a917723042cd455591761552446c8bd0aa910de4468436a84b19340efc1af03bd3ffe2e78ffe8a7b16342e4853ca84705b4a10c135032d1e162e98784a5ff1cc497f45f78bb617da62dc5d718b54f1e2ca93c6870717741c143818a3a0e029c4c03727110fde0d883f685af06e416b5375836e4dd2421c5dd10854ce62ee9338912706e444953378cb64cda3b4c1b90ed14c462ed9310a61b06ec98646e783721b9a214c407085110be203842e8e271484389410f8a46043a0e6c1b5039907be0db81ee83e306dc0f842438372090a2f7c5d70bdd17ae2eb85ea8bd3175c2f441ed836e07b20f5c1b703d507a60db81e88a8714742a1453f8a3a14fa248c40b092110ae203842a885b101c21644d98bb213622f8c5d70be1110e2048442849706e4125424583720912124c1b90491091e0dc824689b7176426d44d78bb2135a26ec5d909b9137e2ec84de8f37176c3cd47938bb61e4a3cbc5db0f2d0b8e0dd82e285cb06ec17242e183760b82874c1bb21d1066e2ee819a832b17740ca41978bba065a3cac5db0f291e662ed8798a75716449d545f3836e17ca9b1c1b926c509061328240a61f1644987541f80461f6c099815ea83b171c2f6c5d70b2217b2a0dc16d02820f5c0cec5dd033950661c492fd8bba4bf221dc43b0ae5505e08894158b9a0602a09c4f30d424b82a08c0150251503e24484b6a81b036c0bc83d1033317740cc540ba15e1d42a01c5db280516761ed859ca81318d439094078c1619eaa02c5bb0eb61cbc9e7540382820f6c97e5401825e0bd22fbc7390bed4ffe2e5812703014ff62b88160a7f7176421c8572a7d707fc8c148418bba21029d5c5d727d522469d58890913b234c44e53f9916a2492383c70711314fde31c867ca7eb07548fd53f18e1a11529f5c5c50a0a17aa9f3c47d08f618d432a867aa7c715bc24053cf8b021ed49e753e186521cc43a853df862a1dd29eec5c527a713ec25853cf923a1dd23f3c7e707f14f2e27a8702a793243c44853c7826a022c0af53c58eaa2424494c92b0ba624a43c053c38ebe174c1d187330f0124162ee84390a0224129e0c329277f1cc43aa43398bba0f6c19c452f8a2e14ba9dec5d70bd94ee6335866f1ba54b3620792cca76f10d422c53b18e0a4ebe48693ab921e23d23f0c40f08a9002600488c70fc10d7e2ed835ea753081c83753a782ba4e960af8139068d4e8e23d939f8ade057a45ac8d311694e762eb85930bd94e6e02f80f0913f24ac44f53918ba61cbc9c8482d837220b29cbc3ad26fd4e4636387030f0a4e3e40c88f08a7b147429e538d883612d247bc8f911ed0f961ea85db07c94e062ee83e4a60b1774982537f83aa0bd2428c8f910a124763a88315862a24729bdc71f10f14dde98e8750a6d312242d953678b7e22ba18ac91f12150c4e1898571062922be3ad872f0a2e15ec38c88ae9b1b36343a6536582464d8609c858f02c14d7e2d185a506dd4d3e28b87190a610f362ee83cc86bf0f3c1af486b89a603ca2cec5a50b3a21aa994c08b264522be29888af116a247c469890b125a24943a6877f0dd61dca98ed31f12154c26041807700454be607e85eea5eb1cbc1f550c38a3a4da2432c91f10c920363ad880c90af24ac42b50c18b8e216a407c5cb101d42fe3a890b7a746215a42ec85d02b942be40c8908917324ac45c8554a11b1cd439c861ca10b176c50c83c90ae21e52841c51d26bd41de0888182a0d324c4452c8f91149416633492e8a0a319a4350929ca08717741ea9304a0031614334875490df174c1d8886e90db05b44364fff8afe13d42f14db981ba4c626d7c6570cf9364e99281849b1b154422c4d858bba36122b4c5690ae236161dd93049b07037c98c42c18a3a0b0262dc5c50a1217aa178c2f110b3243c42c4815921e20525dec6a125e121de494892b10ed10c6218892890ef21dc1fc4b0b8bb60f243ca85b1032d28662ed83c925f926de3b187610c39267e2ed876507aa1e6a482c0dd09b1150628e85408a7b106429e48d58b9a13f424484b291a318cc35a48b18a3a14f204dc8d311a1026604c800b0135222632888878c6619f236cc6bf0e051b5636a86d90c3921c63ae83790ee921be363878290db17741e0886b8282065a42ec07701064c9242dc16d0309210e09f9082908305dc0678194906b21fc42d46ad8d5a22ba416c693048d208e4648819925624a240bc5d30e660e5c3c0481182f21774982836f02760504170480f8246060a406c5d30e660ebc3c047df8e660e5c1f547db82420474011477d8872120238fc91f12391c764588775121e248238dc45b0e1b22bc383c91f111d1b2e48788b0879b0f340a0930487d7174c3ad87a507d61e0435ec91d0d5b247c49646a9826a05822fbc6510f2517d698e891c88db234c411445d91a2234c4894431925621da1f9c1390e760c5a1f5c7a50eb6) (q (ReplayFast.packedGroup 6 0x554676687a71da5553e0d08be4aa9b16dca46503796562c843979528a06b40d43b89036aa773b143348e9caa67103c2974bf7aa7654cc1a1817302220cf418f81850b4616d42e38bf726be0dc487481090c2204a400682b90566091a5fbc3bb17ee552e7678be7034232625fbcbf72a933b0c64981a117c1551e3ad940b0f012fde2bd95472a9254f4397873117ee068465855498af639cc39895410342326aaa3c57b2a7e54f476855458ea2550e22e85e2aa8354f45f44bf78e5e1cc45fb553f8e5e1cc478a553d8e325232a9dc33d077a1d9421090e90e1e0ffc3ca553795762b5c0d08b7aaa6754cc1a18173067a0ae4159953703091da61b7876906d554de0b985a326be0dc487481090c2204a40068246aa670d0c1dd83bd2a6a171ca9995372a731e7c3da8ed2aa6f54dc6218d0d03423fc2a9bc7a31d9d54cea998ed10f523b7aa9ac173030954ce7f7953198820684685552f84720dc2a96c5cd030908f611e861c926b3b6c18f8be71d0239c476e8ec7025e174c39993c30a2e15f42df892d125e24cc98f88150aaa026c297815108923a8ca958935030a05b464c552b8b42171c2e68ecf1d62178c0d084e519322c9c4828ebc926b06847679341164d20d641a8934aa5315eca93c7190b7e5232a92cecb0af61c642df948d0e6239d2a91c7b30f3e3b62a90d5170e323b7c3d38ed6aa3f1e8476a551d9ce21c64739551b90324f0a178c73305e224baa8cc5b10b460602a8bcec71d961e7c7645515811e0d0409c9322884305cca7943818842049c1c05503aa0611e2494c9291191544e38c8750aa2319a4382550f8af2226aa86c49710e9542e3638784aa13029401155078cc21c129c9c693272554163af83a70f01540e01f937caa03102c2d954ff8f463802223c4470ea553f629694fb881a12caa7cc3c70dba1e62a7bc571033953d61d39472a9e71d941b754f185521b8aa77c75b0e5e1dcc3a686eb0efd53b614a86e2a9d70ccc3358756a9d317342d954e7878626dc3ca54e5801607baa71c88b106553863ce94d6a9bf164ca6b54dd8dae1b4c30e54db8c7a10b2a6cc17701c60652a6bc5c72779535648d8772a9a71d7443a54cd917a4f242aa875508b204ac18f94cc911b22344895307826220343998555125d249e31a8115260d219e4338926a9a31d943cd54cf8ada1202a66c06702c9532e21c84d6a99304e40b254c780fa531609b815ea9870a8c99954c181160572a5fc48710e952f62ae857102bd52ee2158646a97316bc25b54b7886a4d9aa5ac5b70aee13bc207944ca967010c21754b18b9a235424480e7885e18f425b40e181c2039c011544b8b9a512aa57c08902b952b609a884110861f6aa55c73328811b6605d86d909bd52a6322937ca94f04d499c54a58ae20592a51c8a5119d528609a8164a93f03040c8549d826e507aa4dc4390a215266206852ea92f1a3435b5495881a1c5445854938ada137aa48c3db032d523e32886e28e37103c2de871b0a5d52369bb8530a9171c448745489a7f21dca834c4c120d21dfaa43c0e92671521646693c908b5520e2e38184a90315c40cb547f8b8e16442f5547d8b5a12e2a3dc73b07b61e6aa37c7b30eb61cbca37547987aa51de3b28794a8eb229441054738d8e1e0aa38c75b0efd51be362877ea8db00fc25a546b8b321dfa487c58b121d51a63ad872f0efd519e0bc819ca8cb00ec04954638eca16caa30c45b264f1c3429644d5a64e135424853bf86564efaa2fc43909b1517624684b2a8b700fc2155459891616caa2bc5c7268124360a1890ca8ab1d6c3b95321a64214b2a29c5cd11aa060420e9324a8a317349b9544f833606642b885b10f35226e207852f0942226c459544d8a5e4c7c46585e2a7e316f420793f10a5d512e0b68180a893130437e88a7914e23ea383c4550e0e1282083c1070329511e2e39372a88b04ec01154438e5e51063ad8780a87f16bc26f543d8d421c02a1dc641085950e605d8100a86f4c74296472b8912135a392c72b0c061c92a1ac5c70bd550ce3139066a86316dc3da87190bc64c84298542f82da172c0c0542d8ebe1e02a15c73b0f2950a631b842ca84f1bac26053cf83c60c6a9c8d3910e994e5e3da871925fd4cae022932aa723154422a536b8cd21efc3ab5367890e13029a9c04308594d3636383ad0f094d2e24293318d3e12da97cc6c5098121be3ad886e925720c49b680b8923f00ec01f853e9233050c48bc0590ae5243e2e185e8921b04f4011490789ce1a8425084c1113e225a47cd34d0d0123be2eb92f891db16ec9e748e58f4e4e42457c7a7115d1f962c387e482cf06e40b348d98e664e5a46bc7a726cd234e0dd9330838718c40e141d3836e074a463c1b926d507260dc81c890d306bc434411b8372046a43fc29b26950b4e0ff935283b306bc0ec41b383660b4a167c1b3059d07760d781dc83c306bc0f041db835e076a119c1b1046508be0d8822e846b06c411a4231836208c211bc1b1046d104e2018412882b100c20a44118806104220bc403082d14ce28b8532838306b40e044c38ba2130a298c5170a6114b628b852c8bc7173c2f147818ba61e020c8c5d503211e0e2e987828eff174c3bf44c98ba21322263c5d1098d13062e884c0898b174426241c5835a07120dfc1ad037d219e43f8866917f234c45f488d91a6) (ReplayFast.packedGroup 6 0x2acaadccedb0f463b72adbc7bf1dad56d62438ec0936f1e5c3cc8739136d561eac395b5057e2b1aadad45301b14ffe0b693ff2b67210c6dc542d8e5e50b2ad8c5b90bc556be30395ad8c321c8aad5c6050c2e1c8aad4c5b909e6178aad3c5b909de178aad2c0e901c6008aad1cc990e62321aad0c041008a14faacfc6010dc556560f887390cb61e6aac3d5952b0e1d4aacec5cb1161566eacd86a30d423672acdceb32b331a946d45597837606e41b589e8ab2b0364ac9c58b0b860ffc9de48998b822262ac8c599098152560cd85af0ade137a44cc75b0d42162c2e193bd0f3a0e1c270848728de24b444c871f094252543b9558d8e46190429f557f8b4616941b854ef891e008aa45c6090cf106262e581270311514e2e5885aa6d70dec768532f86e2522c1b54db9a64a120a06bc13b0336066409f932e81a3034406b802281b3166c06c8753857e2c8a0bfc17f0b4a0622223cead0d4e368a06cc0d9057e2c9a06ccdb9088e03643ce87a90f6a3b7c0d08c9b02da55fa06cd58f2b221c642db958d1b72160c19e831f0342036446488cb119a206498f871f117a14b49b5939729de1d4c2068c87162a399473a8661011a560450c40d99b7206842c184470bc63ffc27984ed2b26514c06c944b1919514ea258c9081b34c64a25898313022b1c06c9452ab270afc58e55919b72111c0d08c9302da05faac7c2bf1651563615f8b24ab1719ccac4c8c3106536e62cd8343067a0c7c5f38be317c22f545f485470b6e1cc43da87190ea2244c04d85e32b0e2e3c5f28fff09e613b45ed8bdd1b722aa2ac3c343057e555a6dccdb917bd56163af8928ab0705e40cc55818abe15bc23f55598882036426c47278c221c9a0bac72f2ab104ee0ba813b032d55fea408180a9c7538c209557d827636123bcc751062a1de2abdc6732af301bcabbc7f311c555d63b285690f2955ce2698510aae3121c262556f96f21e9c5bf556d8b5a1e5aa22c13f28894be62788487086a4be2a13c4f1090e509c44d556b81b60662a8bc5c52a2d55a628185eeaa8315ec2c28c0e96171f1c585553b85721ae2a95c3c501b6066a585d481277a15742af8b0a911b22343aa5523aa7654aaa40c5a50b460f24a409522aa771e7c3d38b82aa572e2c3d98b84aa470f243ca55218b22142c2f8551f9db219a475355178a1217ba740c75d0d421dda45fc0ed0331166e22385c7031114ce0b98182888f111c740833d0a66321c19e83430a6639b40d08bd48a670d0c2cd8e8102220c7c29995490e620d0c18f88bf2a5242163d987b51d9922fe76881a117d114ce6498c9b0e6254a43da8c94889722fc492444788961f1c2e393bd0aea17b42f7859b0222111c7648ea5165214cc3348ed68a67138428485031d6614cc75f444788961f1c1a185c7277a15d42f784e10bda3a042cd8111067a0c7ca8b83c7210a1424281951f0b7e1c64298931f12161d4c85d84471d4239945ed87b325fd111e2ea86691cde2f943988131088d547e74e8eb71d8a54ec7558e11086a1b243d986a1090e5122842d3bd0aea17b459085bf0e3214c498f890b0ea642ec8428bdb0cd22f923a9c7570ea61ecc3988e6eaa2f112c3e385c7277a15743ca94998b620612842c5d5025a2c6c58a8731088d40de07b850301dd3a06740844a9e2f1cc4a944e8187fe2fde84285a310b5173e6ee87fa8b372fdc7408edb08960d0c088875d1d8e166c2df83c9143215c415c8da706f6173c492885b0b4617343ca8eb10f3a24d635387768b9f28642b883c91d8e2f9c2be8111013622d4297885b0b4617343ca8eb10f3a103ca958ea28b371d745f38ec71932145c2df85d502d6068476785c70f8e17bc2f685cf0b362c9c28485031d621b2e2438ebc8b9f3a8c5f3857d0d9614bc593840f0a123ac2225cbf706860cf42258edb1dba547c08889348897112ca918edf08960cf43d38f17067a0d0c2e7844b0b8e0444a908be90f3a4ef42ba85912a4a545c2e9831f025e111c752444b8b9e0cf45fb834302220c7c81b8ec91d0654942bd85171dbe39cc5f485d3278604bc496892f263e22f440a85550eaa0544219866100ce112c75293ab0b223acc23f85bd29315496398872f1e3940de2e7811106860cf418f95250e5e54a4aa090370b122f8281bc31f0222549439795290b8e39ac9e1892f117a1d5481b953ba68254eaaa0c31f02221cbca9495408b9f0cf45fb834302220c7c2a395510b9e39843988e832a4e55065fb8e7a8b9f0cf41a181112aa20c7c2a395691d923b4428b85cf0b6e39cc3989541025e3b7c3af83a3278624a4496892f09c24c7c45e88150aaa14bc3aa815108961034330806708fa3a92ab4c31f0222554415f9036aacf1c64761541180165042ab2c0412ac7190c3f1555faabe0ec41d38c9eaabf31bc1d48e1c922b24541d183af18e124561d5839f075a32fa45bce151cfe08b46d247e9801a006c09445478b02557a223c517088e22b445b931f11721fa4485815108961d4a299c43527e11126021937c888f145c2a385330892054440987e91172245422344498892114445c89090ea5558642c892f2785208e41185e2aabf15ec2c48c2c88c311cc23085728cab19543298572aabb16dc298555b98ce06845e455598f525532aabc1a11551555627c84b2925324a42f15551aaa2554e3df87a91db1))) (q (ReplayFast.packedGroup 6 0x29445378a4d14e62994334872f0b0a13ac362843528de40a496c892f0bce4f24a668555276e051c4b84a518c1a184c36f86050cf2101c3508a512b564b3c5418a53150e29d43348a7aa59f162c2e188b094f71b149724a518c2e1814292872114a1298e20586130812183428196a509b1294635086050c1a19e420386130dbe294420792c7259e19a454f86c514f5294652e8a6314a21c64977c6c525dd26ae23c8a7d14e226ac54252c9880e102c2e28509096129f620386170c0a162c2e196b288f3101c204860d0c0a1644285847908f6023433d49ab95422a6c20386130c1a181433c8a5f09e2103c33492c10a0629f436f86c52591166e20386170c1a1814adf95172a421c8433c859b13562a6c5428a7114be19a420792c70d4a0af44e349ab8022008400f8019135629bc5338a4d0f6619a482cc71925d926ae35089ab20b2294c52e87190f664bc282cc6a1081e2a0c3d990589357101c96992c70f66297415f866d1355166e302860d0cf2185c3908407152629b452c8a951502103c38c92cb25aa19bc3a489a90b3649a2b5bd10b23355ad620386170c0a163cb59c72311615ac628484b2ad5f1dac2d956ad8e325222b55c6130c0a1ad415e8944ad53101c20584b8ad4f023cb4b56a581be1b8426b56a38a0e12ca8fec66b23f95a8637084dead3f08640e6569d92a6068449b569b92ee19a44b749e393c62a5c36689da93c71b2436289e2abb316e4aec4a5594aa2a22b4cd06b03f64692b4bc4070812165423f55d1ab024c8a883d5d1220d5a566278a88ad2706f48cd825d22150d8e1b185b2ad1b176c28f84090e765a32af6c58f2bd95a4620384090116165423d568fad1e1f0c3d88a9ead1f29143d48a4aad075a0c3dc861d2d022a6ab46c1390ae55a2e0d08976ad13050418d568784ce1adab42c7e305724e12b41c61d15165a063df87b3151922465398a63081e2a1a247c4eb276e224438240d381a6123c26c567fabfe1acc3478792a84f4fc4456889f284d59f62bb85e2a91316fca4485308a7f170c29f43cb83c60f2c18d453b8a7610ba40bc7a5102d50c62c094308547029434c82a285e71624398812f277e0cac484885705e559ce1bd8aaca01711c4259500783422afa72cce59200e393c3d38e4ca00f1ea43d68e5493bf277c4f0861ca00b090c122800d2ce5400e8059005200609748034ff79fd23fd43d18ff685a706bc169567b80ae0242b3cc609048d59deac48670aceb06e41248613004559ce30081ccace3068c5f8566f8cae07aab36c639044259ae01e81ccacaf0854b2b500ba016097c12d9016acd320c43f9806aaccf01bcb32c7f31061403630486b6a017402c130900cacc7176c2eb87ceacc30d54556565f8cae0c22b2ec62307ed596eb2293e89983331c2078cc0ac7b58f4667565987523b82b2bc65700ae07bab2ac689046539263628e489cbb196c0f54e599cba39643df8e52aca701740f44f2987623ca2b28c6870d55593e25f930aac9b00ec04a503580ae07b2818c05703d11dbe32b81ec8edb40d43b7876d2061592e025806aac934fb4b185647873a0e5c1c88c9eac8b173c0575643875e0e8c6595641831e030ab1fc04d2c5958f61d08f28ac77196c0f6563984ee028c1195637809a077ab1ac68b046558ce3258672ac63013c140962cac5f053c035562d8c9e0772b15c05d063558a6027864d03b9589e3d48feaac4b19cc461883eac472b04b10caed03422a92b0fc65b26e942c601881bea0cb41941018201216141968dd820720c95876019841326b602c2b0dc02b20cd5866031805d09b1585e349826705ad585632586272b16584aa78c68d0cb6134ca7856138062419ab08c46b11f90a8e1518246ac1f222c3fa560d878a55aab05c59318b558263668782ac0f10d427484c294cf29a45338022ac0b1cbc3d3877eac07164c0b04faf8ae21e4c3ca865b054e0c440f84f8f9f1e3e142748faeac0313ccb004f8389ce13ac7c1560189da13d47c04f8f89ca13bc7c755ff8d1a1acaa09c7b9282557f602a81532bc1510e3cf9442abf715fc27485e2abf316ec2f154f58ebe53d22a4c1410782066a260c9311266229404d84c10a92178aafbc58f010604940af55f58afe13d449455f3807e18dc238842c9aa719ac3348d52abe30abc37055ef851e091aaf6c1230a7d57ae83c91a5231207ec8355079abd607d41009078abd742540fb91e8abd323dc46755e7888a19e2af2cd330cd234a2af1c49b0df64ee62268f84a3fb0e7c0ea91fc9a2b34449dc8d151bf1578601d8096abbf006c17055dd89b21b8aae8d5d12362094489055d184aa093c8755107a446441c12d9196a337466cae8910304a64392ae8c2592ba1466e89291b504a2489a885d10b04aa096c8cd510ba216093c87751d9a3ea462412791d8abb3160427995d8abb7576caee922f04aa44aaaeec25704c24412aedd283243e096488e4a55951619a452a4c4f834225d25d9cbb30342313aaecc7bf2a89575e8898749225148b6916835906a64892916d28106ae48b2aeac29f03d5574e7388d230cd639ba565d12904a248aa556cb3d155a068456555d184be464aae7c0d906955736ac3834aab970e841cf8c6cab930a3cae255c7aa861d52ae2c6990489570e10c89baab8318fc0e555bf8b86162c9de55bd8ca61cfaaddcab909e6) (q (ReplayFast.packedGroup 6 0x137ab95c55d28ed5c6e76b971b2e555cde31e8448ae375c6c7665735adae54a2b8dc5810b82124c592817f0222048c09097352b621384272971b0b2a022cb7784391d75034e21c80d2ae6b232c98f934f1d895cce108973180ae025224ac71f263e17042bd87190a5a125445d532189de103c99085e2ae575cac64b572f8b9654d2b96c37b24b15caeaa78eccae53136c26f84390a295c9e2ed8765268e0dc2b92c6a725e15c8e3538da4ae430ccc699571f8e323b1224ac4950ee55c76091817e8a8723f42a1571b9d8a52d4750571989de2d52b8bc58f2db95c56116835aae2701ec240571197ca0cac73743cb8aba157c1e5570f863e05940b08ec900ce0444b72570d824650ecb85c91f02bd5c2618a874eadc71c64b7157079c225b9470557058cd219ac5725647872a0e3c7754cb1ac8e32c465f57038d9255c44538700aae31b24ab8570180160034077477d8b2213fc3be52dfa7621d528bdd2df22f614ac96156ff823e049c01156fd8b120cc43aa56fb8e9a541e18a8772a0d3121c21a90688453541c11443d387a61d94a9756f99d2a1c64746552f82e654ba924c17103094846908922f24920d5c9415211adf2489c1a99210adf30d641aa9244adef486c3a3923aadeb102428f8572a86f15eca1b56f39302068c501543b831a163ca1d96dca93b157ca4e4133a4d649e424f911a821f04cc08753fd8aba4ff295bc6070c1e112495b53a58b2a022c9d294c0a56f19ecac051bf9d421b1474d50b5a16a4adc10291be863306ec0db8318a73f156c9cf56f1811629e4b4b4cb1871e32c2b77c48108f618dc9be56ed940a280c3ed56eb8b2a057c0b0808f068d5ba659181a3158d5b9e2ca818d024611ac0af4b6989e6139c5b453278f964ef245dc5170b7a22ea03ac5850b82103c38c932708a901ce039800100e91d3e3a7854b0ead5b9627886690e355b8e2de857b2dc55b2639883252d915b8e334840f286f50dc3ab54d382d6534aafbc18d2dba57dca1d56ad827202241a08164a79f15ecb564b3187b21cec09c8341279d2cb62ea8b2d16622cd459c92ef0eba05ac243844a932b26544cb8022adc304dc03f815eadbf020c03b9446adbb048c84156cb87220de4b6556db87a24c12b69c4f12da51c9e3008726a8171c642bd872f073a5b2ca2183f128155b66a1896d7822205fab6ac50128bd41a6397875f0d8a41a2b69c5bd081e162480086691216244498f93430a5e052422d56d186ee0fe2b67c73b0e6a0b82b66c6a10cd213c4243843528915b2e39785bd0e320faab64d0772a515b1e2c884ff0bd55b1635086a718c95b0e2e0840f08bd5b06278892311ee54463509510a7f3170438c840f10e24fe429656bf8ab617aa9a2c0df0dba13722a0c5410a7e1c542068757268a1152b5ec14107ae4bf2b5dc6c509ce1c02b5cc5030bd6156c2af84d90b5e0652b43c5bd2a65590e3358669175932c61c58391196155d655181a3156d05d62c081749d03170474054eb8b1253aa38dc5790e354fc62bc93f0aabf1a4cb434397872e590a7c7d6011f1d3e0e2768f82a69b1ccc9a653bf87aa55d248ad55f0ef62452437c7a110dd10de2c493be880b101421b55ed8f5657b2b59c5c72ad159f62db967c8a77190429d48178eb6205aaf7c6510611575632d95d49f5f01847d755c38d3257baaa0c03d2b8552462c49540a8bb1734a2e429f828252420e1c1ad0385074e13381d28393099c0e4411b853e046a388c70f0c22182c37187110f355a962e988d6ac0704d46c2453f8b1614faaf6c75f07221e02ab5c33f0272580a3c0c72f0f0153be26e84db088253ba9eecfff09ea4eee467937791ee1c1226ac51d2775117e38c93770a59110e2d980a709a9016602c845f0885241e24385c1120d4f4e0bc8194908304d40b2884126114c1e20386170c0a172cb595301a6021ef43da8a44a603291c3e18a9aa5df0de474052e582da55aa814c16d2c191ca62d181848d770af415f86050c26101c0c686170c1a29e498086051382185c3948a7b0d7526864de89c714e21a9454a46bb8c26181435d8a11134228244de866b25cd29ee5008719142129e630686050cf529d630286170c2618349804a67811219f24e0c6130c0a1ad4528471d8aee16fc38c87b50e3a14c24dec9bd0d421a9c4e049bd94da1a8c4de4a518b9a5aa24d5c173077a53ca4a7c6170c0a1ca2448c92d0b371c7c3b9418d8b9657b20a3c6170c0a1c8c448818d028e5aac309860d0b8e2944508859b0d4217b43e386df12ae253c4ae89ab25dd29969d5894c94a3171c0a396ab080e102c25c894c91230634b55860d0c0a294433c88af14ce29c453289ab1121299e528859b142122be203840b27b922463d98407259e0044010801f003217542e38a7514ce29342df857b0cd24bb496587c711221cbc457874d022224242998819145a0ea4a214a75880e102c9e94a65880e102c9ee8a6e8b3728344d5859a94a3164427f94349357101c96787191401166e302860d0cf2063435081472d564b9c334894a831b25540a3d6ab080e185c30285d50b361e743e384792592298c0a38a79152629b452c8a95152e138c24384350e5e17042c2875b20d21b344ed8a7d0e422a0428b8719081e4c1c2968a25115a0efc45c818d2561051e306861314c61b7c964860508f219e43ce85d51356) (ReplayFast.packedGroup 6 0x42c0b486a11e324924157824b04d93c66ba5810b0b8245ac44883a9030a05c412496b71b2d359e28e85cb024e175cadf87c7070e138429b81690d42170424986b920224b3c206863d1fc61acc216868f2d8e16cc0b982af1e321a842e0932d124a248c44e88f709421c14243866b1acd40b6931818f22ad14de2e595350a6d3f8e31e86910d6514de43f95bf0f8e049c2e581690d4217042498fe32a7640b49f38389112214dc5a196c72b6a53529f3d5bf0f8e062c95c82b3031e45a407996c70a6e0ea41d88e069fc705a41fe8fe2a65b1dcc3ae8e84a5af19a445e8756a2d7042cab2818502e20924b5b8daa9fc70d84085849320221a8415c82b32aca0914b5b92111b2d3c664488e2791320ea41d88e2690ff172ca9a849302d21a842e581272b7e1f1ca2b83870a0636c415f86810b8221fc29b92e7113222441d486691e5921fea2b868102165d2c15e818502e20924b5b8d111a2a49bc1998bb88a6f4b3c21686372a3e4b9a24bc17f0b9605a435085c10a6e125cac395352ed1125e43f817f02d21a8424b4ee991223b4a24bc493092e36c497844978b96124c808953509264cb496990330b8239f489f849729a921fe1ff853782fe05a4350849310fe3c64ba385371bfb54ec978453782fe14dc2498169265a1a8443f8f192e8e5d842e082bf1bfa3d3c5bf83c306be0d8477483129e9f22441c484009e3349e4808927c90ff21fc5914ee98422084ca4d4dfd8926404428a8e9f124e4b5a43fc87f1b1b0afcba34c2f8b0a19a42788d8c90ff2c8c0bf81690d42124c43f858d057e30bc93b8db1857a1ae2617c6a109264cb480883fd22aa03f407c93e690ff1a8424982bf10fd2dce319867911df1824359487f9aa61a04939901124dd05a6774971f02d10c2e34092ed09261ae4b928d1482d330bc77483e9031628240b4831f0b8e04443f495cf061623bc2f793bd0aba2dcc1e18799257e21fc8b548ef861630bc77483e914120c7c08887c716e50c2e6178ee92b9e0fa450481690b8e0c2c3e383c311de550a185c3e91412515c6178ee901b20c7c08882bd1db237f43ad830a985f5434774816907d2282408884930d723c643e3840107860ef46d88f4f0e3237b461786a7065649e27a7c4930d7249f4978832b0d4e2f1a78cc1111dd20fa450485c72a6a1af26fecc3f0eb65de235ec5c11bfa1c646f68f3d0d7a3f8a785c14f15513ba61f48a092b7e0ffca8683e91412162c98381270b8e3ba4a9a8be52e42281c6d28e7f164a0dec6dc82b700f2053c00988b704864202774c3e91412171ca9a84930d72369473f86a72e5905a60b487249b6336c43ae8ee896e72e14397952916e537f62e085d51e9e3c2c3538dfd1b8605ac78c4f0b9e9e4f3c7f18f3d075222426d8cf0b2eee36c2bbccc2f178e5dde35393cead6f1a9cb5b430b825a16242e08ed90e5e1d44ba889130d4e0c2c6e98d1100d205420b4c3e9141256fc1ff8168821718040854169aa1a05a2b91c5c72a69543615e8b24a0235d8c42a416987d228242e395352e460fa450495bf0f8e17045f28f4f09261ae499687150b8e17543b9891b030a05a45929011057e5c82808d2672022543488b577580a60242448c75b11215dce3e383c328553c661d48dfd1e3237b2ad9c7312b6535263ae875b1a915dc68e38201218d5dbe8aa80532edb49bc8d38205212d416e0a5814f20b54556930818f22a95dae13586b8ae8f5d1c5f15761aec22f8a09ec313063604f41715769863e34f25b8c18b155a052c3ae93cf16e15d9ebb197429e9f1d743ad8f4eaecb1cec3cc562197fe0cac77354d58eba534ca6a48919122510a69ec18b155a58843ae866b2e121dca5d8cd3d17e20ca45d857638c0618443594d3d86560ccc69e5171a2e2052484b4bc5978a0dec5ff5761865639b2bafd5190f355d7638c8b20a9a71754a694f978af616147cb575b827239b2bacc48709ca1b342608784aeaf1a4c12247e58cde1f92baac4e52b61120e2418be0aea718fc3f15751aa0e1d42ba7cbd714ee2ee2ba6c23b06e15d2e3219384ae931ab49a75747866634c2ba2ce7d074a384a2a1d0c30a855d0e31d8720ae37110426f56f78b9616caac6c5d90872135235ec3a90d7955362e5958d2105550e95f916b831e45aaa2ac66f0b7a103ca1b542d877a4c4278cc495125a510a783c7191cd529de3ae8a768977157425d46bda8861d6c35e8a769e035bdc91b4b35875250b253bc37b1269289638c86a728a9288e1de947694135c6c7838e91026a580c50c8a2302fe3b343989423071204d499c85b91db228942728b251412037453b94ac944b1604494875f1cfd288e09a8a192c0621b4a1183891e1e288c5128ee91e3216e42c0872f0ebe24a42778f01166a4f1ea5693c69e0f5c6c7488f071d9a3b5cba1954d02da550c241971eaa8705b424185810b72550aba1d54d10da514c78555b38e5e3c62aa1cc2f1f324bfc2779542aa9b16042dc8ea12a9a4c82783cecd1e0e3b5cb8f83811412281cad98b24ae8321b4737554d8e323b5a783c86d1e0e553442d573f81ba4ce2aa6c5810b42172c6178f0b25fe244c04d95b109ca2dcc4828fc89e0f3b5c2c0886d02da05fc088943109ca5c44aa681750e623c6459a8f072e7b0f2406e8198ae77288c5128022a74b54549d2549b88fe526c23e57398176))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0c736857b0e6254f224ac5d502d61d7424a4d3d88da04cc1f484930e4a559c50487c90d4234f40b983bd0eca0dc46a192b9031e45a4052828d1c260eac736813902fe1cecb1596ec9a87099c35c4d3d87d22824350846d1d8639f43ae96d7279d22ee02980ee8db3510c2bd97488aa70c6c189873705c511b6b8e813286170e04b7085cb0e4618649b94169824606341a1815d011e00fca1d413382d2350c185813317d110ce20784f10cd215ec2ea816b0ebe1e04496892f126224cc45d93c911ee11b424284550866154c36c8190826704cc59447e5808a52a2099ced728ae0afc34082b7057a171c24986b924ee3e6c2f793bd2d6613842ae81850b6205cc0b8824302660fec3ca87e51a7a3cfc35295db1c763e4c0c7970282671a0409983331ada4aec6ab4f9b8926515c15f82bd24ee1ae434085c70f8e0ffc3f292bb1aae375c33583330d4a49ba3f2cd6d06661f9279fc66925991f962c48d6d1f363f9c335806909e21cbc8ab87550fca3cfc98ec1110a654aee334840f245a499293bc42b24c7010c0bf52418d26092a916c14b029e5b92905d26528b642528b5c32b1ce5455e397875f07524f12179c1d505e5455630086090cf5416e02093849f3b1a943824f4f88ee1a027a0c0412ea53b9633492b29c531804301876a9c4f04241714d438b9605a418595351a85371e22085729adf07a40f5806106d135a644a8927259d359e0c784c29a8b11ac48f842c9a872ca4adf87c71dae0e1c27094570a063a0c75f8edf20d23a9269ece031b8e375c8348dea82a316240968150986702ac1254c2f887a13525a1d2b5031e459a2a3c6930491125e82d917086173b440b4c17f0616125c0b485468ea71f1c1de972b277905a6bae8b430ea61c640b486a128ae1a04a088be11a5e3a7444d95e100d2431a5e2c3a9075e3b925bbc66b1aa12d0e24986b90e320af45904923a6ee248a3a9c2bf2eb9151e24b95670615125e185817f0b96125ca9a8493024e0e1c38a92cf112a56fc3e385cb02d21a842a38b43178a2ddc3a98bfd87fe49ba3a9d5bf0f8e1d4a5bbc66b11365b1c5bb4bc59a26124c0938387112a56fc3e3811f0b961ae4bb1863d05c657fc359842d0d265b1c23583ff07fa0abc5bb866b178a0ccc8328e2717d52f169209271245a486492f82791c0d2dde69c88991a592d0e6898493024e56fc08f9457085a180430182e307fa124c6d88d66913719acaf245478926049c1c38715259e2254adf87c702d21a8415f953b0a8e1d1c3a9c3fd0e2a4b3c959875317ae0ea45f5489588d250a23a9c14f16562c5c1d492b32be642ca2a3c493031605a42e581272b7e561ca9d86a105660ff48aa80f32d8e2c6c21686690c6e49ba24bc5cb2a6a05fc24b830b0e2a05a435084930ea634c4ba3866b164634c444a834b078636c41ff82b70a8d22562e58db124de1a042c688b11a26107c23891a70cf6425c0fb865723d5151eba292ba8a6f39f40b58e132e8a5c5224bcbe30b1205fc0b48ed30e5e1d4c69897470cd61d54484881910de384c15b8b22861705fc24b85372e461c945bb85c702d2151c3e385ed0d020c2c97686690cd60af457245478b8204440b486a10a8e0c7c5fe872516ee124c5a1889528ae1ae4a48868111362f149734bfd8baa1cbc3ad88d711220ea4ba8858917f922560b486a102220af45a145478e4a2ddc2e381690d4204442a392f124ee1f1ca9a86a10b82175444a4547892605a43928b770b8e044435c8c2f0f8e54d42a34c2f8b8e17b493e82bd0d02026497690d5029e590a2a3c4930d721a842e08546978b4f3c3358d6e8a8f0abc15e8b4311220ea42a34895912a235c44883a917fa0ccc6a14b778b8e05a4350811101b21c945bb92f124ee1f1ca9a86a10b82225444883a90566151a44ac6a11686515ca48889496ef124ca9d4b718af64d3a5a1cb430eba4f3c5bb4895912a226e35085c10b321d747a08f3709e2226a44ac6a10b824f3c3b98f9d18662494490814f112a22f461745478baa235c44883b11c5114de0bf81690d423d3c29b854707fe4bc22a3c5c102fe04440b4849716e21a8469e875d0a8e05cc3ac8537063e124c35c8bc5077a099c1b845478a8e3cec5ff8d45269e4c74a754d3da79e1dcc6168d69124222f4a754bc58d722f1469e8389076e2244a9f95291fb934f60b986b9030a099cabf4bc5857a34f25d8c75d279d14de7a78b7102fe05a435085372e8e49da29bcf4f16e205fc0b486a10b82124c35c8537178a0f0c5d883fd24f92f162e0817f02d21a8424986b90a6e2dc424b811104ce0af45e28f1982e61d941b84bc58d42170469e8bc5279e1d7459e4bc5985a0ccc6b445378f920af429b4b71892e05fc0b486a10222124c06c8f4f1bfa1f2415c86b924ee2dc41e183bd1e312dc695380d924ee062c95c82bf0566063c8b48b7102e61d941b880a52b8603bc3cd805d0e76482c1768b3296e32dc45e24f4f892e1c9278cd6211e321d749e78f089e335884195875d279e30b229bcf4f16fd125e0bf84972b7e0ffc29b4d4fa8ae140c6a74d67ab7e1f1c1c385cb0d42140c15e818502e20924b5b92111b7e22646e4487f899a16ca29bd5bf024e05a4350887f0a6e359c78c92cf24ee344c8e783fd2572063c8b4977521a2053c1008ba69e33359c2e581272b7e1f1c29b95352e96) (ReplayFast.packedGroup 6 0x10c4b684825868252ba3f0d325101d1b060998e8e8bfb17f409986c11d1d17f609980bd1d1e0c2c2fe47df8b820df449a46c38b8221c2360ced11d86502c76945fd8bfa199628c8e7c8bfb124c2a7858f2dba1c547688ed31cda17041bc87de8a9f163c2e581392e190c2e0c685cb0b1e048cb6e96b50c820c2a2a2c0730a371fbc412451982e6203a261c66f286d02f609980bd02a5128e41c87fa891f13c43f040bd817a123c5f444918a5a22cc98f934312164e42236c66b0e9d02fe3b2972706e21a7424840bda7ce123ca2b8aa88013139c35084870b8217540b5875d10e2535448d8925124215142a6854f0a32146c44f846d113a22f43a684c30d861b0425084a30cca02f405f85fd006600229e4c39d288511569e48454a8534a2424f9120a83f507c97753e7a8524f9c24785c7289254d45eb5475886a1c1aa24cbdb287f1704b6092eea853123c5f2541f89e2248a9f3c48f17b14f6639896c285f70bec2b953af8e3238429bbc5ff0dc54dce2c582c0a68f5c7c76b532d8aa24d9a993c591087213fc23d52df88124f62575caeb0e322bc2202c1dd080a20fa800c5bd0cd254cc9f8931f0aa2242c800448fae46123a96bc5c7264d1df627f84390b22540c3be5083844a0d3a7b6c7f90fd9123e0cf848e9eab10d42a04f278e761e4a247c48f1d293c8e2068715259d123e58c848f0d423a42247d457091e5be4791814b029e3a4474396e51d193c8ea2b85c10b123c8c3ae96d71ad13c8e7918f272dc63c7a6b4c773279e24847b692d71ea9123ea2b8589070e140c6b4814f1d223a1c7458669091d35a624985c728ae162c84183870a0613840c48d691d223a1c7458669090e10d4a24926f0d920d3c15a8e08a10740444589083259b010ca6d52b78f9656fa959d34702cd493e1929528a3fb22f481bc731064a1d42813c66925bd3cfe3198678984f139c6134a778b8229da775c39d072a3c52753c2d3009a0dfa3bac7190ee937f639c879a9ab3140498a4d5189ce0304ab84bc589ce03040c894752ae126763738c3311af05c42d946d9914a22ca35ec74f275e1bf2236c487113e21d42a6936682a704cc0a944638abe4c1a08ac5ff022910ce4868c2e82a73a3c0cf8be2826704cc23685c72a6a537c0a9971d06860c7c6ac85c70f8e17540bf811108664d042318f3f164219ac2bd86bd0d4254a49e788d70e621d747754463ab663b14a948ed6886717542198d5108c615ec35e96e311ae3a9a35ecedf22ae3a0a231cecb1d3a39ec2c29156886756cc75085851d8a5b0c76b41538b8e54d40a942e9a4e619bc7cc422983e210fc32d84de82a735642e385930bd6537c3e385d7092608a40bf8111023a048c09082e90866054c03f846308ee3b941fe8bc50d7a1b6492482af133a008a36cc5d5092626ec79f959b0cd640dc813836903dd1af692486d8886708a40bf81230b260484174816509264adc2c98165026e171c0a39249283d0ba60bf81231ab227e409081110452537c3e385c70b2617ac2eb818b09261a046fe815305d2492435e80ff055e143c04a88bb0882015c5e284332d0a17fc30081852be250fa219c5d51aa23cfc81b86a11dbe3a0c1d48432978b2f140c285ab0ae510ce76f8ec91d0610cc7525037a38e49bc0fa9206978b5d8c39f88ef8bfe23ba35ec6d900ee2c92174c6810e4a175424986b913761af46a883fd01fe025479f959b2ede2f1495992e7249e0ba4a8e4dfda9be1f1c114817f024604843408d590222171c2c985eb0316124c0b281371bfa492436c83fd055e0af481b850f22c626743ed46d98242048c08e81112e761b641d78ed89bfb1a042ea84930d7226ec35e8d511e7e566cbb8976c933b06dc4ce89cb13d247f44f242299ab2537c3e3817f04520ae404780670222124c0b487250baa1ae435e83fd0566089cacd8dfd2e0e2f1495992e707565472772c60d0c2e1cfcb7a42299ab205fc4fc8121023a044424981690b8e164c2f584e129be1f1c0c58165026e3b949a092cd0cee0ae4114531b8c2e184c20596ae8453124c35c86bd0fc60ff4109959b164208a42de88f3030a4c7c0b88b712cea484474152cd826e048498d96971b253b962c98165026e04842e38ee522d2364c95cc6070c1e19e28b4c6050c1a19e2772d31b0b26059409b812129be1f1c2e385eb057e0acc95c850e978b3b2c5e28ee51d3935662e395352ad6048408e8111067e4d9409c859302ca171c2f594df0f8e1754249916907fa03fc2a98057012a11dc96686b9058a1af41498f3f2b3619ac6ac52cd836e492415787db0c1a07b236cced71d8a3b642e086d8a57705c42d5813906325bd448c87daa2d3164ca6f956b023a04e419f916902c94ae60c28171264a40dc8b1516987fa08442a951638c1a1024309840b2d413cfe69b8d2f11ae34e26acd2b3031e458a6a8c6690cd635446ab88d71ab137f6334951f1d3a235c75246bd8d7a3b5a6b6c66f1d3d34f6303860f0cf511b669e846d026635b476883e914121c9424995670d4237f40bf81111e7e0c7c19f8ec31e2e39b279fc40124fa0f0c79f4ee9865239b26b6c46d1a7a04cc76883e914121704ab386a11dd20c7c19f953f1ada05fa774c40107123ba27cdc57b29193cfe73683291a6134f669e8ed09adb0444a948ec29a7b11b40998d3d067e0c7c2e0817f0222)) (q (ReplayFast.packedGroup 6 0x164c58d85eb0b0a138427d8b25163e19a421a83cf1642145c22c812b02722c542a0c731064a223222cc7190b7e10d42c285410e9e0c7c0b081650222019c5b8870d08b115062df85851216244498f934316e24edc088806702bd0f3e2c985eb09c216140918541063e0c949b08b1483cf067c0998d410e4a1d5c9d585c50a12582c62d8be117b652442ab855d0e322f9433489a3063e0cbc1f783cf064a2f5c0f38bd4879f16fc28b887112362494a6988b5090a53f20f3c5c50bb61d941e7817303ce16cca6892b509161224a4749a38e3216fc3a794371216103498f84b316e216bca0b47578266067c6a087250baa2f744d18eab0b8e515c2c985170e323abc74c85eb0cd2140c75484350eae5ab455a8e668eaf138474c86691a561a0419787572b3603f41589167018238326a0c3870b16170c27085090a06142c5ee89f113463abc7548e9902460c7c6a04d47901e163c091818d02e205bc2128023261253126a0c6691ea92dde24294d2967f537c1a447e78fce1d3a596c5bf10e12b8e5718f850cde3572571c66b0cd2353255ac731064a04c444649f58b8a13ecb5f872a934b13ec2f549a38af616147558e99114f142c1c343cb88464b3a0f3c73b088a0f2c2c9960b02722cc40b281610636079cb2643cb974e0f2c62d8aa888670e0421996fe8d871604aa244c38e06229c2634443844a1a0220fd447026e4cfa160cab109d62ad2099c1a3058102f62788934801302f4b8e81330582002474642c1801202f426185930b8e17ac24986c305820c7c1928e6b031a048c4d189f0858302f4b8e82c10012130c2e3841f2a6a3b2474e943f1cf5107e0048ec485d3161481342c185d202f426185930b8e110c1c0818d02460b04b5a841f298e1c8c3f0c619288d110e00484c30b8e4d0459042e98d86002405e84c30b26171c2f58133092617541a389a50d0227c43f0850305d224f48078e6b1d3a3adc39881310b0a110a174c7251ad64d1c17449f1831a50ec091803f02b9269609986c3068e02f426185930b8e17ac9a087e1031a048c4d1c46b02b924ee16483d305951b0e24984c30b8e02f42c9813912765c3400486c32d5a2c82361c4930986171c05e8593027224ecb8680090bd61b0c2818b208d8724ec05e84c30b26171c340849302725c3400497230d863b242e086a1127a3a74a0f8e7a927b19a45bb46c38e4a3cf46b58fe11f924d1c7cc86c30cde1704243891b2056534a49dc0bd0986164c2e385eb02725b9c9a087e180122c8236cc3af2cb1002600480bd0986537c09987ca8d7b1b643f04089881e1f82004c1330a4a130c05e80092df2164c2e385eb09c22c642858e91126a3a1a004c4c3017a164c2e385eb0112002438c857b0a2e1754a8e8ed716521cc419281310a16140c7528ebf0cd2110e21a888c801302f426185930b8e17ac2708443126a02240048325162a142c7324009898602f42c985c70bd6138422189350d7a24ec58d85032e4639e44fa8e9b13e2002249dc4430d7a1a8404484c30b7a15ec28b85c726825b1c49d8b2d0e621de41bc8b16927705ccb648b148d7b02f426185930b8e17ac2708443126a2ca42858ea48887130c05e85930b8e17ac0448ed70af62c9428584431d424fe473f44438b8e05ccb648e6e8113130c05e857b0a4a164c2e385eb09c204e4b4680890e324d1c5948a0f0a163a94b87900102225b7c0af40898e76130c05e81390b26171c2eb8089063e05840b292bb0309022605e84c30b26171c2f584e1011224d495886a1027215ec3ab86bd088624ec1a096ad02c22cec0888bb0927702f426185930b8e17ac57289a3134a35040048d4e88871af404480bd0986171c95885250e4a1cec2c985eb0bae124c0b98765079e534449d83412026110c816493b89c21a842bd8757126a34a235ec0bd0986164c2e385eb09c215ec04492b10d421d5c9a095152d8e1af449d47578cd61d5a49dc93b127a2b8c0048ae88d7b1a8439d83cf29a21afc35e866b15bd022626180bd0272164c59f831f065e059459280891a652cfe9c880bd0986171c958857b0b264ec4750945527f2351cb568b3ea7631cec09c857b0b26171c2f584e1079e534435f8ea128aa103cb6187e10aa222b4459889f26864d9c22b806702ca0d0457785031ac94e4626185c726822c92958c5930bd6138476b89351d4a4d0459449358b7a103c248c66909211f862bd85bd0a591d5e9d887568e7b0d0469840bf817e16ca332c40f1e1110ee39e843a81eb03d4098816b0742534c0c884852e7117f631e84288923161424844c389862c8a2a7c59502460e04b70818d080e1f82261c0bd0bfa1b04261854f063e0c94bad93288a9f02f404585950266124c185817f022204847688ec3113a17045b895290a2e3ae44568731090e39b4a6989351cf9130e2fe86c1017a124c2a78f9709860c7c192832f1a6252bc0908ed11d3e1c9476186651cda10acab3840f079e0fbc95844c39f2e04cc26181111da23b0c33295290e6224d473644c389864dee76187191da120969bd83f889873e5c05e8ec3104a130a48ec7310ef1130e2de8e9f1a62103c2614825904a3b4474f93d91cd919967688e9f27f239f22a7c4930b1e5b742a787151da23a7c73686650b0a1cc4192891d0d854a462079290926b1f4c1af489d88721404b774431abda) (q (ReplayFast.packedGroup 6 0x42f48e081f72405430e33493dca05b16e4bac502b824605727e4c55d29493c7e33593c09d9748b4b694eb78c7a4df25eccbd90666349a6a7d4571a9d3a7695980a9048d3a2e192833117e130b62078c2c9a9f1424a9685af01cd14ee021853a872b0e546a74e799d6a52d47654e698cd24f2a718c72f2789363602089ba9ad313f4a584d51865e0cc45d34b77905607124d1c39d2c8d2236af4870290eb00246054867adfe430a432c66b0e05217621c9344884706ec0dc836a86b70104ba5415182663a5442e815108460d6a0a8d60b02a1218e246817d28c5115e21a84e308ad21760998e8902a2177c00448518cd2121ca3a482189ce3d9240fc13107564dfa261c63d0c7622c2242c4eb086a030436484c28847108c0998e948847108c3568423090a207c2df851702a2316c2c58509275617142c481331042052c9a788ad1cee1d74a69934b279d208638c85bf0a2e268c3348f1f0eba05fc088934f1f9235a240fc1331d2112160a8842318b6162c24248158c7a1ad2360c75b0e5e5bea248c58906561cc4446448582663a32211c13303420024744430b874a38c20a8c1510616205436084230d5a207c35d95670b9a280c73e8ec310421d7428b85bf02224f3c3ab869f115a534c24284b7097213842838ecd081a124474f481f863e0cfc761881d1cd91b06099830b0d823ab240ac13306163a3a409c6090d690c2e18588130d5a054421185cd0b76160440f85950116141c15b82bd057e218c40a94c1265204442b781390eae2174240931f1a4a3984330890b2781205638c808b057e141c2e6831f067e205442889a290c739ec7628e111b4206460b5875d0321207e409881f2db217340bf811110ba39e427a8e7e90bb1d5c45685170b761d74a6984852055214639895d2903f05441858813084616ec2c08e9d103e178c46788f71d8a19a415e87050d463682410c85d2829207e74e84f51d8920763989734902b16542dd85812a52117c3618111081a13849d14813861616040a8817f0222048c09088130b2a022c44e881d103e0544185817f02460484409808b0b2a227440e85bb0b023aac75b84e50bc620544669329117a04e473593e1057e34ba40ec5bb0b021c647558eb709ca178c464889f2e3e354415b93ae902705fc0888133104250c4409881c904305440bf81230b76160474e8eab09de178c46788f72a223b1240fd4310eae138498f96ef121615bc994831f067e1d443988e6709ca39a240ece9909ea3aba40ac31f067e1b0c3988e6a902713cc504474f925e22f43a64483813622d42f1852d09c253ea211c5cd031a5c5cb5a8d47084656b2185c30b09061ab60b9952c89070c2c2e685bb02a204cc4f689ef1cee351c3ae8e8d0a2e05fc088875720562ddc456430b8b7616040a881330616146474496f91d1a4c847438595011605fc0888121286222742728e8a861716ec2c0815102660c2c7448e771d1a125446585e309e63a42185c5bb2e2e163c38a8e89061657dc74389f1027213bc18f8e630e621b0a0a8c13309061b040a881732a5a3ab2241c1510266068424145d5a8861ab43ab448382e654b45ee8a0909e65b64241435b82662f620a8c15117c60544816835b17ad14de2d7818486b716ec3ae816b056e0af45f28bcf177206461d2822d06f61a8c1ad88670eed054e30a86b482a3068481681531d5a363473e875d02d617342ea81512ace3b0c28b85bf02fe04443ab93cf115a4c7c34f8875121612143a784b71d9a141c3348e9e82a339f4766817f0222049c08f8191103a207c4108865102a21440a880670a6e040415b82bd09fa384cba28da31d7208b406086c9050d14de73e875d140a280c15e8da306f6034429b419182fe047c09381111cfa1d740968191256e019c0a8881310c60af46d1837b25614ade73e816b02020adc27e8e132e8a527c75c41919cfa05ac5028a03017606440689744a5630adc29b516786f61dda816c13317b204cc0d08e8e82a740b40a985810b8204cc50484f30bc6232c38f81a1057a5d3a816c13317b206840a947dd80be1f72815d431279e1384998500f8e5e1d6c80750278f921002809d2df2e25403e22f86c309325d42800d4b92a593f26456869f29a6121425b4f998af6544a05ec71901793d562c296c29e7b1afc4fa4f23805607125bacb7516b2103c5b240e781ce12ca732c509070d35ae38c88709a9f0e6470e4d4d891213f425b4d418c624fa25b8c1112a512ad602e80ee8d7b103c35e81e68e1b1284791877283cf138ca5b41e383c61cec1ec831a826704cc0d1819f079e062c09981e70346067c55a839d0e5e4f2449788bd0e1a5ba4b798a051d5a2f8c6a395671d8615ec2df875107e20faa386c3e90266079c0d1819f156a1c342c992d6956b3ad45958ed32c162faa488c1110eaf16fc5b8470da79224b438f931f03ce04cc1f4870d256e1d5c2df871916e221c40cf811117ae05cca0a4757833e2f82386c19f17b91166a08946483cf04cc0d1819f03ce0f3e7598b291da2582c5f441e7833e068c099818b03ce5ba4b798a051d5a2f8c6a3937b1d8615ec2df83cf1cda1cc419290372a52242c088871f282a21c40b98e7c879f068c0f3818b2dd25bcc50281331d5a067c5f18d4726f61c941f487d306be39f41bc92ac83cf067c09985d503ce2c7455493ab0b8a) (ReplayFast.packedGroup 6 0xc943988c9b192614ac294852708bd5c7e70f8c9aa97b52f4baf524f94f6283264fcc872b46326c64c924f192531be49596e4872b0e54b8f8c9f071a31bab8fc38b072631c29add35b016d5c6e228961cae2b19b45ab56f99ede103c7ad491f95c634d47df866d1f0d0e561c7839480b3171ca1a859302465c5caa6891f2876045438584fb00b15b9e3368ea2acb7027c9a35447893e58729a3c25f0c56596a409c5ff1025107eb7c8e9280b3171c2c9818d260e553448f80590c32107a791c137288d18be3178f229c3f1c646494919a68e3b52092c1232a9a186409c96e726ca048cae38125068224640af4e1d9c4631cc1d08e1e85df0d6413882ef1c395c4e09c813507bd5c3e5908b270e322ca243fc19310fd4cd61af94b72b8a1e4a329c653266a1a0294cd29919964a543759296a5334a6494f86f92549210692e91b903ea47ea083c13502ca210407c8106ae1b002471f4b358e5e1d3c59a570bae161d243a292a0ae174ab43a392a2ae0f08040fd9182adf7086c9ae56f38f663942b77c02302f65d32986c3c30e760fcc9868794addb176c1e1873b0ae616a43ca53e9881e4fa2b74c1572dd14fb6015963727da419ab74c03b044603e4bba56e58c56097cb0956e3826a4f4ab70c8f10eff227c40c93670aa21dfab6fc6a70d4237b24d2c5c513495b761dd84008edf084c3b7548f8aba4ef2a39c57f09de29dca2cc5f52b614e6e32886e10c0219ea2cec75b28e5130636684870982582219cc3390b620a7a264c55109911346a2c861c8707164c0a085d70e760f6c14f859d291e0e0c2d585eb0ae613449cd56d380c607b2a1ac59328695b4603f87daad93050497e407f826e01fc99156c3a55246e4129922aa9ef53dc3cd56c18eb61e843bf54b189ca56c4a5888c8ad7f091c1dc8248a7434e84434429d853a195c9ba56398d1258e2b5cc499089e104ab5bc5930be11ade12686b6ad5f1bbc25f84f688c31184340443b8272165421d42358d1208d2186c30d03de01842b956a1a602290454687b715155926b2481c4ad0f0fec16441338f6e04cab42c15702fd59d661c8c370f3e30d2ab7d56f0f521ed45c5566580260034048510ba336442c130825721c159663779650ac8f18bc01a81c4aabb00b4aae806eac57028c1fb80c71012211ab10c627038906ce17581b2ac1f07740028232abeb1e949d845e98b2217a296fc59525be008c03f847a917f0f1445f4d4f8a12353ca96817f0b5e010c2594d4f9cca353aaf8c111283d57963509702ab9f03b4a0d549b8a06526aae6c7db03013516b8b818d0c82048c2e5858f02ba35141c355c78b1e153c6a395f6a85f048ca175575add22c62557d575155d56d68568451252556ce69b8d351a6634e4b528d2e9e1f3c3c78955ad91de0c22225c4870a2e112a6bccd790f7e1ed46bd4d799af21ee46bf55719a1a1e8c685555dacca070aaa2c5812b8d550e052824a9e1f1ed43d98f0e9e971ee47a545fb87aa05e4a3b93110ae20a8c0ce41b39b96214cb1b85fb036554f6b078412aa77007c00e80131b7154ce2bd85811d8511762c086691ffe11743a640d5aa5603544e689cb004527964f389e501c23812a94c03d039d547e05282429137226caf2866f1d4154763cd87c8824b163c092970aaa273b6c3de95b907923a4aa88c04b2a1b009c03755038c42193422986f90ce5540631282d30826220c41b54fd8d3609229a1c15d02ca04842b2856b026e4d0aa7dc5dd02da4d12a73c12102fd131644f8819098953563e395bea9a70cfc9b2532d9032227c366932d0efd53363d4879f1da1110626b84db088203baa63c65b057a0afcae1801303d953160b68198a97f1ccc17a54b78d360912a58c5d10b7252faa57c7330f6224a2a54c39b2a15207e3988329103d5296ae68348a8d71cec3cd44c5898e13142a8946aa93f0d7c39d824b0d361e4aa4dc0dd2d7216842d284d90ade0652a49c33f2651523e09a819aa91b1d943c942318d1609e411842a585fe0a92a3ac61105c551960b98538a8c71144209422f814608ba152c2a5041607a234ec69d048d51860b28057042207b2a2ac7c7080151260a18316a6d303ac9b4543f802e007407751678b761ee48b35437ab9e0d22658c4e72ae1268e4d18cb0a5df1eec977541f8aee5572296c5770a593e5e2c08f969fc7129c7f154178af25a1aa05c5952dc130ce34e8c32a7f31614a6647ad8f5a57d26dcc1891b714fa62bc9460a7cf1ceca73481188462042977c5c125dd4f7640a84b2a7b3524c3cc53cb8cb60d9a9e4c21305914f1632d86e2a76f00840088128a7631d6c3bb538d8a4614841704f7f8a0e4e327bdcf7f0f723dea9d7cb810f722e1a21fc43f09b14e8e9d18edf0f723b629d1c7ad0f463b5a9c8d391187e1ee462253918f5a1e8c61e537f864e23629b4c4892e354d8600c801f081203bc26c532d89ca4cb20b1c08f02c52176280885ca4d749ac228927481a7140406941638b2a56040b14ee1874a3b829a7c7152e2e5be29a5d52f1b314d1628f950088db0cbc2365343a64a16ca99fc4b9096a1224289491992320252783cf071ce514b62db852ca2cf1d743519166a663047c093890d0aa54c262ec9368a5af03045b752b78ada019246ec88311b94ace38c874ca563122427c94caa45b1cec1e18798a38327b44f79324a17b)))) (q (q (ReplayFast.packedGroup 6 0x3745938595026a4ce406e8b1b079a0c5409a933901ba1eb43af8b168f5b0c54397858f026a4ce406e90c128460e245918b210b6e1eb45924751a8460f0409a933901ba2c6218ac751062a3a5ca0188ec862b0c542ca8135267203744a280e30706508c50c8a130fb60fec35448ed8ea20c5409a933901ba2514071838313da41023a8c3e9062a165409a933901ba25140718383284605b422e87db0d52057c0428023021e0bdcb75445d826a4ce406e8942862b49a495a813526720374594813526720374593942307920f94a0187510b760c549a78e871cc61cc422e8e90862b04d499c80dd162e2c541bc875d0e620c9418a88ec8ea34304a1183891d3e3a3c73e8e6d1d9e3b442c283790e620c941fc887b117a1d4438a97172acd4ad6a1183c9218249bc7678ed10f6e3a3a937d5130f6a3a543e18edaa4d304d499c80dd165541063ed96eaa05f1d7c74150258e321cbcaa340898a6202243a881111d3e0c7c2c986a89fbf04b42aa4fd5915a227c0f34f7daada4f627bdc5c509f612ca7aac7b1073640b279ccc5b2a2e157c82187ca9dc7537c0aa87ca898316e427284c080b30164b8b4e6787fa48aa71bc5cd10b538cea4e81649c3f1e74a6f41818b9a05b4a5681809bfb351c2a7943a99c3134c3724cdf8b9a14dc25c4cd7aafe54d2655caef15e61e845784c9fad9e288a63ac1bb036e0c4a5b8c7a70f5235c2598c62528c519560bc876507aa0dc22b3c64f0d1609d4b0745619b96240440d85f910d111962b3855b0ade158432a822708ca19f254cc2250cf9295e52b84f109c6391a52bce3709ce38ca49dc93b230e07fc85e493b837a081485e4935805a410243fc1eb1cba37f2412d2ab245609d48fd47e187ba03b43cd85ad0b62137c2b7819c8f1716fc38c92f48e172e243d18b7a8d97023c99145419ef61ed43df8f7c870704dca43415580fa055459343158e2a0ba6b8b970e80fb0c5403e948302da0164b8b971f05d10166a1a85050b261c94ad5812300b21864aa642e98b265c9c18a94350b8e01f42829535290605b422f85b102fe04841c1868122d20ba222fcc9b06f232221c1d0bb25410ba695c8225044e05949a1848d29390496311823280fb0c5403e812507ca323a092c2e9062a01f4b9385db024a117a174c31500fa0554b938325191e399c2948382824b537c3ce85c7286a164c28e930702465c5caa687e10e2a0604385816d024a0ba222fc45f062a01f4b9394df0f3a15041bc8c8f1d56508c38c85bf07122094438454188be0c5403e815529be1f1c3ce8593196e3ce4294838305923b8c18c85338e622dc222fc07d1d650c56b93813302aa2ca2174ccb719d233946528cd107160de419286690fcd01f6b8e94df0f3a177c004849302aa5c9ca1a87c70b26171c17484ff062a1c9403e82c90d0214a470f86830a660484215845e8a67387c24993a728b6117e9658c8d081e324a03ec7250f3a150403e97390a660c6422f81392e260e5470f90bb2569117e0af822302c10c6609a86a90446057a03ec725092613843ce85db02220484215807d0632508c09a878b26721e2443f86070c2a1acc4ff8719205e4094350840f14ad0c66365845e80fb047409081390e765a341a0831902ca01f492480228a43148417146cb85ce327a2a0c49309c214a41568b3108be5b1419285410222327a2a0c2ad0d721b7429497390a82088c365939f09be16bc0c146cb8dba0a5ca5e4541a17649ba18ac2e929be1e742ef80090b26171c507878b19350ba6a6f879d0bbe002424981552e4e1f1c2e394350a1e0ba418a82e72dd604443ce885b193d0c5618a854102da0a7c7374541862a537c3ce85df0012325a18ac1551642537c3ce85df00120c5464d816d053e39ca18ac57b29be1f1cb93815505d2124ca1a850f0f3a1a8438c831507ca05b414f96eb022252243ae8e60862b1c64a6f87c72e4e055424994350a1e1e742ef8009190e545449d8c49191211b418a92ee85d3537c3ce85df001204d409c8c87026a537c3ce85df0012324c3988325026a0024b9a8c9a82ab5c9ca1a84e129be1f1c3ce859301fa03fcb0594570a06529c63a812b02725c740aa81510a82117c192873105d1117e6538ca3195e32ac38c893485d305441748cd719ee3d5468342e982a2117c67c8cd50d420ba222fc15108be5cd466d445f88be24d22a0ccd119be33846728ca50b0a19a421a85d10a2e15020aac59329be1f1cb8e85c70f3a50d427080ff2c16515c28180fd294e31d47588155063e05740888fd51da9055609b817f022204840aa842b0e4a2a643658fa51fbe2464207926895332a6c54c8d9298eb57dc0af811118ea3b547588fd58d963f547d48fe5086a15e42de9427282d1b2e75186a11d8e1704365950e98eb054464b8c8f19361a84b9688f30e0a1c04334868319a60ad43648c74ae5b4c7c3ab8c92ae4f50d4a6f87c70f3a5cb407e94a72e4e3a4a3f0d40b0b264c1c1c087e12a995ce63408225044e057202cc59300b15cb6a6f87c71631593602b964c9e4704d40ca4059831a048c02c84251e46057ab95ce931d120024645478b8bb605b4a118135032a038c3c580e92dea5732b93c15119155c9654a899102662a4ab90cdfb1bf204cc63251c197022b540998b828a530f74a1145279306284409991c088bf107c0a88f07193e) (q (ReplayFast.packedGroup 6 0x2c06b49c5873e47821a0c79d138a0d04a6f834a967f37bc6f887b31bd92c7e6ea8dd70f66374a581cdb31b6a1ecc73749c59b4e2c7c4e28e0313ff1e9c6fd49c5942636644e28d81163e1e7439d94f91bd627fc58149fb97961ecc5e349c593f627141a0826f05892ad663487b318c927164e2879d156a1e7458f96b31bd52c7e3d98da4956b5acc6f449fb93f6369c4ffc9c51b521e74adf83411a221ecc6f695212a2e374c33789ff09c228024ffc43500ea36724fdcb01138f2c0c3d98afe938b284c6cc833f0f3a27fc39d83c30f2a16c44e28da30f3a1cec1e187950b620a7c19f87b52ab527166fa8bcb053e271a1a0c9fb138a0cf46cc83412d922c7a1a0c9c5067a0d046cc8ab50f6e067c5e549f7833e36624e2c9f71c3e271258fcc670f6e31a2509ca131bf61f046ff4a138f6e284a55acdff14271eec6fc49f7938a1e74adf9436938b27146f98df50f6e284a4e2cab513ee36641a18bcb138a271e0d08c68938b03644e289c727fe2c0a55ac7bd1427561c6cc49fbab0e27ea4ffc9ff142637dc3cf8df494271ed43d48e0293ff37cca7f8dfe93f727ec3ce8b3f1b320d044ff87b70f562f2c6cc819f1c060f6c6344a018b8e17ba4ffcd99179227fc70087a51bfd27fe1ed89e893f736644fb87bd0f6e37ca4fbcdf50f8637fa4f9c19f179127a60cf8c6693cf126c9dc49e584e6013c40d89cd8186202441e4441888203ca4e5cbdd0d4e2fa2405c2952c7500a60a6802900e11bbe325867311b6372c13a82d28d9f1bbc32784bf018e1b3c462880a91db06c4051804b0fa91eb60ff864d08a200b4314950105a61a94b1247a3806e4f420d9c1050365077e026864d03fe077a3c2c2131b5d1e0644587f500e11d4603887ed0fea220c46184130d4a19ca39ec22302ae0d3a354c03d2d3d166601f94da8a5f009c24d8b308993126c5a744c7a87610aa262c293156911763e08150862b3f54a0b42f7853e16c4a3d416381b6506a0afc7c10011035619f873b06350226860817f002e281450194ad1645005e0bf831502be005c4f982f6802f057c06a83e508ba05fc09181110112005c00e89ed13fe058c4f483790eba1c74505415f81aa500c22e815f02fe048c0888019003e28044f78a0d13ce058c2bb8731064a549a044c17f024652b4590817f295a022408885770b6e131427084e5163a1aa4206852f263e242c06a940302fe52b458a845d098e057c0918b272e1e40da262c17f0222057cb3e88cb263e507ca5681232e1d035606a84c488bb035409a8a190989057e09a942302be286422e44c782fe27b44f794ad163113160bf8a15142652b4595415fa4de508a06ac15f062a04d4a1180d5128627b44f983fb2651035618a817f01aa27dc17bd4ad163503560af877b05ee03543d18b2885ef16540bf81350bba022ca5696970c2e27bcb7a886d2b7903560af80d505ee16dc2bb808928460e2458c886d2c062c5458b87330ebe40b449484e1098d03560bf811d024204d499c80d501c252b458340d5803e27bc06a894482bf022418a87b1098a138427684e502be0bdc2bb85b7140e131e26396911289131e17b817f023a04840888135267202eca11838901c252b45838b1d0d9a1aa4206852f115a227c40c87830f0a166426444c58f62022418a817f023a048409a93390176508c17b967d1192131436684c7160e272c4e693c71c150bde0bf812305ed131e3d8967d119220641f483892d7a0f444f284c7278627aa263c5b70aee1dec39e80e10ebe27a2044c17f0112131a354c11d0242517496f431582fe022418a84c793fa27eca568b1e862b508c18a84c7079249ba263d42308bb554ca89431582fe048c0878111026a4ce405d9423071257ec464889f1032581c2cc831514320f1422e8edf2c12386222ec86d0ea238dc73c4315862a28342bf817f0246043cafd8135267202ec464889f086a13a426396070b320c5422e811d0242508c1c4873d0d511d46a5596091c091cf613796bd01c2279450994af13d91aa670b86cd1db91176294845d13961b24503445d941a05fca568b26862b05fc2748315141e2844a568b28862b05fc091811128620bde50089ff295a2c820afc9f713e6139474c81811635043e2db82f6811304d4860831502be4ce40718383140a280c3ed9423021e11741c48e6d0e663b44a20892f117a24b498f942f1d8616fc76795332ace3e649f0831f1a620574a25808f01123ab222ed4cd1d9d058e5078a110fb5057e18a815f0f52544ca11415f821e0c54a118135267250bc0af80dd07122c9c0b183251629058e59492691641057e09a933901ba2c6409a933901ba2c9c0b1815f026a4ce406e8b2082c70c54a11838902c61e04499809b0b0259f42f182f78b763b220b1d603062a1d6c817415f8b020c54397960308ba043c09a933901ba038c1c180ed162e251458a8b072a0a1f6c496892f117a2ca4b878f990e9a4f8418f8adf02be4c7c296415f8cc2103422681631635043e09a933901ba250c3a88315218223b43d683cd062a04d499c80e307064304a11838902da3a5c5028e7d0fb61d7c354815f1d9e0c7c17b873d285e043ca9980231c6202146b64e978f5a508c18a813526720374071838307123a5c354831f285e2c845948b2724d316048124e97928a1f6a476c7b10f563b3a3d6c1352672) (ReplayFast.packedGroup 6 0x1aca3c4c15514fa171ca7d8011004204a4a8c449193fa10d40aa85c70ba2007c00c910b0f0653ec53e878901e20f7497e855f0256535c3ce849112f225dc4ba897312d20de4b4d8719064a0e2c3f344918f3a255c4aa8b21128e19a42484789a67253142af878929ad442e0aa8937033e24e284cc1a512ed41360d28972a05f06944bc500f834624e279cc0db294d37fe0a887a7148537e62c693069bdf1c6451e453f8a7e55949674de38aee4c826ecc40708161734b514dd18bba147c6e84dd7ad5629426ead693221531a609a801f003231a26e8c5cd26351dae30986170ed6171ca7d475f87221d7a3c1c141003e0064b5e80f126711d7e3af86c50f05373e203840b0b9a12c26e2c7651b87175c2e3817326893706198872f1f3136b638f8b2c9b0317740bc93449afb1c642dd87b50b02403a6b6c06921953456110952898d3508c99c83c501e1318e1e1840098b7438c8808253222d2f2e729838d1e912efe6be87bf1aed2e3688c8749226d2cfe14993748d9f231442446878d0e1b3a58fc45300e52c0e991859527c5241e21a840f120d2ad63d996cc94ef127c8944a1384ca1aa210ec21d2e951b4634586d093ff1ae434686b50bfe18f446a86e286eb0dd41e28b06939309acb7d49c58f6602f24e1c5790cd24aca4dac033016d0f06b36884086eb0f0415f82bd06e90f061e083c51c0926be3cf90248ed304d4b9f437586ea0f1470c437582da0eec1e283c907120074a9683751c36381c3999441125a1c7c53b8e0c86eb386c3cf87a11ca90bd617a916f029e415a17ac14b0292423a00ec01d056e3602083c769048e1844170401d803a041c68882e704de075417a8bcb135e0dd41a591e486eb344408382f504de26bc1cf83ad1b5604ec1738b0b1b52531406e89b502f215a44cf876505460dd438882e0936b03d46e08dc31b8a36fc2dd873112c319ac55a42f59a22041c1c483c90776258417a89af864e2ee24b0c0f517763724097937f10b224bca558da885eb0f246d583891a22075408380f50e664f0c497885905ea04bc5dc401d820e344407a8961025e0c9c4e18731056e26bc0ea801d07120f241dd82f5139255844da401d856e26bc68881b9036e06ec00e89b51bde271200ec01d037650340bc83bb0ed1041e4d98d11026a54ac6c081d5020e27fc50989b1278d2ad62769544942703d43408d1507fe48224ffc1352a560b9cb2994a6820f34444ff81352a5636040ea80f505ce4ca43408d15020e164c4d8927523d21f241e48bca93ff0ca46d34107936204d4083816093f71b143bf49f7802e2ee24e3c43509d61b14ac89604923b37e40048dde8923145c2484899867e532244ac0431129205e9fc892e8e970a6c163459b89ce1a843ad95f50d8a1dfc48d41638b36058a365cb0115f6002442d8ac2868304d4b6d41639baa058c2ef80f5218231740048dcd2c162be20b1c59b1ba6166c57c859b1bae166c1a08d9902c6373462d8dd508ba31747328dd10aea545c07a87191e721f2c6dd9403165a36b48fe892082c7166c1a08d9901ea375c350874b11323174a4d8dcf09ce058c6c086c90d961c0447888f3113e206438f936725de15446dd96c12b060f546ec41638b36226462e874b1bae0d046cc940d02c636ec6d692ef1236206440b8dd9115b0f7497248998b362efc1a089f68e97166c57c471b8af61c6448e46cb89ce03d405d80db2e0636022cdd45715e915b60998b8c8683366c8608591275603d41a08c6918be171ca6b85c12d8e319c63296c50f8e3184635889928de1d6c631892d0e32166a1a0d3ab0682515c57d43418bbe03d4a2b81e380122c0207ac1e301ea1e7c4ff40f581ea36aa0f1c0f51c0237e43d08dfe81eb03d45098d9881eb03d46b683410f3a078c6ff8df91602545ca9095bf0d72378458f8b3f0d42103c9338daf28b61b2c8b88bc883c7271c6b6879d2a2e5484adf856d163e2cfc20781e313f61c6c15f86808e370d046b6879d2a2e5484adf86cb01ea499415f8d148d9736bca2d815c83c735b43ce9521163e56fc59f95170ada103c07a8341057e34443408d1500d2482a07acd6d0f3a03d40f196b31601078e07a8d6d03c6164c5e483410f3a1b2c6d983271a220afc58046cb8abe1574bb983c32eca0c6c3b182952789078ea708d6c81eb35b43ce94d70d9603d46b683410aba157c2c989fb06560ccc5818d112ee60f0c0f1831b0ec6079437146cb81ea35b45858ab50e8a1d243ce95bf06821b743658b030e765dcc1e185a32ad24ef42f782c50abe134c18d82130e4a2d0a365cd6d0f3a0caca6f89fa8adb378c3d98dde81eb35b45858ab50e961d143a4879d2b7e2cfc28b8341285a48b4581832b065227ec688939d2d6e0afc2d185b50b8a13843c985710ada4ff47e486cb0222019c58f850f0a621c6c4568de301ea36f2816c55d0f253f562e2939c9dbf5acc3714edd8d1a4ddca4b4e97ab42558a73cc28d2a3d37ce2df8df29c3f0efc81a4e03825e4dfa6fdc09f015d0c5e17183169bef0edc2004d6d9ada36a222ac8a30e861152598c02d166137d684c907f04f641326f9c5790a6137c6b8390749b6b368c6da8bb89bdf07541cf91d706ae47c24e2c1d5138937b61538e5c9bd70bfc72e4db58342315a6d7c04308550d066d483411adb369c3da8da2979707acb2981e90c1a))) (q (ReplayFast.packedGroup 6 0x1834a3c86e913c64bca361c6130c1a1f2437194d088c7118c6c2434194ea0d046fc8a7a898313944a643419bf2130453a89fd068225e44b986ad12e21394b6c4341898221b44be8a7513fa1d6450f8a850e620cac2dd86c309ca0d023acc4c114ea21b44be89fd0b6e1604b6b8531263e242c46592ff2eaa1ab450e44c192fa29d403a89fd12d6130451b85bb1bf228bc0b6886d142e1cc419586c31f36139408894151459130603a8a75098228bc38c8a3689831c542038788802f260c03a801714521f9c4bb43d1879a3b9200bd72f133625f42ef89fd0c26185c30686050fbe36043e6875912ba267c00b887113be0e6c35684c0802f29d439786170c0a1c844fe801707a221c44ea43d19eaa0d063568a68802f25f453a871912d206941a0801712c50d061e892e5068224da4cfca7512ba185c30287210bbe266c3e6897d147a291c38c8969139e0f44972894892bb266c50a47df933617344ae8a7513fa1cbc4cf87df148e3d5443889e08fbf25f44fe8a750b02267cbaa88c910321f7c2af94192885267e30b8a750c0a1c842ef899b0f9a17344be8a71147629a438c896913a621c61e892e5284621c24b4c9fd0c26183413786cd0dd24bca3efc99b0b9a1f7c4aeca4b14e625f44fe8a750b025d5446688bd12ba40dc1e68a268fbf17342da85a3133625f453a858113fa1cbc3ef8a3b147a291c27297550eb623244658929265a1c7c1c489cf144a4d2a3efca750e5e16d42d1897d0b0227f44b48a8514d21d6c27297551eaa24a446589d507121c7ca9787df137d25a653a83cd0bba3b9409a81a512f225a44b883251af9251e4a38a529337177c4cbd0430ae21f4ca3c4985930a267a4beca7500ea1e743e1897d14525a3c4c4d479130b15c4821497d94ea1ed403a8a3714ea1ea43da8aa10f3a4efa452c8a5130925de0d2896a92bf13942dc854b0aa2178ca519366914b06944af4817880e102c28485c5096515363b285db0816147c0b994e880eb01d453a4147828e264a225c71914fd01d6452844b12ee5a5440b8977114a112c03a89fd12fa26242a685810f3a184c30287c90d6606840b5897112d225e41d081310eba1a845e294b112c60f1c810454d931227f44be84ed0b02205c3ce8977114a112c0b580752d5606843e4897912e20f0c3ae86a1090e56a4a5888c90a9a408444f8d669313375c03a497d902e1e744bb897c902f25dc452844b2d2a205c4bb88a508965a044cb85812d3a27f4276816b0c2618144cd8dd90d6606844c48978933701d48b492dd1bae14324cbc9772d0225f622580750012375c535481792ee2294225897d2d2a5a044cb8009102d265e4bb89fd00ea112c45296952d0205ac2c096ab034225e452889898eba25c43509033296125f6225897714aa2294627844b114a25dc52a81a12d3525de225814700e925be4b786690cde26a24b7ca590cd6269a4aeca870e322a824a5ca810e322a524a3c71914bd229603a86bb12891e0e19f930c89832a3453884c115411d7e585931a8897260c3f3844a8dbf2dc45df444b8dbe4c1c22546df80ea0d442af8a1902da177428f844b0b964c6a225c021002204a40bf407593de01d422586df114a1d7c3e08a0508f21e0c4a38731064a29f44ac973516411e0e23c8783127122963af815f102e11e4532481792a63764535475f92aa11e454446df80ea27bc36f881710e216543af900e90e3069449b4817889616044f787c300ea27f40a88dd90fce205c438975509da29b2438c5810f8656c40d28970902f205c6fc904c902f232c38f87c30b6e35ac81747e78112260a3c7c4ed12a91b7e3f389ef00ea06943c786df12f11f9e22589ef0f8601d41a889fd06f216ec09981a50f1e1b7c4ba895f02da500c6e8897d0b3625c23c7c783201d1d7e00f80190bba04d4a1193390ebe3b923c4c58d2b391d7e1ee80f08dbf1654b5696f0892304d4994444b93de112c54589fd00ea42646fc8a830b2a2a4c545840b0c26185c28f861b08121834302968309da59f446488cb10321c7c3af8a9f0346264c0b6813528462a6c3c792ef0b9a29ba225c07528ae255a03aca0d0c2e186c30280750c2618344fe89ef0fa6112c24896830e4245a436f8a55151a416453f46df8c2e186c30280750c2618344fe89ef0fa6112c24896830e4245a436f8a5f0cd2493c97646df93fa27bc03a844b092213b47cb86170c361814309860d2d0616ec2f188cb0e3e493c438449194b22a4c5448a95150213a43e1967d0e3236b4465444b8b96112cb5a89668897069450240758bae0d4428f85c700ea112c0b6931a889701d42ef89ef089626445498a970f560024536819f12ea582c4aa444b80ea27bc4fe844b14ba2a7c4c987af0ebe24c445292f9033e29bc4bb960b12ad112e309860d00ea1b7c8b489ef13fa1f042258989133613ac33486c520d24b644c585091271112e4f78075089611740cf89fd126e19a427584350f8217442038593031a257459095ed0e5e145c40b444b8bbe057c526819f12de582c4a5407593de01d452e8a590f8205544b78a5d0b1229f452f8a53033e1c6459689891242500c45e9037143501d64f789fd086a12443c48a7d2e4a13ac3f392c9089611743348997131a01d44c5444b8ba22a6c4c98a8314de1d742e092ef02d6112a3f3c5c7080e102c30986052d62) (q (ReplayFast.packedGroup 6 0x5b049c786fc9d4f13ec2e285ee9c3f16fc3ad87a506621cbc38c93df1f311ba612f86e89757451c0fe914293d74624903825f21f50e561ca89eb17560e7c1d58cb297573b846504ba997562ea470f4e8198b6096412f91909c3f0cb41908bf2959b4b3c9a99372955f2abc56681a5033e2b4a566cb4703422b320bcc3d502f1352e37596509a7f18a401984129a7702940784bab9a762eac5d48bb49a7734fc69d832b1a9534fe1918ba91a7d381631f826b0d5212ac7024e1d943e1fb2702c26b10c226e410d84809bff189c10290669bf301340fb806e9bd71a2c13a82329bc717fc8064dd99f0a37343518f889baf176c2ec86e49ba3009c75346978d2e12da6e1c5c9261136062e4940e9afb18e410d867c8ec318e410d867a88b7223c22d43178f7235f20a1d5cb1b02321a09ec7610eca1cec09e922d0cb607b400a8143062d36b61cf8c7c86b34a1c1ac92469b030e841d28e0486b30d649154d7d89e6516474045238a4641d26b3c6a11ee5354685b881e8beb17d43b94c698f8e4e72627c5810aee3f925ecc00f01292f1609c9492977f0e341c98e608a47148c8fa41cf8082073a5b8c27304f647e25a9d3dd0d71148e1029182833b050406d819c8a43148c2904b2d89f6503a491c6a112464bba550c2a12a3d2a46173834c950f40240c7902294ff082c4bb4a7b866e29a642f883a854f196c15381f094cb15942ab816494c7195c31c867a94a700fc75b4a4b8c4e07e43268672937f11444df4a379b4e1c646d04a318d1a1b8a514c14f135127de0d281a313ee315a513c5ab0b3e0612512c04d2c5d13de026806e83b3013c13e81d886db104c1b684f69443173425b4a1f8ff202c250ec4bf143758c441e8809018d285e47e835b11612856325802b040a114cac59066940b0cb469a49e18bfe180437049dd8a3a5bda4edd20f25da07fc86a49d98032007c07749d58b9a039a4e9cb4f09e62d4a4e8c9d1225e4b1424e92d28993113c26449d193a24b8424d913e93a3126424f9132939f0294077497f87be3c9c1f1496b92d63b5476d87bb1d2525ae4b58e950f663a424b5c7c10f6e3b5a1c2c6e106ce0e124b1cec9081e3a92454c8a907bd0d9634582752c7e1c24119436386ca0d8a343c04f0d0d1d7e108875e8d0f0a0404f868682f305e4a794941a5ae2c4a411c5bb0b02208c4b5481792c625fc4e98817128125fe4b189db002e27844ee85c714fa5b1c4ea89c513a1258e4ec8941140a273c00b81a50346258c3b4897e940b25044ec8017140a25fc50a85012d2206844b14a159282005c20388d513a228144bf860d0c0a184c30d89db0c2e5a0c4ec89d3080e06844b1818d13aa493c4be4a059282005c06e837529891056228841493fb36a457f86a115f527be13d962a93d70e5470e49e380624d1a4efc0312cb526fe0169500926f1e9c49b476b80721daa4d4c0272c95035609c80d488bb0fa422e49a78e764cd24cfc6292d71267615b94c693371ebca54497d8b72378a134c269272525e6100862e92ef0a9c6f549738d1a234249ac06712691e8e31687a292d71e7ca3447e788161f9a4b4d163002d25765318016843b00f410e469d81561a72457c8af002d120e2bb8482929f169c95d49498d32267249bc4e720d1228e3df90c285830b0455c48658f822192448c79f112121c62de950e88db1f0423647e7a6c2005a3f0cd5117b11b661ce86d88fbf1c0caf4967c8f1f195c10a8e1f2cad1e1e2e685cb26f91dae31894e303851d7e02b880a8eb34ba48e8820521a50aa6154961e8dd31ba42e796e48dd300c424e80b28d8746ac8d2874323511aee8d281ff230119fe9d195511d9d17762728b6a8b3b56ec55b45698372003400f80a501ad147e0e589bb0c02003412444e9aa3e090c0bb81988983030c231c8010fed112e301940687cb0eec06e958287a31eec1cd859c832f1b743f0407d87ba1b740768f7d0fc21e1ca7b407588962a3200bc01700fa01d4008802128ca05fa03ec6bb032e01d428c807d14ea27f44ac895316421304b6c4341801229aa180d6831511065e356807480fb5c8c03a401780ea005c53a807d032e29046e18765149637fc4a4419780fa005c53a819702662a320cbc075002e29d46e18765032e0544099895880fb29d4980801702a2068c4a4407580ea27aa00bca7500fa01d4180896b0b12005c518898302da171c1a08a2906620f4414f8a3714fa285c3db8a2f0e6241dca9343d180ea0c044c180170ed628c21a0c98300ea005c1808a310b8e05b42ee851f0ebd0c06180801714090c0603e898314fa05e400880210b8e4cf20cbc7b70f562a8203ec9830bba04d403e81970602164c1e84301832e260c03e9603026a005c2ee8a7514822a443d583cd270228847728389064a15d42c78a7f204a2a320cbc98307ca01f64c1801714ea01d4518807d0b8e183409a85dd0b265bd430b873f0bd605b409a85dd0b265bd400f8019032e06541eb830101e203eca504093914624bc4e340179306005c04986bb18d2024e4be8a7500ea27f41a0809312d628ac4368a170e620cac2748a370b7655143348a3281270eecac184630682007c00c80f10022024c2ef8a7513fa183430282b305260abc33f893f12de144c3c781cd2179118e1dd856902f225f42ef8a752c1a118c4a78a7b0d8605e4b0689fd0c26) (ReplayFast.packedGroup 6 0x21ec53b84619d6a118415683e3250e3c84661839b18ed3c861ce83a91e41118680d901f08c2247e48f92a296eb34345ba8db1aa42035c15e82bf0d7236c49544b759a1a27f495486b905725dac7f2941d16e602648b149fdab7e507493b929326ea21ee4fe8b6110f6103c7d386a710f6103c0b149fd96ea1a8c4fe5375ab7e0ae4a0e8db1a4ee1a0494992a314ee247a686cd0d26ea36c45bf8b7911de1ae4157976b070a4aac3638e12a6eb34349548447057a4d829b9cc3327154d9e92e91b9108208043af90ac99fb33f43508ce2a6c32df45af86a116f1111e2238feb2b323eea686caaf1a1a165a6b3cd671eb934360a88c949a1334246865353a59e12ac1c34cc19982330a9a7d113269746841289214a68f444c8d0825f24b139163628e44a68b430c4dd804102b93d7e1d694aa9eb33d642078f5ea67b46dc893825124514cd63508eaa847b1d9c11e48d9925e216446c5331874e0eb47735247857a0ffc5998b0d075a4a1a75dcebb1c2a1b147074ebb8d8e1b3475d470d89ce1c3248dc3c5117e03b4a4a454b8a96491c48d4d099a1e342467589c519b94cb668a90aca15f1cbca8590af1e3d4c8600b80dd12d11af63378f9e88ab1f043db8fea83cf1af422a81e6a6370e6c1c88c70938f13ac33489c69337266c1cd8876938f1b1438188f1113e20644e3423d847a0dc2986cbcf281a2f5a96cc4e725b1166e2e0859aa61307dc9f65301ae3e32624a7c157129d4bfe38994eea5f70fa45024d4b8c42352a17bc3db05ed2ea61f48ba8a5eb0ffc3e944158c4a1052374c09f0dd1208e3da8822a5e703f4ab94d6b8b7e35aa96bc6f325ad26be2bd89ae9bff07fca8143f387860fca69fc02b1bfd0f5e24f8d3e833b0f5c0ce499f805a267a152c05d054921ae14d80fd10d54b963d99734a5bf31d499844838b6e120a96cc7bb2bc91c6e2df871a8b371e942cd46ef83fe1bba4a7c159129d482e5e293a49797482c5e549c38f66270a6b5c7b71ad537063cf8dc0836707ec0d949e58146279296bc27b2c9d24ee033893aa5932af40998aa2a58b19ac69552bba65614fa678cd0d19ce166c67848a78812102c453487b90f65b7c6d444d18ece13424afc6cd12be3d5295ccdd501e94ad67378e4d03aa35c26adce3f1e0a07546ad52b389da3aa2937c4d9002d355e3508d56a4d3398470381d51a49499e47f86b4a48f2064a2040d1802e0342190c3211cd935de78a8d7703aa394a905c39b072238aa903c0dd2dc547fe00981f0a3fb13ec39551ed8ae60da4b6951e98b8a09b425c84b70a0a21828f0c6330f09475e21a84e327e12cb62e28b2ca38f15c48b851a9848e00340e6510b8e760f6cb44419787ba065c09d80172215065e1ee819701da15c40cd51a38ca2567c62851718fa61e628a3c3d52621412ea3c83d50ae2519a72fc60b1cbd1b5636e80170da94046a6e80f286430c846984fe181fe12d272fc6110dc535fe22991189aaf13cc3804d298b46523a55ac72f1335299e3638700913b1654045889c91cb19ac472487d83aa47fa1f9c33f07e521eeb6f86a51fc121e630786150dc51ddeb94851085e719ac17943f98b021f142dd875d06f20fe443c887b10fa1c7c45e809b0eee1d5437c85e293d7022c53348a789be005a3bfc0992139035e453858b0b86399415f8543114e0afc34094d512ba0e1c28195bf1cca0adc1fe83ff01fa03fc15e86b9031227ac0db80d70efe2eac6948ab49a57355c6bf4bab975634ac8d9826121d934ae12e825f224534a634086831a5234ac101820504ba423a695cd2b228e063c8d14d2b840e41940c7904a9a535db4103820320d92b8e5718fbe975744d48e3825b25391dfe1c384e12b7e1e743bf49eb9cca5354adf8387057a140c270879d0efe229c73294d5057e0adcadf83ff070e03fc15e81890d7203f41fe895d0a0637540dc80d713d62ad66948d371a6634ac69a8d391a5a345c3638ab493d71a044f586831756080c1028e4983f241ca5d5cbab031e41948d149eb93d641e4b4c477f9b3a36946d58da91b3e1c36362875b0b821a84243877f112e246c3864a17942e3f643648e5e942f1b1c7244543ab42285cba58542926f24dc67944c38b1640442618acca2df4fac831516d83f2478a8b1d0ad23720814951509b84b2425a740d09b03fe47b262dce812436316c12891a68fc31f8497d4a058fc22f9c5028e9286e716941b95119809a1934abd47138812102c26b80168c33563409442d98c321cdc01182d90e25442e07080d68637154c18d810927f9415682a8149029641fa82ad055029e45b286ac2432a3e02a40ca48e1848a090c30088e09d2f3a5c45850c3807a26ea438c48710e142667f28d10a0ef0ef433d8c510e725342834c657206a41a206ac3c301a940b68168d6ea0d304e49918680a01f0c4c32d900e85ef1cec0a082f7063541662d4946a85ef0bdc154819a82ef014c07980f102ee5084b324d7b86d240d26abcd7b0cd2355a826caef16425a945795033ab7e537c09446df8dbe34d2812c0091a69408e1b5938706e11c26138822f0e120762810caef09e62b9a807c1eb03da1ceca24500d8082389c3019384827b04f4a1550098b4652626bacd751af235ca6bacd791aea1ecc6b84fe585720af456f4f9b828a0d2a7cbc5ad0f22137a793c7cb0bdd3b9606e94c49dc3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xabc156922b07a609bc65b84bd049a0d448b09729014608bc14a86db108a211c8fd88391012013c066819d05ce1c240f0864d25461a0409c901b203e10e42ca85730cf60bf431c8840833b3bac7bc83af1de906562cd8239245632dc25e824d052e0a641489161255647ec02789ee81c755d4071812b8b2e2b4a071c59b0a320ae40ca8fe501c6458414f83b7033a594c28a91fb253604ac95a429f8572100419f965323f6491c6bb419d876e0fecb29925d23f621046ad81fb03fa1f9413590ad254611dc4e840e3833a038c28a929b039304ac5bc419da50e10040c7833f18fa32a41d68d0281c70edc70983fb00fe038a0caca2306be26ac097c73521d205fa074ce3f1c6a103c72540e396662bb40f493f4817b0934165408d926e4a4a028c0bd02da520c05e82a700a232dc07180e9253605b465b812f002e22b414f81951ee63edc7e584e31f3e4f1c0c5808c832b32dc456829f253605b40978017032a06a40e493c7033a03e4856859b029e0aec616429f8c1e06dc0dc861513ae1b8c41241c98316529c04641a99f063e342788fac833b309c60d419590423d72071c0bd02da014465b80e3025f067414f8ba081d304bc5d040e380a232dc07e8051196e02f42868017054e062ca5380e3011b11145d481f3011a42b4074814f14ed03a62a281a881c7210c1538a3f1e4a36e40bf8f6b02223ddc6b3875d279e3dd2028c0bd054e05b40c580512e7e03740cc856f02824f9426c80e901c604be158859a81d314048b085710ade12f480f8f971f5e1e4c8fd84cb009e277493b859b252609348948033013e01f60578463018901465bc80512b9e03a494d812b00a20a9c5a3807d059254542ce8b0d16f60cc45bf872f133504ae5af84f113a5014603e82a701d24a6c5a380e301da529c13784bd02da01442788b5e81d30a9c03e8515088a03a474780ed294e573c13784bd02da01468b09019203a06640ca8b7b071204aca9f8e8b0392162459e8b7f166657b449788bd10b21554028812e83932ffc5f88c3910ee4f0a097c12f065610dc78f94bf0cc61012074c07d054e05b40718141032a2c34ab992ab0d8e2dfa071c3e1250e2f2c63b93311c5d01f67668319054e01f419c929b0b3a2d1c5a28b7a80fb0c640b6807d054e0ce458680e90392038cab987151eb903a6a6292fd2ae6471a071c2a702da01f418c8b0d067214540e480e32ae61c5407483828e2b4aac5868ba916f63a2c92e8225041e4a8c41286eb11264aa21c1ca3f14823bd47ba8f77180a1cc419585891ace17043bc92e50e2a219c7b541c98a2a10e40b69161032a3e5c7d791fb04e648ac0e4936125510c661538383026a53645af942307b60c6494d84f112a6254482089d2863304d4a6c942307b60e0c0b6880f294e01f4153901b0a2a55cc2ca93fb0e5a1ce40f88bf7294e20940dc95430c260b243ed831897ef38bc7278e211ca2392c19292e4854f2c8c81482a717ee2e8665c86e525562a3e54786c71c892a3e7e786c91ca50a9e5919029108621b40b680dd2e7a53144b48cbd0a022a3c1538ecc951f2a3c7de8db924ee2e849494cbd81ba5cfc2b784d90b42216a65bccb716f132e67e58fed0dca4aac3668e4c996f144494d8b6916bd0a9e1ba86c72556134c8b08195027e0a9c8fd82732456572413283fb26ce3f9263bcf491e2a0e7c7294c3383ee47ea43ac87518252ea65d48c2d869a4972608cc1b185a3042618cfbd00123fc25bacb7524ee4a4a5d0cfdd081e3e8a5cdc0091d592dd67dc8fdb081e3e825b9c00916bd2d9e55d800915652d161988a778692497248fc251225123be0048b6688c31d7c8fd43858d2630cc168824a817b02f41c294df1a0232ec67e875d19fe05fc0888123279e33d21c2c385017a537c756800911de2dea1c2c0bd070a537c64a4385817a537c1c281511d9d0e165af8009174102f61c280bd123e118464a49fd8e0a19ac7f2491f817a0e14230859711df0af42cdc6b9088e4aa22cbcb5f001254da230d41d29ae15746d889fd25521ae45b9967f08c20ae431f8c7688c31ae45b982b9123d02f605e84610b2e3254adf952124ee166c9498b971736103c5ca459baa4256fc93b92930b3623bc49bca77255123beadf976726024ab22cdcce5196e33a47558cd119ce35ac33483310e325c222cbc461017a05440cf8c310b2d118605e846119723322230c0bd19720f8e7ae80091ee902f655795bf07c61184a0e8ad115ae470456c8b21017a2b3a230c19f25922aea1f1caaf2b7e0f8ca0e927711dd0f8e5a295bf283a49dc94980092df10e166868b75070a56fca908cb919825acc1f1859b08c233dc6828d071c3e2e7a2cdcd0919f5118649b84610b3524de66d8cbd126e342a2cdc5c10b3633c43c58cec87c733ac1f18ce719d21e2c7554cc182a2067c618d5212b7e49dc9498c13183e103c6184cb9aa4256fc93b8cb9252605446604cc3a55217f49494cb9aa4256fc93b92931eb63d842078f6e91df3304949487b8b824ec2230c59b072232e21f1ceb51e4232dc1c88cc2870b34345ba95bf0b8e507493b85ef277a4a4c2ae855f10f64aa435c88ef2ed6350c5b9824d08c244a48dc922b014231dc0f982ad03860f8c1c28829250e4aac48082792c6931de95180990d06458c812487b8b8e4ef42af855d2b7e507493b92930bde) (ReplayFast.packedGroup 6 0x8d612f80310c421ba411a81f908c24aaa028d2a902260c449499129064601441f1c24d2655014618892932252044c1918645008a1e1c856844500a2177c80d901f07c64a6c23492a30c4210fc8b092f325561bac231922b0dde47ec1048d1288c7099414680a502cd10fe18892930c8a01148948027022611146fd87fb0fde54440f9938487c70c44949912902260c8c3228045215a009c222849d01721fec3f7938503e60824a86804d23f50c8e8dc825f215a009c22280510bbe0c8c94d84692546458c69f883126da37ec8b092f325561bacb0a4323a372097c31590ad004e127411a80b925561fec6ee906703e6458c31b8c5086230c4419183e3255210de31f841184d61aa21f1c3110646044c222912904520f8c94d84772546104420bc24d2a8110461eb93f311d618a402885df07c2352c04f92ab25e645821f1c3e3049a0964354966d2456180495182d722c2101604f829e87c70f5c9f988eb0c520f84b2c80a1013e4aac915916107a709941514311a252044c19183d3255246e418882511a8648aa188d12902260c8c1e992a901d646e43188033088a01442ef83e109364a6c23b84752546350c91583e325560c448b087fd07ed0c4680d901f00a60c440f9820303f249748fd8b3f052607a4181836886231a2c80d901f038620a46e589010ace08cc8fd826f04f2084459f9653250e0c441b443e3a5e61d7c8b091fb03f2158441481c287c300cc9ad841287a746e4019844504520f5c12f888b0ffe02e2191c3232ed60c8c85691290066044c22292a90c52127c1eb93f31116238c3ff87f50172093412c922b048247ecb7d92a303fe1934a88867322c21bac15192aa870701040bf4323a15a44a40198113088a46e43188323255208c4075838325460f06b228d3e870703ac05787fb1bba586c0fb81c723f50ce624d961c864746e48568033093e0f5c12f876b1116458c0fb87ff23f637ec2f9916081f703ec04a42218ca208849fb4321800a543211cc23909e65c6218cc5a10a6d0a9eb428098853f113414f423581724dbcb2c4113822644a402885df05964a6c7c78235054e4aa411c80eb01f205fcbb5803b2372536c94986312c3a113495182270c66222423284dc859703fc28a42a7822644a4028849d047203e40bf9161013e0a9c95186f913ce4a4c47e89e323710a9e028849d047203e48b0809f044e57cc94980330c5257f499c80b12c3a1fec27a88851aba339420b81a3031e3d6494382bd07f61e3c1e0429f8936075e312961c8363188424f971a822742b489480510bbe075c08992a303624a6c28a80fd02fe4584025829f259a4a4a14fd76b215a114485691b903b25574118c24d0d7106c689481d701d6044c95190ad0362126c118829f252506c622980271f0a02c437987fb25563774442852f252623f431e91b9292e093469f40eb8142027c075922a822742b401380510bbe18ccaaf8785245647ec050804d02264a6c28a850d01fa12f48b08273018e200c3fc8dfb049a09446f18d7d2371044e319955f2456014408984f309de126c5aa929311fa46e40ec82511aaa0aec6e94113a15a18cc3c291fb009a557c91580a10362009c05887fb0fee22143f78113252617f414fc18929b5044e8568403089e10443ea841300de01b4089862d03b245e4956826b2ac9075e856912900a2177c954829f03ae4a6c28680fd097a05fc8b082a70596127c94988fd13be46e2165d2a3013e42b4025802700a202c43fd87f7110a1fbc4008b31018a4a4c0d088fd22c626a2153c051053e03f48b085df0a1a12f4153849f112a4a4a153c09f215a012c013805101621fec3fb87ef100203140d089a903e61a020ebd2a9093a075c95186f908a63e120ebc0511f1e138495481d7054e093412f8259237248ac6be8e7926c610fa153c49d004e02e43fd8ddd110a267c94988fd0c6e46e43c2862b1866584a0ebd2a9093a01441a881d71bb213d42278ddf2526097c47e91b883af4aa424e8027049a075c05c82650ff646e46ee88850c56584c4cf81f7252647ec31b8784853f177c28a929b093a08e65b084f5169d08d624e849b255216649494229893a127c94d846b2525076685691b922c607dc319878523f5075e91592a9049a0284136823511fa211c949936d093e26d2074c2ed03b103961769424817f48ac12c912880fb1d9405f405180a25c8c03e40cd90ea2e5203ec0cd00a20f34028859b049a03340c5823910862624a9a940d22522e842d085cb097a0374482927722c208a4949809f23f603a4072803303ae01f211cc29f054e022411c8a76854f2d1c14fc59b10da5b7414bc2b92c060d2a11ccbe3064639b2118c49d0936330a0cecd8d02fd06560ff92a281d7585c8b040e59e0a199477f40e389a6530a066c0cd00a2166c8948173057a038c07e818502fe4a6c2e580e519c605447dc40e58936127494997372551038e02880cd0b360ac415e8173192a038c1af8ba101ca06142d085cb2daa49dc9498c11033e3d747b5840f1ead0396407818502a21684b6a8b7481c7166c15e8c9505760d1c92e832107c50336028859b01c608e4915826f196e12f4126817306a20abc5578195250e108cabf80cd01ca03ac14d8293255647ec327823110922314368819d073a0f8a0cec98f2b9903362cd81952a5e16b411c836b250e)) (q (ReplayFast.packedGroup 6 0x14c46f8095088a19ca110c75f23f6086407f817722c206c4915868904b24e820d8c265051e0b120bbc0ff0536134c4358ce105920f240bb4125a55200e495191290c42009c09291fb03624a6c37c8d7e836300e4951812523f6193402880bf255244a401380e30926406c80f822122c2027c0d880b125261fec25284a910720b4c40d826f04fa48ac943826506c65712110c0bf00a24aa401c92a32252009c07184932036407c14d886b19c20f4c9158d890ff620e444282d3166209c49499287094a12a40c987910b65049605f92a900724a8c89480e304120aa412091612456028c0d8853681c700e495180bf237210448b181f908c102de03382950cb608240f689b900924a4cada8b31005a222c3fa806e80734aa405f80510ca244a423180391afa088405f81f30c72128c91586511afa11140288493004e36243fd888507ae14da01cc46303e6014409291fb22524aa424991b904be07dc8568039245609b434480a10bfa1fdc48088692caa458413780f9058900e609291fb08c646e40fb90ad00a202fc89480312552097c0f9865109260a3c99980e322c24c6404f867d016e18dc3fd80392525038e147933309120d9c07c805301c6029416480ef290212da231c051017e04948fd91290ca24aa420891b90c72086c6be84a32456118c110d0ad044211c425a446380a2124c026802708c61fec6c444a384ca0a3c34c91a888c711143f7950c8823014489492a90926097c0188c6e807300e42314369844a42641644125817e19440288295042639740f680130cf6180431c89e10dc60d7c24496190dce13f413682c4817f014424992ab017e049421b90ad06d24a8c20891fb03fe44a407580270a8a4584b0b8825094658fa2a2c0270a8910461b492a3017e049421b826b00a2124c10489b903af44a494995b501d6075a1b4c0bf1392049605f91b9024a0da48b0961715950da68dc841125460da48fd81f9017e4aac02884932c6220dc3fc912901d600c40584369a372049456591b906d202fc02882890c5720b42eec0a92a5911d69518051092642b48b1847508a656d4255929a882304948dc85dd159504968dc80510926049495186270c5648ac20891fb03f244a42fe85cf2c25104605f860f215a4aac345836900a2124c1088d110406497489480eb0bfa1fdc48083f70466458413782790822594a307c051092634fc30788308c5746e409292a30c4e0da405f92ab2c2e458431591fb03f258c441b882b2c2644a2315d1b9254601442498289105a44a404e8031016e1fec6ee93b2824b46e405f92ab00a2124c2ee922b0d1618ac412912901d604942fe462ba556014424985f322c20fdc423860fa6da183a2eec0bf23720da434988d088c737746a04369817e4aac0288493049a099c894922b01d61a2c2fe87fb0fee3774480823307ee209413c9161250e17cc95186271a7e584c85681f3040603e49ed925c817f0da405f824d2a82177205fc369049a4aac954862b08c602fa237c4530ddd118e85692a900a2124c12091fb2df64a8c31086eb03fe11bc89480270cc6118c8b0809f0a89198e01381ff0b922184222911888c7406c80f84628c570da42eed2a9237215ce12f912888df42b4237929286d34aac9548051092615cc9518d4b11ce23a448088850bba18ac856836923f6198c9158deb014244a2331c219142609943218645255a4a4c9c48d8d22f10da601e82192036407c120805724560fdc8b080f9167e0a4cbba8095206204e42ca83688c57177495580510926352c475936d11d2221446f88e71b96406c80f8b31252618ac8fd81ff1bfe0b4cb18929b04de209413f9161094a12a4132928706c6547a315c0510926090491591290142009c05b45dd8bba4aaa307d1290bfb00c49ea45dd80a2124c6a588e91bba46e49da91288ae74aa42b9932d22524aac0288493004e177410d826526b915ce95492ab00a2124c8dc9129006215cc2eed22b014202dc3fb890107ee59548b085f3104915ce02892ab255215cc8569129044e166c8fd85dd22c21a1c7a7929a8bbb089c07c8053051a34ec95880951e9e51b22cdc2270cae0a2481a4599844e3d3a2b9d1b90c5644a42cc857323f516660158051092607dc495961a8ae746e42f989df22c1155612689728a8b58c4251c4a30161085610a829c8a6f344c94944cb849a26ea07dc05301f5088623b822088eb009c04f8e1d2a2111beada8b3111ba044a1e0c02b078111a63149446887f57a4ad4441185fe4a1a182c3050ae50c462ee8b608453053c03941138dd658ca028c3112526014431e811308220c4494980510c7a44a48dc843f06224a4c08995f32546014452985cb007e101c3139129006203ac05787fb1bba419c0fc91fb036e015c6c9411386224a4c089805104d64caa089c3112526014411481128643009c9b687f3064202ba114d129215a18f42228229237210fe128955f245508d6a8895770ce508a689480eb2372009c05787fb0fee37743f789011a7e4a8c11491610be637e48fd4229aabe48ac894951107ee07cc62892aa80a30c449498113088a44a4954805108de11ac01f95f3045208d410c8d128647028434491790d5600bc9b84235a5464aa494d86f9225246e419191fb2036407c11a916101f208441498b3f2ca65dd409c8368864707e452595892dc9) (q (ReplayFast.packedGroup 6 0x90a030c03900c202e40d882bd033902e603085a9007202e434343d38cb6575447481ec81730a240d8899d099e03aa030c3d30b5206dc01c81b101d601842e696a90172133c32d8e5d03da4f9c00a86450c8605fc99f87890f06504205cc295112501861e9803901d606c42d480b908ce133c32d8e5d055207b439d85110a2a002c00a806102fe04f419f8618827b0f0c09e44cf8bb608848048472893b195c3b04467852a0a4414982af1efa12721e9c5a900721a1c14482c911ce176c47583d3266e0aa426787a908ce1452475c75f245a40c2474c01306be1b9a473c0eb00711e56804879491bf18e49bc48dda102225685386e984b240fa2d4c5a90dd2225415e82bf0339127628889b90939225605f803891270f1c1578797137251f2444d35f2a691ea62e686ad0e53492437346e9807206c4394803903621a1c374828f01ea572415186ab01d605dc3c7c3bd0f521f12374c03903621ba4394c2bd017d1ba6374803903621a1c07a86ab01d605dc344d42d0f1e2a8434446e9807206c40758039055e1a1c14587290dd121de43b95b91fe21e847f748778f4e1efc3d98ff28e2b1a5494e86ed253d1ba6a1686e88e170afc2a044678cb607b403080191cba06dc01c84670cfd1a5637886f7254911ce916902c88cf1cec9f396ed185e119c239870a8553196c1548e5d03da0f0c39d80630f2a16b434a95dc87a703ac1e9922d0e2a59bc1fd877890eb47dc433c1f524b1216622789d2909321243df87b316f921269d78b7a9083210472787b91cb521063df96f290430fec41048258cb21362410c80b1fc916a601c8541836215042d48f750f763fba2d4c7c10b51202e4058df123c5202e40581f72e0e4682405d06303ea423a384c5cd20011b6e38486db24ae07d48d947ff885610a400585ff03d91ff63fe928b08a642823fec44d089e42923d4c27d0f51094e83190a704a6420236dc6db0e11188e31192968ef31de43ead1b320c6081c8d047798ef2080410190a48ef3495c102908e8db707f40fc91a0893b127494b86db22491ca63cb80a90e51148e3bc85228f8b457486d825f22911ea68d692830f47097c88e46d183d207ac00996788d131a24368825f254a0a048ae47918f265234a5b478fa62252dc3cb46ab8d5647da3bcc77903f207fc83147858c4e0814b3b8d3e8ef346cc85281f723e91bbe3bc86ef23f209c49144779a43e4a1413a91f08e2b08842ed97650f3215746b7470b8e4a191a384d1f52306080c8f146ef84fe09e48ea46e9a9fa1e5a36dc49b25191b468db828122911aae87c825f23051a26893828121b503be34e8e79014a03bc02d805f09ae3614079468784da4ae2338d2972362097c890449da852127424c911e81df34ec07784d70ade3612331c66323f2475413d914e8cc7198c5b8866584ea457a331d22905024542311d22304a646c2307c64d0ce117f632883668bb323f46c088608b9f093412245418f8a15022d4c7b31eed158e9958cde8a8b511499c45378026091a08dc9a70235133644287a2894700f4b3d41b1836211547f487bd1fe911d6a0e868081733efc7db87b51f8102d605a80030171118eadf886119bd11862d8952c88ab1f0c22a42218ac616a43c9421f843e0882208c7a91a1d0246a08809087a735e46b8432387b25d92110d05b02fd07c6ab7870b170d07662ec82a1099a0d8caa141d78b8e537c0bf81852b7e074e0b781288387537ca0e809882ef05dc72b41b18a823dca0bbce4d0f6a3952075cff72a72589c7fc40e39202159a05fcb7917061ed49d740b78c96193c8fa409d888a10b2028c1c3251900e605f8039013a10dc135863f215a5bec951805103e607fc0e691fb0016202a028c0bf0072027413596fb254610dc8568051092644a40758027016e47ec02680e309564a6c22980b11eda01ba071c051092600e404e826b086e5bec0eb92a2813b02fc01c8051237202740f980e3215a1d7c8fd81f92bde4a8a071d1b90d1a019c0fb916303b247ec32885f3263253b204ed1b9007202fc028849301c642b40d8929b013a48ac894803104a217f43fd8ddd20ce070c31392932546089c2388888813b00e405f80512036407c133828f105a05dc894809d095e25cc949829f254506c601c80bf00a2124c80d901f095612b4949912902ee48ac12885fd0b9e070a0bbc68d04ce0a3cbab8e9d0eca278435a40e3a37202fc01c80510926019c01580e323f601340bb922b225209442fe860f0ff64a8c3f786330ca254342228a25153249720bbc039017e099cb0b9161225225cc23a41258b9e586a071d1b900ce02fc01c868d00a20a5432d8a310dc21224071961903da07c4109835f2546074c915891f0c1d038e01c80bf0cb60a54518805129e213e4894916123c211d201cc05109264aa401c92a30c4244a4071812503e608848568177253612d437c86451372284c82d824d064648aa0bbc0bf044242b43af91fb01c604940f98051255244a424980ff02ee06c48b0922b013e09cc12c9655108e4db405a4221824a07cc0718051017e4aa401c92a32252124c01381ff040e47ec92e82a9048229fc8b0922b250e09646c486232c7104960718051017e4aa401c92a3225218842498125215a1d7c10c803d23f61934110929b096a1be432289b914260934915868927421aac8b088e901f2) (ReplayFast.packedGroup 6 0x1db65c3970f2a4a42fc40f412f857a26ac1de876d0f3a04bca3b476d877a1d945e5887f0eda320c5d18c531a16075428c971f0e4a0ffc907476d97962bc41de876510fe2894589415b97963e6c0ad459f875621f20adc2bd18022dfc55581579fca0ffc1fd8173179614640bf8725265e055c0ad811d04ce099401c876d2a6a167c9af8d6f05c2112c3ac877113b530065e5834b1fca0af41ff83fb02e62f2c18f85190e4a2ffc33f8b2b02fe4cbc0ab815b023a099c01c876d2a6a167c9af8d6f059a0b84098844b2602276a5ffc9ab193e04740bf48d9954e236455142f18e5e1d6c3cf87192a0e3e62098c131075e0bc440648359c060eb441a94aa91b304c446c880c97ef35cc67f8f111c9e28961d581d514492fc66a88f1e97b32dfc78748ef91de2b6a5e5d72f01b125a64ec8968976704e42ed873b23da035244dc89b1a6a5b9c76a4ba988465bba5cfcb9f19112e8600a8bd8973f31b4a7a8c9c95932b5c5648ad915822e4e1948f98882355c43da8410911b3ffc27a866d11191efe5c987b50f7e3d325c9cf4b1ea12dfe73787b90f7e3c6a5bad7052e292dc6824911b040e44e25b3cb672b6e3b6a5b3c7b90f6a3b5211dc23b2045147628e8dc294ff2d9c2798a7e96cf30742768c18968f13d43349544968b1b247604107820e408a520c3d50ab128961ff9200930b446c3a3914091d75c2c92e46559b7e36f49588dba8ab3261447586548aaf15642ab45fb8bf629024fdc4e713f5278e4f18a24933716f49f441e789c6079a218c7a7086111be379846e8673113c19c448f8af2123a474c7bf1cd11ebe3d7899a8f1f0cac47441a983521e3a310c0271bf5044e3108112938f1e9c4e343238646527a251c20d0945130e2e184c2967b07fc88c4acba0d259ba557c7a11dc1248e3dd892285b3185c16c470d8f421c32550c1ff1ba12a6670287e481c303b400b80e094ff13946144a77875a42ba00ec2bd057e0072534c7b91aad01863ce80609497068c5254a538d4e48ba1d4c3910751292e0d28b928fbf13b436487de9483571486a85710f2128fe55e87b315750f761ee86dd01da3df22abc55702ce52dc9a4496392c63aca45cc7b30011079e2078579086a079a44bc50b2d6d21263d088488943121c21a84e31172225c2504a2983f241f2428c6a510a1115e0a48456944b30ec4f18c410f42310a4d1c7b318110e5e4d1839693cf1eac7d449e393c631143d38c3c93c71e7c3d98c3e93bf277c3cf87b31fa5277e7e887a71fb1275e07f838693a3054474945c18b7e17024e4c503258526ee35186a719c926d61ce931a934f142425a405980b235124b9d16b17d125465c7800917b924de5d28009184524ae58e8009158d24762c994c887530ea41d38c7289734d8c12484b90c0252ca36cc60129150e5e1cb963d1df50e5e36c8396922f1c7c2d048eb8546560a1cbc397194123a6398940091cf1c64755471b864a1c6a449cc0102662e4a43dc0c125b115b62b68bc883c72bec0f18ac290ef247463248498d4221ea420cac7033e2aa23fec8410ffa2e7a420c19f1571136e06f850309b51ff60cf8ad488630e4421845c18b823aaa3bac19f15b11ca681e909b20fd1c2e2e392fd0abe17aa2d0c5bf0ee9136e26e84db0ab616842f5454196ae01a455d44d796ce2a8a239c7f32c5d0c463498267051214dc35a403980c200e2182ca690669029e14980f3098a029c26b40bf8ffa1ca2030c061017d0aa6181830484d7124c058422186222de2030c2a90e1609ac030867f0a8208842ed82bd056e48b423981eb0b4616c42ff9266904b46dc8a4827b23250aa613580610e16150432d868d052a1b8451882bd055213f435c4821a2a209448a446db8db640fa20ac02d082909ae13585408f1f3e3c7cf8fb709c63f2a3c4d3990fd909ae13580be8f0717345a9426b8f06018413582bd13fd1e0e15b80be8e534a54851845125111bbe5d98d70835358040d446dba10209448314663a1f2448c81f89bf223d16b6912825123651026204840b24dd09ae33f806104d61a4c1338541285a0924054952d1a8509ae03085ad04d6198c2a082bf2b81198e2d6806104d6198c36d8541056619fc10b840107925c04ba946638db6150415986628db701842d6826b2b8116b62d6870b017f212405f46638cc605da2d6c5ad1ae91b3e8d9912304a248922fbd1ad243e094488e4091807602422d6c5410b5a148c36d83fb0dde17dc80487968bef0fec72c86cf055516b62a080610c6634f4340830914f2182433f88d12b5a26dc2fb88210b4616b47a7900a8d9f5ba40bf46ababae448a29bc5ff0c0214dc0f6443b807a015c251843b01291a2636792d68d0f15c495b465dac6220f430cc7f31451015602a89168b530134a8644cf910a4e220bbc84102ed119e0fd925887a71a743728367054620920d8c5a52971046e15782b3033903aea9a8728817317346a6406180c200e42a080b901d6082424e88770e2a0a5472e83c30e761e52075c0b9007215040308687051203ac10982b90e2a046c9e540eb817200e4343854101d60a241e984ce81d700e443b8060817300e42a080b9057e0af40ce80390a8202e415e80f5056e018434386ab10ee210434495c505461e3a05cc0391092018601c85a900c20824343828903620ae4075811b134e1e44a16865d23fe)))) (q (q (ReplayFast.packedGroup 6 0x2461c483e70d5a04ac0ba953112e6056c14b4007964604bc003840107920b32003c2b9055e05640bf941103d202443f48fe5025e0ff400382f31c6e531450c813b10b603c42af856f0ae204a42d1879b0082010c36b86e709a611ec47c889b20f242f48d2823905b50bce59182cd82b22542003c3fd0f3a0ae4157815902fe50440f48091276e1fa47f2812f0d5a26ac3b284231e320b34874810900460994225870f0e22010c3cd852d298a410c2699581000e08e4179452d8e4a54dc28c8495ae1e125228cc33306522f5224ace8124e50e065b38b9c82b30ae40ac423b8b022c8458e8ac7162e56a424a88ca82b3056409782af04761f24296840084772c8c097823b07023f941f48b2716524214b878519162908ee7f282af025e38dca96817f0b620444091823b05b62e8c7688e6d1d9e3c5c761423b964e2d9c30583fd0475182e392970f162a0ca493e423b90fe08ea296c08907cd0e06b8b89f1101e56bcad583808a33282419487312bb22c720acc2b902b108f64cd8ece82eb2c84b878b730aee2cac3ad823d125a24cc98f871f013614b43b985e309322c720acc12f055e580c28c86ad02b21f2420083890cfe2d843b3876c82b33f9409782af2c0605cc35694e70bb626ac3b283bd03764e344ed837102fe099408e90e92d9e180c3058617089653440ba8ba900fe056428a8007047229da003c93b000d1db65788b8716fa2b6459c8b13065216043b647678b825c3c5908b2b0aee1d6c11e892d125e24cc98f871f117a026c29687732cfa12645738b6327c22cba16dcee91d9d08f6a559443166d05ee9b9824a82eb05d43b3817b00460dbc16d823c97530dc41b78423047a4ccc16d8ba9026e371a5bfcad50f662b5a587cb0f0f662c4246ccb7f11b130661998327166d167e2cf8aaa966739447f987c91fd619ac3639275273649ea1d3cc7707460e9c71042f385e62cca1d2c3a519760e9471583ab1dcd30461d58e1694ef2b4c53b8b7a981307d48374b0da39649d410090cc956f04bc6fb4a17aa46285c5c4459f8b3e0ca455d4a3f947e2ae21d6cc77075a0e8c71542f396f62c345bc82f3156d2fde73787a11e292ece06a807f0b2a58ec82c8bb2928319ac92f474f8af62504737874f167125062bd8329135e25023a7c66b0e9d2f665c08b1116ae2db45ba848494ef2ccc586832903aa0eac8f24a17970e1e845c04941970629dc58948e586523c5a3a7c72f0e321d3ca2145d581e617544a08c8311ca341a4a0c94117061b9434092c5142e45925cdcc311a052dce2dc85b71d552d860f88b7a941328245b041f183e22dcc5694b85962220d45c44aefacea055a4cdcb9b192925465fb8bf48703048c1c08b8488c3326c0d08ed088b32fd45f1412f825e02244369453286d04be09782bd164d04be15e812e874334040048fba867b2824757412f96522f641d0833d12a204bc3ce87b32b7e24642e3879d0bde1384a0e95bf16422bbca91899b08c25dca097c95117b20e8419e812f063e1164a6a8b1715be2b1c602c5890bbe0024600915716553006335866f16c24eac5aa445987420cf456f83a1067a25445ec833f0e4a177cb87892b164a4eac335817f08b21a046b68b1a92a30e8419f89510f662f924a8c3a1067e2e3c5ec959317b20e8419f812f17ae2f9419e833f174e177c19f831f0cd62f844a8857b2a5a455c2d8977317d52ffe55e815b16f92f661d08bd916462fde0d08ac697b30cfc5ec8bf5aaae2e3a5ecc33f17c52b46ad48ad08743561c1d0834a93372d845aa866f00d2266a5e5c15b15790e86b8e83a0970b502c99243a187422e145d1c79d29be2e7676890851d9d2e161d08343025e0c7c5c28e6d1cc2574c6438e711cd605542bd91571ce92e161d08b851d9e0ffca6f4b8587421c94097831f170a0fec1ff82af29be572c9bd92be970b39ec5c28c891d06055474283af135d0e8609782bd162a2c5c5b38ac707421c941fd83ff2e1e4afa5c2cf471e863d147738f3b0f6620721d2cb8519520e947104b85874236b2553c4e12a8928965d3833f1a450d5e925835724610eb61d68c76926f3d0c3d98f4491b32f64788478fa16e1e3a43ed3912ce91dc649b8c42825f5c8c0974297957a0a5c55d459f957e2af45558ab90f4223622cbd08d28ed14c67378ab9161e2e0c41a8b8482eb05f40ba423b8e4a5c3c5638b070b3e2c520bac01b047504be0ba82af057a04ba098c57d0a6104be1fd812f192a04c43b8835f025e54d42e6833f0b2e30d461b887d02ad1dc6098833f2a6a1734097879d02ae2fd464a4157986a2e740048c1a82633f945e5812f2a6a4d7c166831f144a19fc098834b02ae3402098c5cd0b962e8c61883b10ee204c478889af1e112896a9a85cd0b4604bc5e5887f144a2ffc1a54a258f3a2fdc5698009154e289471f45978d5a19fc2cb4bf5825e1e743568597828a165a5d1ce4f1cb25c32553cf111e0a2f6400449db83d607a430593cc90fb1e743cf835f18711dc67dd80091fdd04be1578175025d0a5e5558abf154e2c841d689ae82eb21b414b412f825e0af4563412f834204bc19f82bd155104be097814517960d2a0adc1a115b104be0ad831f025e2fd428c8f1b1e1a3c1c3b88f1d2dae05d23b8c3ff17fd04be15e815b0ee204bc0f84771825e2b645e58af1063e0d2c28c8c4f1626) (q (ReplayFast.packedGroup 6 0x368a1f3cda307d23b8c23d8da31b522f345dd839106f20f9a23dcda308f6366486081551b5215b4b9089e902c636a40f18133138a317c1d08ac288f7368c07a8b0b0f8e369c62b80091b3a545c57a40d581aa1f22230c1f523e910ce3e39516884736a438686c5120e36821f3cda90f16078e6d083e71b420e1c0f1850915e9078e2ef80f503c6035c0a88c5687cf170c42d40cf819e041a1d0c5c71a9d0dc603f94c101a61f6a1b0c9ff01710c6e0fe860e85eb5b0c17a91d104ae467a17ac24f04ba48f2179d0cd03ee482216dd04921e6081489c42d985b2435c130914c85b3097412d90dc859b4384880820322110af624584b68573415424b825705e90abe409863313d508eeae494b728d507c69958e9683930a3c14688a682eb11845f4416182720c6c1894007857a001a0adc4e713f61b1447886fc81a3037c0684159880e235400b415784720722097c9d9114d03aea1f89d9202101663368fa8800f04bc003805902b2285c003886d01d63264003886d00b204bc157815901d6055c7f2858906665c8c64e8b250e5e19ac3aa890910322e7a0abc0eb000e21b40ab8aa281d70164075800710da05d20acc3c328a903ae02c8fe5057203ac097800709264eac356952d0b625dcc593814501321a046008333180a42540348b3a82af01642e39249000e04bc157886d2ad604e4a6f8155123a04741fe896918ea1f6c02b815881d701642e39249000e04bc15785d70bbe21b415c815701d63514ab581390b26537c48e970f0e4a04741fe88bb150e35ec0acd5350aa5055e15c812f00b2001c9d586ad2a5a05bc55494e70272537c48e973107fa154a093c17306e1016659380590cfe016409780070f3a318a02cc059164903c65bc8ab903422b5202cc00710da016407883a102b62af409387c91fca19ac0038ab710da016407883a10b02534c56c8b8b2e1e2cd45a04127800e21b402c80f1074204bc7f282b90cd6049c28a82390d0249b41998abd29ce131ca6989632581049e00383c3025e0ae4436805901e20e841578bb3179503c602c800710da03c428a81270f923f9415c866b0d024b7411c81f0824f01640788515025e3f9415c866b0d02055c04c8127066649b484a806913a5055e34080070a2a539c26394d301aa1c94b98815726f64b6c96588592195055e39282392e1e4b6a078c059000e04bc43681570f9203c47f28ab707120ae4335815902c2162419992752b5a2ab493c875d0d4238c467590071f790586577859d0b0257e4464881928862afa0acc86d02721654a6981610b82044411d8b9b26f65a9499a889082af0164003812f055e21b42ed873b078631d47f282b91766049c0bf81570b96163492493070865055e2c48b210e3253ac489809b02ae2b4c45c8b5e82af06845684127800e016443681570b3a1604afc88cf11ee27f43508ab280b32ca402c800710da04bc09387c91fca0ae4335868124ea0ccc0ac936517ea5d1a0acc6810cd61c94b8792ec824f0164a9685b10b4e16ac35685cd000e04bc157886d0e760f0c7f2879b057219ac4a48681024e05140ac412782fe04440978007078654b42d8873b0f361afc7f2866b05721ab4157900f201a16ac2e685a7129209b434f86ff11e64c7c3ab88fb01360d8463a85af24922c849b2812726ae185c16c871125be2434b0c91ed09c215d4afc8be280b3001c09782af10da016416689691fca0ae416d8abd0666056c59942db8b9a49240bf812f00fe283c3ed42cd80b205fca9685b10b4e16ac35685cd000e04bc157886d0e760f0c1668fe50f360ae4335900f1292403413695ef157a0566199925f24ae598490c4059aa5a169c2e69249000e04bc157886d00b21f244b48fe5057219ac16d8159066649d4a04975d24f90b6e0bf853d083256bc66f84330e6e21520acc12f000e1734924817f00b20abc436896902b10b3609c8595129e05920acc11102b25a9459093651551056655f895b2da101660bf81112a5a16c42d385ab0d5a1734003812f055e1cec1e18fe50f360ae433586bf201e2524806836104da14f434f86ff11e64c7c3ab8b20800f2c5400385c710b601645944115adae505a02cc0070bbe0b6c02c811501d6056450b8175964e177c4954159825e177c15787c728aa50747f2838902b22c3c5bf8175169e2d5c45c8b5482b33f9419382b90d0204bc0ac927516ae5c145aa4115855e001c2ef815500b2537c3ce82cd286a13840978d4516420b6c48a8fe529561d3c4988b6317022c4447b86a114cd03ae51f84d680b30abc003812f05b601640758a17165605149d583e7122a0ae47f28681064e14c44a08b8481d7001ca9685b10b5e4eac09785c729aa0abc3e394551402535c7f282b9038613ec2ae83270d021e4c6f680eb23d228c408a849480b30abc00382db02fe04441798b2b0e6604bc50b93ab122a0ae47f294ab0b3e24bc2c9943500b222f44d284e116422b242ea8bd885e70554a6a8abb147e2c844728fe485b75c8c00342cd91de2e2214bc8490a960c5a0bac1f3064e01a40ea8099212241cc4638ded2ca637d20acc12f1fca0ae419380690efd04ae8f7907d0402463a003c0070b96216c17940f1825e409a048d1e724da07fc849400782b204bc00382af1fca1f2433f840101220dd40788b8717ce2e2441a8e7081e31c9428c970f24f9) (ReplayFast.packedGroup 6 0x4bc07596a1114e0bbc4ac80170022008400f801901ba05444ca42ef914e1c4c07587d30c0a0b9430986b3025e5a8430b8721002e183417780dd0a0219e4b92815125d61c644c642ef81d65a8403a8159025e1f4c30282e50c261acc30b8721164209bc45389d90b021c4c27085e311961c7c46488190e3235ac97882ef14da28b41e8914714e50bbe3508954825f09bc172807501d65a8400b84070c2618145418a9b14de15dc35987d31526504cad486a11192232c46792d310321c7c47b840f07a24bbc5348a5d153e28d435f8501228e04ba172c6130c0a294435a84930022102c2e6838f01ce13849278a0d0c2e1814390860d0cf203ac3e996a125da450403a81590b0225bc2f181f311964c7c38f82e514862a545408a591ad637cc98e8a3285cb101c96a8625049a19a41f0876b0142474c132923e82b316dc2dd8a8480eb056452880eb2d422a2c03a86170c0a1c843e981590c26183435a8267071e23e452a92ec82b329ac5458075151a03acb5086170c0a1c843098a890d661f4c5de40eb802e0c0407582e502b20d04814816d2e7a4c82172c95301d703ac00386130c0a1ad400882bf073503ae00386130c0a1ad4508830101d61f244e089bd07e108e64a58a9281d7001c30986050d6a2844180801d002e03ac6e7854d09c213e411c86a315262a04519967d0eba0dec48b88ca847316ec11c8a93150228cc4a5967d0eba17d211cc9570b7616042f188cb0e3e459c4518a2a81d7001c30986050d6a2844180801d080e185c010861b137a0fc41fa84090e261b5407582a30f1a0ffc16285590392576c10482190436442c23e82e50472493491a82ef24090fd628a8301000e184c30286b5002228444de83f1080e18341fe81c9039a1d8435495812d4e4bf41c643f18c2e181439083e5a49e4bc21ddca950c26181435a8017080e05644d08a7125a613cc20792e10a02297a180c6170c0a184c30d860d2d060c0454a87b515250c06306861b0c2e1814309830087470d041d1815111490e8eb45899286832a2c1a0898e873b3a9c00b439b839a07221ccc57f2b4d0e3e00b840708161734aaa438dad3a24e20e4c613003e03d40e4824684db005c203840b1ef505ae1fa806081c30044010861b01c2529a0b1c18f13c903d61368dd50039037e06f8c711c5a0e7471140df81be0e6479440df997e0e6c65940cf871e0e3464240b9aafa0eec0679582803b02e40b185df1b56037c6cc8af501ea36d4a01801d1b2903d66d48af51b4e26cc4d8816307ca368407a8d970d5a36746d284f32db103d64d989b115ea0f946d08517146e022462b81631b4e160407a875d02d60fc46ce897d2962366c1d18d9e87e31604a96817f022250c4a4484e10d3e06c20c1c9dd0fd102e657a83f10172368406f8d992a76172c3bd816d108640a40c1932113625bfa1f8c1630bbe36d457a80b91b4226c41f3c18d080e0f960c48dfc81bf27dc0b140b982c602e46cc80df034a2ee20f1c78b07e226ba06fc08918ae02e46cc81a302c502e60f18d9b0172037c5e28af486c316bc24140df81be058c0d08bb881bf02e44368c56817303d405c8d950e660d84464881907ce108c6d4880d1ebe51c435f80df07ca1b1463290291b1d0f9663090291b15037e1f28d5901be3152211c361119220646ca80f5084611ec1b088cd117a232440c8d950e6603d46d48f5f18aa0acc6888b9318cd11ee6d480b92c060d8446488191b2a1ccc07a8f5f28e21afc23d8bb712362f0c3628bc688f736541b088cd117a058c9cb8b0087cf078c57c8361119220646ca81e301ea0f9c62e8423901a36a21f3c0f5205236a47af8d8686c302e4356816301ea59f41b08afb09e62bfa1b0c0f502c60d840d0967d017215dc1f395a909da317c1f28dda87cf058c07a8c651bbe0f941f343618172078c1b0842301ea058cb3e85772b5213b423d86ad1b9911ee29286ad15f60e8c6ed442382c615dc29280f51ba62bfc35683a31bbe0f9ebaa8de68747539c44e4361817203d40b1967d0d5a2f042798bc6817336946ca81e302c615dc2db80f50e6602e46d4875b15ee007462c83af125213cc2768dbd0caa36fc15b836081731ccc0f181630aee16dc07a83a32b0a13cc2768af51b3a367c6cd92b10172360c4ff41e395ea36a40f181630b6e03d46d28fff119220641f38db3269a20346c8902918cd0f9e0b18da51b52078c2db80f51ffe232440c886d18ce21bc15b8d9083c7058c2db80f51b4a3ffc46688bd0e5e270c6d4416383c6368c0b185790b0a161c6d0971d1791078e0f18da307ce36640b1847b0b8e36a407a84d701ae36848608423092a21dc38c80090cd2379459a96a5263a36f226bc1e31b46171c07a86ca83c7368c0b1847b1b520e845828b0115fe1cbc3ad81e31386242445e88190126581479e8afc892b368c0b18da918ce317c0f189c518c9108e6d183e71b32058c222847b1b5203d47008b010742035c43b8de10d7249dc6d084f10d42108c20789c91bd10f9e24a83e707d2368c77189f2892b0f9c63390c11b45122e09d80e129890f9e23d83e70662122c24a8dc9033e05cc6d181e308f6171c6d480f518d60f340c185331b6d125624583e71b46078c23d85c71b52067c6b58c6b124a05b445a89110305122e1f383311b4636a40f18e1f07da26ba1f3c3e72e46))) (q (ReplayFast.packedGroup 6 0x39fc1bd875d0b9a149476b8ed512321c742d08111124a0d84a0a40e181c22d9c2ef86ad025f0cf476a40e187d2068c748408388aa04bc0418c971d9a0224068c1a517c9020e09780831a623254070866b17c616240688ed3280622b47368e1327820e4c0ea878e81a303845f1872f2dfa242440c8ab52bda384ca068e7c8107020c04480d1034a2e9a068d2fb07d2020c33580d10fa60fa41a782f725f626240d28bd517ae1cc41c583f917d103462c081a517d61cbc3aa890910322ad4af6930c810704bc0ac8011027a0074097898107d2051c1a381392b8e324c2db8083191a228c35180168107004409783e9028e0d1c905811d0242022c4c081392b8e324c2db813d189219ac197808305863274068872f154e04020a3c011027a00740978c490cd60cbc4c083e9268a020c1618c9d0fa210c493a911b23563224340825101165304994921d024208fca4e413d825e3124335832f07d204f40a387d30022260493a868105620dc42a78c6d19221f7c6494147802204bc624866b027a26041f483470272571c64987d32e3e1c9423692ed12161a0498f95f1241504f6097815881070fa41618147025e312419783e902b2048404193a70b1e16546498c8d0b6e04f20a3c01d025e312419783e9028e05660d28b8e828f0044624866b130237f464985b7027a32342ca808b10ba4e9c648811d01a213b4080967d0a0e233c64788f71f3904f64468b470d7e1cb4ad183d922e104be1f4845d02a21f0c766410f802206e4a8440eb802216540458e3281c311740448c9480eb096c8cc40219d523af40af8c90802f005c74a808919363b5c22e8eda803f0044a41817f02424c9200bc011002e3b6c00f8ed10b020cfc73983431a6e283c76b8b670cd64f04489809b2b523acc6a38017003e3b445b38edb0b023b5c19f8e73068634dc33593c11226026cad48eb31212215c398831f021e02245a3896119363a9475f881f1b06386200fc0170686001c00e960b01ae515c75986b91d923b5c44d86811d4a1a9420792c726562eaa00bc2bf1a6e283c04482b71936386400b8e731dae007c1f38ec91db615ec5f8401f8f3a537c5b38ed0802f4d947648bc51d4a15e415f8d37003e55ac0ae8ed11db62d9c00b401f80220afc69b8bc51d4a3b5c336802126ca0adc70c80891936283c0888121264a520c768801f0f3a04f49d1401f9d923a94a5a8485003e3aca010cbc51d4a4d9415f8d37000e0adc70c80891936002c03b891d1da23b6c087866f1dae2d9c45184852b36007e6b48ebe8033001c40940178022283c033808b00ee020c75294510cde3acc1cc840f09de5212008c011003e29f407089528023004403a8021003e005c203818d260e29f42af973f0745004600f85c900ea29d40088019030a05b4293407581c2001c010801f14fa01d44e0834081c3007c203818d12ce01d400f93070abe007c203818d0bbe06841c680172e7e260a03ad453003d00863ce83012b7e007e00b8075003e5acc4a2401f803e01d4302861304da1aca00fc075002e184c00f916908f213fc0ac87e70e264e54385401f81c20fa43e58075115e185c3028721002e1df4010801f14b2297452f86a1128e371495383791455007e03a88af01c20fa43e580210f3a371400f80e1080e03ac1bc812f0d424144946840f150504be30b86050e42101c5408239252103ae5198a35138a28ba010c60500ea005c3be80e10c2e1c84538838f14de29b4526866925420de46e28a2c803f01d42ef80110042007c00c8a9b14e20024860899481c301d40708a4701d61f1c4ae895881d703844ac80752d66005a070c6130c0a03840758007003a08e435a86a3025e051c3d983f0828f01d400b89572936051a097c075000e184c30286b5115e0e3c3ce87c712ba255c03a85df0e320024860898c81d703846f78a4481c3038430280110c2604bc1568a3b0d66001c0e480ea855b01d400b86130c0a171445784fb0d6a001c793412f80ea09b409780e100ea185c30287210c2628ec35980070f8e26f4978412f81c21e740978a6f0f6629b2097c39d00e9038624986050022184c359812f02b2038400381c983920acc0e6415980ea005c20584ff26260a6c389412f8c0a124c03a8017080e03ac07093270efa089c53c40eb8c0a184c35986170e42007c003801d137a091c953923b04aa44f2070ca45147a28e44e28a4280eb03ac03a8a47148a28f438c82e514765a8430b86050e42184c35987d3177a290a03ac2ef025e205c172807502b203acb5086170c0a1c8400b84070c261acc3e982ad15262a0411c8a6d0b0204cc96a92f10932178c4c888cd07ba038445e8a971b8225d21c7c8e714dd0ab61c782ef025e205c17282ac871f03ac3e9860505ca184c35982ef2d42185c39089bd07c90ab630286130d66185c39082ad056229e449f8957129a2c8433586a10e324b9a177c12f102e01d407596a1150a1f4c4ac82b1077504be1c7826f0c26183417786e10d7e03ac3e9860505ca1acc03a812f0b020564b5086170e42005c203813307362a0411c8a6d13224b5497884990bc64b8c46584d30e3e412c6b58a32873704cc2c08017034a0e6c4c5894d0ed225c21cdc43f14d10e3e17786bf00ea04bc2c082e501d65a8454a8a712b5213cc46788f710ca1c0c47489ad0cc2297cb53902e85df) (q (ReplayFast.packedGroup 6 0x19a424785511d95064605c8177000e0074352815b022a223c20784f101ae515c1d092770032064462182db1fae140c35c92c285b7103c2bc84f1000e0074352845710e1064608a88a125f2103c2788007003a1a940c84115a63e04520c8c0d728ae0e8493b80070d724b0c2818ebc82b7035c76380b902ee430406b85df02b633ec45c8fe682b719a42788007003a1a9486080d70bbe1cbc3d3800919f21d6c557815b0d7e1b1c67684db18f505dea2b83a11d324304a2b8c8d0172515c2ef8177001222e43d38faa82ef515c75140ebac86304c3368bb480fb0ccc178405980b23fd43378fa680b319ac02c401980fa0d0c00c407d81d601f469a40eb80fa051400c831f028e289400b817707ce2074697407786f6349200cc01100fa001c00e82db02fe04840a394ad00324c9400f81850b6a0adc15f80171a6234946248d1701721ee40c8401982fe048c03b8013028e047408882db00fa001c15b82bf04864d1407a80190d720b7407582e303d60fccad942db82fe05cc356811d290654d42d180070d720afc9a2807d003a0b6c200826d077a1b7a16dc007057e4d1412286b9056e00741fe87c906de5b3ca6895c3133a0354170844b0e222eac069889a848b001c35c80f481d70044a738dfd2a5a173418c85b102e24c949a180eb293a156c4ea80fd00c9054e3038152834f09848d3918b03f641b20cac25d032a425c0fa907a832b08040fb91ea82fb05f412e90470402445a0bed03921be07ec871407d80fa05de5b38ba280fb05dc15b81f302fa01f419f83ff007242b480d901f0b26225c6b78681032a47ea03ec17d02ee0adc0f98007268a0d841fe807d0faa069c92b82012149069e00381f3268a0e320bec17d034e05dc0f98007003a0b6c12283ff07fa0e3644d8177056e07cc0038bc51606124428380b92ba61ae4acd866b2eda3264608906485b707cc157c007033909160f982db05ca09b412d906f233e07fc188918e82fb07cc003801d2df6455403e88d104d901f60f98681178a515c8aa844b000e5bec0bb82b7003a0ffc1fe815d265243a42b2856b055e375416b869d048a091c08096d502fa4d7c283807d0f910abe00388d0834f05dc0f98007003a069c1ff934517560b3412a825b233241ac8d2831103f646220d3c007003a44e4130825b25d257048e54177ad0a001c1c686b9056e03fc07c8177071a0abc0d3843703e6001c409903507320e3c1cd90e3073b07f486f439b840607e487b43998732080c8b64399a30607f48d0438f800e007412a825b071e461c8a1917f080a1a4c40a9184871f001c0fe862b2321069e1fe81a6855f0e3400382ae834f10dc0f98145000e00741f482cd07320e3c12d91bb2312452c13e804f031e027c06181a7104e201a1ccc007102640d2166c1f3224643b488a824f03ea0b3418890fa871f495c23091b2837706ec336866b1f410e36003801d071a022c0f9868111362eaa11cc2390ce10e36003954082ef022c07f8007003a5adc0bb954103e61a041368bab00c208e42f086fb03771af47f4417783e6022c34080ff2d6e100415b8007086e0dc418c8813206a1e0c003801d0d261a34156910700c219fc0bb85e107860ef446c81bb03aa0dec11691d923ba1bc47f54371800e1ae211cc23904ba0984875436183e604ac5658b0d06c2080c102909c86c34ea48d543478f1a27821a0ccf500123f6a19ed5c301e90cbe12e826121c504be003812f00390c2e222867c86030ea41858cce825704ac18081fb18110c0684e81f723550bd64a88b22855b0ff400382ad00390bbe8ce825b22190ab615682e585ca093c48f42e5a3720954879426d84da46e4879826123a109b61368573255109b612e826c855b0ff4003801d221e467c12d8e6684db096c89f4239a386096c89841839376060a0acc00702b108862288aa082c719340b141c997ee3c4a0ddc7bf126e3d1a0c6c41103424e420c1cd070d4a33a20acc8e10566147a0a8c22116d205442768b5e82a32da45ae4147827a27b40a38151034626020a8c147011206944b241479406051c0aa815112ca067c860898082a304f44f64147827a27b45018147218204f44c08a0b0f5605444a14147827a280c86089991492067c4bd94df0f3a2a740a8895a827b04f4acb80b9000e007430a81b90c0e06ec50786b50d46484209ec0b9000e007430a81b9036a181c50786b507fa0bd43d98a0a825f0ff417a40e1a6c652dc0c182428173038464b80b921823b32070c0e11db202e47668ed5164a0e8475780090f3e3b5a070cb2501723b3407090c1192d038676a80e112d60542070c0b91d9a001c00e87c701ae548476295171d423abc20780e128aa3b5c35c87251232561c35392d111361a044308baa81c302e476687c72a423a8406b8ec52a2e3abc20780071daa0ef41e383c3116e171c0aa94d724ee5294b888557242d03462ff959e817302e474880d101723a4404481a3192d02e605c8b6701c102e65b38b25000e553c64b902910da05b405c954f192e2c948148e152e8205b476b8007003a39fc45b839f025e13a40c285cd1d5e1ae4529412faa9e325c59290291c2a5d0476b8be507923b6441a82bf1a65038659280111dae001c00e8a070112325c0708e7f025e3b146a3854f1d5e51cc750412f87d2177c0978007003a3b5c0448c9701c2) (ReplayFast.packedGroup 6 0x171c0c2953502fe17ac0b88249007611ac08582e1116201fca084159803a175c0a3823105ba15342e293ab0756056404c8593273a31a41fe8191030a54d400f85ab02c21cfc02a41918132015cb26956b03dd05662198092826f4eac118401d803a04dc0c885c7030a54d40b880e102b213bc124828922aa16820c8c137003a171ca9a80e1056e2b7a09bc137003a02f4161828d05120404284823103222e9c69390c10b5d064600e85c72a6a136c0bec17d101504de0a3859302ca04dc00f401d803a067403ec23101e901d603a9108803b06449d5801d0a12226c3408adf01ea0b343bc825b04aa466200ec387003a0b642e285630bde03d434f83ab0f8e024c5958adf16422aa4594807d164d0eae1d080bc85b302e4118841101ea0f8c269848509ae11f424b8be117b62f74278917a803b164c00e85eb01ea171411841a785b21f12007c4cb0396003c9eb414381ae050c64483ab1cc10656203860321d105f60be8195034d160e9b58e7c8afb001c2bac46102fd01de03b8d3686ef1ec44af41878bbe061caba437597c6067c64a4187811215d2083c37d06ee3a0a06bcb0701ae2f3c00c8e09011231b408381a31c25041e06b8bcf028e2c1c1f38e112c1650d40aa9457017238342818e1b1c1638647078ebb120d035e0838e13160e061c70480d71c22024c3e395171c1a16f4a908e0b081e15f400396b30172295c70b88511c1d061e0838e132182067c63640e1848605c4009852508ae400c0a3801f0b8e03840c34107820e06947044107800e17ec636837510da02240b68e191c6e04ec5e78e0d0b0602e43dc95a911961c7c8b38e07020e15a481145fb83422c1c00c8bce8123019c048407d8b7e01f21d3c351074d0eb617383ac8beb07cc5ba45e1842e0aba02cc0591a5517561fe82de8ab300b42ac40e583fa03922e9c4e310e10bc62df82f08907120c00345d185c20612250c5d1094112e627784b881df03bc003443b8126409a0f2c1e5087517268608ac681832db456b80c116210dce2d183728b8329ec0ed456387f2158a2ddd31517424bfa2dbcba71a4e16be0cf8c488b4357ac1cc85a1032a07fc10391808b430654af5906103fa41722cfc22701f20b2216ac10b05a916762c087450e8e4eecad4444d8ff21882191c6e70645025e222809686db1134019862509360db22cbd64520cd163e17c89da8b131c3c7134585995206945c8434186823aaa2bfc1a117ae006458b45759552069458c45738aee160c5f043eb8b761cbc1f583ef280915b6a188c988acb1a641234563881612d22acc62508a22cf219ed5bb01ba29fa076c0ed02a10936126833c8aaf093452040e1849a03822a8c24d2759054e1268152832309340c8423b849a08ea0f8c24d03e100761269344800f001c00e4107849a041a2a7c24d0bf5153612688128973093425c43d3849a0f4a29bc24d0a6d152e12687908a8f0934b354545849a1b420cec24d033903be12680ee888f093422342dd849a0b7229fc24d292d14f612692ba8a6709344164531849a430a296c24d1bc5149e126853e8a4b0934470451f849a4352274c24d09d1146612688d089ff093473c44f9849a2d4a277c24d0a8d136e126851e89af09346c644d3849a4d72268c24d1db9125612686a8892309343a5448f849a5bea242c24d26b1120e12696be88f70934a5b4479849a547a236c24d0d390b5612682d488c309347a04457849a5d5a22ac24d2cd9112e1269004887f0934ae44431849a5712211c24d2b850a8e12682a288230934acd440b849a5702204c24d2ac9101e12692f685af093416b43f9849a26e20e8c24d03a10fd6357801c87e709343f1426584ca0072133c2670039072e12681ca839b09340e642c3849a0b0a162c24d0589090e1268242858f093416342b185620072124c24d0491091e126824687e31ac400e4167849a059a15dc2bb00390f96030925c827317fc30190e90272518406a43e19dc61f4a1eed1f1213e49fc94087ad25050f66856908b04aa41221e8d2590e8e4a72048c09103f6081c90140e39b96038a1e4c1fb2c7d0f0e03092a8838b599c0e2401180224ffa1ddc0112b490ea60088596874700444db438f802215121c6c01109a10606008818086df0044a22436180224d0a1a1c01112190cfe0088db885cb0044a5642e380224232170c01126490b6e008861c80470044011419182fe3d042b14177800e00741ff815b85ca48ac887825b233d024e00c8007003a0e84a2b80b902ee056c0498c231f8a19a435c8fc70d4606447da96b3057e3f143408d6106662ff20c8c15b0742024c7e280d71d563f1c38c80b90f66001c00e86a30d72430467581770cd2515c2428e4305661a0439292e68127174c0bb80d70742056c75585790a2e02e48608019000e00740c882db086a0b846748fc318421cbc7ef809285c33aac003801d0d4617043d082e085b73aac7d98fb10d4617043d082da8323035c1d0815b1d5605dc05c8007003a5acc3ce81910d461704170ceb105b71d6c39787192a0e270a0c8c3a11d66056e0bb80b92182035ca2b83a124ee177c003801d0d4a13c40ad840f022a223c0c889c50cd2123c21a82db0f4e002435c89c919e50b6e0bb80b902b606444e28019188a05dc05c815b022a223c0c88669091e10d416d879d2d66277a16dc115111e))))) (q (q (q (ReplayFast.packedGroup 6 0xadc1ff80d52c4604f4073812715ca02e427a8aec81cf408457640d58236039c04282b707fa0ffc00382f501aa04840b380b88243048443a825b0a620eaa090d1a7237a462c1768b1481cf039c003823102a6016427083ff024e0b54b8b812085ab0b5400342ab855613ac27a8eb885573a7c2768e9a824305fc18c812113a9049ea73847481cf0adc17a405985b2001c07382b7046238dc17a805905b2001c118863b0566102c1cd80e70d3e021415b83ff0f3a1f1c05c81370796026409384592bd5049e5798d350e5e5244b82870511ea22f4575874c80b3001c15982d908160e6c073869f010a0adc1fe83ff0f3a144c2a4815305ba08c418385510916173434782ab024e5dd40bf8075220e0e74088839900b212ac3e380b90bce04dc6a487231a6a22c49e7893c8a93001c29682d88a270b6400385130a5b1a4c1834513800e0acc16c840b01ce021415b83fd07fe05fc66b803b003a0e761188e372c462ffc556837b10150e6e16c82b3000e153418442c18d2614620f7c54d110d039e16c800707fe0acc160817f024600740908319027a1a7c04282b70f3a153411880d50b9a11d40f7953501ce144c443801301724da436e84ef0d7e01d4380839911e2348c692951b1a71007615983ff003a001a09bc137000d0e661cc839b04b6095429e81fd22fd0e6e166839b07390b0621b82c102b90b6608d82d8865349640fe91f680b32ffc9d5805885b30b6407a828d051e021415982b707fa0ffc003852d01720ca40dc85cd298a54b40bf95352c4602a4090812308ea12e2032c55b0abe019223ac07f03dd0ca611c83ab065211d45d5452d85b203d4146828f056e001c11c83190eed0b6615982d90a5a0acc9d586811a6a0acc05c82b72e0a2eac003452d81c234d216cc0070472001c04283ff056603d423a80b9051e0b645d544759e9e05f216cc39905b20ca60fe820323161bac8c6430d83fa080c8c542f782a2188c17b825704ba465a17bd235049e470a0dbd05f04ae41b20cbd29d214e081c92c4085810a0a2408d80f48323095491a4085836e021402b8007046204fe0bf952d00760b82042c29307fa04fc32b94c5010904fe1fe82b3052604fc0e38085810a0a4c14482b3056e0ff41ff8007081617dc3bc8ac1031e05964108432810b02140cb82b3113502160cb866103220acc1ff80070b2a021458195d102ca12ac2964085832202141ff807f036e001c11881ef8b9a17420cbc19103de064414482b307fe001c8f0819702ba01d4160c63f008207320f7c1c70b2a0a240038197000e0acc1ff854d02c9065e21b807482cb29940b28fc9113215ac186419185260a5414482b3056e0ff41ff8007032e0bdc05c854d0462597c9d589f50322116419481ef08ea0b042a0908704aa411223ac5c50b1607c403a41ef88ea34d209fc549033604fc0f7447595e611d40a790c90d8a2ba223acbaf138e2eb222cc5f52e0a34d217bc2b705ea0a4c1fe94c4832f0a2415982b707fa0ffc00387c70a9a11640db819705ee539222ccbff1e3259ca1d4c3a92212098491b43a984ae095489a4329a432495c12a911485831a7c3ce800706660ca405c8aab0a9211649d589f505ba5d0c160870511e220641d48ba5172a271c5cc43a996860ea45f589c728de2d621d4cc2b0e323092070c00701c20ea41ff823107550ea6070800706e209b407a83ab2b7e11d406c8bab0752024c05c82c50dee1bc4147851a875356fc06c83fb0372001c2b1843f051e108c34c875307520d7c9af82c5001a006ca9093ef2975158e3cc8d290f2d11d6112847487570b649a340758d9e01d412a83aa8a7b4644880825b242914c687781f521f9038607082b30172001c11885c70a6254d407a8185051e05c428d82490d4a1a8c8aa8d5f0cd62eaa298c5c701c20acc05c8007046254d407a818502e20924300861122aa1c8c5d587470dd6143a269c5c70bae54d426980f48a3744ec952825b2399143e8e7913d04b64a9a26dc14f214d134e0c285ab00f9128635286a316c9125ea9a85cf01e90916287849681c35c8c00380e10489125e9aa82388867436486b824f21b50eae12790ec867711b41b1807c866b0cd489b91150e8a44e219ac9850e862e32168c1ab05a2098412a8f00865f1c1c3a084a085d314f400342d9865e445c12d91a685a30b448808257222d0b461688257226a1d2489f42d1a2121d2488742cda202093c87141ab91d65c2c92b874324b501f6236847b05a2090a00fc01d057e08c416e885526a64eac00f80b916362c9cb878669226e096c8e4401f803e08c49d58158803f007403e82bf07d2084c10d822703e602e400f892702c2059e3518b2882c305840b390a724b246d48fb92a7004e053c02696690c5d059e12d91a720da473c0a782e9155105861f4904721de445c87e913d029e18bc417885f066a0cec176874522560ff4136401f803a07cc2ef80b9088a4eac33b8411003e058482390ef222e43f4015814f009a01c43f687f11056217c4bc8335227a0bac3eb911082c3096c8d3906d2316053c2d4851b0355007e0a390a724b2053c554807f003d01f610d807c82b3153479f407d8b8e43040c28ee30b5605c40ac85c70bae0ad41d0816700f905664208b18803b056400e8f4f28fe1a020acc01d0a6205645d5801d0a6203d444d8591028e) (q (ReplayFast.packedGroup 6 0x173c16b85192daa41dc0d383ab234618d47bf80eb011e146c287818f0506016463e8c8118f231fc276859c8137026c0038bab08ae1ab4118409b800e021c23685db057e006407684570b9e11ec121823b075602a42a2952d13ba03ac393809a81db1d94003808708da176c15f80190d5a05cc210823113ba03ac07683ab0e4a026a076c2bf000e26742a2830f024103ae0c189cb0342111a04dc50f0e8e0c3469a40878aae13a2042c3fd0036047415f801901ca0074003808501fa03d4118854d09fa141c518830900ea021ca278682810f02e407581a11aa606ec6b94085810a0ff400d811d057e039400e83ff000e03d4118854d146238dc00380f5046254b400380f50a9a0c2403a8231220e00642d8946b10fe0e6437786ad0de601dc99e40858036039400380f50462054c244955902fe54b446a804305c101666268b970666339a00fc51105ed006e00d8059026e1f1c00e80e507fa0ffc0038159013201d411885c510b6007c06b90bb16560ec42fb4059800e01642e6885b010a006c1ff8153024e0bd2042c05907fa1e74042808719ae38dc076817f0222001c04d812316422ca4a188b2681372ffc55680f12a6e459c2c08925013657e2076c01b000e0214072815900ea02e474f86691d9d021e2708059003605fc18c8e370b9a12cc31e80430a7610bcb8b82f4810b007400380d500b101fe166911280b30dc400dc007003a0b1407283fd07fe1e741d580f508da0164270801b09a603540bf85110a2a1ddc21c847905ae54d444486010d36172c0428449010e11fc62587c90aae01fca9b8bff01e2128428787191d5616741a04087814a06e404380ed117504863cd94d108f5023e8de912b04b64a0a03fc5150eee01fc4e7401b800e039400e84d30f92001c07280f50d32007424b85cb0b46016426980d50a2a0ff40bf84230152006c00683ff0a72001c07a80d500260b140f9808f2a2a1c94aca8161082202e202cc007003a039407a846d0472016415183d30f8e03540ab945f02a10166072801d00b1046e37c86f30a350166003823901ea134c06a80ef00b103961ff800702360abc10c857d01ca1ca4003801d02360abc10c83fd024215f4072813921124204130903a8273050c003821904120afc0f98895000e04e432683e904ae42cc176827106aa076c41d88730766062c0c7905301e6173425e848907c60bb41aa82710c9a076c41d88730766063c82983b50ef620fc462885f106e220c08b8493217212c43128ce1219e1a2c98582370006104c3348336827341ec83a825720e103961ff83fd02360abc090857d0286082410c81f3000e039409c825704aa43f4003825504ae124c026813b027a09c44df912c827b04f40b392ae827303941ff857d000e04e40a5d25904b2444a09cc57d000e046c07283fd055e04840a182090432086c0f9813923ee096487c4139829e124c003804d02ce0f8c003928d24fe0964138866281cb0ffc1fe811b055e0484249857d028608240038139242a475490f804d01ca20dc1f188831662488209cc0070afa046c1ff8139243609848804139800e15f408d83fd055e050c0f9814f029604e4aed416788a22cc401687808297001c2be811b055e08248ed826121e904e61f4804d0271050e10d800702860ea49124143800e050c94e82592245050e1d4800682770f8c003413985da0c1407241218afa0abc1048219043607cc08d83fd07fe001c09082b9081204e409d825704c244040a7903a827704ec929814f213d04ee09d91e324ae423c90a82710f5a0f8c92a413b829e1ba48404139827a04e426d92588273001c09d8139029e434209ed261029e42ca09cc00707d204ec0a78139211209c483d413ba436095488b4139829e431c83d874705da19342e0412182fe0abc104821907fa0ffc00384090082048418984bb021222641f1959d0251048608d83fd000e04840ca836a8243001c090811b07fa27e409c87c7088e484473e413987fa046c003801d024204e4aed90c1074e0eb47734139800e0abc020812102720fcc00e83a5122a08640da83ff0f3a38a42e387710632164c1b0413987fa046caed80068243177c15782bf023606d41fe80070706048409d94c528460eec19e89cb0a2244c40c892968243177c15782bf024205a417a4121800e05fc1fe811b19ae576c1c185df055e082400e83ff024204244fc8129080e12ec09c41218626050a08ec7c70125046e00e83fd000e047400c82bf089605fc08d8888823b090400e83fd07fe001c162821902fe048409e811d0a4a101c9eb8888827b05fc08d88890a4902662e380992905048600383130976226408dc0410212519429240eda60a15a41b740d58b9a54b404cd53502e2090a042c55d2a3901662708151262a055a00ec01d07fa016404282b7298a38dc076408581aa02e402c84e1056e001c04286a50d462d949d585c516b217ac275855b16de47f414d933a810b046c06a80b90f8e0164270808505660adc1fe83ff0f3a2ca41c38b21024202641788b2a8133171c2f585910b261a042a085f501324252090c1210b8e17ac2c984bb18322aea090c387164216fc335857b0e321b04595411b80b2138406a838701721f1c15982b7000e34d45788af3158241345758b210d4616fc448811105e20ebc0a58ae12ad62a9206ac0590566) (ReplayFast.packedGroup 6 0x4a5c0f99125002600dc8ae4105801e429c07f929703e64494009915d04ca00de22a83f9253a1014946400f801e4a740f98a6323ee07ec92c8639043d003e03381f30026457433081ff032e47dc12092270452003c15880d6801f0fe424284d7251a4a9c8bb852b006e04140079244845309ec1398277254a47dc4bb9282827757cc946404594020f0a009c0f901fa4a5c8928013051a0114114823707864aa4a8b952102761a0494695e3253904ee1e195212a2e090c95492970492190431b87ff254e4a7409d86fb26a108de1148045236a004c146912501fa4a5c07c90a7046e006c94e82c308a6081469f8321106108de1148045236a004c07c90a7224a009c14e91f703ee08dc34084450b521fb441581be84930f0c12195172a4210a211bd15505ad08a602291b5002603e48539125004e03f40f982bb054613fc95282290be608948fb9259009a193cb1787eb1b96011cb1b928305d60d749224229a54a07cc94b929d2532114c3258627167a19cc8fb88e3041e1fcc1149258808b004c89280fd252e03e4853824104ca47dc16b804d0c0208dc1278027089e01b43f688830a5e4a7410d81ca8027449491380a101ea03f494b80f9214e004c222844f08a64a3494e80450c8a127410d88df039a47dc95283650886119a009d125244e028407a80f9214e009c07e92970492004c946847d0936127431c91f7049e013470e806c802703f412480f5036a0114322831902fe1e1c25b87e50b1a004c10d9384849f053c0a4925922ee085c82d424981ea0924946870911f909268929227014203d494b849b053e587494e817f0c5a086c1ad92a6815723f43f280ab09a9090e48783c284774a742ac823787c64a32103c44508a210b494641d79946336c38d8cd4823f006c3e94013867e047c009901280fb16942d5817300f9074e91e8261221d04f609e95eb03a6392483041d3840a1aea0acc5610fee188209bd0d325a64ba489f920d026e048209cc20725d1015e02b876e825f1a241fb410d8062165a072c2bb0562001c68d800b298a34740d18c4681c3115c04d40d987d2061c59140ab8aba533a049c0e5171502160bf81d30309007600d94df283a171cadf801d00ca024c003817f2a6a101c3f48b2701c212e450b815a803b006c00e817f008204e200ec06501560dc431d86330796006c0038fd501262c9c0429587286e007416240ab80360364adf85c7144e1c94055864681b356fc2e385ed24ee109c0eb40ab803656fc2f6939d00ca001c2eb868101b204740558227025e316c0ac814f13c5007600d80650126001c34f863b06e218cc05c85c507964c3c7ea810d02fe54d43f484b900ea17d400e410d877e0472048c0910219032e73b837b1d29032600d87cc8157180424180a90156001c19d83630b660f1c714400581920014065420b8f1a1b920fec2ab017107c6b2e862082431894090413dabd6080c09e41e384e608820edc223017907160168451009a0dfc0ef40ad82da02b41c740658f8e01920ddc1730b9a0e320dbc225017906ae009801528ea09220c8c7650f9d003e17c820b001d0486228864d024219d20c1c343063905a641e88092c81042e47f86b6804b0e24a3583948017042c2e390c1249254d40bf93411dc6002c01283830076010c15d868111360aec502834f222a49940b49219049618240f695eb0b6d05a68d28631212a0aec05080af06721fec3fb926d1bba240407e961322a657ac1fb963b24e104a605c89a3180d042e2e3818502de05fc771810b0251026e04d85f682c318c402681c4821739942e19341028e0cfc00984c30b16170cb91810b259e2b3447e860102c203d2085c10b02c203d40f882bb0a85058612482b10495056612981b704ba093c8444157982e067c66e4151a4f2098488d414b851a03d2047c08f0296098412e90e682971e8c8d6407f80fe4d3a0a1d1cb231e07fc837413d83fa081c82e413ba2de08140fc9074824f049c09d825904c2485209dd10104ae052a093d21b222e095492c412188a2238c3f985a88183085c112864680cb019400380c105d203640ce40c18182019400383fb0ac656fc06c80f5024e0a3c2ae87390be24ccc28182c481830dc42e28065277a15741fd879480cb048403285ff01820adc30090091dbe1e4a060c127018203d40608065024e001c31c864305a22c9a09cd03302de520a060c12700ca18cc31f83711616001c500811d09f60f1c06082ac80cb051c0324137826e4bc43a392e8826f1d243a292e680cb01949878139000e04dc2314139824e001c07a8137860e15443b1879280cb01941b880f5024f288c003843f0f320f1c2a5406580ca40243c94065800e1254a6b8b0b0b8e17bca4181cb070621ac170820900c904862ae94d6823b006c20040f183c61c641f683ea81db0fa40c340e58ef6285a01bc403006e10544768880818301d407980e502ca0304355874926950396079807f0e920304219825501d901fe03f82550a79026e072919504b6026a076c25b228903962fb8255013717dc882824f21cd021e1478366810b06ac19a825b0d8602148e98749239102163a387452395016699e82ef04aa093c878401d863e03645908d3515e60bc4578401b803a006c1fe83ff0875007600d811d057e0064072801d07fa0ffc003808508da021c04d91550d02))) (q (ReplayFast.packedGroup 6 0x1411185bb16d5003e00690a722ba449494b84bf0062027c2cd91f7009e041414081f5018e496440187f9001e4a3424d80b0801f11c4221400da2ba4a5c25f9125013e1afc006929d001e449494b8005251a12d4264849b262a2d72007d2970c6e003c0f981f7270647da007d15d020a04648fb400d8c4e192c379820508a608d2002c045214e004c8ae8005253a449400791b5013e0f040068045214e04bc00780f50586015e00d8062801b004c02290a7001a001494e9125001e46d4018915d00ae47dc1079259029e03164d480878fda20acb1040578576004c0228101214e04bc002929d001e03d48ae9125013e0304941805700c6405415d8045214e04bc00780f5202e0cec15f85e50f9d015e80a82bb008a429c097800f01ea405c009915d224a027c002929d01824a0c19d810100ae021a060c04b04fa063c4e682d2810f0aec02290a7025e003c07a806381320f0a02bc045214e0034002929d00264574892809f0f1a179495282810156088455084bd251a1114254850c808b003400780f500264574892809f01fe4a5c02b82b504220afc15d822323ee496408292a5087e0f4c2ab806325061e34022406384fa063c1f78c7280af03fc94b800d001e03d4009915d224a027c02b91f7020a4a9414780632666021c06096b30785018e00780f500264574892809f001a03fc94b805723ee0414952828f00c61b9402280c1801e03d4147800d0026457400d878d05864a0c13e80e480c7196418c84d880af03fc94b800d000a003c07a801322ba0a243af9035254a4a6432f84bf09ba3592006c005253a003c07a91b5002645740f98203040a07e492c90a723ee03fc144875f206a40c494b9299254a197c17f8303097e1374941819b031e33ba002c00f236a405480b8005018a17fc02b90a7001a47dc10981eb03da018c060820124b20aa4340859125ea0f0a060c005018a00348fb82130026003c07a85370c3e44948da915d013e0432006c01322ba015c853804b000a031431b928d080618d4953861f0c02449400791b5006206b407a809f03ee056441587d912f2584cb23810324b2091c2e7917701820034161801928c90566009915d224a003c8da803100ae429c0fb804b0fda01bc4d48445029e110c92c413b889e126ca9e951080af001400791b500264574892809f01fe015c94b91f702b24a94082813b10cd0566009915d000a015c8fb804f01fe4a5c06286371fc2089c946861f224a003c8da803101ea03442fe84bd02b209f4941834707864c5c34041598936027c72080c7100a200c44287f9260602cc71f8065058504ee00280c50c6e4a3489280ff252e126c02b91f71fc2004c8ae86bf050212fc71e8d5908850016892800f236a00c407a801322ba027c137828f05164a94941812f214e03fc94b818f097e001440187f90162124c24d813a825f004c8ae800f01ea0a248fb804f05164a0c14792a504de46d4892809f01a707dc0b4963e818b003c07a811923ee03140f982bb044e08948539259025e4a94328824d2666034c33c412f8026457432e9124818b004c8ae811923ee013c00791b5224a027c06290a701fe119494b812f03ea496462892a509ba193c14084bf1c8e031c37a8805255220e400d844303c2022c548412f818a429c07f9297023247dc00780f500264574892809f020a4a94328937926660c64b6a40c58026457408c91f7009e003c8da9125013e07dc62892a5050258c441e87f3101226a4061818f029e067c941925907f6346a055c04f0502286a007c00f0c7212740ac91f6801f08dc0b1812f224a02ac85380270026457402596d722ee0104007929d018a05648fb8209039a08a4946824300de111410385d909523532121c09f0f1108a6013809f08a21e24a8840c5846e058c09782290026457405590a70096003c892809f0c8a278494684512a221fac3f688011106031429792970a060f0c0c7878d250508de11491250156429c013801322ba012cb6b91770082003c04f826f05620ad406381cd07f2201431c928d0fde4a74228806e84535b5c8bb8041097a04bc0b182b1056a132a0b1d2a50156429c892801322ba058c8fb81590502191431c928d04424a720b1d2a50156429c007912500264574104824114c6489c94e827b1a3e1a54954801b058607c2097d6d722ee010409780d102b247dc104938482b302ac853800f224a004c8ae816304ca05649134163adae101c8bb412f8156429cb6b917700824494009915d05620ad4147829507f2073491391f7251a18e40f1929c8157003c009915d224a027c07f9297015647dc08292a5045204bc25e8237244e090c158829908aa4a0c0b1929c848708a409784bd00264574892809f001e03fc94b80ab23ee041495282191a3e034427685471a3a001c005423794260a3c2ff93328453004c8ae9125013e003c07f9297015647dc08292a5043209bc139827d244e4a0c132843107a60ef4161412f8026457405591f7009e003c892809f018e20144018839022e07742fc864d253a18e422a8a130466489a082c04f05022872055c0ff252e0864892801322ba0904531875f244e4a749529299025e12fc1fc836d251900de055928c801f05fc00790a71a2a00dc0038105244e003c85380ff252e004c8ae929d025e4a943af873d065100de00790a701fe) (q (ReplayFast.packedGroup 6 0x4a5c000800d0d7e00148ae809f097e02ac8fb8013214e012c4f7803a802706d401e820d0089000e00680050026099400190a7043200c405e4003810e0034009824123ee01341328001000a02f410b821b24b24a740a7802f04de0a3414583c922ba4a0c41e80c10fe6000c035402f808e0992009d227005e004c853868b000a012405e9125004e028405787f7120208cc13782c880930004002801b07864aa40328caa806b00041b280a1224900be0068013214e000400282170436082492c80b723ee053c026827503ba20f43f98aa900d601cc815802d088a21849464013801a08648928005006202f401e800102fe0d6c953801322ba03ecb74847707a234d2009c0a1001a0fdc423936d00690006006800503e6004c8ae802f006202f48928265013e489c1fb884726da000494b8035815e02d401984932c224a32000c3f7108e4db404f84bf015e00044f7402f801a00bc01a803b84ca489a01ac00d0026457401790a703e24492017c1f3000a02f42f081cb0c72065a009c00d0026429c01786390be647dc0fd821f24b100be00990a7001a07cc002929d032e07fc8fb829304820a942c7922725060dac90882791611004e0f9800d000a405480b8035224a003400981f3000a00c405e8265244e028494b803d00a602548fb8deb108e4db40178329253a11c49468033093602ca017d6e922ee00bc0574013a24a07cc0068005202a405c01880bd04ca489c0508013006b0a4c59f81e52ca5004e00681f3000a00c405e8265244e014c01e809508d64a3423b929d088a47dc1948deb043a5ba442292a7099a45da006d1b5001a004c0f98035214e03d401880d2806b08140fb80c48027003401d80f5006a004c02b8047800a0b1a01ac64f0c960312009d125007600348da800500264a742f9836923ee00d441b882b216100d692c800d01ea029401d8035214e46d40029637008e0b9c1759283248a234c084814f02ba2aa2009c007001a03d4052803b006a429c00991b5000a405480b86271a7e20a44198dcb118603943c286750de2111422892a9251a03bc28a84a9094a01240b685b3032205ea024c0a5000a405480b89cf098a01248fb962d284a09fc173928306c60f7a077c6f1255200d485391b51a7e20a46e5800d01ea029401d8013000a40542f280ef165a4304b8089cf098a081c02491f70c0258b413f81d9250503be86080f281cb001c01a90a7236a34fc41887f300a2003407a80a50056001407291f721821312072d125000a01342d4806b0cd205145a490c10ff901463e983c28077052c006403581721afc007800d006a4a740a5859e806b003435f800f000a1a54954803502960b1a01ad1b50c4e003401a92590d7e003c0298013000a07044148dcb10a60144164821123ee038c02392272506273c0c9803b2dae45da01dc0a500a6405480b803b021e040c084924505d60b3c1a8817b0bca1f4a028c293051a47dc0719226806b1afc0078013001a46d400296e90446076c8bb803505920a4c14691f7244e038c7a7882928664a72009c00d0d7e004c8538051044603d400780d3800a0a341644051801a46d492c8051040607d4062d29d0be647da028c17f001a004c8538053236a1afc002803b018a4a740698829001e089c04a80bd08e20142069c0c5253a004c853800d24b246d435f8dcb01a608548fb804725060a84007859e81a724046e5800d0d7e0014913800f0be6089c8fb80bd0acd031694b86f30171004e00691b500ce00ac00980d30be603148fb9259101606fc02691b5005611cc41840d3a52e1afc94e92990c4e2852062c013001a46d42f991f703ee034c062922681a707dc003802b00c6051484140c5800a0a341b44013801a1afc0028013018a029414684ff08da11040699259044a03bc05e40d3800a3c2c0029603058d03168da800d0be647dc0fb802b000a489c031814f24b20894062406384ea58fc41e87f3009a01aa009d1b5252e003435f8005253a4a64313864b040a114c33988e30fe6021c05e8013244e11bc8fb820f24b2053c58f4013810e001414682c6801f006c01892a9044e4a7434a80b8801b45748da8005224a03d4006800f0026429c031801b07864aa40328a1680c7001403182c705924f240f991f72c62113441b40638096027c137828b05124a0c06991f680271664007c0f5236a001494e800f03e608140fc90a700c647da007c013251a4a748da912501ea001400790a700961144a88955d0fd6372c043963123ee0a24163400f81ea0014007821100c70a241648031800a006c0e183c2801f46d494e8627224a00c40074013a53a00140098063214e11ac11182a680c746d4002820500c61fac3f68dcb105658c469f91f7041e031605e8087803600741e14063a36a0814892804b006201bc2228005013e018c8fb9631015620dc25e882b0ff234fc135824480c746d410280f5000a083c1448add05065a1c9414013a36a4a743139125006249641018013214e012c0629177010e01bc22280630a764a9a043d1b524b2080c8928031010d03161018031029a0312031d29d24b2080c4bc8619106100fe222853a802746d4002803f08d65ccc007d64923ed00360dc915d224a027c35f8005252e12fc00690a7001e4a7494c836d251a00fc0099259040604148fb8211008b16ec5744013807e) (ReplayFast.packedGroup 6 0x4460780f1182901ce0d18cdc80d3069474f406783463a7a023c04719b501960d283cd16ae304c7818e371e72481c3998f871c723d5401e405799b201160228c8c808f261c0788cd5034a03b41f38b94808b011474f8047008a022402881fd237e208a028c1a5182d011e0448045008e500c0284053800a1f4c01c40519dfe06945f7404785ce0c94023804906f200141a487d307c9012679881a517f5011e0028996808b4304646403d807a3e3402290c119a501160028f53007a3e34771819f181900f60028f93008a3cb47a987bd007a334c5278f9116a200441e68f8b1dfa0c9440e4045800a3d4c3de803d19a63e442c08b51000a293c7a980111c6e3e2c7c08d6b0e325b2c4908f95117a500c81b8efc807b00140d18f528063127c2289122803b428424f903e8037001468c8d2106f2346a00cc005003a0d14002801b0062007401e8ca100323bd201ec01d0062006c2c2801d0036067cb38401b806200746919457074200f403389d7008a39bc00d8caf194a329c65189c51959006e22e801a808b00141d094571dda2fb42c38ef3000a3bbc2078e6f0cda13c408a845a807b001400e803128ae00ec01e82b1001500f65ea8d23065a00f4034819f194500f6847837d033e32ba018c147006100ee0028e62806300140188319108600740bf95e1120a430408880111c6e00ec77c8ef51dde3bcc77884e528623bda01dc01d17aa06948608e6c806300144218e371a46430401d94c5007a0e0402282b103d200c2022c005058608c4148817c807b00ec0bf8383015a135c132403b9a4605fc8608e3701b60374b29803b1a26073c07e809108fa06a201dc00521820e04018c7d30255007e172817e803b001477180051cc6020c738401b833e2fca00cc1a117d9001eabc8112800b001415f82af003a001415f803b0036007c3568371007a047401886df003221f41db96dd000e0eac0c68327039100f600282bf0036007400f8019007a0d7c1a5403d803a19fc01dc0050036007400f86ad06e2001c15f82af04d9001600d803b000e007400f8005007a08fc211942d0cfd00f6002801d003e00ec003867f077a51dc988835f13561cd4aef8564800b0014003826d003a0112017d535005d00ee01d8005007a019450b8176807b00f4022c3710d5a007a01ec00501e900ee08e80050076007400380310cfe09b201dc01d003e04741dc803106e20014003867f01aa056a01ac035000100de1458098806b4a8c37592aa806301941de801e800b007400d8007082e00e424783e3003e05cc0188035045600dc4d5867f000900de00f85e1006e047201ac03519ae00de00383b7032a05fa01ac3732a6900c6003837108c2505200fc01b003e001c2c18038803f006c00f800700620dec01c40318afe322400f8031000e21b405c86a30f722c5c8148e37108649a41b881e9241900c615f8b16803f007c594801917d1007e0d08007003e0e0cac784ca803f326c018800702da00d481488bf078a54b400f84ff298900d60188e831c6e2ca400d886d000e210c15f81e9006a02e473980d700ee104411681d523b648342a793a2806300c41b84035803600e2018ce37193500be2ee84ee805709849704013891a235a006c299041500160028007001a09040e9400d8bc2001c0a8800d16e2098409c90d2801b001c006801304c2121409b4005800e07cc10d8209042e00140a8800d0026098486992d325d2483409b802d08a20134204807122fa1fac0d981c524a20b9c0e84013a25e44fc89c904921fe18a4228802d009a19343a8400d800e0034130814f209100368698137029a10248be4005800e0dc431f84930a5a0f648879233243a477c0028b31009a048444081671b960cac0ef4005a472095489c400389c6121c21a85170b7a103c197400180024a940018299002600ac001800d00024a940028b4d0baa019404992a88057000c0068001254a00142ea92a9142e01945a487b31695004e0018001254a0fa4009802b0f6e0b7c954402b8026000c00092a5000a2e043dd85d52551004e0028b87000a00341f48ee315520cc400980b90056067c56d8ac50e5e1eba015d0c10019004e0018001254a00143c68b830f824aa2007d0c115ad000e0069283000a000c00e8b1880070fa4001400d8786006c0284003800a0fbc92c8003058e0b240f982250446083c10b929d214e47dc8da864d009a00aca19862710524c246e5839303b9000e00092a504de0a6c14a828f22ba47dc913818f009e028c00180c3100a200c41c811710d208bc2fc838b03c1000e00092a5000a12448ae82c7051e489c051829523ee013c13780bd03e62794061864d100a4a7441c81b701d24962000c003000200340028209001d000e8fb8001000a000c007c0490179000e000800d001e429c00192970436332c11d400f8002003435f8005001e086405e4001802600340029015202e00bc853803d000247dc10684a32e622cfc2ca829303ca35ba000c00d005e429c01e8013224a000c94b8001000a099410c92272eea038c3fb80b5286a124c073402f80ce00bc8fb800d04ca00d4913402f802644940018001001a1afc0028265041217cc1498b3f244e2b74b29865f04f2029c9418141005e0f6c3668af2805f000c94b8ccb253a000400686bf000a405c574836d0e5600da009d1250006)))) (q (q (ReplayFast.packedGroup 6 0x114c03a41298c7a04a44308429095612bc253852d025f002c88386db08a613e436c80748257475412890f8825304a4255812a825304ac25781292756047a095d73702fd04a62f48038824f049ca2b811e824f515c01c40ef81de03ec01c4123a442113c91141218c7a14b208ec5090461046631985070d6d045e37590a923f21eb49474115a44a11449104113a23e1564891410f81ea085c093410da2b611448ac4109823e0042046c08d174e0694698410785c60322082d175251614ac95040eda0ea47cc22891f4817f11f405f800a8197041c06540b386322412043c14705c10206040800a801f021c059800e81b310e400540b381b202cc09985c880cf1a8c03340b3a18203ec5548775016502de2c8800a801f03b400780ed01f62aa40cf80b681db2dec07680b680772efc01d839f011500160028490819700140654025800a0092081c005025103ee0028ee281e70014b9540f1800a1f82077c00507c103a6002830081bf001406f40e7800a0e5a072c00512fd038e00288a881b70014b3140bd800a02f2069c0050585033600282c6818b001474440b7800a2d2a059c005169902be0028f668157001466240a7800a3d92052c0051edd028e0028f68812b00147b84093800a3d8a046c0051a4d022e0028e76811300145fc4087800a2c62041c0051d1d01ce0028e9280d300145e84065800a331a02bc005199901260028c8a808f00141a64021800a0f7a00bc08b0015004601080470022005c0d181a5009238dc0448bdc8093323c2e6953500c9005e0088021008e3ab42e695351cfa3b441bc80388023008402380d9028e015c00b971d00220dd200bc02100ae124c1c0823d00ae008476180171d72011c06c838101720124b9f80dd116615bc47b831909b2137c76884e10d7e50f202bc0170042011c06c83810172068c0d284f300ae01ccb3e88cb263e01a4044804917bd01a605c84f30926015c039967d11962e3c64894e7113a04540054057828e5c7404140178042011c06c83810172139c02b840d002e068c0d285b902fe051c088806900e6048c041c011171d01ce649808917c101a62bb944c802f015c05c84930042011c06c8381028e01cc0bf83e729ce005c26387e508923adc350808b0c6e09b415d87591a61015e05c8021008e03641c0805700e6022400b8c9500d20ac443d80d680e702e427384bd0042011c06c838117c6067c64a8ed10d4200e41bc8e7d00a250347698a8f2d761d6cb704069892608c41be808c80cf0df40004057808e06940d1802101b202e4273805702da05cc032c45f0071015e0bf8111030a172c02b8089002e15b4649405797ce2fa4a188be0808f001401083810172051c7478187008e322c71b801101123a2474685732b52232c98f817f0222107ca0f4049863205fc4828111282e002a023c00500423a3c0c3838113a1008600295bf283a002c0108e8d16320e840028e9301723a244e28e9480430014771802121822102010d41d00162804adf85df01720e8486085030042011c02496d70089012605c8c9302be3b1a023c0b91d62117464740458ba60c5437591d68043008405c403da756002a00fc4892996002e05c8065001601a4005801f21820252005c01f007a011400583d528462ac201ec073003f0114005804700a23232005c0050092007c023804500ca32d401e8bfb00ae22b4005806880af007c59d403d808e007c65a804500ca0554294942f294e3a7c0b58e251e5e02ec71b85771e5656a4464889f196200f406e8b3a80930124033804700ad019e022801f00ca508c1ea8f350d460df40008e3704610126023804900af336403287c1008e007c65a8173008a1d940338cdb00ae1a8c1be81d700021474118404980ca007c02285572182012200fc01f163501ce0238ace803f011c646814700ca007c8608068803f007c8608e9e803f004471b801f00ca302c6078c150aee0de418b4051915a1d941ea81791dca1c44408404780ca068c03280451d3e055402387c1033e304a023c0451d3e0554032818b033e3a7c0238ab0808b0014022806500a2020c74f4051808a2d6c0228a6100ca021c66e817f05ca0142033c0a300ca019c022809300e63a7a049c00500ca019c02280931e6e3b8c1e68156814701140338093079a3cda049c04500ce3eac002804500ce01941bc807701073b8c60b819f2182337203bc0050f9e00e2033c0650106019c09994031919019e033940319b1019e033815500ed019e0338064810701947d4808308ba2d62041d40319b5011e1d080cc808b0114049972301050116049808300ca3a7c0228046812701943d289e68107024c002877b0106171c7938ee300ca028c27d80a500ae04cc03bc077182502960328c15033e336a051c0830bbe01940518fa91f4e336c0af8f888147001404185df1dc603343bd87cb2b7e019403b8cd9196a3344b658cd4812b01dc5674093a182020e0328045010601947d483791e65020e03280451d3e06940d180931f4a296c7d48f3316ae020c1c8829703023e1a049c0651d3e068c0d28c1500922e5405c8391052e38dc605408783460192041c00500ca2e5466c8ee3008901de0cf8065800a3a1a023c1a300ca3362022ce9f01da3a7c0d18077008e3ce471b81352e7e00f40228e3b06ee3e2203bce9f034606944b68ab1172a) (q (ReplayFast.packedGroup 6 0x34c0f98031044a084c03f9183029e09cc4d487eb1b96200440d9631018e19248db84bd146100c606981f3001a00bc002801d000e00a48a4800f2326027c025807d235e000403a81e308a2460c0059511041e141c28585012b021fac03f932309a220040a7882501862f4c0d18068805f000401780010d2601f428c80be8053003c0008029006200be11884ad005d00c60038100805b141c2214029800a0004006801d005208140fb85ad038e04aa014c0010052124c1184029800a0074003800d02ca094403e8935009600cc0149215143e1fb4037844508860452014c14f1c3a26a2003c00701fa003a003c001000e01f405f8633001e0ad42a6867a800f0004b0b8005003a01f4006893501a603340f980fd017e084c2aa822500b201fc0a7800704a204ac910812302c1001e8c980632305001603e800721b600142f98293017e03f40664005800e436c03e911f001a4394318801d126a43e40fb802d017e03f4066800504de449c014963e805b007400690e521f207dc0268001000e436cb0b910300fa447c31889350aaa449c327827503ba00a65bb8836800f007403e911f001a43940008935001e001c01480c103e6012c318800b08a2448c1129113029e01ac5bb87ec805301f488f8001003a00a4222845103de448a014c00f0002009e060800a800f50e40074001803a01f40068935000203d40138007017e08e44cf844f11161fd40188037034e012c016802900dd00de14685f301a643e40f984f6806300044cf888b0fea113c07a825f0062069c14685f301a6460c0f985a88063267c44288ab089e126431496af027602a40f9828f01a500b687280f5000209bc144828f21f202a40fb837f2c7d001e0298007001a03d4007850b01320ad4340400780fa00340008027003a2eac228800b014201f40068bab003a000401384510016560407a8039000e0a2406980cd041e03f4283932301d64f4c28f402983e6034a013d11f04be46ba006c00d00fa009c0188037017d009e0de800d0d3e009c131884d116a007402790f9009a06bc03e911f005a100c31f80bd019a07cc10d821704de448c889866305a611443268625092620dc41e883f0d6e220c3f988c30d0a105403880290cea23042de8717026100c627081bd001a1a7c0138263109623cc00e804f21f2013403e911f005a03f486d80372246044c22881ff001601bc28587eb00c2372cb188700804f003400e804f004e00c401bc21b081500c603e80bf0062003c07e810c806318fc005800f01fa141c8ac915b229e557c29f82210cca4542013c01d00fa123c018804b004e003431f804f01aa002c08a80ed04e6039c01b9257029e07ec03587eb1b9658c42a8929e81cf012c22881ff2c5220f43f9806b029211848b940d5801e01f424780bf001a03062838230806f085c205403184d20036027801d00fa000403b848f017e00dc01c800701da013400684510062003c89180fd22b6027c06080d304de0a2c1ee818f0186135c242880522ea133c95040c1891e01f400e804f000202fc01b8039000e00342289123001e03f48ad809f006200b4076804d03e6085c92b814f1c3a01aa006c01d009e01f4247800100ee02fc01b8039000e03b4026911f2516009c0ff800f01fa456404f80c124fe0a2c069821724aa053c03587eb1b96077cb1882eb251e490c1ae843e800f035488f91f32516003c0ff804d004e002c07e85011542001c8ac827d251e003493f40d58016003c07e850101aa0f5c44587f501ce456c8a781ff0b51039e04f846881ab00b486d912321f2012c0ff87ad000e09f4893800d223900de03e848f017e00dc058c00b0143142c0074037891e01dc027807d01da0284007807d2516447c05f801d01fa456404f80c1006e49fa050c07d091e149c03b8001003a1144018800f134e3aac04c82b509ae121408240778002007403e807719be053c07789ca80ef043c0ce404f84120672019c09f0142454200ec01d0db615d446e401d803a0b0481f801d2c2e413c04f90a50066034c188826f051641d484f804f031e030c402883901ce102c2914033803a01f405f8ffd1ff6003c15a853308ae04741188077095a218a00ec00f207e000412f9063016207cc090807d003a00cc05f90a5048241d415a80fd209e027c06a90a9022e09f484f800d0f1a140c03b4117809e01f4b14883d1012030c063818f097a00341ee40d58dd60a0406a8e40816301f481f8001003a00cc852825f20c60904069826f051e045c05c403384be418c120907500fa4284019821b01a609bc145828d213e413c027809f031e13040584121a07e000412f906300fa007485090ad00c2149c090821b0c7202f40e689a700823aac82b852b281242aa090d0ad00c201f4000801d017e429437b8121017a269c2858ae28243000485686f700c240fc12f9063048241d403e90a10c5200740f98217211e1d2418d88db1b96039c06689a71f7d039e137828d2c52413a03ec07d001d02a6893825f236d01f6931807d024e10ac1d080390742047a03ec5cb024204a407e885b201254d40c2814707c6169c8cd80a900fa0b8414481ab08460a2c343808f0f36060c0734129870e014a090c1290462109431e8121025e0fcc36d412f825208c420c800b084a12bc255863d1fc6153409081351afa04ba09ac3f3220e) (ReplayFast.packedGroup 6 0x57c05c40218dda02e200fc0011835007600080c48037000460f401989e202e200bc66d0171005633480b880270004049401180022e5a007c001191d002e0008eac800f00046744005800202e41188066800300040388108800317348008007000a01dc03085cd0a3215343198691061612cc01e803507f20e040058000800f001403080770172173400780070d1a0c6427c40078b9a02e4002807700c2003c00380b90c7a0fe42968058801f12dc25a848d07f2093400c8238800b173400290008017054c296854d05ba289c0ad80db037500160098011001e01fc00580d30b9a05fc18c80050965004e18c80130016173425985cd02fe54d400080048027002c05c85cd086e54b40bf83192a6a05c4259924100b20012008c5cd0c7a001a007c5cd001e00dc003400f8b9a400401e85cd000e1734a9a802f094e010401d869f001600342e690092a5a05fc00280110b56169c0b7811102a6034c009801d010200c40078a990fba038c028400b801a173400a952d02fe0c64a9a802303620444259802f0d3e1a3431e803b008213e400e800b001e01e40198879027d002e03485ab1bae014c0058086802b173400b8489281e12cc346863d09f2006c03482672a5a05fca9a8014802f173443c80d11cbe006c00b865114621a5c16d401b8b9a54b40bf83190362154403d4017823e005c06888790b9a006ca96817f2a6a04fc0b881b10dce018c346801480370e0400b80d10172124c01c801b218a4b7489986670cda007c2a8802a803f017405a81252389006e1c08017017213ac27a8fcd014e00b400d806900ba1b8c6b1865b004d005e2e68006800b04440028a210c7a1a7c00680210036173403b9009249254b435685ab0b4e00bc1c28069002a010400f8017001e03dc00e800b80be016c00586530cf500761c080292a9605d45d89548802f01042e68043002e021200ac02f0b4e16ac021800d070200fc02597170a6a051c1708015001e015407181070b120072010c5cd02fe0c6403d401b8b9a0fd415e4005800a02c4084400580ba01dc0bf8043010603d400d92492a6a092c3008004803712a42e58046800b01740bf8043010603d480480b900d601dc034800d009a0e0404e878700de54b43d492490022092c304830b023e00140278021216a006c03e92bc810718f4041404f8b6205cc0b680e4809b013c31e84ab013a0624026404f8b8e0174038807701ea4924a9a817f0496010c300809c804306e4373804f0496008430083a280fb1b1c5a2405d80d2344a00ac38100ba00bc3ee80e3020e005400e4075aa6a00ba00ec359003a01f202cc05900ea1bcc883401d86ae0d541a99212802b148400a805f00b6240c00e8552810712ac04e407fabce1534034405580aa025a03ec36b005d00962e38024805f022c03e802e804702dc01185ea80f3122403c402f8106300c044807f1cfa4304017407f80fe020e0068c8901f639f40d1808a8003032c000407f801a292a03ec19f001a322203dc071070e17ac25b84b3016e0fc4021804a80f3036426c400f8202003a019c033001d005e00b800e80ef0ac400740718a12003a037c4fd001d01b6281800e80d703fc00740698576003a031c079001d018615a800e80a703e4007400d801a003a001c57900050146070808e809f0d7c191404d888a10a2025c445085d011e222842a8017120400540418832002a01dc41d001500de20d800a806b11c4005403380f6002a018c43d001500be4498088805b0df4000402782860bcc1028a28804b002c9a0800e80471414005401d85fa0bea009c02300260b84085401982362eaa008c025003900360089403115a05b40c285cb02fe520c4218e37001a037400c81b50fca0b9402880fd01f25dac01382bb03d2011c0e7847d03520244046402788f2032c03b40199c6e0044456800d005e037405d940302da06142e585b529060e040bf82bb0032009c0dc822b05ca014405c80d7007600cc018802d1192213c142828703aa1b246964031806e02e2013c011115a500c4218e37001a00bc15d81e901f2037405d816d030a172c2da9483070205fc07a869f004e0b9405c80d7006219840198035006f13cc959403581721c14af4802c806702e475c80831d5a4b647684031808e04f4046402f8aae08c423c80f4805b15cc2f1400d82da520c8048011267215c4006811f0f250036006801102da06641ea8f23115a06142e5817f1c6e1e34068802d2bfe03d43f486e6801b00440b68199267215bc18c84df0f1a0034016c011115a05fc0da8041015a153c132400d82da520c008819906324ce42b784df0f1a13640c285cb016638dc16586d30dae05fc6d783d51e46500c4568381005a0aec00680f50fd2092a006c00b110e03c4023800c802305b4a4180c9002100b6118826c80531654005401d803a03a406f40278c0e1854359401d936a033c06f400da4d64272003c3190965001638a80348003001c007810100520034017801d001e01f48d78001000a01d42288026800b001400e8007001a00a48a4800f00620ad4017809f0096000403e893500660164016807f029e00dc3f589a900da5c1c22291e0806f09bc0258dcb10020f240619183031e0a4404d402d8002003c0168230806718cc346811926f100c6006802f000a007400380292292464c04f804b0002))) (q (ReplayFast.packedGroup 3 0x1c0398003000204242ef80090f3a01b45004003821243040244001821200042c58003015e002c0524003800e042405b858b001a000c02b802700c9000e00381090bbe003400780b70b1603ec004802b0206025409681e70042000a007c007014600ac055400b800e05fc012811100590006005800d0212177c000400ba9c20422003c00b002600340058007001e002c0cf83ce801f002c0d180068017002c006800f0039002e00d800b003e4304008400b803603ec005401b8bbe0422008c01d002204cc00d400f833e003a017c5c700e900b602280b880030004079402b917202e2014c9230171009e4e280b88047) (q (ReplayFast.packedGroup 1 0xc7684005833e3102001c001000e0424002806900120064001802f0052005469a4003800e00040848019002e000a004c0250211000e014802e8003) (ReplayFast.packedGroup 0 0x3001a326c0038001000600242ef80fb00460012004c0010346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38787 : (runProg 6 (evenMask 217) (s38787,get4 s38787 0) p38787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h70 h78 h88 h90 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,Z6008,(R u1 Z3 1)⟩,⟨Z1003,(R (R Z4448 u26 26) u90 90),Z7545,Z1003⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5009 u124 124),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2507 113),(R Z5507 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z177,Z3632,(R Z6809 u94 94),Z177⟩,⟨Z1167,(R Z4680 u120 120),(R Z7771 u94 94),Z1167⟩,⟨Z1888,(R Z5232 u124 124),Z1888,Z1888⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z5605 u26 26) u90 90) u124 124),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3845,(R Z6961 u70 70),(R (R Z401 u70 70) u80 80)⟩,⟨Z1393,(R (R Z4810 u8 8) u124 124),Z1393,Z1393⟩,⟨Z2082,(R Z5305 u126 126),Z2082,Z2082⟩,⟨(R Z2864 u24 24),(R Z5676 u120 120),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4202 u26 26) u90 90),Z7401,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R Z1541 u26 26),(R (R (R Z4898 u8 8) u120 120) u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u43 Z2248 43),(R (R Z5418 u26 26) u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3234,Z5789,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,Z6613,(R u65 Z32 65)⟩,⟨Z1031,Z4496,(R Z7598 u94 94),Z1031⟩,⟨Z1772,(R Z5034 u126 126),Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z5527,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3682,(R Z6849 u94 94),(R u1 Z200 1)⟩,⟨Z1188,(R Z4732 u126 126),(R Z7789 u94 94),Z1188⟩,⟨Z1964,Z5248,Z1964,Z1964⟩,⟨Z2748,(R (R (R Z5621 u26 26) u90 90) u120 120),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z496 78),Z3876,(R (R Z7003 u70 70) u94 94),(R u78 Z496 78)⟩,⟨Z1418,(R (R (R Z4832 u8 8) u26 26) u90 90),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5338 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),Z5709,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4264 u26 26) u90 90),(R Z7444 u94 94),(R u16 Z784 16)⟩,⟨Z1584,(R Z4934 u124 124),Z1584,Z1584⟩,⟨(R u109 Z2315 109),(R (R Z5437 u26 26) u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3266,(R Z5808 u124 124),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R Z6724 u70 70),(R u65 Z69 65)⟩,⟨Z1083,Z4572,Z7692,Z1083⟩,⟨(R u107 Z1828 107),(R (R Z5054 u124 124) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z5562 u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,Z3735,Z6871,Z320⟩,⟨(R u88 Z1248 88),(R Z4768 u8 8),Z7818,(R u88 Z1248 88)⟩,⟨Z2017,Z5268,Z2017,Z2017⟩,⟨Z2790,(R (R Z5637 u26 26) u90 90),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z557 107),(R Z3996 u8 8),(R Z7036 u70 70),(R u107 Z557 107)⟩,⟨Z1447,(R (R Z4857 u8 8) u126 126),Z1447,Z1447⟩,⟨Z2204,Z5364,Z2204,Z2204⟩,⟨Z3057,Z5742,Z3057,Z3057⟩⟩,⟨⟨(R Z905 u26 26),(R Z4356 u120 120),Z7474,(R Z905 u26 26)⟩,⟨Z1604,Z4958,Z1604,Z1604⟩,⟨(R u45 Z2337 45),Z5459,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3282,(R (R Z5833 u120 120) u126 126),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3586,Z6783,(R u65 Z128 65)⟩,⟨Z1115,Z4618,Z7744,Z1115⟩,⟨Z1869,Z5215,Z1869,Z1869⟩,⟨Z2628,(R (R Z5587 u26 26) u90 90),Z2628,Z2628⟩⟩,⟨⟨Z340,Z3797,(R Z6933 u70 70),Z340⟩,⟨(R Z1304 u90 90),(R Z4787 u8 8),Z7839,(R Z1304 u90 90)⟩,⟨Z2049,Z5286,Z2049,Z2049⟩,⟨(R Z2835 u120 120),Z5653,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4062,(R Z7144 u94 94),(R Z614 u80 80)⟩,⟨Z1505,(R (R Z4879 u8 8) u120 120),Z1505,Z1505⟩,⟨(R u107 Z2232 107),Z5396,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3143 109),(R Z5765 u124 124),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z962,(R Z4416 u126 126),Z7514,Z962⟩,⟨Z1620,(R (R Z4985 u26 26) u90 90),Z1620,Z1620⟩,⟨(R u16 Z2455 16),(R Z5485 u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3325,(R (R Z5858 u120 120) u126 126),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3388,Z6162,(R u1 Z18 1)⟩,⟨(R u88 Z1016 88),(R (R (R Z4456 u26 26) u90 90) u120 120),Z7560,(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5019 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z5511 u26 26) u90 90),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z184,Z3639,Z6814,Z184⟩,⟨(R u88 Z1175 88),(R Z4696 u120 120),(R Z7776 u94 94),(R u88 Z1175 88)⟩,⟨(R u109 Z1918 109),(R (R Z5236 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R (R Z5609 u26 26) u90 90),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,(R Z6966 u70 70),(R u65 Z440 65)⟩,⟨Z1398,(R Z4815 u8 8),Z1398,Z1398⟩,⟨Z2090,(R Z5309 u120 120),Z2090,Z2090⟩,⟨(R u49 Z2902 49),Z5693,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4220,Z7406,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1572,(R (R Z4902 u8 8) u124 124),Z1572,Z1572⟩,⟨(R u43 Z2252 43),Z5423,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3241,(R Z5794 u126 126),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,Z6677,(R u1 Z37 1)⟩,⟨Z1039,Z4516,(R Z7602 u94 94),Z1039⟩,⟨Z1778,(R Z5038 u120 120),Z1778,Z1778⟩,⟨(R u49 Z2528 49),Z5536,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3690,(R Z6853 u94 94),(R u65 Z237 65)⟩,⟨Z1193,(R (R (R Z4738 u8 8) u26 26) u90 90),(R Z7793 u94 94),Z1193⟩,⟨Z1980,Z5253,Z1980,Z1980⟩,⟨Z2756,(R (R Z5625 u26 26) u90 90),Z2756,Z2756⟩⟩,⟨⟨(R Z509 u90 90),Z3880,(R (R Z7008 u70 70) u94 94),(R Z509 u90 90)⟩,⟨Z1422,(R (R (R (R Z4836 u8 8) u26 26) u90 90) u126 126),Z1422,Z1422⟩,⟨Z2174,(R (R Z5343 u26 26) u90 90),Z2174,Z2174⟩,⟨(R (R Z2997 u90 90) u126 126),Z5716,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4300 u120 120),Z7451,(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1588,Z4940,Z1588,Z1588⟩,⟨(R u109 Z2323 109),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3270,(R (R Z5814 u124 124) u126 126),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z88,Z3525,(R Z6730 u70 70),Z88⟩,⟨Z1093,Z4586,Z7708,Z1093⟩,⟨Z1841,(R (R Z5195 u26 26) u90 90),Z1841,Z1841⟩,⟨Z2575,(R Z5570 u126 126),Z2575,Z2575⟩⟩,⟨⟨(R Z324 u8 8),Z3758,Z6875,(R Z324 u8 8)⟩,⟨(R (R u88 Z1252 88) u120 120),(R Z4772 u8 8),Z7824,(R (R u88 Z1252 88) u120 120)⟩,⟨Z2022,Z5272,Z2022,Z2022⟩,⟨Z2797,(R (R (R Z5641 u26 26) u90 90) u126 126),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z576 16),(R Z4012 u8 8),(R Z7073 u94 94),(R u16 Z576 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z4864 u8 8) u120 120),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2212 43),Z5372,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3070,Z5746,Z3070,Z3070⟩⟩,⟨⟨(R Z930 u90 90),Z4366,Z7481,(R Z930 u90 90)⟩,⟨Z1608,(R Z4963 u124 124),Z1608,Z1608⟩,⟨(R u109 Z2360 109),Z5463,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z5839 u120 120),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z161,Z3598,Z6787,Z161⟩,⟨Z1128,Z4628,Z7752,Z1128⟩,⟨Z1875,(R Z5220 u126 126),Z1875,Z1875⟩,⟨Z2645,(R (R Z5591 u26 26) u90 90),Z2645,Z2645⟩⟩,⟨⟨Z344,Z3813,(R Z6939 u70 70),Z344⟩,⟨Z1361,(R Z4792 u8 8),Z7845,Z1361⟩,⟨Z2054,(R Z5290 u126 126),Z2054,Z2054⟩,⟨Z2839,(R Z5659 u120 120),Z2839,Z2839⟩⟩,⟨⟨Z618,Z4076,Z7168,Z618⟩,⟨Z1510,(R Z4884 u8 8),Z1510,Z1510⟩,⟨(R u107 Z2236 107),Z5403,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3151 109),(R Z5772 u126 126),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z983,(R (R Z4426 u26 26) u90 90),Z7526,Z983⟩,⟨Z1625,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1625,Z1625⟩,⟨Z2482,(R Z5491 u124 124),Z2482,Z2482⟩,⟨Z3339,(R (R Z5863 u120 120) u124 124),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z6553,(R u65 Z23 65)⟩,⟨(R u88 Z1021 88),(R (R (R Z4464 u26 26) u90 90) u126 126),Z7584,(R u88 Z1021 88)⟩,⟨Z1753,Z5024,Z1753,Z1753⟩,⟨(R u113 Z2515 113),(R (R Z5515 u26 26) u90 90),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z188,Z3654,Z6840,Z188⟩,⟨(R u88 Z1179 88),Z4708,(R Z7780 u94 94),(R u88 Z1179 88)⟩,⟨Z1939,(R (R Z5240 u26 26) u90 90),Z1939,Z1939⟩,⟨(R u113 Z2713 113),(R (R (R Z5613 u26 26) u90 90) u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z3862,(R Z6988 u70 70),Z459⟩,⟨Z1403,(R (R Z4823 u8 8) u124 124),Z1403,Z1403⟩,⟨(R Z2099 u120 120),(R (R Z5314 u26 26) u90 90),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u113 Z2937 113),(R Z5699 u124 124),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z750,(R Z4240 u120 120),Z7413,Z750⟩,⟨Z1576,Z4925,Z1576,Z1576⟩,⟨(R u107 Z2273 107),(R Z5428 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3252,(R Z5799 u124 124),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z6696,(R u1 Z41 1)⟩,⟨Z1064,Z4536,Z7611,Z1064⟩,⟨Z1782,(R Z5044 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z5550,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3710,Z6858,(R (R Z269 u8 8) u14 14)⟩,⟨(R u88 Z1230 88),(R Z4742 u8 8),Z7801,(R u88 Z1230 88)⟩,⟨Z1990,Z5257,Z1990,Z1990⟩,⟨Z2779,(R (R (R Z5629 u26 26) u90 90) u124 124),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z531 43),Z3884,(R Z7023 u70 70),(R u43 Z531 43)⟩,⟨Z1432,(R Z4842 u8 8),Z1432,Z1432⟩,⟨Z2178,(R (R Z5347 u26 26) u90 90),Z2178,Z2178⟩,⟨(R u43 Z3009 43),Z5720,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4318 u26 26) u90 90),(R Z7455 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1592,Z4947,Z1592,Z1592⟩,⟨(R u109 Z2327 109),(R Z5450 u120 120),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3274,(R Z5820 u124 124),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,Z6742,(R u1 Z101 1)⟩,⟨Z1101,Z4596,Z7729,Z1101⟩,⟨Z1853,(R Z5205 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R Z5579 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,Z3762,Z6879,Z329⟩,⟨(R Z1276 u26 26),(R Z4776 u8 8),Z7828,(R Z1276 u26 26)⟩,⟨Z2029,Z5277,Z2029,Z2029⟩,⟨Z2813,(R (R (R Z5645 u26 26) u90 90) u126 126),Z2813,Z2813⟩⟩,⟨⟨Z589,(R Z4030 u8 8),(R Z7098 u94 94),Z589⟩,⟨Z1466,(R Z4869 u8 8),Z1466,Z1466⟩,⟨(R u43 Z2222 43),Z5384,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3075,(R (R Z5750 u124 124) u126 126),Z3075,Z3075⟩⟩,⟨⟨(R Z934 u90 90),Z4388,Z7485,(R Z934 u90 90)⟩,⟨Z1612,Z4969,Z1612,Z1612⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5475,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z5848 u120 120) u126 126),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z165,Z3608,Z6793,Z165⟩,⟨Z1159,(R Z4644 u126 126),Z7760,Z1159⟩,⟨Z1879,Z5224,Z1879,Z1879⟩,⟨Z2650,(R (R (R Z5595 u26 26) u90 90) u124 124),Z2650,Z2650⟩⟩,⟨⟨Z349,Z3826,(R Z6943 u70 70),Z349⟩,⟨Z1383,(R (R Z4797 u8 8) u126 126),Z7851,Z1383⟩,⟨Z2061,(R Z5295 u124 124),Z2061,Z2061⟩,⟨Z2845,Z5665,Z2845,Z2845⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4092,Z7253,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1516 u94 94),(R Z4889 u8 8),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2240 107),(R Z5408 u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3176,(R Z5777 u126 126),Z3176,Z3176⟩⟩,⟨⟨Z988,(R (R Z4433 u26 26) u90 90),(R Z7531 u94 94),Z988⟩,⟨(R u16 Z1637 16),Z4997,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2486 u80 80),(R Z5497 u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3355,(R Z5867 u124 124),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R Z6597 u94 94),(R u65 Z27 65)⟩,⟨(R u88 Z1027 88),Z4476,Z7592,(R u88 Z1027 88)⟩,⟨Z1768,Z5029,Z1768,Z1768⟩,⟨(R u113 Z2519 113),(R (R (R Z5519 u26 26) u90 90) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z192,Z3672,Z6845,Z192⟩,⟨(R u88 Z1183 88),(R (R Z4722 u124 124) u126 126),(R Z7784 u94 94),(R u88 Z1183 88)⟩,⟨Z1955,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R (R Z5617 u26 26) u90 90),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3868,(R Z6999 u70 70),(R (R Z484 u14 14) u26 26)⟩,⟨Z1410,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5329,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2958,(R Z5704 u120 120),Z2958,Z2958⟩⟩,⟨⟨(R Z774 u80 80),Z4250,Z7418,(R Z774 u80 80)⟩,⟨Z1580,Z4930,Z1580,Z1580⟩,⟨(R u45 Z2309 45),(R (R Z5433 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3262,(R Z5803 u120 120),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R Z6716 u70 70),(R u1 Z45 1)⟩,⟨Z1070,Z4556,Z7626,Z1070⟩,⟨(R u107 Z1815 107),Z5050,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R Z5556 u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3716,Z6865,(R (R Z273 u8 8) u14 14)⟩,⟨(R u88 Z1238 88),(R (R Z4747 u8 8) u120 120),Z7813,(R u88 Z1238 88)⟩,⟨(R Z1994 u70 70),Z5261,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z5633 u26 26) u90 90),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z3984 u8 8),(R Z7030 u70 70),(R u107 Z548 107)⟩,⟨(R Z1437 u26 26),(R (R Z4847 u8 8) u126 126),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2198,(R (R Z5351 u26 26) u90 90),Z2198,Z2198⟩,⟨(R u107 Z3042 107),Z5726,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4337,(R Z7460 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1600,(R (R Z4953 u26 26) u90 90),Z1600,Z1600⟩,⟨(R u45 Z2331 45),Z5454,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3278,(R Z5829 u124 124),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z6758,(R u65 Z118 65)⟩,⟨Z1105,(R Z4608 u120 120),(R Z7737 u94 94),Z1105⟩,⟨Z1862,Z5211,Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R Z5583 u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z333,Z3773,(R Z6888 u70 70),Z333⟩,⟨Z1296,(R (R Z4782 u8 8) u126 126),Z7834,Z1296⟩,⟨Z2044,(R Z5282 u124 124),Z2044,Z2044⟩,⟨Z2831,(R (R (R Z5649 u26 26) u90 90) u120 120),Z2831,Z2831⟩⟩,⟨⟨Z606,(R (R Z4044 u8 8) u126 126),(R Z7138 u94 94),Z606⟩,⟨Z1477,(R (R Z4874 u8 8) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2227 107),Z5389,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3105,(R Z5757 u120 120),Z3105,Z3105⟩⟩,⟨⟨Z957,Z4404,Z7496,Z957⟩,⟨Z1616,(R (R Z4981 u26 26) u90 90),Z1616,Z1616⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5480,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3319,(R Z5852 u126 126),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z173,Z3615,Z6801,Z173⟩,⟨Z1163,(R Z4660 u120 120),Z7765,Z1163⟩,⟨Z1884,Z5228,Z1884,Z1884⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z5599 u26 26) u90 90),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u88 Z385 88),Z3830,(R (R Z6950 u70 70) u94 94),(R u88 Z385 88)⟩,⟨Z1388,(R Z4804 u8 8),Z1388,Z1388⟩,⟨Z2076,(R Z5301 u126 126),Z2076,Z2076⟩,⟨Z2852,(R Z5670 u126 126),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z660 109),(R Z4116 u126 126),(R Z7264 u94 94),(R u109 Z660 109)⟩,⟨Z1523,(R (R Z4894 u8 8) u120 120),Z1523,Z1523⟩,⟨(R u43 Z2244 43),(R (R Z5412 u120 120) u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3184,Z5782,Z3184,Z3184⟩⟩,⟨⟨Z993,(R (R Z4440 u26 26) u90 90),(R Z7536 u94 94),Z993⟩,⟨(R Z1647 u24 24),Z5002,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u49 Z2495 49),(R (R Z5503 u120 120) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,(R (R Z5871 u120 120) u126 126),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R Z6044 u70 70),(R u1 Z4 1)⟩,⟨Z1004,(R (R Z4450 u26 26) u90 90),Z7552,Z1004⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5010 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R Z5508 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3633,Z6811,Z178⟩,⟨Z1168,(R Z4684 u124 124),(R Z7772 u94 94),Z1168⟩,⟨Z1889,(R Z5233 u126 126),Z1889,Z1889⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R (R Z5606 u26 26) u90 90) u126 126),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z406,Z3847,(R (R Z6962 u70 70) u94 94),Z406⟩,⟨Z1394,(R (R Z4811 u8 8) u126 126),Z1394,Z1394⟩,⟨Z2084,Z5306,Z2084,Z2084⟩,⟨(R Z2865 u24 24),(R Z5677 u124 124),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4204 u26 26) u90 90),(R Z7402 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1543 u14 14),(R (R (R Z4899 u8 8) u120 120) u126 126),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u43 Z2249 43),Z5420,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3235,Z5791,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z6622,(R u65 Z34 65)⟩,⟨(R u88 Z1032 88),(R Z4498 u120 120),(R Z7599 u94 94),(R u88 Z1032 88)⟩,⟨Z1774,Z5035,Z1774,Z1774⟩,⟨(R u49 Z2524 49),Z5532,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3683,(R Z6850 u94 94),(R u1 Z206 1)⟩,⟨Z1190,(R Z4734 u8 8),(R Z7790 u94 94),Z1190⟩,⟨Z1967,Z5249,Z1967,Z1967⟩,⟨Z2749,(R (R (R Z5622 u26 26) u90 90) u124 124),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z498 78),Z3877,(R (R Z7004 u70 70) u94 94),(R u78 Z498 78)⟩,⟨Z1419,(R (R (R Z4833 u8 8) u26 26) u90 90),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5340 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z5711,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z787 16),Z4277,Z7445,(R u16 Z787 16)⟩,⟨Z1585,(R Z4935 u126 126),Z1585,Z1585⟩,⟨(R u109 Z2316 109),(R (R Z5438 u26 26) u90 90),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3267,Z5810,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R Z6725 u70 70),(R u65 Z70 65)⟩,⟨Z1089,(R Z4576 u120 120),(R Z7698 u94 94),Z1089⟩,⟨Z1833,(R Z5055 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z5565,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3737,Z6872,(R Z321 u8 8)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z4769 u8 8),Z7819,(R (R u88 Z1249 88) u120 120)⟩,⟨Z2018,Z5269,Z2018,Z2018⟩,⟨Z2793,(R (R Z5638 u26 26) u90 90),Z2793,Z2793⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z3998 u8 8) u26 26) u90 90),Z7068,(R u107 Z558 107)⟩,⟨Z1456,(R Z4858 u8 8),Z1456,Z1456⟩,⟨Z2206,Z5367,Z2206,Z2206⟩,⟨Z3063,(R Z5743 u120 120),Z3063,Z3063⟩⟩,⟨⟨Z906,(R Z4358 u124 124),Z7475,Z906⟩,⟨Z1605,Z4959,Z1605,Z1605⟩,⟨(R u109 Z2356 109),(R Z5460 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3283,(R (R Z5835 u124 124) u126 126),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R Z6784 u94 94),(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),Z4620,Z7746,(R Z1121 u24 24)⟩,⟨Z1870,Z5216,Z1870,Z1870⟩,⟨Z2633,(R (R Z5588 u26 26) u90 90),Z2633,Z2633⟩⟩,⟨⟨Z341,Z3799,(R Z6936 u70 70),Z341⟩,⟨(R Z1305 u90 90),(R Z4788 u8 8),Z7842,(R Z1305 u90 90)⟩,⟨Z2050,Z5287,Z2050,Z2050⟩,⟨(R Z2836 u120 120),Z5655,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z615,Z4068,Z7163,Z615⟩,⟨Z1506,(R (R Z4880 u8 8) u124 124),Z1506,Z1506⟩,⟨(R u107 Z2233 107),Z5398,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3145 109),(R Z5766 u126 126),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z967,Z4420,(R Z7522 u94 94),Z967⟩,⟨Z1622,(R (R Z4986 u26 26) u90 90),Z1622,Z1622⟩,⟨Z2456,(R Z5486 u126 126),Z2456,Z2456⟩,⟨Z3326,(R Z5859 u120 120),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R Z6316 u94 94),(R u65 Z19 65)⟩,⟨Z1017,(R (R (R Z4458 u26 26) u90 90) u124 124),Z7562,Z1017⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5021,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z5512 u26 26) u90 90),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z185,Z3641,Z6817,Z185⟩,⟨(R u88 Z1176 88),(R Z4700 u124 124),(R Z7777 u94 94),(R u88 Z1176 88)⟩,⟨(R u109 Z1924 109),(R (R Z5237 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),(R (R Z5610 u26 26) u90 90),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3859,(R Z6967 u70 70),(R u65 Z446 65)⟩,⟨Z1399,(R Z4816 u8 8),Z1399,Z1399⟩,⟨Z2093,(R (R Z5310 u124 124) u126 126),Z2093,Z2093⟩,⟨(R u113 Z2921 113),(R Z5694 u120 120),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,Z4224,Z7407,Z724⟩,⟨Z1573,(R (R Z4903 u8 8) u126 126),Z1573,Z1573⟩,⟨(R u107 Z2269 107),Z5424,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3244,Z5796,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,Z6681,(R u1 Z38 1)⟩,⟨Z1042,Z4520,(R Z7604 u94 94),Z1042⟩,⟨Z1779,(R Z5040 u126 126),Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z5537,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,(R Z6854 u94 94),(R u65 Z239 65)⟩,⟨Z1200,(R Z4739 u8 8),(R Z7795 u94 94),Z1200⟩,⟨Z1981,(R Z5254 u120 120),Z1981,Z1981⟩,⟨Z2757,(R (R Z5626 u26 26) u90 90),Z2757,Z2757⟩⟩,⟨⟨Z512,Z3881,(R Z7012 u70 70),Z512⟩,⟨Z1423,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1423,Z1423⟩,⟨Z2175,(R (R Z5344 u26 26) u90 90),Z2175,Z2175⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z5717,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4304 u124 124),Z7452,(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1589,Z4942,Z1589,Z1589⟩,⟨(R u109 Z2324 109),(R (R Z5442 u26 26) u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3271,(R Z5816 u126 126),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,Z6733,(R u1 Z89 1)⟩,⟨Z1094,Z4588,Z7711,Z1094⟩,⟨Z1847,Z5199,Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z5572,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3759,Z6876,(R Z325 u8 8)⟩,⟨(R (R u88 Z1253 88) u120 120),(R Z4773 u8 8),Z7825,(R (R u88 Z1253 88) u120 120)⟩,⟨Z2025,(R Z5274 u124 124),Z2025,Z2025⟩,⟨Z2801,(R (R Z5642 u26 26) u90 90),Z2801,Z2801⟩⟩,⟨⟨(R u16 Z577 16),(R Z4016 u8 8),Z7077,(R u16 Z577 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z4865 u8 8) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2213 43),(R Z5379 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3071,(R (R Z5747 u120 120) u124 124),Z3071,Z3071⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4370 u26 26) u90 90),Z7482,(R Z931 u90 90)⟩,⟨Z1609,(R Z4964 u126 126),Z1609,Z1609⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5465,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z5843 u120 120),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3601,Z6788,(R Z162 u8 8)⟩,⟨(R u88 Z1134 88),Z4632,Z7753,(R u88 Z1134 88)⟩,⟨Z1876,Z5221,Z1876,Z1876⟩,⟨Z2646,(R (R Z5592 u26 26) u90 90),Z2646,Z2646⟩⟩,⟨⟨Z345,Z3816,(R Z6940 u70 70),Z345⟩,⟨Z1362,(R Z4793 u8 8),Z7846,Z1362⟩,⟨Z2055,Z5291,Z2055,Z2055⟩,⟨Z2841,Z5662,Z2841,Z2841⟩⟩,⟨⟨(R u45 Z634 45),Z4080,Z7172,(R u45 Z634 45)⟩,⟨(R Z1513 u94 94),(R (R Z4885 u8 8) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2237 107),(R Z5404 u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3153 u126 126),Z5774,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z984,(R (R Z4428 u26 26) u90 90),Z7527,Z984⟩,⟨Z1626,(R (R Z4990 u26 26) u90 90),Z1626,Z1626⟩,⟨(R Z2483 u80 80),(R Z5492 u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3351,(R (R Z5864 u120 120) u126 126),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,Z6562,(R u65 Z24 65)⟩,⟨(R u88 Z1022 88),(R (R Z4466 u26 26) u90 90),Z7587,(R u88 Z1022 88)⟩,⟨Z1754,(R Z5026 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R (R Z5516 u26 26) u90 90),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3656,Z6842,Z189⟩,⟨(R u88 Z1180 88),(R (R Z4712 u120 120) u124 124),(R Z7781 u94 94),(R u88 Z1180 88)⟩,⟨Z1943,(R (R Z5241 u26 26) u90 90),Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z463,Z3863,(R (R Z6992 u70 70) u94 94),Z463⟩,⟨Z1407,(R (R Z4824 u8 8) u126 126),Z1407,Z1407⟩,⟨(R Z2100 u120 120),Z5319,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2942,(R Z5700 u126 126),Z2942,Z2942⟩⟩,⟨⟨Z764,(R Z4244 u124 124),(R Z7414 u94 94),Z764⟩,⟨Z1577,Z4926,Z1577,Z1577⟩,⟨(R u107 Z2275 107),Z5430,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3258,(R Z5800 u126 126),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z6697,(R u1 Z42 1)⟩,⟨Z1065,(R Z4540 u120 120),Z7617,Z1065⟩,⟨Z1784,Z5046,Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z5552,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3712,Z6859,(R Z270 u8 8)⟩,⟨(R u88 Z1232 88),(R Z4743 u8 8),Z7808,(R u88 Z1232 88)⟩,⟨(R Z1991 u70 70),Z5258,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (R Z5630 u26 26) u90 90) u126 126),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z3885,(R Z7026 u70 70),(R u107 Z542 107)⟩,⟨Z1433,(R Z4844 u8 8),Z1433,Z1433⟩,⟨Z2179,(R (R (R Z5348 u26 26) u90 90) u120 120),Z2179,Z2179⟩,⟨(R u43 Z3018 43),(R Z5722 u124 124),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4320 u26 26) u90 90),(R Z7456 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1593,(R Z4948 u120 120),Z1593,Z1593⟩,⟨(R u109 Z2328 109),(R Z5451 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3275,(R Z5821 u126 126),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,Z6744,(R u65 Z115 65)⟩,⟨Z1102,Z4600,(R Z7733 u94 94),Z1102⟩,⟨Z1856,(R Z5206 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z5580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z330,Z3763,Z6880,Z330⟩,⟨(R Z1278 u26 26),(R Z4779 u8 8),Z7829,(R Z1278 u26 26)⟩,⟨Z2032,Z5278,Z2032,Z2032⟩,⟨Z2827,(R (R Z5646 u26 26) u90 90),Z2827,Z2827⟩⟩,⟨⟨Z593,(R Z4032 u8 8),Z7132,Z593⟩,⟨Z1467,(R Z4871 u8 8),Z1467,Z1467⟩,⟨(R u43 Z2223 43),Z5385,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3076,Z5754,Z3076,Z3076⟩⟩,⟨⟨Z936,Z4392,Z7488,Z936⟩,⟨Z1613,Z4974,Z1613,Z1613⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5477 u120 120),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z5849 u120 120),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3610,Z6796,(R Z166 u8 8)⟩,⟨Z1160,Z4648,Z7761,Z1160⟩,⟨Z1880,Z5225,Z1880,Z1880⟩,⟨Z2651,(R (R (R Z5596 u26 26) u90 90) u126 126),Z2651,Z2651⟩⟩,⟨⟨Z350,Z3827,(R Z6945 u70 70),Z350⟩,⟨Z1384,(R Z4798 u8 8),Z7852,Z1384⟩,⟨Z2063,(R Z5296 u126 126),Z2063,Z2063⟩,⟨Z2846,Z5666,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4100,(R Z7258 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1517 u94 94),(R (R Z4890 u8 8) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2241 107),(R Z5409 u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3179,(R Z5779 u120 120),Z3179,Z3179⟩⟩,⟨⟨Z989,(R (R Z4434 u26 26) u90 90),(R Z7532 u94 94),Z989⟩,⟨Z1638,(R Z4999 u124 124),Z1638,Z1638⟩,⟨(R u49 Z2490 49),(R Z5500 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,(R Z5868 u126 126),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R Z6598 u94 94),(R u65 Z28 65)⟩,⟨(R u88 Z1028 88),Z4480,Z7593,(R u88 Z1028 88)⟩,⟨Z1769,Z5031,Z1769,Z1769⟩,⟨(R u113 Z2520 113),(R (R Z5520 u26 26) u90 90),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z193,Z3675,Z6846,Z193⟩,⟨(R u88 Z1184 88),(R (R Z4724 u124 124) u126 126),(R Z7786 u94 94),(R u88 Z1184 88)⟩,⟨Z1956,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R (R Z5618 u26 26) u90 90),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3873,(R Z7000 u70 70),(R (R Z485 u14 14) u26 26)⟩,⟨Z1411,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5330,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2968 u26 26),(R (R Z5705 u124 124) u126 126),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z775 u80 80),Z4252,Z7419,(R Z775 u80 80)⟩,⟨Z1581,Z4931,Z1581,Z1581⟩,⟨(R u45 Z2312 45),(R (R Z5434 u26 26) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3263,(R Z5805 u126 126),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,(R Z6718 u70 70),(R u65 Z63 65)⟩,⟨Z1076,Z4560,Z7628,Z1076⟩,⟨(R u107 Z1818 107),(R (R Z5051 u120 120) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R Z5557 u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3719,Z6866,Z300⟩,⟨(R u88 Z1239 88),(R (R Z4748 u8 8) u124 124),Z7814,(R u88 Z1239 88)⟩,⟨(R Z1995 u70 70),Z5263,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2785 u126 126),(R (R (R Z5634 u26 26) u90 90) u120 120),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R Z3985 u8 8),(R Z7031 u70 70),(R u107 Z551 107)⟩,⟨(R Z1439 u26 26),(R Z4850 u8 8),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2201,Z5353,Z2201,Z2201⟩,⟨(R u107 Z3044 107),Z5738,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4338,Z7463,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1601,Z4955,Z1601,Z1601⟩,⟨(R u45 Z2332 45),Z5455,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3279,(R Z5830 u126 126),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,Z6760,(R u65 Z125 65)⟩,⟨Z1112,(R Z4610 u124 124),(R Z7739 u94 94),Z1112⟩,⟨Z1863,Z5212,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R (R Z5584 u124 124) u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z334,Z3793,(R (R Z6892 u70 70) u94 94),Z334⟩,⟨Z1299,(R Z4783 u8 8),Z7835,Z1299⟩,⟨Z2046,(R Z5283 u126 126),Z2046,Z2046⟩,⟨Z2832,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z2832,Z2832⟩⟩,⟨⟨Z607,(R Z4046 u8 8),(R Z7140 u94 94),Z607⟩,⟨Z1490,(R Z4875 u8 8),Z1490,Z1490⟩,⟨(R u107 Z2228 107),Z5392,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3108 45),(R Z5758 u124 124),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z958,(R Z4408 u120 120),Z7497,Z958⟩,⟨Z1617,(R (R Z4982 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5481,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3320,(R Z5854 u124 124),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z174,Z3616,Z6802,Z174⟩,⟨Z1164,(R Z4664 u124 124),Z7767,Z1164⟩,⟨Z1885,Z5229,Z1885,Z1885⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z5602 u26 26) u90 90),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z386,Z3831,(R Z6954 u70 70),Z386⟩,⟨Z1389,(R Z4805 u8 8),Z1389,Z1389⟩,⟨Z2077,Z5302,Z2077,Z2077⟩,⟨Z2857,Z5671,Z2857,Z2857⟩⟩,⟨⟨(R u109 Z663 109),Z4118,Z7279,(R u109 Z663 109)⟩,⟨Z1528,(R (R Z4895 u8 8) u124 124),Z1528,Z1528⟩,⟨(R u43 Z2245 43),(R (R Z5413 u120 120) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3211,(R (R Z5783 u120 120) u124 124),Z3211,Z3211⟩⟩,⟨⟨Z997,(R (R Z4442 u26 26) u90 90),(R Z7538 u94 94),Z997⟩,⟨(R u88 Z1656 88),Z5003,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2496 49),(R (R Z5504 u120 120) u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3375,(R Z5994 u94 94),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R (R Z6068 u70 70) u94 94),(R u1 Z8 1)⟩,⟨Z1005,(R (R Z4452 u26 26) u90 90),Z7553,Z1005⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5016,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z5509 u26 26) u90 90),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z182,Z3635,Z6812,Z182⟩,⟨(R Z1169 u24 24),(R Z4688 u126 126),(R Z7773 u94 94),(R Z1169 u24 24)⟩,⟨Z1890,Z5234,Z1890,Z1890⟩,⟨Z2681,(R (R Z5607 u26 26) u90 90),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z414 1),Z3848,(R Z6963 u70 70),(R u1 Z414 1)⟩,⟨Z1395,(R Z4812 u8 8),Z1395,Z1395⟩,⟨Z2086,(R (R Z5307 u120 120) u124 124),Z2086,Z2086⟩,⟨(R Z2866 u24 24),Z5682,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4216,Z7404,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z4900 u8 8) u120 120),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u43 Z2250 43),Z5421,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3236,(R Z5792 u120 120),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z35,Z3471,Z6646,Z35⟩,⟨(R u88 Z1033 88),(R Z4500 u120 120),(R Z7600 u94 94),(R u88 Z1033 88)⟩,⟨Z1775,Z5036,Z1775,Z1775⟩,⟨(R u49 Z2525 49),Z5533,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R Z6851 u94 94),(R u65 Z232 65)⟩,⟨Z1191,(R Z4735 u8 8),(R Z7791 u94 94),Z1191⟩,⟨Z1970,Z5250,Z1970,Z1970⟩,⟨Z2750,(R (R (R Z5623 u26 26) u90 90) u126 126),Z2750,Z2750⟩⟩,⟨⟨Z500,Z3878,(R (R Z7005 u70 70) u94 94),Z500⟩,⟨Z1420,(R (R (R (R Z4834 u8 8) u26 26) u90 90) u120 120),Z1420,Z1420⟩,⟨Z2155,(R (R Z5341 u26 26) u90 90),Z2155,Z2155⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z5712,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z796 16),Z4279,Z7448,(R u16 Z796 16)⟩,⟨Z1586,Z4936,Z1586,Z1586⟩,⟨(R u109 Z2317 109),(R (R (R Z5439 u26 26) u90 90) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3268,(R (R Z5811 u120 120) u124 124),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R Z6726 u70 70),(R u65 Z71 65)⟩,⟨Z1090,(R Z4580 u124 124),(R Z7701 u94 94),Z1090⟩,⟨Z1837,(R Z5056 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z5567,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3739,Z6873,(R Z322 u8 8)⟩,⟨(R (R u88 Z1250 88) u120 120),(R Z4770 u8 8),Z7822,(R (R u88 Z1250 88) u120 120)⟩,⟨Z2020,Z5270,Z2020,Z2020⟩,⟨Z2795,(R (R (R Z5639 u26 26) u90 90) u120 120),Z2795,Z2795⟩⟩,⟨⟨Z565,(R (R (R Z4000 u8 8) u26 26) u90 90),Z7069,Z565⟩,⟨(R Z1460 u90 90),(R Z4860 u8 8),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2210 43),Z5368,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3065,(R Z5744 u124 124),Z3065,Z3065⟩⟩,⟨⟨(R Z907 u26 26),(R Z4362 u126 126),Z7478,(R Z907 u26 26)⟩,⟨Z1606,Z4961,Z1606,Z1606⟩,⟨(R u109 Z2357 109),(R Z5461 u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3284,(R Z5836 u124 124),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z139,Z3591,Z6785,Z139⟩,⟨(R u88 Z1122 88),Z4624,Z7749,(R u88 Z1122 88)⟩,⟨Z1873,(R Z5218 u120 120),Z1873,Z1873⟩,⟨Z2639,(R (R Z5589 u26 26) u90 90),Z2639,Z2639⟩⟩,⟨⟨Z342,Z3800,(R (R Z6937 u70 70) u94 94),Z342⟩,⟨Z1306,(R Z4790 u8 8),Z7843,Z1306⟩,⟨Z2051,(R Z5288 u120 120),Z2051,Z2051⟩,⟨(R Z2837 u120 120),Z5657,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4070 u26 26) u90 90),Z7164,(R Z616 u80 80)⟩,⟨Z1507,(R (R Z4881 u8 8) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2234 107),(R Z5399 u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3147 109),Z5769,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z971,(R (R Z4422 u26 26) u90 90),Z7523,Z971⟩,⟨Z1623,(R (R (R Z4987 u26 26) u90 90) u120 120),Z1623,Z1623⟩,⟨Z2475,Z5487,Z2475,Z2475⟩,⟨Z3335,(R (R Z5860 u124 124) u126 126),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z6336,(R u65 Z20 65)⟩,⟨Z1018,(R (R (R Z4460 u26 26) u90 90) u124 124),Z7563,Z1018⟩,⟨Z1731,Z5022,Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R Z5513 u26 26) u90 90),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z186,Z3651,Z6833,Z186⟩,⟨(R u88 Z1177 88),(R Z4704 u126 126),(R Z7778 u94 94),(R u88 Z1177 88)⟩,⟨(R u109 Z1925 109),(R (R Z5238 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),(R (R Z5611 u26 26) u90 90),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R Z6968 u70 70),(R u65 Z449 65)⟩,⟨Z1400,(R Z4821 u8 8),Z1400,Z1400⟩,⟨(R Z2096 u120 120),(R Z5311 u124 124),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2928 113),(R Z5696 u126 126),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z730 16),Z4232,Z7408,(R u16 Z730 16)⟩,⟨Z1574,Z4922,Z1574,Z1574⟩,⟨(R u107 Z2270 107),Z5426,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3246,Z5797,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z6693,(R u1 Z39 1)⟩,⟨Z1044,Z4524,Z7607,Z1044⟩,⟨Z1780,Z5042,Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z5541,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3707,(R Z6855 u94 94),(R Z244 u70 70)⟩,⟨(R u88 Z1228 88),(R Z4740 u8 8),(R Z7796 u94 94),(R u88 Z1228 88)⟩,⟨Z1983,(R Z5255 u124 124),Z1983,Z1983⟩,⟨Z2759,(R (R Z5627 u26 26) u90 90),Z2759,Z2759⟩⟩,⟨⟨(R u43 Z519 43),Z3882,(R Z7018 u70 70),(R u43 Z519 43)⟩,⟨Z1430,(R Z4838 u8 8),Z1430,Z1430⟩,⟨Z2176,(R (R Z5345 u26 26) u90 90),Z2176,Z2176⟩,⟨Z2999,Z5718,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4308 u126 126),(R Z7453 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1590,Z4943,Z1590,Z1590⟩,⟨(R u109 Z2325 109),Z5445,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3272,Z5818,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,Z6738,(R u1 Z91 1)⟩,⟨Z1095,Z4592,Z7719,Z1095⟩,⟨Z1849,Z5200,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z5577 u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z326,Z3760,Z6877,Z326⟩,⟨Z1254,(R Z4774 u8 8),Z7826,Z1254⟩,⟨Z2026,(R Z5275 u126 126),Z2026,Z2026⟩,⟨Z2807,(R (R (R Z5643 u26 26) u90 90) u120 120),Z2807,Z2807⟩⟩,⟨⟨Z579,(R Z4020 u8 8),Z7078,Z579⟩,⟨(R Z1464 u124 124),(R (R Z4866 u8 8) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2216 43),Z5382,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3073,(R (R Z5748 u120 120) u126 126),Z3073,Z3073⟩⟩,⟨⟨Z932,(R (R Z4372 u26 26) u90 90),Z7483,Z932⟩,⟨Z1610,Z4965,Z1610,Z1610⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5473,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z5845 u126 126),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3602,Z6789,(R Z163 u8 8)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4636 u120 120),Z7754,(R (R Z1146 u70 70) u94 94)⟩,⟨Z1877,(R (R Z5222 u26 26) u90 90),Z1877,Z1877⟩,⟨Z2647,(R (R Z5593 u26 26) u90 90),Z2647,Z2647⟩⟩,⟨⟨Z346,Z3823,(R Z6941 u70 70),Z346⟩,⟨Z1365,(R Z4794 u8 8),Z7848,Z1365⟩,⟨Z2057,Z5292,Z2057,Z2057⟩,⟨Z2842,Z5663,Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4086,Z7217,(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1514 u94 94),(R (R Z4886 u8 8) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2238 107),(R Z5406 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3171,(R Z5775 u120 120),Z3171,Z3171⟩⟩,⟨⟨Z985,(R (R Z4430 u26 26) u90 90),Z7529,Z985⟩,⟨(R u16 Z1628 16),Z4992,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2484 u80 80),(R Z5495 u120 120),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3352,(R Z5865 u120 120),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R Z6586 u94 94),(R u65 Z25 65)⟩,⟨Z1025,(R (R Z4468 u26 26) u90 90),(R Z7588 u94 94),Z1025⟩,⟨Z1755,(R Z5027 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R (R (R Z5517 u26 26) u90 90) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z190,Z3658,Z6843,Z190⟩,⟨(R u88 Z1181 88),(R (R Z4716 u120 120) u126 126),(R Z7782 u94 94),(R u88 Z1181 88)⟩,⟨Z1949,(R (R Z5242 u26 26) u90 90),Z1949,Z1949⟩,⟨(R u113 Z2718 113),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3864,(R Z6996 u70 70),(R (R Z480 u14 14) u26 26)⟩,⟨Z1408,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1408,Z1408⟩,⟨(R Z2101 u120 120),(R Z5324 u124 124),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2946,Z5701,Z2946,Z2946⟩⟩,⟨⟨(R Z772 u80 80),(R Z4246 u126 126),Z7415,(R Z772 u80 80)⟩,⟨Z1578,Z4928,Z1578,Z1578⟩,⟨(R u107 Z2277 107),(R (R Z5431 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3260,Z5801,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z6700,(R u1 Z43 1)⟩,⟨Z1067,(R Z4544 u124 124),Z7619,Z1067⟩,⟨(R u43 Z1789 43),(R Z5048 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z5554,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3713,Z6862,(R (R Z271 u8 8) u14 14)⟩,⟨(R u88 Z1233 88),(R Z4744 u8 8),Z7810,(R u88 Z1233 88)⟩,⟨(R Z1992 u70 70),Z5259,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z5631 u26 26) u90 90),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z3886,(R Z7027 u70 70),(R u107 Z545 107)⟩,⟨(R Z1434 u26 26),(R (R Z4845 u8 8) u120 120),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2196,(R (R (R Z5349 u26 26) u90 90) u124 124),Z2196,Z2196⟩,⟨(R u107 Z3037 107),(R Z5723 u126 126),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4326,(R Z7457 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1594,(R Z4949 u124 124),Z1594,Z1594⟩,⟨Z2329,(R Z5452 u126 126),Z2329,Z2329⟩,⟨Z3276,Z5822,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3557,Z6751,(R u65 Z116 65)⟩,⟨Z1103,Z4604,(R Z7734 u94 94),Z1103⟩,⟨Z1858,Z5208,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R (R Z5581 u120 120) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z3765,Z6883,Z331⟩,⟨Z1292,(R (R Z4780 u8 8) u120 120),Z7832,Z1292⟩,⟨Z2038,Z5279,Z2038,Z2038⟩,⟨Z2828,(R (R (R (R Z5647 u26 26) u90 90) u120 120) u124 124),Z2828,Z2828⟩⟩,⟨⟨Z594,(R (R Z4036 u8 8) u120 120),Z7133,Z594⟩,⟨Z1468,(R (R Z4872 u8 8) u120 120),Z1468,Z1468⟩,⟨(R u43 Z2225 43),(R Z5386 u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3077,Z5755,Z3077,Z3077⟩⟩,⟨⟨Z941,Z4400,(R Z7492 u94 94),Z941⟩,⟨Z1614,(R (R Z4979 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5478 u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3317,(R (R Z5850 u124 124) u126 126),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3613,(R Z6797 u94 94),(R Z167 u8 8)⟩,⟨Z1161,Z4652,Z7762,Z1161⟩,⟨Z1881,Z5226,Z1881,Z1881⟩,⟨Z2652,(R (R Z5597 u26 26) u90 90),Z2652,Z2652⟩⟩,⟨⟨Z351,Z3828,(R Z6946 u70 70),Z351⟩,⟨Z1385,(R (R (R Z4800 u8 8) u26 26) u90 90),Z1385,Z1385⟩,⟨Z2066,Z5298,Z2066,Z2066⟩,⟨Z2848,Z5667,Z2848,Z2848⟩⟩,⟨⟨(R u109 Z657 109),(R Z4108 u120 120),(R Z7260 u94 94),(R u109 Z657 109)⟩,⟨Z1518,(R (R Z4892 u8 8) u126 126),Z1518,Z1518⟩,⟨Z2242,(R Z5410 u126 126),Z2242,Z2242⟩,⟨Z3181,(R Z5780 u124 124),Z3181,Z3181⟩⟩,⟨⟨Z991,(R (R Z4435 u26 26) u90 90),(R Z7534 u94 94),Z991⟩,⟨(R u16 Z1641 16),(R Z5000 u126 126),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2491 49),(R Z5501 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,(R (R (R Z5869 u120 120) u124 124) u126 126),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3462,(R Z6599 u94 94),(R u65 Z29 65)⟩,⟨Z1029,Z4484,Z7596,Z1029⟩,⟨Z1770,(R Z5032 u120 120),Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z5521,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3677,Z6847,Z194⟩,⟨Z1186,(R Z4726 u124 124),(R Z7787 u94 94),Z1186⟩,⟨Z1959,(R (R Z5246 u26 26) u90 90),Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R (R Z5619 u26 26) u90 90),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3874,(R (R Z7001 u70 70) u94 94),(R u78 Z486 78)⟩,⟨Z1412,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5335,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2971 u26 26),(R Z5707 u126 126),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z776,(R (R Z4262 u26 26) u90 90),Z7420,Z776⟩,⟨Z1582,Z4932,Z1582,Z1582⟩,⟨(R u109 Z2313 109),(R (R Z5435 u26 26) u90 90),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3264,Z5806,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R Z6721 u70 70),(R u65 Z64 65)⟩,⟨Z1077,Z4568,Z7629,Z1077⟩,⟨(R u107 Z1819 107),(R (R Z5052 u120 120) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z5559,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z315,Z3722,Z6869,Z315⟩,⟨(R u88 Z1241 88),(R (R Z4749 u8 8) u126 126),Z7816,(R u88 Z1241 88)⟩,⟨Z1996,(R Z5266 u126 126),Z1996,Z1996⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z5635 u26 26) u90 90) u124 124),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z3987 u8 8),(R Z7032 u70 70),(R u107 Z554 107)⟩,⟨Z1444,(R Z4854 u8 8),Z1444,Z1444⟩,⟨Z2202,Z5358,Z2202,Z2202⟩,⟨(R u107 Z3045 107),(R Z5739 u120 120),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z883,Z4340,Z7464,Z883⟩,⟨Z1602,Z4956,Z1602,Z1602⟩,⟨(R u45 Z2334 45),Z5456,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3280,Z5831,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,Z6779,(R u65 Z126 65)⟩,⟨Z1113,(R Z4612 u124 124),(R Z7740 u94 94),Z1113⟩,⟨Z1866,Z5213,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z5585 u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z3794,(R Z6897 u70 70),Z335⟩,⟨(R Z1301 u90 90),(R Z4785 u8 8),Z7836,(R Z1301 u90 90)⟩,⟨Z2047,Z5284,Z2047,Z2047⟩,⟨Z2833,(R (R (R Z5651 u26 26) u90 90) u124 124),Z2833,Z2833⟩⟩,⟨⟨(R Z612 u80 80),(R Z4048 u8 8),(R Z7141 u94 94),(R Z612 u80 80)⟩,⟨Z1503,(R Z4876 u8 8),Z1503,Z1503⟩,⟨(R u107 Z2229 107),(R Z5393 u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3115 45),Z5763,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z959,(R Z4412 u124 124),Z7498,Z959⟩,⟨Z1618,(R (R Z4983 u26 26) u90 90),Z1618,Z1618⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5483,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3322,Z5856,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z175,Z3618,Z6805,Z175⟩,⟨Z1165,(R Z4668 u126 126),Z7768,Z1165⟩,⟨Z1886,Z5230,Z1886,Z1886⟩,⟨(R Z2677 u120 120),(R (R Z5603 u26 26) u90 90),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u88 Z389 88),Z3842,(R Z6955 u70 70),(R u88 Z389 88)⟩,⟨Z1390,(R Z4806 u8 8),Z1390,Z1390⟩,⟨Z2079,(R Z5303 u120 120),Z2079,Z2079⟩,⟨Z2861,Z5673,Z2861,Z2861⟩⟩,⟨⟨(R u109 Z664 109),Z4120,Z7289,(R u109 Z664 109)⟩,⟨Z1534,(R (R Z4896 u8 8) u126 126),Z1534,Z1534⟩,⟨(R u43 Z2246 43),(R Z5414 u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3220,(R (R Z5784 u120 120) u126 126),Z3220,Z3220⟩⟩,⟨⟨Z998,(R (R Z4444 u26 26) u90 90),Z7541,Z998⟩,⟨(R u88 Z1660 88),Z5006,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u49 Z2505 49),(R Z5505 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3378,(R Z5996 u94 94),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R Z6088 u70 70),(R u1 Z9 1)⟩,⟨Z1009,(R (R (R Z4454 u26 26) u90 90) u120 120),Z7557,Z1009⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5018 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z5510 u26 26) u90 90),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z183,Z3637,Z6813,Z183⟩,⟨(R Z1172 u24 24),Z4692,(R Z7775 u94 94),(R Z1172 u24 24)⟩,⟨(R u45 Z1892 45),(R (R Z5235 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R (R Z5608 u26 26) u90 90),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R Z6965 u70 70),(R u65 Z437 65)⟩,⟨Z1397,(R (R (R Z4813 u8 8) u26 26) u90 90),Z1397,Z1397⟩,⟨Z2088,(R (R Z5308 u120 120) u126 126),Z2088,Z2088⟩,⟨Z2893,(R Z5689 u120 120),Z2893,Z2893⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4218,Z7405,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R (R Z4901 u8 8) u124 124) u126 126),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u43 Z2251 43),Z5422,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3238,(R Z5793 u124 124),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,Z6674,(R u1 Z36 1)⟩,⟨(R u88 Z1034 88),Z4512,(R Z7601 u94 94),(R u88 Z1034 88)⟩,⟨Z1776,Z5037,Z1776,Z1776⟩,⟨(R u49 Z2526 49),Z5535,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R Z6852 u94 94),(R u65 Z233 65)⟩,⟨Z1192,(R Z4737 u8 8),(R Z7792 u94 94),Z1192⟩,⟨Z1975,Z5252,Z1975,Z1975⟩,⟨Z2754,(R (R Z5624 u26 26) u90 90),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z503 78),Z3879,(R (R Z7006 u70 70) u94 94),(R u78 Z503 78)⟩,⟨Z1421,(R (R (R (R Z4835 u8 8) u26 26) u90 90) u124 124),Z1421,Z1421⟩,⟨Z2171,(R (R Z5342 u26 26) u90 90),Z2171,Z2171⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z5713 u120 120),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4280,Z7449,(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1587,(R (R Z4939 u26 26) u90 90),Z1587,Z1587⟩,⟨(R u109 Z2321 109),(R (R (R Z5440 u26 26) u90 90) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3269,(R (R Z5812 u120 120) u126 126),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3524,(R Z6727 u70 70),(R Z87 u70 70)⟩,⟨Z1091,(R Z4584 u126 126),(R Z7704 u94 94),Z1091⟩,⟨Z1840,Z5194,Z1840,Z1840⟩,⟨Z2574,(R Z5568 u120 120),Z2574,Z2574⟩⟩,⟨⟨(R Z323 u8 8),Z3756,Z6874,(R Z323 u8 8)⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R (R Z4771 u8 8) u26 26) u90 90),Z7823,(R (R u88 Z1251 88) u120 120)⟩,⟨Z2021,Z5271,Z2021,Z2021⟩,⟨Z2796,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z570 16),(R Z4004 u8 8),Z7072,(R u16 Z570 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z4863 u8 8),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2211 43),(R Z5369 u120 120),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3067,(R Z5745 u126 126),Z3067,Z3067⟩⟩,⟨⟨(R Z908 u26 26),(R Z4364 u126 126),Z7479,(R Z908 u26 26)⟩,⟨Z1607,(R Z4962 u120 120),Z1607,Z1607⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5462 u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3300,(R Z5837 u126 126),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z6786,Z141⟩,⟨(R u88 Z1125 88),Z4626,Z7750,(R u88 Z1125 88)⟩,⟨Z1874,(R Z5219 u124 124),Z1874,Z1874⟩,⟨Z2640,(R (R Z5590 u26 26) u90 90),Z2640,Z2640⟩⟩,⟨⟨Z343,Z3810,(R Z6938 u70 70),Z343⟩,⟨Z1360,(R Z4791 u8 8),Z7844,Z1360⟩,⟨Z2052,(R Z5289 u124 124),Z2052,Z2052⟩,⟨(R Z2838 u120 120),Z5658,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4072 u26 26) u90 90),Z7165,(R Z617 u80 80)⟩,⟨Z1509,(R Z4882 u8 8),Z1509,Z1509⟩,⟨(R u107 Z2235 107),Z5402,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3150 109),(R Z5771 u124 124),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z979,(R (R Z4424 u26 26) u90 90),Z7525,Z979⟩,⟨Z1624,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1624,Z1624⟩,⟨Z2478,(R Z5490 u120 120),Z2478,Z2478⟩,⟨Z3337,(R Z5862 u126 126),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z6549,(R u65 Z21 65)⟩,⟨(R u88 Z1020 88),(R (R (R Z4462 u26 26) u90 90) u126 126),Z7566,(R u88 Z1020 88)⟩,⟨Z1742,Z5023,Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R (R Z5514 u26 26) u90 90),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z187,Z3653,(R Z6839 u94 94),Z187⟩,⟨(R u88 Z1178 88),Z4706,(R Z7779 u94 94),(R u88 Z1178 88)⟩,⟨(R u109 Z1931 109),(R (R Z5239 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R (R Z5612 u26 26) u90 90),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z455,Z3861,(R Z6970 u70 70),Z455⟩,⟨Z1401,(R (R Z4822 u8 8) u120 120),Z1401,Z1401⟩,⟨(R Z2098 u120 120),(R Z5312 u126 126),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u113 Z2934 113),(R Z5698 u120 120),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z732 16),Z4236,Z7410,(R u16 Z732 16)⟩,⟨Z1575,(R (R Z4924 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u107 Z2272 107),(R Z5427 u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3250,(R Z5798 u120 120),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,Z6694,(R u1 Z40 1)⟩,⟨Z1063,Z4532,Z7608,Z1063⟩,⟨Z1781,(R Z5043 u120 120),Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z5546,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3708,Z6857,(R (R Z268 u8 8) u14 14)⟩,⟨(R u88 Z1229 88),(R Z4741 u8 8),Z7799,(R u88 Z1229 88)⟩,⟨Z1986,(R Z5256 u126 126),Z1986,Z1986⟩,⟨Z2770,(R (R (R Z5628 u26 26) u90 90) u120 120),Z2770,Z2770⟩⟩,⟨⟨(R u43 Z522 43),Z3883,(R Z7021 u70 70),(R u43 Z522 43)⟩,⟨Z1431,(R Z4841 u8 8),Z1431,Z1431⟩,⟨Z2177,(R (R Z5346 u26 26) u90 90),Z2177,Z2177⟩,⟨(R u43 Z3005 43),Z5719,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4314,(R Z7454 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1591,Z4945,Z1591,Z1591⟩,⟨(R u109 Z2326 109),Z5446,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3273,(R Z5819 u120 120),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,(R Z6739 u94 94),(R u1 Z100 1)⟩,⟨Z1100,Z4594,Z7723,Z1100⟩,⟨Z1850,(R Z5204 u120 120),Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R Z5578 u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z328,Z3761,Z6878,Z328⟩,⟨(R Z1275 u26 26),(R Z4775 u8 8),Z7827,(R Z1275 u26 26)⟩,⟨Z2028,Z5276,Z2028,Z2028⟩,⟨Z2810,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z582 16),(R Z4024 u8 8),(R Z7086 u94 94),(R u16 Z582 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z4868 u8 8),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2217 43),Z5383,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3074,(R Z5749 u120 120),Z3074,Z3074⟩⟩,⟨⟨(R Z933 u90 90),Z4384,Z7484,(R Z933 u90 90)⟩,⟨Z1611,(R (R Z4966 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5474,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3314 u120 120) u126 126),Z5846,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3606,Z6792,(R Z164 u8 8)⟩,⟨Z1148,(R Z4640 u124 124),Z7759,Z1148⟩,⟨Z1878,Z5223,Z1878,Z1878⟩,⟨Z2648,(R (R (R Z5594 u26 26) u90 90) u120 120),Z2648,Z2648⟩⟩,⟨⟨Z347,Z3825,(R Z6942 u70 70),Z347⟩,⟨Z1371,(R (R Z4795 u8 8) u120 120),Z7849,Z1371⟩,⟨Z2060,(R Z5294 u120 120),Z2060,Z2060⟩,⟨Z2843,Z5664,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4088,(R Z7248 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1515 u94 94),(R (R Z4887 u8 8) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2239 107),Z5407,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3173,(R Z5776 u124 124),Z3173,Z3173⟩⟩,⟨⟨Z986,(R (R Z4432 u26 26) u90 90),Z7530,Z986⟩,⟨(R u16 Z1631 16),Z4993,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2485 u80 80),(R Z5496 u124 124),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3353,(R (R Z5866 u124 124) u126 126),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R Z6588 u94 94),(R u65 Z26 65)⟩,⟨(R u88 Z1026 88),Z4472,Z7590,(R u88 Z1026 88)⟩,⟨Z1756,Z5028,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R (R Z5518 u26 26) u90 90) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z191,Z3671,Z6844,Z191⟩,⟨(R u88 Z1182 88),(R Z4720 u120 120),(R Z7783 u94 94),(R u88 Z1182 88)⟩,⟨Z1950,(R (R (R Z5243 u26 26) u90 90) u120 120),Z1950,Z1950⟩,⟨(R u113 Z2719 113),(R (R Z5616 u26 26) u90 90),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3866,(R Z6997 u70 70),(R Z483 u26 26)⟩,⟨Z1409,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1409,Z1409⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5327 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2949,(R (R Z5703 u120 120) u126 126),Z2949,Z2949⟩⟩,⟨⟨(R Z773 u80 80),(R Z4248 u126 126),Z7417,(R Z773 u80 80)⟩,⟨Z1579,Z4929,Z1579,Z1579⟩,⟨(R u45 Z2297 45),(R (R Z5432 u26 26) u90 90),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3261,Z5802,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,Z6712,(R u1 Z44 1)⟩,⟨Z1068,(R Z4548 u126 126),Z7623,Z1068⟩,⟨Z1807,(R Z5049 u126 126),Z1807,Z1807⟩,⟨(R u113 Z2551 113),(R Z5555 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3715,Z6863,(R Z272 u14 14)⟩,⟨(R u88 Z1235 88),(R Z4746 u8 8),Z7811,(R u88 Z1235 88)⟩,⟨(R Z1993 u70 70),Z5260,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2783 u120 120),(R (R Z5632 u26 26) u90 90),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z3976 u8 8),(R Z7029 u70 70),(R u107 Z547 107)⟩,⟨(R Z1435 u26 26),(R (R Z4846 u8 8) u124 124),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2197,(R (R (R Z5350 u26 26) u90 90) u126 126),Z2197,Z2197⟩,⟨(R u107 Z3041 107),Z5724,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4332,(R Z7458 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1599,Z4952,Z1599,Z1599⟩,⟨(R u45 Z2330 45),Z5453,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3277,(R Z5828 u120 120),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R Z6755 u94 94),(R u65 Z117 65)⟩,⟨Z1104,(R Z4606 u120 120),(R Z7736 u94 94),Z1104⟩,⟨Z1859,(R (R Z5209 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R (R Z5582 u120 120) u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z3767,(R Z6886 u70 70),Z332⟩,⟨Z1293,(R (R Z4781 u8 8) u124 124),Z7833,Z1293⟩,⟨Z2043,(R Z5281 u120 120),Z2043,Z2043⟩,⟨Z2830,(R (R (R (R Z5648 u26 26) u90 90) u120 120) u126 126),Z2830,Z2830⟩⟩,⟨⟨Z605,(R (R Z4040 u8 8) u124 124),Z7135,Z605⟩,⟨Z1471,(R (R Z4873 u8 8) u124 124),Z1471,Z1471⟩,⟨(R u107 Z2226 107),(R Z5388 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3078,Z5756,Z3078,Z3078⟩⟩,⟨⟨Z953,Z4402,Z7493,Z953⟩,⟨Z1615,(R (R Z4980 u26 26) u90 90),Z1615,Z1615⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5479 u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3318,(R Z5851 u124 124),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z172,Z3614,Z6800,Z172⟩,⟨Z1162,(R Z4658 u120 120),Z7764,Z1162⟩,⟨Z1882,Z5227,Z1882,Z1882⟩,⟨Z2670,(R (R Z5598 u26 26) u90 90),Z2670,Z2670⟩⟩,⟨⟨Z352,Z3829,(R Z6949 u70 70),Z352⟩,⟨Z1387,(R Z4802 u8 8),Z1387,Z1387⟩,⟨(R Z2072 u8 8),(R Z5299 u120 120),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2851,(R Z5669 u124 124),Z2851,Z2851⟩⟩,⟨⟨(R u109 Z659 109),(R Z4112 u124 124),(R Z7261 u94 94),(R u109 Z659 109)⟩,⟨Z1521,(R Z4893 u8 8),Z1521,Z1521⟩,⟨(R u43 Z2243 43),Z5411,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3182,(R Z5781 u126 126),Z3182,Z3182⟩⟩,⟨⟨Z992,(R (R Z4436 u26 26) u90 90),(R Z7535 u94 94),Z992⟩,⟨(R u16 Z1644 16),Z5001,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2492 49),Z5502,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3372,(R (R Z5870 u120 120) u124 124),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3463,(R Z6600 u94 94),(R u65 Z30 65)⟩,⟨Z1030,Z4492,(R Z7597 u94 94),Z1030⟩,⟨Z1771,(R Z5033 u124 124),Z1771,Z1771⟩,⟨Z2522,Z5522,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R Z6848 u94 94),(R u1 Z195 1)⟩,⟨Z1187,(R Z4728 u124 124),(R Z7788 u94 94),Z1187⟩,⟨Z1962,Z5247,Z1962,Z1962⟩,⟨Z2734,(R (R Z5620 u26 26) u90 90),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z492 78),Z3875,(R (R Z7002 u70 70) u94 94),(R u78 Z492 78)⟩,⟨Z1413,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5336 u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2972 u26 26),Z5708,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4263 u26 26) u90 90),Z7422,(R u16 Z783 16)⟩,⟨Z1583,(R Z4933 u120 120),Z1583,Z1583⟩,⟨(R u109 Z2314 109),(R (R Z5436 u26 26) u90 90),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3265,(R Z5807 u120 120),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R (R Z6722 u70 70) u94 94),(R u65 Z65 65)⟩,⟨Z1082,Z4570,Z7632,Z1082⟩,⟨(R u107 Z1827 107),(R Z5053 u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z5561,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z318,Z3733,Z6870,Z318⟩,⟨(R u88 Z1244 88),(R Z4750 u8 8),Z7817,(R u88 Z1244 88)⟩,⟨Z2006,Z5267,Z2006,Z2006⟩,⟨Z2787,(R (R (R Z5636 u26 26) u90 90) u126 126),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),(R Z3988 u8 8),(R Z7033 u70 70),(R u107 Z556 107)⟩,⟨Z1445,(R (R Z4855 u8 8) u120 120),Z1445,Z1445⟩,⟨Z2203,(R Z5360 u124 124),Z2203,Z2203⟩,⟨(R Z3047 u124 124),(R Z5741 u126 126),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z904 u26 26),Z4348,Z7467,(R Z904 u26 26)⟩,⟨Z1603,Z4957,Z1603,Z1603⟩,⟨(R u45 Z2335 45),Z5457,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3281,(R (R Z5832 u120 120) u124 124),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,Z6780,(R u65 Z127 65)⟩,⟨Z1114,(R Z4616 u126 126),Z7743,Z1114⟩,⟨Z1867,Z5214,Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z5586 u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z336,Z3795,(R Z6932 u70 70),Z336⟩,⟨(R Z1302 u90 90),(R (R (R Z4786 u8 8) u26 26) u90 90),Z7838,(R Z1302 u90 90)⟩,⟨Z2048,Z5285,Z2048,Z2048⟩,⟨(R Z2834 u120 120),(R (R (R Z5652 u26 26) u90 90) u126 126),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4056,(R Z7142 u94 94),(R Z613 u80 80)⟩,⟨Z1504,(R Z4878 u8 8),Z1504,Z1504⟩,⟨(R u107 Z2230 107),(R Z5395 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3121 45),(R Z5764 u120 120),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z960,(R Z4414 u126 126),Z7500,Z960⟩,⟨Z1619,(R (R Z4984 u26 26) u90 90),Z1619,Z1619⟩,⟨Z2435,(R Z5484 u120 120),Z2435,Z2435⟩,⟨Z3324,(R (R Z5857 u120 120) u124 124),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z176,Z3620,Z6808,Z176⟩,⟨Z1166,Z4676,(R Z7769 u94 94),Z1166⟩,⟨Z1887,(R Z5231 u120 120),Z1887,Z1887⟩,⟨(R Z2678 u124 124),(R (R (R Z5604 u26 26) u90 90) u120 120),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u88 Z398 88),Z3843,(R Z6958 u70 70),(R u88 Z398 88)⟩,⟨Z1391,(R (R Z4809 u8 8) u120 120),Z1391,Z1391⟩,⟨Z2080,(R Z5304 u124 124),Z2080,Z2080⟩,⟨(R Z2862 u24 24),Z5675,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4200,Z7398,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z4897 u8 8),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2247 43),(R (R Z5415 u124 124) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3232,(R (R Z5786 u124 124) u126 126),Z3232,Z3232⟩⟩,⟨⟨Z999,(R (R Z4446 u26 26) u90 90),Z7544,Z999⟩,⟨(R u88 Z1669 88),Z5007,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2506 113),(R (R Z5506 u124 124) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3380,Z6006,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38787 ok38787)
