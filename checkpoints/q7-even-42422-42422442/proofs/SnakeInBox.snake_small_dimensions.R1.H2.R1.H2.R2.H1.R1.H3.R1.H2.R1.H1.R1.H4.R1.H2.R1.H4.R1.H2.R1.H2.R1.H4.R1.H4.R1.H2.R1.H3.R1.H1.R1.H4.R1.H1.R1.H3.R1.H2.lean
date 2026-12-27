import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s39291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249001657) (lf 1153024868229808142) (lf 57349)) (node (lf 10773348923201055662114) (lf 107213927612460) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 175926223028280) (lf 7379472332187444281368) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056347) (lf 8265060184905422045248) (lf 2056347) (lf 2056347))) (node (node (lf 110510650499207) (lf 115457101795695841518534718) (lf 1071971071261786192) (lf 110510650499207)) (node (lf 15772115115) (lf 1135014320024813612) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035271) (lf 123155906297886) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 950363984912433172) (lf 1876069) (lf 1876069))) (node (node (lf 114909770817673) (lf 3195173) (lf 8560226090190170095654) (lf 114909770817673)) (node (lf 11289920815357227327522) (lf 954875284275494988) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8191291231262545068174) (lf 109962706092076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 7674512142180183867400) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080595979) (lf 3490135) (lf 1153051259730493502) (lf 2080595979)) (node (lf 105015911276715) (lf 13691387980) (lf 105015911276715) (lf 105015911276715)) (node (lf 974937) (lf 123159127523406) (lf 974937) (lf 974937)) (node (lf 62129856946257) (lf 107762877497356) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1597575) (lf 2056315) (lf 1153051256911921172) (lf 1597575)) (node (lf 11342766215) (lf 774708756306296856) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 138548666662936) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 9372081002112122585152) (lf 16980353229) (lf 16980353229))) (node (node (lf 7379454317793297612932) (lf 17249050865) (lf 6936741473815424745508) (lf 7379454317793297612932)) (node (lf 12684992683) (lf 13691805772) (lf 12684992683) (lf 12684992683)) (node (lf 5302231115) (lf 9297996769550045495326) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 1004417077119418404) (lf 15906676933) (lf 15906676933))) (node (node (lf 1243039678253408260) (lf 3326251) (lf 8560172049193664806954) (lf 1243039678253408260)) (node (lf 65424767508519) (lf 1135039058432458864) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912858317001) (lf 8265060173910305767468) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057873069) (lf 7674593206973476683784) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14832607393) (lf 3309923) (lf 14832607393) (lf 14832607393)) (node (lf 11658900736126696767532) (lf 864793392700719162) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2023635) (lf 7822257256844736544822) (lf 2023635) (lf 2023635)) (node (lf 141303419347177) (lf 1071946878649925644) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4630814725) (lf 9372081034555501134010) (lf 801734202898137130) (lf 4630814725)) (node (lf 31338833158153) (lf 10940039198) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377215173) (lf 9371810764144247308312) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 9298086866831360507980) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1207006484530044938) (lf 3449251) (lf 8707709969688055742500) (lf 1207006484530044938)) (node (lf 1564815) (lf 878304194132918326) (lf 1564815) (lf 1564815)) (node (lf 59928820162629) (lf 9371864810638310735902) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 1098994318964588586) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671546515) (lf 3375425) (lf 1153024871048380472) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 1143997877900525592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506252353737) (lf 139650191573046) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368015970476) (lf 8560136001704948105224) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 105014031999119) (lf 3408241) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956087) (lf 954873081829687368) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 7527136375461634375738) (lf 15101272277) (lf 15101272277)) (node (lf 2007157) (lf 855787287454646284) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 141304224719037) (lf 855787294031331388) (lf 10134610055)) (node (lf 101716168319113) (lf 878301994170105896) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503843527) (lf 9298167903037351002136) (lf 15503843527) (lf 15503843527)) (node (lf 106994141370981130044981282) (lf 1004406080123928584) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113810124972175) (lf 3326223) (lf 1153051257985663012) (lf 113810124972175)) (node (lf 1581225) (lf 1080971125435793466) (lf 1581225) (lf 1581225)) (node (lf 1062963875027697860) (lf 113260972589096) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175145161) (lf 140751649882174) (lf 16175145161) (lf 16175145161))) (node (node (lf 88520954929289) (lf 3244363) (lf 1153035866433257532) (lf 88520954929289)) (node (lf 864792845495894168) (lf 918826692624613416) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728659) (lf 138551351017536) (lf 1728659) (lf 1728659)) (node (lf 140203907735783) (lf 1153052355618258952) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12953329809) (lf 3506557) (lf 12953329809) (lf 12953329809)) (node (lf 105015911309471) (lf 1135039057157390448) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007691) (lf 9371864826031473524794) (lf 1007691) (lf 1007691)) (node (lf 8523800691) (lf 140751447654412) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 90119) (lf 16443580633) (lf 1153051256509267982) (lf 90119)) (node (lf 774711505958748292) (lf 1597584) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953575609) (lf 8264916047727113371672) (lf 12953575609) (lf 12953575609)) (node (lf 6510321741) (lf 7822347334334842257472) (lf 6510321741) (lf 6510321741))) (node (node (lf 84122371432581) (lf 141304358887615) (lf 140753058922600) (lf 84122371432581)) (node (lf 33538124898341) (lf 12215148598) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455598217) (lf 6863008537417445982238) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 116011094507580) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3326245) (lf 7010564482205951082538) (lf 1204243)) (node (lf 133603213631667) (lf 1144026466477916236) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 123156845821996) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 1062937482117349384) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1269899) (lf 3490139) (lf 1153035866970128452) (lf 1269899)) (node (lf 9224227824150620029098) (lf 16107307120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 679959) (lf 123159530176596) (lf 679959) (lf 679959)) (node (lf 1657386792662171752) (lf 130852622024716) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 1597587) (lf 8523833459) (lf 828752502127525924) (lf 1597587)) (node (lf 12282290311) (lf 878301993096364056) (lf 12282290311) (lf 12282290311)) (node (lf 1663171) (lf 8264961083723387158552) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 8855355999663247949896) (lf 778319) (lf 778319))) (node (node (lf 1006739467) (lf 17248952545) (lf 8707628904894762926116) (lf 1006739467)) (node (lf 12684992677) (lf 14228676692) (lf 12684992677) (lf 12684992677)) (node (lf 99740291179273090748661770) (lf 7822284265248361283614) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369543845) (lf 950362886608748582) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295441557) (lf 3227955) (lf 1153035865225297962) (lf 14295441557)) (node (lf 105015777091763) (lf 711652313672171544) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 8265096202707324796972) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091621) (lf 7010528434717234380808) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 990895282853200020) (lf 3309929) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12685107373) (lf 1080966174814896186) (lf 12685107373) (lf 12685107373)) (node (lf 1826967) (lf 9298023804341949300790) (lf 1826967) (lf 1826967)) (node (lf 141303419314385) (lf 936839987327189004) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11074183301) (lf 68727329235005) (lf 936842191719497770) (lf 11074183301)) (node (lf 11342766245) (lf 878301993499017246) (lf 11342766245) (lf 11342766245)) (node (lf 117111747289221) (lf 8265060162915189489688) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345375905) (lf 8855392031758801862734) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 43432789794827) (lf 3227913) (lf 8560145024297365651492) (lf 43432789794827)) (node (lf 16040419495) (lf 954870335600754742) (lf 16040419495) (lf 16040419495)) (node (lf 100344827939109294114947140) (lf 8855446048566051340318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 1004406083345154104) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12282159239) (lf 3506497) (lf 7231979464182001549372) (lf 12282159239)) (node (lf 35737953558553) (lf 819742003264143390) (lf 35737953558553) (lf 35737953558553)) (node (lf 8855446076609906966728) (lf 113262180548666) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856929871) (lf 7674701293364533772296) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 8191210140627843072142) (lf 3178869) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705567) (lf 927853683088670796) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272265) (lf 8855301948771138011194) (lf 15101272265) (lf 15101272265)) (node (lf 1675403390463279188) (lf 1062952873400696844) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 7305658333200028598407) (lf 139104127525053) (lf 1062952876890751036) (lf 7305658333200028598407)) (node (lf 15637881001) (lf 11543085091) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 9371702681051725103134) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 1004417075240370184) (lf 1876163) (lf 1876163))) (node (node (lf 13892706443) (lf 3277077) (lf 7674674288259443916838) (lf 13892706443)) (node (lf 1974465) (lf 918841539252813888) (lf 1974465) (lf 1974465)) (node (lf 1695823) (lf 138549740404776) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 140753864646772) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349909) (lf 3359055) (lf 8781713131959281877052) (lf 101715631349909)) (node (lf 33539064487979) (lf 1080956279210246184) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762089264516544363790356) (lf 116561655005256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114734831) (lf 765690004797243404) (lf 17114734831) (lf 17114734831))) (node (node (lf 8265006124671624741008) (lf 3408255) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 140200551866527) (lf 86871619387416) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810643) (lf 9371873833230728282170) (lf 1810643) (lf 1810643)) (node (lf 2089207) (lf 140753326931980) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1106053) (lf 17248755897) (lf 6272631656766815633428) (lf 1106053)) (node (lf 1026915284114751620) (lf 109962102702152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559201) (lf 102264782405656) (lf 12953559201) (lf 12953559201)) (node (lf 8389369933) (lf 9371873836529263165504) (lf 8389369933) (lf 8389369933))) (node (node (lf 110512261111941) (lf 9445881518900173848766) (lf 140753864228980) (lf 110512261111941)) (node (lf 59927477723179) (lf 13087752250) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 9371765731446508404766) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 116012436684880) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3260711) (lf 7231970447087142141994) (lf 12013723795)) (node (lf 1089971177395601554) (lf 1008922877850550356) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412361) (lf 6863008545114027376684) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 7010501413119470108680) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12550660251) (lf 3440993) (lf 8707908152260916215888) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 864791193677463606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 974871) (lf 131956428636256) (lf 974871) (lf 974871)) (node (lf 132507192107241) (lf 765702099425329164) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1409359877) (lf 16980599027) (lf 1062939682751217700) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 954870333587488792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 7527109335172172431384) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827023) (lf 8855365006862502707272) (lf 1827023) (lf 1827023))) (node (node (lf 11476787339) (lf 3162371) (lf 7231952429390097743908) (lf 11476787339)) (node (lf 1062952877763674276) (lf 16107044899) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772278987) (lf 9371810767442782191646) (lf 15772278987) (lf 15772278987)) (node (lf 7449927719) (lf 950362886877184042) (lf 7449927719) (lf 7449927719))) (node (node (lf 1237015) (lf 3277113) (lf 1153051258388316202) (lf 1237015)) (node (lf 101717107859607) (lf 837753103238774808) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573265) (lf 105565330604086) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057627309) (lf 1153014972222357512) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1302559) (lf 3309933) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 918839886764146752) (lf 16980123837) (lf 16980123837)) (node (lf 9076798002143725928598) (lf 8265060179407863906358) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107210014928) (lf 855777391849848844) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1105927) (lf 14020088513050138345532) (lf 140748898172970) (lf 1105927)) (node (lf 12416524455) (lf 900827138461597726) (lf 12416524455) (lf 12416524455)) (node (lf 8412670170696942895236) (lf 7822347312344609701912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005126304) (lf 9298167932724164952142) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9961593097067773902854) (lf 3195149) (lf 8560172045895129923620) (lf 9961593097067773902854)) (node (lf 12819161231) (lf 1135014320695902262) (lf 12819161231) (lf 12819161231)) (node (lf 130306155323595) (lf 9372080983420424912926) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145191) (lf 1062972120223285308) (lf 16175145191) (lf 16175145191))) (node (node (lf 10330428896601853558792) (lf 3195205) (lf 7674728343549600366652) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 918821195066474526) (lf 106115288719513) (lf 106115288719513)) (node (lf 8855446076609906933904) (lf 138550948364346) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 69826438324303) (lf 8707745983091911983112) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12953329823) (lf 3449251) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117051) (lf 1008919575893114958) (lf 140200686117051) (lf 140200686117051)) (node (lf 14564270233) (lf 7822320309438543102010) (lf 14564270233) (lf 14564270233)) (node (lf 16443662549) (lf 1062953972912341004) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 40133852209157) (lf 9445872513899808129212) (lf 1062953976402378814) (lf 40133852209157)) (node (lf 10994736881380184383522) (lf 878301994438541356) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57730333745221) (lf 8855211861385427648542) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892547) (lf 122608163454988) (lf 1892547) (lf 1892547))) (node (node (lf 13892837519) (lf 3522841) (lf 7674692302657953431590) (lf 13892837519)) (node (lf 12953428113) (lf 954873085252239432) (lf 12953428113) (lf 12953428113)) (node (lf 100949364644900102929465414) (lf 9371783751342576058408) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 828737101985054728) (lf 16040960235) (lf 16040960235))) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 1153055657642852412) (lf 6789122479188201341064)) (node (lf 105016045559987) (lf 900814493138354220) (lf 105016045559987) (lf 105016045559987)) (node (lf 121510330671253) (lf 139651399532616) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040943823) (lf 87970862497804) (lf 16040943823) (lf 16040943823))) (node (node (lf 417827) (lf 3539327) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 7526983234382605828120) (lf 17114325151) (lf 17114325151)) (node (lf 1827019) (lf 8855446063959214129210) (lf 1827019) (lf 1827019)) (node (lf 16577880247) (lf 140748226936846) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597573) (lf 1153056760913395896) (lf 1153014973027663892) (lf 1597573)) (node (lf 10847144904496058220550) (lf 131954482741360) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17248559289) (lf 113259898847256) (lf 17248559289) (lf 17248559289)) (node (lf 1843421) (lf 9298167925027583557696) (lf 1843421) (lf 1843421))) (node (node (lf 110512261243017) (lf 17249067249) (lf 7674593222366639472676) (lf 110512261243017)) (node (lf 59926403915789) (lf 13087801408) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 7600896314765679738910) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 950352990869733412) (lf 16443580645) (lf 16443580645))) (node (node (lf 46730922074131) (lf 3195179) (lf 8781496949281563050026) (lf 46730922074131)) (node (lf 34638441930803) (lf 1080987068958376032) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843418185) (lf 7527172396562072010796) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623630630956) (lf 8707601867903835865096) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12684894363) (lf 3539297) (lf 1153055658985029712) (lf 12684894363)) (node (lf 68723570860077) (lf 1008906381753581622) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777863) (lf 139654083887216) (lf 1777863) (lf 1777863)) (node (lf 132507192074449) (lf 882795691481792524) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2483134469) (lf 17114816747) (lf 846768000148668454) (lf 2483134469)) (node (lf 57727112241189) (lf 1144021517937393688) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 7600923333064909127704) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332555800657) (lf 8855446071655795523656) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 909820593553129611) (lf 3252619) (lf 7010609514903689986084) (lf 909820593553129611)) (node (lf 1958059) (lf 16912769148) (lf 1958059) (lf 1958059)) (node (lf 1679437) (lf 9298059819944828796958) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 950373881993625642) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268893331) (lf 3244349) (lf 1153035865762168882) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 927825095786348568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912724066449) (lf 116560447045686) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104127393965) (lf 1153022668803866632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551960982613777399822) (lf 3244399) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 1135012668878323776) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385241) (lf 9298113876334496874550) (lf 5973385241) (lf 5973385241)) (node (lf 16846332147) (lf 1071950177184858124) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 9597689991) (lf 141304224768189) (lf 846777895753318456) (lf 9597689991)) (node (lf 128104447402121) (lf 1080971123556745246) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912811079) (lf 8855392002071987912728) (lf 6912811079) (lf 6912811079)) (node (lf 942181) (lf 9372081019704308629600) (lf 942181) (lf 942181))) (node (node (lf 87420906365063) (lf 3162383) (lf 1153035864822644772) (lf 87420906365063)) (node (lf 1417385) (lf 918841538850160698) (lf 1417385) (lf 1417385)) (node (lf 130306960662733) (lf 102265856147496) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145189) (lf 140751649865788) (lf 16175145189) (lf 16175145189))) (node (node (lf 10330573028832560971784) (lf 3342661) (lf 1153029269363392572) (lf 10330573028832560971784)) (node (lf 12416639129) (lf 11275468840) (lf 12416639129) (lf 12416639129)) (node (lf 679955) (lf 113262583201856) (lf 679955) (lf 679955)) (node (lf 13503584176538450182222) (lf 9002947931467330224136) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 123705863954577) (lf 3391869) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575583) (lf 1080980468466057300) (lf 12953575583) (lf 12953575583)) (node (lf 761883) (lf 9371846811632964010042) (lf 761883) (lf 761883)) (node (lf 16443547861) (lf 1044949469739221004) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9740205152082650513412) (lf 14093884496544902529118) (lf 1062957274937262148) (lf 9740205152082650513412)) (node (lf 12550774955) (lf 918828892922937388) (lf 12550774955) (lf 12550774955)) (node (lf 99135164195684672269221896) (lf 109961766567966) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 950352989393338382) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059465) (lf 3473695) (lf 1153024869840420902) (lf 114908697059465)) (node (lf 16174817425) (lf 1080973874818842696) (lf 16174817425) (lf 16174817425)) (node (lf 131405666967755) (lf 9372080988917983051816) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 140746615259144) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 1153035866567475262) (lf 7969822190145161576584)) (node (lf 103916399648923) (lf 12214992950) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002018649834406036) (lf 131955086458956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718415) (lf 93469226123276) (lf 17114718415) (lf 17114718415))) (node (node (lf 1466531) (lf 107212585435160) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 7822176175558769311768) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 9372026955618059157562) (lf 2056403) (lf 2056403)) (node (lf 17249001717) (lf 7674584203072756809742) (lf 17249001717) (lf 17249001717)))))) (node (node (node (node (node (lf 90117) (lf 16577798329) (lf 1153029266276384782) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1179683) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223011896) (lf 7527046284777389129752) (lf 175926223011896) (lf 175926223011896)) (node (lf 9224371956932425629850) (lf 8855355995265201438784) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001325703) (lf 141304358985975) (lf 1098992669026058320) (lf 92919001325703)) (node (lf 15771984011) (lf 1144008874291871788) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 131951999451166) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 116009886548010) (lf 7315726437) (lf 7315726437))) (node (node (lf 14026940553) (lf 3227941) (lf 1153035864956862502) (lf 14026940553)) (node (lf 11289920813158002606098) (lf 1008918479804039244) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092566125297806) (lf 112161729380396) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 765699906710355976) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3959676955) (lf 3359067) (lf 1153052359242137662) (lf 3959676955)) (node (lf 102816351084699) (lf 13825605710) (lf 102816351084699) (lf 102816351084699)) (node (lf 729111) (lf 131955220676686) (lf 729111) (lf 729111)) (node (lf 62129856913489) (lf 114359947362316) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1204363) (lf 8523849851) (lf 1153055654958497812) (lf 1204363)) (node (lf 15503532199) (lf 878296495538143256) (lf 15503532199) (lf 15503532199)) (node (lf 614467) (lf 139648178307096) (lf 614467) (lf 614467)) (node (lf 1810637) (lf 7600977402648716738632) (lf 1810637) (lf 1810637))) (node (node (lf 7379454317793767399558) (lf 17249050849) (lf 7010528450110397169700) (lf 7379454317793767399558)) (node (lf 15906218155) (lf 13825761358) (lf 15906218155) (lf 15906218155)) (node (lf 5167996939) (lf 9371783745845017919518) (lf 5167996939) (lf 5167996939)) (node (lf 15906676901) (lf 140751649669156) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268876947) (lf 3391789) (lf 1153029268155433002) (lf 10268876947)) (node (lf 34638307680295) (lf 1135039060579942512) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573325) (lf 8855355984270085161004) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127639757) (lf 8707610875103090622472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14832607381) (lf 3178857) (lf 14832607381) (lf 14832607381)) (node (lf 1423205656064114732) (lf 900822189719748666) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1728663) (lf 9297996782744185028662) (lf 1728663) (lf 1728663)) (node (lf 16175177961) (lf 140748494503948) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 10000343173) (lf 2072701) (lf 828755800662409258) (lf 10000343173)) (node (lf 57728185999397) (lf 10603749406) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111478853765) (lf 7527172385566955733016) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 8855446073854818779212) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9887797121270128132100) (lf 3547567) (lf 8781496945983028166692) (lf 9887797121270128132100)) (node (lf 1958079) (lf 900819991971561526) (lf 1958079) (lf 1958079)) (node (lf 44535388872717) (lf 8265069173412979130398) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 140751649718314) (lf 1908841) (lf 1908841))) (node (node (lf 12282159251) (lf 3408193) (lf 1153025970560024632) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 756691608480841758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085524113) (lf 105565599039546) (lf 123709085524113) (lf 123709085524113)) (node (lf 9298226494919463764140) (lf 8707709954294892953608) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8191075032088930599054) (lf 3457393) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956063) (lf 1008916277358231624) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368585) (lf 7600923351756606799930) (lf 14564368585) (lf 14564368585)) (node (lf 68727329415253) (lf 882808885621522444) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13355835527) (lf 141304224653533) (lf 882808891795603516) (lf 13355835527)) (node (lf 128105521160357) (lf 878304193193394216) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165191) (lf 9371954879332323426328) (lf 13893165191) (lf 13893165191)) (node (lf 1892581) (lf 936823494854443016) (lf 1892581) (lf 1892581))) (node (node (lf 13892722831) (lf 3178773) (lf 6936741474914936373286) (lf 13892722831)) (node (lf 1384593) (lf 1135014320964337722) (lf 1384593) (lf 1384593)) (node (lf 1062970472298815690) (lf 116559507521576) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16175145129) (lf 140753059340392) (lf 16175145129) (lf 16175145129))) (node (node (lf 101715631349911) (lf 3375437) (lf 8707908141265799938108) (lf 101715631349911)) (node (lf 1531963) (lf 927833891879370792) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 139650862661696) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 1153055654153191432) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 15100813457) (lf 3539325) (lf 15100813457) (lf 15100813457)) (node (lf 140200551866551) (lf 1144046256412147824) (lf 140200551866551) (lf 140200551866551)) (node (lf 614427) (lf 8265069188806141919290) (lf 614427) (lf 614427)) (node (lf 8523800679) (lf 1062977062656868364) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 155655) (lf 16443580601) (lf 765699907515662356) (lf 155655)) (node (lf 1026915284316102818) (lf 107214598701110) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575585) (lf 8855211858086892765208) (lf 12953575585) (lf 12953575585)) (node (lf 8389402717) (lf 8265069192104676802624) (lf 8389402717) (lf 8389402717))) (node (node (lf 92918464454789) (lf 9445881521099734106334) (lf 1071986464424575084) (lf 92918464454789)) (node (lf 24741897609229) (lf 12214362166) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 7084369466302363254814) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852630117) (lf 122608164274236) (lf 7852630117) (lf 7852630117))) (node (node (lf 3422724115) (lf 3162407) (lf 6936804527508742930474) (lf 3422724115)) (node (lf 133603213598867) (lf 1144026468625399884) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523156041) (lf 131952938975276) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792478765) (lf 140748226887688) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1532059) (lf 3318163) (lf 1153051260133146692) (lf 1532059)) (node (lf 9224227824150620029082) (lf 16912613500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778263) (lf 131955623329876) (lf 778263) (lf 778263)) (node (lf 1657386792662171728) (lf 134151156957196) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 7158066364012550996100) (lf 8523833451) (lf 846766900637040676) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 878304192119652376) (lf 15503646887) (lf 15503646887)) (node (lf 1613893) (lf 9371765728147973521432) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 9298077857433082495048) (lf 1040479) (lf 1040479))) (node (node (lf 2885787659) (lf 17248952513) (lf 8781415881189735350308) (lf 2885787659)) (node (lf 15906218149) (lf 15033720928) (lf 15906218149) (lf 15906218149)) (node (lf 13893214411) (lf 8265006123018195828766) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 1004406082137194534) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235077) (lf 3277107) (lf 8707908131370195288106) (lf 117108257235077)) (node (lf 101717107957927) (lf 774702708455473176) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595529) (lf 8855446056262632734764) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057823949) (lf 7231889363602151653384) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 120958896832666) (lf 3342697) (lf 120958896832666) (lf 120958896832666)) (node (lf 139100906021037) (lf 1135009370343440442) (lf 139100906021037) (lf 139100906021037)) (node (lf 2023623) (lf 9371810780636921724982) (lf 2023623) (lf 2023623)) (node (lf 17248952553) (lf 140748628738060) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 13221666949) (lf 14020088513050675347548) (lf 1044928582776586282) (lf 13221666949)) (node (lf 101716168335525) (lf 878304192522305566) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 8855355973274968883224) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191888) (lf 9298113889528636407886) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 43432789794823) (lf 3293449) (lf 8707718976887310499876) (lf 43432789794823)) (node (lf 12819193999) (lf 1008913531129298998) (lf 12819193999) (lf 12819193999)) (node (lf 100344827885064449117683724) (lf 9298167906335885885470) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960349040680) (lf 950373883201585212) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 6715326495144419672198) (lf 3522881) (lf 8560145037491505184828) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 837756401773658142) (lf 31339772715033) (lf 31339772715033)) (node (lf 8265082710607389065360) (lf 116560715481146) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826572574823) (lf 8560145008904202862600) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 8191210140077751713934) (lf 3195253) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216672799) (lf 1008918476381487180) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843417) (lf 9298023806540972556346) (lf 1843417) (lf 1843417)) (node (lf 13724936101522781798484) (lf 1071960072789655564) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1122313) (lf 9445872513900345131228) (lf 140750106132540) (lf 1122313)) (node (lf 15637749897) (lf 11544059948) (lf 15637749897) (lf 15637749897)) (node (lf 57729259987013) (lf 94568603549726) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 116009482878988) (lf 1876131) (lf 1876131))) (node (node (lf 10671480967) (lf 3293461) (lf 1153022670817132582) (lf 10671480967)) (node (lf 1974417) (lf 954870336271843392) (lf 1974417) (lf 1974417)) (node (lf 61028331806735) (lf 139649252048936) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 140753864745076) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094446217) (lf 3408207) (lf 9003074060844199149628) (lf 101715094446217)) (node (lf 34638576115755) (lf 1134999474738790440) (lf 34638576115755) (lf 34638576115755)) (node (lf 102762974726248130400632852) (lf 123158724870216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194319) (lf 846754799297871884) (lf 16175194319) (lf 16175194319))) (node (node (lf 303139) (lf 3441023) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 6862900447727854010392) (lf 12819292319) (lf 12819292319)) (node (lf 1810635) (lf 8265096210403906191418) (lf 1810635) (lf 1810635)) (node (lf 2023655) (lf 140753863868428) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1138821) (lf 15638143161) (lf 6936714443421567451156) (lf 1138821)) (node (lf 1368103) (lf 109964250185800) (lf 1368103) (lf 1368103)) (node (lf 17248559293) (lf 105563317338136) (lf 17248559293) (lf 17248559293)) (node (lf 15101305045) (lf 9298113881832055013440) (lf 15101305045) (lf 15101305045))) (node (node (lf 92919001391241) (lf 9408965512754617893054) (lf 6789149506826970382372) (lf 92919001391241)) (node (lf 59926403964941) (lf 12885426211) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769540) (lf 7084387480700872769566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564517) (lf 122609506451536) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013756563) (lf 3309863) (lf 7674692304856976687146) (lf 12013756563)) (node (lf 1089973376418857106) (lf 1080980471888609364) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843434569) (lf 7600878308063751618604) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792429645) (lf 7231862342004387381256) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12550627475) (lf 3473761) (lf 1153049061915164752) (lf 12550627475)) (node (lf 1548349) (lf 918834389206007862) (lf 1548349) (lf 1548349)) (node (lf 103367511432038938879508502) (lf 138553498501216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107217) (lf 828752495148040204) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 2483101701) (lf 16980599019) (lf 1071946882005975076) (lf 2483101701)) (node (lf 1384489) (lf 1008913529116033048) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 7822257240352062128152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2089183) (lf 9298086864632337252424) (lf 2089183) (lf 2089183))) (node (node (lf 13624270987) (lf 3187075) (lf 7674674287159932289060) (lf 13624270987)) (node (lf 1400999) (lf 16107462768) (lf 1400999) (lf 1400999)) (node (lf 13893197963) (lf 7527172388865490616350) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 1004406082405629994) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080579607) (lf 3359035) (lf 1153055656434892842) (lf 2080579607)) (node (lf 105015642841255) (lf 864774701003046936) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595473) (lf 109963377180726) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104127590605) (lf 7674647250169005228040) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 34636696870927) (lf 3342701) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091053) (lf 954868683783176256) (lf 16980091053) (lf 16980091053)) (node (lf 1777753) (lf 9298077847537477845046) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 936842186350477324) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1006706695) (lf 14020088509751603462204) (lf 936846589766008882) (lf 1006706695)) (node (lf 11342766217) (lf 918841536971112478) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172895966150788) (lf 8265069170114444247064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 9371954909019137376334) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 87420906365067) (lf 3244301) (lf 8560226089090658467876) (lf 87420906365067)) (node (lf 16040583335) (lf 1144021519950659638) (lf 16040583335) (lf 16040583335)) (node (lf 130305886871749) (lf 94569274638376) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 1071972722408276028) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573011789929414664) (lf 3227973) (lf 8560172059089269456956) (lf 10330573011789929414664)) (node (lf 12953526455) (lf 1008893187614048286) (lf 12953526455) (lf 12953526455)) (node (lf 8855446076609772716176) (lf 139650460008506) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 69826438291535) (lf 8560226073697495678984) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15100813471) (lf 3187075) (lf 15100813471) (lf 15100813471)) (node (lf 12953575607) (lf 1080977169931173966) (lf 12953575607) (lf 12953575607)) (node (lf 1777817) (lf 8265042167208377647162) (lf 1777817) (lf 1777817)) (node (lf 139104664576213) (lf 140750239547404) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 40134926082057) (lf 9335178535360133824700) (lf 1071961175657136190) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 837764099630121004) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729259970569) (lf 100066161770526) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 116012436029452) (lf 1892515) (lf 1892515))) (node (node (lf 7600770206283894702214) (lf 3359007) (lf 8560136018197622521894) (lf 7600770206283894702214)) (node (lf 16174653585) (lf 1008916280780783688) (lf 16174653585) (lf 16174653585)) (node (lf 100948774286038799349235726) (lf 9371810772940340330536) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 846751500762972168) (lf 16846266603) (lf 16846266603))) (node (node (lf 7969714099905612644488) (lf 3244369) (lf 1153029269497610302) (lf 7969714099905612644488)) (node (lf 105016045559979) (lf 918828891647868972) (lf 105016045559979) (lf 105016045559979)) (node (lf 134704470204565) (lf 113263388508236) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773452495) (lf 846758097832804364) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1351843) (lf 107212584542232) (lf 1351843) (lf 1351843)) (node (lf 9371810785588751548574) (lf 9371657641756916432920) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056415) (lf 9298167921729048674362) (lf 2056415) (lf 2056415)) (node (lf 17114783975) (lf 6272631653468280750094) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1138823) (lf 1108019664322756792) (lf 8707709960891962720276) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 138551552508028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248559265) (lf 116558433779736) (lf 17248559265) (lf 17248559265)) (node (lf 14832804045) (lf 9371954901322555981888) (lf 14832804045) (lf 14832804045))) (node (node (lf 6198790635083801870468) (lf 17249067233) (lf 8707610890496253411364) (lf 6198790635083801870468)) (node (lf 59927477723149) (lf 13423108168) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443769480) (lf 7822257243650597011486) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 950362886474530852) (lf 15638241477) (lf 15638241477))) (node (node (lf 46730922074117) (lf 3244331) (lf 1153024870108856362) (lf 46730922074117)) (node (lf 31339772796967) (lf 1135030262339436640) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192781) (lf 8855337969871575646252) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 1153011673687425032) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12684845205) (lf 3162467) (lf 1153051262549065832) (lf 12684845205)) (node (lf 68723839311917) (lf 1080963975791640630) (lf 68723839311917) (lf 68723839311917)) (node (lf 2023641) (lf 139654889193596) (lf 2023641) (lf 2023641)) (node (lf 16175194345) (lf 936838887815544844) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 4630618117) (lf 17114816699) (lf 936839992696242214) (lf 4630618117)) (node (lf 31338833174537) (lf 774708756708950046) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747322053) (lf 7822284261949826400280) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 9372081006510169096264) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1206988890263601156) (lf 3285391) (lf 7231970443788607258660) (lf 1206988890263601156)) (node (lf 1564839) (lf 16913031292) (lf 1564839) (lf 1564839)) (node (lf 44535388921925) (lf 7600977379558972555294) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 1044951123436044330) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671562903) (lf 3277117) (lf 1153055656971763762) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 954846693550620696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353741) (lf 123157516910646) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368016167116) (lf 7010609499510527197192) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10551960982613777367054) (lf 3285391) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 1144019868133081152) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288969) (lf 9298167919530025418806) (lf 6510288969) (lf 6510288969)) (node (lf 16443662515) (lf 140748897206284) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10134560903) (lf 139105067245805) (lf 936849888300892216) (lf 10134560903)) (node (lf 12416524453) (lf 1134996726899245086) (lf 12416524453) (lf 12416524453)) (node (lf 13893181639) (lf 9298113859841822457880) (lf 13893181639) (lf 13893181639)) (node (lf 876647) (lf 9372081028500401651824) (lf 876647) (lf 876647))) (node (node (lf 9731956871) (lf 3211535) (lf 8707908128071660404772) (lf 9731956871)) (node (lf 1581229) (lf 954865386523361338) (lf 1581229) (lf 1581229)) (node (lf 130306960629957) (lf 105564391079976) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 140752455172156) (lf 15638241481) (lf 15638241481))) (node (node (lf 88520954929301) (lf 3408201) (lf 8560226102284798001212) (lf 88520954929301)) (node (lf 12953526441) (lf 837761899331797032) (lf 12953526441) (lf 12953526441)) (node (lf 1745107) (lf 116561118134336) (lf 1745107) (lf 1745107)) (node (lf 140203907735787) (lf 1153035862943596552) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805780625) (lf 3416479) (lf 10805780625) (lf 10805780625)) (node (lf 17114341567) (lf 1080987065535823968) (lf 17114341567) (lf 17114341567)) (node (lf 680011) (lf 7600977394952135344186) (lf 680011) (lf 680011)) (node (lf 139104664461525) (lf 1062963868517138444) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 79791760605869319544422404) (lf 14093884496544902398014) (lf 140750643003460) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 918841537910636588) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877768) (lf 112160789856286) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 950362884998135822) (lf 1990851) (lf 1990851))) (node (node (lf 10805715087) (lf 3490079) (lf 8560145025396877279270) (lf 10805715087)) (node (lf 1080969475229286544) (lf 1135017070347386952) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 114912858300559) (lf 100067101294636) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 6936615357632695353352) (lf 16040943819) (lf 16040943819))) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 8707908142365311565886) (lf 7969822190145161560200)) (node (lf 138001394393267) (lf 12483428410) (lf 138001394393267) (lf 138001394393267)) (node (lf 9003002017000365523092) (lf 138552156323916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372026984762366017742) (lf 101165807632396) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1351717) (lf 89620802043934) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 94568200896536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728667) (lf 7600959383852160712768) (lf 1728667) (lf 1728667)) (node (lf 16577896681) (lf 8707601871202370748430) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 155653) (lf 17248985321) (lf 1153035863346249742) (lf 155653)) (node (lf 10773348921001831055364) (lf 1335440) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575613) (lf 7600833261072361553944) (lf 12953575613) (lf 12953575613)) (node (lf 1810525) (lf 9298077853035035983936) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 141304358985967) (lf 140751448309840) (lf 110511187370119)) (node (lf 8633913990596238000266) (lf 1144021519279570988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 138549069316126) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 122607895838776) (lf 7852597349) (lf 7852597349))) (node (node (lf 14027071633) (lf 3260709) (lf 1153049059096592422) (lf 14027071633)) (node (lf 11289920815357025861650) (lf 1080976073842098252) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125265038) (lf 113261241024556) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 846764700003172360) (lf 1941613) (lf 1941613))) (node (node (lf 1302683) (lf 3391835) (lf 1153055657777070142) (lf 1302683)) (node (lf 138001260109995) (lf 14228258900) (lf 138001260109995) (lf 138001260109995)) (node (lf 680007) (lf 138552290541646) (lf 680007) (lf 680007)) (node (lf 62129722695761) (lf 127554087092236) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1335435) (lf 8389615731) (lf 747687708834709540) (lf 1335435)) (node (lf 100616656707719) (lf 10939990040) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 6863008534118911098904) (lf 1614019) (lf 1614019)) (node (lf 2072797) (lf 7822338331533634011208) (lf 2072797) (lf 2072797))) (node (node (lf 7379454317793767399556) (lf 17249050817) (lf 7674611236765148987428) (lf 7379454317793767399556)) (node (lf 130303739125925) (lf 13826023502) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 7379562407478526738462) (lf 7181295691) (lf 7181295691)) (node (lf 16443547845) (lf 140752454975524) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295408787) (lf 3162419) (lf 8560226092389193351210) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 1144052854756982908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595533) (lf 9371864818334892130348) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127639725) (lf 1153012773199069192) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 103364831690900) (lf 3211625) (lf 103364831690900) (lf 103364831690900)) (node (lf 12953559227) (lf 918836588229263418) (lf 12953559227) (lf 12953559227)) (node (lf 1827015) (lf 9371783759039157452854) (lf 1827015) (lf 1827015)) (node (lf 17248952557) (lf 828753594659684364) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 11074084997) (lf 68727732084797) (lf 846770199171924010) (lf 11074084997)) (node (lf 57727112224777) (lf 13087522846) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907571875973) (lf 9298059816646293913624) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709622460577) (lf 9298167931624653324364) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1207006484530044932) (lf 3178761) (lf 9002857874867945439268) (lf 1207006484530044932)) (node (lf 1958031) (lf 900827140072210486) (lf 1958031) (lf 1958031)) (node (lf 59928820162573) (lf 9298086841542593069086) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454243913) (lf 140752455024682) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671546503) (lf 3440961) (lf 8707800052675719594040) (lf 10671546503)) (node (lf 1515577) (lf 774706006990356510) (lf 1515577) (lf 1515577)) (node (lf 132505178546321) (lf 109963645616186) (lf 132505178546321) (lf 132505178546321)) (node (lf 9298240007367613317292) (lf 8781496930589865377800) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576148511) (lf 1080973871396290632) (lf 34638576148511) (lf 34638576148511)) (node (lf 1777877) (lf 7822284280641524072506) (lf 1777877) (lf 1777877)) (node (lf 68727329300565) (lf 936852081955274764) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11208417415) (lf 141304224653501) (lf 936852087324147772) (lf 11208417415)) (node (lf 128104447385737) (lf 918841537642201128) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503777927) (lf 92369580261406) (lf 15503777927) (lf 15503777927)) (node (lf 1925349) (lf 950373879711924232) (lf 1925349) (lf 1925349))) (node (node (lf 10671480971) (lf 3195157) (lf 7010528451209908797478) (lf 10671480971)) (node (lf 1974441) (lf 1144021520219095098) (lf 1974441) (lf 1974441)) (node (lf 1062970472097464516) (lf 123156577386536) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15638012073) (lf 140753327775852) (lf 15638012073) (lf 15638012073))) (node (node (lf 101715094462601) (lf 3391821) (lf 8781695117560772362300) (lf 101715094462601)) (node (lf 34638710399027) (lf 954855489643642920) (lf 34638710399027) (lf 34638710399027)) (node (lf 64327135043605) (lf 112163608428616) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194343) (lf 87970459795468) (lf 16175194343) (lf 16175194343))) (node (node (lf 15101075617) (lf 3359103) (lf 15101075617) (lf 15101075617)) (node (lf 12819325087) (lf 1144052853481914492) (lf 12819325087) (lf 12819325087)) (node (lf 1007643) (lf 8855364999165921312826) (lf 1007643) (lf 1007643)) (node (lf 8523800631) (lf 140753058463756) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 548883) (lf 16443449529) (lf 936836693356052500) (lf 548883)) (node (lf 8412490009117514285188) (lf 107214867136570) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 9371720692151699734552) (lf 12953559225) (lf 12953559225)) (node (lf 6241820749) (lf 8855365002464456196160) (lf 6241820749) (lf 6241820749))) (node (node (lf 110510650499205) (lf 9445881521099733975230) (lf 140753327358060) (lf 110510650499205)) (node (lf 59926403964965) (lf 13087719478) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 7527091324072197799966) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 116011228725310) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3211559) (lf 7010591503803715354666) (lf 10134659219)) (node (lf 837769598262853778) (lf 1008919577168183374) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750412365) (lf 138550008840236) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 6789140484234552836104) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671579283) (lf 3375457) (lf 1153052359644790852) (lf 10671579283)) (node (lf 9224227824150619963546) (lf 17046831230) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974919) (lf 138552693194836) (lf 974919) (lf 974919)) (node (lf 1657386792662138960) (lf 17181179916) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 1089541) (lf 8523833403) (lf 855774099891798052) (lf 1089541)) (node (lf 15503515783) (lf 900827138058944536) (lf 15503515783) (lf 15503515783)) (node (lf 46734412161093) (lf 7084387477402337886232) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 7822347338732888768584) (lf 778271) (lf 778271))) (node (node (lf 2885804043) (lf 17248821441) (lf 1153014974101405732) (lf 2885804043)) (node (lf 15906349229) (lf 15033172035) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 8855301933377975222302) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 950357389318963242) (lf 7449944167) (lf 7449944167))) (node (node (lf 14295408773) (lf 3424567) (lf 1153049059365027882) (lf 14295408773)) (node (lf 101717107957911) (lf 10201727000) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858284177) (lf 9372026947921477763116) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104396091597) (lf 7674611221371986198536) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 120958896783508) (lf 3178861) (lf 120958896783508) (lf 120958896783508)) (node (lf 16980091067) (lf 1144016569598197818) (lf 16980091067) (lf 16980091067)) (node (lf 1630359) (lf 7822320307239519846454) (lf 1630359) (lf 1630359)) (node (lf 16175145169) (lf 828755793682972684) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 13221798021) (lf 14020088513050675347516) (lf 1062942981286101034) (lf 13221798021)) (node (lf 92919941079177) (lf 878307491057238046) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 9298077831044803428376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 9371900865823608832078) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1215988393071165446) (lf 3326217) (lf 1153025969217847332) (lf 1215988393071165446)) (node (lf 16040583339) (lf 1080963977066709046) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939109294114947084) (lf 9371954882630858309662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 1004417078730031164) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1253401) (lf 3547567) (lf 8707718990081450033212) (lf 1253401)) (node (lf 35737953443865) (lf 864777999537930270) (lf 35737953443865) (lf 35737953443865)) (node (lf 8855378520966094717072) (lf 123157785346106) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856897103) (lf 1153025967338799112) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805829785) (lf 3277173) (lf 10805829785) (lf 10805829785)) (node (lf 106115691405495) (lf 1080976070419546188) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272217) (lf 9371810782835944980538) (lf 15101272217) (lf 15101272217)) (node (lf 1675407238955302996) (lf 1098981670956531724) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 40133852209159) (lf 9445872513900345131196) (lf 936853186835775550) (lf 40133852209159)) (node (lf 8560118005452542083208) (lf 11543273516) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 6862963501421172195358) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 116009885581324) (lf 1925351) (lf 1925351))) (node (node (lf 113810124955783) (lf 3375385) (lf 7010609516003201613862) (lf 113810124955783)) (node (lf 11611218065) (lf 918844288233209928) (lf 11611218065) (lf 11611218065)) (node (lf 43435743043599) (lf 7084387486198430908456) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742763) (lf 87970057125896) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715631349897) (lf 3440975) (lf 1153051259596275772) (lf 101715631349897)) (node (lf 34638576050203) (lf 11543904300) (lf 34638576050203) (lf 34638576050203)) (node (lf 134704738771141) (lf 131954818023496) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203773485263) (lf 936826793187459084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 319523) (lf 3473791) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 7084261376612771282968) (lf 17114325175) (lf 17114325175)) (node (lf 2056413) (lf 9298113878533520130106) (lf 2056413) (lf 2056413)) (node (lf 2023607) (lf 738678309348737038) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1204357) (lf 1153056760913527000) (lf 6936741465019331723284) (lf 1204357)) (node (lf 10846928731713944436742) (lf 112163273441356) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 141300197728417) (lf 109961363914776) (lf 141300197728417) (lf 141300197728417)) (node (lf 15101305037) (lf 9371900858127027437632) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187435657) (lf 17249067261) (lf 6936723459416915230756) (lf 110511187435657)) (node (lf 33538124849165) (lf 12886237248) (lf 33538124849165) (lf 33538124849165)) (node (lf 7969930299079227113608) (lf 7379535385880762466334) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 129756533358700) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3326247) (lf 8560136020396645777450) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 1135023667417153620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192783) (lf 7084387488397454164012) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792233005) (lf 7674584199774221926408) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12550627467) (lf 3490145) (lf 8781713142954398154832) (lf 12550627467)) (node (lf 35738222026797) (lf 927841588460765238) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777875) (lf 139653010145376) (lf 1777875) (lf 1777875)) (node (lf 16175194349) (lf 846766893925957644) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 4630585349) (lf 16980598971) (lf 140748495519780) (lf 4630585349)) (node (lf 31338833174565) (lf 1080971123154092056) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8264979098121896673304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 8855392028460266979400) (lf 1826975) (lf 1826975))) (node (node (lf 11476885643) (lf 3219847) (lf 8781478931584518651940) (lf 11476885643)) (node (lf 1564843) (lf 16107044931) (lf 1564843) (lf 1564843)) (node (lf 15772246155) (lf 7822320294045380313118) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 950363986388828202) (lf 16577798375) (lf 16577798375))) (node (node (lf 3691192343) (lf 3391803) (lf 8707709977384637136946) (lf 3691192343)) (node (lf 105015642841239) (lf 900803498022076440) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556937) (lf 112162400469046) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127590573) (lf 6936804508817045258248) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10551960965571011592206) (lf 3162479) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1135012671898730668) (lf 1008911879311720512) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6510288981) (lf 9371864823832450269238) (lf 6510288981) (lf 6510288981)) (node (lf 8255348851) (lf 1044928579017981964) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 2617319431) (lf 141304224768245) (lf 1062947379332612146) (lf 2617319431)) (node (lf 15637749927) (lf 954870333990141982) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 8855364980474223640600) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 9298240000213807661152) (lf 843877) (lf 843877))) (node (node (lf 9731956875) (lf 3293453) (lf 8707800041680603316260) (lf 9731956875)) (node (lf 16040583311) (lf 878307492936286266) (lf 16040583311) (lf 16040583311)) (node (lf 121510062301381) (lf 7084324435803647606824) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257833) (lf 1071979319478042684) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330573028832560988180) (lf 3260741) (lf 8707746011679214305340) (lf 10330573028832560988180)) (node (lf 101717107875993) (lf 1134993977180651550) (lf 101717107875993) (lf 101717107875993)) (node (lf 696403) (lf 109964048269376) (lf 696403) (lf 696403)) (node (lf 13503584177088541573222) (lf 8707800026287440527368) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 123705863954585) (lf 3219847) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691372703) (lf 1135020365459718222) (lf 106115691372703) (lf 106115691372703)) (node (lf 761931) (lf 8855337977568157040698) (lf 761931) (lf 761931)) (node (lf 16980549861) (lf 936856480001851404) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 9740061028098481635332) (lf 9445872510601273245884) (lf 140750240350270) (lf 9740061028098481635332)) (node (lf 90068884532266470469812234) (lf 878304193461829676) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874249) (lf 102265185058846) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 122609505796108) (lf 1990891) (lf 1990891))) (node (node (lf 88520417992841) (lf 3408159) (lf 8707709970787567370278) (lf 88520417992841)) (node (lf 12953395345) (lf 1080973869248479267) (lf 12953395345) (lf 12953395345)) (node (lf 100949364644900102929465358) (lf 8855337967672552390696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 882780298318807048) (lf 15906726091) (lf 15906726091))) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 8560226103384309628990) (lf 7969822190145161576596)) (node (lf 138001528627387) (lf 1008900884195442732) (lf 138001528627387) (lf 138001528627387)) (node (lf 9003002018649834406084) (lf 116561923440716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114718439) (lf 90170691190796) (lf 17114718439) (lf 17114718439))) (node (node (lf 1368227) (lf 107214597963811) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 92369177608216) (lf 1581121) (lf 1581121)) (node (lf 1826971) (lf 9371954898024021098554) (lf 1826971) (lf 1826971)) (node (lf 17114783927) (lf 6789140487533087719438) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1204359) (lf 1153056760108089528) (lf 1153024868632461332) (lf 1204359)) (node (lf 10847144912192639614982) (lf 139651064135806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933595545760) (lf 123155503644696) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980353237) (lf 9298239982621621616704) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379382255801213173892) (lf 17249067201) (lf 1153012775078117412) (lf 7379382255801213173892)) (node (lf 11068532865973856010252) (lf 13423370312) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443753096) (lf 8264979101420431556638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 1004406082002976804) (lf 15638241445) (lf 15638241445))) (node (node (lf 1243006692703223812) (lf 3260715) (lf 8707718980185845383210) (lf 1243006692703223812)) (node (lf 34638441930791) (lf 1135030264486920288) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192777) (lf 7600977387255553949740) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824868412175078228012) (lf 6936723444023752441864) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12684894357) (lf 3195235) (lf 1153052362060709992) (lf 12684894357)) (node (lf 1423172670715281452) (lf 1135007171320184886) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1777815) (lf 7084387493895012302902) (lf 1777815) (lf 1777815)) (node (lf 17248952559) (lf 1044925280483049484) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 2483200005) (lf 16846315707) (lf 1062940782262845478) (lf 2483200005)) (node (lf 57728185999399) (lf 878296495940796446) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840344261) (lf 8265006119719660945432) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 8265069198701746569292) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1207006482449645572) (lf 3293443) (lf 7674692301558441803812) (lf 1207006482449645572)) (node (lf 1368207) (lf 17046986878) (lf 1368207) (lf 1368207)) (node (lf 59928551710789) (lf 8265060166213724373022) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 1062965521945559082) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268893319) (lf 3309885) (lf 8560136028093227171896) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 1008889889079164952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085556881) (lf 131953610063926) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368016167084) (lf 7231970428395444469768) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86441664369572064459407374) (lf 3342703) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956091) (lf 918844284810657864) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288921) (lf 9371954895824997842998) (lf 6510288921) (lf 6510288921)) (node (lf 16846315699) (lf 846777889042399244) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208302727) (lf 139105067180221) (lf 1062950677867495480) (lf 11208302727)) (node (lf 11342749833) (lf 1135014319085289502) (lf 11342749833) (lf 11342749833)) (node (lf 15503794375) (lf 9371900836136794882072) (lf 15503794375) (lf 15503794375)) (node (lf 942183) (lf 950352988990685192) (lf 942183) (lf 942183))) (node (node (lf 113809185431687) (lf 3244303) (lf 1153049058962374692) (lf 113809185431687)) (node (lf 1417361) (lf 954870335869190202) (lf 1417361) (lf 1417361)) (node (lf 8707854109071898132676) (lf 109962437656616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241449) (lf 950367286265937982) (lf 15638241449) (lf 15638241449))) (node (node (lf 84122774184073) (lf 3424585) (lf 8707800054874742849596) (lf 84122774184073)) (node (lf 12953526425) (lf 864783497096069160) (lf 12953526425) (lf 12953526425)) (node (lf 1728707) (lf 123158187999296) (lf 1728707) (lf 1728707)) (node (lf 132507192090831) (lf 1153049057083326472) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12953329817) (lf 3441021) (lf 12953329817) (lf 12953329817)) (node (lf 140200686117023) (lf 1135030261064368224) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007699) (lf 8265060181606887161914) (lf 1007699) (lf 1007699)) (node (lf 1135041812513980628) (lf 1071971067906097164) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 84122371432583) (lf 14093884496544365527102) (lf 1044949473497514064) (lf 84122371432583)) (node (lf 15772000427) (lf 927848737165393964) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485861384) (lf 113260301500446) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990819) (lf 1004406080526581774) (lf 1990819) (lf 1990819))) (node (node (lf 14026940559) (lf 3522847) (lf 1153025969352065062) (lf 14026940559)) (node (lf 1466419) (lf 1144024269602144328) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 102266124582956) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 7674485120582419595272) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269787) (lf 3490133) (lf 9003056047545201262654) (lf 1269787)) (node (lf 103916399583387) (lf 12886081600) (lf 103916399583387) (lf 103916399583387)) (node (lf 729171) (lf 139651667968076) (lf 729171) (lf 729171)) (node (lf 1974385) (lf 103364830920716) (lf 1974385) (lf 1974385))) (node (node (lf 55528088969221) (lf 107212988088350) (lf 55528088969221) (lf 55528088969221)) (node (lf 1441187619047702584) (lf 6715389545532692463640) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056395) (lf 8855337980866691924032) (lf 2056395) (lf 2056395)) (node (lf 16577896633) (lf 6936741461720796839950) (lf 16577896633) (lf 16577896633)))))) (node (node (node (node (node (lf 548869) (lf 17248985273) (lf 1153049057485979662) (lf 548869)) (node (lf 10773348923200854310916) (lf 1179715) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691421857) (lf 7822194189957278826520) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510321749) (lf 9371864829330008408128) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261111943) (lf 141304358985919) (lf 1062977066146562152) (lf 110512261111943)) (node (lf 1417261) (lf 12214255651) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 139648580960286) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 103364831109180) (lf 7047258181) (lf 7047258181))) (node (node (lf 936836693155233928) (lf 3309861) (lf 1153051258119880742) (lf 936836693155233928)) (node (lf 102816619585683) (lf 1135019269370642508) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 116559775957036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930667) (lf 936836692550746120) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1269907) (lf 3440987) (lf 8707800059272789360708) (lf 1269907)) (node (lf 7010609527555859234970) (lf 15033565280) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 974931) (lf 139651802185806) (lf 974931) (lf 974931)) (node (lf 13577312605488510992464) (lf 129753110380556) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1597579) (lf 8389615675) (lf 765702107344224292) (lf 1597579)) (node (lf 127005875314855) (lf 13087473688) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 7527091320773662916632) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 8265060189303468556360) (lf 794719) (lf 794719))) (node (node (lf 1138699) (lf 141304224686305) (lf 8560054952304818077732) (lf 1138699)) (node (lf 130304812884139) (lf 14228414548) (lf 130304812884139) (lf 130304812884139)) (node (lf 5302214667) (lf 7600923336363444011038) (lf 5302214667) (lf 5302214667)) (node (lf 16443547813) (lf 950352991003951142) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268876933) (lf 3195187) (lf 8707800044979138199594) (lf 10268876933)) (node (lf 93696104730988573316399126) (lf 1144052856904466556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 114912858316945) (lf 8855364991469339918380) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307900154029) (lf 6936741458422261956616) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 120957017735316) (lf 3228009) (lf 120957017735316) (lf 120957017735316)) (node (lf 139101174472891) (lf 1008908580776837178) (lf 139101174472891) (lf 139101174472891)) (node (lf 2023647) (lf 8265006136212335362102) (lf 2023647) (lf 2023647)) (node (lf 16175177937) (lf 846767993437601804) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 13221568645) (lf 68727329366077) (lf 882798996190953514) (lf 13221568645)) (node (lf 57728185999369) (lf 819744752982736926) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377247941) (lf 7600977376260437671960) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441441) (lf 9372081008709192351820) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1171471) (lf 3211529) (lf 1153024869706203172) (lf 1171471)) (node (lf 12819194023) (lf 918841538581725238) (lf 12819194023) (lf 12819194023)) (node (lf 59928551661581) (lf 9371873817837565493278) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 950363986925699122) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12282224791) (lf 3473729) (lf 1153051259327840312) (lf 12282224791)) (node (lf 35737953558569) (lf 10604380190) (lf 35737953558569) (lf 35737953558569)) (node (lf 132506252353681) (lf 112162668904506) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 1153024867827154952) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140627843104910) (lf 3506545) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705591) (lf 1135017066924834888) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564368537) (lf 8265006138411358617658) (lf 14564368537) (lf 14564368537)) (node (lf 1675407238955417700) (lf 1044938474622779404) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 13356032135) (lf 139104664527037) (lf 1044938478381236284) (lf 13356032135)) (node (lf 12416524425) (lf 954870334661230632) (lf 12416524425) (lf 12416524425)) (node (lf 8486430125394151096454) (lf 7084306415907579953182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 936823495659749384) (lf 1990885) (lf 1990885))) (node (node (lf 113810124955787) (lf 3227925) (lf 6936804525309719674918) (lf 113810124955787)) (node (lf 1581201) (lf 900827140743299136) (lf 1581201) (lf 1581201)) (node (lf 1062970472298815684) (lf 131952670539816) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8855486620552901755048) (lf 140753462091886) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88520954912905) (lf 3457357) (lf 1153049060572987452) (lf 88520954912905)) (node (lf 34638710399019) (lf 1008898685172187176) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762974726248130400632900) (lf 113263120072776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735759) (lf 738668406630367244) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 123705863905425) (lf 3383707) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325179) (lf 6346391613663047041048) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608356753915930) (lf 9298086856935755857978) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023667) (lf 1071986461069115404) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248886969) (lf 1062937482922655764) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 107215269789760) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115557171361) (lf 100065759117336) (lf 106115557171361) (lf 106115557171361)) (node (lf 8389369941) (lf 9298086860234290741312) (lf 8389369941) (lf 8389369941))) (node (node (lf 110511187370117) (lf 9445881521099197104318) (lf 140753461575790) (lf 110511187370117)) (node (lf 33538124898317) (lf 12483584058) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668971721) (lf 9297978755151535980574) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 122608298491966) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3227943) (lf 7010609518202224869418) (lf 12013707411)) (node (lf 1089973376620322978) (lf 1135020366734786638) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843434573) (lf 139649520484396) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930605) (lf 6936714436824497684488) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671579275) (lf 3408225) (lf 1153055658179723332) (lf 10671579275)) (node (lf 9224218816401005428890) (lf 837769595913191478) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 581655) (lf 139652204838996) (lf 581655) (lf 581655)) (node (lf 1657386792527921232) (lf 747687700647411724) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 872488965) (lf 17114833147) (lf 936838893184614436) (lf 872488965)) (node (lf 127005875298439) (lf 918841536568459288) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042054213) (lf 7379535382582227583000) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843423) (lf 8265069196502723313736) (lf 1843423) (lf 1843423))) (node (node (lf 5033287691) (lf 9482770506746634698944) (lf 6936804524210208047140) (lf 5033287691)) (node (lf 130304812884133) (lf 15033983072) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 9298023791147809767454) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 950360687853895722) (lf 7047274535) (lf 7047274535))) (node (node (lf 954846693886673028) (lf 3506487) (lf 8781713122063677227050) (lf 954846693886673028)) (node (lf 135802102669491) (lf 819738704729260056) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353743) (lf 102266795671606) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091565) (lf 8560054936911655288840) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 120958896832660) (lf 3244397) (lf 120958896832660) (lf 120958896832660)) (node (lf 12953559213) (lf 900825488254632000) (lf 12953559213) (lf 12953559213)) (node (lf 2023575) (lf 9298059833138968330294) (lf 2023575) (lf 2023575)) (node (lf 17248952529) (lf 846770192460890124) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 882795696851320965) (lf 14020088513050675216444) (lf 1098971778305130538) (lf 882795696851320965)) (node (lf 128104447402149) (lf 900809546275553310) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 9371864807339775852568) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 8855446074954330406990) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1216014781350232070) (lf 3178765) (lf 7674728330355460833316) (lf 1216014781350232070)) (node (lf 16040419471) (lf 1080971125167358006) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114897932) (lf 9372026940224896368670) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282128667113555558440) (lf 1062965523153518652) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 31337759285257) (lf 3178821) (lf 1153025970828460092) (lf 31337759285257)) (node (lf 1405154423445192728) (lf 900806796556959774) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8855446076609906966672) (lf 131953878499386) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 69826572574799) (lf 7674728314962298044424) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805829777) (lf 3252619) (lf 10805829777) (lf 10805829777)) (node (lf 12953575611) (lf 954876380364570702) (lf 12953575611) (lf 12953575611)) (node (lf 1777865) (lf 7600959380553625829434) (lf 1777865) (lf 1777865)) (node (lf 16980549875) (lf 140750105313292) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 22541666164741) (lf 9445872513900345000124) (lf 1044939577892864062) (lf 22541666164741)) (node (lf 10994520700901422022666) (lf 13087637548) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535120437257) (lf 7379472335485979164702) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 116011093688332) (lf 1990887) (lf 1990887))) (node (node (lf 13892706439) (lf 3424537) (lf 7231970444888118886438) (lf 13892706439)) (node (lf 16174653609) (lf 927851487487967304) (lf 16174653609) (lf 16174653609)) (node (lf 61028197556239) (lf 7379535391378320605224) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960491) (lf 738665108095467528) (lf 7449960491) (lf 7449960491))) (node (node (lf 119307817394313) (lf 3457359) (lf 1153052359107919932) (lf 119307817394313)) (node (lf 94905178124558541550665754) (lf 819749699845537836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311307415701) (lf 138551887888456) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718443) (lf 1062927584632881164) (lf 17114718443) (lf 17114718443))) (node (node (lf 352291) (lf 3506559) (lf 352291) (lf 352291)) (node (lf 140200551833759) (lf 7379409281792660979736) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810587) (lf 9371900854828492554298) (lf 1810587) (lf 1810587)) (node (lf 17114783987) (lf 936836692953399310) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1335429) (lf 1153056760913526968) (lf 7010528441314304147476) (lf 1335429)) (node (lf 10847144912192706764834) (lf 123158389719136) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12953526433) (lf 112160387203096) (lf 12953526433) (lf 12953526433)) (node (lf 16980386013) (lf 8855446067257749012544) (lf 16980386013) (lf 16980386013))) (node (node (lf 110512261177481) (lf 141304359002353) (lf 7010510435711887654948) (lf 110512261177481)) (node (lf 59927477723173) (lf 12885450816) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560226109437932765320) (lf 7527109338470707314718) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 17181696160) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3162411) (lf 8707709972986590625834) (lf 1220629)) (node (lf 1499191) (lf 1144030866671910996) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 8855274919476792344620) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 8560027915313891016712) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10805797013) (lf 3514795) (lf 1153051260938453072) (lf 10805797013)) (node (lf 68723839311931) (lf 954863186225037366) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827033) (lf 138554572243056) (lf 1827033) (lf 1827033)) (node (lf 141303419363561) (lf 855774093314916364) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1409392645) (lf 17114816755) (lf 765703206855852070) (lf 1409392645)) (node (lf 22542605918217) (lf 1135014318682636312) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 9371783742546483036184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 9298113886230101524552) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3227907) (lf 1153022670682914852) (lf 13624500363)) (node (lf 1400975) (lf 16107724912) (lf 1400975) (lf 1400975)) (node (lf 8634004080183119200394) (lf 8855337962174994251806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 950367284923760682) (lf 15638257863) (lf 15638257863))) (node (node (lf 3691241495) (lf 3178813) (lf 1153024870645727282) (lf 3691241495)) (node (lf 100617327796375) (lf 918817896531591192) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178579145) (lf 113261912113206) (lf 132505178579145) (lf 132505178579145)) (node (lf 130307497500845) (lf 7674674271766769500168) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10551960982613777399830) (lf 3211631) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 1080969473349779520) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 9298086854736732602422) (lf 5973385289) (lf 5973385289)) (node (lf 7852679219) (lf 1062942977795899404) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617368583) (lf 141304224768237) (lf 140749435043890) (lf 2617368583)) (node (lf 101716168335497) (lf 1008913529518686238) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302198343) (lf 9298086838244058185752) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 9372026976508780085344) (lf 876645) (lf 876645))) (node (node (lf 113809185431691) (lf 3326221) (lf 8781587017975575740452) (lf 113809185431691)) (node (lf 1071961176328683662) (lf 900827140340645946) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306155323589) (lf 100066832859176) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 140750105501756) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10330573028832560988168) (lf 3293509) (lf 8781532987974186729532) (lf 10330573028832560988168)) (node (lf 12416639145) (lf 1144001176435408926) (lf 12416639145) (lf 12416639145)) (node (lf 942163) (lf 112163071557696) (lf 942163) (lf 942163)) (node (lf 13503521126143666995278) (lf 8781587002582412951560) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 106113677910161) (lf 3375485) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200686117047) (lf 1144027564714475598) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007709) (lf 9298059835337991585850) (lf 1007709) (lf 1007709)) (node (lf 16980549845) (lf 140750642249740) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 9740205143286557491204) (lf 2089087) (lf 936856485370658884) (lf 9740205143286557491204)) (node (lf 10994736881380117200906) (lf 900827139401121836) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485877828) (lf 105563719991326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 17181696012) (lf 1925315) (lf 1925315))) (node (node (lf 9731956873) (lf 3440927) (lf 8781496947082539794470) (lf 9731956873)) (node (lf 16174620817) (lf 1080973869248479299) (lf 16174620817) (lf 16174620817)) (node (lf 100949364644900102929432590) (lf 9298086847040151207976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 936823494652559368) (lf 15906726059) (lf 15906726059))) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 8781587032269226901566) (lf 7969822186296669536392)) (node (lf 103916399648939) (lf 1144008873016803372) (lf 103916399648939) (lf 103916399648939)) (node (lf 8117540287063797563540) (lf 123158993305676) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16040911055) (lf 91270202834956) (lf 16040911055) (lf 16040911055))) (node (node (lf 1400995) (lf 107214866432035) (lf 1400995) (lf 1400995)) (node (lf 35738356260921) (lf 7527028270378879615000) (lf 35738356260921) (lf 35738356260921)) (node (lf 1728715) (lf 9298239979323086733370) (lf 1728715) (lf 1728715)) (node (lf 16577781943) (lf 6936714440123032567822) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1335431) (lf 1153055660596461752) (lf 1153025968144105492) (lf 1335431)) (node (lf 12282306727) (lf 878288798956634136) (lf 12282306727) (lf 12282306727)) (node (lf 1597507) (lf 131951596797976) (lf 1597507) (lf 1597507)) (node (lf 1810645) (lf 9372026958916594040896) (lf 1810645) (lf 1810645))) (node (node (lf 7379454313395251101828) (lf 141304358904033) (lf 6789167521225479897124) (lf 7379454313395251101828)) (node (lf 11611234469) (lf 13691543628) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 8855274911780210950174) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 950373881590972452) (lf 16443613413) (lf 16443613413))) (node (node (lf 1243039678052057092) (lf 3309867) (lf 7674728333653995716650) (lf 1243039678052057092)) (node (lf 31339772698647) (lf 1144037463741677664) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716465226540220488) (lf 7822338316140471222316) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104396091627) (lf 7010510420318724866056) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14832378005) (lf 3228003) (lf 1153055660864077932) (lf 14832378005)) (node (lf 1423205656265465914) (lf 1144014370574942262) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1728711) (lf 7379535399074901999670) (lf 1728711) (lf 1728711)) (node (lf 16175194321) (lf 1062939679260966924) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 4630683653) (lf 16846250171) (lf 140748629737510) (lf 4630683653)) (node (lf 57727112241161) (lf 10603487262) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 9298023787849274884120) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 8855365009061525962828) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9887797121270128132100) (lf 3350935) (lf 8560136017098110894116) (lf 9887797121270128132100)) (node (lf 1958055) (lf 17047249022) (lf 1958055) (lf 1958055)) (node (lf 42336231399437) (lf 9298077834343338311710) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 1071972721200316458) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282175639) (lf 3350935) (lf 8707709980683172020280) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 1134990678645768216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178579089) (lf 138550679928886) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855504637150434525356) (lf 7674692286165279014920) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88521357582479) (lf 3375473) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356211743) (lf 927851484065415240) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973286937) (lf 9372080996614564446262) (lf 5973286937) (lf 5973286937)) (node (lf 9224480056519836713138) (lf 140749836845068) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355786375) (lf 141304224719085) (lf 140749837697080) (lf 13355786375)) (node (lf 15637749925) (lf 1144021518340046878) (lf 15637749925) (lf 15637749925)) (node (lf 13490512007) (lf 8855446045267516456984) (lf 13490512007) (lf 13490512007)) (node (lf 942187) (lf 950362884595482632) (lf 942187) (lf 942187))) (node (node (lf 10671497359) (lf 3293455) (lf 8781713118765142343716) (lf 10671497359)) (node (lf 1974445) (lf 1008913531397734458) (lf 1974445) (lf 1974445)) (node (lf 990906280989769924) (lf 112161460944936) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 128108474212521) (lf 1098994320306765886) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101715094462613) (lf 3539273) (lf 8781587031169715273788) (lf 101715094462613)) (node (lf 12416524441) (lf 900812294115098664) (lf 12416524441) (lf 12416524441)) (node (lf 1990867) (lf 131954281152576) (lf 1990867) (lf 1990867)) (node (lf 16175194347) (lf 1153051256106614792) (lf 16175194347) (lf 16175194347))) (node (node (lf 15100813465) (lf 3473789) (lf 15100813465) (lf 15100813465)) (node (lf 12819325111) (lf 1144037460319125600) (lf 12819325111) (lf 12819325111)) (node (lf 679963) (lf 9298077849736501100602) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 1098992666072973324) (lf 2023543) (lf 2023543)))) (node (node (node (lf 92918464454791) (lf 14093884494345342271550) (lf 1062963872007028816) (lf 92918464454791)) (node (lf 12550758539) (lf 1080971124496269356) (lf 12550758539) (lf 12550758539)) (node (lf 128106595147973) (lf 116558836432926) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 950352989795991572) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10805715081) (lf 3178789) (lf 1153029267886997542) (lf 10805715081)) (node (lf 11289668611578869858322) (lf 927853686511222860) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092566125297862) (lf 105564659515436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 1152999579059339272) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080595987) (lf 3424599) (lf 1153049060707205182) (lf 2080595987)) (node (lf 138001394393259) (lf 13422952520) (lf 138001394393259) (lf 138001394393259)) (node (lf 729159) (lf 116562057658446) (lf 729159) (lf 729159)) (node (lf 62129856946281) (lf 104464342564876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10773096719422698307588) (lf 107213659177000) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 175926223028284) (lf 6862963498122637312024) (lf 175926223028284) (lf 175926223028284)) (node (lf 1663131) (lf 7600977398250670227520) (lf 1663131) (lf 1663131)) (node (lf 17249001705) (lf 8707709957593427836942) (lf 17249001705) (lf 17249001705)))))))
set_option maxRecDepth 524288 in
private def p39291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d6c35381ed242a07cc3d2885f0e7a1ba437886f71eae3cb435882c11dfa02b41398919116a2434905823304150c7e79081ed242a48b479b81f324923ccc4728317063a3d241908f3f063e3d4c12f869d041a00b477b82b505863cb47ab86ef051e02ac05d827308d7492c467431fa42a49247998317245a3cdc18e8f4906423cfc0f686af047a0c7c42188471eaa3d6c35187a50e7a1ba437b8f2d05823bf4056920b121a22d448c8277073209ca18fd215245a3cdc11e86af0d0a485c78089cb0d9e11a492987cd139222cc485831e864307cc906431fa42a48b479b8685242e3c0411e86af13961b3c23492530f9a273445d89550d960c8418f831d0f82399c7318e6524aa49647a78421007e11c423584390b2625fc460896d13d649343da8d070e223d5292cc425009a1aa422747b5936a266c3be86af0d0a07b473386a30e7e1ba437886f70cc23d5c79687b5241621ec3ac84a109e5495690b8f01097249547a78421007e10e292ad2171cca109402686a924b21142929c5630aca3d3c8f3c425009a1aa422849cba42a1a1490b8f0103e6269445a89cb0f9a15947a7804d23cd494615a8f2c91cb3c840f692171e024944119825f1ea61a1435788e50ac615947a78425009a1aa422884690d9e494c4d148e59e42494412f8f530d5e1a1411987c1242e3c0473292551e9e109402686a911ca1b3c2348451089e496630d85c50af123960f689a3134a22cc45a890b11ca12740009258a4ab494412f8f530d5e1a1411981ed242e3c0401f92550efa1b2c4d189a5116622d448588e5093a4966005811ea4ab485c780803f24a2097c7a986af242a08cc0f6925308421a144a789a3139210e436587cd09721c34421925aa4a3485c7809215245a3cdc9148f4f08421a4401f856524a23d4c357823d24aa1f344219259121622cc4a789a308721b2c25c877d0e1a496e3a08f54a4b33cdc11e86af24af07b410b5255847a1abc0f689c924a722cc4858216a4a34854927c1f30d3a082a926c61f0af5492e4e98916a49307b490b8f01242a48b479b810b0f6e0c6c18189251166272492492291e9e1a442b287c8a49348549168f37063607b43db92171e02042c1818927116a2434119825f1ea61abc10b5217a42a07cc02492171eaa1a8c1085247921a275449352179dee1c140249215245a07cc9248f2d0422082492386670d3a1aa4353824905363d3c2708f3f098e485c79b8f211e660c6c69a87ed067e167440d52498526491e3828049242a07cc10886a9246b3d3c26384e11a05139e2ce834089c3139c2f584e0a42b07cc15582a9053e3d5479f8ef71e5a48d490a8f4f0d520b641075245895e138a921c5d1093549068f081ac8e3b1c7491fc0c3247b26c446ac98b11a948ee2e192398c3e15e2909c9171166484a91bc8d312a7273c4a952159dee00ec1558f55098e1a3421082a91e7e0a7c796923501561bb40f7828703e60b6410786670d4e3d64423871d135a26bc45988b9122e254c13a843906c60da42b28f33242a3c0291ac0ab0dda07bc14381f3002a00b402680491e9e3c04210868d098e030c46788d3116622e448b895304ea10e41b183690aca3ccc7ac92338f760c4a916c25b03e648a47a7922d041648be0248f011dee00b400a842103e6199c340869d0d461a9c7a98f551eb2131c2b28439129e254c45988b91216266c469922f1e5a48c60558293018548be15c82b705663d5c77e8f210dd61ab402b81ed0cc208743db831706223cca916c25b245707cc104522983e60134354820ca44f26bc912c9cf1205488e347803d040d488638080b70509487e3dd8377062548761bb8f3ea4371a9c90cc7bb06260054108521786ee48560878312a427233c06152119172267c330520f8e36245c4e989aca41b0dc4186830f002a199c10847458c26170432647418e8219943a2520b83de015c10c520593ce23ca5dfcbbf240a14642858bd2977f48145e2850f177d48268b083f722f1481e0fc818703160c4a902cbc9179a144c5de520380aa1abc10c5201816e180a322c62f0c8e191444585fd09fd47fe31785c90a8619328fec0d923a147ee317855b0b8216c28fcc62f0b9622a432751f78c5e148c2558500a3a306140e1448b8c62474223fc48b08fe16c28fac6fb0ef547ce1c791f1907e20f433f51efa37a072c8f6c18f00551276357821a892f12742cc8496a3d710942b986a508a547a60f991e78d52084237dc6fb0df2180a8f2c4b10c061be428351e38ba205da8f0c187031200aa8efc5d102f147764c791db93b625da8ecc18f0171475e4ed898ea3ab12cc283458b8b22162c43d51d38c62116c25585210a010eae41a827907560e328e8c45b0a09473e41d888ea39b18bc29a86150c95472e41a8872a39312ac26e51c78c661fd441d8893059e0e328e2c83b0f7a0c4a8e1c625076606ba8e0c8f313ce23b28dfc3590ba605e24b8c87b02f723ec4cb89ee82e305ec2ce817086fb0df405a8284871325444ea8970870f0e243008386a37b05040c681caa3771c8c399867ea3731c9439a867ea36f06440e251b5839a46b28d9c3bf235546c63c1878122c546be31385b50c0e18fa8d6c185038946ae09b81b6a35316f431d51a7809208428d2c1ef06ce09c28d1c10f062146860f582029f333e6401c80331de93e667cc802f1e25) (q (ReplayFast.packedGroup 6 0x22e4948926c92af262c4ab529184123c541458295241949b61048f1503d6030c94888d2917302ac0548f2d056e3bf21ced23306c60e7414382ad05460e347968ef724da082478a80391236273c4818939117149ee91688fea4f323fc4e9891724db082478a81eb0586497c1384939841249b478a48eb83d6081a37ec1f90cce0c42238c2071206273c49c83a2873b0c2c0fc83110cce19d4238873e861748cc1048f1506164a8c79f837725550c2e1048f15021e3c0401e92330616044c0848029002a0d8c0fc81eb1cca39a495c8f3f0dfa3d541ce8f590d3e23ac4218835074624e44e7890311ce081c08f86950ac649ea475c2091e2a00f40f587dd1016158c7a9811f0d1223ac103898b120d0e761048f15007a07ac3498207120624144e789bb127223a408f811d073a158c2b29279029a0fd47a786f306c21a84228867f0b9e09a495dc45d09351bf6087820925723cfc780923306c63c540f592231206273c49c86fd1eb2211c1d152b984123c540878f01007a48cc1b19289256b0ddc79692af84123c540f5820711fe274c48b827104de1bbc956c0ad1eae0b1477e52799cca39a42b185651e9e1a8493c527384a208c24d9c6ed015626cc19b5233a46610647ad5233a55e0cac7908317255a07e41048f1503d64ad49198f590d2649cc958d281040d49ce1048f1503d623fc4e9890b24e64ac295ad2af06563c84197832d062e4ab400a80290212043c78092b50dfa3d6295bd289040d4ad61048f15007a07ac349820711fe24144e989bb121623a408f85630aca3d3c959869b25614ace1048f1503d63994734845108fe4ac67a986af0472085a957d2ad03f2082478a81eb061e0c34333867b0f760054084810f1eb23c04349803d040e240448289d513762694474811f023a158c2b2814d1e9e0d84228823304d209442348f531e421abc36752ad84123c540fc92a525573cb4954c28b1ded4a9e1e48c76a54b0a1c1048f151cca39a491092a31e7e10341da86251dee0a647aa86f710ba0df430152a384123c54950c2951ded4a7e15b8f571dfa1ac494ec05704394a6e1b3827104de196c004821c8e331dfc38c529988be00aa94bc0ab01854a562108565086d4a4e48d9291939e240c103528f902616c2946c91b139e240c100528b87760ee463951a58dde4692944c2091e2a1a4c7ac82091e2a1a24943c80b1ea54a161048f1503d607fc941c2091e2a4a0601c8ef6a4ff02a405d527d922e242c138826f0cb6002410c527b9e9e49e692a8452917349cc7a943378156082478a8f4903d60cdc139826f0dda0d9c7aa82ad1e7d0cde47f82091e2a00e40f5891b117224a419b8f21040e07fc3498689046a3d649388f52a4e7203c7ad526f8b8616c219bc8ff04123c5401c8f4924de3d4c93983371e6549de34c86e6a4eb11fc37347218f221b9a19bc6b903ea082478a81eb1cca39a410381ff0d021a3c349869504663d547ac8f4f0f76109433f87210dce1fec23f833700ca08c2939d26f1ea623fc1048f15007207ac1b582070cb21a4c1808f59063249c64058f36a4df23fc1048f15007249b60f58689040d49ae0338230903f012c8f54817902e166c40f49a7939e269a934c6f10e79064e0ca81930055499e1e78386a4cb02ac376827291a3275446852638c4221ba930c91b242a482a92fc6ef1ead22c6458800ea4bb1a8c39e525b83da0c7410b82150d62015c7ab82cf1df910e621086910aca10e28d3c1f3234d495626d84d30c0524964e9892491e3055c461c8c311e121d62fe84e28e331bac3568718841f07cc10747198e3219844d689d31335083e34e820e90db21b42f68874a4a71a8c928c1f3041d49362128452939b019c2d849559376273245dc955117627343e452498d4e082e0f9820a9167245c45988cf0175484e9098272a43707cc90d522f821e48ca4d9c8b3122e09ca45fc8bf136548b64e9890aa41f02ac263920f04e9487e0f9804d0d52083a90ecf53100a3d6a90cc9ad0e35485e25c80c2a42b22e4487520da43a3cb2733c6ed04e1398e39d89cb8de61bd430148b58346180a108c1f30d4e1eec108801506211bf64038f5a873f243418fc9d51231082618f8249242a48a47a781f3041648bc104432185663cb218fd2171e0248549168f3703e63c840f6831f1eb21a9c1908f49063a0e7c79f820b042208cc12f8013002a01347a98ef70d5e1bf410b890d116a246449389371e5a272c90f8f329397042c17f4937815609dc37486ef0dda3d5c7aa87950f6b219c39e46fd9e9e3bdc1b192331e660dac79682850dee1bf41728f5509c23d5c263877f1af10e7e1908f49063e3d64353921503e60e7c1b1836524323cca1cfd2151e420c847a487b51e5a48b479b83f7063a0c7c7ac86a703da3bdc15c82b71eae3bf43588057043a242c4598937073a0e7c14d88431eaa23967ad86f70f4a1cf2460c18b07151ed690a922d1e6e0c847a483f71e4207b41b38ef701560a3c1ce826f249624da190c31f1eb20c843da47cd83e608423dacf550d4e48540f98211009a3bdc7a784e1098e340c149925086430c7c7ac86a71e4207b490b8f01242a48b479b81f306423cfc433840504160ed4119825f06c60dc47a98f330d5e042c18d82ff124e22d4486821686430c8415a8f2d051e3bda238c7a51eb50c86790831f1eb2) (ReplayFast.packedGroup 6 0x3cb479082b706464a7477e430b8f461a7c94180071e92080479982091e2a07ac15688670e7a1bdc796836b1dee0a2c949893683fb08740048276800f082478a82b51e5a4aa400389cf12360e72003c30b04023ccc1048f151206267c0fe82bb05863c847ab823504721bbc3588f371ea60e140f587b7000e081a0fec92904023ccc1048f1503d6196434786931eaa3d640fe8f0102160c141b183691e7e219c1568405076907f61048f150d263d6434a8f4f061607f432b81eb009647ac25c8ef70156484a185c32104123c5415a8f2d06163d54146833286170cdc79f82b51e5a082478a81eb06160d8c16082c31dfa3d5c05686ef0d62498413b4337856a3cb41048f1505120cca185c30b06670ad4796820924b63c52185c2b51e5a080479982091e2a07ac14382c10586101477e8f570dde1ac4905890b121a274c4ea88ff133a0c2c7ac86930f6e0814003c0070cc10cbe153830b90ce0ed2100c2091e2a3bdc01c830b040207ac197836307024a44796927903fd0cbe199832f1e590cce15a8200865f0804185832f1e7e4a8c229432f84123c5477b830b04020cdc0fc8e651cd20cbc087830d06260ccc3de81a303363c8430192211e5a0a2c92d432f84123c5477b81eb1e023d6c66a8f550532488c47f89d31216245c1974d15816a180a66ac3370705114e1048f1505760b0491a8f20873b0b0c92f82091e2a07ac1609232861708041858f3704123c5411a832185763c82100c201073a0c821bcc2b3234a3cb2190c321066e114c1bc830b1e6e33fc67d834719a50de622982011e920cdc1858f3704123c547348cff19a60fdc1a682351e7e2fec790837b06f204fc3f682bd03960afc63588930786343a229c20106c6082478a81eb0466114c7968cd51e42483493e4cd58466114c796820106c6082478a81eb04aa3d4c34482bf1eae1bbc9468270865f082478a81eb065e4994796420184020c86783841b1eb508061008f3f25460c2c79b8f4907ee0cdc68a83671e5a0c841198453a50a23fc4e9890b065d0c861858f37066e4a8c1fb82091e2a335468a823506ce0c847904201866e08047aa8f5b0707104c43283b4840308041048f150d1e0c2c79b81eb046a3c8415e8efd07060acc79686ed015a09cc48d89cf12064ac21c1c2091e2a0a3419042018706082478a868f1e920c2c79b81eb040223fc4e9890b122e0cbc79686ed08a60c7479082bd246724e477e445384123c540f58273001202b410a8efd057a3c82197c30b065e3cda1c1c2091e2a1a3c1858f3703d60a34796832f1216274c47f928104090cde229828706163cdc1048f1503d60cdc1c18f2ca45f07e49174337850e0c2c79b82091e2a0cdc9198f20866f082478a8f3f050e07ac15e82bb1dfa3d24056836704de245c4e983371ded26ce377893888a74a2479084531e5a0aec4d9528988a63cb4143830b1e6e082478a9233846a48cc92dc2c1246b3bf402b81eb246a086432a865b040249b449c523583d6242c48689d313aa23fc48c82010cae24e2919c2091e2a08d414381eb1e920c744d98f3f246a48364e988ff250926ce14382091e2a07ac1568f5513663bda030c0610b6119162cc859b0c8924ee4dd893a927302b413947438fda11c62e786e51035114e143830b1e6e082478a81eb07070a8c7aa8ef70d1e00e410388ff13a6242c197c2091e2a0acc15a8f211e9208d492d432d8c3e06aa185c47106160cac79083291e9248cc18b832d073a0cbc79682091e2a07ac1c188ff13a6242c15c929e8707082478a8f01007a114a197c2091e2a3c0401e8f3f03d60a2491a89d311fe4ada196c4711e7e0c2c1958f2106523d2418b82091e2a07ac196832f050e0a8c7968ef7246a274c19b432f865a11c479f923304123c547328e69065e3d3c1c18f2d051239a4732923308e20cb41978f4f07063cb4185832b1e420ca47a48f3f062e082478a81eb246a274c47f928308a7483449c86931ea60e164058f588707012c350842507060e1437b92550e86114c8f5873f0c3a1e94437432f88e23cfc185832b1e420ca47a4831704123c540f5869500820cbc7968289241a23fc4e992359216245c94d520d841223ac78a51a584123c5414481eb23490cbe185832b1e4248cc18b839d04123c54020869503d60ae415b8f571dfa1ac402b821d1216274c47f8206865b11c479f830b06563c841948f4924660c1c197832d062e07e41048f1503d63d5414b920d11fe274c485891725363bdc7968385255e48d418b8425256a09fc94452b59e7e082478a8f55052e15cc2b88f59256721cc4238d0ca55f082478a81eb06160c5c2388f3f1eaa0a5c90688ff13a6245c1958f2106523d24485929b1e5a09e491952ad8cb60872944c2091e2a07ac025802b00a24acc10e869b0d5e3d4a906c2091e2a4a042388f3f04123c5414b868f11d511c6919836325120ddc79684711dee082478a8039255d11c6919839da5223bda185d23304123c541ce8f5506160a5c146920c8617082478a830b25563d64349923306c63bdc01c8471256a3cfa238c2091e2a3bdc01c839d1eaa0c2c9558f590d2648cc1b181eb108e11c2936d24b11fd0e76919926d03160e728d2d1a5255a09ba955c1f90f760c42936c30b117307e43de8310873b48cc1048f151cca39a41ce84b924aa3d3c77b86950082))) (q (ReplayFast.packedGroup 6 0x33540998999036e23f64a688fca5b71fb496cc3df06794b5e30a853d0c994b5607c8178a5a71804437492d93a224b2968c991259f274447752cd8fd61f9c33f52cb8c324a92964c3fd105a060c4a086bd93ce1af2963c17b1df94b163128835075a21ba19bc337036d46968d283fc93b3276c4ec8850a58720d443752c1928225244f3899711e626540db85d90c7d4afe1e0897992f23c82197c32f13c94af631a92bca36b18d409d83e523694af61f291b6860318d41f28300a57318cc1ee81c50c02223295bc63307ba46b290ed21d11e54ad62de8627030647040db52b1907220dc33f52af8abe20dc3df48fb91f646941ff52ad8c6620ec1f48892a553156c30d8578a54b156c2bc52a38c4606b2950c43b0ae94a7e31185270956137a94ec137122d4a6e4a083fea5271a5c39e5291893e1392947c06b02ad4a360a39272a513045c0aa52878ab615d2942c99713294a0e312886aa503078c32747918c421bc43c88006a4fb043c18651c1a382055293cc133122d49ce0e791ac814b18cc1f887691121028e0518011014949c641d882f076949ae30b886e88a71b6422947218d661a5c39052658b0618fa92fc7d10fb2496e3b787750cfd491e3b4888aa46722643f486330f9e1f544179232a46b209c1cb884ea467222c3adc75b0ec219fa909c62b242548764f3898c8d7b18ac35e43d58c6a0f540a381c4a42718fc4c689e70d7b23cc4f286bc880b174c20247458c561d128fec14523f948360c780d3038547ae8d783fd23af26548d2c99712910de631781df06f13d662e786e11039243e31785cb121d3d5e41191af1dfa3d3e4c68f3793ce2792799c6210e5a21c2790c62b0fca0f0443d4f15931a46ba780c12903513bf631587e5079621ea734c2810cfd39961f08147236d243e0f2890e99ab16f431f499f90f625e64f2897793ce25041fe495b878618b43a2c60b060a1d144ec858113b6263c31f49378fca0f043a2492b824e048c01549298c5e0de2493c45b0935247624e884e9233276c4ec49178c5a0eec0c181b6921f1864456864e88fb11f4485c9771207276c4ad48e593a225e23dac5550b6a15ac8ee91ae8e8b18ac411830510f61afe4ec89db13d11af60db859110f51aae1f3888c87a320ec3f48633113a0f4444643798b960de232cc13b02e9195e359888a893b475c4ec44538fd218cc368867f10721d6c4454405827e05d21cec55b0fb21bec33f43858f9e1f5433f4381932e23ea1bcc6171146193a19bc3fd066723cc197c9e712810c2e09f87f506790c16411884e860304ec8db42ff8c5e1d12101c041040509c62e1861f0aed085e30d843b0aed082603c82079216274c46242058d7e1af42d84201907607f63fa888c822707d435f926a801b19d433c81130625001e34b873e800b001c7a482011e66082478a81eb042e3d6434987b7001a0d8c1b58f2d03ee0adc15982b91dfa3c847ab805706461ac410e890b121a274c4ea88ff124e0c0c0028207040a08d49528f36801b080479982171eb21edc1048f150d26001c7a481eb1cca39a417f8f2d03fa3c840fa82bf057a09c47ab8efd015a09dc48d89cf1252267c1808305062e0c640068f370cc21aac35692731ea6019c0328803251d07f617f8f2d04023ccc10b8f590f6e082478a80071e9207ac1918301125626ec488891d06163bf41628f570dde1ac40fe430b815a015c956827685ff080479982171eb21edc1048f15000e3d240f582b705660ae477e8f211eae0c8c02b86b10602491c10e421784123c5417f82170d12487217fc0071e92080479982091e2a07ac374865b04e23c84191830b1eae0ae416282ff1e5a3bf47aa836b00ae02b434f8795043a24344ea891904de469414387b51e7d0c2e1008f33000e3d2437486ef0dd63cb47aa82a30d3e0c2c1b183651e7e219c39e82e9065d0c2e1048f1503d609c4790865b04023ccc0038f4906461bbc79682b71dfa015c10e890d13aa249c32f830084e30acc15f925f1e59085e0038f4904023ccc10b827106460c647908f37057e3d5c356928684e3001c7a482011e66082478a81eb04e23d5c15c82bf058a3cb47908efd06d61abc02b80ad1ea609dc48d89cf121e085411a927084e319740038f4904023ccc1048f1503d61ac479082b3057a3cb477e836b015a09dc48d89cf12520c0210bc2171eaa0bfc1388f5685ff001c7a482011e66082478a81eb05720afc1628f2d1e423bf4185832300ae246c90a821c84e3085c7aa80071e92080479982091e2a09c44ea89011232249c1858f2d1eb60bfc1b183651e7e218420982a107690bfe1048f1505fe0a6477b42ff84023ccc0038f4905663c8419182091e2a07ac17f8005040d0c2e0f5836b051a399a138cf5b04e220147a94271934a085c7aa877f04123c5440386cb04863cda10bc0071e92080479982091e2a07ac941869f06163d4c1388f3f055a219c4728f2d06d6085c79082bd1dfa02b413b891b139e240c7ad83330486201c79b433384123c54190c1eb0409085e0038f4904023ccc1858f532506082478a81eb064608e4190821684e3001c7a482011e66082478a81eb04e20a2479682b705663bf47908057064608e424e8321a4f60812185d28304123c541858f3f254209c61008f3304123c540038f4906ca07ac10388ff13a6242c48b827106f2) (q (ReplayFast.packedGroup 6 0x18ac43e48798c5621e2440c62b110113de31484f689e318a427844f58c5213d20ffc1eb03fd26064cb8980916f265c45b400f939e003a473c9cf11cd23264e788c8930727544c1495193aa2542480c9d51201259e4e289668b2727442c9496193b625824b2c9db12c9248e4ed892292ff279c4bf493393ce24ca49fc93f1379262649f89aa92b324fc4ac48df9316237a465c98b119524c64dd893091d326ec474466193a61982458c9d31161261e4e989b491b3274c46c4661933619824c2c9a10cc1260e4ce86608bcf261c2f349819312179a4bfc9830bcd25864c285e68b2725fc2c948b79302164a254c9610951003e45b800ea62720b40c19312a74f1abc10dc1ed043518ee313863aa74b04dc0dbc62d036d18f6313863ca543170c30d92a0a74706140e6813b038921fe315887ea36718b48d9531f8c3a4c7a32bc6330cad4b5e31792d6a68f174c9a352b783a24ada202c359080949f60fc927c84e3156c1384439807e10e24d9c1ef13651d0e1ab8742a3fb18d48fe51d18c6a47428e7c633239d475631891d4a38b07e48e2444b884a112a228c42508a11efe2af87be86fb07dc1be41158ac20452106c1f3041908c60fa82308ca318bc328464f8c5e193a326c62f0c99192e317864a8af7156c2bd45778ab615da25bc429096d1136212844c889f109422745018c621402329c62f0ca5119e2138466850b07dc14245038c62140a27fc63109fd141631885048a0f18c428348938c66224a445c6331115223e319888e862707e4189431583f20c52188c1f906210c360fc830c861f07e418751a383f2468a8dfc13f237d072631a81c8a35b18d48d641c38c6a070a0e2c6350389071e31a81c6911b18cc44648918c6622429b5c5c926d54c461f0931087ab07441ea531d905e4c72910c1f7244147362e491cca37b18d48de53a1805624ac09c8172a5e3186431781e325e14e7e3618816a5bf206440b93210fce4b7a9cec117034d4e6e0a383eb039718d40e553998b8a1f5c40c52738c6a051c1f59272a72f18d4939539588ba16c29c9c42d08f14e4631181a6a71f146c3869196a71b1284264538b803a04ba8d4c5bd0c4e055c96891a8a71316f49c291aea6474d6c991844ea70f12ac271538591e2266295ac13325694e0e2e788a127031b8440a537f81be06441f28635039e071a946c63307de4a329bec10101454c7e2ad87db263d195e3f98656a6f71f6c3e9875aa6f3187c09681a6a6ef1c7c97e53758c62116c2d8537390ee208c457884f0dc21f0440d5371847e4252355c6330fd21aaa49ac93511e9483631a920ca6df12142d8536d828e0cf29b5c62f0c2a14d4326497d92fa278229dc62f0a75240e4818964a6d31a7437353678fd222649b2c6330d5720ec355490b921611da06cc0d301b200aa31fc6270c7d4d8e3168133036d4d862889344a6bf4b3c0ab535d865e10029adc833106219fa9acc5ef0c0221ca4aec9d112b905469688150a6af19fc1c287e710294d463949350a6ab16fc0ab48ef91de27444a283fca6a716044cf532f8c2e4cba5b8c07316e14d4638f867ea69f225c4179246a65320bc1f8932893cb279c31589e510f5491e3199246a69b228441786330fd2491a9a5c82d0c560f1c3f2887aa427484c9a4c5830b0225c29a3c7ed06b22072948c78709e21c1494841fd8c6a0fbc0fe45698aaa15a22bac5752542110439f530b8c5a4c2a9a2c45708f54d0e0f391fea683045c2bcc5c50af11e463c8886ca67f0d1c200533d8fae341a99dc81d0d6e16c299cc7e910314cde2168476840318cc44a8200917b003c4c588bca66720d49994cd58c5a335299ac13302a94cce1f39328a35718b41e591aaa66318cc100497d932e25f24b4c34d17f505664f3896882a305642c18150a65f229c4a652af902a4abc22953298c664ca22bcc55b0af14a862ad92a0842f156c10b532d9332252c201532b887a1382994c8970ed2223a4e1c9c513854c9e2ce85af10314c9631093238e5a21aa990c7eb0da2205298fc4410ae94c7631988950fd222322bcc7d70af14c6e4a08400a633228479953178c4221c219bc62d066d0cce1dd813307fa0ccc48b53159232250a989c3c912e318ac4b8499f8c56267a988c635028e06440e552f38956180a19dc6270c16208c9794339867216bc19d497192e206da987c129027e171c0ba4e658c6a3992986c39707f908061f18200a61706dc1998400a6130cbc1ff5307812a477a982d1e1034d4c0e044807d005548ee2ad923a926b276c49a53018aaa10b42b34f018c3e3c0297fc76f25fb1fbc3f9867ea5f71bc434f873e91e70efc479929ca473475c20051a58ab648e24bbc5e51df9253631785410b92192a479c8f3072e25da4a5c94d129526564ca839723494be64f6896f938a25ba97bc6230e5a4bd629f84e2a58f18b41e592c6a5e721ec7a7863ea5e3151c32851b78c6a0fa48db52e98c5e074c9744e69a3e239a21eac18507a918ee2dd851d0c754bbe2af86029cd30f7c1c5838d061239a2976c6b90dcd4bae021807d23c206aa974c14707d646b2973c0e500554b96418886ea5c71fb440c52e190463bf229dc6150a76192a96fc6d925be19fa961c3a725854b7e38f883310d54b1e41192c7235515e630e8578a5bb038c8e95265928225244f3899711e6265493281b699ab) (ReplayFast.packedGroup 6 0x47049b1550d80964932440c4571101123e2eb863e8903123c24085b0aa171adc35a85b085ab0b5428055098c0e15aa23ec51908f90b5616a84feaa0f1ddc28144cd92ca1332a71c69929c554163f289e593ca18f2a81c13502a95406087812ea9ff10b42b4497d92fa0c12a7ed2850c7953ee3dd91a2a9f302b413754f78a5e19424cdc619133553d613c838ca9e709e41c754f188e641ea221c3bf026e26ec1fe4271888604b413849e593ca263290ed21d299153be310872d09b92dc65b88cd2a9db173c3708492a9d7246447a54e986121f72a73c013013953961a992e292cf16dc4b35211816200aa254d2110951538e34b886ca9c303c428354df89fa154292ec6f724b953763d3864aa9b746bca6cd4011319535e2928502a9ab468c0d654d3808e4932a68c4290c05533e3b48890a39f1da48e754cd8856137a455c8ab1eb1532e08b81aca993181c31e54c78ece13faa62d21d235d530e0c581aca9830f6c98e54bf8bda18040d654bd8d664ac2a5dc5af039552e64468891267224be40e8839106e1acc34c867e925b24bc4968381296f27ac4bb54b583060f2441692128dbf1b5c36f867ea673227499c54b3930a255c21a54b1802652be3119240a95b1b9440e54a785020e32a1ad4a719fd34a64a984349813060ca1a4c079812301c2de8d28981316e42da8c08a9571c3468154a992b22422a53c1e116d952963718816a9471dcc3b6867ea9431a84227549f88ce16c29dfc137277d5276413897ea93704dc97094998fca164c4f551f788c603bc8fb54978d4a112aa4ac89b2671524e25784e4a9234a1431f548f827a027aa46c72d0e52113aa45c83b1125522609f8178a90f116c27f5485a3764d6c4355483827a05caa40c1db012a05c29bbc72926ed51fe250897ea8fb1f9c3df547b8b5e05d2a3cc5ff09c551de3528450a8eb115c9d554738ba61b8c1af881ca8e3181c2da8517085a4f5aa37c0dd005551b6025845092f725ec2b5546b8c464a7c255946988a21a8427152df91424b7aa33c1cb28cb0394075802aa39314948e452198cc24862a31c3e31125518644c87e9103908861108068a8bf0d7c0498170a8bb04ec90691fd1255516e44a882f28b31fa444553b98c4a4ee2a2bc3090f7d51562cc85ad02ed514e3f293d28dbb1b7433f54518d524932a27d07d207608e4817544d92de264aa25c13b02f1512628693aaa88f0f140c193a4a74304f49d054459e6e0564411874f10f2163427b5443876e1d1c44954418eea1dbc1c2543f8de21cfaa1ec9a3130e1d52a1dc5ab0a0d4ffe417889727fd50e62fe8872a86f25bc4f6887e88fb10b4306847d0ad150d61e49362a867476c9ce8568916f18ac09a87e5116e27bc43c543189e24be443c40ed81da4742a17c619035514ae29593f6a85b150430c85c90c9950ae0c281c5828e0fac0e25429828e4742a13c95d08f1509626685e11095508e2fe84e4a843089c3fb86c0a83f170c3ec8441250d507606381caa8371b9436e844ea823062c1d6883528214efe0c193bea8330fc4a0bc83b111950564f581350b254f660c5883b27b1504e9ad8602a82321c443786030d3e1bd439f540f8d861262a06c04709c1502e256867ea8130fac9d854078bc221e2a02c5e510f5500e13f838ca803481479b897792ee46aa9ffc7f507da22324f3c5c113cd12c633f84b10eba13fa9fec19103954fee021809ca7cb1de42814efd87964f9477e53f9885613829fbc45b0a014fd6990935b10dd4fce25784dea7e3115c27953ef8d96260c4d253ed808e11329f5c69f10354fa634f873ca7cf12b430146538b9622a432949d5829227529f2c9ef070206ea9f1c5cb1152192a9f0c5cb1146192a9efc0e30a054f768ee856690bb217430153db9e9e18fa4bdd1db131e18fa4b3c42d0ad213244b3897aa7b3222c27c8602a7af15a48ed898f0c79242e306842d121615a2481c47712061322982c61926094f560a0802aa7a7208c43d53d187e24c729e7c5bd06054ea62e786e5275212629e6c42d20f122062c989eb11014f2e361881aa7931a9422753c7895613fa9e2c0c708ae13da9e1c5cb2783186432653bf905a0f144b853bd894213ca9ddc68923414ee60c583ad03514ede31e91dd0ad54ed60a08114917b22f44c253b38d36113a9d8c21f06814ebe3868786a3d301348f453ada40a263418153ab894213c29d4c5ab10354dce025844ea5d7037c98852c189561402948c21f06714a062688602a4cb1d3c27852238dca125a907c8d50189480e3f6881aa3df010c0238576a3cb05248e3c05f0b61399e223928693cf184c32549db8f821c1442549d5828600aa4e9c50f0e1a1324278815912c527464219372939f18a4948439d8fa20e722bac55b0ae927160ed92ea937b1a3490749bb8c4e4b024dac62724c926ae31a91ee88a7226422947b58c0e1ed24d0c63123c926761ef91c684071a54101499b8c5e4a0249cc1ed12710e0e1568382932f08fc901498b83de399a321c1eb244506e631681b8842b07b410a43038c4e190a0f8c1f1060508660f68218843b07b410e427383de09ca137c1ef04dd09d60f7827484ef07bc13b4435884210d221bc421086d10ce210843289e718a4279456b8aaa15aa2b3c5550acd1906313864090f718ac43d41bd8c5a06f20dac62d036906ee31681ba90fb)))) (q (q (ReplayFast.packedGroup 6 0x42a4852565b8792596643d96578b2206dab2ac1fb1f6e0a5c7cf5653906a21c2b21c7f52c85594631284290aba53be0c588350c052bfe21295af15512bbe28494ed29de2bfc286851715dd2bfe57f851115d953be212842929dd565e2e39596ac9f20bc31984290aba18940c28602ac9b109421380950ba21252a63c533298d592e21284290c421cb427254c78852109ca6354ed884a109ca7656498b8a15de30f8576ac8f17142bb56458ba6157421387ed2c8704fc2d8521da43a06dab20c2a30e7d58fe5858afd085a2c5ab1ec0d709661402b1dc89928b156c6ad8873b0de6222ab1cc6130aed58de10f83df068158d62b98450925f1f5c96246dd8daa1b72429c5cb11361fa4a4a8891125e2232426c84d0bae214ab19c70f0f15571e30c95c6ac633d3c9a5562f8bae179466a561f91fa27c443e47658eca1d7c33f4e8b843e0cfa73bce772c3e3b6a742ce851d1558b60fc81f7071d0c9e3f28326932f1c0c33f41ed83da265a110c5a50b520882b15ce611d3a08dc7555629a4f60c82b13d5530d9558964dd84009d1f07dc142867700553a167428e8eac47585c1905621a65a46ba762cec5051639da165c2cb071d582614a80392c11587e14a8ea4ac3b49ec10a561b83064d8aafdc69d04ca0114106425984b257ea64bc3bd192d586648388cb00e9585e4658906ac2b0b8c66956138cda1cfab08c5a70c6618bc2cb88af0f56206ab07c26b0f5a0beaaf4c6330c5e1e94457427d8f460bea116c27d04f608b4af48230ac1b128441195a4ac1700e40549609abd623aab03c5a50b5208a406d8068845b19c4116802aac0b2d5c5d6c3bb1759580eaf08cb0ac030f246ce55ff92361ac402b9215043957f63db810b03e157ee35c805d046157e63768272927b235449e55f78dd61c6aafac043013d57ce0298074a77f1f949df55f188d21522af7d27b2bb13a161fb8e84abdb182ca5a4c8987860f041de8c88abd7546c05d55e9804219faaf3c27b0171579630394b499e70f2467943c787960f1c64955e380aa5742af0c3c51b99577e02a821aabbb11d436655db8dde09caaecc0572ba1575e28689e4abab015c10a4cf1878633c2ae9c0570431574635882188e4f1c9c33f54c98b6a5322ae7c2192b9b1b34ae5c9891229572602c80f2a4db49b413955c78b9a193a193c137079624b419355c58ba62072ae1c03b086a48dc05e55c180664682913c68f2b7e489c38d55558d5a1a24aaa95bf80724682adec48924b156ee4ac88ccab670f64ad955b98b9a079c96b55b788ae144427955b5875a55aaad9c1d72a6938fe07893109c6338c471485111c7d0cd608883350621388e28d8e229c4f143c2898e269c47145428e8e229c63143428b8e30ab631bc439d55af8b8a18743eb92868ec71d8c23084fea8271884a0955ad891a1a6c0238450ab571a5c34f8814ab5316ec288863caadb16ecab655a78b760c0a38cc6830e31569628a874f2b4621e42c0858d0c7a513427855a393da27bc4b7928509e215fc31e54378e9e49943f294368257171c044812b02e55686094959f8c3e069aacec5bb0a3a2792acdc0470d3612342275599854a55f2acbc1290aed56564e18992ab271874310924cab231a84352886cab1f563c8568fbb052a446aac7d58d051e0a247d1558dab06431a854d0a9217a0a2c7e250a9851e0a247cd50a5a2263ecc14a90a4a1433e3414a90349f6f3edc8508faf051a3e52850c29321413ede7e490c10516445a7cfcf9f051e0a548544f9f9f6e0a247cf558b85264572ac4d5892b1644741478fd0ab170a4414d8fb0ab13453488782931f81561e0b3809aa76f16d49db521d8b6a4872ac2c5230c95560e7e7828b223556067bc82891ee9428614c90a086d70dac828557f84ba48aaabec6a3041555ee304863caaf3182428d863caaef01242bd5575809201342bb55738c3e4a1aa6cd4d90c7d55c630586091af552aeab8870f295555c66bd956f8e223432266c4cd131d55b6305863caad7062c0d555698bc213c2aadc9ed12de4992aa4d1b910e14b9eaa4955b235a06140e3812d028a4b9aab3c5ed0bde0e32ab2c551042e153aab1c5ad028a1404ab0c4b30055085e2e18216aabf1bd425b41af8c3e04b40d751ed830a06aa06cd54901b10cb68f0832c81b30364aa481c9038e05148f6555da5fa2242aadc61f030a069a0d2c1a50bde06baaacc827109d4bfe44692ff111d555e2de863eaaab1b34aa9c9891211554641689e4aa9f06440e3554d8b3a16b424c54c5a98a4e92aa5c46301ba1402a54c7e5067524d649a836e92f7181c4bd53b5a95210d20c6c18d276955260a091acaa3f0784a8f55478c421ce443855458d9a550e03c9541919626a227ec4fd0a9d54fe25084f4aa7b1cbc438553b906a0e2aa9cc5fd111d54de09a813318e54f560a293d4a4cb1464250845724c954d606f81c6aa5f1854a9752b98b36167495c553387ba2232a98d2e11b1d54be29e8650aa5b1c344138850aa5703c40e3552980d61252a93c42d20f5549633a873eaa470f6c4485521830e06a2a8fc18b074a06a24c0c98113c1547614282cf1072224aa8dd22511a5546638a8850aa1f5464a878d40aa33545c6a983c5190d545e1e383cb18e9543ea878d2ea71700449c555158092544e35387ccaa23004c011812eaa1f0f2463951c18266) (q (ReplayFast.packedGroup 6 0x1094bb8553d876654f2bbbc3a903495ace22d852d2d655a8619796a0aeeb0f7ca7a577383160eb40d65771a3c254b2a8cc6110736546291ac61124695dbe90a88d2aedb0eb48e5576b8b9214a43255769907648041c684b78e0212dabb3c529290d5d9630c81e32625473e1f391cea59717049655299884e4a62b7dc39b2df550964b2891928495d8e46888c6aec32514200575f8fea0fb444954cf8fea0fb4a6747098e1222f2a7bc89f299d191644f87670a5e53dc322864a8eb71d6c44f888aaebb258447a575b88561f04b3a575980965282babc7f507da2242baac3991a855d4e41188271b995d4644f92f0866f04dc19b574f89425ac2b7ac6112de936f61e183bf1b795d360f68055041107fea8d81feae9718441cd871507fa0cdc4ecc9430bca27629bbc82f112e4ddc9a757498bfe06b2ba3c4650d815d16296848aaa7b20bc44b953c92ff06243014585894205644bf8585275537d6ba28dc7078637d2ba2c3bb0792386ab93c9d52e4d5c8e3319722acd719ec33b84292cd55d0e21484b312555d060c485fb027e5af4b6791e512555cfe2168dd2ae7b04fc1a0573b85461d029d8d3b10246087c1a083390fe20c4a9d8c13f28f64ec2b9ccf3710fd51460269450986710b461945e78b26179ab9bc04924a124b634f9640897b12f42b34325925a0f2c192573580925c2ab99c10f06255cc63fb87f123715cbe33586790e7d5cb60c48284ae57170496593c92c715ca624491ef089d5c9e22f926eaa4b199ca9244cf8dee0a121d7c3b1075e1d02265c4cb0baa133ab84d7091a99223e44789dea767121c9d95725831620ec1c657238cda1ceab90c05901355c7e82e900f029e3c22b8ec2ab0e81050e19c834102860c4ab8dc22906815c663bc854eae2f1fd44484c29a88e30a22cbc5970c055c5634f86a10af55c4e33386750e755276316949cae23117c24d570f81c65582b86c50d2af55c2e35187cca8df035ca37570987923652b83c6a724a15bde30f923b2ded52de47b94b6ae0b118c28357038c3e180ab80c0ef00551fbe3f794ceadeb209cb7a44e78b36139ab7fc3db299d5bd61cc9518a6ef4ddc4384acf822e5bd2566cacd159e00aab7ec6a12a1958f622d963ca7bb145c21693dd0c795be6281850708b6154a37dc6030df65be2900c633107648041c656fb8e2a2132b7cc779096d5bde92c857aadeb362ca388d6cade7145c5e256a58b8e5a92b78c08109355bbe43985758b8615d2b76d62f10f55bae99a96e9a5a2555ab73c59b0b3a58da989c18b075206aa6d2c133262532461df83bb1b4932266448c9119455b961cb8332adc70fec98a884cadc3260c4db54f38766062c41a94f2adbf0e5419956dd83060eec9855145a28a4172b6ad6d520d15b6e092812d00555b660c583df07555b5e386884cadab45b4324915ca28b451c3249144ada70f9c41d94f583160ea4a7a56d1831206aab67c4270aba16c2b66c55b2a215b2e388878aad930afc15d8892ad8f565c2e393c92d494e862ce93a081b7036c11496b6ad8b0ad41598340822b04e408a547b8b3651eab61c13d00d15b062f68601034d5afe6b6874f1acd5af60fc81f5067d5aee2d0855f06260cfab5cc6250c0221640d556b788be01a2b5ac3c3077a31d2648c3bb19215ace24d849522731a6c9265129a25244e41b4916097a3146c2878bd0ad6315543068960ad5f1d3c43f92f92a7d52760c1949c8257565cb52812b27915ab609f809306aa05e2b55c3ed0fea04fc1aa93b0949303a48ea4a47948e292401556a987760efc5c74a5b94b6297401556a7827a02140b956a582524692b51c3e52a9d4fde29693f6ad430e541fd569f8b9214a4326569d8a6219342cc859d0a0217fc0e154ff8c1a53fa648c3b9077a3242913c299244d54b60ed95a0aa3b1844a9640b18162547223ec5b708f951760e7945c9dfb04dc77e490b8b6e242ab20c6f72c81583e081960e878f0f041e34e319c4638c2713c5151c4d561e0219586a76f181c9db52f58c464bd2b47c6332d1d58d63529634ad37208c79055858c2a5612adac6252b6955fe022957ea7e7188c9f954958b965252101c1eb04054f5e2da860727ad47fe30c91feac731704b1c55c783be571a9f0c61727c14c7e2e1931ea3fb073c8fe55698e9e55a443e569990460f0c90955618a0a140c2319560ad2f06140e681a8ad2b18ec28e8993111f270c3c747ef8fe61fbc958875b111d49be2ad926ead27144422b84f0ad2348143168827122e060c2c4897ea3ff078c8ff4659839a19624e9c4a10c22274ab47c55d084e174c3f485b0ad1b20b4ad2568b872e54b2b44c625076606aaa9ac1cf030a54d2ad9c1852b652bfe2b18afead0f16f42dc8b10ad0b188c0d54a8194fe2a04583871116455a0e0cd8fb6ad03024c37356798cee19a4b3c873d2cff109421486230a7e137aa7ed4fd13c159f64378601035559ee31281aaaae71714ab94a7facf61c3438a8a7eacf72c143878a7aacf3188cb33567789425692acbc61f2b2d59d62e08613250d59ce21484270a62038c2804a7d94fa2a143a78a7eace31854327566f8a725932b36c53d09bd59ae4208602a6730d742e99338acd320b44118ae2accf109421484e4accb18c4b2856638a72137ab30c25d0419597e2d48602acbb109421385d1093142a6aa691dea14b) (ReplayFast.packedGroup 6 0x264c94f91db13863564a8485150e9e1f0443987050f15276e311855b0fae56bcb6d887324aa03fcb0349d18b7a04cc1e587e529b258bc2ec89708b53018c31b81b103d216a4452892f183616d48d791dd26f516a603181b10c6e07a441a83ad0316188c1e7838d114a24bc96188710f8227441a987ed2d8a168c2d4860309a2276c3038b8493b716f4aab898f23b65d245c249d1906a0eb40c5838b0f76468cbb947c58fca25c2031c06303c2304c0f08d630b7a358430594d91a621fb4aab8991259e263c48c91db0266208c311863705d622bc6af87c5022e5bac0a9834513a2356ca8487c11032173c96080731aa927463f685c510320b743e0985319fd1f160c5977f035a33fc1c9870f10a114867ac85cf13a112963f686e32dce206a1e6c5c5255101be2de96ea80c7062c3118637036207a41d298512f4a2cb45c58b8d171204cc2de860b2f32263c4c891db259e0b845ac81ad022e054c039806f16fe142428a8b830956018ca668b8480df28245038a03074a0f34bed818b00d601cc5bf85cf00de12945c1406f8b7a5e644c789191046182c31184b92b4a01bc24f8b8508764a844ed84e4894b605c22d85210eee125421e8e6881934fa4272407180e2046c0a9406f9046182c4c892cf131a3cdc4c785bd026651143a795a50192032c43c84a50fc61f84037815302360464c2293b680df182c8ed85bd00e601bc9db87c5130a22f44ab8119086a15a29dbc60b1232476c2de93b7304e212c08c868d1179614e387884a930b1f0c3e28984b0a306c431b82e903d1613e35284dcaf4b2cb45c58b8d2f4a2de2c26c3030c8216f43058c208ebb20fc3ae93c6b0971b6440b5849826606eac23c5bd2f315e9630585bd29b14f1e31884ab0a4a5e949e358458f8a22f2c21c6071ae961060648753117958f6296963cb07f1744aa68176b07b0d1419e583b8e8e58cac1cc515179d60de25780b8b06b1ce415857558a2a1e2aa68c55d29a15ce61cd83fea6f75dcc96281170f82542244bd7391319222ebaa8bae8ec320bc44b888b0ece1d84319855b0b8e4dec2d8801f08cd60ce27284e109561542c18d0ad21c20a4c7d14355827e0d5474557558a3a2edaa61c60b06090c1e1aa9636822b0c1c08a47318c461c14398885119fe0e4ca619754a95f0e4ca57582f81c6149cc16c4ab0a0550e627084e30ae650e2bbfc18b2efd60ae413860b2f3260a624e8850b04f181c2b3582589565e9428357c7904e1c3cbe35823822e60861c981aca9af031c25594d6a5e718c4979406389561484031581fa2c2211c8cb570181d25c02c0ec5ab00d153363118117299a15a2c0dc95113496066425870d1701605e2558521290d5ffe2fe84e30a6e18042fe97ff03594bbe33f91f125dd60563fa83d71121018e3118062ae93188c2b3856b0856045ca13d74909bd440628894272b51383628e8e0c9ea73d4c86982372201604e1f696c9068137ee28a8dfab023012c24a54038326500c015580f8856045c2b44f33905e225c799496d8a3249943a784a108ae25b4a1885dd0b2560362b284c89c1b1444706580b8d424932c04c18b2c595786b0095e11b5560068ff9800b00f0a34822457ba456487c096857ab00b00cc3478320a8c71fd4a315803abca362ac00c53d2d0a17fca3457ff89ca58d60259634affb0e541ff57fb936a0ffabfcc51d06055fde8e093350bb25ba2bfac5110e8e569abf9c3951aa55fc649f891499e30eec67855a788ae569c4c697ef82b25122bf6d49112915fae1dd83c31aa55fa631087392f695f9e024922aa8d746ec4394c338a4e51aa618cc3318615f967859035046e40faba2c0c72e895f8e09b83bf03755f860fc81f5068532461e18c90afbf56543c64dd987760f0c6ec57ddadb648ea06dc0810292036abedc1f903ee0e1abecc0492e0d5f5e21d929ea64b225c4179324afab17b444657d388ae142c23c57d18d421a7c94357cf8d421cf2960d6e719b5392629392c09c6b0f1466a4de58cda1cf26e7cdcf0a3a14446f24dcf9b9e14546ea4e2d9c5a14742888e489c5b38d428a8e2c86fb1bdc1be57cd8bfe06aabe5c6790e795f2690f84e4af8f0e6442840638876137a030c06300c133563058cd4ade34a64b7856eb8c165baabe2c39f04ed5f0e0198320a8d351a426f57c1877e04dc98557bf8a7a0bfabdec66113915eee29f84e0af7319a401557b790765e5abdac4ab0a4e138abd9c69511d55ebe22497aeaf631c3c426575b89925d6c42557afa3de55d402741b791f606da322c6450ece14bc2f585ed09fe16ac44554758a1651d2bd6d25b2ebd5eae10f87f507da0d02bd4c43b2b2d520ea9685c70252565c0c48187089200ac9819482af4f032445e57a58b3e180abd1c43b0b864a640408494ae4f10ec10b93f32e4d5e86291864caf3f05e40ba8341045257d2bcec4571705509ea138990ae4f09c4b9396daaf3717648d957998c1618fabcbc7692ebd5e563bc975eaf270f0c19d5791826606d2bc7c61110a21784264578d87be41d29dec50d27795e2e1dd83bf1a5d5e26acb96c70252011c0b85787ada60beab00c3cb2c015e162168d54af070e5c5bd5769aed2180abc0c61f025206b29cac7f727295dfe1d481acaefb1fd41f1948aaef71a8422557738c4a5dcabbcc13f06aa05dabb8c5d103b604a413896a72b2e))) (q (ReplayFast.packedGroup 6 0x4a8ac1dc18b304704a45be93b71719605e8d78bb2af275ec45c698172f2616d45c258178fca2de2bd8cd631a623d5c6ad53c78ed64f1abd2c3e729155e6e28a9632aeab1b8c40e5749a35e2634b2bd2051e6e21f443f85e52cad5c161e18941129226ec79b92852dd7123c2c5560786ae206a252c357094954c62308a48a7d31fac40e537b931a1902995c6d3103915ce9688152819315cc06452e1aa2a5cd443952098d3e1f726fec82310a130ce2b0855f0621149e6cb82011a7902be2cf850080c7149c9bd81b10c6e018c1fa81e92da60f9c36280af1832307c5fd85150fd24c74a458c21309a1d1c4edcdfd132502be36283e70316188c0999209015e276c61992e10a2a08046c252e18b7a0f9c0c58623060626444cc92cf12964c7497081553046100a970c34d05c633a2619d31d1a7d276e98e8d96815f188c0c592090b7a04cc36296d32f3226644a589db015e33542f18c332e723412619c5bd2f32264c4e183e72da6145499585150b7a5e644c989c3131a0564b698623031618cc41d94d10fea5d7c3a396332d2629ac68085392e4e4b8468340af93b616f4bcc8993138626644a5898f12321b14b69883b077e02bc69b8d052ebe0e6c387874708061e2c426834d0a3a1f0467087431acd276e09996d31a16276c1cd92c28d8b1de4c1740af82660efc4ed85bd2f32264c4e183e72da620ec28a932b2ebe1d1c362963314d620ecbaf87750e8e16f4bcc898d02b204ccb698623031618cca6880af0bc25a4c1e68d011a0e14e497043cd873a0f32362c3e71076062c0ce82b9071902be41d975f0e8e14542de979913224b3c4ae898f1232476c4c681590c1604ccb69818b0c4606b41c98851109e1c14387868b0e0e1f045368a69079a341c3e18c330a72340403884572d2613dc24f80af01961394215856908ee046436288bc986720ecbaf876f0eea1d1c2de9799131a056431994d118664b8424f96931a014cae67d87e92e09276e2de9799131a0564b698623031618cc41d94d1156634f468587e92ebe0e6c3a387791b06276c2f096931ada14e497097271b154b862e7883b2ebe1dbc3f485bd2f32263c8ed860b10864b84270873d27d21a5c24b881b00d60d149c452e190765d7c215843d0ace496c3e09456986718cc41d94d109c6137c35092ee93b720ecbaf87791b061d1c3f48ab32f32263c48c898d02b2182c31994d110a2213c38287c128ae5eb44ed849f2d2635b429c932a93b7041427145278a4e4dec0d8863700c60fd40f4818b0c464b846118c21183e20d4bb989db181e4e7c60c8631253e12ac02586030ab630ca9cfc7e507861d3c28a887f13de4a141c0979b0c81276ebb98117075a20d45128a270316188c1ef838b071a043c13f89db183604bc8d787b50096264c3e0929f138621cc60c87050e9e5d52970c527036218dc03183f503d216f49cf92e11b365dcc08b98172fed4b869cf8a0313de58bc97085bd0a4e06c431b806307ea07a443e87470e9e60bc6c29773022e5fdc1a682e319c14e7e2de8527036218dc03183f503d2062c1db83bf07862afc6cd8abd1a8220d41d69773071a045c13f89db1b1e46bc4c892cf302e4cd2970c5bd0a4e4dec0d8863700c60fd40f48d991b2e0f0cbb985a9022e4cd4960c34d1aff0b8c67345278c6e4dec03183f5108622bc30581b103d2062c3118d7f1846289c5128c1f10465a642f195a5183218c4293929f095660bc071850109c61ddc2cc85ab0b3e56ac8f892549aff062c3118d7f24134b0cc1195309aff35fc3059557131a3cdc4cc894b13224b3c4c791db240a16f4099863707ea210c457862309724b04bd283df241233547e9818125c2045c0ce81530ad254248a78691108e581cae152e1831606b496ec39307fd482631183c32412147428a8d7125ba361a904c3c30c16555c4c989c31332252c4c789190b7a4b8408b819d2dd6041490452e183165dfc0d68d0f07261c3c42684030f1e1f041a2939ea58304cc6cc8d3d0786208c1ef81bb10fa1d1cc178d8309d604148bc4d7f8c16555c4c68f37131e24646bf831725c254c49608d99022e5ec26bfc60b2aae263479b863707ea210c45797492f4a60ec6c783c3104621f43a3874f305e35fac1dc3df0c16555c4c68f37031660ec1e18823276e21f40ce87470e9e453cc17839b05ba3412c1dc60b2aae263c48c85bd2f62045cb759817869a0b8c67557b18316188cbbf81ad079a343c1c987c12f615e966a083c3104621f43a3874f305e34daba4c63707ea210c457818b1b3234f46c583c3276e0f7c0ce914f05ba0e6c6855705b076522ab03c4732d2954c62de8349077e5fda619c4ab01c64fdc61954cd8ed258eaa22d2852f314ede31181ad079a0e4c3e0895aa6f7018c0d8863707ea0bac0f452c38b7a0d2422152c1aa6234e2954c27f017116a647692cf240a26442d451dda3a60b14c0b4e0d871a180c15b82b90b3e141a503c4ab2e09018e0318a0703c2304c2de81e10fd25b4c1f3936519fe4c74a4588991ac21d1c3bc8d5f2f3235644c985151bfb270cb194dfb9bf638346fe4dfb8a3a37ea503c0630c6e06c41e881e894074a141c085a9aaae17649b140638b5207846098d6313a234c403183ad106a4c646af9773022e16f454c818b2c5a188c1ef838b071a043c13f89db1ab604bc8d7804b131e) (q (ReplayFast.packedGroup 6 0x160c2c7847a8dff1bfc14255299d223a4c30149338c6a0614a68436f931a2664499894b06de0ff417e983caa131fb41ab963697af056479b8bd6a9ff0f0c411887d02f64d8aa74c7eb0fce19fc1c2984aa9cb172c30c864aa9b7174c40c54d7ac8e1f72a6ac045041d483e38d920f136152be01b80baa93706140e3547f840a527aa39c625106a0eb4438546b830a073cb445463a97e21c2a2bc9bf138e05649428641060617542bf84f0a87718a4304947ea8671874417886aa823156c2af87dca80f1fd44494bd789ee13d42c69406838703845eb81d90bd617bc28085ad03854fe633a8312a7b300bc34184c7278f11cc21a53b787824c24b4d530d87724c32329c5470ca54eb62e5889b0c9d4e7e3f4889928e506e61e181b8a6f720bc44a877928b14d2609f92ef8fda0d64b5e52d9a5625eb2919d2332649472636d86d3256138460c1882d26920c0a0dccf37240a06e26f4cde907920eec7084de99b860f0c6f44efd9b9a1d3c6e44e67a68e206434c85a69c9b182c3204c918c165f1a644c7d90b8a399a5f1d3ad2c352f666488c8897af0764b4e4bcf8b6a54225d9c5b5304d1fc63f89456973f16dca7f4b9b8ba25a9a5cbc60d286508b60fa822c972b481ca6a4b918c624f625b7c62528212bae3059698865b06bc19641418282558a4dec62b293525ee0f789bc92b71844b45488baf9e137a3d4c7e9113a5bfa3b8d43b11211d8e369881482a710ec13882170b864fcc08b8125253254a40a946bb8fae4a82295c5c50a55169e3dd87dc8a5722943eb94e4822b060c79b9205105a596a031c1150eee045403185a7075a062c31187630c625944295883525e6157c318962d0d761dc4c124763822a018c0ed81dd0b4e0eb441a93190ec61ea23e2c3c30e9e595a3d4c06303b6077408a87c5079a0eb441a93190f52222c5eb8bcf29b62e52445c88b273e2e32445cb9f172e0f0c3a797488f532f8c5cd94db17b1169e0c58835075a58b431185a10b4e1fac3f386032ca246ec25687a88f8b0f345dd8a0f176616d430394d917221fb4295477787ce4c723b8c7770ee20e14a3547a9870a21ca3d0c1370f891d8e1ac813f2db258dc17d452b86b214aa35dcc3305970b2c1c5452b827e062c41a83ad2c5a0f7c1c6834104fe08a44959772879b04a42bc411580c6076c08a8b8a873b1fa4bd24115822a20ec1ce94630ef214ac08a883b073a518c03181db0fd20f8c09f835906821aec3a397e10c16188c0c5863329a20b241c6819d07520f343d0899313861d8c5b647a18c8246bcc1c4763ac661d7628a8b828a57018c0ed852b17110e763ae811500c6076c29587e90d7a1fa441d83e711262e243a3860b0c46062c319883b29a25b4c3ba87630c8246bc28a839d179d1d8e4cc89931296270c3b183bf30b11d8e5ca979b16dd1d7603181dd0e63076c5be46bd8ef25e92295d36702290e76b528aa30739045603181db03ba0454295806303b62e32295c52b1716174c31b88af0d7a062c39883c30eba1d8c7ab8b788ec7208c3058b9717b22f3c3f28efd2b3a031c8e98bc08ebb04a49db4731af62182cbd4888b0c822634a008d308e5750049bd452b8c6e22bc2e9852b0e621af609f87ed06b24d1c40c86990e561af2398cbb917c24e7c5ce452b8a5618dc457934706b2174c3f688190d3204fcc2986bc8e5704fcc28452b9046182c0c598230a565a642f195a517363d5c5ec452b8316608cbd8411580c614ac0319793027e04540ed85d30fda0d649a3985310321b6435ed4e925b1045603181db022a2e2a29bd5ad008e1144352881a8a57076c5c541bb87861af20dcc1b9037617942c54525a8022e7208ac0630ba6076c0c586230c165e4c09f87ed06b25af4c2987a9022a14ac2da91af131e476c29b81170ad214946c3453786b204fc3f6818b0c460f7c19e81ad06f64f1c6c3452b962e1cac72641158e62018cbc987a903b6614c1ac87ed0c16174c08a81170f420f0c411875d2f32160c2c085bb10f627bc1c081bb018e2f3c255852a822b0d643f6813f0ba6062c08a817712b614da3aec3c3104626349028f370b1621f45e781bb0e8e535a398c06303ba5e4c3d481db30a60d643f6813f2d7a182c2e9818b0c461d748d7898f12321d8c3988d628ec746bc4c791db0b6a182c0ee8623022e15a46ac8525885612ac29284de8e63208c2e9813f06b205dc0c581150fda188c29b808f008e1cc48e498548ebb2bac704872b8c6212ac292875d0ec64bbc36c872b309e206a3d4c06303b6614ca57981717191e862da91af12f6263c3e091db103615a43d487a127f114de3f683df0682017419e96bd307614dc37094ed103600aca74843d27e5605e03181db0786605c2da970505be6166b9c8b6cb02f018ca06c1db1709256e31181ad0726256c3e0881b0f521e84a0654af80c6076c0ee98531ac6018c0ed81dd0c16605c4c7891923b60d643f685d31ab616d4a57811712f615a43e0842b30af206c3d487a109c152be41183590fda04fcb5e860b0ba618dc0bb98570a6e53b42908085011e52bac2bc4e90c16615631183df30760d0400880470456119c39884e50bee17c42d8585386b21fb409f85d330a3565c09497a9089260ec0bb584d87363412c1dc3df2c6e0d04114809e8a572f3c2958bc0af27018c0ed81dd30765e4ac22c18b0752) (ReplayFast.packedGroup 6 0x7340ba84f523a114a609d81cd09ef037c8e844f581be2e1a0bac4f530d605d46cd81cd125113d60ba81cd27821424ae386190276474406393a3076e22a44948ab91576365c27a8d6f0a5236143a7845709ee25bc4f6887d10fe20b43f28d511cca34fa294c1cd0c3204ec8e8818501da039cc7144f5a6d65a7c6bd8d8509421d3c82b84f50fca25bc69f89ed1cca21f44168d5082eb073430c91f930d6571c0d88659157a14a455396a5100e05d232cc1cd027647442e692ef0cb2048c09388430c3261ac9d1818503565194c72c1850c6a157449983752cd54bbe0e695c70b9a04ec31a88012d9e6392294c1cd2782173409d91d1018e4e8c1db8ab325de2a24294811702e603e450257c38fda0cfa294c5090fca514c4f489ed23b625bc2948aa320ae1d3c54f84f726d6115c54d45298a4614a454f8b9f15355abe0e6813b01e247420bac12903be18642e696af02ea1964bd797c2b1fb18742ad85790fae56bc435804b24aa5282c7dc7e9282d54e640a88190dba0d823b8d5390ee163e637298d688e31fa423858f78fd2226ca0c58f58c3a180ac79c1e7125152e646e80ce86bb0f6c1ae85d329715106a20945ab1e3037cc0b58ef82764634093812328c963b60f198eb81be5a8abb0d2cf2ec163a61db9534b1cf5a9440396aeb1cb18640c2813b231a039407598e39256069ac70c18319a9637e34d8814b1bb198c35987dd10294e869d08178b1b7188c0c2945d034d6366a4197712d8d635e2e7849aa627188c98958d58c465f3427254638c4a518ac69c5b1090a05e2beac7e92faa4eb2c68c1f903ea0ce29e3c687278d633e0c8883b07d20e328bbc6b10dde45dac66d22d2496482c32d8938b19716942cc85ad0b3e542c13584850dcd467613486e69ea7467484c823f1ea546760fd82451ea546360e691d0a23f0864ae586ca9ec33d848ce847323193cb688f84731e593e6601a8f98b1930fa498e58c78d2e1ceac62c3f101e2224c2fe86010a0e16b40e54e678fda0d642e98e66b18730cc8d187bd0c0503b609e80ec82a3054431f4d15a4421bdc68a8284b183153c9508550a9ef0edca7b58bf990a0e5c63a58bd807262ee37680ab018662e62358272b16f07e40fb8390b16b31e42168c7eb167157c18958b189921dfc23b579f827e5e7ac57c05d2be962b6257892ab157049c0d35237a46e030ac54c4732b855f0e5208a452f85590e3199642b14f04f48e34de58cc63792be1c1df027a4c12442c6932f851bee31988850df545962e28450a2bf457c8d8915b0efe45728afd15f22ca1e148b458a58b8a187435a58a3a282431c11a90f8b143090411d9094b13f097c927589d8f3258eac4dc0310d0a11cc2b284373037606c367589582d66252c4cc0332bbe49ec8d055ef84b657bac4bc2a92afd6256021826701ee5c82c49c68f053256fac48c1591e6e4eac2c68878b11f18640f1864cb11b0d4c3f6833cb11716f419d5889827e0cf2bd0c6152f41621e28d8640b10b198c35c98838fba206a930d261071d5116a2289e0b1031274abd54b9913a52e2c3ec19130f95ef6bf683fea9231604a4847c9af7a1f22bd5c3572f550dbe4c6920503060eec48b813106dd61fe29793e2a6cb1fa444d9364a7cf4f9c33f587d87ca0eaac3dc523305961e60e98e64b0ef172c4519870b0eb22a4c3858738b9661c630c81d30c9d58ee22988372c75608e30585bd2fda608a429c3ed10a523eea23839711f561bea2b878ab0db0fb498e586b9136571ac34c3f127454f062e693c0b0cf2f5c4c6570592825c144da8f37280b1604a02586587c24e8ac31c3e507155f3e1f597cead435a849a546b590de205c40c86b526b5477e09e808523bd4afe1a492beb0c30cbc9a5585fa2da431c708c28d2235056e7088115131904360ad810d025d52eea5d8892b0bb0f0cb2b929ab0b724646fe51018b76115c88058598d2e205aa59c421296549861e782849783498449c4b658fd222424cbc55d0abe17dc2fc899696772cec5b280731781615634d8450b0a713042378434b0a30a1c39f48bb8aca22ec94a43318f0213ac28f40658b3a0cc4032584f8cda1b9aaf7c2a904153ede376827480cb044c11880650b610ab6af7832084fb0ab413e4f9f8036004c04f4f919f6e3e7c14d82911f21612e3c095f681e75c8402c93a301e560f6349803d0641585e01a961700f160e605689b3019e237c48f58278d120c82b7fc31b2dfd609611a8320a2ef08640048272a0e745dc83986492305608e1a4930caa070d24a8157a38ba24a6401580850929085e29c8271042e10ec9f981252f465b6aa95c3d92a5560061e59436af7f5efcc00539da3b64e72c0bc1cf23a15f3e0a380f12e5306140e541c38a62070aa47c175291e05c2b57d6a52b2e1a94094861f0b8e077c0b8972905fd04ae2e3977103b6520c09543258fca0c9282bc50f2d5d0dae83a836b20ad5ee6085811caf633d1c2399158af5b173c2e58552af27131c91357498e9e2f5ab0bd61704051336250850d0e1a133432056ffa45a2494aef865d03e156eeadd8434ad7b09bc1cf9256ad4f2a34544946490d307ccbdc925090bb21a442e569d8f760c3a9ced39d173d06f60c18137078a06f2a41c1db29055a66029968b805e01e2b2dc68703da58de21a8951121958b6133816d013556964808320aac7))))) (q (q (q (ReplayFast.packedGroup 6 0x52f6917833ea8531fac368881ca7eb045c0d252639062498ca9252df8c3a17143eb92dea78f1a6495353b3806a4f1a9c1c0210052052cb6753558b8a2072991c7e90b9e472440e5321b1423c72968c53909c54a9e3f48b65297a2232913c7e92c7657121aec7e906b9482e0399354a1530fb41ed8360a09f010c097504b83ce194a823d3b31029410631285c52b5e1f5c2bc9321102a1a6c9c1812d264540dead787d70c3a56449fa502783a20f6497341c98392071c2d786012a653fb6abe924910d915ee924857a9f17131491343f987f2475ca644f89a5a2540a7c0c0572416033446f89129e071bc43ca873e846358a4781829304623dd27bfc5cb0c9908c61188f0305265bfc7c04f7b88d21b3a7bbc6ad0d9a64444d148e18f021ac427580cf0eae24fc47042319e060a4cb1482311ee93dc60f780ad00a622c2118c2311e060a4c7c28f65850e627a776c9870ead08c6b148f0305263dd41188473204e3c0c14998971dd908c678190271fda40dc34682930dda1c141438f7b2456625c1058f8b0022012477686631ee24a544a7922d2496261c0f68f7705760afc15e82311efe3e247b294290efe1ab43aa80ad1f1a09dc20983bd254d40de78182932c523dd27bcc9571ef140ce11f9036a04b0c5c1884fed9e060a4cb148fed006a3dd4149825d1dd93fb67f686af1e060a4c81296291fda1abc35690329fdb410478182931fda40961248f769fdb58a482390411fda0af481250478466411c78182932c52482c7bb82491ee940ce81282bf2065411e346890d32422452820c233206e3c0c149962920823bb2821d81b0869410612e8f74a06f1abc23980350d1a596c0f687112b99409e3829908a0170a1c9154f7993521b22781d0a92086647482395432c52409c38282871ef6096c827868d08d248ac1058011009201147bc86630d3a402c78184c72096159494a894f124a413cc93823f206e08c418b832b2bfa4102c93ccdf2542338a854d91d2a8658a48138287068a649c915820b0092011434e900b1e0642a48258247029e2fd2c93d629204e1c147bd9629204e647412e9543068a4ea294ac03f25296476b1490272dff0a1c8f4557782165bfaaa1d629204e0a1caa191e9208d550eb149027323a55dc12d825f20963c0c239842b324e550c7bc5577ac52409c1439577313e412aabbd629204e0a1cbf3991d1e0658a481382872452411c239900b1ef2131c9159249209e15946b48d650c3655dac93d00b1e06410c0b8814f182964961439923808a48aac8ed629204e5c7e143957eac530a3414c8f78ab9f58a410c40f3858203ca976c2390d5e015cae7505584aa4bb2807ccf118c93dee14392492a2a544c119802d009a01147bd991d313e092412d9923209a403c83c990f210e5c7c81e81ef01561084357805500f6231491688b12bbe042c18b821120a9648e149900b208e412c821903708e64f640a7805512b2233403d4f7b84660a1c7b88f871f023bb4c4f824904b61a347c28f771ef611cc3578055029e01ec46388cd324325444c484350e221b32c84d9091efa3de41488f86b23f409c81882912055601ec8f8297300d647e826828920d1001e3d18006a23f1abc88f591d9e120a4c7815661808a5982c8dc0472941646601784c3278d4116c8c9027052a4112c8cc28f051640aac8bc6cf2a8201eaaa1c287234e1a043519542b22b0a1cb9a81a4b227096cabe55cbab961b3ac88d22d03d9550e143989f005e01249158233049264441499087321e40f435780552a861b3ac88d04d2096411c81b93d908e61abcc0d590fa10e64362399078b217412c1479066b2136424826828f20d1642614d8293208915b68d395130fba535c2b69574ab6f024cadb590783c624a2c82c1d91cc90c1e09f8306b207167427b56578786595ab63d6c7089925c60ef93c08b1316242c38970b20327a447a882d0b16245aa56c5cf0fda0d5ca5658ff89664fdac77c3c32cae4c6ac71c58102ad4fee9fd81a6b1b75b6c2bc5577809a55dac33c0df28515abe9ea85b0a4ef1fb42e9934724ee20621a8c3510fea0d02b53c3c3022a0e5c94d55d783060e5c0db55b78ba6636a27ac1cd027647440ba84f5024e048c2f08aaf155651922f0d8690bc213d40918127039a04ec8e88abf157a519254ed86729911786b5785e12b6e142454e96a72bae593450456a7839a04ec8e880df1409575ec7784f4ab6f13d40948123024e073409d91d12b6e13d40918127039a04ec8e893a32992263479b83b728560f94b5395d726962a42aebc6070b6a21dcaeb9465105a2a3ab57c4f50246049cb5781cd0276638c8e845e189ea048c09396af039a04ec8e885e131c72a945519464b1b70d7c0bc45e18a2213d40948123024e073409d91d10bc25324adbcaa9154e51922f0d3a3039a04ec8e884f5024e048cc3480c7131a0564adb85d50bc214442dd83b72856575cb539505157d54f6312953ca55f1fa495755d7a8565194b53950515794bbe2e990578fd22264b1d8814953b2a7454d81cd0a1a3594c6d8b7e8cb3181c3058d8c89eb13d40e6813b23a261a406f8b8c89eb04ec0e696af23a2037c5c181cd09ea415c32c9571039a04ec8e880df27460f9420283b7030a069c30f8b7916f62e145c087e5105a16d4aeb5057830a4e4232cc1cd030a18940d344f58276) (q (ReplayFast.packedGroup 6 0xef433d83630cee210c42089330c3e1864b43839713eb5e64461c99912960ffa3a9caa502960d8c33b867b15524db441683bd0ea6297442081851266181430c861f0c465a1c58e8b15160e46bc28684a1131a54144f2815915a216341f584f389e6051ca0e47539552291421295af26da0ef455298772d0e1d4c4f88999269661cc46189f515962bcc2e7970693eb1094ad791af2dbe0c0a461c4252b5e61dcb438aa51186144418148c3b0ee65023a9c8c3154a61dc21295af26da0ef47ac99430ea62bc48d7898d1e6e4d2cc398ac515f250ac1f588a115de073c8bc964b0a951d4e55283bd0a223d241de882d084a56bcc3b96870a220c0c4c68f3710f61f8443e87510ea6162cc39934b1322257422b841f327627d44508a6126c2055c23c8687069a4fba530c42500e6298450586e3039e53c48444f49b0ee053400c802128560fac0e7809d1e9201cca0489feb2874db47ac84252b5e2a94c3b96870c5207f4579855508ae5264ca0cacb2856073c50b4f499e9a3d244508550a93304d4a4c934a9eb3230c21295af30ee5a1c2e79707155e1094ad783bd105a2a947ac993b13de4a148d78303327b1454589593ba69661cc69e4f598b9e109421388a115de1b841818499131a01ac79b887b0b161f7c0ab83451eb14db6554814b14be2c9c5469877163e46bc4cc894b26d950261ab9408a6db052c9b696eb876e54d450e536d82965ff4542946b14392aa6552814b077649e490288fd131a27c4554936d2dd661cc58f91af162d61ce416874f10f95bae93c9205131a2aa49b69687155e46bc1818b152dbf2bbc58956cf869a5b7a9b6caa502962afc93c88fd13e20eec416887d0e9e4db4c838a08a6db172c59188a91336286a554c4252b5e2aea546c425162e56bc59341fd884a2c74ad78b108297052c0fe83bb0306335455785cb1136266c50441fd83fa29120a5c1fd0fd218cc0a6802900424db40a593832d9e171454683b91552297458e8b15278b060ca624aa9877218cc214855d105e18943018aaf02fa2914a628aa8a6db61b455d41fda78a07f4b278ad1251a286a0fed3c514ce0d8c557936d072e2a940fe860f104e46bc4c7891910a21c144cc894b278a299c3f483fd076e54d40528a0b2dd6173c2a898731432256c50a5873884a10a431184dc814b1fa4052536d868a1fa41f8867b00520c4c9b68a8ca78b299cc9d93c4814b226405253c5ac9e2aea533c5cb113661c20feca6730e6299cc9e81fd2c9e2c520fecb112d0e1fa4c119799159226340a396eb03fa0fbc0ac85cf0c025c5c57881cb0e8e14449e24a67b27a1fa444a889b162a2c44b43839730465e6456489992dd6252c408940914ce64fe1a68402b27b64fc44d87e90b8a5bac21295af327964fe3f485c52dd6171421295af30e264f655d8a8d3277608c557591f8fda5b3ac85c1cf0351640e0c583f2b1ff0f04a5458078c5e5942b67c62f0b965b3aa6ac26529a95f76c03991eae0f1fb4b75c635028e5b3ab3bc5f90be616c29b0c5bb26c1567610f82fa9bf30eec6fc557b855249229e9c61d250d4b5630a864a91c31bac470503793964a4a7c2c5cb113620524e9c457085a274a689c29f2cc1300613097068eb31bbc3ac44a9b2163e1222cc45708b212a257fc03b01852a0e9428e4c94432bfc5104a75af3216049e94a218b8a40da299c5bd295114a62e692d512e113de31092f28283343c0a095b319fd0506c74814123fa63ac27b8a830a52619c06f853319fa20b468186090a3633ecc9a8d0d0fca5414ace85bd180e30045118a210fae63fcbee45338a6620b4681860914ea59dc6024a758a3620b42de8a752af6344c4c6967f8e9e6242541d9351a1113dec9a8d09030a5a149c88117072613dc5414d2d8a2a1d3c54e44f789ee0d24c8144f78b7a0ff44a0894512923cdc96792852dd605520a0c1411a1634340c293910a7e1cb4270804b25ee12bcb3f84f714d64f52541c5e117f505066879903028214ccc9a8d0914ea34b45418529180534b62948c04950718249a589ef250a14343204a75a69627bc94285bd1a0a5c346814533b1d633f20a0d9031a1a63ac0c28625302e0384299993b14ea29cc0a08d168a67605c070818515062a1469681418a66069c0838043028164eec9a8d0d1a12605c2d7993b0c12181c6918a7914f6347c820c8a1208164ee9a589ef250a605c09d955717f5640ec338cfa83b30764c8192d6ad7b1abcb5e587b818e61eac9cc7d710dd5d86bb08156b26f126c24b843f253164d6c9a8d0ca3cb47948f7809ab26b24a40f18b6cb267074c6355403b012500ac98c7ed06ae5d52c97c7ed0dc60d5c40e532387ae1fd41a9889d26462232058c0b106d564b60e79684913f0fc4a9a4645913e191278ad6571e29604e3fa9812b2572264a67581781c2605a98dc3c128020d2498d57558b9622a4baa529b822a4a6aafed5fd2bc564a62e291a4b24f243c67f59218a1e1c344118dfd0e9e6476c4889d693032604a8e518d82764632c55c61923f1606ec0d8d00b12f0b14161949ab03747fc5b65629a61221f293dd27b03d957f693d95c0ab9b0f64a4d5409828e1fb4a04547f8b9625342a086e11eb2184c40b85ab28fd534eaba9512a8ff124cc6b86a529a512c62d587e7096127364e6947eaa87076c2ff84b53156069c495807d2741) (ReplayFast.packedGroup 6 0x18242508425083e1904266898d131e259448c84c9007606cc56a8a4b0e8e1d243a681b50bca0604a8c884b01761f0446a9573130a2b720dac50d09421824320898f12ca132448c898d240a27dc319841f23662b04b22975f1456208409984f3109606d42ab85590d22032cbd341b382b21fa431483db113a287c44691812a7e20840d98584948f29345048be1156e24cc3f48aa50eee5e943a38a4714971c345254a478fd25e943a3850d28ae5b2cb698d0c92672adc33b86710ef62a9444b82e7148e294428686090c82515c4c689330f8a5b2c16e8a8492671434ad38425084e2b9c2e789330e220b7467f4a518e0a292e286986e948f19a433b8a4705ba1cfa523caa50e9e18dc2868a47164e22bc3869197020a4232523caa50a1a182432089931386052c3a78ae5084a109c4218a8d14722bf42e782dd14fa1c443c786c30926126408095b492674654a2b908b0f0e0404a07489782962a9433b867114a6292c52c889707a21dec52f8aef0e9e29744528ee6912f00a400c8021004e24cc523814b1496294c5528a51112e0e7452f489794b21434577889694a324cc33b867114b22a94529814b14961d1c3bd86330fd21ddc57d850d084a109cad3945714a21e1c2e786c32706025424c49338cee19c452c8aa514a614340a58a4b12661d1c3bd877715f661ba499c50d2efa297c577874f126653244c989c32d960b7451e4ee79dce59427a4c8232a312ba61738ae897c30bac5044b17869a100258acad915ae28a62dd947502b228a243cc6090942568cc488879131a160431e4afb94a61c3452e4af98b9e1262577c6092c1929365268a08943f1d1c3a78a1f15c92936526814b15212b2e1e09568949b10942148623149a041426f4a4da62656d4b3c48978fca293452c893307821d3c44b94c89593186cb234ac59e6e5a6a550c7e911325062530c3b92789296e41683bd14ab1d3cb144a398a2a53244c8895d131e259430385bb08ae128421698b12b4d260641386290942260251ac619084a10a433b86692cda1cea519d0e11fd20a2c8984a31ac725454b3a4a2f8b6a4f72516c4250852188cb314a29931a5c32513c6110c1a07f250fc7e9113a548a4fed6551f21052e0a58a08916b10a42ae819b116927d604c86e52cb927ce44e8b648297052c1738a989267109400c8029004e008452a95af14b51d4e161888c885f1d3c4e9436f9136266a0a5c14b144e10bc499836f0c5e59141bc8ad0885f24cc1b78753085e052c4f9986b06f24efc59349f3862e172c31793830fd24efc51c493386de172c3178753085e060c0a5893313e628a49c187e9258e28e24f9c3bb323e04c4aeb493386de2a9449983970c5e591421295c72b2e61ac4548ac91a7a2b4c3079921141656e4563493386de1d4c2178aa512662824adc8aa088d711acafc4933904e060c31484a112665ac447a91b292670e5c21295c7113622a4acb8611162e6484589436f86de2aba3a9c36f02960d8c3a98a3311f3172c31a855d0c320614c389877113659aa3a9c36f0ea62aba420c34707f51d4e4fa83630cee19ec0ea89291082186449947178b6e164a217caa506de295c0a58a1f085e29640108027003200a43179645148e0ee41fa83630cee19c44b8986b0a12297c3bd83f30bab1d3c839442f9152571a1b7c42f06de29122c4c3bd30e50dbe552842f06de27cc2128589157e1fa4b478131122e23e4902896f131a46bc2ea87170c8256bc9a7993c8bab10942ea86092b2e2c545c28b0128b659bc3a3969315e116261dd8aa5085e0dbc4f9815b296a14543a986070b1127ce413860b13e629141dd818324262afa4f9d68f026229141dd95d686df10bc0a58aa5143e060c4fe8827072e182c5758a390fd227cc4c6836f240a46cc51449f3ab5227cc320436f87da0dba4fec14b085e287c0c183bb084a28dc4fe95af02b628c451c921d263a04dc1f68a28885f052c21789f5144d27ce51685090a2a53b451a44f38a1a50ec4c68e4c885f052c1b18aa50cee19ec2178843104e182c42085e114720ef40c289330c3e188c5188a2f0b6a1434250970d2a0a27944c68a290b1a0fac0ac84f2885f18d40a583630cee19ec2178b27146e2104b228ad1269627bc94287170c0a24ca38bcaa52b522bec32085090a2a1d4cb268be0885f052c5528425083e56bc2f089f3147228c441683bd0b6a181c4fe94c92a0a27944c68a290fc61f8479b970730e621f42e78a350ea228b445083eb22e610b42178a2f0cc21cb44d68717230127f655285150ea628d24fac13b2d1d1d4e55285110a122bbca768afa8b13109458995af164515062a094ec8297052c3a98a61157e0ef42c489f50306335455749f5872e0ef452b85bd13e916262ae875310860d8c0a5862f154a1864b35817d0b96298455f8397104e18a456284a10c2264842c48a591152266c4fe4589877a64042c48960958b1d4c0a58a61157e2b14b538a52958b172c5548ac48a77172c454853a958b5a9c4fe4aa983c64b5a530c67b02960d8c33b8753108621041cb8aa51266181430c861f0c46298458f8b171616608c56997070b9e5bac57e963f23d651c40a7910094c3052c33d83630cee1d4c42188411266187c30c8623072e209c21283bd14c22c4458192bf15965c1c2e78af3085a0faca1581a1229115162a294ec94c3))) (q (ReplayFast.packedGroup 6 0x241c46585f70ab617a432e8ebb0d5e1b3c2348925a8d2113232ec55b2b5a615472e846900aa01e232ac65d0ca907c60f8865d8d261a247608ebb100a3b0a0f8c1f1121a240432ad825042700e473641f19d6a0c7411a855b03e2249447f8213274e086c75d8655304a01040198eb72b5a3972109c2350ab6000402a9825304e397434a8ebb2b5a3ada0f8ceb5063a08d492b8eb5063a08d432e82131d5a07c40058214842716841a285a304260d046194abf88363b0a2cbc5950b2d147e11b8033029e5864c124389886a0e2428f4abb8c46138a557c8d101792a9635895d92fe21d5a54ec05709d62a36aec891311be033a53fc7af0aa529f634f941094e3156cb814a638b6e4c0252fca5f1fae4624262918a94bf297c8cb84c31fd1297e26084c71fc10cbe200832f10f92976c19855294b308541cf898a94a71bbcaf1839f04e5238602b80a911c12946457880510e52936225949731bd292e2398f54886f11cc21b44fd8f3e13f2523c3c32e0901962d78064948b00d4b2d415b8776056a3bbc0410eed28de01795f2944322845104a35915251fa0e4c3dd03910d4609f8350945f592c9194a2d8d1a614a515c0ff2c59085e5168216940318545004a278c1228ba4fbc56113ed27d601389f492f70a4c4bd42a5854a4972442c2411109288e3048a26943f1fa47c24a1d80d63e62076c1cd01d9286e44d97d494331a4494a4a17ace602821bec04518010a9e153837c896f02dc25b4a158c363222455d4c701411d463a898408a4322ac2904a138c3a5bba4b6c62b12d9283e2fa9740941b1874a1c4a0b8bda5ffa038c5b900e128060f197be93ff16f4bfb4325826e0c924fcc195240127de2d196ba92cf18344b349f5804a52c24bdc6ed12f524ce2dd97f8920716f499a48f98786580245dd5952991225e3f586b92b89220e331866f0fd61b549aa87dc90ff060c30583972ff521e611583408ca7184425c86531b321c349e091ff0a1214c46b88d870942115cc7387f19b1e16dc21689671206045c363945f19d51dee41e87f080f7053c03d47778d2a4ed410140098012000cb0e91a08ee31dc4a8d98928ee300e426280be8e9b186cbd747498a9a59c42a8463d8d2222ea2eacf39046e42da2c2c50d17a51606105922b0ab3199400982848aaf1a3cae04545856e57322a0d08f210a1e0484644f3a36e16bc95644cd8ef263120dac3f10ef203c43b898c5110652ea0d9c51528ae5e6a064c61b0191052e2128427092603e424c40a1814206d452240a181422a6448781b2814306cc0a580a1099a2b9444d85cb13362832266c0a10b022afa050c1b30c5e052c26680a1152213ccb288b2289e7172c454899b300e286a050c4cd03661514317964502962a9400c802109e628ac570853b0a8264c456c8ad714c602842858073141a151c00244f38366151427983c307be172c2ab88430b9628d40f18aa92eca29fc83844f3899a06cc2a283c30c5e591400c8021143227e445485413262027450989ff00e60f7c7a644cd941219dc43b86710efa1dec552874f0366172c0a59907146a078c55484f315c65d9426644f38366172c552814b0a8a18bcb2283c3311e14243a78877104621f44f489ed1232270cb1984f329fe28acbb28a2289e706ccc8386190c5e15740be85d909e659aa2a2c1b30b96052c55280190052009c010854515821564566858115a60f0c3a7858511462b44411887d13d224645059765155229c4a8c8ac68b0b266c5054581a6ca06ca2acca0b0b96155e2a3988e8a8b0fd40d981b502960efc2a2855707e6156457193e10a1216042a38a0c8b03052c5728aa50cee19c4570877b0ba9156657283bf0c5e1574421969b13de0e0430c966b02fa4e922abc5cb0c5e1fa444d95c7270515160d99365036606d42a2855706f22aea2abc5cb0c5e4e0cc038a370692286c0f19765311e2aa44cd8653146a2a0428488012289151655f969b13de0e044f48919104646ac2ec8a0909e7210c0d985cb0cee19c433481e32eca623c55485470e7a2a043bd908b10a20e6c53e41b383662aba0ebc457159506d60d98aaf03a6075c0da89290b965c1c0a58aa5141a282c50d819131ee287427998ab143113ceb4d89ed13861d3c2798a150c324c4c3268a010a1258ca279c61132420e4ca1741d7836a075c4878a0e899b2a04845441f8b9661d20ebc1b3142e06d60e781b531d623e20dac1cf029606ccc758ade836728240d981b526fe075a1edc3e92a69075e0a5889f15c906d65528a4d141206cc0da86090296109420f81d707b61d3c570854515ae56a44c68f37039e619c56083c128a62b8cad788a12a4e2b721edc50d0c121284ad183db10fe0f0456097070b9e569c56b41d7954a052c28686090942109456a81d7099a568c43c83db10fe59a41db95af15ba2a74063949a899b1d3c17c8ae0883f28249bf81b287b7143430485810b1a18f4a2693aa836b052c9bf8ad8836728245268aa517c2225c0d98b05036a2c2c574874f0a2a10943e28f15131a2c0472695af160d06d65528b050a2a052c56c87e90eee5e94583874728ae58ccb698a7a836729345048be1112e052c5528933156e291c28686090c8226644a587e90c6606cc57194c128b64c7456a8747076e0fb458a8ac10b9e4cfc9c189f514c506ce33b866910861cec38689f70a1a) (q (ReplayFast.packedGroup 6 0x11a412c855284fb39740198689048a157448388cb121226243648eb911fe48b435684dd0e1609f226ec07900a6137473c46c988ea195603c805300aa195473c4443901e3b0a109ce5d006607c475786c9042608cc13482510aba3aec753890700aa232c2218eb908ea5a2c736444388863b0a385c55b08d211cc75b84d72ef51b26019877d157e3af434786c91d7609142ae890913123b0c3ce87af1d7e3ae435695dc8d9317a42ca87ab0f5a192a109c3211d86110c109455d83d60a1c0f886c91d5d084e72e803303d60a1c0f88eaf04261574364d1a10d261a24760880b1d75157675c85f70b3e23fc483922d1196137473c850100a62d8c5b4851300f1137616282bd1d7e578c75344438c923a0a190c2dd03d5084e72e81f104263aba0f5c1f11d5e3b0c22181eb1cba084e1228aac83d7084c221823306423b0c51b83f70d2607c475781eb0bd2165436482fb0f4a1eac45387af1d761934569823902da137475380470ab91b262f4859501fe040c326444383e23abc2218033007a39743648e7e88873b0c51b81f11d5e203c75d84430e160bec13382511cba29f4753470b864222a476144439d8639b4b0a829908861e9475e4443864239b4221859505323af4554874088870c847618843130a64d2190c1f11d5e110c1288ea704d23aec4d28e5d07ee1a4c019870b24f60c82221cec308861c2c4d14aad901e3aea4d2c70b08863b0c0f88eaf04ce268e66989859cda0a6414a8ebd10ca3ac2385c3f70d260c6475d870b04723ac475382bd1cf239b405496088e17110c76188651d7a0fdc0f88eaf0bee156c2f48ebb047209147538e5d0d9239fc38580471cda3adc27282990aca131c68f470b83e23abc02e870a8abb15742b081f500ba00ac2fd85f7013603dc05c46c98ab6158432ec16b209d110e76183f703e23abc4078ebb15a6268c75e865d08863ae43c286c9047209147538e5d00ba011c385ca2b1d051b26349870a8887268c75e8ec30f5e39b401c829903e23abc51b8ec3101e3aec4578ac713463af43648ad307ee1a4c2fd85f90abe156c2b08cff1a1a334c8d0884704ce09441af835711fe3ac472e8ea7076a301c188922d2bbe0e4422183e918d519764d18ebd03e23abc51b8ec3101e3aec56983f70d2607ac75b804109ba1ebc4578ac70cba2694388870bac4e2b2a26eceb708423af475d85f70ab6167c2f485951d72124c26e846d098238ac68c84351c4a1c2c4ab8984934707c47578a371d86203c75d8ad307ee1a4c10987a5115e1d0456384b913463adc4d28eb908da410a4d2c1f11d5e2b4c1fb8693155a255c48389a9307a1b3c73f846908e6269472e4aad88724ecc21a8e7f1cba11a44d2c267020605ac05149a39d861e94563874104262b4c1fb86930d42135c39e8eb90de23afc3c186cb2b4a2692364c1f11d5e28dc761880f1d762b4c1fb869303d61b243d288af0e822b1c55689a3159a1a8426b873d1d721ba437893ef0f063afa566c1f11d5e28dc761880f1d761b243d288af158e339475b8ebb03e23abc2cf859504ce397424c84731ad5268e5668d928d9307c47578ec3101e3aec56983f71d7a364c5668ad113461b22569c6af0d5a3a9c15f8ebe95a31c1c375870b1d7e1e746954acd8ab61f0c6c449a387ee1a4c0f58aad0cc11b260f88eaf146e3b0c4078ebb07ee1a4c2fb855b0bd223fc4d18acb047209147538e5d057e3afc3bf86c908d22b1c45787af1d7211b475b804728d24fb2565d8931cd92b1e2fc85a104725b247534ac1846e0ab2522c473148928de0f88a371d5d2afe2f485950f4a537253ed27b304d28de20b8e8287ef0fdc76049258bf617a40d643f783e20fdc757465d9d6e010475d81f11d5e334c8d0826704a223fc72e99111d4d147e0b68e8287ef201c76143199d8607c44078eae84b3041474141f183e22afc74141f184b23ac40f88ea705763ad41fb85fb0bf20e342d182bd039639e42cf85f7057e141c75f85a12d92157c2b08319062a087c28f865d18ce329c65882430e9e3aec76187ab195919766f483c91d0613ac75c81051775147e6e18efd05d62e8218cceb507ee0d142d085a31d5a0cf41b283191b390966741865d1cba2b1c73f803d03e23a9c1a282bf01fe104475f82591d761a2412198270d5a24244c489250a3e09f675e877f0d95096612982bf03ea17ec2fc855b0b461ae4ad68259057a09f4c098eb7132e0aec34c8eb503963b042b28d5b18fe0f0c6c7465d958e39fc0f88ea7068a168c2ca806b0482053c0bb8bf50cba0954492c3450b42165440d465d9cda090428f8ebd300a241c4658ac71cfe053c51b8e7903e2195615e8ea68a3f219c53e41f1846a156c32a8907119607c434a86930d123adc7608ebb2b5a39b472e803900aa01e403a8469029e58d473f41f183e20b0411a86550a3e3adc0208e79055a3afc16181f08a3f24244c489071196235411a81fb0ab639b401c8ac10a3e3ac414a865d1cba015403c8469089a12e4062465d8ab656b475d86af0cba3dec2fb855b0bd2249232eceb10bf2156c2f48489089a51dc26b8ec11d7a0ac4959451f921226240f882350ab6197428f8e5d2b5a12249f68ebb09ae1abc75e86cb0efe0b0c75f451f80aa147c73f8ac7833a3a0a32ece6d007208d432e8ac1808e012c72e8e7f00aa147a32ec9091312) (ReplayFast.packedGroup 6 0x166c3604d1f906a0e3a644c473134513fe213842909fe028262ec6ff10e131661d3965294c718345314c31986230ba628c69505591f4e30e88310fa621ba3b5c13327111d963b580a10ec918a6314974e9867156cc7a4c078ba650a41c294e929b5171e2e38b26980304fc9d84819a59a20625fcc9d119d52cee02295fb2a26205a593c61d23d2534c9e94b23a49e205a58ad4d3250d093e58a824f0672486c5854b158fda205c40e921b0b3a6232585c7ed264e0d02583c7ed068124d64168183079224d4604424f849e493a580c4a112cd2bf6209841121191fce0c5838c8eeb1dd43f997a48cfb19ac33e87dc91730e1c45c838c873f53e41cf95d480130024b5e4afb8bfe17bcbe44ae996d2146c5b0488d8fd22232573c68b24312b960c2937895c7146c9d74ae1905e22544384add90760e4256cc3ff1282252453acf37250a29d23b8c2990ee12b5e56b8ad921460a4c7cb4ad985320a347d84ad79fa2432c145911c95ab06748d64ad383060eec4da83fc95a3173c3f4889927012b36312976c86b70d6c36e8816959759d49b992ca958f1dfcafb4aad8d1a00ec21a42078d460aacb3084d7155901d603a82072bc52afe55788c6955b0aac8f3922904be126a53ec689048a468251bc055046e01e2507c28b051e3a6a4d2c6632c25268e11f8908932f02ac11b828b14a51efe3e787be930b18842714909805e5d32474c2311f0e41341459030914f1a7412f86e6911f188426f488b8b9e1252157c6a3055e469a3d2c8371072496caae470b8a366204a8e4443afb2110a1fbc3f71e391b2e3868e168d93171432a87d910290d461eb8351302919760c18e34893b127442545298b3a14a499346558d361a649434351857e0d42329c015013d17a6945978b18e9157634186eb287a1b2a2acc7e90b965254294c69910390fde1fb90f28a3f19fc115814289bb497c40397168887487c35394d68813222c3a0430b86b20c2a1fbc2452129037e0a380df03950c862b098b28633599405041e7b0d60c640f38b6d2096606cadc993512e214242988cfb05c60c820f3cb6d03ce64d4adc8d250ca6571a18ccb6d03ce606c234993510860fd418c840486cb062c0ef8619034d0c861e0945313da270c6698d0b0d8e1e343c7874f0e1a347218dc70d111e256a18cc7ed06b2174c0ef91bf141e04fcc8f934912e2048c30c862f0a5227142989303076a09fc05c83df0bee27341a04313905a0ef41fe899f29222522154c44d0ab2112a13ec48927d909662d085a305920b341a0421b8d2623aa108c057019907c691b843883d7168440d40bf92b2235c062407b84c6083a005c00b1d32157c2b0807b03d6092412d82ed1d4e3abc05f831313ee3ab418d8b78817f02fc72e800b1d3207ac1248ea700aa097c75d807b046639b401782ab1d7a0aa42fd85f90abe156c2b0838f06220c5c9d3890d1226254446593d900f23adc23491e683d7002c74c807b055217ec2fc855f0ac207c40f5831306220ca41c641eb80163a6403d82a91d623ab42fc85fb071e07c41558ebd1cda17dc2f4921f1d6e13942638d4703d60d946ab84091d6907ae2f485f7243e13942fd85f9072e35ec0f5887283e3002c74c807b05563af41548eb10bf217a40f88ec110e6211c674800b1d3201ec1558eaf017e39740f9823b048e3a9c75d86b90d3a0afc4cb41f180163a6403d82a90bf617a40f5d7d9035901ee0058e9903d6492405f8e5d00163a640f595151cfe00c4119824904b6097c7538eaf1d76015435781f11d6e11cc03d88c5245a086c18b831b04223ab20f8c00b23d23a620f5c00b1d3216842ca8ec103d607c412d825f103507c600597e71d3107ae0058e990bf617a40f58eaf03e23aec34e95ef035907c673f800b1d3207ac757825b24523adc2b280bf0b4616540f881730ab650320f8c59f0b2a02fc36184991cba3adc23985f70ab617a459d8e83020a39b475c84df098638920f5c0bf1cba39fc018800b1d32156c2d18595068a053c0bb81eb0466092412f8ea71d760154357868531363adc8f38469322d07ae05f8e5d029e002c74c81f30bf217dc2ad859f0b4248a475b856517f208ec1238ea71d761a7415e86b9057e5b2412c8ebf0a0e317462c874f18a102fe0058e992afe002c74c825d017e5f6476085f90bee156c2f482a905563ac44398ebd108e07ac75e8e6d0bee17a475b84e5098e35ea05fc00b1d3217ec2f481f1017e002c74c85a10b2a5984afd82578d4e206a05fc00b1d3255fc0058e99017e17ec2f481f1855206b20f5d45123ce122427140bf808a156c2b0816b025d002e2ad856103e23abc05f800b0cba39fa005c00b07ed00f6023980a80170c840f58287007a0c6475d868911d623fc91680bf03e23abc0058eb704ae3a9c13383191d761abc11c827d2ba639e213ec0bf008e07c413e8eae84af02fc02381f11d5e095c02e851f0135048634482390d5e1b32005c1eb050e00f418c8ebb0d1223ac4838957120a23a447f922d017e07c4757855f0ac2159450c8469024208cc12b8ea7023e002c08593a7204a3ab2090c0a3029a048213ec51f2e4109663d1879b132d02fe0f88eaf088602fc75d42138d5a1b3a05fce5d006609142ae89071196235410981eb050e1b2475c827d1d7e19543cf84691cda096425c80bf015239e407e94de84b3)))) (q (q (ReplayFast.packedGroup 6 0x2fce5ae8bec975b2eb46788dd9078601cc5f94bad96ba31041e48c2c86db5dac5d68cd1169a325c3088c99198e328c1b689809933502c1de8c98992f325c6604bad995a37a42508bad1b9237825d6c3c317593726308975310a2275ca4e8efd1b99332e6658c9f229e0ad46f88ccfa2360a4c7e74c9f993e37246fc8e1e9997333c6654de19b963882667ce030e221c3c72a4ccb9be2453c6658b510e1a2d52665ccad0e1a372c6cd4cad9996381c1dd8de0993f32b466783bd193d37261e183c91b9139566be8ddf253632fa668cca1195e0ef46684dcb87920f0c6e54df187e60ad416182c105760c5c88d916f200243e4aff89b299970f0c1e48dc099930bc44afc1e520d50bc666582f112be0784835495f8e0a257c5efcba717be2f745a9943b1795257e72b8e431be2332472a8611022a257a178c2f11995514e0c1975ca89b0afcc5142f1a2da348417891a797ba2f2c3868bda9a43348472a956f1c89332e6658d2b83d241aa665cccb05ba1d02665cccb20d51b2e3658e00999745b46658d2b1a413966341911e9a570b740f44d21a34e34ac3868d209997332c70c8e59253637caa1ec6670cea1cf2314c82d0c5227a474c4efd9b92370c77e850f312150eea8e811513ad50e61189068a4ef1a8493b51cb850e472c43986ff13f950767de90af0516442a956d069255a40aa93bd2552839469e38787151c853876be89300912f225c93b425784ae469a43cc7f710f1381637a94869c07380c38787111c09380e70e87151c0550c6bc28d56a233430c7e5828b223150764e5873e96031c4458047a187961e8297cd26525f23a625d7d3bf1aa12d765ae8073175d3bf677e8dc2a833106420b906a8bb7144c2df87e50bb5258e28789628bb71d3c22b85daa82353547a3540f8026503a5ebc74f17ad0ce61a28338a81f12bca34517f8c9212528bad17f22ea1924837540d818e5a8a43fc3bb10fd502e30899208c7b00fc31e53f1846e62628cac4ff2ac13abe3f68eae958f1a0c56344378d0e10da3b8c0a90ee113f607e84fc80cb168c032467b884e19ea572c83b23292ab60e78ae494fb00cc53e47e7898e2ab23dfc7e70f7d037e1f580de8a5316bc29445599136156251ac53b146928b6155991293eb00d45164751803627d2065c0cb0ea138362f5954288b318c4706442388461162079c0f701e54fb62e898d2a7cf19bcc4253dd8fae62927bbc23f1eed12c63f584b0a44f226491352af91324aba9d8c23b2aed15b6353856c9f0302b47c052ed8d124bb2931d26310d930de1e4990097e730dc1dd8bf2a70313ac5524a31a3d228c297fc3f10f4949169ea93809ea73d4c002417b82f63a6229fc53f24892a0e54189488ecb12849d8467b8cd219ec3b24ebd884e10a475e47a58f4a4bfa9e5c3bb036d08960a48225067d4f1e25795e6a7834d945bd53b58b7618fa9d8c50b27e14ebe1f98bd9229d4eae8a297a4a74b22646e94ead87823ab28f2c55b23c94c26984887aa713252cc9f5383a57e2e629c0c19107ca62dca334a158ab6285430d9371a3e24f9a9b6d55b30e54d7e28a8d72a6bb140405053558a3a58ca99bc71130dd412e386904a95831a4c5605315851a45b2980c9cb0e794b6e1ef9060a5ab0d6409f92daa5370f0c94d52b38a2e4cda19ec37306ee0cf285bd0b71a751d963b2842929c20282956c2991ef94a561ac9294a55317dc27252958fda174cc2b8ec0a5171fb4c4452878c42521293dcb79277e2d1a933c3bd2ff905e609e807d02f13ade1a48eb6a4bb1924270525b89c2138c21e940a860f1fb41835257a7961e3a919c61505621394271853523cd48ae15b911a90836184420521dac6246ba4bec97d0ad5486634b90549ccf1fb409f83591cce0cf239bc6c708f91c9e39b8726a4271854900c523270d46de3508496a35746f4188519587d206441c851799cf2334a09cc3590142174c44c87e90c661b844058453255e157c09c830ca2e705b48354139803a04e4a4f491d923a5e62435d5ab0c2e1f5443551458ef2028492d511da5625162880d6a9169142de1a38ce4a117040c2705073877e04dc0db4dd38c664d1c9a4964507da4f1c7604dcf9b9e37c46e78dd31b9e144c6f1504faf8e4c54bfe4e4981c23922826c53d25a9412e28d878a91df0d244779502a0871f04b6b50258e1a1e227ccc82d2c5116464a2859126bd257e4eb8dfc91e323c44af4f918ba20254b594f85827a05e27bdc7e91eb356acad84f55adf2153a79cc5fd0bfe0e2a773c5eb0bfa21ba761c3bd072e1f22760c3590fda536a75fc5ed0bfa137a0cac0952d010356257819501aa4aa212bc69d04ad3af628380a09d772a0c4f04bd78a2a2f5a75cc7e911253ade1e085bd07fa4afc2eb97ec9d6b07748354eb1839a41aa757c13f06b25b121b7c5cb06dd1f26411860b0b7a1d14bcc833b131a263c3f087e31e6e246443e8dfd0d161bac3e44ead9e420d249ae4ea7828e4e5a45bc8b71d4e42fc14d8f9c9d4f0a5c14c8fc6916f3f8c86d829522c5176ea1885db116d258e3a788230c221c34250989112c6275cbad4e99879261ca0eac4b70c0504ee2e681d5027605ca741c1f703f2499a73fd3711e1d39e67a390c7048a459a736c38510d939761a68c0e82a316f40a84e35814218c4a684e25ae16544c4364d2580aa1abcaa2459b8b32) (q (ReplayFast.packedGroup 6 0x13e480084fb057a0b1422c90f922de20f441f831d0dba34f43bf916689f35f6c0c580c709f2116441e883f0dba20742d5850705722e541c344f989d208cc2fe84f9071a45bc15986eb21f22a94aec877f121a459c480826b04be3d1c178d805218d03be16082c305760ad4800916f21f2446c37795d9015a5f12068c69b26e606b2004c0d1168203bc068819503161b2cc3283e1028e4c44bed867b05ca0bc416f97db062e0d8c76c8edb057a0adc87c911b0fda1b842e7881522ce4e549248e69218e1a0434f8239262a0022365c0ef01a206541748d5d07ca453c8e78d3b07823652077c0d1032a03bc73281cf1c7e27ea0dac26704b609a41288f47218e459c87c86890d5e4fc2077c19501a24dfc0da89fb03160f940788279237a22e2068c19501a20bac0774467983a0d2469d43cb898a130c64c43aba32a119a077c18b1db23b6c8e782e91a5632041d5914f2fb60f2c09f8eaf0fda0d642e993472c8a03ba1d5c2df0efa0d8c16082c3056a0aec800916f223643e405686ef0d6209dc490893f0eae13ac5e58b7522c21e9c8b694730e2a2f72077c38d26761b648f840e9a3b6298a068c0d1032a0b740da40d1832a06d413c96d313f6062c16d8d2b0d96453cbed956701a203a407782bd07560f2c09f8359160d0eae52b892b035903460da86cb29ea17f413c818b0756453c16d911b2da627ec274828706c64004b7c80ad29f20afc48f90f911be015c06883cb2f02399a1e5cdbd1c360f2c6d346cb836a0b6c13c911b13f613a4143818b06c60b0416182bb200245bcb7c90f9015a53e435886ef0bfa015c5ae891b12422f041c780d1242a24fc17e821d0eb20c941a38d5c836b3b6476d8b6f0d9506560ca8b57032a2d040ca81b5174e2cc41f5914f05d22ed46ca83bd1a992cc65d38195167a2cc483581d11ab92cf6758819485e32cf405182f11e8d2e9e0ca80a503692d7637788dd11b6485418f95d104e608cc5adc28705f506d60ca81b516af074c8354b4b9c4e38bc28c8e3c836b06d44fd8b41032906d60ca81b51683073c83544858a322f2a0dac1b5090a03c48c697cf1aba2cc660e8ba71b2a20b49c141b5830a06d24fdcbdb0a9e45845e88bca890b0744835436d846e43e20cac19506da12124dcc961186d23d61a496e4890b1d5430c95c725e2253447a8485137227ecc9880a31e8e2cc45a08ba300e62d6a5a0c33316670d345ac4b3196624a6c5a049fb8c32253497895c732622d5a4dcc619129a4bc4ae3993101463d1c5948b4f00e62d0a47ac485275e31245ef44858eaa18644a692f12b8e1df443b876922de2d944fd848513f61da45b283b728b645bc43b877d166626e411986e322ce287c356855d0f822e84b0d88f5123221346b049fb8ed22d941db85cb0c8a2d345a580a10ed227ec5a8945b2c76415ca3087c1068a0ff44a18919246a2d524dcc0a316ba3d1a3aac2eb170d12161db82c1056a0aec1ff9001223643e44a08057015a1bbc35892050eaa26e44db9215063e0874a23827686db0ba40ca42f1978601cc5b3419585e206541b68485320e30d462f8b2d16f632c60998c2898bf641c5be4c4987e657848a74c35b20e2d1a614c18327952f7e65883f319160f1c8a7448587a632046fa8c1d1aba35340998183036d0f4e98e82c328b50db64af836d07a6121225dd3bf1a790f4e1e9914f2e123202242d06b03c232046ca8d4d277e2e621aac3d306a61072114c2bf21f10656ae38194801b0034301419589763ad41788ed91db618942e981951bea453c1f9813f269259143f68ec1268e0d642d887cf0faa542c1c2935b10e2272c0c4920706aa0cfc3738229090a24ac8f141958ba63b6476d8cab193a33341de914f07e604fc760934716a61f54a85819503b646fa25dd5c705e218942e9945b0fd220bc438886f2b561f3c555914486db5304178c36d05e2571c5ef81db1f9e06940938d770fd2174c25d916d098a131c8b09159103e411a5efd1a722da12ee2e98f7a86db0bc4ae3836d03b641aa1b6cbdf17b50bc683582f106da07940f08b5285e30db417884bb20d51b2e3a08d2122d912ee0f281e117ba07845ed81e1174e078476b8bcb0c221c34a8e916d13ae52743f495b12b561a84bd69159097645821b6d06b0d960db40f18c808d9741ac365836d05e2078c6248cc7186a318462f83bb12b6453c4eb920507da30a2663cd91198e37cc1dd8333229e0d241f68dba998f1c348b68cad0fd256c434f86a12b564564ab985cf2e7e37aa624cddd18920eec199914f06920fb46d84cad92b653ac93c46cb86da1b2c64b8caa8d970db41788c971dae380470b8e191b8e1b2c308951d22da275c3f4949d2b621a847e784bf22b10db61788d2b195a331c6418d2b18f60db46424cc7998e33241dd8d4e9993353c8a78c1f06660d246644cc7998e0db45c54cc987da34f2663ccc707762e92663d14f174a2cdc199834907da2e4a656cd2b1aae32b45db4cc1977e15348b04cad97720db6386916d0fd2172c7ac42f185e20db4651c1e320d532668b6977b22b1325e2e5899a86db33241b682f098830ef45a54c2d969a2eec5f9c3c917412eb63088dfc96af028c7a38b5d16650db6665916d0e820a1c6f8836d193e453a1b6d16d2e76446c3a082870c323b5c16c8df1229e0db40518f47175a2fcc5a583bd16ad) (ReplayFast.packedGroup 6 0x407415e9141226e43e40a793b111c65ee233dc2ab0cf515762408f471f9e00ec03b846922da1a3426387e712ae25644d488d7119a1574143829322360acc87c989f22ce08fc35796990d9a40043bf82cf22dd19ee215989f092d157693f80c3200202ac91544819e8e3f3c01d807708d2431c34a855d22da07bc2d591610f4e1204145911b2c820acc34b90f922ce39e4484448183de002431b848122ce29f447f89072496235493f900109fa0adc8b795db223512060f78ed91db602ec46992252b8208cc11b824121f2450435c8065100612022d5c4c32b8515768638f470076131c3f382990eee256411b88d721f249fc2abc2bd2001152e143970a81f303e404f42658d6609949b4452980a6033a0dac6cb0a365bca03bcfcf00ee06d429487a30f4e07bc8b39161323610cc8ac4529836a1df403b8fcf001218dc8b6852922c2040c3d6879f0a96459c8b786eb0aba431c2ab9159008e5b1c9e480a304ce52922aec25d008a028c04f805f00b2141c2f585ff0356059c0d645579f9e5e4c12182332282028c2a4c16d02d60692294d16d0a1216ac29482f301ee4004054854922ce1ec415f90f90866456492c90c704721dc2219c46d086515263cd959b2bf645bc8ac90c700761a3414c84fa8a5316ac8b6852922ce2ef4236915924b2011cb6390c701460a641778b728a5316ac3cd959b22de456401d868d09f60a1c14c95fb218d13ee062923d309506d603b8fcf001218dc12891611c6216ac0da916d0d9607bc07f80f7034a0f2c02190c72942456434a95c308da459c13586970e42632c28242518206154a0dac0771f9e0024262867b0d9501de7e78077036a45b417582508867130c1b6c6872b8509467a387a722c21e8c8b38475177a130c8ac92591cf20b945af41b58efa3d1c0048637036a45843d6879f22ce45bc12884e90a960bcc17b80fd200202a41b6915924b213ea1b6c683098e62a2128c6eb22ce1ab47a3825122b249648638e790532155c77688fe84a31ab434184731ef24f620dac4c5036a0bac5de41b5898a1df4017847508de459c8ac879b24b245bc86386eb05321a3c90740779e8e3f3c0048637036a01dc8b3836d22c2154c08280fd034a400402982512eb24562128c3cb1e8e11cc12843cb834a0aacb8e95150c4a59f2128cf471f9e3b6476d90c704a2585c143828b0e82446c5b786252cf6180468a436d9f9e06d40f7807722ce3d1c00485091c6211d41b6851b09860f2c5e291590c3e496435094a126e606b412881af0bfe33d407d850305da50fa1b6c475005e38a405e878311a645bc91289533232456492c86a1218e50fc1438a7c83df02ac054852880ef3d1c01780090c6e1a5cb209055223643e4055805500ee45842a9854901fa13a480080cf11b6234493f82870516269445390c680ef1a5cb20911b001201dc28d851709862f148ac9259218e09441458cf505da346a03bcf470d2e415487c80552c82446c05581ef005e002405e88d3119e254c46486cb00ee456492c977b2942431c12881af0516633407d900080ef3d1c210846f086622c421a807900ee04643488251203a45c41559514836b3d1c7e7800922da1d640da855d22c106d68b684c5036a459c3c284751c5106d60048e310a1245b40da836d050e0a6414990c72236229c15b92212a0d0db6262802f018a234c912895313ea456492c869b218e4154347836d2b7d06d68b684c500120d8ca3981b5107a14742378d2322b20a6492c90c6907b3464714870f1c5506d68b684c5005e0a1c0da80c5053e234c863922512a61a3cadf89f5046e456487c869b20a91d6631b855322c21314365cbcd0a3a2ef233dc0ff20d516ae26284c322da646c8ac455d820a41aa294d22b200113ee863829922f10e1e26284c722c20bc6244915884ef0af487c42519e8e431c73c82370d2e415487c41b5a23645b414380ab05623edc92c891f22b223542638afe832b0b3c80040ef863a5752068c31d274d00260048ca300120654077825101a21e9ca7240d185be571c30c894d01463d1c3be818b06c645b4178838721f20af415f82b3200245bc88d80ad0dd609dc49088bf01a248a40da40d18efa431c73c868f051a1eb4068871b22c213048ac4387846e431cbf381ac85e33d1c6698ccf19a61df415982b7057243e4800916f0dd65764552890d09d624048b087ad22ce40cc8ac922905e10946128895f05f5094613c911b050e0d8c12882ab1f9e431c0558039116609ba128d11b050e571c8b6898b1236247c912895311aa094423482b11f9e1f9c90f915884a30a1c0518f4704a2431c347803311d5094614392591f9e4564055802f098e030a077c2e501dd06d68ac897b1f9d03be004819505c203bc16c8ed91db62dbc67f87411c0645b2077c2330c320d8c07781b5198252b476d8ed903160944660914f05b22dbc3a0916d04661b948b384fb22de0ae48fa83870cde2e5227dc77f0d5a34f41e0855c84a320ecbb441b5afb60b6476c8edb16de1d048b68a810316094410f81b52a122c2c44185291cd106d618b825b036a13e6863845985323f3a128ced91db60b645b7874122da08cc30c85cb29ca1164128826904b6099c87c9167218e3d1c34181ed00aa447c486877f120245bc53e82b91c211166bed914f05b23b6476d8b6f0e8245b4540818b2282))) (q (ReplayFast.packedGroup 6 0xb1415c9001223602a414995f9123e2354918803b05e209da27ec0a722da09948b38fcf057e43e435782bf21f20b1480082b922361bb41498bc0890309948b380c321f200247e7802f0972120480080a9017a234c90a81ec89030b14053446b948a4562132d16d014e00243cd86b31f9e10e44538265014e0ae488d82930156002425c802f08d510e60048fcf22da12e4863829906da62f488d436d8572029a132cf4704ca1234270421580aa0b048a7831d0429030e15f80a7801212e48b780a7018610cc7a3843922ce0db487c823f1f9e07bc01784812bc513ee01784fa86db10e48b380a7018610cc1558009097209249148fcf22b25ec40f7836c8873029c06182ab313d030e86380c30872400415b95828873431c21c916709fa43e411c868922de3f3c01c82ac89fb431c27e80c28873030c86384392b05153e34a8041046e015423796372ba110e600480a7218e10e406184fd21f21e8c8b784b9056e400402b8fcf03de00e405e88d3119e485446c95d9019e628c11b84e909d63d1c8b081030922583c40984170e9113f6159958289f3155ca8d95be81e7002425c8a7d09f2241a061d0c722de002425c80c301e513e646a85571f9d030e05390c722de002425c82b720020acc87c80571f9e07bc01c80c311a6233c46c84f922b2135c8b084eb019d13e691297b28873029c8b7800909720a1c15180f39f9e446c0f786ef3172155a053c0a701e60a1cabf84f922d903ce053828722de45b40798ccf1e8e002425c82b321f2627c8b3823f1f9e00bc15b9001015213ea079cf47218e03cc87c916f046e45b4053828d223600cc34782b7055a4002079d16d014e431c14682b32235029e8b7916d0dd6002425c84fd22ce1ab43bf8ac7135a26bc925898712a6153c2ae8f4704ba011421c911b1366576c3ab9001014e13a4079443984ba344c14f86a70d5245c48ac84392fce40722aed16f001212e456389b111aa26b4916855d03da43e22aec00909720acc88d8fcf015600bc061454fa2de002425c8ac7135a492c91690c70a9e446c4d99001057a43e411c91768aaf00e494b454f801212e456389af244a431c15990f90472624c7e744fda2da13f4a088fcf001212e4017854f04be0a7c92744fda2da002425c90c71f9e00e427e854fb176446a235c46b018513f6863800922de45b427e8f471f9e00e413584b9056643e415b900101522384061916111a6040c24892250146624cc51816b0c86407227ed0c70d1e45bc2a7911b09fa00cc34782bd0d95153e34782b309fb43e411b95fc8433000410c44fbabb21206bb780bc81f3016407c42658922099223fc02f01522afcb4c43cb806657ac53e438794c234f213bc0a3013e017487c823d04ed09963cc826484ef45cc8a0425180a6588c03c4121ab2a55e205fc793287d01de3d6849104a101962c28bcc801302fc8ac80090d42019413b80bf22b20194acd916700ee12248b080090d4211a47e790c702420a1c1458f03223645bc15b878320020acc97690f8824302fc8ac80652b36459c004803d0c3e011c21286891f9e00e40f780bb11a648948d082430472450487c81f500ba478451581aa80cb02fc8ac806500120aac8f44065817e456400480771f9e3d1c350846900ca431c7a3828705163c0c88d916f0dee0adcb20800720021df48b38e790d121ab4b4c95410d9901967e781ef218e00bc05d88d3119e4894464924b14fa459c0329001057a28dc87c40658f46590488d90c71f9e5a644d9823700c9002605f915900ee11a47e7916d00121224acd83870242097490f419581561bb480e871b006e48fa090d16722da45843c28fcf218e048487c81950aad048611c81212aa6624a0cac29900721a0c3b884fb04720196114916e801345b403b80bf22b23f3c03296ff017e45647e7807700ca3d1c23480090c6e06548b0848722ce1a0c1e5900109fa45bc3bf8f7721f2092490f43cb817e4564354804d1f9e00bc03b846924fe234c4649699046649420cac0bf22b23f3c03b80650d5201347a3802f08d2131406288d31192494411982492d16015487c4065a18e0a647a3802f08d2002431b806522c2121c8b38e7914fa241c46a927f200213f48b7877f2aa9019686382990d1e3d1c0178ed91db6131427d80c522de234c91291a1046639e411b944d0d6643e4032880308fd02fe05f83cb032a45b4219c6a304ef0aacb304195817e0f2c03b84691f9e0e1c0ca91610922459cb8f87e712ae26c434680090c6e120456380a922de13f48004195832a0a1c14995fb2236459c15b9001015210ca0cac7e712ae26c43468481309602ac054916f032a446a05fcfcf00ee0f2c05f916d218e002431b8ed91db607bc13b82870516446c37b800722ce10cc8b081030f4e120c2ae854e84ef3f3c03b83cb017e45b40f790c70d2a11a400486371db23b6c24084c322c2040c3d384830922153c8b3855d223619ec8b787590eee08e413b47778dde49b41014759a2de1a547e7803b0d9740044d9891b244a23aa33dc4fd057e400487c8239319a23fc101455d85465cec5b782b91492133a240c03b246e10d205fd0c7007611a41c387e7053202fa1e5cf471f9e00ec03b80090c6e3b6476d84810aba0aac3518f030cf61e9cb8e873f079618945b786f30dea04144e5886f0a9e065c516921b2df2) (q (ReplayFast.packedGroup 6 0x34e24f4cb7f16f22e045c285b72d3610b45cb89e8958f0e4c56349bd958e2e2435f817113792b1e0ef86bf94ae2de20ebc13b10860fd41da81d709ea0b7409d81d70726295c9748b7883af075c1fa813b10860ed41c98ac712e2077c8df86bf2b7214c443b8bd9161e2cc4b4d884113d22464a8e82ed19bd2cc669a940b1a6d1afe563813b03be46fc2e5817103ae0e4c4de97a1164a31d463986bf18f52c965808b7a8d7f5a6c35f895a937b2d1c5c1940b137a4dac5c049bd96fe2de45c284570aaa16dc4de4ac783ae04ec2e5861907262b1c7bf8b07155214c458796a7164331f4a058c7a961f3524a058d46960f0e04bd08b7b168e2c0661b89192a3a2e0257fc91917592b1e09d81e316f65a9c5a3438196f62e0c2c489ef07022cb46048b4694af208c95f8b2c82e35a94094880702e1292664193bf1a9d075e1fa813b10860ed416e81d691fb295c60f41d791522e220e1c3e715b904ee45181c30c3261ac45481d702764e8c8c681270246639447e8b2528c923f6c3586192746639409d8123024e077c8c685cd289625c428488fd018e0edc1a2839307f62504ba4946501e22c3a47ec13b0246049c8c68b2128c9075e0e188a930d6365c6cd81df237e25c4284839311fa062c1d49935154a075c1a28171022e04a464285252b7247fc2988a491b7236cc6d78b011b6d14965ce83ff280225020ebcaa512e214240ef86190a4a0fecadc91ff0a6256840eb4aa587820f0c64741d79286075c3a78e411c664e74725452596aa0f0c1fd8525128123f60ef91bf190a23f45d78b9c91fb25c4adc91ff0a6223f4524cd851af660046b748fd9b4636dc6d992f91b5d07661fe8941022a50046d141c39146292445488fd0386365c44d81d883af25044a381591e6e270cb658e411c56075c6d941d983a6399453e98ed03b129f61a48d3e83b30e4c2018be5128218640e98f7f0a125a8c06380f103b1298e7bf85092d3e50344a081d9ae922f520e1c8fd1492298c44d8619030a074c1c98a7d23fe070c0ec98e9154a38ec2df81a7022e23bc5634aa587262a9457f8941327e0ff41a48ce9281234fa57fc1591e6e16246eb92651bbd29f61c98a7c958f4ba46df4abf850e0ed2552cde7105a4afc9748db694fb2f94516cbab105a4afc5164a6391fa292445483931bee226c72d882d14af4afc9748d3c91fb226c5248a5711fa366c1d499351152172c1c98b8b03c62aa4c4785310e82321409983c330ba06dc3a785e51c824afc3888db707be41c247ecd9b0b96292452b861914c63dfc5c591ff155214c46a883bd11fa32e465f936d198923f693c88fd13e216246c24a6383c62e2a52bc8a91b2d29264518c20946f18ac3f294152d3528b69748b9c945718446ba497d8c1e25f24d8c9b1051a0a2c7f34a0fa25e3ee414c90aa9363437c1498fa08cf719ec4d8406580ca2f6a503cffd05163fda4d6c9ad1de510de01a84368a1738c471c8e430a16393a4fdc625030e180a088c111061920661c288189363456c79f847322a126be7118b4a935b3c9c1458f0e9317445414590be930f188ca13497b830a640a4afc42708524d724acc01b29cd255e31294ee927f59ecada972c9243004c228483d8c4a20f40d249098c4a52fc43748d78016283c73748d18f9e498a466c69f30b122fe0c2967a917342fc7e3828b222922ce85c910f05163f0243ad0451ef909de0218276907b06b40c281e8901312449be47fb8b5e60723f3d1132b163f123d8c82f2a8d1e7e07d90688f370414834479980b6471a3cac7fb10124dbc114479380aa5a2a3bbc5ed10e91d4e3f4875328b11dc62f694228eb317bca3c474989ca3d52390c551140e154a38dc04903491b2e31197b48d5b1ab499090e68d5b1ab411b98a1215d1ab678782351e6919ee33d915308ea3cf233dc46d08de3d02321c643217e3c3c12390ae8c87190c12082431e81190e89e82451e69155ebf3841703490fde2ab83f68b0b3ffc7b582991fed157614c8fc08aaf155c11c823f1e1d155e85f8f41046e43ca27ed15d217a0a647e2416f82de05842d844fb8cde63720b4c16903d1120631a96ae88d74f548e84439a7aa072a062c9531431030605484fa8007030400180c486db1fb41b042f183c654ba13bd38b0135099643697d928c508a604f80a30ba6629a0f7c6eb27010656925917681e71ab435890f2818705b483440bd88d2113a053c14f2f7100260538195018610cc1558f47313e459c004823f04510026053819501860aacc4f916708663d1c00484b91f9e07bc01782bf21f2015407984d722c211d405e976300f103ce00484b9014e065406182ab08663d1cc4f9167057e11ac87c40c3814e065400484b9218e030c11980f31e8e0afc87c823922ce1c84234848d22b20db40208695086a446c4ac88d71f9e0856145855681e7431c11b82288187431c0ca80a7001212e40618f4706da446c7e780390516155c46992252342080c344915922ce09ac24687208187431c05381950f2a002425c80c321f201541b6911b1f9e0a2c2ab80f311a6233c8b392151192633434b86b32d1640042348215233a45020cac009097245b413291670d063f3c21c84fd046612047a3827722c213843c286a92452344cb9b8287032a446a13bc0a709023d1c21c804509fa08cc004916d04ca459c7e784b90206) (ReplayFast.packedGroup 6 0x2d1c09981d716d907665c68381171105ae012853b29ca148c5c580250b9661c45c6816b171105762e587e9004a20bc435945b12520664a7281d9014218bca2091452506157c0ae41d98c2a009431781d883d70fb43d241d98a4612acac286510b2a066442e920082d70e4c4f4416597b20f1a0aec4d110b9017e1de8f98804b017c01288ad16f904ee4ec8ba08167183c515402580be009204ec3ad1909023e3178590804b226c012405b8b8247bc02d809c804b00945c6405f83c6186402f813a804b04ec012861903c6017e0818f7e804b228c456808f076a0b6402f82d511520094047813b072618bc30c85cd03be5a7c05997a103d6057443b8bd9190a07645ce834719d1057643b8bd9164a31d4639884118c902ce3f6813f269210141ac83652e86066cafa8e8b064208a2047c05f03be1864012969f0b9a5e8445482d512e204ec1c9818b075256843a0827d011e079c2358b890e1e283c4eb8f372d362c3a047c05f004a04ec0ef86192d3e1492012c8ad11520b5402f89710b9a04ec3178393014200942a680850922120c059808f02d605740cd83b502ca2e2c0f58b25164105963f69349103616c4495922f0bee27dc94582d12bcd023e059805f12e204ec45480250a9a1224acb8483092202140478469014222b443b82d503be1734317840517b20fcc0b2947b103619f40ef930482cb059440088070b623b7c1908e811dba3b1c3db863c8167017c4b8813b115200942a68099115a0ea417d402590ee22a416a805f004a02ca0f5ca491a7902ce0ef936b115a25c42e68619027618bc1da81eb0086066c094812301660fcc1ba816b07060a8416c95f5315e0b5c1c885372552629a1c8c5a10fd647d21bad36b05b203e2059c15d02d6010c05087ed269218a40598365278e00aa1b2c05d13ee629a059c0432b9203e416880b31d1627dc114c6030f7a5cca0f5c1df26d6173430c813b0c5e069c2fd85ff07060b64272804704522004a47402580be25c40ef818b2b420ea405088ad1152173430c813b0c5e079c5c4836502d600941b9837507220bec13582c30582020c0f589b10e9e2a8cc1b892a83d750f4268920903d6180a1c8c04303e6648c49a80833159009602f88a901421afc45688770752079c09d81df26d614941c982d512e2062cad088fd06ca05ac2e686190c5e009417d957f04d6094c041839115ae07dc13f892a87233794a1e84d12412206c2d0860323ea0dfc16b402583be4dac29281e71046062c05085cd0c3218bc02c95c90026009413f80b31f3e4c141af98c3072217e447e893515ae26f43ef9308926b47a4b8584e491fb0f0c1e08c728d7f017c0ef936b05aa04ec1c9846b0a4b1fb409f840506b2010cc1d446b954a149464242d589ea017e235805f17160b5460896a717d1164629a972685ab2e2c41188a90b9611ac02f813b00d60e4c95f81710b220d141a68b4717122dec5bc8b59126a0e045838b010fda0bf432484ab25223a2c2d682d488d71afc09d861903a611aca16969f26d60e4c47e8a5728562cc247ec82311f91afe02f8393145a308202fc05f07522db202fcb8b11520e4c02f83c3165a04cc0eb8b8880bf2d1c1c986bf03a604ec30c846b285a61e41c98d9700be29f4610405f80be298c1fd405f878234fa02dc05b00be47ea235c18508d600849fd446b830a4fec4ac8011003e01642354591a6a60ff42c8899e941f208ca8c8b5c93b32d34a1d8bb08c533004bcf41d5830618a209dca0f1146243c09d8d6116e627648ff813b121e078c44d88a90c323dfc284853107262d5c5ba870d05ba18643178cff076a1d04518818b03a92dd65b9813b121e355a5abcd611aae2d5c6b18d551ab22aa44e94b579c2a208c5ab4b7393b22dbe0f18b5f8c3214f47bf4b579c2a35d45ab8e0896bb37f43078d7496af1d3cc8e8b4a8e9718aca4c46618e961982507c13b1152243c6af49b19362283a59ed221050a1394332946c83ab23a474a81d495531d3c6ac4a5598ce33cc67643c7878e580c6d547f18fe238824ecc90f02762df24ded03727d64c024b3c55b1c3923e65f98b4c8fe3372c65743c791f20f1a167c2cf2a9d05ee0bd8c088e2f155438b43c7878e322a0ebc70f2e7206dc2ec89d882e30f0c620413b94aa47fc0f181d70c3204ec454862f0726226c2e58a171b322af47bf8d71155214242988d7d1b0e184438684a108ae05c46118b3d190e06148fe81a7022e259c6c78aad2db6036490683b7028e35041a496e307f61f044a19573085626f20b8c1710fe12cf66cc8d7d0e1a210c6568d5303160ea468787411d2a3c240ea807311d233ac8f4825f321d29560eb889b171926f64b289192f1d07561bf81d483af04ec45483930b96075c1d489bd03c6623c5548531167a29548df93b716612956c758b210786295259ec5cb1552208c6858d792a32275c4f18f3712965a6c69e990519060f0c1ff49bd83ae04ec1c989bd0d7f074c27a8e650d7d26f64de8b4116792d2e3868bac9683077c8df4b3d872622a409d81d707522b1e5c48b4716da2cb41e1870f02660ffc0db89430bb2616a4f4c82313d1295641183ff2c5225044a1874f240a246463e8d0518324d8c38785d91bf927a65a38b83078629524dec1d7031604ec45485cb0c320e4c4de8ac72d3e5e8435f817113d12c3e6998d35279a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x438414890ac8fef0a2414b91308ce704a4b4b46719eba08dc882453f9bf63572117c7f70ce619c43ce87ab0a7e00ac117974694af12bc4c24a498fee19bc1a0833f06e25cca523c1050c9229fa51ac23f1f1d28c67628ea4945b28b47b3829b1ff528b614b82951edd28ae5158297052a3e1a515cf75053640c2507d1e9162921d6822958110e9280615c82b71d7927ee81a908d05323e324f4c60b1046120c42548978fda04fc44b94bd1d81278e2f597cc93b7143c3ad874f137e1e1a242c425253e02820dac1b5178612145ed4265855609924ecd69d25ca0c3a4e7ccd718ca4efc66c495992b22dea4ded35b2a9126e62eb87a08a3f634428f4119a7ea2e7a007c11b0232003a4d8c51b2991247648e8f00935f43ac792824121391276386849d2af11fae33786d50fd6620a316c62d28a6586a4d5c6d527d1267e04397108107020c7c245078a0e16b423189aa8a0f475428385ff0871266e3f585cf2655260611a8f1a832720ec0c9838c92b71824c2147638e4a46e4966876292b349ec5c649358a362e0248ec12904e22e6c8f0430da4fa5484186446188ba11842a649038b7215aa47ecfe9108e3faa47cc11700dd23c6b748902915b018c98948818b7a04cc9c295568ae716f409985732aad1db63b68b4a90d721e496c483f98ea31cc2918c868ca7007432947ef9b32500469e47bf87c25f6a3dec5172ad918ee31d851d0d8e5f7a3dbc40d28311e4677c8fbf048e3f922bec42b139d02fe05f857d0e1514963c8851b0a491e466258515188d1db628d8eba8bdf17bc96944f3905e2254a2d886f0f22205a167c4f3059e633a3adc50f2cfd05c60b888f88b5711bc2d54703804a5b52285c9af0a151afe2b089fa8cfb00bc93f465186b24a2a327c0251401191641887be82731b4409c4521946a1482314d66724b5093e1a9824e89bb0fb426e46158cf238322f3c3bd108105760ae92328b4308fc69245959142301a2c8c7eb27cd081e10394508aef0aac57d45598dba206a078c0f101425192297c83f294d14962868c54878f0f0c1e34523a7b64d2a277c185039e069a0dec5b70379127e2db83c91046183c0dec1370fca155431581bd1101120e4eb8a7513c111ae7dd8299215906f609b8555030616dc22b85930bce23dc27781bc88470ffc1e3c941148e481479b85d90bae59621c8ca0312920ffa1c1c84d0f824c9a1c0c3492c410a0e141870286eb07dc90889aa86cb181c3879829235d0bee305891c8453182c11442f18a3a1b1c211847685af276ca6441eb83d60c1c05042a1b02e16b47244229a88a55620ccc70525e904ee3058c910a2a53f2074c41320a102fe3088980816708c48464025921e02cc1d9813b02ba20bc30c802505ae03a42e587e929ca325c494945b10d615340cc80bf0eda1dcc71a9283140a0e12074d34d027502ce0ae802504520b5c2e580b31aae03a409d8f7b1ac2357c38687e90b9629346ad9431231508a60128c9702ba539407482d70a9a172c09d8619275a06743f486c90aee4b2cb9584250fa2005ca51945916ca44742fe84610582141a059c2a102ba0bec05982f102761fa401282d70b96293464b94e501d215347bd86192b8e08a41b2870d1fd23b948c58b91097e30c44ad969113ad0d9601295c7183d0c1e3bc975684530a84012815d04510a8601285cb027661c464b839314120a8217dc025192e2e2a178c15d004a172cc3882d7190a04ec3f48a4d01d23dec63d8c830e1a62d48c542d7804a325c5be8619004a5dac05085cb027661c464b95c707262cb4150cb470d560a82168c267103903a60128c9716fa04ec32280a1004a18644a693ad033a172c3f495c702ba03a436492cb2e561f4400b84530eb61fbc40e927105de42a2074c0250276325ca728619129a05742e5987117022dfcae38393170a191405087e9140a0b44c4e9755143e53dc1a287c101d20ff209dc90f0275076698891aa8277172c012899b171a04ec494819d03320ecc1d685cb004a61c4ae381d916fa15e45c2860d108664d49f085090b960094317839302e20b5c5c4871107fe250c4a3896513861e3c36182f107e63b8480f918110ce21748c2849f30190bc63f6881d06ae0bea16bc579170a4f84997852f05ae2cb430685550b7218ac5a38b8316fe2dec5bc95370306128422b882d0fca179a16bd3e1265e14bcc9882d1965a2d1c5c18b7f16b204cc216834d00e60b42053c031014d03a60748942827704ec01295c716590b462df88f12fa504ee0ec85cb02ba00941c9987105a20b5c178813b17750bc65c58b89168e32b45bd42d785a22df45c683a9004a172cc38814d07262b1c5c542d1971a2df401294e50a5e18642e5864f033a61c41c982d107522e2c0b8861105e22e1496587c1060a0bbc4f1894b05ad0bc641186110c5615545a38b8316f6060c25089b885af2ccc1fe42d587862d1a168cb8b10464afc5bc8b4716da64c41e1813316b20d34ba5413b977204ec5db427d84723c92114d5c7182d07660ae8b8082d71fb409f8359060e0f7c44b834082bb0094ae3802505e2243c5be8b2d004a172cc3894e50a4614ec0b583ad03b228140ae416b82d60094a72852301420e4c114827d054328145bd8333068a0d242ac81eb16f109f601285cb30e22d1a114c0250b9661c429d839331f60ea41db8b8b1712) (q (ReplayFast.packedGroup 6 0x79c3da8117059d09660ed81e7235e264c4e189991296050442187c1059e51740938c6b0fd24ce42e98cff04b2536c0bc889923c2342cb4294ab1a061d04834851b15f509661ac835f19f6096466942cf83b6069212cc3bf267d06be0ed81af31b107065fd803180e2343c01882cf03ce16f4384835503821814312863f1326270c686977d0e8e079c68197b72096342a0e0c2cf03160d8c0e0883b00620f8c0a68e3504b2006c00989f92d9a490212cc2cf0316079c1aa80312efa0f8cb9293310b7a1bec2ad82591a0e0d148d78991259e532c99a43558316018cb4242cf80620b3c67f8141286a22741aa44f3905e2254c9c42cf99fa0b3c01881e709e63434c708709028113ce67e80710cc2343c1a2803103ce1c240998917240a26348d7933d09e5198667e82cf00620504330870998d64a345b6466183ce04cc95a8917022e48144c691af0cc11b5e4ca9798871f1b5ca1042cf859e0eec67e42cf876e00c45b68ea718d500c65b6803119f506a60e782ce8063214c67f81e7069200c48d78999129606a41df8400838307e40fb8a7310760e3a0d4c1410303227c635411f830a642a018c85319fe0d2409a814103ce16f4683861f038200c40c281cf0352045c0aa92cf13225e6431f8d0d0c12593c53c8a74806331ac683885319fe0d2409a81e70b7a0efc2d489ff02ae00c43848d0d2f3233544c6818102fe481408f97e311c6014c5348a6d11611c260f3885319fe0d241df83aba68227fa0e0c61f0282214c67f81e70b7a0704a818117035a05f40c581850e120efc66a83aa8e13214c67f81e718da608c1d5c5791a1907060f388ed259e48144c897990c7e34342ec8f33236607040e788be8383079c51d8c71042e24cc63741419a1e01c65b6814118d6079c0388d0d0c1652d41d58cfc80e3070403886618af2341a1d5c1c100e2341c30f81e70316547c67f83c3075615e468685c5254a1f043a2839317f6076c0d443ab838201c468385791a1a07040388d070c3e547c67f83c303ce062c5348a6d30421f220e3c8350fae56bc4398743294107060388d0702522fec0e381c100e2341c094811703ce27fc1738cff12d258520e3c14118d507060a08c6b07860b9c67f414196da63c40388d0703ce2db40e78877028219842de8185028e07040e383b7295233ea0e0c1cf036207041d54661830a01c46838bfb039a56822b3c1d1030a54ac050902688f71f5cad781850c6a187c2ad892f159a20d44509276875731ac5378a6b01b32ab406c407180e211ec1d58e650ace214c67f81e70b6a181c31f898d1e6e19845fe969b160d1986038847b07563994384456789ea0eae1d58c6a88f711ec1d58c6b03ce16d4303863f131a3cdc9a5818500e2071467d447b83ce0eac038885319fe31b40c2847b17fe1a140e28d1088f70eac27a8c6c8757079c30394b519fa079c2da860710a633fc31f898f23b63c5403883ab104620ac4148d0d2772045c3da85690f82108434892c5114229a43e38d0b0cc227221d5c1e70b6a181ca6c8cfb10a633fc1e181e7078e4b740f385b50c0e214c67f863f131a3cdc1e1847b0f82159c535887b0fbe062c78a87470372031c75e83c700e210041ef83ab0a5e55fc2ac91bf12d2334a1d5c18b1d7a33fc1ef8e850a5e3a34816855919a625a4121813f0ba610148df8127024641bc2d888792c1e629c9f683aa8ab31decb7385588acf214c67f81e7078e0f0c1a2840088f7214c67f83c303ce16d4303863f131a3cdc43d87e10fc616340dd817f030226444ae898f1232476c0dc8f1500e22f3c2b38117007e4ee4686884b14d21bac34684210b6a22f4065898300a626dc3ab87810efe127423d94b280e301c40ed8b6c8e13079c4298cff19f61a162da86070c7e26644a583c1158d11e61a685b50c0e18fc4cc894b07821002038c1e70c0e11e403894b518d501c667e807108f3073c5b6407183ce16d4303863f131a214c67f863703d201c4635806308f230143e282eb181511e60f385b50c0e18fc4c6885319fe0f0cb178d031a0a1d6c1758d0a80e3079c31b885303d22c94635806317f6079c4298cff1e2a0f0c2da86070c7e2644967895d131e25944c68f37240a04ccb7693631a0229b45348d0300e216343f187e10bc606040bf8517085a289c23b847909921a1403687090e312c960f385b50c0e18fc4c6885319fe31ac590cf1503721d1cba2449d8b6a181c24e4b07ab6a3432429c2e716d91c0e0518b2b16e23c2a0f3cd09324e214c59083c31a1264d44118843004a172c5928b6d03c62d7cc47981b0e82142429881e7160e1c0c6918d270c2212845998d1716970e5c743862c9667078c598c619004a55aa381d81b326a13c468e870d309a1c0a278c3c3104613c2583cc0b180a2c1c60144f18e9e115c43e94ff13da178c4b784f0964b22a464b8b6c96433424c998c6b1a12009430c91ec90a7343c684986b17f62c8467f8d09164a074c9b2993510a631acb728cfc90a70d141a48a6b14de214c67d4b258c324eb2590c90f1a112c561cb8cb0961f1094452959127b92a0e28a8a8308052c1ec9a89630e9e274c6834b0192b652d24ddc9bb267d2b4e305839715a52bee3e0884724ad2b1e1a48400954b09c494c926e94fb09fc9224a75a3fa0cb2167c3e9059d298e8ef94812c7a24aa3fbd85f0fee) (ReplayFast.packedGroup 6 0xfe63a18ce687c70ea416e8d3d022e52fcbba42dd826e0efc16e8c1f0b7a0d24b1242dd9712062ca968d8b1eae0b746cc43d7983e04fc5c484f5190622b46bc818b03b654b4bbb9307159d0b7627a8c8330d6364443f8d4f1076062ca968d8b235e16d44cc894b0c160b74018839b2f7a100c1df83451a7a0ed609f981286a3470c01842cf831259ea141c2e731e6076c6ae84f519020f4c6ca83c305064ee4202945f2386353469d8ce504ae00c2141c01931e62aac0ed83cd0c4a174c0918255059e04fcb568359237e1fb4983806b0a6e271498183510b2a185438f88330ebe0a0a1a8cd6b19ca0d6408b83cd1b1218946c888970d8e219418cc47d292635da167c4ff04aa63cc6ae83d31a9a365417183951a76179c6724257872a210212ac1db2b6906f600c945b0fd22254417927d2882191494195ab2289052e14a90a6823f0b9c6b084f5190a076c17585d3157206f46c6811f02f207f46c986590b6a052c69f83bf0382536453097bd19d2366c6a8839328be0bb43f4835500621d0412b8a2a83fb006401281c9034a049c8f0411f837a36341738d6109ea32141af835919d234fc0e08d932b7247fc08f41c1826e0efc2da89ba823f35ec1738d6109ea32140ed82eb1b2e0d6469f83bf068a06f46c68d6f0a32070408f81a51aa2045c0c594710392364a0e0c393004a0fe46c941bd80320b9c6b084f5190a076c55c948302525dc4a969789080a05f41a297c11a7d052e00c813f1b1a076c55c83590ba646fc20287ed02f24c1c08181170a6e24ac6b7947127e635ea090c3a90061047e00c8ab9035e363427a8c85023e364c53082e71ac1047e27a8c85078a18644b895b930d64d0c2988d7b1b3635bc6c2860d105a06f2064c01910da233430b85cb0d69028616d8031082610444fd40298242412a013c7f708365f72010c18503a6072200cc425004256bc00c4021829607040508a09090a2f846ba8b1315e216ec2ac401980321094ab996490cd228242428be10cee1cec1a8802105ba0322010c11f0033282400c8029004e19a401087cd05da21a2050ca090142109421484270a5a4fdc07b888a829707041f18747141212141678be116322c0c58881fd14461714386825513be270c3c590250a121464361895f02962bca0e0ca09090a0b3c5f084250cee19a42b183d70c762bcc58c8b030a3210b40e0873b163a1c348c59187148e41e20e0c2cf06322b7c1da83e3141212145f080190cee00a401386690042070458f82e305ba280416183bd10d200c439f8ad68c77158c1eb83e30e8e28242428be10c0e19845768b050c760b8c53246618b6a2f842ac8ab687af282424280a1003210a41eb455987c61d1c50495790a36264c4e196cb09ff0b7401843e3941213fc07e8ebc87af173c9fb80f72d650ed654c835185ce2822167ca1714110ac630c987e84b3208cb0f4255814218c421284292ae61f044258821104e29c40c58a9083cf5f3c0f440c98cee19a439e8031014218c42148025076a22d441d80c906fe22bc5408a3283930094a1741c1a6f602820c0d6d3006105061d98030823f280403840b192b61902038c2b113fa00c603881e7006202c46878a6b14de13d4635811f19f60d7467f8141075a0f3467e8a611a0d050601880b109ea31ac08f8cfb00e2343c5358a6f06ba33fc1df87e90726079c68683b526ce1af46858d050a2a230c726411f806201c468780b1023e0d6409f92713025047e44e83508163047c01880711a1e2fec05883f5076a4c740a0834907da33ea058c1e700622fec2de80711a1e1fa408f8cfd14de29ac1c98cff07622274686943504521f0405882e706a64c8c1eb88170e06095458540b180620ec46868cfd00e2343c0f38cfb0cba31ac95b83dd039204440584141912a1894018839303ce18cc41787e9263a516c1db91eb1a0e156c3eb85792b5e17143649283025a066c40a885d09a650fc370948c823f2db4038811f0302343a06cc1cf01b1047e08f861f0c46341c5fd81e7235e263c48c8031075a34341d28cff072601c49618d0f14de33ec68197b71a16410c0e0411f8282047c0c5883b1c6a2fec0e0c1e700620eb4686860b2aae26644a58393074a33fc96187e914d633ecbbe993f19a61dbc0d4c3570ab1047e3e081a9023e05045fd818b1c6a1f0401881e7075a34341c985bd05f658bc1db98b70f8200c41c983ad1a1a079c3059557131e246442685bd05f658bc1db818b0fd22264a45925f1a0e1ed408b8d0b2956018c9c841a980620eb468683a5072601c40f3882124e20bec2de8c0c823f01c43558d0e806301c40f3803104b23434312811f059e3034595933303522f9c1aa81c0859f01c468782591a1a047c1678625106a4ee40c58f011a0e079c08b87b50f82225443742cf8c4a01c40f381cd03b62d145bb80632666070644a945b15c24bec962411f96da01c468781e70382096468683e31a0e46bc4c69205023e33f4a23986d19f5047e0188071023e0b3c606411f84b23434330811f09ea28ea330c071150a593c51e411f84b234343128c6b28ba047a1f1d597084a0f8a12cc2591a0e0704acb842516da0f8e53581ae84b300c412c8bfa859f227c5f3425996da050442182cf14d60962167c1db0ac619a433b8019084a028424288ab15021cf47c88a7b20f210b453b425984b2))) (q (ReplayFast.packedGroup 6 0x3222cc9af0baa08ec4c044298032379439e86790de2447220ad0ab052a3ee21fec3fd218e3e8c14d90e087fb0ff422c916c87fb0a5c1fe440f816a5a121fec2951fd10fe686a82951fb50f5e51592ac8767419414d8f8287530b6c1d4435b803210541d8840f080e005c16d888d16ca1be441b856d06b62c8a1d7c2db0762032ca5583af15f90eae74f8ea10c050ea6170858080cb01945e883a90a2a2f2a1d4cbd1179107d6012926a8387005c56a818d01e106f602198108337006400b9538833300648fe920d2db5055600c95af0fae171400b85af028e4c9c08886c9102a0d8432286d5250e506a06ac72f0061005e06a8a95002e066454781bd157a05545208183296a2bac3038ab9154e066c1e68a248337066c0cc8a8f037a2af41de801702aa29041e3818315d62ae42008345296a181c5538da50fbe22849cc415583322a3c0de8abd077a005c27a8a250b7a07d436b8ab9002e16f40cc8a8f037a2af41de882d080225044a289491e6e4b3c942858b02aa46bc08b8579154d06f60cc8a8f0336005c0de81c314820eac27a8a89144a0ee4c11834915720ff4a9e83950061070e0cc8a8f002e070c43f8ab883874d340cd41bd83322a3c0e18a41077606f20e1c199151e066c00b83ab09ea2a24512982326522ae20dec019002e252494291af154e25049028199151e066c0c18a03122e4a744da8a2502622a24304860b2d4a565c3fa8a9f157210ec3b04199831606640e18abc8333066401882df0335066600b817f157206f452083c305b260242fe84831046182c0cd839b2a3237f454f819914090b661c98ad8837b05fc55c801703ee07e457284f5157a289441185bd2f32263479b8f2107f1066e00b83d707662a3c1d483932fb60b641db8abd0336290427a87bf144a14cc544419b87ae2a3c1d4839307660e6c0188017033619e40fb81f30cd622b40de43a981960f5c54783b3002e10a452083a9157a0f0c3b683ef153e10c6456803088530f5c547801703ee07e457284f5157a289475b83f995124bac50243ef8c160fba1d4c18b0c1607dc0fc82d915ba0ea41db803107df075c2c197bc838707dc0fc81c287af066c1eb8ab887c7051cc0b43d787c6005c27a8a2530460f5a1f1c017148221fc1d9cab90337066c1d983d3002e2af40658a4102b652d428d85150a3a181c5028a9f15462a6cbeb8aa68767066c1e98abd07660f5e1eb8a88876713d451280171d6e0e541d98a0487af051c3f683eb2fc107d627a8a2503ea07e41a283491512051cbe143b3a8d600c20cdc17f151d037e31288950af213cc0cd80de82ff0eb40bf43ab8fea07d40fc83ef028e0d0a16cc83b3011005e55582d9004a19e40fb81f3002e19ac502864f320e06f216cc61927c6151c50241bd8e7601c20dcc2d9006105fe41a980881ab0b9c50240cb819605fc64140cb9712032c6c881e30756365c06a8d5f17120ecc60f80cb1b2218649d68d991046172c32681bd076e00945af85311af2360c30884a103722d2c6a741b983720f7c3f789d6876700640658d910c324eb42e581bd07ea06c4012862f15665b441d98d4f07e60e5c20287ed16823a24c53892a8767032c5988d908757032c4948d90837b032c6c881bd075624a46cb43ab837a0eac1e180cb1b2200948308619072e55ac6a743ab8196364450d8d98837b032c0de8d90870f062c30c802503590b761a48324838f53d401841bd83c62e220dcc0cb1b22078c5af99072eca35e46cb9519006105fe06580211b21046e4a292cf12823cdc9029363280a4cd206fc633105e18942ad84f30fae50ccc7e89cb076615d2065c0d51abe05fc60f85bd0196366408d8c83030a2e2406f9535039e34f41db8eb729520e4c45f8d968197032c641889f1711032e06a8d5f02fe307c55980cb0266353c48b83bb240a63844c68d97235e4c746c583ed0af217140de417f81aa357c27a8c830196353c0bf887f1b2d05fe06a8d5f09ea320c08d8d990196353c1e6931d1b160fb41c3411b8196353c08d80190196353c41683c903062acc0bf8d5f037652d40ad88ed0c12181c31c85091af2362c0dc8c1f0266280c0a989ef1ada56bc2bc887d0a22012c092874717125c3c6c141b980322acca418b8882ff032c6a784bb02fe032c6a7852b300505fe0658d4f023757b46cb40cb8196357c06ac2e71711032e06580d5183d032e5c481c71b1646bc4cc894b01960f8c21480308197071c6c584271a7a2e246cb8527075a36641aa83c31af2032c3e0811b13fe51c41a683f91ad9046e08b9772819746bc4c6920507864d8c0bf8f372dda1f840dc8f15131e476c55a8ab10f6a289c5d9811b1ada10c459080cb1b05071e0e383bf05ba0d241d58d96838f0fd40e38843090a0f5c01844858b7a071cbcc899912962e24214c39b327e35fa0e3cd3d0c3e365c29383ad2b5e15e46cc83550096045c1e181c713fe0d34673442786920efc212c5bd0266589206ac01903162e2455981db2a5a362c2da860701aa365c1e983ad0c4a4ee46cc89c529b246fc69e40d580322acc0c58b892a5a362c0ed82dd1a7a04fc1ac8405237e4c1c08b8123260635b406a94711af10f5e6af8d9705ba34f42128c1f06b20f5a212cb891abe365c1f18d8b0c3e5dfc08b92c100dd0f8e4568d7905ba34f41f1947100de1ed46b6834d0f82) (q (ReplayFast.packedGroup 6 0x4d9c55f46fb98ee005c3b383ad190a1c0c64387e90ba62264a0b83710df51c0e3818c728ecf31dc1798c7318ea2afc2f48767190e095e12b82f718c91d9e992813885e731cc0128c8105b631dc0a08121190a31d4c118be905e631ec33c899912964c341a38c6505c62d1a33cc0170ece31fc33c8b468ecf00948d78c808e070094640860b07265a6c49b89ef0f824a14b52857fa35e31fa179c2db18ee05046428025190231cc0908c7530462fa425c82f3027226345628c86827300946408c7b0c1231cc00b83930afe0b6c63b81410242321463a982317d20bcc4c789192ab254743e080cb0fd222642e988150e06536c3b3813885e700946408141190a005c3de8c79168e5dc41798c7f1362032a2bfcaa318f62a9c0128c810196146c388857f28b6037c3a38c7f11761e2a2bfc7e9190a2afc2bf86bd18f915fe0128c810a365e943a380292c6615fcbf789be954f28f4a664aa38f520eba54fc3ad02420e941c98c131ac2358c63b860b00c6555c6ab898f0e2a2bfa54dcb8d05aa2df2366c835075a1fca0c7c6830d5e08fc36640d381a6063a54cc6a3141d2a56171820c895b138426f86a3095a1cf20c7c18f306d2a4634384730b412a3e01284671ab92a2633c8623027e46fc1ac8405260e01f4a07858a864b0c9417e8a1691d31ce49094897833a0ad447441778fda4d1c1ac813f1d82174c0a08867112e06740bb94d52d8a0a3244bc897028122f6a7d8d1e912f1fb41ac813f1d82101444b922f14d60cfa3b1c8a30ec50a1e14388bc941f0a1c9344429850e10a227ec28709f911ee143847a8af70a1c2bd4265850e283a018c26500610b6e16d8030950b0a1c6f24967850e259a540c2871679234614388d08aaf0a1c2ab493f850e24fa3d8c7b1006129f6143943c8b8f0a1c2e3415d82ba00c2393c727006129ee143930094f30a1c71249a5850e2692127c287049d15de2bb803094ef0a1c59d4a75afd200c2539c287164d29be1438d1494db0a1c94942a9850e0aa2204c2870811133e14384ce94d70a1cace4a69850e5f9a532c287249d298e1438fec800f0a1c0034a47850e50fa522c2871e0529061439248947b0a1c9384a3ba62600c237fc2870dfd28ce14392e0946361140184a2baefe00c2509c28714252896143973494470a1ca924a1b850e5cba335c66b0061285ea798030942b5a240184a09850e583a502c2871d1d08b6116803094030a1ca5549f9850e55f24efc2872a2915d6143857493ab0a1c91447d3850e4882392c72500610aae15580308f9b0a1c3e6429f853e00c2151c2a3006109ee13d803084170a1c105420d850e0832179c2f300610bbe177803085bf0b7c0184741850e1d02142c28705091cd639a80308e7b0a1c39e42ed85da00c239cc73900611d8e4f386130b8200942bc87d72b5e1f4c3ed81f510da012c41984d729421d8c2ba486990d200c23edc0252b221f6cb3a49c9804a1f5cad79591159518b6416862c8e7f1cfc8ca49c5adb200c24dec8231d5926ee1708580909719a48d244dd8c3e0fb42e29647234a1a9426e87d11095225e2e9813f06b21014b568896936f5dd401849afb0fa00c244bd307112d26561d683df115e450a4c1d835006126061ef971a92d300944afc1290349206e3e4881a925f0e5494d492b994a0e5464a491d85b6079449f458185b649242c049179e8e3cc41478ef891873be47eb8fab148a3f9245ec4cf18b922d631288728b030ec416d80311fda55f445a85810836642245ac2db2afa2b32458c83505b64984a9d4195a45a065206cc7d71af5006600c80d8835f00640d741a9803206a2456c01914f922ae00c891c90d700649224869803226f242ec01914c5147e00c851e8ec700643b1485380325c02283c0190a0d212e00c886a86eb00641ba408f8032023a420c01926ad206600c88188873006421c482b80324dc2414c01925fd1c9e00c87268fdf006450a47df803239b22cac0190b291f2600c92cc8f4b00643d244dd803213723e3c01926a11efe00c92de8f6b006482044b1803212c23c0c019254d1d8600c92268ebf00649d0473f803251ba397c01924bd1c7e00c93d48e330064c6d470980324bba381c01920ad1bee00c92ae86bb00641ae46f9803258ea36fc01931391ad600c86b48dbb0064a0146d780325e8a095c019025519fe00c91c88cf30064a41467780324dda335c0192e6119a600c96da8cc300644ea464f80321b7231dc01928250cb600c832c8c730064973461b80321b7a30ac01928b9175600c94408b5f00649ad458b803224aa1c2c0190709114e00c84528adb006497e455980324ac22a3c019248114ce00c91e08a5700648f84527803247ca288c019237511ae00c867e8057006401542f985f21034074428d946660c4146846a88331064ac74119a3b6046227ec66b2f950fe61fc84fc89e7456c14d8fd8832700640c943f987f20a5c14d8f9a84f309e401844bb857201c2242c4690dcd12068de93112555104600c85b1090206fc8ec42af8ba6206a153d1332032159489140e985b603a4170957c81d30a9c16d943d2412104c07486f72526205a153c2db075e186c153971515921cf48f486f701d10a9e1d7861b08260b6c01882af054e1714be889670e7a1bdc51842a7855e0a9c074c41308220b6c0188f8d206a0a2c074400d8642) (ReplayFast.packedGroup 6 0x18d40d880170702308c6be80f90c46156c2e2837303a2208430184af0e3e4af40e78b8c870306c441180f90b8a0dcc9bf837f89ea2cb21b9c60b0242005c1c985bd308e0bec4c787c112324694428819d024a04b4118837f1159027630483ad09ea06c407c83731842366c2de835d013a18fa1b9c4b9075a04841fa8017004a0e045c681cf00320bac1b988af0e8202ca1c0c1210e2a13d41c98bad13ae278479b92852d36611c60792eb16590dae04483c3077617a46a993ff1aa1095e30f8185038a06742e292a483a304b43a640f9811203e427a825703a2304cad98b2c83a30744ad981d104ae13d409d8d5b05d6181c2aa8d43039e032c44f8d630676355c1508d591a5a5a34276874b285634c219dc82d2af2263479b875b269635641f18d3083a3095c1e8825716fa13d409d833b002e0b6c1d881d106d6354c1ee889d0fd227cc2a29533257202cc27d95ab0ab10dae1ec81d105b60ec41c98545235a08c4088982b06d622746cd433b84ae0cec6a58d5b07620f5432c839d1a710cee12b84f502760cec1c083d187aa2df219dc60704ae0e4c1ce8d4305b60ec40e891af1aa2263c48c833b1bf90e7627a813b0a450e061c98d311a5e0b6c1d881d11a7e60ac19dc5450461095e1c9833b0702095c1ce8eb716f10e7612b838106760e745bc8393069247ac1dc8b7a873b0e0419d8d391a96363cc1193d11b19095e1c0833b04ae0e7444f8d8e873b0e4c1ce834931d247aa1cec89f1a81095e27a813b07263adc6978d39077a095a1c0c33b09ea04ec60d83811659066ea2d88950fd2005cc0b87730b3a04441c2864503350e0627a8c0f1822181c27a8523113e308a19dd27309ea2cb49398b850726588417bc34d28122d6209dc5b50b7a306a07cc08901f204ec17b83a526fe2df217bc39309ea0bdc19d83811d6e4dfc5964381a6fe2de21aec39318423adc69f433b89ea0e4c6118d41069247ac1db953517190bde27a83e92a6a0e4c5bc838116590bce2ce85cf272e2dfa09dc3931a720e941d684f51ab6363409d8c1a81f3022407c92eb170903e604480f9074a4bac5be413999d20d3461040f9811246bc04ec7ed1332252c07c814707c20d047328393013903e61c983450805027697581cd165a64fc10f8b588113005c0128c81013a04e417982f7027e0cec55f818b0fda174c1ac833d06ba1f04b528c7f168e076cadb8179260e46fc2028c790112045c2c5947101f10d7604e82f7027e1fb4179813906762afc1ac833d031600946408b4706b2174c09f801703b604acadb8179260e46fc2028c7f18f202242c58a2701f331ec54480f9306d0cee5a382f7013a0d642e987ed0676321c09f82f3027232140128c81002e0e4c0ed812b260e46fc2028c7f18f214dc08b85b512fa51c43e08c7b1d824a54457433b827232140908c75104e027417b813f004a3204305801707262d1c0ed812b18fe16d419d80cb0e1631ec33c898f132224644ae955910a21f0438285d306b246fc3659203260e01ac63e86c326c231e219dd92b01390bde5a38139190a0bcc63b802519022fa4c238993138626644a5898f123202743f6860b07260bdc065993f18ca0d5c19d8abf0e1e5ce46fe884d076e321c3e0948b08e21d1c9aa8c7886770094640813905e62fa463b8c85308e26644a58393327e0bb463242f7813a0bdc19d992b190d0cee0128c8117d216f409c8c8505e631dc1c9812118ea08a4c15868b104e1df4c23899112ba263c48c898d1e6e02743f6860b148628fcb5a8ec30626622c43e87c3068a0d342c687e30dd614849f78ae7256631e217bc139190a0bcc63b802519022fa4c2389991296263c48c860b013a0e4c55f993f2f6e319464383050f821292179c2e7168d04e61d8813885af16d412bc6072f7904e663b83ad04ae321cb5a813917d231d40a0802519025ff44a49285079a15fa12bc141147a0274bcb813917d20eb404e889502ed04e604e813930da321a09ccc77072604e44cc894b075a5ad41ff4139804a32042de809d002e46bc31f8c7f0c1231ec35d87ed18f21ed449980ca813b0094640839318e602745f485bd027231dc1a48257190a0eb42f488ef23d6045c2bc8c7e84af31cc1c98025190202745f4813918ee04ee1a4932d308d04e60128c810762027409c8c850c162fa42de82f6827304e417983b1190a0094640809d17d216f41e8889d18ea1ea4065813b168e31f4365929f0d4210a204ec2f3002e0b5c04e82572d4a565c35287e90fae1f449d58abe84af2d1c16b81db04ad027616b8c7718e600946408c870fca0f041ae8c7f0b6a181c19d809d107d0d7663982d718ee0f040128c8107265a943e08745079a321216bcc730762321416b8c8706ba0094640860b07260e94b528c752a2e1f04241955886bb009464083b1190a182c63f85b505ef0e9441f42d7802e0d7212bcc7705e600946408c7f0b6a181c12b80cb05ee321c09c86fb190a2afc3628c7d0a2a0b5c3a3839c8df731dc0128c8118fe16d4303825701960bdc1e98c8685ef31cc0128c81002e0e4c3f283c10e0632141d68c75269655444f885150a3a252c63e8c7907f60d1442e4257804a320463f860718ee0bcc63983930df61f0417b8c87078224dc64283ad04ae31d217bc6fb05e604e417b8a410ece0eb4430886725ee1f4c146476785e6)))) (q (q (ReplayFast.packedGroup 6 0x6439840b387a602ca070c5bd17c502ce05980cb0fd20284069813b0032005c1c98d610c16038460985bd31c2555c385982b076e263c6ab8705111a1e948ed86230ee25b04364842b022e15a46ad40e18032374c69880e12d821d4a070c3c5003204a49e28d5a81671fa4050934f157e0b7a050c2e9075e0ec41c980e101421edc07440a1913a188c050835b0165038616d83b101a606c407080f901d2104c1d78623014202cc203824f12b103e61a9895881670b6c05080b32dfe1f4c27240e188260ec417c82db05ea1034050957b1eca205a069c11f01a6050c044813b00322afc27a8c130b7a05dc06580e11aae0cec0cc40e1803203846aa80d3157e1aec07c40e182ee032c00c808901a62afc0a1813b01c2355c0c68199a7a2358a0c6c01901120a846ac84f51826005c41680f90bb60dcc0a38d3081c3032c27a8c130b7a18940c2818d1ab20384c0b85a30b5a051c4d0819b0676358a0c6c60901961284b468d632fea516a0bbc2eb0285034e0a182eb00320b6c04484f5182616f40a08d61028647f40e781850276005c1c980cb0e1603e46ab959f0cd209ec069415585b62df20a1c019023e2df209dc0190263350c1738b7a823f005c044856701f103663b487608033050c06c80190112005c1c9811f030621fc6588c2907fe4a6c8398c21026226d46cd8d3f0cb204a426e411f81b204ec0a1801901120e4c1c8811f184104ee0a1801901120e4c3058ad907220ffcbde8943129226d42dd8919250a17944278e4d02aa1f046088c230276305456892a10fd21af4292415580320224bcc85bb0b0646bc3058143072621fc56c83ff036e250c2f28919109e1f04b528d4b1b1e35a40908ad1028b0fbc0654143803202241dd80d9072605142f48d5102860d641ab8c11031a33620a1c01901120514bf585e9076e05543bc9407106e03641dd8d510fda0e4c0a1821f19b205dc608818db08e475cc9f4177906e17e43f685d3061604fcb2191c52e664dd4a2a840503b6194a0aac019028a17a404497eb3256032c06c83bb1aa2182c3f683b70726352428a8e4d131e266448c894b02ee0554a0385ed104217f441b8839109e21440a1851f0f821c14386821f1a8e3364272993f0d360abc608417781b235441c983451505055606c8145003202241dd8d511a921d1c5bd97eb0ede17a4c9580cb0a2a39344c989c31332252c4c8895d131a05643f683b7002e0e4c0aa8c110b7a64fc66c821f2522139c0a186670f76206c3a186c31a8a2b8c22b8d4708ee188c2be41558c661fb42e9830b027e076c1908341260e27320a2c01901120f0c1df80d9024205146a08d3f0fd24d9cbd286bd01961d1c0d98d36828b006404483c3076e03641fa80250fda05140aa8c2306b204fc19e818d131e24640bb87c129b60abc3d588ae831b062c8d78d8f2a5a2e320bbc0d91b36048400c808907262134b7d823100c635f20aac0d91b3604841fa8393308e263c4cc8919129664fc675950906ae055417280ca82ab00941c9877d0e1e22bc1c141458fda048406c801901120e4c9b397a50d7a032c3a3876f028a05546108d850b7a1454a2b96cb06061e2c6bd899900c6252c118840305920ddc19c41558fda048400b83930c161c3c0d98c192aae263c4cc891912962134c9f87c1035233820a2c12107ea28f41ac83b4823f047c5c540d9875a006404480d9076e4c74bf540d9828a03641d6801901120fd41c983ff128225241e39205250a280c8d78c1b1a96363ca23889502ee34e20a2c0d9075a0064044839301be0f34bf583ff12920f1c5018c2281b30fd406c8139802e1ed41e687bf0fda03c6172836081b34d3406c895b0032210c1d6836b01120e4c07884231aa503c600c8843075a0dac044839303065fea06cc3ad003202241c980d901e2352c94d8d8e81e3006442183ad06d60e4c16b40d9802e28ba00cc1b1003203e204ecb8b165a608c5bc40198b8a00643f4861f0ab618d41fa8017113e02941f884cd27a218e40ce92a50fb21f4439788292756224c4028807157e20842fe88390ab2147cb4e818d013a5ca42d686c104460364116841081b3187c95287c109ea0e4c138874d1c6255c4320898f133224644a5884f0272100a04ec0170c7206740c680252aca187c2ad863501ca06fc0e18aa5040a55d43a691ef1c6209b47a98b58803306c407c84f501b2308c04e8c11077a0b6400c40d98b8a0064c23898f123203642b1809d07263adca6187c104ae2a2c5438ec31a5d036600c85bd013a06141c98d530452608c3e08d41038a469200cc09d09ea06c41fa80d91b3603e400c8b8c81b313d406c8c21036213d407c809d07ea2cb400cc579025a06740a085c514e6189400b801903320554432889681b306c407c809d07263adc2de80d90c1218fc4cc894b028a13d40788d5106ba0c4ca04813881e3005c2bc819d024a04b4078414589ea051c1ae8d2f24ce050206cc3931d6e027427a81850c6a0fd400b83810c3e03642ce8147028a0d7469a871903a212bc0aa885914e10e060d880f881b3171406c4373830a073c0cc939081b3187c0c2801706e6073c0cc939101b24a921b9c3931d6e06141b98d7b1a6a15e40e2c19d03890dce0e8801706e6067409280f181e247421b9c5791715027627a83ad013a366c1ae92eb1715027604e84f5030a) (q (ReplayFast.packedGroup 6 0x155c16d411b8f8e16bc43840a1823606fc4548619129a4bc420f813701422d545e381330b7e0ac4c988bd5173a115c0e185df0bba1e82050c8a90c3225349788b7f115206fc08d81370c322534978841f0a760ac42e580a113922e145a385550b7e04cc5bc979d038718ac3f28593296d04de30c894d25e2107cae3862b0a762cfc59a8b290562172c05089c916722cbc5c284570fca04dc38b94b6823722a497895c7165a22a408d92f1083e2d1a08dc8a925e22d641e188a90c3225349788025069a070c9b1817d0802532c08d41c3869a04cc47b92cf24162dfa0dfc8a925e2107c5a388a925e2571c59683c3037e186445492f1129a2dfc158813303861fb40e283452e960b7a0e2c61927c6172c3d6881c83872e0c2df845703862de20dfc61911524bc44a68b7f0b960ac420f95c70a762d4459b8bc9078616fc22b81bf1726070e96385df146d06fe59b992f01462d841a680732dca3d341ef8ba4836f077c4b441a984723c7a0d3c1f70cda19d437b8628834701242a584e0834301a4015419d89c61f4c4fe419b88da11d479582891e2506667a38f63108e3d7a0c6c48b0ca646520bbc73909c1054e237847e82870984c92413b873664fa09cc7ed055d04ae02b8a8c825341947c18295205d04861af82ae8223051c088411f88da00ec34384c3071103e6093858b314e1d7a075d24b04e903a601d81f081cb136494040df809e14ca05fc185231a073407580e5017d034e2b697a481432284c9740898fd2522a00cc02500322e1c0508345003200940698c1d0ba602246ae801703b605e417190b7027e1fb4a44930f080a4c1c0358d89022e068c2c58d6b0a6e037c07486c30db21a5c18c80ca81d3006401280d3183a02841a281db05c602246ae90b7261e362409f93071ad616dc1418d930c1e101408b87ed07260abc3e0897d0ad63654472992b07da27740658651109a48bc387812081bf006401280d3183a02841a281db05c603a40448d5d216e4c3c6c4813f260e35ac2db8405022e1fb41418d930726037c15787c10fba169c4be87b90ca23654169975e81bf006401280d3183a076c05083450112357417190b701be04fc98382eb0dcd03a60128019011235740698c1d01420b8c85b8345027e1fb4141833f06820dc455f84fe81bf006401280d3183a076c05080891aba0b8c85b8405068a4c3c09f82830ba6164452440b38cc61faa050c019004a028464080891aba0e4c0598d4d0776060c06f83371a75037e00c8025170e037c0658019004a034c60e83590fda04fc0508c81011235740598d4d0776174c00b839303b65ab40959307237e10146728d891ad601ac29b81170b6e1b1c23e83fb1aee2514544929f12ba14249a28d8081bf006401280b31a9a034c60e80a1190202246ae8393274a36541dd92c88167006401280d3183a02cc09f87ed06b202246ae80a119020f7c328834106f6037c1e196c91b29037e06f8019004a034c60e80b307be19441bd8359027e1fb41a080892d922652059c025003202246ae83ad1b2602846408d3b077e03a40659367016503a600c80250142320469d8137011235741df83ad1b2604841c981d681a7037c0658019004a028464080891aba034c69d83bf029a2a3c0998393066635341d6812103ae364a06fc019004a1d52059cd95104602ca069c019004a02846408133011235741c98cb11a9a0eb40908d9301a636541e181d70eaa032a069c025003202246ae8393014232046588d4d075a364c0c581210fda04cc00b86332f6e5df406587470e1e1de43ba876f1b02034c4a18945128e246496789c3109a58cc3c487c10a12143c28986c30ef606a46bb8d6b27561fbc672843d1b120d3424b85b9251d034e0128019011235741c98b87327e0b8c67240b3803200940448d5d072625e46ca40a1803200945c384ff004a00640448d5d039e13d405083ad1a9a227ca9a942b1b2a0edc69d8a8f2d41028604481cf31d62afa044c02500320b9c5c34019816600645be80b3014200640128393075a3584090818b01a6358c41180e90112037c06588af0eda1c3c1b28d571ab6018c31185c51d2e259c84640e9a6fe028206fc0b3003202841d68d6101a6358c305818b02420e4c06f8d5b0b6a46bc4c791db123237f438287151aae018c9c8980f2f75037e059801901420eb46b0818b01a6358c06f8d310362208c3058121002e0e4c30f952d0b8a099454f8c1326f216f4aab82fb131e1f0448c877b234a37f408b81250e0a1c5447889fb1aae0d1411796110fdd037e4e88f5701bd034e050936701a5037e609952d1ab5034e065801901661fa40508121075a3584bd286bd0e8e06cc6ac40b3874a028600c813b01a6028405980df1ab600646b180e92bda3582074c3c90032005c1e681391826032c2de8133296a16a407086090a1214746ab81531aa9037e3038019014202cc6b180d3296a04ea05fc58b034d02ce05080b3112a2afc00c84ff16f902ce3f4801901422a4c09d80d3030606c43138017004a0e4c05980e9182607a40d085bd01f2032c06f8d3103d60fb418386810d924c744468d590cb2356c6b088210bfa555c2aa80bf305608a44c7899112c2355c38287070f862574253877125a210ac6aa82f105c6336a06fc183078a1974a628d6101be356a07cd4cf269e34c432e8d6081d3) (ReplayFast.packedGroup 6 0xf6616a860b10ee046c4ac8b79168e032c21889350e550b56305882310860fd431b887705aa120c3f68359168e027406594b5078e22bcb9c8b7b29b610c43e0981887af17ec3cc853287ab178459643d1803224921dac421007e10dc7b8894e876327e415543af8372487a05cc0b900550e4e00c81ac871700640d5430784be2072116c22d10be0dac39182db07260a141c542eb85d60a3c18343ad851239aa1c9c36b045a216c0c484af0ea25a140ee951114e208b442f8e7705b50e261c990a3052a0e22116c2db0672563c1b583390bde5a140ee801705b62424267822d2a210dae16d836b0dee0ce400382e90e820ebc496893f082e205a1d3d4bf0c4a5dcc0d685fb14dd0e961e787f286d700641b5439d85f20a547f9439391660a3c1c4438bab1e0b6a1b5c33905b60ba4170838a814f0dac80b910d1e5244249d888e3014d0e461c8828b051e404a1c8d015052a40421c5c7410b02563a1c4c8b31f620a247cb4383a2320e0620a828f05123e821bdc50f1aed0dde78b82891e5d0dce04e874085d70bac7de4371a1963f4414a914c86071e143c1830286d743b414790e486cb18940d296b913be21ca1aec50900ca122c0da435b95d22d9a1a9c3530a2614746c043539ad614546b3433985c2106c20982db06720c2419c82e90836104c16d835310ea199449f87410c465a14ab58189099d0d4e19c82e90836104c16d83530dee24fc39e43538836104c43a82da868308d4156433fa0924194144902e8677424c14a8fa486730cec19c433d8f32026a11ed13f047a43d219dc2e10836104c16d8a6903490ce620d82db08260f5a0d0c5a30b3e15840d040698b3216740344337a052417414b90588667458c7a18247227d0c867ed828f224d0c6650382f886270194a94430986120692185c85714f507c631181f086131a8c024820c85ef0bdc7da829b22550bde148828f1fc5052e45c814b051e0bda183d09f1f5a0a5488543039fce45a414a90de85f715345df83f885f33da47b382891ed50bde1448f9c85e71d0437a8ee70d3e6142178c2911fd10bae7d682891f250b9643a8a6f07ad052e0a58fb485bf006443a416d945a161200ad00b0416005437e413b80320f5a078cce519ae31945fc8bf4813b0bac04e40a18a1a4e3204ec09d05d22df204ec01907ea027417580a102362e340788b8b02da0b9409d8b471536018c218839b25b504ee17580f11716028427a8b2d308e26644a5811b28120b7c09d8b5885cb182c5bd94b5072e2d1c18984f505ee2cb20b6c2eb013a2e3405080f117162e0417283f5153605b416f42e585d602745c680f11716208c05084f5165a611c4c789192a320b7a078c11b0032005c07888a105d6006417282f917010b9617582e51706028400b801914422e148d7898d02b2181c08d87ed05f6051c0c28635165a14341f5939b28120b7c17880c716b2298c1a28765277a2dfc17984550b1e1b842d891a91dc6091475142e585ca0bee17580a1013a2e341fa86370032005c5a381e914422e1430394b52b6a2dea078c35901e10be639688a12632282c43642f59b0a0e5c6a442f18fda051c0c283eb27360af41a042e5af9e046a0b7c3c1080225044a48f37250a123c790411b85d6028404e811b02de0b9216cc5bd1f12611a0b7c5c50ab60bc4050809d02360bac00c8017171a2de45c582d92d36182c2dd85bd13de2dfc59692850dc25ea44558641170214242868b830c6212c422d816f124d0bc608d80a105d6027416c82e50b7616f430f941f0fb25a9459a42e5970a16d416ccb8d16f263fc5c5411b8032005c450811b0cc6199439487de82370b7c16c811b11420bac04e83f5003213d41f98bd9229e0e545bd411b91420064312801705b22764322811b0da2288417583f505e2459c1728a6306c2431c8a0824316b10bc604e80a12fe60e546978d4b182211e41728cd885b3228400c862503164b143e78b950543347c15a953a81430bac0508b8681e3174c31288a10b2a50a4332867502350286175809d01422e32052c34d2415027604e8019002e02941508d932ea22e2a052c09d002e02941a280f105b21b8c67290b7069a4e9460e42d9814a005c1a280f111321fa404e95c53256119a078c8990fd218642e593e30dbe2072052d92b013a029427a986b190234ec47993671a99029644c809d07ea005c05287690d561be416c85cb01e2518216ccc1d19025b946a642d787360e546a8409d814a0272169c34924710ac60e791ec855f0614c96427b8e1a1bac38996e10ead05b62418f4881b3189441788950baa21ba04ed34d04f60364c959367269a005c3f48899248e20dc22982eb16f6027456983452b8903669a6827b11324d3400b80190ed253349b3992b0df217b441b8c75317e31cc835982317d203649cf870902da31942218e788543189433b427b85d62e2a138c8950f610996304988684c30284065425782660f0c200930b128225142f28f37259e638c43d405b8c26016a127c28b09f108c61d388b0845f005c40d40c991460322116cb0f2b5d04de12d8136845300d4548414982922602068c23d01a107f60ef81fc828305044c14223828629da020c0412f65087e30f8672840b0f7cbed852b071614bc184846a83e314cc0d541d783f21eec23541c58a66180a0e1c4cf150106fe1cd81d6826f))) (q (ReplayFast.packedGroup 6 0x18b48ed89bf068a207406486c30f8212f43c740df86ae037ca71815c806318641fa80670656027400b80190b96029c45193e1320e24a4c3b830f02260c0c018870505561cd439287390f9206e411586b5103a20643e786b91012147c22c89ce8457005c3e4850907ea0d141b08401128e270c3c7878b0d861d1c420822b07c100c61fa8067014e228cc83809d002e1d8c1c281b9003200c4038438580320a7c15190cd1fa64604a3180390d1e23ac47f81b905720acc9168277230643f47a682372bc5044e08996b4861f641c5c64303a8e60a8c366422586561d745c341f580320fe20afc019060504f600c88b681bf0d5c20f40a7813a243c00b80250c2e1d8c49488a311a24f8405380df10e2101c436883300261f541c28a790f920ae408281730566193c36083e108ba12d206fc0a7114602742e586f703ea037c3ea813c81bf029c37b80df27c2228c494809d002e1d8c48781f50faa0e14c2884d1044a057c5ad42258c2e009431783a7032e5444c6182a1099d07d605388a3013a005c3b180250c5e07d4211822505a3243c03340df814e228c04e80170ec6009431780df10da07d47608423044b54441d340df802e4f8445189290c2e172c4878025044a21c441980df093d08963ea8017013a029c9f088a30b96243c37b98510a7a037c5ad422392ae29ba06fc357098d029e4518025014e20d4bb987f303164b141ef88bc814f61dc04e890f12524f8408281730466228c01288d102c6037c0b2830f081a0fcc04196ff044628947b2825b049208947e9828f014d08967e091491e76452c0d490ec81bf24a49f08105121e05cc04e88a3004a234400b87630c2e172c31787ed06ae52b453582d1060e03244d584c713ee01c442d85110dea00344e58a4d044a065c06f44079146101a26ec69f096113363fb82da880f009430b8406898f26ac1c244b580e221c421189210ee112c637b873c86431f9c190829b05223eca253c6670cde1b9a252cd430732358224fc10502e5123e79c87d289072d9c0318b4288fb2e1c0318b4686a70d4c1954479a40e06aa23bc83b0dfd11c62e2960688cf3cac1498ef483531a1c0d44465824a64a2230c5eb0c463d5209cc3590271114ea04817288271cac2ec89b88713062c311882a86f31eac1348b5a86df1a6c93a401d803600749fc828486bf154427b8552868700ec34684c70e390cae04e80ca861b00647e74263803245b2125c2b91d71077e411870d13b5070e1318a64802b0cac1258014836f05cc09081e8835311cc357836f0d9d05e60c484b5186505d6330834282e702745ad415f8ba60d7c4d5415d8c2e172c01289ab01921f3c434413da09a614207cc97b01f1044e41a81c681f30594041c3891165019eae3897103be1734c358619004a18bc1bc91f9002e06dc041835f06b2203c400880708c205d4033813d061a05941f981ab034a278c0fe85fb0c0206240c3812702be51f407c85b102264a64232845302ba070c39384e5243e2dac0d4841282bb005c5ad872702b904f60ef8b3080cf18640ef80252ad6005c033813d03f9019e041835902ea61ac1f981650c32077c03391f906f22df407cc35f0b9a009496b84ff02e61d041b8406781060d64c3581df00ce25ec0e4406783be072404180172b8e20042308807101e0d641af986b0c32077c8fc83790196062c0b281fd030e06240c585fb002e06dc2e6986b004a18bc008813d0b62118c033929908e203e46438c6518ea31ccc5f85e681f303e40d486c72192452c8be9253108e45ea07ccceb19ae338c66c849f19c1020ec35861903be47e41bc80170196571c4b885090b9a0094317956b035600840d281fd0bf6062404191df02f203e43f687ff12f60594233847722ea1b1c5ac44779aaa11c666e8d451ae234cc1cb85e688cf35bc0b291750d8e33a2230c0250a91114e00e8463253215320a4c3df0d9a09fc3f683590292162cbb941f183e2049c0d244438b964b8a21ec28509fd10de2fe85028863214c8ca442987ce5c920b8c1712c0a30b2211c8350dfd108686c82951fc1107e3f685cb10390a0600c87af07f905ce2e98a69324a05ca069c1f70502034a206c3f3081910761f3818b0a5e034a20dd14705363efa0d4c1a921f608dc7a541a9848a06a220ac24504723c8a209d0c9212e08fc78844119f4e3f2c0f78fc8881b0594ac4437186e2103414d82971f2d10362ae90b8880f51cc14342eb85d65072202c3c1077e31a21fdc9d509c10fae86e909d047e3c6a1b6c81506da205a1f1c61f0af50f6673f824504723c720ecd09b21b608fc78c41118396076408843d580323ef20c7c915131224344a8847327661c440c7436f88e626a4465879283d70a3c8284163921e0f641b7816316fa172c44d98712b8e0dbc5c583d52781058e44d85cb02c6005c3f480252eae07ac15c95ab0d4e01c2183c25b060d0b4613582d087c3118436043dd872e35121ecc163002e17520b1c89b192e226c2e5809d143e1d4c2f6864b07b217f40b1869b0d3a1fa4ad5802509ca15343bc8891056a01c20b1d495143e09a41ec8017013a226c3f485cb0f02467432b86b70bda59dc9d6816321510f6650f8017113619fc3a943d5965a2d1c47a8b7885ab006483540d9803203620a2c3390839046e1ea83f510ee2cb416a83d907362a6c08d8145168d) (q (ReplayFast.packedGroup 6 0x54444914d2f0e0afcb9e910081370734596834d16f9011600c916d000245a400a804504660064311879d3066487c25d40458136006425c800122d23f2400188d3119e489404f90c1057e0a7c87a9117319a011204fc0392775026e00c800122d245b43ce84b922c61acc45390c11f9200e40ff800280ef03bc89f405183a641a2022c2c51ffd00060008045023e0054124809e8003006487a8045002a027c00c8045023e01447a1800122ba097c8d883f480b3053c03a4051808a047c00a8076808b006404d83230032047c02c8f43008a026c7e4800122ba014400a829f04ba445cb908195119e000c04e897109720d6a02cc019018a43d400c811f053e016488b40c5857a026e00c8fc900024574028811f0e8e00547ff80a909d604ac87a809b1e86014cc1c8160813707cc022824d031900de00a8b7c8003006408f801500020a7c01b8f4300ef097404f40378032047c00082b321ea0a7c00a82ad02e6097c8b1807722aa01343548fc9006e0fcc4d14037803200047e482b321ea014425c82b7006d01de00c811f00020a7c00a82ad02e6097c8b182b321ea01440d48fc880030064028811f222e000412e825f04923d0c8b190f501e60164af18915131201dc8aa868708e61b3a03bd6ff023d00de0608ffe8003006415686ef002a05cc7e480ab04e6246c48f921511aa026c7a18001242e00641fc82ad002a098c04d8f430dde047c0b98fc9015609cc48d89a70c920144ade8a7f00ee455423491630d0e084a000c01900a2005400080370076574480d915521ea1224c57409b80321bbc00a81731f9202ac139891f11aa016487a82bd0cfa3ffa02cc01900a2294c0558fc880a30064834801900b23ffc1198015055a05cc08f8fc9053e445c02e915d013a014202ec9b3123e235405484eb01760004c1c4051803208cc00a80c5055a05cc02c8fff023e0a7c88b89b31236485402281f30e8e026c028805d21ea1ac410e831703fa20248b18361047907f603380850e41026e00c809b0a6607f4ac384610359031600c811f018603140b0c29f222d031600c80591ffe030c7a18fc91366247c46a867c818708cc00a809e80b3006402c8f4301860af487a823b07c1030e00c80591e86458c11f8322813f0ab40b94059857a00647e4811f018a08cc00a82ad02e60a7c88b80ab22ba0114b908059013e11a47678ed12bb6246c4a980c3047a458c24691550076130c21a869120d245ac0b08794818b00647e480190466047c00a82ad02e60a7c88b80ab057a006408f8233002a0ab40b9829f222e0164022809f09124554248916308d208f4aed837d312a246c8b580c52035030e00c80c286470af487a411f823e0c5615b8243803201c20a9c4eb0a51047e00c8fff21823f24038811f02a6090c7a187ad0032014c01c80a9002a0acc87a8237025657642748913119601e4234854d09720302121c01902a61eb403890c1002a124413582b30146194c25382ad21ea053450480570d6209e415a8eaf229a0c5489a8323043a244449883b5227e08d41a74153803201c48609163048608e40a94243803201c415980192182458c3448fc90072090a156c01904a70ce48b64243855a43d208fc01903ee3ffc7e480a90e8e00548ae84eb06663d0c203916322be047c8aa8047093e44fc1218a9d21ea094c0c6c18d16c5127e023801504ce063404e8bd2880f00647ff8fc922ba02a415990f5153a08d41f0d13f076b203c131433380323ffc7e480a900324574199823702a50cce00c8fff153a054e15990f4821711bc26195bb2d31005600c83330032101c7ff801500e20acc87a82b922d243047e480a9046e2a7408540158032042c00c83b51e86006400a8fc9080e3ffc27f82e313aa45542618152876b00641f0401580320054199c3e11e85005627f8019002a3d948b14015803201ac11984071ffe1b0c11f833321ea0acc88b801509fd042e3cd915c802b00644ea8a4114d245548b5901b0aca0ed408580152269107e34c81d680eb015403a440d803258d40d2440780321e7a1fcc01920d10fd68b182292dfe45521f9c01908d211cc227915487df006415743e181fe41a20dac50b0e7e06d21c2c5a50d7e4a62197c70f06550c3e00c9066824b0064196812500365bc2181c01911690bc600c83fc84af0064004815d045744c414d8fba83bf0064c84415d851e0bc2089c0190ea1037e1cd83ee81933d7c8c5919b1fd206a4883407b848e466a024c04900f500c601880c905c60fd40338b2d0063037c0b180311b360cac9748c87195a354c59980df02c62e3206fc0df0b964ba4195811302ba47fcc4785090a620b8c6328cdd09e233820aed2e9168e044c19583c3026606fc0dc8b58822700c467482e31715037e01892e9069a037c6428b8b04ae47fc0398d6e81bf0d3419581630b964ba41fa882301be2a6c5a396a7065e04cc12b8b7b0e8e1d3c0df8073136e2e0c5bf85fd2ecd037e1a6809d23fe623c29880df18f25afcc7740df869a0cac363807303be095c63e40c98062058c2e583f500ce0cac5fa8c2318422cb48ff988f182a14c436381df183100c60b192e907ea019c018990707be2cb400b990702c600c41db809d0ec61fb41958b8d170a2d1c0648b7a804b228c01280de819316e4306855502664f8428488a30b96009461b81152dba) (ReplayFast.packedGroup 6 0x641d94119803204620d7c019035d0d5600c83548b0b00644f1421f8032087a2c1c0190d59160600c97248a5f0064297457f8032235a2bec019131515ee00c88d08adb006441e456b803222fa2b3c019127d158600c91ca8abb0064a1c455980324d622abc0191e71152e00c8d1e8a930064741454780321f7a2a2c0192cf514de00c956a8a570064570452980322942293c0192d09148e00c90448a430064c6a451f80326282289c0190db9143600c915e89f7006450642cb80320b2a27cc019297d13c600c981e89db0064bed44e780325e02272c0192251137600c9696899b0064b1544c78032429225ec0192acd0cb600c832c896b00645ca44af8032151a253c0190a4d127e00c899c892300647d344618032425221ac0191d39106e00c8eaa88330064738440f803239ba205c0191d51101e00c8fc6880b00647e643fd803221ba1fcc0191f850fd600c8f3c87e7006488843e18032418a1e2c01922a50ed600c90ee875b006443943a9803221b21d2c01910e10e7e00c9156873b0064769439980323d121c6c0191f950df600c90f686f3006476a435b8032404a1a7c0191d350cfe00c90c2866700647ca4323803242ea18fc01920550c7600c8f0e85f300647b942af80323aca156c0191d990a1e00c8eca8507006472f426b80323b22131c0191cc1069600c81a484a700641c6424d803239ea11ec01922b508b600c8f4084570064862422580323f1210ec0191de5086600c8f7c8427006485e421180323cfa0ffc019207107f600c8f1c83e3006478241e1803239f20dbc0191fed06b600c8f6a8357006487141918032442a0c7c0191df5051600c8144831b00648b041618032453a0a0c6f709ba29b440b400980320b6c004862502c2063414383a9016a06ac20b822d0281063600c800902c20634013836b099906364dd800882c32294004c3390032063416d8161073200220b0c18d02c207845bd416185b60cac387908d06d605c40b0418d85ce2e2a0b8c019081e133a0b0c019322a21d20aac4610e91050600c833905b60b842c083fc826f0064181862513be06b2095c01922b6449414490d2823f006417c8319051e00641ce40f9815204aa079c01903220f941c640ef895e25fa068c0190fe5033636992ba8193403c52a408380324192038c019067d009e00c802707a6005c0a086210192034404180cd214a01c4391873310be215c3e4887500160274077400b8032002c46b828f075903be00c807102e603bc0c2818b032e07a40db80f90ba609acbbc40ef82e6039497986350aa21b940db40cd819a2e1a041c01907a603440a0862101de0abc0798d95050632041e18c1d01064c6c4978d3b07be3532079c019055e0cac079811f2ad603ec08290a50a3a145463c91d318f9047e00c82af190e0cacb5a808305860e0cc17874f18f903ce00c832b06aa5fac43a808301f6076c08282c3214a60b417185151a923064b678ce081df0064068832b004e0f4c0a08d631aba0abc63b83551a860f2404182c3070660bc55440d1814e0502066c32b0a3a2dfc8ee822481930064ac78140804f00640a080270192180441a8019019a5a12064c0c900320ce498b40c980320504064818b083208b2064c0192d0a0324066c4170459032600c83a4818b006400440c38ba2026422e861b093102b600c958e813f006418c89ad08fe13ac7d78fa7015a04aa04dc01903e101ee1b3831d14b101de3579225242a08649dd405185b60144159822a80a3006409b82db083601443c8829b00f63d7a028c2db01920a6c7eb8fe51df23eac02a818f1f1a03442058fd2808b3f5c1479122806f44b41478fe4802b006484a90f721e23e9c3758f8a8003006400a803702c6243c04d914d16fa0004022916d00ee61745c6404580320054028803702c6243c04d914d02e20d8c5be8045000245a413c9117058a0afc0dc8fff21ea10141cf409b80320004161916880a300640288036808b006401b800122d2005406182db02c60b0c8a6804502e2074cc4b4045803200048b48037002a030c16d82c51ffe0afc87a80570572445c05682c3229a019c5968045069a44fc1b194f91236247c8b6921511be203c0669163077e1abc10e4045802a030c0aa40378032094c00c9069003200dc8b6800122d200543ce81730586453415c8077036207a40d88b7d01360114457409b80325aacb9296a880ef00640009169002a0b147ff82b9222e02b415f90f500ae05cc1198f81019a1abc46e9163242a0de403b4037803200048b48015006e06c416182c5057e0ae48a68fff21ea445c02b80ad019a237446d9215063e24e4a7c865b043a0ee45be4037803245b400091690f3a006400a916d000245a401b88af05860ae48a680458d9a05c201bc019006e00048b48015008a45743bc8064808b00640009169006e0054b8c4037803212e47e48003119e236492588d3242a00dc000916905860ae402282c5057e453488b8fff21ea02ac13780570d5e0f1410e4045803200048b482b9058a0afc88b8fff21ea02ac1084037803200dc000916922da458c02280150c461b943cb8b6916ce20149508b85235e264c4e187870a1214549c38b62806f0064000916922da458c3cb86b3008a00541198623101e1ffc36d913f002e026c0f48037068e027c45785af14a1027e00c800122d2))))) (q (q (q (ReplayFast.packedGroup 6 0x10e40e0836d2f4a060435e874701be359c28593371c5507061e7816b084a10e41ee8017035e0b8c0e08a61082e38da0e0c3cf02d633bc0e08dd087bb0f740b58c45082e30ba21cc3d3004910960128a11084a03645e3442582d60f3c1df802501be105c0c08ba2882f0efc47d43dd879e109c0b543cf804a0ec60b18d6a84f7017c69941d180be2b0c06c802480cf1b54238405f80be00960128d7080bf017c0b180670fea05ac6b5887f1a8a5df40d9c74703021af40d98d66822b0eec0704067b0da35ba02fcc79251a2dfa012c067004a017c4948d6a80bf2dfc195805f022a4f3c28a8d670a1216f431f91af002e009413d895b03a20fbc65a427b865a1614aa5411584f635144c68067004a04542b58c7885cf14542c48f4f279d017e195805f182a13d463c405f982a09ec173805f03a305ac1e383c30efa09ec03388431ba25ff4a5a815b03a238b2173c3cd00cd07460e88b8484f7019c01295b480cf09ec0128b3100cd09ee0048d6f1ad6027443b88af00ce00940b582d507360cac51d8d650a36421427f855280cf027401283b10c323dfc0b585cb1ade0f3c1ee806705ce1534274841715ea2bdc6ea8cb71c5204541cb82591b4a275c3f187e104f62eb220bc5cb07ba019c1738b4f02d62e8c6568bbc85cf00940b582e70196359c63c874f29fe09860be81c880cf0024033816b04c230bc62183972816359c2988b3487bb00242e58067004a2dbcbd08b2d02d631e46b380250a4e05f4a7f874f17890f3e01083b19ade05ac1ee8009013a21dc457802505a9039e00481e300ce2cb2012c02503c62dfa012c00902d60ec40d8802501ce35ac0f482db02d630541a682e319b90ec61d88c7881cf00240b5806701cd009601283b1839e2dfa012c16b004a31e41d883cd1a8a5a9c6b743b1804a31e40ed8b850012019c6b5805fabca3512012cc7900be35140b596a707864efc08a894108020ec46b5816b002e30546998d6f069a009466e43b1801205ac31b815b296a07a4304832b0a2a359c6b78a751ac9074671b8a7512b5017e04e800902d607440f18d6b076232dc4958bef192a296c02f85bd077a359c3a397bd305e182465943b182d624bc6a241d1801205ac0f481d11baa325461783c3026606fc0538dd683a305ac497800902d60e541de81e90b9618643178a4f196e499c52d89431ace24640538cb9209e5bd4387860f1966000465a81d123ee14cc4b342e78a62623a12ccc09079209620b5c0091aa903b63ed89e70b824f4c1d484d71595039e6b580e705ce46bc4c692051e6e46d40768d330012039c43b809d115e05aa173c18b09ce35a2073c17f0292039c1d8821f05ce2e121d8c09d01ce032c6b583cd196a36b41b684130a3635d2073cd6b0c4a05fc04e80cb235e26341e7918d01ce0ec21e7c3cf02fe05221e7cd33235e2634a008c788763031c5eb8d6681db5a6c4bb8cb881cf463407684dd01ce162a1b6c3551ad50dae38a800082df0d240b74361a20a11cc87f420f8b5a083a19cc009231a06149cd8360866f00241b642fb830a10e2174c18b094d09560048d5c82cb09540b282e78c4a13bc00b861482cb0594639425582ca09540e78c7284ab00241b0825502ca189417384ef18e5095617d825485cf13fc53482eb059e0cdcada84ce84ab00240b286250562322a0b2d9071a760b841738cd704aa05940bf82e905f60ce42de81332c4a0edc98e8d408673036461542fb9cba335a174ccd705c20b9c12a83c3078e39742004165801206c461283d302ca0d34212425584aa34ba16dc3c305b50b9e00b83d31a820b84a5a860705ce06bc69c42e78362335c6079537069a5b72170c0091a610b6e1e38400851b00241b041258b860492129c10505bd08c60f981f7004d079600b801b0026544425741718bfe0e4a0a0c5ed0c020e2a028c1170349002617383390282105c02882db13f600240c5852706d5051629b8170828305140a0805105b60a340f283b083bb1994c27414180a205141b581dd05b602b429d814083bb0dac0a280510e4616a4013414585c20ba4004805105b60ce41e7818b0a5e051424782f0828b0ba416d80510012077419c83cf028a062c12982b3057209fc15b852f0a9215ec17d823109020dac288899b014611642414481a7fa120499342538a5e094c41a828d091f233439e41dd80120f3c0ee814485f7002402882db18b2151c2f5862113365be417d43b1856a05120aec9d506121482090c7c90241014602882e10761014619c82db2e3e03147b296ff02ba014200cc019091d176e00c867a8bab00644c34479803211e218cc01906310e0e00c838287b300641ec45d38032618a1fbc01907ed0e4600c83908ba30064ac642eb80320baa190c0190641104600c8410874f00641d345cd8032257a150c019054116ee00c88c088530064214441d803210720a5c01902950b9600c82e4825300640944271803209c20ccc019033105b600c816c86e300641b842058032081219bc019066d0bee00c82fa8b6f00644d6419d80320672254c01909510c2600c830885e7006417942b180320ac21b2c01906c916b600c871a8b53006448e45a7803228ca2d1c0192545165600c8a128b270064a9d459180325b422c7c019122d12ee00c84ba8b1b006432144f3803213ca167c019059d064e00c81928767) (q (ReplayFast.packedGroup 6 0x19c31b805b0062023c5c283cd00c5023e02d8031106a26dc5bc808f00b600c40bf80d91719023e03391af131a1a14a008b2d039a2d1a033cb8702c62e34018805b106a26dc07381d30062016c5bc8b4706920c92031c9af03d100c6018805f87a6016a018cb7b171a00c4253805b105a017c0318b2d170e2de42de8f210d0a04d41a489eb170a4b3c944857880c7017c00b8b8d0062016c31283cd017e2e14047806680bf0cac5c684a7077a017c02d8063016600943a187d7170a46bcaf2898d1e6e61cc5c197cf168d02ce5c684a700c614740ad805f28122d1a031c031170d017e02f806312b1023e9df921d16a5019e5c6803116922e3caf28b9880c7017c5c68031094e016c3128017017e2cb45bc8b870b7a05ba02fcb8d0062129c5c3832b16f62d6402f8b4709ea2cb417397cf1705017e02d82db2bca0d345c283cd165900c65c6805f013a032c253806316f60b44596805b02f6029c5c1803111d22e02031c05f0362256202fc05f03a62d1a02fc92900b7016c5bc805f00c6129c1e08163084e2e1a031c05f094e2e344de8b8a80bf129c5c58b2d00be127c1f88b2c80bf051c5a3805f07e2129c5c5887f16f5017e1f883c10316027402f862300c60e2a02fc181094e2e2c1cd874100be00043878bcc80b7016c16c811b01ce129c1e08b151715016e0a38b470236058c253805b07862e3202dc11b02c62e3416c811b01ce04cc5c5809d0196129c0df84a705b2046c0738b8b00ce2e142dc860f00b6172c00b8b7b0ef600c45c0837f146225044ba811707d215a41ab80b30856110c393925c80cf129c08d8b7b0c82016c3bd82d9023618642e592a5032e005c073862f0fda0dfc3f7894100ce0fa202dc11b02c62e3402d84a70c82046a02dc7c1060a2e143e887d90ab6005c253811b02c60b6407382d10c3218bc3f681471716023c02d837f12822d1c30a83e92e720d5c1ff837303160e1c41596351106089c36a864904da0aac270437fa40a129c08d816305b2039c04e80cb028e2d1c30a837e860b129c08d816305b2039c04e80cb028e2d1c5c6861500622e04182920506ff595c3e298490e8e61ec5c143059716129c16c811b013a032c0b1860f028e2d1c5c68031170218540738133037e25d44eb8903060a045c518837285932014062411b970e051c16c81e9029a129c5c5811b171a129c5c5814705b207a41ac87ed07da5cf4164837f16f50b663168b2d05b2129c0a38b8b168e2e1c195813302c6172c5c68615037e18e4320c031170118e61958a3b2f422dec0bd8b828c5b0b641f8c2d1170d0b66253863705b20fc41b982d50a2b0274240449f82362e321f8c2d90c6e051c04e861509025e321f4c4a707862c5c5ac43c1828e2d1a16cc4a71716051c16c837f90fe2d1a16ccb7b0302062c0d4838a83cf20943e1849c828f129c0f38163170e079c1e08aa103ce0f041f4808917160dfc596814705b2045c24f83f1179a017c0c043f185b2045c24f98471326270c1f88b80893f06142d143f18e8e146cb19818087830dfc59681470b7a2e2c16c81173046079c0c2809d17520fc427c8eb90e8e168c0148ba486ff61a40f3c37f171a2e2c0a383c10fca622c0108b86828f2de40a381852736031ca1581d3039a079c5968b8706562e3428a8b82828f129ca1581d3030a4e6c24f81cd028e5eac5968b8b06e62e1cc23899927122d62314c48101890b26bbe82c90851116e22d802485a71c3c16946278b92009230bc5090a32070228ac51517ae26349e74467948a381400342f78bb60c840b4c2f708da11d42338f50801300240b444538012114a252c0090949079e00481e68c2b002454d453f801214fa309c0090fe1032600480c88adb00242b6460d8012327a2f7c0091c0514a600485288bdb0024af445e980122a5a2f3c009152505ce004817283d300240f445e5801236a22f0c0091bfd177e0048d568bbb00246ac45ad801230e22d4c0091b85166e0048ca68b130024705457b801237122a6c009187515260048e0e8a8f002470c453b8012384a290c009187d13c60048c3c89cf00246ce44dd80123702253c00916f9123e0048d5a890700246094481801222ba238c009195511660048ca8887300246494425801232ba20bc00918ed10560048bec880700246b143dd801237321edc4f1233107ae0f58f8c879f166c95d429781fe04ea0ecc13d07ee076414b841483b30fdc09e81d9053628d477743b18b9e45921b9d783171506a6311862506e606a21b6c2b906d70ad475c41a98c4618940d281df027629a415996ff2e3e3d9411981a905bb280419541a99f0e40f478490790352421a04ac09500490b4e1cd800084f7125c01241d18bd617f41d241c1a90e00920b5c51b2d96565413240df85fa0b7202fc74107360daa012c32b004a017c0c080df1a89017e0b584f500bd05ae06f802500be05acc648d4482d705ac13d81c1069230520e0c05f004a037c0e08c2f07b62cb20e0c05f02d600940b18d6b03820e6c6b741c182d616f4012840312924a14bcc889f178d037e012805f01be299c6b541b385a64f3a06fc05f004a4f446b7816b00be037c13d8025304661a459a405f80be31e206fc05f18f2227c012405f804a0ec402f80df004a05ac3f481d11b5e21fc6cf81b32f49037e0b583cf0c6e0efc012877d0fd2) (ReplayFast.packedGroup 6 0x4400082b303fa027c11680ef04660ae415b811b031e015c72c40f980ea018a077c011043a000404f8063019b01d40b9409f85320c7415981fd04be05cc15c82b70732063c470821100eb04140f84011802200c202cc64905e1004604e8010802b0ae400a401f93aa0134354825b04be564c1d68833076208ba00ec105027500561c68299067d0046008801d0096013425d8243034a13e408280fb03c6073c062801f002a1894bb982b506e20f4c294850d0c19005606281f5048618a440388050ff2224c2c6813d0a1a0b1c00a401f834a078c27c824306060dac314401d8022007400f805900ca514492691390d4a0c0c566882f0c4a0ac4121813d05660f6415a82e301920dc2032c6250a72138c3ac87770b0a0e4c09b81db033a54041504059a3ce11442269477004e19940a38567020a295a00fc01d0022007c8f3844d16de18a43f482430c460ad415c97a5049606740828140803f0074008800123fe031431491ff2dfe007c02c81db0275016612187e92a2212ec0bf82b51125007e0d2810505ba1d642d1401d803e187c008805900ca03f415881a5028214dc1c580172dfe5a0c05a85330566007415c82b50ff60dc444981752a1d019602c855b05fe18a42e286330fd2005c1968061020d016630f8011000204140f18629002e5bfc16e8447033a12ec20e401f8022007c02c810501f6078c03a9259048601940fa40758c3e1d6427d839280cb4f242858303057210da02cc61f059e1034b7f8560803f0044b7f84410276041400b85c30fae0c0c06685ae80231a8404e801f0ab6016403a815b013e269450d98510b5e5bfc03289cb02f20044a5080c510be48ec0cb82de8023004438c40e785c6275204fc0750062016400f86a108922a5401340758062016400f809d0d421d0439e84d70876112404f82e300e9027e3e685b680eb00944ea81dd098e11d40a5405b900a201c13640598062007c350809d2c82134c26b84b102b60adc2ad80c501ce0acc15c82e313aa088c20c822703c213341bc80f90835007e04e86a1003e479c228844b002600b402584d709b6134c02c86f700b501a640780c480b3009426380270b6e11d45428409141e052c8ce81dd07064864175823300b2019c03a814f07220be2033c1ab0516124202cc35b00b2118200fc09d0d42007c26b84873016514401680670062041418f4067ac8216dc0a584690d12091401880fd04a20c62032c419055e0a2c21a401f80ca477403280670312062c2678187013a10fc350801f057e283c01381f30a664a6410382c500d1007e0328067030e062421f86a1003e18dc04f81f3041a4a64c7c409f80ce06240c584cf030e17d42fd86a1013a136c06280e7087e12e42348027098e16dc1c184fd090214cc94c83b10fd2635c4078eb900c20bac15d851f013d019e350809d09b6031407396ff00ce12c42f681d280cf136c2698597018a12e4234802703ee0adc07792550b3e157c141834f081e093424d851100ce11fa077c4690b4a098c20c81e1086a126c407847f048209aa00fc1cd0d42027403284db018a039c21f84d3003e12c40778d8080cf1ae403340e78bf217cc300830a803f073404e8065018a007cb7f81d3004e17b200fc43f0d4217ec2fa8189030e06140c5801f09fa14cc94c80e716de63e40b940e79986120472883b10fd23ae4073806105765b0a00fc5f50bf610fc26984db01de007c5868148839b027403280c5087e07340f78857003e08a4b7f8026845307dc15b8533044e4954143839d09d60932113c2ad06f213ac0f0401f90ae1c8c21f84d309b6006c00f8227004e0adc142818b05660684b2f96b6844f117c21f86a131f208320f7c43f09a6136c350840909fa12c42f684810de60ec43f481d30bf606240c38533253201841038319098e13ac1c141cd813a136c062843f09a61a843178b6f0b9205cc077840909fa12c437981cd0a66074eb7f857f24a90736372899e81df2dbc0b985c90c5e1c8c42b8231039a05244ab80ef133e133c12f8026839b167c2af861b0935019604e86a1148a1d04c2896412dfa51440ad86f50706131ca4380cb27c201940d284ef2ee6076c07d831909d607342c48cc31bc632c462941cd8a3614942f08cbb1962376a0e2c499004906fe388832a82ff11dc211848082df2694373415b90c603120a4c6250389051e31084230759046e3bf839906fa40cc1cf411183e20c3c23983e081e70fe41148406802b000400a868301e605b423a8411005e1682079c1fd073208440f7818e81cf16246298b151bc5038e0718030817f3ae424040b38c8e45fa033c2370815018e24b85db0049017e16b84a480b712c4bb98284806300c402d86250a6e00c4253806300b602fc23d8b85039a2cb42dc80b300ce1dec053805f170e2de40b78b8c817f02fc073406781ce02fc018805b094e018c03380e7004e20d40c583e50222174a073c03100b6129c03180b3159a4b1445088350316288c07383e50ba603cc088c2b70221039e02d803101664b144508acd094e018c51180a700be20d40bf818b0c4a07a40a484b50a96164c16582cd170e2de45a38b8d06ba104a059c05b00621f3c0c58625054202cc25a40bf894e018c02d80a708fa00c2059c4a700c6016c053803102fe114c0a481e8811f11cc0124067906a18942d3977280c7))) (q (ReplayFast.packedGroup 6 0x14245b780350716013c07f853f1b9e0e54008404f804e0ae49ef401d8032142400e8b6f006a009c15b835309ee12ac057401d8e4600740308027031610f200ec5ff0a1202d444780e7004d006600e850900325bfc0ad4019803a05cc02785090c4a009c0fb81a70ace0adc15a806527e6137c75f85d5050a17fc00c810f0122026417d86d70a2607a404380b3239902660de81270b3a17240e581e88123142402780650baa009c00e8173056a189426f8019021e4fcc0fb92990122488a032c01d009e14240b980650e66009c15b81f7087e134c06484cf016a02642cf85a508ba18ea04cc509009e00740b98065004e0adc21f84d30192133c21d8113004663e404c812e81930acc15a81f7031620d4bb9827f0542043c2898087034208844ab40658c4a009c0d3819d0eb2138456697730d4a0ae415094fb03ae11741c7401d809e14243128035004e07dc10b801d033a1384032804b2ee500760278509006a009c31281a70ace076c0fb821703ca0072040c0111df20a5478d401d809e1ccc2848035004e18940d3856701fe108c15c843d056a0acc2dd808107fa00740eb4081809e142401a80270c4a069c21e977308460ad42dd810f05fa0ae439981f7083a062c15982e30ace03fc00881db056e085c5b781450b9e0074c9b8205101e04bc0b280f1005a10fc04080c91e1a0a5477840c9868e0d2c2414081810208ec1a38403064e105a040c33b046e3e4c85890b501fa3fd2027c0310a1202040278f652dfe125a046ccc31bc616244978e52809f00c404085090c4a013c1c580fb0192090c046816f096d0236018804f0c4a0e2c07d808c819300c404e850901921bd404640c9b0a2001c8db408da3fe4fdc06d832b02920dea027c6250bf617d4300818b05ca00c404080c9011a17fc2fa801123fe03ec0cb93f7009e11141d38a45023e0e0427580db82923602064c18b0c0247fc0a2809d0c4a0bc412182b505660b8c1b883d3019214a40ec408d8316061c0c480310102051404e8509011a065c0ba8243056a281406d837107a6543a0bac1890c0217fc2fa8a1b074e0e14056885f2476602c445408d831618042fa85fb0c4a0b92040c09d011a03fc04082cf0a8a56d40c38533140a07cc50d824282df0adc15c848a82db057c09e415b82e6097412f849682a7040c12e8172829f3f5477b8fd9011f125c0474145913e05120a4c32b0a364d7a0a2c09d2a6a073c0c281c90ad60fbc24084ff056a1d0412b41378e820bc208dc6b70d661412088c0ff03bd038614b813d03ea004424b802508ea11b4070410b9496461a070cef505363d42066d0a105a9027e7398295075501a624b82f70049019e57c802480c7095424180e1082d01861718035020a149c0ae857680af3bfc8018473200d00ee1b08f24806b00d4270803b0555014e2e280610cd100ee0d185d4806b01343548a9505da487a00ec6d3079d005640283a48023004401d8035143a015c00a801d00ce01a419181b7019a027c03184c70d2e014c1c180fd898602a408d8152813f00d4066801d013e00c203ac69700ea030423484b902dd033602b8031002a03cc00a86f7003a00ec033803500d206dc05480110646015c50e8063042629b423784c30572031419f885f02a608ac46e86911a5101a6033801500ae004406686f700d200c407782b52a6a03cc031810714da001c0f1888f0fa633941aa8c6481e7041437b85670e8213640a24069819a00d4159858300d20fda066c01d051600d401d80cd048a09042be80690321033600e803b00ce00d418c8031051600441f98695143a042c263809f820a148a033c06700f303f40184067806a0adc1628383057a007401d8011143a018c26385d100ce0c8c230846f00ea203c2c1407580aa0332033c28b00ce0fcc261854e803b00740d682bd007600d41998491046e015400e81ad00220fe434a8a1d058a0e3435895ce80a7291c0138a0e803b00c403a803b00a600d4199801100c60c3400e8241101e0f5200ec01100c60c341fc803b044a11bc01a8333143a01e4463880f12020f5444282c90809005601d8011006a000404f801d03ea000412180f313ea254c4b9846f09820cc400a401d806a007401840f3856e05b2066c2092bc501d6082821880af00d402b828100e9027e1fc8299064501d601a80570022018c3d582f080af00443d387a300c500d60088057006a01d202bc0cd0076015c248801107f205cc119825f080e07b423986af0d0e572a01ac50903f6027c38280cd053a248c4e0803b00ae124402a801107f200d407e81ad0222101c0798473047e01e4462922d2bb21e2a088c10504be0c22066c03b00ae004401881111eca018c08280cd03fe268c2544111813e03e61719598813f00ec02b80111eca000403180f9013e00c207cc0f907f20ed44d183c481f300c408280f9061e32240ff40f9880e40cc24840cf804a150c01840cd80620044031809f820a044202bc249056605cc02b809f020a157204fc01100eb3d940314057849227e201dc031007616dc0088f6501f100ee00883f5043a00ec15b818f019a0ae4159839903fa015c0b9823304be314418e4057813e0adc0c780cd0dee0acc0fe805705720e6400384b9043a02a400883f5007601d410884eb019e046e55788da819b004403180cd01df0b8c018409f843a) (q (ReplayFast.packedGroup 6 0x4e60ed8030826f078c018407f80fe00c206ec0dd006101f603e803081af035c01840f581ea00c207bc0f7006104ae0a28030824b1844a12407b852201ea076c0ed095904862fa83d6823f07ac16a4111800a04da086c2933175042e17a85dc81fb23f41864077847201da050c609014103e6276819281e7001416e40f1800a12c2076c00502ed039e0028a9881cb001450740e1800a17ba06dc0af130903560028a6c8193001450b405f800a017a061c0050e8102de00284fc816b001454240b3800a29f2058c0050e4902be0028738814f11a4226402589360092051c4930049026624a8024812f10fc01240938a720092046c52d0049021e04b8024810b1b6c0124075891a0092030c5c30049016e22f802480b31174012404f8b9e0092023c00508110116c2385bd026a0d249c240438736004201bc1af006100d61a483bf13fe045c5154033800a2712011c0871eb5007e1f58671048a09f200ec6e50049006e04980308033001413840158a6a0092009c25b243d002600480470c4a5b1c042801302ce048c00b85910055004e0048625008e5b1c0428017095d002600a8013001209dc00281b8801300240238015249a1a9427c8302802b00140dc8009008e18743eb83ad09f215bc41985f30026156c00b80a3067a4c7c3e440138012001407f8a1506a2207c2ac4009b236122402380050e6a564c01e959b0fae004c00485c3254a005c07f81248013005c00280150cd6170c06a800904ce479200ac2670519004e00287350b861c943eb822e801318bc2f885f30bea18c418986350c5e07a2003c6250a55001600a8005000e131c1298030800f001400a8625013a0024bb981a5072605f40c280130e0a10cc351801902e627540f181db020a018400398510d860774b24846707a6222c22a80cb0f1e26fc4e3920502b23cdc94280b1011a006cb848cbd199a3274416875a803755a4631936319990066053825b04be0b8c0098433002218940048393030a069400281e90b8e515400c983f004a006c022803708e6163a00dc1f30c4a00241c98185034a0b8c0f4809d002a0014009843304be171c12d94550032001cc1f85530e461a8c42f8120803351448f384d72485004e3128009034a13e404e8005002a0c841d28153020a19240b9856d04be096cb7f983f14b9002604e8005002a18944ef80090282289419083a902a604143248173003e096c9d48a5c801318942d34007892e007401240058c4a004c2fe85ff0726169c31280130bfe0e4c15a87d30aae043c1598585016e17f40fb8015000a0e941d681f5020a19240b9802300b5001631280130bfe0e4c15a87d30aae043c15b82b3057202742c28701016e17f42f885f703ee005400d885f014e00d400280f306be03940b98595000e5bf4136954d27fa0022002c5fd0aae043c01a8019000a3e6c7d48f6d1fba3f7c0198ac0806b03fc01140198aae043c04e803105c603fc0088005052a00bc84c8ff921ae00d402590cf191200640278074806b4654aaf84b90182013c7a9402382ce010c43581e88037004c04e801505e6134404f4013802a026401a801b10ae027c04c801b10b6215c2118023002613e404e883305720adc41881f701e60164168812f0c4a15d4076405982e6008c009809d1eaa144426b953131821544061812e803700d404c84230046004c00d82b5013a20d415c8833056e13e40a08831105e07dc00a837103ea04140b9805905e2215432780af06ea141cc60810c815f07a409c950e80b3005402c81f4806b026404e82b9056e13e40a0801513be02bc05996ff006a0b8c53440b387521924082801f02a902be04c8a2509f1027e210818c813300c4171801502e6027404f86f701e6159c07f801101f2026473a82951d41027e0b980150c4a0eb404f8105148207d204fc625074a0d9409d4099802a18940fa86f7074e159c0cb8603013e0a1a048c0110256125c002802508e63cb414490ce810f464c239918880d3466c7af8473231500d60b9825f006a0974008815b029e009414d810a809f013c84c90d90476203c859404f848208dc881880f21d100d62799190803b004400e814f051e3cb200ec01d0479006600c823c803b3f6414791248033434c14a8fd8802b00c42848035056e0054083801d013a006401281e30196146428e8d76802b005401a86f701fe159a01ac035002a0064012804f0d2e1a8403280ff05bd0196008806500d211bc8688289224101a61bb801080cb066c008404f803a00545228035013a614437a80190a124f7c28581e305bd00d61718015003a027435198510dea291400c850927be142c0f18308802b007400c8025002a090c92c8f65022205a400840158572005400e8019013a18940328423075a1a9c171820a802b12ec0278035003a027400c850900ca0384312801480cb07dc2848013004606d40f182ce809f07dc00e809d0032142431285610026008c15c93e1036900d60fb801d013a00642848625006a1584bb6801300460ae4154844f036a170432a816d019500d600e80190fae525a00ec0190a12189400e8a57006a051c3ac84e12c6a0e4a01ac0350a12007400c8027009e097401380252dfe0bda027c02713aa422c03440358a12007452b8035004e097c1fd40358c4a051c00ac42300290076312809d003a20d430085fd0032) (ReplayFast.packedGroup 6 0x86c81a401585aa004c7c68015211a0a6c0a340159f1a03dc7f880a9086640d40668039054602ec82888d3119e0174912908f04360afc848903f00ee633484482351016417a009d085010e004c0389049004a00f400a88ff2496010482d8027289e0afc84081a5136662547f74027804e010600a88ff24960094043801300e240bc824823520760afc84082bd13663fba00ac013205e005483b808700e2010201ec025002640bc00a8f07011e0904013c80f20b5009604e80872092020c01383b706ce009400c86cd097a3dfc2404027a0da009c1619080804f004c817801520ee021c038820311fe41240ca82bb207500961db83670b02006200ac025123e235400a84b9002640bc0439049042a3e0a012c087002601c482480831f0602ac139826f0dde0d9c04c9080802b0054acd8f07010e004c81790491f06022c7f782bd2076265c1629080802b004c817907d0d12021c038904901060274065807b04863e0c35080ab0072005447588ff120a492c49d802506ce41b4013803d01160b047f74027810e020c824801300e2090c7c180ab205e41f4344803911d623fc92589051276009403981f912aa009cb89861f08f1009e84280610ac6004c817907d0d12210c058885f0012420c02c87cb0f6611aa012c27507461ba4421873a802b004c043824320fa0274065807b1d223a4c01384db012e00548428481009e1fa40128093110e49541f380870106006403981f90a65024e0439049010641b407c83670031009602d8799004901ee009902f0d121b1c043801300e240bc82482431f061a84adf890711aa01ec25c824e80f7004c0439049015601c405e804b295e4032009c0872092020c009828f1f05004e009825d010e4124155907f0dda3e0c0558083034a5f6484188470686487c83b4013855641fc043904901063c1c009905b012641f40478247243e0bbc12480cb20761dfc02a908100f60266161906c8127097c10740138026023c02481a4811f41f4783808f20ed021e04980870655024e7c1902f025200e415b82a305720acc04e8fef20fe420481d80cb0d1e15043bf907d101e0d0482d408b818e00c2043c77d053e00141d982a520fd01fe04e80c280e741241b4905280a35df400cc0190261010e052832a803304ac00c8c748057116c046809880371d3ca2440198032022c09b8d4d01ea0b6c6a94019811604dc6a68019235e26644a580f508020edc98e80db1aa2010c0a3401981ea006c04581371a9a16f4043812b00a22b6c2bd8c9b1b4200644ad8d750c7e23c44cc8117129613e416d8def005603646f6402b8fda027406580292886100200cc08700a236843f6812b19362b6c07a808b026e353403f801b0c460404039804f012600646f6806f022e0f441c981130baa17d401540198256021c64d857b01ea022c09b8d4d00320b6c6f74101803604ac0438c9b026615ec07a808b026e35342de888102ae17642eb860b021d036e07a801b011604dc6a685bd010e04ac03580db0202326c099888102ae17642eb860b12b6043e47681bb1bda00646f7410181ea022c09581371a9a01ac00d8607110231d206dc0f5011604dc6a680870256006c21c876b0af5022e03f812b0036069408b808b00d6040c9e18d4d01b605442b9834d0871036e0458103278635342c280870c16181c4ad80db1bd903d603f801b069a04c2043c087011700440a34087802e171430f805123de03fc1c5810302424f0c3f68d4d02de139a03fccd9002e054c045807f0a66021c30f80ff0715021e66c81530116005c03f853300d605146a6801b010e16fc08781a50726168c08080f50bd618146a3863f0656352c28b8a39132235244ae81690a01043e66c81530116005c09a83570fda006c0a69511025e19840878e8a82a700440b3414582a604dc9e1814512520274065809b02c6352c6a38d491aa2258c6a94153810e04dc9e1814512520274065809b02c6351c6a48d51085e354a067c619026e033a043c087002206e209acd2f00a3027409a805102a604c2028c1b101960c5c00d861902c6543c04d8137019e4f0c0a2805107ba16a4a1b84dc814717ac0b840098146002401240158c4e0054326400b81e2002a015c187012e00ac330816c814b01cc499851d0d8e26444ae92cf2ac60292067c627019d05de04e84848037006c608417588b6023428241738a3a0caa0b7c63702a634ba04dc13700fb18642e5813b0c99006e00b80370272069408b816f00d6006c03e809519b2026c1958d4b0e6e351a0b7c13102720b440a991bf1a5d05b602d85b08023017c008416988aa4e4c22d415382a6017c0a34167837233620b2c70d0655054e0b38165043e054c608416582ce005c01b8d4d02ca35349618c1082cf04ac6a58d4d0c0e16d463a83bf2f7a35320b2c04517d5056e002814682ab116c2824051869204d41df8153026e014409b861902aa09848e041558b6616fc067c0cf0c99054e0228d4c826b04ac63a4045828e16f41a48135000a109c022815307720e54bb0806b0021054e0958ca0829f013c22d8024808b010c0358044820f116c2804031820e00c2049c093006102360468030810f021c0184095812a00c20a3c4ff0061051629e8030827714c40184105820a00c207dc0fb006103fe07f8030820304040184103820600c2045c08b0061)))) (q (q (ReplayFast.packedGroup 6 0x105c2f385e9068a53244c6898f240a25940148119085a51c409c84c90142120c2f184a311025e44036800f297100a6090825501e253244c789650c22059409584171022203c1a28029090601bc440806b005a02842ee808d029d00b6090825501e2063ca64898f005a045c4c681590aaa184409584170856159425f802b00ce061ca4e85dd08aa58bc01d9449076e1d1c039402d92ca0594092863d099500a604a8139024203c4a64898d0b6a1554308812b082e005c0d28585022e048c093802927ae1d1c215819304f6016c2ee80790b161284032949d00b100860bf854c802b00540108416802b0b4424181630806017404d801504b1003605d800d005a051c03f82f104b65bfc03f814300d2462c0578121233e00fc53483e304aa4084247818f0c7900fe16885cb066d00b61978146801b00340b2832f0e0a02ec134803f0d3a012490f9251053e05a401680fd023e0434153403f801a1c140b2832f048609a418a802f056a0ce409080cb072e0eec0b0400d817600348cf908d007e0204870869305e203f407d960b201102060e1829e807f00348468137001a02ec000919f10924234361803f02ce036c07a810507b500fe00680bb04ae44c48cf86c3048603f41d7804929aa05a4055918b2042066434885650c7a286407485ab091e197c4a7817901d5003606286c3007e211404083970242003412a80f10312264c4e180d2801b048404080830dea1bcc37886f70d8618bc30c800d012202cc0c2816308050246090818d02761392040c075002e1a5c04186f700c201dc37980b10652468c13481a502720a3201fc0830de61bdc374869700ee01d403f801701763ba47759091226609a47f580ab1006204c04e816b2046020430c809100c202c413a8329066a246c188828d0172239c084814d231e00fc08e4091872e0d9c12a89e90805020605d8eeb1dd201dc03f80910102481c1b4913a82d7065c0cf8090810f021c3a3816a832702340e0419180fe051a05dc8070ffa203405d86a7060e082c0a340bb900e02ec0a34023804609ea05ec10301fe004a004c04f0011017630c81370125011e00283b70772011c02e407380e60caa005c00b017900d6195800b0069006e00d832a802b00541954009801600220c7c1e70655063630b832a8293002c0a440bb801602ec195418b80162c020b5c16b065503ce00580f2817302e4195418984ca0caa03fc00b00fd061e24e832a805300a4195418593b60caa053c00b014e0caa0bdc17b06550276005809d065506060ea832a81330cac005809882ff258c195417d9d320caa0bcc31b065505c6577832a81230cac0058090811f023c195416f93a60caa041c00b01060caa0b6c96d065501d6195800b00e901de005807682d3002cb7b4167ad2a0caa0afc00b2b3505769c7832a82af49941954153801654320a8c00b103d052e3a7832a828b002c6d9413d801636d209ac00b1af904c60058e40825f002c722412980163232090c00b0bbd047e0058d748227002c65e41118016305a087c00b184d042e0058d348203002c6d840f98a1e0caa07ac519065503c628d832a81db002c72340e780162fda072c00b189d038e0058c4c81c3002c5f840db801635da06cc78d065503560058b0881a71e3c19540d1801632fa066c00b1af5032e0058c7a8193002c0198cbe815f002c19580af05a5031e3bc97950bfa0702061c00b1ae503060129074817f04e4278405b80b60712039c77d00e500d63be95f0803300d400c404586c6011205dc77d022102e63be836e816f4b5400c400d86c6003205ac429003102ce1b1810a8163034400c408981120062057c77d018502b62978018814f1df429240a586c6184a04ec77d1ef502663be80e0812f1aac00c40938a6e0062048c77d1cc5023e3be852881170c0400c4087af4a0062041c77d318d0206515801880eb1df4b91405f81920062019c033003101760e3801880af56d400c405584020062023c8350031010641d80188077062c00c402587be006200fc36300bd002e0a3800b0c4614dc29385f50bf60504077815d05c9004617082550806104c20b400b820a188c04e814701de001400f800b09c613842c289d50d3604dc0ce84bb0486034c240805c8017007c0a380ef013a188c06a80b50d2e1bd424284df00ea27540058010803f03bc0a3809d0196188c020801f0572039407386f10d42020c023401f8c460274065814701de010400284b900aa137c75f80ed0b0a04dc07d80ff04f6009415982b5017e00ec7b080811186015c00f80c080ab032c35089d501e20152020c4e113aa0102005c0af016e03c405a80b3001602b42f683888107161407f802480f7005c3344077813a5c4a039c4f90726189405f4071809613542b880a680cb14cc05c406185d2006202ec279013a03c4178405984fe006202ac38302961e0c2634053802e156c3f48052808307d409e84bb02bd00f61f380188073060400c402f84f20062013c0e327c90096048806504f50056201874f0bb9000e04e80151e16000c7c68031005e0adc828811f015606e415580bb206a234c46783cb1192422434b82bd207e5f940ca80552d16423c35984848007004c04e80cb211a1e1484480151e160b547c681a50b0a00bc14d84c5157606e400188d3244a254c4fa907b0096207c34d909124a2) (q (ReplayFast.packedGroup 5 0x1fa40438637001a008401c85148043002407880bd018a008408280fb02ba3d6c7f09005074224f433e4021801218dc0788097007d003600680070805007609b801c80330034201401181ea004a006c0490272056c004812b001a00640128011082a00b404d85ad03020082008c00905a2011c43b82d1025602f48df8010804b00240958877001a20b400c8521014a0b442e685470a76182407885b513ca02f43f291bf0bc9003601980490116003402b842500920b4401d803310ee015c28a8025001200cc006804905a2015c2a380f100810036004816510860124019887700760b4400b8515001a0094014908d005e069403a8077119a048c1888060809300642414033803200cc16884828083104c2f24025827e00941ac80b71d824d1c0568879083d00ce00c8041001203c405f4019801200cc00c804781e20952020c8770081006643b8019006601060a3803f820a001403f80990a2a465a019c137003304ac00c80cf00650066004803f01ea006401a80128033002401f80190c320104212854902ae25bc4f6817d0125010600485bf0c22208c02081330bba002431584a102ae05b44b5858704c22582020c0090b3605c40a5847102de05fc22c402b82a600aa01fc07d00670064016c8770a2a051c014c07f0132423200ec13b002500662b5805700320f2420b401992520954004814d125215ac02b80f100c50026090812b0052002400c80d1003a044a00cc0090032036c01482d101c6007609b89288033002400c80db026e24a4014816301d900660148009003205ec06d81371252026c0984019801200a402e812f0066017c06f81008013002401480cc8013032c0048005003a00b401c8005005a189400c8033027900b608a80450a1205cc0a48135018e042a00ec00901960f0cb178a0313de21f40a58747002e007408a818b018614243eb857908ca04b4218401d93a200cc08540098012047c01681108013158c00e80090196062c09a4009803a0024014803f019204a201fc03f00ae04e4019810e807f00a431b80e301da14540a281390786030200ec0090052032c00e80cd00ae04e402a810e803b0eec3038183136a5ff40a34009803a002401480cb14c2047c01683d301c500b600b8036803b002406593bf14c2039406a8037023d0026016803b007e011c2a2813901c203941e38413267e1424053817301ce116c00e8008807f18dc01480d101c603b428a813908261424001402d805200e400280cc8053003c090401580820db405a400d801a003e0578146801b003400a80bb068a04ac12a8417001e123cb52992911f2120a007c12104aa03c430881650256) (ReplayFast.packedGroup 4 0x3c610401d801e318200cc00f1b19005e0078cc48023003c647400b801e364a003c00f1909000e0c88009001603d400e8003000e056c3bc8514800f000c0118011026e03ec28185eb0bfa023c003800f0012004407d85030146045c01186c3001603d42828455121612cc23185990006201400b884b1b190046008800b8016064c0aa85eb0bfe03ec1c5400b804e033c00180230c62006407d80d7028206940058515009e0214029802a8033008c0678003020e17ac2fe8779011d002e40283028007002400794e5001603d4078800301f6041c0c881d11b25002e004800b0322297a005c0230d36057c0058031034a035c06e807b02a5002e004800f0016033c01186c301f605d408387470bd617f405180d902a2271c1fe92850312364a005c0230d36002c025804d034a027c07d81b90031008e0048025005203d401680ff01f63d6c01190051fc2464c0548009005e01fc0df9196805f0ebc1e590d8805b000c012c0250053053c013c0ff01ee161408340258012009407a8147004e01fc19085fd06d90096012815b0a2900460088008804b002407a801c8033046c0bb4015802a1452007c00f001b051c006807f0132007c000400d801a00640b18254801b003403f8039003100360a3800d004306a4049400d8012003431b80210a2a))) (q (q (ReplayFast.packedGroup 3 0x7c0138049020a000a00fc003020a187c0a3800181e601fc000801f0125006609c85cd027200fc00a93b5131e012400c4021827200540d280190016045c020401b805e00ac012804d007100560a3801b019e00bc00a807f01e6000400f8020805f00bc019802a802b033c082807f01e6000400f8015232d006e04680028013006c004400d80860032022c045001901360d9800c80970454006404982320022023ca2900110106a388008807f1824004400f801e2c6a01dc3bf001900e60078db6806703e4004403181ea0022017c0f1001100b60078cf68057003c7284029801e33e2013c00f18b500960078c568047) (ReplayFast.packedGroup 2 0x4ac00780150062001c00b80470e8e006402580450021006601e8088802f04ac007814d0036005c01d8038800f000c0078015001a001c009c0ef0059001e00a800f025600c4023874700a2012c003400f8026007400780370041004e00a8031003213a401a80230272004a00cc03f002a4ed44c78019004a)) (q (ReplayFast.packedGroup 1 0x40c005803f002a03cc03f800102ce3c24038990c8007002c001800f002a00340098015001e00fc9da898d02b2001c0068457001203bc01440078006) (ReplayFast.packedGroup 0 0x51c00281470006186409b80008007051c0018105034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39291 : (runProg 6 (evenMask 217) (s39291,get4 s39291 0) p39291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h78 h87 h88 h90 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3085 124),(R Z7144 u64 64),(R u1 Z3 1)⟩,⟨(R Z905 u26 26),(R Z3992 u8 8),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z4957,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2327 109),Z5763,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z174,Z3237,(R Z7385 u16 16),Z174⟩,⟨(R u87 Z1083 87),Z4364,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1869,(R (R Z5242 u26 26) u90 90),Z1869,Z1869⟩,⟨Z2522,Z6202,Z2522,Z2522⟩⟩,⟨⟨Z397,Z3489,Z7552,Z397⟩,⟨(R Z1276 u26 26),Z4628,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2044,(R (R Z5434 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u113 Z2726 113),Z6758,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z633 45),Z3722,(R Z7814 u64 64),(R u45 Z633 45)⟩,⟨Z1503,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1503,Z1503⟩,⟨(R u43 Z2213 43),(R (R Z5633 u26 26) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2843,(R (R Z6925 u16 16) u70 70),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3105,(R Z7289 u64 64),(R u65 Z27 65)⟩,⟨(R u87 Z968 87),Z4062,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4989 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2363 109),Z5788,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z191,(R u124 Z3301 124),Z7414,Z191⟩,⟨(R u88 Z1123 88),(R (R Z4440 u26 26) u90 90),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u45 Z1892 45),Z5266,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2554 113),Z6328,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3525,Z7613,(R (R Z485 u14 14) u26 26)⟩,⟨Z1369,Z4714,Z1369,Z1369⟩,⟨Z2076,Z5483,Z2076,Z2076⟩,⟨Z2764,Z6800,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z713 78),Z3773,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R Z1543 u14 14),(R Z4849 u8 8),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u107 Z2233 107),Z5657,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2877,(R Z6943 u70 70),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3153,(R Z7321 u16 16),(R u1 Z45 1)⟩,⟨Z1003,(R (R Z4202 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1771,Z5020,Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),Z5821,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3333,Z7457,(R (R Z271 u8 8) u14 14)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4472,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1955,Z5291,Z1955,Z1955⟩,⟨Z2626,Z6442,Z2626,Z2626⟩⟩,⟨⟨(R u107 Z551 107),Z3614,(R Z7740 u64 64),(R u107 Z551 107)⟩,⟨Z1411,(R Z4750 u8 8),Z1411,Z1411⟩,⟨Z2092,(R (R Z5597 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2784,Z6851,Z2784,Z2784⟩⟩,⟨⟨Z767,Z3827,Z767,Z767⟩,⟨Z1579,(R Z4870 u8 8),Z1579,Z1579⟩,⟨(R u107 Z2269 107),Z5709,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2946,(R Z7001 u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3197,(R Z7362 u16 16),(R u65 Z125 65)⟩,⟨Z1029,Z4268,Z1029,Z1029⟩,⟨(R u107 Z1827 107),Z5049,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2505 49),Z5996,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z335,Z3390,(R Z7485 u64 64),Z335⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4540,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨(R Z1992 u70 70),(R (R Z5345 u26 26) u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u124 Z2671 124),(R Z6626 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z596,Z3665,(R Z7786 u64 64),Z596⟩,⟨(R Z1460 u90 90),(R Z4791 u8 8),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5615 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2818,(R Z6882 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z817 78),Z3878,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1610,(R Z4899 u8 8),Z1610,Z1610⟩,⟨(R u45 Z2309 45),Z5731,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3011 43),(R (R Z7026 u64 64) u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3092 124),(R Z7169 u64 64),(R u1 Z8 1)⟩,⟨(R Z930 u90 90),(R (R (R Z4000 u8 8) u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u88 Z1656 88),Z4961,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u45 Z2331 45),Z5768,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z178,Z3246,(R (R Z7391 u16 16) u64 64),Z178⟩,⟨Z1100,(R (R Z4422 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1876,Z5247,Z1876,Z1876⟩,⟨(R u49 Z2526 49),(R Z6258 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3496,Z7580,Z406⟩,⟨Z1293,Z4646,Z1293,Z1293⟩,⟨Z2049,(R (R Z5438 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2742,(R Z6775 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3739,(R Z7822 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1514,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1514,Z1514⟩,⟨(R u43 Z2218 43),(R (R Z5638 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6929 u16 16) u70 70),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z3117 45),(R Z7297 u16 16),(R u65 Z32 65)⟩,⟨(R u87 Z979 87),Z4076,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4997,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5792,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),(R u124 Z3307 124),Z7419,(R u1 Z195 1)⟩,⟨(R u88 Z1132 88),(R (R Z4448 u26 26) u90 90),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1913,Z5271,Z1913,Z1913⟩,⟨(R u113 Z2558 113),Z6366,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3557,(R Z7622 u64 64),(R u78 Z498 78)⟩,⟨Z1387,(R Z4734 u8 8),Z1387,Z1387⟩,⟨Z2080,Z5494,Z2080,Z2080⟩,⟨Z2771,Z6810,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z720 78),Z3799,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u78 Z1553 78),(R Z4855 u8 8),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2237 107),Z5670,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2883,(R Z6953 u70 70),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3177,(R Z7326 u16 16),(R u65 Z69 65)⟩,⟨(R u88 Z1016 88),Z4208,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1775,Z5031,Z1775,Z1775⟩,⟨Z2481,Z5839,Z2481,Z2481⟩⟩,⟨⟨Z315,Z3353,Z7463,Z315⟩,⟨(R u87 Z1187 87),Z4492,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1964,Z5303,Z1964,Z1964⟩,⟨(R Z2649 u60 60),Z6536,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u107 Z558 107),Z3618,Z7769,(R u107 Z558 107)⟩,⟨Z1419,(R Z4772 u8 8),Z1419,Z1419⟩,⟨Z2096,(R (R Z5601 u26 26) u90 90),Z2096,Z2096⟩,⟨Z2790,Z6857,Z2790,Z2790⟩⟩,⟨⟨Z775,Z3842,Z775,Z775⟩,⟨Z1588,(R Z4876 u8 8),Z1588,Z1588⟩,⟨(R u107 Z2273 107),Z5713,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7005 u70 70),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨Z139,Z3204,(R Z7366 u16 16),Z139⟩,⟨(R u88 Z1033 88),(R (R Z4317 u26 26) u90 90),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1837,Z5207,Z1837,Z1837⟩,⟨(R u113 Z2509 113),Z6008,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3417,Z7525,(R u87 Z342 87)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z4560,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z1996,(R (R Z5350 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2681,(R Z6710 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z603,Z3680,Z7791,Z603⟩,⟨Z1471,(R Z4795 u8 8),Z1471,Z1471⟩,⟨Z2177,(R (R Z5619 u26 26) u90 90),Z2177,Z2177⟩,⟨(R u87 Z2822 87),(R Z6888 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z828,Z3882,Z828,Z828⟩,⟨Z1614,(R (R Z4924 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u109 Z2314 109),Z5737,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7033 u64 64) u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3097 124),Z7189,(R u65 Z19 65)⟩,⟨(R Z934 u90 90),(R Z4014 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u88 Z1665 88),(R (R Z4980 u26 26) u90 90),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u45 Z2337 45),Z5773,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z183,Z3262,(R (R Z7397 u16 16) u64 64),Z183⟩,⟨Z1104,(R (R Z4428 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1882,Z5257,Z1882,Z1882⟩,⟨(R u49 Z2530 49),(R Z6270 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3503,Z7598,(R u65 Z446 65)⟩,⟨(R Z1304 u90 90),Z4676,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2054,Z5443,Z2054,Z2054⟩,⟨Z2750,Z6785,Z2750,Z2750⟩⟩,⟨⟨(R u109 Z660 109),Z3760,Z7833,(R u109 Z660 109)⟩,⟨Z1518,(R Z4839 u8 8),Z1518,Z1518⟩,⟨(R u43 Z2224 43),(R (R Z5643 u26 26) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2867,(R Z6933 u70 70),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3137 109),(R Z7303 u16 16),(R u1 Z37 1)⟩,⟨Z986,Z4100,Z986,Z986⟩,⟨Z1748,Z5004,Z1748,Z1748⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5798,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3317,Z7446,(R u65 Z232 65)⟩,⟨(R Z1146 u70 70),(R (R Z4453 u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1930 109),Z5276,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2588 49),Z6414,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z512,Z3585,(R Z7629 u64 64),Z512⟩,⟨Z1394,(R Z4740 u8 8),Z1394,Z1394⟩,⟨Z2084,(R (R Z5588 u26 26) u90 90),Z2084,Z2084⟩,⟨Z2776,(R Z6817 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z724,Z3816,Z724,Z724⟩,⟨(R u78 Z1561 78),(R Z4860 u8 8),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u107 Z2241 107),Z5682,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2887,(R Z6963 u70 70),Z2887,Z2887⟩⟩⟩,⟨⟨⟨Z88,(R Z3182 u64 64),(R (R Z7331 u16 16) u64 64),Z88⟩,⟨(R u88 Z1020 88),Z4220,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1781,Z5036,Z1781,Z1781⟩,⟨Z2485,Z5845,Z2485,Z2485⟩⟩,⟨⟨(R Z326 u23 23),Z3373,Z7469,(R Z326 u23 23)⟩,⟨(R u87 Z1191 87),Z4508,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1972,Z5312,Z1972,Z1972⟩,⟨(R u124 Z2659 124),Z6588,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z586 u16 16),Z3633,Z7776,(R Z586 u16 16)⟩,⟨Z1445,(R Z4776 u8 8),Z1445,Z1445⟩,⟨Z2100,(R (R Z5606 u26 26) u90 90),Z2100,Z2100⟩,⟨Z2801,Z6865,Z2801,Z2801⟩⟩,⟨⟨(R u78 Z806 78),Z3861,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1602,(R Z4884 u8 8),Z1602,Z1602⟩,⟨(R u107 Z2277 107),Z5719,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z2975 124),(R Z7012 u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z156,Z3208,(R Z7373 u16 16),Z156⟩,⟨(R Z1064 u23 23),Z4324,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1851,Z5218,Z1851,Z1851⟩,⟨(R u113 Z2513 113),(R Z6068 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3439,Z7533,(R u87 Z346 87)⟩,⟨(R u88 Z1241 88),Z4600,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2017,Z5372,Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R Z6721 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z612,Z3690,(R Z7796 u64 64),Z612⟩,⟨Z1493,(R Z4804 u8 8),Z1493,Z1493⟩,⟨Z2199,(R (R Z5624 u26 26) u90 90),Z2199,Z2199⟩,⟨(R u87 Z2829 87),(R (R Z6901 u16 16) u70 70),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3886,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1618 87),Z4929,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2319 109),Z5743,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3041 107),(R (R Z7067 u16 16) u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3101 124),(R Z7226 u64 64),(R u65 Z23 65)⟩,⟨(R Z959 u23 23),(R Z4036 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u88 Z1669 88),(R (R Z4984 u26 26) u90 90),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5781,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z187,(R u124 Z3295 124),Z7405,Z187⟩,⟨Z1114,(R (R Z4432 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1887,Z5261,Z1887,Z1887⟩,⟨(R u113 Z2550 113),Z6298,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z463,Z3519,Z7602,Z463⟩,⟨Z1361,Z4696,Z1361,Z1361⟩,⟨Z2061,Z5473,Z2061,Z2061⟩,⟨Z2756,Z6789,Z2756,Z2756⟩⟩,⟨⟨(R u78 Z700 78),Z3764,(R Z7842 u64 64),(R u78 Z700 78)⟩,⟨Z1528,(R Z4844 u8 8),Z1528,Z1528⟩,⟨(R u107 Z2228 107),(R (R Z5649 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2872,(R Z6939 u70 70),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 Z3145 109),(R Z7311 u16 16),(R u1 Z41 1)⟩,⟨Z993,Z4120,Z993,Z993⟩,⟨Z1756,Z5014,Z1756,Z1756⟩,⟨Z2446,Z5807,Z2446,Z2446⟩⟩,⟨⟨(R Z244 u70 70),Z3322,Z7453,(R Z244 u70 70)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z4462 u26 26) u90 90),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1943,Z5283,Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6426,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3601,(R Z7722 u64 64),(R u107 Z542 107)⟩,⟨Z1407,(R Z4744 u8 8),Z1407,Z1407⟩,⟨Z2088,(R (R Z5592 u26 26) u90 90),Z2088,Z2088⟩,⟨Z2780,(R Z6847 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z748 u16 16),Z3821,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1573,(R Z4866 u8 8),Z1573,Z1573⟩,⟨(R u43 Z2246 43),Z5696,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2924 113),(R Z6968 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3188,(R Z7353 u16 16),(R u65 Z115 65)⟩,⟨Z1025,Z4240,Z1025,Z1025⟩,⟨(R u43 Z1792 43),Z5043,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2492 49),Z5868,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z331,Z3382,(R Z7478 u64 64),Z331⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4524,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1983,(R (R Z5341 u26 26) u90 90),Z1983,Z1983⟩,⟨(R u124 Z2665 124),(R Z6598 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z591 u16 16),Z3641,(R Z7781 u64 64),(R Z591 u16 16)⟩,⟨(R u124 Z1449 124),(R (R (R Z4786 u8 8) u26 26) u90 90),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5610 u26 26) u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2813 u23 23),Z6872,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z812,Z3874,Z812,Z812⟩,⟨(R u87 Z1606 87),(R Z4890 u8 8),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2301 45),Z5724,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2986 124),(R Z7022 u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3232 u64 64),(R Z7379 u16 16),(R Z164 u8 8)⟩,⟨(R u87 Z1070 87),Z4338,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1859,(R (R Z5238 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2517 113),Z6118,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z386,Z3464,(R Z7538 u64 64),Z386⟩,⟨(R u88 Z1247 88),Z4608,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2025,Z5417,Z2025,Z2025⟩,⟨(R u113 Z2718 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z616,Z3710,(R Z7807 u64 64),Z616⟩,⟨Z1498,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1498,Z1498⟩,⟨Z2204,(R (R Z5628 u26 26) u90 90),Z2204,Z2204⟩,⟨(R u87 Z2833 87),(R (R Z6919 u16 16) u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z3976 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1646 u16 16) u24 24),Z4946,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u109 Z2323 109),Z5749,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3079 124),Z7076,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3087 124),(R Z7157 u64 64),(R u1 Z4 1)⟩,⟨Z906,(R (R (R Z3997 u8 8) u26 26) u90 90),Z906,Z906⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z4958,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2328 109),Z5764,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z175,Z3238,(R Z7386 u16 16),Z175⟩,⟨(R u87 Z1084 87),Z4366,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1870,(R (R Z5243 u26 26) u90 90),Z1870,Z1870⟩,⟨(R u49 Z2523 49),(R Z6242 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u88 Z398 88),Z3491,(R Z7556 u64 64),(R u88 Z398 88)⟩,⟨(R Z1278 u26 26),Z4632,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2046,(R (R Z5435 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2731,(R Z6766 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u45 Z634 45),Z3733,(R Z7816 u64 64),(R u45 Z634 45)⟩,⟨Z1509,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1509,Z1509⟩,⟨(R u43 Z2214 43),(R (R Z5634 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2846,(R (R Z6926 u16 16) u70 70),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z3108 45),(R Z7292 u64 64),(R u65 Z28 65)⟩,⟨(R u87 Z969 87),Z4064,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z4990 u26 26) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5789,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z192,(R u124 Z3302 124),Z7415,Z192⟩,⟨(R u88 Z1125 88),(R (R Z4442 u26 26) u90 90),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z1899 45),Z5267,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2555 113),(R Z6346 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3528,(R Z7617 u64 64),(R u78 Z486 78)⟩,⟨Z1371,Z4716,Z1371,Z1371⟩,⟨Z2077,Z5484,Z2077,Z2077⟩,⟨Z2768,Z6802,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z716 78),Z3793,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z4850 u8 8),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2234 107),Z5661,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u88 Z2879 88),(R (R Z6945 u64 64) u70 70),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3158,(R Z7322 u16 16),(R u65 Z63 65)⟩,⟨Z1004,(R (R Z4203 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1772,Z5021,Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),Z5828,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z272 u14 14),Z3339,Z7458,(R Z272 u14 14)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4478,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1956,Z5293,Z1956,Z1956⟩,⟨Z2628,(R Z6446 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u107 Z554 107),Z3615,(R Z7747 u64 64),(R u107 Z554 107)⟩,⟨Z1412,(R Z4768 u8 8),Z1412,Z1412⟩,⟨Z2093,(R (R Z5598 u26 26) u90 90),Z2093,Z2093⟩,⟨Z2785,Z6852,Z2785,Z2785⟩⟩,⟨⟨Z772,Z3829,Z772,Z772⟩,⟨Z1582,(R Z4871 u8 8),Z1582,Z1582⟩,⟨(R u107 Z2270 107),Z5710,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2952,(R Z7002 u70 70),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3198,(R Z7363 u16 16),(R u65 Z127 65)⟩,⟨Z1030,Z4272,Z1030,Z1030⟩,⟨(R u107 Z1828 107),Z5050,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2506 113),Z6005,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3412,Z7492,(R u87 Z336 87)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4548,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R Z1993 u70 70),(R (R Z5346 u26 26) u90 90),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u124 Z2672 124),(R Z6686 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z597,Z3671,Z7787,Z597⟩,⟨Z1466,(R Z4792 u8 8),Z1466,Z1466⟩,⟨Z2155,(R (R Z5616 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2819,(R Z6883 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z818 78),Z3879,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1611,(R Z4900 u8 8),Z1611,Z1611⟩,⟨(R u45 Z2310 45),Z5733,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3016 43),(R Z7027 u70 70),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3093 124),(R Z7175 u16 16),(R u1 Z9 1)⟩,⟨(R Z931 u90 90),(R Z4004 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u88 Z1659 88),Z4962,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u45 Z2332 45),Z5769,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z179,Z3258,(R Z7392 u16 16),Z179⟩,⟨Z1101,(R (R Z4423 u26 26) u90 90),Z1101,Z1101⟩,⟨Z1877,Z5248,Z1877,Z1877⟩,⟨(R u49 Z2527 49),(R Z6260 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3498,Z7588,(R u1 Z414 1)⟩,⟨Z1299,Z4648,Z1299,Z1299⟩,⟨Z2050,(R (R Z5439 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2743,(R (R Z6778 u16 16) u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3756,(R Z7829 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1515,(R (R (R Z4836 u8 8) u26 26) u90 90),Z1515,Z1515⟩,⟨(R u43 Z2221 43),(R (R Z5639 u26 26) u90 90),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6930 u16 16) u70 70),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z3119 45),(R Z7298 u16 16),(R u65 Z34 65)⟩,⟨(R u87 Z980 87),Z4080,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1731,Z5001,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5794,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),(R u124 Z3308 124),Z7420,(R u1 Z200 1)⟩,⟨(R u88 Z1134 88),(R (R Z4450 u26 26) u90 90),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1918 109),Z5272,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2575,Z6368,Z2575,Z2575⟩⟩,⟨⟨Z500,Z3559,Z7623,Z500⟩,⟨Z1388,(R Z4736 u8 8),Z1388,Z1388⟩,⟨Z2081,Z5499,Z2081,Z2081⟩,⟨Z2772,Z6811,Z2772,Z2772⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z3800,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1554,(R Z4857 u8 8),Z1554,Z1554⟩,⟨(R u107 Z2238 107),Z5671,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u88 Z2884 88),(R (R Z6958 u64 64) u70 70),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3179 u64 64),(R Z7327 u16 16),(R u65 Z70 65)⟩,⟨Z1017,Z4212,Z1017,Z1017⟩,⟨Z1778,Z5032,Z1778,Z1778⟩,⟨Z2482,Z5841,Z2482,Z2482⟩⟩,⟨⟨Z318,Z3357,Z7464,Z318⟩,⟨(R u87 Z1188 87),Z4496,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1966,Z5305,Z1966,Z1966⟩,⟨(R Z2650 u60 60),Z6578,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z559,Z3619,Z7771,Z559⟩,⟨Z1421,(R Z4773 u8 8),Z1421,Z1421⟩,⟨Z2097,(R (R Z5602 u26 26) u90 90),Z2097,Z2097⟩,⟨Z2792,Z6858,Z2792,Z2792⟩⟩,⟨⟨Z776,Z3843,Z776,Z776⟩,⟨Z1591,(R Z4878 u8 8),Z1591,Z1591⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5715,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R Z2971 u26 26),(R Z7006 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨Z141,Z3205,(R (R Z7369 u16 16) u64 64),Z141⟩,⟨(R u88 Z1034 88),(R (R Z4318 u26 26) u90 90),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1840,(R (R Z5209 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u113 Z2510 113),(R Z6042 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3418,(R Z7530 u64 64),(R u87 Z343 87)⟩,⟨(R u88 (R u87 Z1237 87) 88),Z4568,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2006,(R (R Z5351 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u49 Z2682 49),(R Z6712 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z605,Z3682,Z7792,Z605⟩,⟨Z1477,(R Z4797 u8 8),Z1477,Z1477⟩,⟨Z2178,(R (R Z5620 u26 26) u90 90),Z2178,Z2178⟩,⟨(R u87 Z2823 87),(R Z6892 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3883,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1615 87),Z4926,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2315 109),Z5738,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7036 u64 64) u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3098 124),Z7193,(R u65 Z20 65)⟩,⟨Z936,(R Z4016 u8 8),Z936,Z936⟩,⟨(R u88 Z1666 88),(R (R Z4981 u26 26) u90 90),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u109 Z2356 109),Z5777,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z184,Z3263,Z7401,Z184⟩,⟨Z1105,(R (R Z4429 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1884,Z5258,Z1884,Z1884⟩,⟨(R u49 Z2531 49),(R Z6272 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3505,Z7599,(R u65 Z449 65)⟩,⟨(R Z1305 u90 90),Z4680,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2055,Z5447,Z2055,Z2055⟩,⟨Z2751,Z6786,Z2751,Z2751⟩⟩,⟨⟨(R u109 Z663 109),Z3761,(R Z7836 u64 64),(R u109 Z663 109)⟩,⟨Z1519,(R Z4841 u8 8),Z1519,Z1519⟩,⟨(R u43 Z2225 43),(R (R Z5645 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2869,(R Z6936 u70 70),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z3139 109),(R Z7304 u16 16),(R u1 Z38 1)⟩,⟨Z989,Z4104,Z989,Z989⟩,⟨Z1753,Z5006,Z1753,Z1753⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5800,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3318,Z7447,(R u65 Z233 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z4454 u26 26) u90 90),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u109 Z1931 109),Z5277,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),Z6416,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3589,(R Z7632 u64 64),(R u43 Z519 43)⟩,⟨Z1397,(R Z4741 u8 8),Z1397,Z1397⟩,⟨Z2085,(R (R Z5589 u26 26) u90 90),Z2085,Z2085⟩,⟨Z2777,Z6833,Z2777,Z2777⟩⟩,⟨⟨Z738,Z3817,Z738,Z738⟩,⟨(R u78 Z1565 78),(R Z4862 u8 8),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨Z2242,Z5685,Z2242,Z2242⟩,⟨Z2893,(R Z6965 u70 70),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3184 u64 64),(R Z7347 u16 16),(R u1 Z89 1)⟩,⟨(R u88 Z1021 88),Z4224,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1782,Z5037,Z1782,Z1782⟩,⟨Z2486,Z5846,Z2486,Z2486⟩⟩,⟨⟨Z328,Z3375,Z7474,Z328⟩,⟨(R u87 Z1192 87),Z4512,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1975,(R (R Z5314 u26 26) u90 90),Z1975,Z1975⟩,⟨(R u124 Z2662 124),Z6590,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z587 u16 16),Z3635,Z7777,(R Z587 u16 16)⟩,⟨(R u124 Z1446 124),(R Z4779 u8 8),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2101,(R (R Z5607 u26 26) u90 90),Z2101,Z2101⟩,⟨Z2804,Z6869,Z2804,Z2804⟩⟩,⟨⟨(R u78 Z807 78),Z3866,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u87 Z1603 87),(R Z4885 u8 8),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5720,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2978,(R (R Z7015 u64 64) u70 70),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z161,Z3209,(R Z7374 u16 16),Z161⟩,⟨(R Z1065 u23 23),Z4326,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1853,(R (R Z5235 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2514 113),(R Z6078 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z348,Z3460,Z7534,Z348⟩,⟨(R u88 Z1243 88),Z4604,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2018,Z5381,Z2018,Z2018⟩,⟨(R u113 Z2712 113),(R Z6722 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z613,Z3691,(R Z7802 u64 64),Z613⟩,⟨Z1494,(R Z4805 u8 8),Z1494,Z1494⟩,⟨Z2201,(R (R Z5625 u26 26) u90 90),Z2201,Z2201⟩,⟨Z2830,(R Z6908 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3898,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1621,Z4936,Z1621,Z1621⟩,⟨(R u109 Z2320 109),Z5745,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3042 107),Z7069,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3102 124),Z7261,(R u65 Z24 65)⟩,⟨Z960,(R Z4044 u8 8),Z960,Z960⟩,⟨(R u88 Z1671 88),(R (R Z4985 u26 26) u90 90),(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u109 Z2360 109),Z5782,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z188,(R u124 Z3296 124),Z7407,Z188⟩,⟨Z1115,(R (R Z4434 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1888,Z5262,Z1888,Z1888⟩,⟨(R u113 Z2551 113),Z6314,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z474,Z3521,(R Z7604 u64 64),Z474⟩,⟨Z1362,Z4702,Z1362,Z1362⟩,⟨Z2063,Z5477,Z2063,Z2063⟩,⟨Z2757,(R Z6792 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z703 78),Z3765,(R Z7845 u64 64),(R u78 Z703 78)⟩,⟨Z1534,(R Z4845 u8 8),Z1534,Z1534⟩,⟨(R u107 Z2229 107),(R (R Z5652 u26 26) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u88 Z2873 88),(R Z6940 u70 70),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z3147 109),(R Z7314 u16 16),(R u1 Z42 1)⟩,⟨Z997,Z4194,Z997,Z997⟩,⟨Z1768,Z5015,Z1768,Z1768⟩,⟨(R Z2456 u64 64),Z5816,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3324,Z7454,(R (R Z268 u8 8) u14 14)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z4464 u26 26) u90 90),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1944,Z5285,Z1944,Z1944⟩,⟨(R u113 Z2614 113),Z6430,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3602,(R Z7732 u64 64),(R u107 Z545 107)⟩,⟨Z1408,(R Z4745 u8 8),Z1408,Z1408⟩,⟨Z2089,(R (R Z5593 u26 26) u90 90),Z2089,Z2089⟩,⟨Z2781,Z6848,Z2781,Z2781⟩⟩,⟨⟨(R Z749 u16 16),Z3823,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,(R Z4867 u8 8),Z1575,Z1575⟩,⟨(R u43 Z2247 43),Z5700,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2928 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3189,(R Z7356 u16 16),(R u65 Z116 65)⟩,⟨(R u88 Z1026 88),Z4246,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u107 Z1815 107),Z5045,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2495 49),Z5871,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3384,Z7479,(R u87 Z332 87)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4530,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z1986,(R (R Z5342 u26 26) u90 90),Z1986,Z1986⟩,⟨(R u124 Z2668 124),(R Z6600 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z592,Z3653,Z7782,Z592⟩,⟨(R u124 Z1457 124),(R Z4788 u8 8),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5611 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2815,(R Z6873 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z814 78),Z3875,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u87 Z1607 87),(R Z4894 u8 8),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2306 45),Z5725,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2989,(R Z7023 u70 70),Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z165,(R Z3234 u64 64),(R (R Z7382 u16 16) u64 64),Z165⟩,⟨(R u87 Z1071 87),Z4340,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1862,(R (R Z5239 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2518 113),Z6134,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u88 Z387 88),Z3465,Z7541,(R u88 Z387 88)⟩,⟨(R u88 Z1253 88),Z4616,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2026,(R (R Z5431 u26 26) u90 90),Z2026,Z2026⟩,⟨(R u113 Z2719 113),Z6739,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z617,Z3712,Z7808,Z617⟩,⟨Z1499,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1499,Z1499⟩,⟨Z2206,(R (R Z5630 u26 26) u90 90),Z2206,Z2206⟩,⟨Z2834,(R (R Z6922 u16 16) u70 70),Z2834,Z2834⟩⟩,⟨⟨Z883,(R Z3982 u8 8),Z883,Z883⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z4953 u26 26) u90 90),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u109 Z2324 109),Z5754,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3080 124),Z7078,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3089 124),(R Z7162 u64 64),(R u1 Z5 1)⟩,⟨(R Z907 u26 26),(R (R (R Z3998 u8 8) u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u88 Z1653 88),Z4959,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨Z2329,Z5766,Z2329,Z2329⟩⟩,⟨⟨Z176,Z3239,(R (R Z7387 u16 16) u64 64),Z176⟩,⟨Z1093,Z4368,Z1093,Z1093⟩,⟨Z1873,(R (R Z5245 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2524 49),(R Z6256 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u88 Z399 88),Z3493,(R Z7560 u64 64),(R u88 Z399 88)⟩,⟨(R Z1279 u26 26),Z4636,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2047,(R (R Z5436 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2734,(R Z6770 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3735,(R Z7817 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1510,(R (R (R Z4832 u8 8) u26 26) u90 90),Z1510,Z1510⟩,⟨(R u43 Z2216 43),(R (R Z5636 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2852,(R (R Z6927 u16 16) u70 70),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 Z3111 45),(R Z7293 u16 16),(R u65 Z29 65)⟩,⟨Z970,(R (R Z4070 u26 26) u90 90),Z970,Z970⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4991,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5790,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z193,(R u124 Z3303 124),Z7417,Z193⟩,⟨Z1128,(R (R Z4444 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u45 Z1904 45),Z5268,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2556 113),(R Z6348 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3553,Z7618,(R u78 Z492 78)⟩,⟨Z1383,Z4730,Z1383,Z1383⟩,⟨Z2078,Z5487,Z2078,Z2078⟩,⟨Z2769,(R Z6805 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z3794,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R u78 Z1548 78),(R Z4851 u8 8),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2235 107),Z5662,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u88 Z2881 88),(R Z6949 u70 70),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3165,(R Z7323 u16 16),(R u65 Z64 65)⟩,⟨Z1005,(R (R Z4204 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1773,Z5027,Z1773,Z1773⟩,⟨Z2479,Z5830,Z2479,Z2479⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3351,Z7459,(R (R Z273 u8 8) u14 14)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4480,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1959,Z5296,Z1959,Z1959⟩,⟨Z2634,(R Z6448 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u107 Z556 107),Z3616,Z7755,(R u107 Z556 107)⟩,⟨Z1413,(R Z4769 u8 8),Z1413,Z1413⟩,⟨Z2094,(R (R Z5599 u26 26) u90 90),Z2094,Z2094⟩,⟨Z2786,Z6853,Z2786,Z2786⟩⟩,⟨⟨Z773,Z3830,Z773,Z773⟩,⟨Z1584,(R Z4872 u8 8),Z1584,Z1584⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5711,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2963,(R Z7003 u70 70),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3199,(R Z7364 u16 16),(R u65 Z128 65)⟩,⟨Z1031,Z4284,Z1031,Z1031⟩,⟨(R u107 Z1830 107),(R (R Z5195 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2507 113),Z6006,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3413,Z7493,(R u87 Z340 87)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4552,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R Z1994 u70 70),(R (R Z5347 u26 26) u90 90),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u124 Z2674 124),(R Z6698 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z599,Z3672,Z7788,Z599⟩,⟨Z1467,(R Z4793 u8 8),Z1467,Z1467⟩,⟨Z2175,(R (R Z5617 u26 26) u90 90),Z2175,Z2175⟩,⟨(R u87 Z2820 87),(R (R Z6885 u16 16) u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z819 78),Z3880,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1612 87),(R Z4903 u8 8),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2311 45),Z5734,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3018 43),(R (R Z7030 u64 64) u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3094 124),(R Z7182 u16 16),(R u1 Z16 1)⟩,⟨Z932,(R Z4008 u8 8),Z932,Z932⟩,⟨(R u88 Z1662 88),Z4965,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u45 Z2334 45),Z5770,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z180,Z3260,(R (R Z7394 u16 16) u64 64),Z180⟩,⟨Z1102,(R (R Z4424 u26 26) u90 90),Z1102,Z1102⟩,⟨Z1879,Z5250,Z1879,Z1879⟩,⟨(R u49 Z2528 49),(R Z6262 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3500,Z7589,(R u65 Z434 65)⟩,⟨(R Z1301 u90 90),Z4654,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2051,(R (R Z5441 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2748,Z6783,Z2748,Z2748⟩⟩,⟨⟨(R u109 Z657 109),Z3758,(R Z7831 u64 64),(R u109 Z657 109)⟩,⟨Z1516,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1516,Z1516⟩,⟨(R u43 Z2222 43),(R (R Z5641 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z6931 u16 16) u64 64) u70 70),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R u45 Z3121 45),(R Z7299 u16 16),Z35⟩,⟨(R u87 Z981 87),Z4088,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1742,Z5002,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5796,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),(R u124 Z3309 124),(R Z7422 u64 64),(R u1 Z206 1)⟩,⟨(R u88 Z1136 88),(R (R Z4451 u26 26) u90 90),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1924 109),Z5273,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),Z6406,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3575,(R Z7626 u64 64),(R u78 Z503 78)⟩,⟨Z1389,(R (R (R Z4738 u8 8) u26 26) u90 90),Z1389,Z1389⟩,⟨Z2082,Z5505,Z2082,Z2082⟩,⟨Z2774,Z6812,Z2774,Z2774⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z3810,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u78 Z1555 78),(R Z4858 u8 8),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u107 Z2239 107),Z5674,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u88 Z2885 88),(R Z6961 u70 70),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3180 u64 64),(R Z7328 u16 16),(R u65 Z71 65)⟩,⟨Z1018,Z4216,Z1018,Z1018⟩,⟨Z1779,Z5034,Z1779,Z1779⟩,⟨Z2483,Z5842,Z2483,Z2483⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3359,(R Z7467 u64 64),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1189 87),Z4498,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1967,Z5306,Z1967,Z1967⟩,⟨Z2651,Z6580,Z2651,Z2651⟩⟩,⟨⟨Z565,Z3620,Z7772,Z565⟩,⟨Z1430,(R Z4774 u8 8),Z1430,Z1430⟩,⟨Z2098,(R (R Z5603 u26 26) u90 90),Z2098,Z2098⟩,⟨Z2793,(R Z6862 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R u78 Z804 78),Z3847,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1599,(R Z4879 u8 8),Z1599,Z1599⟩,⟨(R u107 Z2275 107),Z5716,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7007 u70 70),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨Z150,Z3206,(R Z7371 u16 16),Z150⟩,⟨Z1039,(R (R Z4319 u26 26) u90 90),Z1039,Z1039⟩,⟨Z1849,Z5211,Z1849,Z1849⟩,⟨(R u113 Z2511 113),(R Z6050 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z344,Z3432,Z7531,Z344⟩,⟨(R u88 Z1239 88),Z4592,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2009,Z5363,Z2009,Z2009⟩,⟨(R u49 Z2688 49),(R (R Z6715 u16 16) u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z608,Z3683,(R Z7793 u64 64),Z608⟩,⟨Z1480,(R (R (R Z4800 u8 8) u26 26) u90 90),Z1480,Z1480⟩,⟨Z2195,(R (R Z5621 u26 26) u90 90),Z2195,Z2195⟩,⟨Z2827,(R Z6895 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3884,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1616 87),Z4927,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2316 109),Z5741,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7053 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3099 124),Z7218,(R u65 Z21 65)⟩,⟨(R Z957 u23 23),(R Z4020 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1667,(R (R Z4982 u26 26) u90 90),Z1667,Z1667⟩,⟨(R u109 Z2357 109),Z5778,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z185,(R u124 Z3291 124),Z7402,Z185⟩,⟨Z1112,(R (R Z4430 u26 26) u90 90),Z1112,Z1112⟩,⟨Z1885,Z5259,Z1885,Z1885⟩,⟨(R u49 Z2532 49),(R Z6278 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3506,Z7600,Z455⟩,⟨Z1306,Z4688,Z1306,Z1306⟩,⟨Z2057,Z5454,Z2057,Z2057⟩,⟨Z2754,Z6787,Z2754,Z2754⟩⟩,⟨⟨(R u109 Z664 109),Z3762,Z7837,(R u109 Z664 109)⟩,⟨Z1521,(R Z4842 u8 8),Z1521,Z1521⟩,⟨(R u107 Z2226 107),(R (R Z5646 u26 26) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u88 Z2870 88),(R Z6937 u70 70),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3141 109),(R (R Z7306 u16 16) u64 64),(R u1 Z39 1)⟩,⟨Z991,Z4108,Z991,Z991⟩,⟨Z1754,Z5007,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5803,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3320,Z7450,(R u65 Z237 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z4455 u26 26) u90 90),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u109 Z1936 109),Z5279,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2603 113),Z6418,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3591,Z7701,(R u43 Z522 43)⟩,⟨Z1398,(R Z4742 u8 8),Z1398,Z1398⟩,⟨Z2086,(R (R Z5590 u26 26) u90 90),Z2086,Z2086⟩,⟨Z2778,Z6839,Z2778,Z2778⟩⟩,⟨⟨(R Z746 u16 16),Z3818,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1567 u90 90),(R Z4863 u8 8),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u43 Z2243 43),Z5686,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2898 49),(R Z6966 u70 70),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3185,(R Z7349 u16 16),(R u1 Z91 1)⟩,⟨(R u88 Z1022 88),Z4232,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1784,Z5038,Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z5864,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3378,Z7475,(R u87 Z329 87)⟩,⟨(R u87 Z1194 87),Z4516,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1980,Z5317,Z1980,Z1980⟩,⟨(R u124 Z2663 124),Z6592,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z588 u16 16),Z3637,Z7778,(R Z588 u16 16)⟩,⟨Z1447,(R Z4782 u8 8),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5608 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2809 u23 23),Z6870,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z810,Z3868,Z810,Z810⟩,⟨Z1604,(R Z4887 u8 8),Z1604,Z1604⟩,⟨(R u45 Z2299 45),Z5721,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2983 124),(R Z7016 u70 70),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3210,(R (R Z7376 u16 16) u64 64),(R Z162 u8 8)⟩,⟨Z1067,Z4328,Z1067,Z1067⟩,⟨Z1856,(R (R Z5236 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R Z6080 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z384,Z3462,Z7535,Z384⟩,⟨(R u88 Z1244 88),Z4605,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2020,Z5386,Z2020,Z2020⟩,⟨(R u113 Z2713 113),(R Z6724 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z614,Z3707,Z7803,Z614⟩,⟨Z1496,(R Z4808 u8 8),Z1496,Z1496⟩,⟨Z2202,(R (R Z5626 u26 26) u90 90),Z2202,Z2202⟩,⟨(R u87 Z2831 87),(R (R Z6917 u16 16) u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3926,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,(R (R Z4939 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u109 Z2321 109),Z5746,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3044 107),Z7072,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3103 124),(R Z7264 u64 64),(R u65 Z25 65)⟩,⟨(R Z962 u23 23),(R Z4048 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1674,(R (R Z4986 u26 26) u90 90),Z1674,Z1674⟩,⟨(R u109 Z2361 109),Z5784,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z189,(R u124 Z3297 124),(R Z7410 u64 64),Z189⟩,⟨(R Z1121 u24 24),(R (R Z4436 u26 26) u90 90),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1889,Z5263,Z1889,Z1889⟩,⟨(R u113 Z2552 113),Z6316,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3522,Z7608,(R (R Z480 u14 14) u26 26)⟩,⟨Z1365,Z4704,Z1365,Z1365⟩,⟨Z2066,Z5481,Z2066,Z2066⟩,⟨Z2759,Z6797,Z2759,Z2759⟩⟩,⟨⟨(R u78 Z709 78),Z3767,(R Z7847 u64 64),(R u78 Z709 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z4847 u8 8),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2230 107),Z5653,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u88 Z2875 88),(R Z6941 u70 70),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3150 109),(R Z7316 u16 16),(R u1 Z43 1)⟩,⟨Z998,Z4196,Z998,Z998⟩,⟨Z1769,Z5016,Z1769,Z1769⟩,⟨(R Z2457 u16 16),Z5818,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3325,Z7455,(R (R Z269 u8 8) u14 14)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z4466 u26 26) u90 90),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1949,Z5287,Z1949,Z1949⟩,⟨(R u113 Z2616 113),Z6434,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3603,Z7736,(R u107 Z547 107)⟩,⟨Z1409,(R Z4746 u8 8),Z1409,Z1409⟩,⟨Z2090,(R (R Z5594 u26 26) u90 90),Z2090,Z2090⟩,⟨Z2782,Z6849,Z2782,Z2782⟩⟩,⟨⟨Z750,Z3825,Z750,Z750⟩,⟨Z1576,(R Z4868 u8 8),Z1576,Z1576⟩,⟨(R u43 Z2249 43),Z5701,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2937 113),(R Z6992 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3193,(R Z7358 u16 16),(R u65 Z117 65)⟩,⟨(R u88 Z1027 88),Z4248,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u107 Z1818 107),Z5046,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2496 49),Z5978,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z333,Z3385,(R Z7482 u64 64),Z333⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4532,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z1990,(R (R Z5343 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u124 Z2669 124),Z6602,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z593,Z3654,Z7783,Z593⟩,⟨(R u124 Z1458 124),(R Z4789 u8 8),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5612 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2816,(R Z6877 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z815 78),Z3876,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1608,(R Z4896 u8 8),Z1608,Z1608⟩,⟨(R u45 Z2307 45),Z5727,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2997 u90 90),(R Z7024 u70 70),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨Z172,(R Z3235 u64 64),(R Z7383 u16 16),Z172⟩,⟨(R u87 Z1072 87),Z4344,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1863,(R (R Z5240 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2519 113),Z6136,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3467,(R Z7545 u64 64),(R u88 Z389 88)⟩,⟨Z1254,Z4620,Z1254,Z1254⟩,⟨Z2032,(R (R Z5432 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u113 Z2720 113),Z6742,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z618,Z3713,Z7810,Z618⟩,⟨Z1500,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1500,Z1500⟩,⟨(R u43 Z2210 43),(R (R Z5631 u26 26) u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2840,(R (R Z6923 u16 16) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z899,(R Z3984 u8 8),Z899,Z899⟩,⟨(R (R Z1648 u16 16) u64 64),Z4954,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),Z5757,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3082 124),Z7098,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3091 124),(R Z7166 u64 64),(R u1 Z7 1)⟩,⟨(R Z908 u26 26),(R (R (R Z3999 u8 8) u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1654,Z4960,Z1654,Z1654⟩,⟨(R u45 Z2330 45),Z5767,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z177,Z3241,(R Z7388 u16 16),Z177⟩,⟨Z1095,(R (R Z4421 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1875,(R (R Z5246 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u49 Z2525 49),(R Z6257 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z401 u70 70),Z3495,(R Z7563 u64 64),(R Z401 u70 70)⟩,⟨Z1292,Z4644,Z1292,Z1292⟩,⟨Z2048,(R (R Z5437 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2736,(R Z6773 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3737,Z7819,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1513,(R (R (R Z4833 u8 8) u26 26) u90 90),Z1513,Z1513⟩,⟨(R u43 Z2217 43),(R (R Z5637 u26 26) u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2861 u64 64),(R (R Z6928 u16 16) u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z3115 45),(R Z7294 u16 16),(R u65 Z30 65)⟩,⟨Z971,(R (R Z4072 u26 26) u90 90),Z971,Z971⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4994,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5791,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z194,Z3304,Z7418,Z194⟩,⟨Z1130,(R (R Z4446 u26 26) u90 90),Z1130,Z1130⟩,⟨(R u45 Z1905 45),Z5270,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2557 113),Z6350,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3555,Z7619,(R u78 Z496 78)⟩,⟨Z1386,Z4732,Z1386,Z1386⟩,⟨Z2079,Z5490,Z2079,Z2079⟩,⟨Z2770,Z6809,Z2770,Z2770⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z3795,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1549,(R Z4854 u8 8),Z1549,Z1549⟩,⟨(R u107 Z2236 107),Z5667,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u88 Z2882 88),(R Z6950 u70 70),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3176,(R Z7325 u16 16),(R u65 Z65 65)⟩,⟨Z1009,Z4206,Z1009,Z1009⟩,⟨Z1774,Z5029,Z1774,Z1774⟩,⟨Z2480,Z5837,Z2480,Z2480⟩⟩,⟨⟨Z300,Z3352,(R Z7460 u64 64),Z300⟩,⟨(R u87 Z1185 87),Z4484,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1962,Z5297,Z1962,Z1962⟩,⟨Z2647,Z6502,Z2647,Z2647⟩⟩,⟨⟨(R u107 Z557 107),Z3617,(R Z7765 u64 64),(R u107 Z557 107)⟩,⟨Z1418,(R (R (R Z4771 u8 8) u26 26) u90 90),Z1418,Z1418⟩,⟨Z2095,(R (R Z5600 u26 26) u90 90),Z2095,Z2095⟩,⟨Z2787,(R Z6855 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z774,Z3831,Z774,Z774⟩,⟨Z1585,(R Z4874 u8 8),Z1585,Z1585⟩,⟨(R u107 Z2272 107),Z5712,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7004 u70 70),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3202,(R Z7365 u16 16),(R u65 Z130 65)⟩,⟨(R u88 Z1032 88),Z4292,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1833,Z5198,Z1833,Z1833⟩,⟨(R u113 Z2508 113),Z6007,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z341,Z3415,Z7522,Z341⟩,⟨(R u88 (R u87 Z1235 87) 88),Z4556,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨(R Z1995 u70 70),(R (R Z5348 u26 26) u90 90),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2677,(R Z6708 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z602,Z3675,(R Z7790 u64 64),Z602⟩,⟨Z1468,(R Z4794 u8 8),Z1468,Z1468⟩,⟨Z2176,(R (R Z5618 u26 26) u90 90),Z2176,Z2176⟩,⟨Z2821,(R Z6886 u70 70),Z2821,Z2821⟩⟩,⟨⟨Z821,Z3881,Z821,Z821⟩,⟨(R u87 Z1613 87),Z4922,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2312 45),Z5736,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7031 u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3096 124),(R Z7184 u16 16),(R u1 Z18 1)⟩,⟨(R Z933 u90 90),(R Z4012 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1663,(R (R Z4979 u26 26) u90 90),Z1663,Z1663⟩,⟨(R u45 Z2335 45),Z5772,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z182,Z3261,(R (R Z7396 u16 16) u64 64),Z182⟩,⟨Z1103,(R (R Z4426 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1880,Z5256,Z1880,Z1880⟩,⟨(R u49 Z2529 49),(R Z6264 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3501,Z7597,(R u65 Z440 65)⟩,⟨(R Z1302 u90 90),Z4666,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2052,(R (R Z5442 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2749,Z6784,Z2749,Z2749⟩⟩,⟨⟨(R u109 Z659 109),Z3759,(R Z7832 u64 64),(R u109 Z659 109)⟩,⟨Z1517,(R Z4838 u8 8),Z1517,Z1517⟩,⟨(R u43 Z2223 43),(R (R Z5642 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6932 u70 70),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3134 109),(R Z7301 u16 16),(R u1 Z36 1)⟩,⟨Z982,Z4092,Z982,Z982⟩,⟨Z1745,Z5003,Z1745,Z1745⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5797,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3314,Z7444,(R u1 Z207 1)⟩,⟨Z1139,(R (R Z4452 u26 26) u90 90),Z1139,Z1139⟩,⟨(R u109 Z1925 109),Z5275,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),Z6410,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3578,Z7627,(R Z509 u90 90)⟩,⟨Z1390,(R Z4739 u8 8),Z1390,Z1390⟩,⟨Z2083,(R (R Z5587 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2775,Z6813,Z2775,Z2775⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z3813,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R u78 Z1559 78),(R Z4859 u8 8),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2240 107),Z5678,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u88 Z2886 88),(R Z6962 u70 70),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z3181 u64 64),(R Z7330 u16 16),(R Z87 u70 70)⟩,⟨Z1019,Z4218,Z1019,Z1019⟩,⟨Z1780,Z5035,Z1780,Z1780⟩,⟨Z2484,Z5843,Z2484,Z2484⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3372,Z7468,(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1190 87),Z4500,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1969,Z5309,Z1969,Z1969⟩,⟨(R Z2652 u60 60),Z6586,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z579,Z3632,(R Z7775 u64 64),Z579⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z4775 u8 8),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨Z2099,(R (R Z5604 u26 26) u90 90),Z2099,Z2099⟩,⟨Z2795,Z6863,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z805 78),Z3854,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1600 87),(R Z4883 u8 8),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5718,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2973 124),(R (R Z7008 u64 64) u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨Z155,Z3207,(R Z7372 u16 16),Z155⟩,⟨(R Z1063 u23 23),(R (R Z4320 u26 26) u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1850,Z5213,Z1850,Z1850⟩,⟨(R u113 Z2512 113),(R Z6066 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3434,Z7532,(R u87 Z345 87)⟩,⟨(R u88 Z1240 88),Z4596,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2012,Z5364,Z2012,Z2012⟩,⟨(R u49 Z2694 49),(R Z6716 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z609,Z3684,(R Z7795 u64 64),Z609⟩,⟨Z1489,(R Z4801 u8 8),Z1489,Z1489⟩,⟨Z2196,(R (R Z5623 u26 26) u90 90),Z2196,Z2196⟩,⟨(R u87 Z2828 87),(R Z6897 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3885,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1617,Z4928,Z1617,Z1617⟩,⟨(R u109 Z2317 109),Z5742,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3037 107),(R Z7062 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3100 124),Z7219,(R u65 Z22 65)⟩,⟨(R Z958 u23 23),(R Z4032 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u88 Z1668 88),(R (R Z4983 u26 26) u90 90),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u109 Z2358 109),Z5779,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z186,Z3292,Z7403,Z186⟩,⟨Z1113,(R (R Z4431 u26 26) u90 90),Z1113,Z1113⟩,⟨Z1886,Z5260,Z1886,Z1886⟩,⟨(R u113 Z2549 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3517,Z7601,Z459⟩,⟨Z1360,Z4692,Z1360,Z1360⟩,⟨Z2060,Z5460,Z2060,Z2060⟩,⟨Z2755,Z6788,Z2755,Z2755⟩⟩,⟨⟨(R u78 Z698 78),Z3763,(R Z7839 u64 64),(R u78 Z698 78)⟩,⟨Z1523,(R Z4843 u8 8),Z1523,Z1523⟩,⟨(R u107 Z2227 107),(R (R Z5648 u26 26) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2871,(R Z6938 u70 70),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z3143 109),(R Z7307 u16 16),(R u1 Z40 1)⟩,⟨Z992,Z4116,Z992,Z992⟩,⟨Z1755,Z5011,Z1755,Z1755⟩,⟨Z2435,Z5805,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z3321,(R Z7452 u64 64),(R u65 Z239 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z4456 u26 26) u90 90),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1939,Z5281,Z1939,Z1939⟩,⟨(R u113 Z2604 113),Z6422,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3598,(R Z7704 u64 64),(R u43 Z531 43)⟩,⟨Z1400,(R Z4743 u8 8),Z1400,Z1400⟩,⟨Z2087,(R (R Z5591 u26 26) u90 90),Z2087,Z2087⟩,⟨Z2779,Z6842,Z2779,Z2779⟩⟩,⟨⟨(R Z747 u16 16),Z3820,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R Z4864 u8 8),Z1572,Z1572⟩,⟨(R u43 Z2244 43),Z5691,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2902 49),(R Z6967 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3186,(R (R Z7352 u16 16) u64 64),(R u1 Z100 1)⟩,⟨Z1023,Z4236,Z1023,Z1023⟩,⟨(R u43 Z1789 43),Z5040,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),Z5865,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z330,Z3380,Z7476,Z330⟩,⟨(R u87 Z1200 87),Z4520,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1981,(R (R Z5340 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2664,(R Z6597 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R Z590 u16 16),Z3639,Z7779,(R Z590 u16 16)⟩,⟨(R u124 Z1448 124),(R Z4783 u8 8),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5609 u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2810 u23 23),Z6871,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z811,Z3873,Z811,Z811⟩,⟨Z1605,(R Z4888 u8 8),Z1605,Z1605⟩,⟨(R u45 Z2300 45),Z5723,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2984 124),(R (R Z7021 u64 64) u70 70),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3211,(R Z7377 u16 16),(R Z163 u8 8)⟩,⟨(R Z1068 u23 23),Z4336,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1858,(R (R Z5237 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R (R Z6100 u64 64) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3463,Z7536,(R u88 Z385 88)⟩,⟨(R u88 Z1246 88),Z4607,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2021,Z5401,Z2021,Z2021⟩,⟨(R u113 Z2714 113),(R Z6725 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z615,Z3708,Z7805,Z615⟩,⟨Z1497,(R Z4812 u8 8),Z1497,Z1497⟩,⟨Z2203,(R (R Z5627 u26 26) u90 90),Z2203,Z2203⟩,⟨(R u87 Z2832 87),(R (R Z6918 u16 16) u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3930,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1626,Z4944,Z1626,Z1626⟩,⟨(R u109 Z2322 109),Z5748,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3045 107),Z7073,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3104 124),(R Z7271 u64 64),(R u65 Z26 65)⟩,⟨(R u87 Z967 87),Z4056,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1678,(R (R Z4987 u26 26) u90 90),Z1678,Z1678⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5785,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z190,Z3298,Z7413,Z190⟩,⟨(R u88 Z1122 88),(R (R Z4438 u26 26) u90 90),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1890,Z5264,Z1890,Z1890⟩,⟨(R u113 Z2553 113),Z6326,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3524,Z7612,(R (R Z484 u14 14) u26 26)⟩,⟨Z1368,Z4708,Z1368,Z1368⟩,⟨(R Z2072 u8 8),Z5482,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2762,Z6798,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z710 78),Z3769,(R Z7851 u64 64),(R u78 Z710 78)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z4848 u8 8),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2232 107),Z5654,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u88 Z2876 88),(R Z6942 u70 70),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3151 109),(R (R Z7319 u16 16) u64 64),(R u1 Z44 1)⟩,⟨Z999,(R (R Z4201 u26 26) u90 90),Z999,Z999⟩,⟨Z1770,Z5019,Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),Z5819,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z3328,Z7456,(R Z270 u8 8)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z4468 u26 26) u90 90),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1950,Z5290,Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z6438,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3613,Z7737,(R u107 Z548 107)⟩,⟨Z1410,(R Z4749 u8 8),Z1410,Z1410⟩,⟨Z2091,(R (R Z5596 u26 26) u90 90),Z2091,Z2091⟩,⟨Z2783,Z6850,Z2783,Z2783⟩⟩,⟨⟨Z755,Z3826,Z755,Z755⟩,⟨Z1578,(R Z4869 u8 8),Z1578,Z1578⟩,⟨(R u43 Z2251 43),Z5707,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2942,(R (R Z7000 u64 64) u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3195,(R (R Z7361 u16 16) u64 64),(R u65 Z118 65)⟩,⟨(R u88 Z1028 88),Z4252,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u107 Z1819 107),Z5047,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2499 49),Z5994,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3388,Z7483,(R u87 Z334 87)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4536,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R Z1991 u70 70),(R (R Z5344 u26 26) u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2670,Z6622,Z2670,Z2670⟩⟩,⟨⟨Z594,Z3660,Z7784,Z594⟩,⟨(R u124 Z1459 124),(R Z4790 u8 8),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5613 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2817 87),(R Z6880 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 Z816 78),Z3877,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u87 Z1609 87),(R Z4897 u8 8),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2308 45),Z5730,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,(R Z7025 u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z173,(R Z3236 u64 64),(R Z7384 u16 16),Z173⟩,⟨(R u87 Z1082 87),Z4356,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1866,(R (R Z5241 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2521 113),Z6182,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3488,(R Z7551 u64 64),(R u88 Z396 88)⟩,⟨(R Z1275 u26 26),Z4624,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2043,(R (R Z5433 u26 26) u90 90),Z2043,Z2043⟩,⟨(R u113 Z2725 113),(R Z6747 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3719,(R Z7811 u64 64),(R u45 Z631 45)⟩,⟨Z1501,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1501,Z1501⟩,⟨(R u43 Z2212 43),(R (R Z5632 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2841,(R (R Z6924 u16 16) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R Z904 u26 26),(R Z3988 u8 8),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z4955,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2326 109),Z5761,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3083 124),Z7141,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39291 ok39291)
