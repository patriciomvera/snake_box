import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s23916 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008922875703066708) (lf 155653) (lf 155653)) (node (lf 11289920812058490978322) (lf 109958679560256) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729111) (lf 1062957274937262148) (lf 729111) (lf 729111)) (lf 9445881521099733975230)) (node (node (lf 1138699) (lf 837753097467297816) (lf 1138699) (lf 1138699)) (node (lf 94905178124557991190806554) (lf 116009482895396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321693) (lf 1153049061109858372) (lf 6510321693) (lf 6510321693)) (lf 3391803)) (node (node (lf 117108257235077) (lf 927853678659469340) (lf 117108257235077) (lf 117108257235077)) (node (lf 13893181639) (lf 8707908112678497615880) (lf 13893181639) (lf 13893181639)) (lf 16443580645) (lf 3449251)) (node (node (lf 123705863954585) (lf 8053588012) (lf 123705863954585) (lf 123705863954585)) (node (lf 8707854109071898132620) (lf 6272631653468280750094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662515) (lf 1008913529518686238))) (node (node (node (lf 1335443) (lf 102258473926672) (lf 1335443) (lf 1335443)) (node (lf 64324987412517) (lf 8053981248) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023647) (lf 8781415881189735350308) (lf 2023647) (lf 2023647)) (lf 3293449)) (node (node (lf 24740957921293) (lf 8265096191712208519192) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959791645) (lf 1071972721200316458) (lf 3959791645) (lf 3959791645)) (lf 2089183) (lf 3342667)) (node (node (lf 1253527) (lf 8053981212) (lf 1253527) (lf 1253527)) (node (lf 99135754527527676485861384) (lf 828750301762093068) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1108016365787996358) (lf 107214463729680)) (node (node (lf 10773348923200854310916) (lf 1144030862041055276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092016033906830) (lf 1071944682177413140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523817079) (lf 13087146028))) (node (node (node (lf 13221568645) (lf 113254932512784) (lf 13221568645) (lf 13221568645)) (node (lf 134702591025301) (lf 950340894631034892) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272277) (lf 1153051257985663012) (lf 15101272277) (lf 15101272277)) (lf 3375389)) (node (node (lf 13892706443) (lf 7516553244) (lf 13892706443) (lf 13892706443)) (node (lf 17114325179) (lf 1062977069569114216) (lf 17114325179) (lf 17114325179)) (lf 9445746397716005126304) (lf 3473751)) (node (node (lf 88520954912905) (lf 954849988058808350) (lf 88520954912905) (lf 88520954912905)) (node (lf 7181295691) (lf 7674611223571009454092) (lf 7181295691) (lf 7181295691)) (lf 16846282987) (lf 1008913529116033048)) (node (node (lf 1908921) (lf 7822320306140008218676) (lf 1908921) (lf 1908921)) (node (lf 62127843418129) (lf 1153052356423565332) (lf 62127843418129) (lf 62127843418129)) (lf 2089211) (lf 954870335869190202))) (node (node (node (lf 1122313) (lf 8053587984) (lf 1122313) (lf 1122313)) (node (lf 135252682358934) (lf 950360686377500692) (lf 135252682358934) (lf 135252682358934)) (node (lf 1810643) (lf 1153051258388316202) (lf 1810643) (lf 1810643)) (lf 3162407)) (node (node (lf 12013756563) (lf 927843783054671900) (lf 12013756563) (lf 12013756563)) (node (lf 97926681115941660810297348) (lf 6272631650169745866760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925315) (lf 3342697)) (node (node (lf 837756402512576650) (lf 1144013269854748716) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100344237589254090412032012) (lf 9002947933666353479692) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13503521126143666995278) (lf 112163272884252)) (node (node (lf 59926403964941) (lf 7600959380553625829434) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728707) (lf 936842191719497770) (lf 1728707) (lf 1728707)) (lf 1153058959936815324) (lf 13087146048)))) (node (node (node (node (lf 1106053) (lf 123158389456992) (lf 1106053) (lf 1106053)) (node (lf 102816485367955) (lf 112157702848576) (lf 102816485367955) (lf 102816485367955)) (node (lf 581655) (lf 140751448309840) (lf 581655) (lf 581655)) (lf 17249067233)) (node (node (lf 9597722763) (lf 927825091356885016) (lf 9597722763) (lf 9597722763)) (node (lf 138001260109995) (lf 1004417077119418404) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305045) (lf 1153049061915164752) (lf 15101305045) (lf 15101305045)) (lf 3440961)) (node (node (lf 954846693886673028) (lf 112158239719452) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13893165191) (lf 6051171644292049518604) (lf 13893165191) (lf 13893165191)) (lf 15906676933) (lf 3219847)) (node (node (lf 123156108132504) (lf 954873077803057196) (lf 123156108132504) (lf 123156108132504)) (node (lf 100949364644900102929465414) (lf 7674728318260832927758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 66528306159701) (lf 98966985670700))) (node (node (node (lf 872488965) (lf 113254932381712) (lf 872488965) (lf 872488965)) (node (lf 31339638464533) (lf 954873079682203720) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023575) (lf 1153019372147982372) (lf 2023575) (lf 2023575)) (lf 3375377)) (node (node (lf 81000833945388945089052676) (lf 927828389891653660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557138461) (lf 950373882933149752) (lf 3557138461) (lf 3557138461)) (lf 12986944728738600517712) (lf 3359055)) (node (node (lf 1237127) (lf 86865713922078) (lf 1237127) (lf 1237127)) (node (lf 128107132035269) (lf 1044923083876270092) (lf 128107132035269) (lf 128107132035269)) (lf 13282196222757368004680) (lf 4496818192)) (node (node (lf 15369412773) (lf 139646433427500) (lf 15369412773) (lf 15369412773)) (node (lf 44535523155985) (lf 9002749779680795328532) (lf 44535523155985) (lf 44535523155985)) (lf 2089207) (lf 878304193998700596))) (node (node (node (lf 11074183301) (lf 837768490630152208) (lf 11074183301) (lf 11074183301)) (node (lf 1098979476296319124) (lf 950352989259120652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272217) (lf 140753058463782) (lf 15101272217) (lf 15101272217)) (lf 3522845)) (node (node (lf 13892837519) (lf 98960341893148) (lf 13892837519) (lf 13892837519)) (node (lf 17114325151) (lf 6051162634893771505672) (lf 17114325151) (lf 17114325151)) (lf 942183) (lf 3318163)) (node (node (lf 7969822186296669536392) (lf 954849990474891294) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15772262603) (lf 1153014972490792972) (lf 15772262603) (lf 15772262603)) (lf 15772246187) (lf 2953076764)) (node (node (lf 1400875) (lf 8265096207105371308084) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 936838893184614436) (lf 62128917192721) (lf 62128917192721)) (lf 17114816755) (lf 1144021520219095098))) (node (node (node (lf 40133852274697) (lf 83565836730392) (lf 40133852274697) (lf 40133852274697)) (node (lf 66524279119897) (lf 14161281062) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056415) (lf 7674701319752812838968) (lf 2056415) (lf 2056415)) (lf 3309863)) (node (node (lf 15944596496389) (lf 102262634922012) (lf 15944596496389) (lf 15944596496389)) (node (lf 112713432342661) (lf 936823494652772360) (lf 112713432342661) (lf 112713432342661)) (lf 1876069) (lf 3375473)) (node (node (lf 10551960965571011592206) (lf 927843783054671916) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912724082829) (lf 8781713105571002810380) (lf 114912724082829) (lf 114912724082829)) (lf 16040911055) (lf 123158389325852)) (node (node (lf 11068532857727317475340) (lf 7822347331036307374138) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327135043605) (lf 140748898172970) (lf 64327135043605) (lf 64327135043605)) (lf 137455329968348) (lf 918844288233209928)))) (node (node (node (node (lf 1597573) (lf 139651063988336) (lf 1597573) (lf 1597573)) (node (lf 133603213598867) (lf 113257751363648) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827033) (lf 1099008062188847212) (lf 1827033) (lf 1827033)) (lf 3195139)) (node (node (lf 10403045515) (lf 810731500105793560) (lf 10403045515) (lf 10403045515)) (node (lf 1126004372998013082) (lf 116009885581350) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810645) (lf 1153052362060709992) (lf 1810645) (lf 1810645)) (lf 3227973)) (node (node (lf 1237015) (lf 113257214492700) (lf 1237015) (lf 1237015)) (node (lf 57729259986953) (lf 720657313635139596) (lf 57729259986953) (lf 57729259986953)) (lf 15369543845) (lf 3408255)) (node (node (lf 352291) (lf 112157702848556) (lf 352291) (lf 352291)) (node (lf 100949364644899552838074382) (lf 8781587005880947834894) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13724918087123332661300) (lf 4295327779))) (node (node (node (lf 2483134469) (lf 8053293072) (lf 2483134469) (lf 2483134469)) (node (lf 7852171285) (lf 1144030862041350228) (lf 7852171285) (lf 7852171285)) (node (lf 8120901717) (lf 8707718976887310499876) (lf 8120901717) (lf 8120901717)) (lf 3178773)) (node (node (lf 112159649513604) (lf 98959536521244) (lf 112159649513604) (lf 112159649513604)) (node (lf 35738356244511) (lf 1062965523690389572) (lf 35738356244511) (lf 35738356244511)) (lf 123709890896033) (lf 3539279)) (node (node (lf 31337759285257) (lf 86868935147550) (lf 31337759285257) (lf 31337759285257)) (node (lf 8560262142083443769540) (lf 140748226920460) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449976939) (lf 13087146000)) (node (node (lf 1324114368157466630) (lf 900818886352961588) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62128917192783) (lf 7674674278363839266836) (lf 62128917192783) (lf 62128917192783)) (lf 13872496543863466164312) (lf 918841538447507508))) (node (node (node (lf 1105927) (lf 918836583665713168) (lf 1105927) (lf 1105927)) (node (lf 12416606359) (lf 1062965519932293132) (lf 12416606359) (lf 12416606359)) (node (lf 1007709) (lf 8707718980185845383210) (lf 1007709) (lf 1007709)) (lf 3473695)) (node (node (lf 44531361898505) (lf 954862082686615580) (lf 44531361898505) (lf 44531361898505)) (node (lf 565315) (lf 720654014831771656) (lf 565315) (lf 565315)) (lf 1925349) (lf 3473761)) (node (node (lf 2080612379) (lf 98960341893164) (lf 2080612379) (lf 2080612379)) (node (lf 8634004080183119200394) (lf 7674701295563557027852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13429720636300764741676) (lf 98966985670684)) (node (node (lf 10994736881380117200906) (lf 98964100481076) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085556937) (lf 140748495519780) (lf 123709085556937) (lf 123709085556937)) (lf 16846250171) (lf 113260637044800))) (node (node (node (lf 10268778631) (lf 918817891967795224) (lf 10268778631) (lf 10268778631)) (node (lf 12416622745) (lf 116012436684880) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 8707908139066776682552) (lf 1728667) (lf 1728667)) (lf 3244331)) (node (node (lf 46731190509573) (lf 116553870213148) (lf 46731190509573) (lf 46731190509573)) (node (lf 117111747289221) (lf 7674674271766769500168) (lf 117111747289221) (lf 117111747289221)) (lf 7047258149) (lf 3482023)) (node (node (lf 88521357615247) (lf 102262634922028) (lf 88521357615247) (lf 88521357615247)) (node (lf 130306155323589) (lf 87970459992078) (lf 130306155323589) (lf 130306155323589)) (lf 62129856913489) (lf 13087211548)) (node (node (lf 1564815) (lf 954865383637680186) (lf 1564815) (lf 1564815)) (node (lf 121510330671253) (lf 1044936279357980728) (lf 121510330671253) (lf 121510330671253)) (lf 14093884496544902398014) (lf 109964249989192)))) (node (node (node (node (lf 1597575) (lf 83567178874896) (lf 1597575) (lf 1597575)) (node (lf 31339638579221) (lf 116556286296128) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728711) (lf 7010528450110397169700) (lf 1728711) (lf 1728711)) (lf 3326211)) (node (node (lf 7453250302387237781643) (lf 954846689523925016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362559533) (lf 950367284923760682) (lf 4362559533) (lf 4362559533)) (lf 1040479) (lf 3424585)) (node (node (lf 2080563207) (lf 116556286296092) (lf 2080563207) (lf 2080563207)) (node (lf 57729796874249) (lf 738678309214519308) (lf 57729796874249) (lf 57729796874249)) (lf 16577798375) (lf 3539327)) (node (node (lf 1466531) (lf 113257751363628) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297862) (lf 765699907515662356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443547829) (lf 109964249595948))) (node (node (node (lf 4630814725) (lf 98959536521232) (lf 4630814725) (lf 4630814725)) (node (lf 99517816152213) (lf 950360685572194312) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288921) (lf 1153035864822644772) (lf 6510288921) (lf 6510288921)) (lf 3424537)) (node (node (lf 17043571204107) (lf 112155286667292) (lf 17043571204107) (lf 17043571204107)) (node (lf 1564859) (lf 1062972121565462608) (lf 1564859) (lf 1564859)) (lf 141302345375905) (lf 3473749)) (node (node (lf 10330573028832560988168) (lf 837756399626174494) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8560262142083443769480) (lf 8707601870102859120652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040960235) (lf 878288798956634136)) (node (node (lf 1351817) (lf 1008905279020466228) (lf 1351817) (lf 1351817)) (node (lf 62127843418185) (lf 8781587009179482718228) (lf 62127843418185) (lf 62127843418185)) (lf 13872496542763149099064) (lf 102265520652346))) (node (node (node (lf 2617368583) (lf 113254932676624) (lf 2617368583) (lf 2617368583)) (node (lf 135252682408114) (lf 116009215311886) (lf 135252682408114) (lf 135252682408114)) (node (lf 1007691) (lf 1153035865225297962) (lf 1007691) (lf 1007691)) (lf 3195173)) (node (node (lf 1204243) (lf 1144013269854748700) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 765699906710355976) (lf 1663171) (lf 1663171)) (lf 1925351) (lf 3309923)) (node (node (lf 10671579275) (lf 954862082686615596) (lf 10671579275) (lf 10671579275)) (node (lf 44535388872717) (lf 1153029266142167052) (lf 44535388872717) (lf 44535388872717)) (lf 1957999) (lf 10939269148)) (node (node (lf 3020251173) (lf 1008908577555349562) (lf 3020251173) (lf 3020251173)) (node (lf 123159329751240) (lf 17181179942) (lf 123159329751240) (lf 123159329751240)) (lf 17248985325) (lf 123158389325888))) (node (node (node (lf 110511187370117) (lf 83570937004056) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228341811) (lf 130856044986478) (lf 4228341811) (lf 4228341811)) (node (lf 9224371956932425629850) (lf 8560226106682844512324) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195187)) (node (node (lf 99516071190675) (lf 927851479636181020) (lf 99516071190675) (lf 99516071190675)) (node (lf 8412670172895966150788) (lf 8707800026287440527368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852564549) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 113254932676652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130305886822541) (lf 1044923084010487822) (lf 130305886822541) (lf 130305886822541)) (lf 1657386792662138960) (lf 107212987432990)) (node (node (lf 16040583311) (lf 1144016568390123578) (lf 16040583311) (lf 16040583311)) (node (lf 9003002018649834406036) (lf 1044939577892864062) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304358985975) (lf 112163273179212))))) (node (node (node (node (node (lf 90119) (lf 1008922877850550356) (lf 90119) (lf 90119)) (node (lf 12550840499) (lf 927853678659469376) (lf 12550840499) (lf 12550840499)) (node (lf 680007) (lf 140750643003460) (lf 680007) (lf 680007)) (lf 9445881521099197104318)) (node (node (lf 1006739467) (lf 83567179038744) (lf 1006739467) (lf 1006739467)) (node (lf 105015911276715) (lf 950352990869733412) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 1153051260133146692) (lf 6241820749) (lf 6241820749)) (lf 3178813)) (node (node (lf 117110136316053) (lf 954875276826345500) (lf 117110136316053) (lf 117110136316053)) (node (lf 15503794375) (lf 1153049057083326472) (lf 15503794375) (lf 15503794375)) (lf 15638241477) (lf 3473785)) (node (node (lf 10805821592) (lf 139646432968748) (lf 10805821592) (lf 10805821592)) (node (lf 8707854107422429315212) (lf 8707601871202370748430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880243) (lf 107212987826206))) (node (node (node (lf 1597587) (lf 4295196688) (lf 1597587) (lf 1597587)) (node (lf 3825639461) (lf 139646433361984) (lf 3825639461) (lf 3825639461)) (node (lf 1826967) (lf 1153014974101405732) (lf 1826967) (lf 1826967)) (lf 3326217)) (node (node (lf 42333143965709) (lf 86864371630108) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362510381) (lf 1098994318964588586) (lf 4362510381) (lf 4362510381)) (lf 1826975) (lf 3391821)) (node (node (lf 10671546515) (lf 139646433361948) (lf 10671546515) (lf 10671546515)) (node (lf 128106595147973) (lf 855771899526365196) (lf 128106595147973) (lf 128106595147973)) (lf 1908841) (lf 107214866432016)) (node (node (lf 10773348927598900822020) (lf 1144037459110920236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1712209) (lf 1098966279941685268) (lf 1712209) (lf 1712209)) (lf 17114783987) (lf 13087211564))) (node (node (node (lf 10000375941) (lf 7516553232) (lf 10000375941) (lf 10000375941)) (node (lf 134702322458773) (lf 116009215295500) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 1153055656032239652) (lf 14564368585) (lf 14564368585)) (lf 3391773)) (node (node (lf 10671480967) (lf 8053424156) (lf 10671480967) (lf 10671480967)) (node (lf 140200551866527) (lf 1071984262045827155) (lf 140200551866527) (lf 140200551866527)) (lf 843877) (lf 3359067)) (node (node (lf 101715631349909) (lf 86868935311390) (lf 101715631349909) (lf 101715631349909)) (node (lf 5302214667) (lf 8560054939110678544396) (lf 5302214667) (lf 5302214667)) (lf 16040943819) (lf 107212585173016)) (node (node (lf 1908873) (lf 900818889574252596) (lf 1908873) (lf 1908873)) (node (lf 62128917192777) (lf 765702107344224292) (lf 62128917192777) (lf 62128917192777)) (lf 2056435) (lf 1008913531397734458))) (node (node (node (lf 13745036271623) (lf 139646432968720) (lf 13745036271623) (lf 13745036271623)) (node (lf 1515577) (lf 950373880517230612) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1153055656434892842) (lf 1810635) (lf 1810635)) (lf 3211559)) (node (node (lf 7748434236364146507923) (lf 954865381221548060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115943859833552900) (lf 7674584199774221926408) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925283) (lf 3244397)) (node (node (lf 1946329101) (lf 102258876825644) (lf 1946329101) (lf 1946329101)) (node (lf 100344827939109294114947084) (lf 1153035863212032012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718443) (lf 113262784528412)) (node (node (lf 3020201997) (lf 8265042167208377647162) (lf 3020201997) (lf 3020201997)) (node (lf 1990867) (lf 1044928582776586282) (lf 1990867) (lf 1990867)) (lf 140754267570412) (lf 10939727936)))) (node (node (node (node (lf 1138821) (lf 123158389522528) (lf 1138821) (lf 1138821)) (node (lf 133603213615283) (lf 954876376337989696) (lf 133603213615283) (lf 133603213615283)) (node (lf 974871) (lf 1062977066146562152) (lf 974871) (lf 974871)) (lf 17249059040)) (node (node (lf 10403029131) (lf 954846689523761176) (lf 10403029131) (lf 10403029131)) (node (lf 855786745484361882) (lf 1062965521542905892) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 1153051260938453072) (lf 15101305037) (lf 15101305037)) (lf 3506497)) (node (node (lf 954862087250813074) (lf 1144026463994478620) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15503777927) (lf 7674485122781442850828) (lf 15503777927) (lf 15503777927)) (lf 15906676901) (lf 3416479)) (node (node (lf 15033704600) (lf 109958679560236) (lf 15033704600) (lf 15033704600)) (node (lf 100948774286038799349235726) (lf 8781532962685419290638) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 66528306045013) (lf 107214463729708))) (node (node (node (lf 1409359877) (lf 116553869918224) (lf 1409359877) (lf 1409359877)) (node (lf 64325255864357) (lf 8265096221399022469198) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002143725928598) (lf 8707691955289546227748) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3457297)) (node (node (lf 81000834017453136196747268) (lf 954849988058529820) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11658630516849915559964) (lf 1044951124375568440) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 1585320401457348696) (lf 3408207)) (node (node (lf 1253401) (lf 900806791724892190) (lf 1253401) (lf 1253401)) (node (lf 114912455598217) (lf 1062937482385784844) (lf 114912455598217) (lf 114912455598217)) (lf 15638257865) (lf 13086752784)) (node (node (lf 1026919682161262724) (lf 837768491032854580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 53331750412361) (lf 1153011674492731412) (lf 53331750412361) (lf 53331750412361)) (lf 2023655) (lf 98966985769012))) (node (node (node (lf 13221666949) (lf 98960341893136) (lf 13221666949) (lf 13221666949)) (node (lf 1098977826827436180) (lf 950367282910494732) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564270233) (lf 140753326932006) (lf 14564270233) (lf 14564270233)) (lf 3359007)) (node (node (lf 927828394254614662) (lf 900818886352863260) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 17114325151) (lf 7674476113383164837896) (lf 17114325151) (lf 17114325151)) (lf 942187) (lf 3375457)) (node (node (lf 7969822190145161576584) (lf 9371900839435329765406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 13758980235) (lf 7674674273965792755724) (lf 13758980235) (lf 13758980235)) (lf 9224444023324234301610) (lf 10939105308)) (node (node (lf 10994520700901422022666) (lf 954862084565925940) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912858317001) (lf 1044925284241702948) (lf 114912858317001) (lf 114912858317001)) (lf 17114816747) (lf 109964249595968))) (node (node (node (lf 9739988966106397196292) (lf 810731499300290584) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 66524816023577) (lf 116009886548010) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826971) (lf 1153025970560024632) (lf 1826971) (lf 1826971)) (lf 3326247)) (node (node (lf 29139004497941) (lf 109955995140124) (lf 29139004497941) (lf 29139004497941)) (node (lf 125908377215173) (lf 7674611221371986198536) (lf 125908377215173) (lf 125908377215173)) (lf 7315726437) (lf 3408241)) (node (node (lf 10551960982613777399830) (lf 954865381221548076) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 130305886871749) (lf 1153051256375050252) (lf 130305886871749) (lf 130305886871749)) (lf 17114718415) (lf 10939662364)) (node (node (lf 1564843) (lf 8265069188806141919290) (lf 1564843) (lf 1564843)) (node (lf 102762974726248130400632900) (lf 1062947379332612146) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140753864851676) (lf 954873085252239432)))) (node (node (node (node (lf 1138823) (lf 139651063988344) (lf 1138823) (lf 1138823)) (node (lf 8929061900174174208146) (lf 1144027563506122816) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777863) (lf 140753327358060) (lf 1777863) (lf 1777863)) (lf 3219847)) (node (node (lf 11476787339) (lf 837753097870065688) (lf 11476787339) (lf 11476787339)) (node (lf 1126002723126591642) (lf 116010825220134) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1810637) (lf 3342661)) (node (node (lf 2080579607) (lf 113257751363612) (lf 2080579607) (lf 2080579607)) (node (lf 57729796874309) (lf 7674512144379207122956) (lf 57729796874309) (lf 57729796874309)) (lf 1892455) (lf 3441023)) (node (node (lf 417827) (lf 112158239719468) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 8781695092272004923406) (lf 114912858300615) (lf 114912858300615)) (lf 16443662549) (lf 10939269164))) (node (node (node (lf 4630618117) (lf 139646432673808) (lf 4630618117) (lf 4630618117)) (node (lf 64324987297813) (lf 116009215262728) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 7674728330355460833316) (lf 5973385241) (lf 5973385241)) (lf 3277077)) (node (node (lf 13691363466) (lf 102258474057756) (lf 13691363466) (lf 13691363466)) (node (lf 69823350956091) (lf 140751649931332) (lf 69823350956091) (lf 69823350956091)) (lf 141302345441489) (lf 3375445)) (node (node (lf 10330428896601853558792) (lf 810734798640676894) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7969930299079227113608) (lf 6272631652368769122316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315742763) (lf 13087211536)) (node (node (lf 1324114368157466630) (lf 918833285130879028) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 53331750412305) (lf 9002839851673342902292) (lf 53331750412305) (lf 53331750412305)) (lf 13872496543863466164280) (lf 1008913530995081268))) (node (node (node (lf 1006706695) (lf 954865381221548048) (lf 1006706695) (lf 1006706695)) (node (lf 16577405107) (lf 1071933684510777356) (lf 16577405107) (lf 16577405107)) (node (lf 761883) (lf 7674728333653995716650) (lf 761883) (lf 761883)) (lf 3490079)) (node (node (lf 1225023080250851340) (lf 1008905279020367900) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 614467) (lf 7674485120582419595272) (lf 614467) (lf 614467)) (lf 1990885) (lf 3490145)) (node (node (lf 3959660571) (lf 900818886352863276) (lf 3959660571) (lf 3959660571)) (node (lf 1679437) (lf 1153025967607234572) (lf 1679437) (lf 1679437)) (lf 15906726093) (lf 107214463729692)) (node (node (lf 12550758539) (lf 900822184887844922) (lf 12550758539) (lf 12550758539)) (node (lf 1008921229322191048) (lf 93469226123302) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17249034485) (lf 113262784528448))) (node (node (node (lf 110511187370119) (lf 927825091356753944) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515673) (lf 122609506451536) (lf 1515673) (lf 1515673)) (node (lf 2056395) (lf 8560226103384309628990) (lf 2056395) (lf 2056395)) (lf 3260715)) (node (node (lf 46732801187861) (lf 7516717084) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172896167502018) (lf 7674701293364533772296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852630117) (lf 3506545)) (node (node (lf 105014166282395) (lf 1144016568389681196) (lf 105014166282395) (lf 105014166282395)) (node (lf 114912724033677) (lf 855771899660582926) (lf 114912724033677) (lf 114912724033677)) (lf 62129722695761) (lf 139651063988252)) (node (node (lf 1958079) (lf 9371900854828492554298) (lf 1958079) (lf 1958079)) (node (lf 134704470204565) (lf 1062950677867495480) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544365527102) (lf 1144024269602144328)))) (node (node (node (node (lf 1204363) (lf 918817891967762448) (lf 1204363) (lf 1204363)) (node (lf 3557187621) (lf 1144030862041055296) (lf 3557187621) (lf 3557187621)) (node (lf 2023635) (lf 7674611236765148987428) (lf 2023635) (lf 2023635)) (lf 3547567)) (node (node (lf 1155085) (lf 1008889885857677336) (lf 1155085) (lf 1155085)) (node (lf 4362559517) (lf 1004417077522071594) (lf 4362559517) (lf 4362559517)) (lf 778271) (lf 3457353)) (node (node (lf 10268893331) (lf 1144030862041055260) (lf 10268893331) (lf 10268893331)) (node (lf 99135754527527676485877828) (lf 87970325774348) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638257863) (lf 107212584452112)) (node (node (lf 1351717) (lf 1008922871206674476) (lf 1351717) (lf 1351717)) (node (lf 8191291231262545068174) (lf 828750302298963988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443416757) (lf 113262784528428))) (node (node (node (lf 9463472261) (lf 102258474057744) (lf 9463472261) (lf 9463472261)) (node (lf 134702322573477) (lf 950373879711924232) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901705) (lf 8707908128071660404772) (lf 8120901705) (lf 8120901705)) (lf 3473689)) (node (node (lf 43432789811215) (lf 113254932512796) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325087) (lf 1098994321514725456) (lf 12819325087) (lf 12819325087)) (lf 9445746397716005191888) (lf 3539285)) (node (node (lf 10330573028832560971784) (lf 9371783745845017919518) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8560262142083443753096) (lf 8781388846397831544844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846266603) (lf 878304192119652376)) (node (node (lf 1908901) (lf 98963563216948) (lf 1908901) (lf 1908901)) (node (lf 44535388905489) (lf 9002947938064399990804) (lf 44535388905489) (lf 44535388905489)) (lf 2056315) (lf 107214866481210))) (node (node (node (lf 9597689991) (lf 116553870213136) (lf 9597689991) (lf 9597689991)) (node (lf 1107989974287270038) (lf 950352989393338382) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 614427) (lf 8707908131370195288106) (lf 614427) (lf 614427)) (lf 3227941)) (node (node (lf 3422724115) (lf 102258876825628) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 936836692550746120) (lf 1613893) (lf 1613893)) (lf 1990887) (lf 3178857)) (node (node (lf 12550660251) (lf 1008905279020367916) (lf 12550660251) (lf 12550660251)) (node (lf 59928820162573) (lf 8560226075896518934540) (lf 59928820162573) (lf 59928820162573)) (lf 69826572574827) (lf 13086752796)) (node (node (lf 59926403964965) (lf 102262098100282) (lf 59926403964965) (lf 59926403964965)) (node (lf 123159329734856) (lf 801734202898137130) (lf 123159329734856) (lf 123159329734856)) (lf 17248985309) (lf 7516717091))) (node (node (node (lf 13490004101) (lf 1143997876691763224) (lf 13490004101) (lf 13490004101)) (node (lf 4228341803) (lf 134154579869812) (lf 4228341803) (lf 4228341803)) (node (lf 1810525) (lf 8707800059272789360708) (lf 1810525) (lf 1810525)) (lf 3277107)) (node (node (lf 117108257235091) (lf 954873077803057180) (lf 117108257235091) (lf 117108257235091)) (node (lf 1630279) (lf 8781587002582412951560) (lf 1630279) (lf 1630279)) (lf 7852564517) (lf 3375481)) (node (node (lf 8191210140627843104910) (lf 116553870213164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 130306960629901) (lf 1062937482520002574) (lf 130306960629901) (lf 130306960629901)) (lf 1657386792527921232) (lf 900827138461597726)) (node (node (lf 130854635782286) (lf 927851479636181056) (lf 130854635782286) (lf 130854635782286)) (node (lf 9003002017000365523092) (lf 1071961175657136190) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304358953199) (lf 112163273244748))))) (node (node (node (node (node (lf 155655) (lf 116561319690324) (lf 155655) (lf 155655)) (node (lf 12148170899) (lf 954875276826345536) (lf 12148170899) (lf 12148170899)) (node (lf 679959) (lf 1044949473497514064) (lf 679959) (lf 679959)) (lf 9445881518900173848766)) (node (node (lf 2885787659) (lf 900803493190008856) (lf 2885787659) (lf 2885787659)) (node (lf 105015911276699) (lf 950367284521107492) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 8707908152260916215888) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 117110136283269) (lf 1008918473160097820) (lf 117110136283269) (lf 117110136283269)) (node (lf 13490512007) (lf 1153051256106614792) (lf 13490512007) (lf 13490512007)) (lf 15638241445) (lf 3506553)) (node (node (lf 123156108132504) (lf 918844280247222316) (lf 123156108132504) (lf 123156108132504)) (node (lf 8707854109071898083468) (lf 1153011674090078222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9224480056519836713138) (lf 107212987891742))) (node (node (node (lf 7158066364012550996100) (lf 109955994845200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825639445) (lf 139646433427520) (lf 3825639445) (lf 3825639445)) (node (lf 2023623) (lf 6789203550022498926628) (lf 2023623) (lf 2023623)) (lf 3178765)) (node (node (lf 42334217707533) (lf 810734797835190300) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362510365) (lf 140751649718314) (lf 4362510365) (lf 4362510365)) (lf 1843297) (lf 3457357)) (node (node (lf 10671546503) (lf 810734797835304990) (lf 10671546503) (lf 10671546503)) (node (lf 128106595147913) (lf 882793497290637324) (lf 128106595147913) (lf 128106595147913)) (lf 66528037642313) (lf 4295254032)) (node (node (lf 88255274414894044026257412) (lf 8053981228) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535523156041) (lf 140748226986004) (lf 44535523156041) (lf 44535523156041)) (lf 2023667) (lf 139648916504620))) (node (node (node (lf 11074117765) (lf 8053424144) (lf 11074117765) (lf 11074117765)) (node (lf 828761849185206420) (lf 87970326241292) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564368537) (lf 936849882931986470) (lf 14564368537) (lf 14564368537)) (lf 3440925)) (node (node (lf 113810124955783) (lf 139646432804892) (lf 113810124955783) (lf 113810124955783)) (node (lf 1564831) (lf 140753327775852) (lf 1564831) (lf 1564831)) (lf 876645) (lf 3391835)) (node (node (lf 6789122479188201341064) (lf 1144001175226941470) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99740291179273090748661770) (lf 8707628891700623392780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040943787) (lf 107212585238552)) (node (node (lf 15637880969) (lf 7822338320538517733428) (lf 15637880969) (lf 15637880969)) (node (lf 53331750363153) (lf 828752502127525924) (lf 53331750363153) (lf 53331750363153)) (lf 2056427) (lf 107214866874426))) (node (node (node (lf 40133315338247) (lf 112157702848528) (lf 40133315338247) (lf 40133315338247)) (node (lf 35737953542169) (lf 1062965520469164052) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 9002839868166017318962) (lf 2056413) (lf 2056413)) (lf 3227943)) (node (node (lf 1220629) (lf 1008908577555300380) (lf 1220629) (lf 1220629)) (node (lf 117111747322053) (lf 8707601867903835865096) (lf 117111747322053) (lf 117111747322053)) (lf 1597603) (lf 3285391)) (node (node (lf 10478164980977407000588) (lf 900822184887795756) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344827939109294114897932) (lf 8707908114877520871436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943823) (lf 116559171977244)) (node (node (lf 7315234853) (lf 900822187572265018) (lf 7315234853) (lf 7315234853)) (node (lf 1728659) (lf 1062942981286101034) (lf 1728659) (lf 1728659)) (lf 140754267570396) (lf 13087211584)))) (node (node (node (node (lf 1204357) (lf 1144037463741677664) (lf 1204357) (lf 1204357)) (node (lf 12550824083) (lf 1008919572671742016) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038938879508502) (lf 1071984265401319528) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3162371)) (node (node (lf 11476770955) (lf 83570400264216) (lf 11476770955) (lf 11476770955)) (node (lf 1126004372998078634) (lf 1071972720797663268) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843421) (lf 1153052360450097232) (lf 1843421) (lf 1843421)) (lf 3547567)) (node (node (lf 954862087049461892) (lf 954876376337989660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1646665) (lf 8707502790911056789516) (lf 1646665) (lf 1646665)) (lf 16443547845) (lf 3359103)) (node (node (lf 303139) (lf 109959216431148) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465358) (lf 8560226076996030562318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528305913909) (lf 102265520603180))) (node (node (node (lf 2483101701) (lf 123151744991248) (lf 2483101701) (lf 2483101701)) (node (lf 3557072917) (lf 1008922872817385556) (lf 3557072917) (lf 3557072917)) (node (lf 6510288981) (lf 9002839860469435924516) (lf 6510288981) (lf 6510288981)) (lf 3490065)) (node (node (lf 9463480452) (lf 86868935032860) (lf 9463480452) (lf 9463480452)) (node (lf 1423172670513905692) (lf 1062965522885083192) (lf 1423172670513905692) (lf 1423172670513905692)) (lf 1585320401457348688) (lf 3440975)) (node (node (lf 13745439023113) (lf 918821190502809630) (lf 13745439023113) (lf 13745439023113)) (node (lf 128107668906181) (lf 1071944681640542220) (lf 128107668906181) (lf 128107668906181)) (lf 15638241481) (lf 109964249595920)) (node (node (lf 161630826807302) (lf 7379535397975390371892) (lf 161630826807302) (lf 161630826807302)) (node (lf 62127843434569) (lf 936830091722539028) (lf 62127843434569) (lf 62127843434569)) (lf 66528440393833) (lf 98960543318068))) (node (node (node (lf 13221798021) (lf 954862082686615568) (lf 13221798021) (lf 13221798021)) (node (lf 1098979476296204436) (lf 936825693877698572) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008925627771322520) (lf 8707691958588081111082) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3408159)) (node (node (lf 9346855575561) (lf 918833285130780700) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362592313) (lf 8707493781512778776584) (lf 4362592313) (lf 4362592313)) (lf 106994141370981130044981282) (lf 3408225)) (node (node (lf 7969822190145161560200) (lf 1144001175227334686) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15772278987) (lf 8560117989505461846028) (lf 15772278987) (lf 15772278987)) (lf 1941613) (lf 4496654364)) (node (node (lf 10994736881380184383522) (lf 954862085102796852) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 123709085573325) (lf 1062939682751217700) (lf 123709085573325) (lf 123709085573325)) (lf 17114816699) (lf 112161125400640))) (node (node (node (lf 9740205138888510980100) (lf 83567178907672) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1405158271937314840) (lf 116010826072120) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728715) (lf 7674728341350577111096) (lf 1728715) (lf 1728715)) (lf 3162411)) (node (node (lf 46731190542357) (lf 112155286831132) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111478853765) (lf 8707628889501600137224) (lf 117111478853765) (lf 117111478853765)) (lf 7852597349) (lf 3441009)) (node (node (lf 10551960982613777399822) (lf 1008908577555300396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713566560397) (lf 1153052355886694412) (lf 112713566560397) (lf 112713566560397)) (lf 1144045712696983758) (lf 13087146012)) (node (node (lf 1400975) (lf 927843785336537146) (lf 1400975) (lf 1400975)) (node (lf 102762089264516544363790356) (lf 140749435043890) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2089087) (lf 1008916280780783688)))) (node (node (node (node (lf 1204359) (lf 83564762955792) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 1008922871206674496) (lf 1482805) (lf 1482805)) (node (lf 2023641) (lf 140753461575790) (lf 2023641) (lf 2023641)) (lf 3252619)) (node (node (lf 11476885643) (lf 7822257240352062128152) (lf 11476885643) (lf 11476885643)) (node (lf 9224227823600260169882) (lf 950357389318963242) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 794719) (lf 3375433)) (node (node (lf 1677910023) (lf 1144027563506122780) (lf 1677910023) (lf 1677910023)) (node (lf 44535120437257) (lf 8559955859918876213260) (lf 44535120437257) (lf 44535120437257)) (lf 7047274535) (lf 3473791)) (node (node (lf 1351843) (lf 1144026463994478636) (lf 1351843) (lf 1351843)) (node (lf 131405666967695) (lf 1153049057485979662) (lf 131405666967695) (lf 131405666967695)) (lf 16443662517) (lf 4496818220))) (node (node (node (lf 2483200005) (lf 86864371630096) (lf 2483200005) (lf 2483200005)) (node (lf 101716973740181) (lf 950349690455752712) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288969) (lf 8560226089090658467876) (lf 6510288969) (lf 6510288969)) (lf 3375385)) (node (node (lf 13691363460) (lf 4295327772) (lf 13691363460) (lf 13691363460)) (node (lf 69823350956063) (lf 1044951125986181200) (lf 69823350956063) (lf 69823350956063)) (lf 123709622460577) (lf 3391829)) (node (node (lf 10330573011789929414664) (lf 7822230222052832739358) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8560226109437932765320) (lf 7674584201973245181964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960491) (lf 139651063988240)) (node (node (lf 1324114368157466630) (lf 927840484519837748) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62127843434513) (lf 7674728321559367811092) (lf 62127843434513) (lf 62127843434513)) (lf 13872496543863466033208) (lf 107214464221236))) (node (node (node (lf 2617319431) (lf 109955995140112) (lf 2617319431) (lf 2617319431)) (node (lf 12819259543) (lf 1098994316951322636) (lf 12819259543) (lf 12819259543)) (node (lf 680011) (lf 8560226092389193351210) (lf 680011) (lf 680011)) (lf 3522847)) (node (node (lf 1225023080250851336) (lf 98963563118620) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1614019) (lf 8781289765007005958152) (lf 1614019) (lf 1614019)) (lf 1876163) (lf 3514795)) (node (node (lf 3959676955) (lf 918833285130780716) (lf 3959676955) (lf 3959676955)) (node (lf 42336231399437) (lf 7674728317161321299980) (lf 42336231399437) (lf 42336231399437)) (lf 15906676941) (lf 102265520603164)) (node (node (lf 15772115115) (lf 927843783054721082) (lf 15772115115) (lf 15772115115)) (node (lf 114912791199944) (lf 114359947362342) (lf 114912791199944) (lf 114912791199944)) (lf 17249034477) (lf 116559171977280))) (node (node (node (lf 13490004103) (lf 954846689523630104) (lf 13490004103) (lf 13490004103)) (node (lf 12416622745) (lf 127557510103144) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 8781587032269226901566) (lf 1663131) (lf 1663131)) (lf 3391789)) (node (node (lf 83417800140907063963435012) (lf 8053587996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8412634141899923931268) (lf 7674728314962298044424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693637) (lf 3178869)) (node (node (lf 105014166282383) (lf 109955995140140) (lf 105014166282383) (lf 105014166282383)) (node (lf 130306155323533) (lf 882793497424855054) (lf 130306155323533) (lf 130306155323533)) (lf 13577312605488510992464) (lf 878300893987373086)) (node (node (lf 1958031) (lf 1008908578629353530) (lf 1958031) (lf 1958031)) (node (lf 9003002018649834406084) (lf 1098979474886524984) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093884494345342271550) (lf 954875284275494988)))) (node (node (node (node (lf 1335435) (lf 2953019408) (lf 1335435) (lf 1335435)) (node (lf 3557187605) (lf 123152819290176) (lf 3557187605) (lf 3557187605)) (node (lf 1728663) (lf 8560054952304818077732) (lf 1728663) (lf 1728663)) (lf 3178761)) (node (node (lf 15944059559947) (lf 83570400428056) (lf 15944059559947) (lf 15944059559947)) (node (lf 3959857197) (lf 1044951123436044330) (lf 3959857197) (lf 3959857197)) (lf 1843423) (lf 3490121)) (node (node (lf 10671562903) (lf 123152819290140) (lf 10671562903) (lf 10671562903)) (node (lf 99135164195684672269221896) (lf 765699906978791436) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577847527) (lf 4496523280)) (node (node (lf 10773132750418740527108) (lf 116555749425196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8781650092566125297806) (lf 1044923084413141012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1103514964915290292) (lf 116561319460908))) (node (node (node (lf 10000343173) (lf 4295327760) (lf 10000343173) (lf 10000343173)) (node (lf 134702322573461) (lf 1004417075240370184) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973286937) (lf 1153049058962374692) (lf 5973286937) (lf 5973286937)) (lf 3490073)) (node (node (lf 10671480971) (lf 116553870049308) (lf 10671480971) (lf 10671480971)) (node (lf 17114325179) (lf 140751650029648) (lf 17114325179) (lf 17114325179)) (lf 8302034753247350751392) (lf 3359063)) (node (node (lf 88520954929301) (lf 918821190502973470) (lf 88520954929301) (lf 88520954929301)) (node (lf 1663051) (lf 1153011673955860492) (lf 1663051) (lf 1663051)) (lf 15906726091) (lf 89620398735384)) (node (node (lf 15637717129) (lf 98964100087860) (lf 15637717129) (lf 15637717129)) (node (lf 62128917192781) (lf 1153035863748902932) (lf 62128917192781) (lf 62128917192781)) (lf 8523833451) (lf 900827140340645946))) (node (node (node (lf 13355786375) (lf 123151745286160) (lf 13355786375) (lf 13355786375)) (node (lf 135252279705750) (lf 116009215361044) (lf 135252279705750) (lf 135252279705750)) (node (lf 1007643) (lf 1153049059365027882) (lf 1007643) (lf 1007643)) (lf 3260709)) (node (node (lf 10403094675) (lf 900822184887795740) (lf 10403094675) (lf 10403094675)) (node (lf 46734412161093) (lf 1062937482117349384) (lf 46734412161093) (lf 46734412161093)) (lf 1892547) (lf 3211625)) (node (node (lf 12550627475) (lf 98963563118636) (lf 12550627475) (lf 12550627475)) (node (lf 59928551661581) (lf 8707800028486463782924) (lf 59928551661581) (lf 59928551661581)) (lf 69826572574823) (lf 109964249595932)) (node (node (lf 3020251149) (lf 102262634971194) (lf 3020251149) (lf 3020251149)) (node (lf 696403) (lf 828755800662409258) (lf 696403) (lf 696403)) (lf 17248919773) (lf 10939662400))) (node (node (node (lf 13490135177) (lf 711652306961285144) (lf 13490135177) (lf 13490135177)) (node (lf 3959840811) (lf 17181597856) (lf 3959840811) (lf 3959840811)) (node (lf 6510321749) (lf 1153035866970128452) (lf 6510321749) (lf 6510321749)) (lf 3309875)) (node (node (lf 117110136283283) (lf 1008916274136809500) (lf 117110136283283) (lf 117110136283283)) (node (lf 5302198343) (lf 9002947931467330224136) (lf 5302198343) (lf 5302198343)) (lf 6778560549) (lf 3408249)) (node (node (lf 8191210140627843072142) (lf 123151745286188) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8707854109071898132676) (lf 1071944681774759950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852679219) (lf 918841536971112478)) (node (node (lf 11289668610479358230546) (lf 954873077803057216) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 729159) (lf 140750240350270) (lf 729159) (lf 729159)) (lf 141304358887615) (lf 1144026468625399884))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144030866671910996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 1008918473160097856) (lf 16308936883) (lf 16308936883)) (node (lf 974919) (lf 1062963872007028816) (lf 974919) (lf 974919)) (lf 9408965512754617893054)) (node (node (lf 2885804043) (lf 918817891967926296) (lf 2885804043) (lf 2885804043)) (node (lf 102816351084699) (lf 950373881590972452) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 8781695128555888640080) (lf 6241755165) (lf 6241755165)) (lf 3375425)) (node (node (lf 810731505810817156) (lf 112157702848540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 15503843527) (lf 720654015100207116) (lf 15503843527) (lf 15503843527)) (lf 16443613413) (lf 3187075)) (node (node (lf 15033704606) (lf 927851479636181036) (lf 15033704606) (lf 15033704606)) (node (lf 1695823) (lf 8707628892800135020558) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 1144021518340046878))) (node (node (node (lf 1089541) (lf 112155286536208) (lf 1089541) (lf 1089541)) (node (lf 7852204085) (lf 8265096218100487585864) (lf 7852204085) (lf 7852204085)) (node (lf 1630359) (lf 9002812838871671652388) (lf 1630359) (lf 1630359)) (lf 3244301)) (node (node (lf 42334217805837) (lf 918821190502694940) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362444829) (lf 950367285863284792) (lf 4362444829) (lf 4362444829)) (lf 12986944728738600517712) (lf 3539277)) (node (node (lf 1302679) (lf 837756396002181150) (lf 1302679) (lf 1302679)) (node (lf 119311039013061) (lf 936836692819181580) (lf 119311039013061) (lf 119311039013061)) (lf 13282160193960349040712) (lf 10939269136)) (node (node (lf 12148056197) (lf 139646433361964) (lf 12148056197) (lf 12148056197)) (node (lf 53331750412365) (lf 6789140490831622602772) (lf 53331750412365) (lf 53331750412365)) (lf 17114783975) (lf 139651063988268))) (node (node (node (lf 13221601413) (lf 139646432804880) (lf 13221601413) (lf 13221601413)) (node (lf 1098979476296319140) (lf 950349690724188172) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101272265) (lf 1044949469739221030) (lf 15101272265) (lf 15101272265)) (lf 3473693)) (node (node (lf 13892706439) (lf 837768490630152220) (lf 13892706439) (lf 13892706439)) (node (lf 2089151) (lf 720652915320127496) (lf 2089151) (lf 2089151)) (lf 876647) (lf 3490139)) (node (node (lf 7969822190145161576596) (lf 8265096195010743402526) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13893214411) (lf 8781415867995595816972) (lf 13893214411) (lf 13893214411)) (lf 16846250155) (lf 107212987154460)) (node (node (lf 127555698196616) (lf 7822347327737772490804) (lf 127555698196616) (lf 127555698196616)) (node (lf 62127843385361) (lf 882795697656070180) (lf 62127843385361) (lf 62127843385361)) (lf 2056379) (lf 107214866939962))) (node (node (node (lf 40133315338245) (lf 112158239719440) (lf 40133315338245) (lf 40133315338245)) (node (lf 66524816023605) (lf 116009483894820) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810587) (lf 1153055656971763762) (lf 1810587) (lf 1810587)) (lf 3260711)) (node (node (lf 46731190509587) (lf 102262098051100) (lf 46731190509587) (lf 46731190509587)) (node (lf 125907840344261) (lf 1153011673687425032) (lf 125907840344261) (lf 125907840344261)) (lf 8929278100447367282850) (lf 3342703)) (node (node (lf 1302559) (lf 918836583665713196) (lf 1302559) (lf 1302559)) (node (lf 130306155323595) (lf 1153049057351761932) (lf 130306155323595) (lf 130306155323595)) (lf 17114718439) (lf 116561319460892)) (node (node (lf 7315234829) (lf 7822338323837052616762) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 1098971778305130538) (lf 1744981) (lf 1744981)) (lf 140754267504860) (lf 139651063988288)))) (node (node (node (node (lf 1335429) (lf 13087211632) (lf 1335429) (lf 1335429)) (node (lf 16308986035) (lf 113257214492736) (lf 16308986035) (lf 16308986035)) (node (lf 1777875) (lf 140753058922600) (lf 1777875) (lf 1777875)) (lf 3187075)) (node (node (lf 13624254603) (lf 1143997876691894296) (lf 13624254603) (lf 13624254603)) (node (lf 1126004372998078618) (lf 140751649669156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 1153051262549065832) (lf 14832804045) (lf 14832804045)) (lf 3195205)) (node (node (lf 954862087250813060) (lf 1008919572671741980) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 40136939708425) (lf 1152999579327774732) (lf 40136939708425) (lf 40136939708425)) (lf 16443547813) (lf 3383707)) (node (node (lf 319523) (lf 1144024264971190316) (lf 319523) (lf 319523)) (node (lf 100949364644900102929432590) (lf 8707800029585975410702) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13724918087124272316468) (lf 107214866432044))) (node (node (node (lf 4630585349) (lf 7516422160) (lf 4630585349) (lf 4630585349)) (node (lf 7852171301) (lf 9371954912317672259668) (lf 7852171301) (lf 7852171301)) (node (lf 5973385289) (lf 1153022670682914852) (lf 5973385289) (lf 5973385289)) (lf 3522833)) (node (node (lf 112159649513604) (lf 1144001175226662940) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564735) (lf 950373883738456132) (lf 1564735) (lf 1564735)) (lf 1585320401457315920) (lf 3457359)) (node (node (lf 31337759301641) (lf 954849988058644510) (lf 31337759301641) (lf 31337759301641)) (node (lf 128106595131529) (lf 1098966279404814348) (lf 128106595131529) (lf 128106595131529)) (lf 128108541542600) (lf 123158389325840)) (node (node (lf 161635054706722) (lf 837768494790950964) (lf 161635054706722) (lf 161635054706722)) (node (lf 44535523123217) (lf 1153019371074240532) (lf 44535523123217) (lf 44535523123217)) (lf 66528306077753) (lf 107214463828020))) (node (node (node (lf 7231862348606289805445) (lf 102258876825616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819308723) (lf 950373879980359692) (lf 12819308723) (lf 12819308723)) (node (lf 761931) (lf 1153022671085568042) (lf 761931) (lf 761931)) (lf 3440927)) (node (node (lf 44531361898509) (lf 927840484519739420) (lf 44531361898509) (lf 44531361898509)) (node (lf 175926223028280) (lf 1152998479547695112) (lf 175926223028280) (lf 175926223028280)) (lf 1892581) (lf 3440993)) (node (node (lf 1269787) (lf 837768490630152236) (lf 1269787) (lf 1269787)) (node (lf 13893197963) (lf 1153022669072302092) (lf 13893197963) (lf 13893197963)) (lf 62129722466349) (lf 13086588956)) (node (node (lf 10994736873683535806474) (lf 9371900851529957670964) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123709085573321) (lf 1098968479770247204) (lf 123709085573321) (lf 123709085573321)) (lf 16846315707) (lf 112163272884288))) (node (node (node (lf 9740205143286557491204) (lf 900803493189877784) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515701) (lf 116011631378500) (lf 1515701) (lf 1515701)) (node (lf 2056403) (lf 8781587028970692018232) (lf 2056403) (lf 2056403)) (lf 3195179)) (node (node (lf 46732801155093) (lf 113254932676636) (lf 46732801155093) (lf 46732801155093)) (node (lf 125908377247941) (lf 7674647250169005228040) (lf 125908377247941) (lf 125908377247941)) (lf 7047258181) (lf 3457393)) (node (node (lf 10551960982613777367054) (lf 102262098051116) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 130305886871693) (lf 1153055654421626892) (lf 130305886871693) (lf 130305886871693)) (lf 62129856946281) (lf 10939727900)) (node (node (lf 1958059) (lf 8265096210403906191418) (lf 1958059) (lf 1958059)) (node (lf 102762974726248130400632852) (lf 855785095008075832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093884496544902529118) (lf 109964249923656)))) (node (node (node (node (lf 1335431) (lf 83565836697616) (lf 1335431) (lf 1335431)) (node (lf 3825639475) (lf 116555749425216) (lf 3825639475) (lf 3825639475)) (node (lf 1777815) (lf 6789167521225479897124) (lf 1777815) (lf 1777815)) (lf 3293443)) (node (node (lf 13624500363) (lf 927825091357048856) (lf 13624500363) (lf 13624500363)) (node (lf 4362559541) (lf 950360687853895722) (lf 4362559541) (lf 4362559541)) (lf 778319) (lf 3408201)) (node (node (lf 2080563219) (lf 116555749425180) (lf 2080563219) (lf 2080563219)) (node (lf 57729259970569) (lf 1153002877862707212) (lf 57729259970569) (lf 57729259970569)) (lf 7449927719) (lf 3506559)) (node (node (lf 1400995) (lf 954876376337989676) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 738678309751390228) (lf 113813078204559) (lf 113813078204559)) (lf 16443547861) (lf 13086752812))) (node (node (node (lf 4630683653) (lf 86865713807376) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025331) (lf 950352988990685192) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120967257) (lf 8707800041680603316260) (lf 8120967257) (lf 8120967257)) (lf 3408153)) (node (node (lf 1171471) (lf 109955994976284) (lf 1171471) (lf 1171471)) (node (lf 69823216705567) (lf 1062965524495695952) (lf 69823216705567) (lf 69823216705567)) (lf 141302345441441) (lf 3424597)) (node (node (lf 10330573028832560988180) (lf 7822257243650597011486) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8560262138234951729288) (lf 8560027917512914272268) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7181262891) (lf 107212584484888)) (node (node (lf 1515685) (lf 954862082686713908) (lf 1515685) (lf 1515685)) (node (lf 53331750395977) (lf 8560226080294565445652) (lf 53331750395977) (lf 53331750395977)) (lf 13872496543862660726840) (lf 1144021519816441908))) (node (node (node (lf 4764803079) (lf 112155286831120) (lf 4764803079) (lf 4764803079)) (node (lf 104465954128022) (lf 140751649472524) (lf 104465954128022) (lf 104465954128022)) (node (lf 1007699) (lf 8707800044979138199594) (lf 1007699) (lf 1007699)) (lf 3178789)) (node (node (lf 1225023080250834952) (lf 98964099989532) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1630403) (lf 7674512142180183867400) (lf 1630403) (lf 1630403)) (lf 1876131) (lf 3539297)) (node (node (lf 10671579283) (lf 927840484519739436) (lf 10671579283) (lf 10671579283)) (node (lf 59928820162629) (lf 8560172032700990390284) (lf 59928820162629) (lf 59928820162629)) (lf 130307833233612) (lf 107214866432028)) (node (node (lf 1053944578863022218) (lf 954865381221597242) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123159329751244) (lf 129753110380582) (lf 123159329751244) (lf 123159329751244)) (lf 16846332141) (lf 116561319460928))) (node (node (node (lf 10268778629) (lf 83570400133144) (lf 10268778629) (lf 10268778629)) (node (lf 1531963) (lf 129756533358700) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 1153052359242137662) (lf 2056347) (lf 2056347)) (lf 3162419)) (node (node (lf 83418980840614172431630340) (lf 139646432968732) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8412670170696942895236) (lf 8560226073697495678984) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315693605) (lf 3195253)) (node (node (lf 8191075032088930599054) (lf 112155286831148) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 130306960629957) (lf 936836692953399310) (lf 130306960629957) (lf 130306960629957)) (lf 1657386792662171728) (lf 878304192522305566)) (node (node (lf 16040419471) (lf 9371954898024021098554) (lf 16040419471) (lf 16040419471)) (node (lf 8117540287063797563540) (lf 140749837697080) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 115457101795695841518534718) (lf 1008918479804039244)))) (node (node (node (node (lf 1597579) (lf 98959536390160) (lf 1597579) (lf 1597579)) (node (lf 7852171315) (lf 123153356161088) (lf 7852171315) (lf 7852171315)) (node (lf 1827015) (lf 8707628904894762926116) (lf 1827015) (lf 1827015)) (lf 3211529)) (node (node (lf 15944059559941) (lf 7822320290746845429784) (lf 15944059559941) (lf 15944059559941)) (node (lf 3959857181) (lf 1062965521945559082) (lf 3959857181) (lf 3959857181)) (lf 1827023) (lf 3539273)) (node (node (lf 10268893319) (lf 123153356161052) (lf 10268893319) (lf 10268893319)) (node (lf 99135754527527676485877768) (lf 801728703997820940) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040911047) (lf 13086457872)) (node (node (lf 10773348927599370608674) (lf 116556286296108) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8781650092566125265038) (lf 1062937482922655764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023543) (lf 123158389325868))) (node (node (node (lf 11074084997) (lf 109955994976272) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025317) (lf 1062965519663857672) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901657) (lf 8781713118765142343716) (lf 8120901657) (lf 8120901657)) (lf 3522841)) (node (node (lf 113810124955787) (lf 123151745122332) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819325087) (lf 140752455336016) (lf 12819325087) (lf 12819325087)) (lf 9445746397716005191840) (lf 3424599)) (node (node (lf 88520954929289) (lf 927828389891932190) (lf 88520954929289) (lf 88520954929289)) (node (lf 5302231115) (lf 140746883907596) (lf 5302231115) (lf 5302231115)) (lf 15906726059) (lf 107212584779800)) (node (node (lf 1515657) (lf 1144013269854847028) (lf 1515657) (lf 1515657)) (node (lf 53331750395921) (lf 8707908119275567382548) (lf 53331750395921) (lf 53331750395921)) (lf 8523833403) (lf 918841538850160698))) (node (node (node (lf 891795199122014343) (lf 7516717072) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 135252682408086) (lf 950352989795991572) (lf 135252682408086) (lf 135252682408086)) (node (lf 104576584825608356753915930) (lf 8781713122063677227050) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326245)) (node (node (lf 12013707411) (lf 918836583665713180) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 140748226887688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990891) (lf 3309929)) (node (node (lf 12550627467) (lf 98964099989548) (lf 12550627467) (lf 12550627467)) (node (lf 100344827939109294114947140) (lf 8781587004781436207116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826572574799) (lf 112161125400604)) (node (node (lf 7315234859) (lf 1144016568389730362) (lf 7315234859) (lf 7315234859)) (node (lf 1745107) (lf 882798996190953514) (lf 1745107) (lf 1745107)) (lf 16443613405) (lf 7516741696))) (node (node (node (lf 900803497552822404) (lf 810731499300421656) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638576115755) (lf 17181696160) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 9003056050843736145988) (lf 6510321741) (lf 6510321741)) (lf 3178809)) (node (node (lf 99516071190661) (lf 109958679560220) (lf 99516071190661) (lf 99516071190661)) (node (lf 5302181895) (lf 1153035862943596552) (lf 5302181895) (lf 5302181895)) (lf 15906709733) (lf 3424633)) (node (node (lf 8191210140077751713934) (lf 7516717100) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8117504253868195217548) (lf 140748226936846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577896691) (lf 954870333990141982)) (node (node (lf 11289920815357093109794) (lf 1008916274136809536) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 974937) (lf 1044942876427747396) (lf 974937) (lf 974937)) (lf 9445881521099734106334) (lf 1008919579315667022))))))
set_option maxRecDepth 524288 in
private def p23916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8c02881a115ea09f45758ae9049e2bcc0028ae3031a094c383865715b60014571803115960de467f427d8a120a1c144853f04a30ddc2ab41a195d2093c579800515c6063427e803903422bac0ec82510cae1c1c129c6610cda342a128c005192a2b8a0e5c00515c607640c681ca83432ba40288323147628f41438289034234945658d2119fd06860028ae3007213f40c681ef03da2bec569851700b206d433087070cae0682028cae9049e2bcc191820d04a609441018199000a2b8c0c68af909ee079468086570cb61c1c37c86610cda1b8c13e8d0b15962bac144805115ea0d740f78afb0a621542028c2d507e2074c02843f187e60fc42f4408f898e06d2028c00515c60634025802500a2023c0da85030a2a2bda680c00515c60c8c10682031a0200c413e8aca9a03001457181e509ee325213ec04304fa041a67fc0430169325e67f86568397325c68081ca9a4b00140f18ae29a470ab432b46258cae1c1c336800515c606340f9862503992b6e68f800515b62b8a690c36f06f611e268ec303067134060438afb03ea2b4a191cae91a3a09bc0cc800515c6340457e8cfd01be2b5c67580351a3e0014571818d09e2145419181a49a03340468fc1c115ed34060028ae315d2347428a8d0f0647195c383800515c60634680408f800a2b8c0c68a3b147a0bdc191808e9a3b001457181991a37078c0ec81e515962bac57c8d19811a14fc0eb4d0b84f6342a68bc51909cd345618280249a270b441f482e0992f14d464b4d11800a2b8c0138039006a2bd456b83f301be043217cc507000a2b8c0138039006a00c457a8ad715960b541f982f89a1f063427d822f033d1a0e57d85170a6a1a0a686c66d0cc2342e0e681cb098e000c0d84d09888610aa67bc18d03392b6e2788c948db7057c0ae80248d070644330866d0362000c0e7467789261792312c53515f5183630680068c37057414746118c22001a307c60f0cc207de574818f035e06b428b805915f607dc569461585aa0be61bc82f88c27110c1fc437786ee0dac23c45eb8e0e19da2f1c61b0c7d14ee2f184650bd514ce16a82f8855b1c1c33042ab8c2a199213ec14315b504a629981cc815714ec29e8478806704a412f4005836e2bc40028ad7044a00ca042c6630e1219ba019c03315e61b6c57e850f032a021413b827915de08ec67b408595d200cc579808515d606dc57882cd031e001456b80ab1596058c0f781ed15f62b4c28b8059036a19843078683055902ae57486db15fa143c0c7800515ae06540554085836e2bc40198af3059a2ba436d8afd0a1e063c0028ad7032a09ec0428acb015701140d581bb04762bdc577851501b6184a042c163010a077415581cb19fe1a0a019cae9031e001456b8d0915f207ac57581df1a16009c022804d15962bd41718163010a13d41ae8955006602ac577862501b609f4307867703f9342e36d8afd03d62bac2878ae9031e001456b8195035606ec11d8af715de145406d827d0c2707f433c86130cc606ba684c6db15fa2bfe2ec8afe99e719bc309866319e5341e16a804d0a220bd2681c2d5009a144417b46db95d2063c0028ad7036e2bc40dd8af709da16bc28a8d0707ce0fa457a82d5009a144417b830d0a52340c36d4d07837606dc5748af70a2a2bc42d7818f1a0613b437a85909a0b063c0d74d038c1e340633081ae99ff1c1c336408f95ee14540d74005832a01240478af90a1606ac0dd82150472090c57b8aef15fa13b400243858cc60cee3848678811f0cec04740058afa064c0db800515e1023e1c28acb009206540d585110a9a02b405a801b011e0434247837c870b0cec0f38384867706dc57882150472090c5778afd032615f4279800583762ba457b85af0b1e1bd430786610cee0cec0028200870b026c02481b715e206540d585110a1e2bd457e835d07091a4620b825e870b1534113895505c7124c1c2403380660b4411c823b15ae2bf40b183e901560b8c31386f90d2133f62c0821299f713dc01a81a499f3152404b81d699ef1604109800d035533d62448441097933ce0c88cf180b206c2677c70f0c9533b62c0823b0b3933ae571822d15ad33a61dc85251909339e02a833a99cb025c23c4ce38b4216dc344c2cf0dfe1c043444ce1893a12dc25a85ff08e60e6234dc6f10d35337e24e83df088210aa66ec49d079a0d1c1cd432d811a02b2191c32d064610aa66dc5410ad933662e885cf09cd335e657817f0a870564012433b8a2a06ca19ac33b08260cd22a0c5430a8211e266ac44b0291334e225814a99a31b34667c70b0d69333624283ed02ca1adc3808644999712040b284a91993190c38586cc998f0cfc1b04cc5869e0e82661c1b71631330613a8103029132fe24f8301068e0f2c1cd4cbd893a0f3c65dc301073d32e6180849d079e0e6a65bc49d07a2122c25d4cb58b8e17a2659c4a10b5217343038cb183ee0a42329c64b0e1e18d2146c49b02aa16fc0b6814d8be2194c36a8716828b053420b814485170a3423b828a995f048c0ab817e995b14042974cab8aa615542734ca99952239414c88be99530a6c153896c994f0f0405180d2994b056c0bc4ca380fa0cda650c2750291327e24a842d08fa12aa64ec17902ae041a64dc495079210e42574c998116023c23c4c97832209ec0e64c95831a0682649c043015d) (ReplayFast.packedGroup 6 0x4ee01d80ac826704ec20081328c7f18fc24b838d0d1a1ac20dac49d030206d26adc3b30902125419f8d570c5218ac38786f10d521b441c583fd095135661ee843101e6163424283ee8cf70f7c33d4d5781460ea406941a587be06926aac0470159354e2bc86ef8de21bba6a8c4930bc1073610181cc9a7f125469f4d4f85d60fd2309c3df0922166c3094d4d857632960938ca49a970a944924d49854a257a652c4a3031632926a3c687059d33d62198cf495fb0f7c2488afc9a8b00fc1264d438926179a6a0c2a512c134fe3128cea9a7b03244bc41cd84e20732659c2bd02b632cc6994d3b856e053624c814c810f10fc0434d399a4a16d269bc5870bc934d610182569a67128c093815b02fd34c6292831e9a5f12442f44d2d81460592695c409026d34a61a3847883ff10dc64f858d03fd09661388256810f04dc04385b484af095c214825895e72bcc2d8414d829a05aa693c121088a051a263c4a3098d067615e819c83b705ac0ed82ce9a4b333c37e4d1f84ce346e2c685b48d031c2c3404d118ac63432687c5510df51af638786bd081934362d185a709cd189631282ce87f311141fc4d0b8e2a1abe37886ae9a0301a409c4cff8b3612442f24cf581da04da678c0b301462cc2675c437090212aa670c55f0ae932c665886b6992f182457fc48d097d2bf608183f895f710ec29285b68a6333642984af784060922253c4350786129a298c2b9051e0a44107853095eb01a40004af3880e0c7a261c48109852bbe23384770bd1093e1ef824e95d3130c08986d702d61956346865495b711dc2f24a3d845e30a251dc4810872130c09b86f98d9e18e6380863884b71c3c12d46e3881a18d438786bc83a30744386464b894606d615f81b48c87190c32546d387c617242c246b78942173416186068d6b0f7c24783f88d070f7c1fc467b85ca0fd233cc3df07e919ce36a86d28ca7194c09b432382260c8a338c4a105961802337c48d0bc919b62ac85788ccf158c27346658ac6159c273466184060a2a32dc203051d18f624c863c8c871c3c365425b8932096a31ec4ab0d961c3c12dc64b0e1a096a13ec43307ba09f2312c6d30daa1a2a307c6cb0aa31c3c38644c589461312298c1d509cd131e15d84c5824e3292261c43909550e1618083388647126c158815502d50be619086b505071c2c34b427f8e021ada13ec3ef026e09ee35a870b0c6d096e0b5840b0be108a6090814684431c2c32141ff8b6a07de36986d50e09076e32581d18e1e1a1a0e6c1210b52096a0e5c64b0e1e19020dac11d194906be24e8cf4834b123c17283f6834309ac21f8138833b1734047c5a90c01021e38280518daa18f2001c4ff0aad00060d08af300a22bbc13c8ae9033a2bac0288aef00022bf42be800515c608840c681ff0cf61b943338673010e2b4c0fa8afb0a6a145c0014087810e016404781d0833b0144577800115fa15f40028ae3044206340f681ef15a62ba457d80590a2e07fc1c281b480030014571819d000213dc57f8af8833b0684579805115de0014571818d098e2ba40ce8afb03de07d45758ad304fe01640da86630e1219bc0e5419d80a22bbc0d08af304f20014571818d15d2131c0288aef0a6a2bac0f68ad300b206d433187090cf2132c10d81fe800300040d08af300a22bbc0028ae3031a067457d81ef03ea2bac5748ad304fe016404381d10ce21be433281ac833b145c5744001835e2be40ce800115f506760d08af300a22bbc0028ae3031a07bc0fa8aeb15d22b4c0e680590ce20aac0da4001835e2be40d08af300a22bbc0ce87090cb219e413c800515c607940288aef000a2b8c10d818d03fa00040d241cd831a09fc0ed8128833b198c0028ae3033a2ba20d7c2f900a22bbc0028ae3031a086c0d781d915d607b4569832315d106be0288aef000a2b8c10d81a115e609e40c681a50cae1c1c330866d039a2bac57481ed19e22b4a001c1b5000607420d0cae903d62bac0288aef000a2b8c10d81d903d62bac0028ae3098606c432b8ad30e0e07e4341419d8a2e068205ac09508f101460cc8051098a02d402881eb15d608a40028ae303e22ba40d88ad280a302d40288af1000a2b8c13b828315d6088c0ec8625098502d613d819d1a4a2b2c0028ae3147628f40f281d915f22bac14382891a4206746928acb00a22bc40028ae3031a02340588223004e011c57a84fd04fa07da059c0b3001602d20cec27b04ee0144578800515c606340d78aeb15d2343438386570406088c0028ae3031a067c0ce84fb1a222bf20d7c05115e200145718223035d09ee0cc84c500a22bc457982cd0452258c13d8aeb035f06bc26144c5800a346c571422980a22bc40028ae3045208ac56b8afd047b066411e44c3800a2b8c0c68530836301640c684c50362130c263819f192e073a262c18d0cc2198c38387090cae19bc0cf84c5039d14c60cf8d0f033a13dc57e82f915f10fc6209841519c1094e2e085e4847b037c11e8cfc839f021c0e7424f89120fe20d7c60f0cad06860c681ae80a32ba41278af3000a2b8c0c6805115ae33ac01a81a115d6094c0f781ed15f62b4c28b832380b206d413ec6610e0e195c0d14253800a2b8c2788d1e834300145718ad7006a06340ec82530e0e195c56d405180a20c8c0028ae3147628f40d08af504fa2bac0ec8a3d1476)) (q (ReplayFast.packedGroup 6 0xccc19c82db05ce148c29583ed1b12333c37e85b10b0e38861038e1f995617a2103c5a5040e1612206c49905f60c04206861912f21abc389855f1c3b0e2470dc4590bdd386624686090b8212ec20a86709c2f11742f84e1583a60a42709cc990161384603d82ed0665383e30485c11c1b16a416386009ae302dc05d8d709c1709a42c680ef010d1b9622086e48dc71b8c09a4e098b4217ba703c28908f1381666783ea9c07056c0bf4e018036041a6ffc03b06fd37f632786ad0dc104e620485af027136e62928321063e0b6c2048407026a16c40728db89bf710e42928321063e102420381351bf30fa42d84df7824e05fc36982af0592258c4c18df58b7e37ce2d085f09be30b6c1714deb8946109c17d8419060211e44bc833d07120e2c2af80b71bd6260a6f7c5c10c1537b617e838a95e714945794deb859605fa6f4c34908f1379e66883ea9bcb120425581511bc71b2c6778168839705940e581689bc3183c2554ddf999e1b342554ddd8d4a1ae26e5c47d0b1a372a6edc3ed199e1b342544dd988be1c5a698c2fd1a61375e09180249bab143417a4dd3868e0e626e8c559016e373e17e838e9b9b116c1c54dcb895233441f74dc98246038a6e3c54d0a75371607280eb0d06370e2cd89509b7f185c2664db1855e36fc4c186091b6136fe15782b71b7d35fe304819c99eb18e435f843f1afe33d26e0c5230a4a0cd44ba4dbf9a6a258a6dec27b026933ee67d85b09b771afc6668ceb05b636e62c383fa9b6f013428881aa9b6316a46d4c5c10c0133ee203831a99d714942dc4cd78d9e0b7a666c6990d7e149418d84070b6d332e2e085fe99830cfc1c44c9d8472097251dc4811b611c3e02582f48e170d1c1cd47098c1a19fa383c2af04ad1c061b384788dff140c17946f78352069c29946f18c22187a373c03d00820fda372c48909751b8624b8da885d70f7c1754495892a28ea36cc4a319ad1b561ee8ccc8d93125466546c789463272146c2b70519073e24a8cea8323063c0e74129832204a20c6c18d19f512be2228cc082db126c0b641ad831e06b216fc495095d08060c9820083fb064c0fe42d185a20b7a170c2d105c1067e0c6819e8717125c1c543ef87ba0fba1f5c3dd07d512b624a84ac8be312642f84169893605a20b7c49b02dd17ce24c85f28bdf12642f745f7893217da1c8c49707210e3e24b838e8713125c1c4438d892e0e320d1c18d0345117e36a845e8c5b1b54316469d8daa1a72308c7090c211b1638486f68d1f1c2434746598e121962352c6f10d4918ae378862a8c331c0430c46bf8e021bfa350c70b0d411a8e38586a28ceb1c2c33a46858e1e1afa1a2c68506891b0e34286e68d831a1437046938d0a1a4a310c6c90c4118ce37286328c1b1c1c30644cd8db2133222fc6c708bd1afe361845e8d431b1422f440d8d82103230cc6bf08190d163508344800f18640034db58b4234ee2df81551a7536ce28a81b3831e06ca253c495094d05ae24d816a9b6310e4254c495095119ee221848f0cf5367e08e81788beb12642fa4d4f8922353a64bc4a1192d33b62878cec99fb066467e4cc5893e33120d5c19503550bce16a82f285ef0b5417b458587c61612071c3e501c5130624e84c0897f127425f44bd893a12f225dc49d09750fee1ef83fa87ef0f7c1fb435185b20d42649c08b19250bd616a82f48737127c1cd41d7832e075a1cec49f07390e6624f8398873f127c1cf43a1893e0e82303c4a10c0d17fe25085fe8c0712843014ae3800a2b8a109c199042505f6251817c82ef128c0bb4179894605e20bdc4a302f5180625086008c0b12843024d33888e367a369c2bb1a65168e2d186d29a33065c68c4cf9832e33e265bc447196d32be2518cae9b5f049c162817f894605fa6d6c4a1016e02ec4bc82c7060215ac1d084730c0d36ae181842a9b5305a422d838a9b4f0d1c1c04d4f87be165c6a74da58b42260c6d1c5c1011d09f6077827c9b43026c1c04d9f893a122c1e884bc9b3b12742ac855f12f20c041e7839908c612f26cdc09b06fd366634b8637026a102418f83c710790a0e17e8cc7063a0a0c3514d978ab215d2261c495098512ae24a84aa9b2b109c19c4d93868e364624583cd06f9363e24d811302d536361e185789b170a6c4b741d183a20b3a6c4c5c50b86139a34cc7010d3125b614d896c8d1b1be409946498d1a192256dc46715b51c3638784990e1a17c257fc49d15fd361e24085bf02a60adc31ec63d08020ffc0a64d619ac220f26c2c5a909421564163860695fb111457e408f89460b240474d3d8b7e126425185f10bde0abc2af8d3d02f932ee25180c91975360e14f895087db0f741f64d81894612342248181097d21fe1df8b6287eb0a9443f42eb87ea19ec175855684fb163413e41db8936076a6bfc40b0b6d35f62d089829af71aa43144d2d890e34b26bcc57b0dfe1c043764d77832a091a6bac493092225dc6b9c2dd12f535c665f89789adf19f430bc0070d92185a0e6c2bd039935b6240815115d3126c574425984060ae412c4afd8b362bf26b5c4ff09cd35a6152895c87f30f7c24883f89acf057c1a584789acb080c123419d894206726b1c5870bd135864bb80b301460efc5934d5f99e225da2cfc59f1abb04842154d538b6e157c6a987028c5f1a3431746a98e1e1aa232dc5c70cb5) (q (ReplayFast.packedGroup 6 0x8f43808395082e199c494811302a231bc0b4470192fa25fc4c08883116a20f41e48a3b0d96154411e89830c16168453f8a7d1812357c24983cb12f22ec438085e0872b220c45a883d12fa25fc1e48a3b0d9e18e40768439047a0e5409a8111022624a4333c2c902f10e562e0897d12fe26044418439116a03b4240883d079228ec3668ccf07da0b6c36585510d5208f40308e251252199c6b0839507ad199e2e084931bd6199c19b4e2594761b2c6778439022605440b480cd0d913866441843f1301351611e883d11060f3c6ce8979067e18fc4948e19026e18d43548551071a35142fa4e19822210240bc8389055e1abc38a85f48c7f044c05d863f026d0be616e848305f20fb2708c0bb051937c669c83ee9b7325d40348db89b7b110c0d2867b01ca161c55d4dad808e0bd26ccc30b19bd351605b82af02f5331e1c48d0b0bdd31be2d48dac8ddb0b140bc46a585fa02ec34b8dfc8d3f36f41f746978d320c7a09cc43d0b0e0fec16d832102720c722f1c473070512d62d5852084ff010403f42538b520b24303423d847a0e8c41e888312fe062c24e84b1097212d42f18977130210fc129897b07be22d424380a31b8a1a7c322864704421afc31c86a504fe25e41e7897500d214946cc427f887e331c16d86790b0e166c63742539106260421f85e312ee08f40c584b90962127441e84830d2e106c45a80a301da1a7c322827f07da0fbc16e858712ea178c4bb823d03160f3c45a883d014602cc4c084b90962094c37646979106260421f85e312ee25fc11e83a3107a22d405180ed1a8a25d403482dd0a4a1a5a6a2c8830316060c45a80ed107a178c4bb80a3016608f425c89811b4a120c21f84b112fe0f3c4bc86711306157c376858707de338635986bb0aa219242f7845d02c91bb64bf898312f2157c5b687930f2e1bb4296852b1b1215b429c85e08ce3170433846ed96de2d9c2c685af12a209bc5a7469f82ca053c0a98d450b8e258a34bc3611b31178e11e818b096a12e4258897f074620f444183d1079a25d44bc8069087a0bf44c08525063e1a5434b869f0d3233bc3548551199e178c3768df11252369445a8ce112f63714099826912a2166c33c837117621782670cda501da12141f7858717621784047854d19c2260a6fbc67906e214ea55ac5a1156937c608980bb0dc1005600a81069b431abc3284d739b1211e26a2c5e70bca11e4283853d0aad34de291852d0a5616c46c48d3698df2aec4a84bb18b76170455a898281630dd405843959bee0b242d483950c0d199e25187930f2e14b42958127059216a4303842b07c6199a55dc269026e102c2da4ab58abe17ba526c26f04bd15061be80891aa908f60c1897f1106062c4c0883d047a25d403483c70a4a00040938541082a12dc64482c5038a097a2a0c183110620f411e897500d2062c246898112fe149409383c7000222d42a089770166028c5ad81c5058a097c2d58cad0a5e140c33c8d7316a915060c5848d110620f411e897500d2260421f897f0a4a0f1c00081831c32260c2d085410dce01fc02e805b0da633744b189790b7e0bf42af831f0bde154434a4541910620f411e897500d2260421f897f0a4a0f1c00088b512f612140768d99199e35641f789510b0e09bc192807f002a04240e18bb6864b00f46a2423d831612344c081831c32260c45a897f093a20f444187930f2e111c11e89770166028c1e08a4f064a37146a78127081a384466f85a50b56139c6c48a4d12f2157c5af8541058a05c436c807500bd29361a6847902e20e6a1b0c48704421a8c1b0440d949e121c4c1897f05f60c041818979067e157c1c48b5f0d5615b41108541029e05921b0c16508b60d82192c97f107a25dc1e088b5014602cc4c1888312f603b45898325000201ec087810904de08141628256864b20f44bb83c10146220c4bd80ed1626018419283330672012c197c52d0a650c9641e83c1014629342d08883087e0bec180840d12f204bc19f855f16960e2413786ab12a2333c6ac423d8316123422384bb030638644bf8981093a20f43c9879705ca08f41da8979068e0c0465f8171017e0314192807b05d20cca192c0ad004a0e041bf83e50baa0dda172c1a50cf60b942ec837d05c60d2c13dc043015908f645a888312f603b4715823d12a209a46ac827b026508f645a897b1c56000403d897f1306389c20488830b42049c0768485087e20f43c9879704de0c945d8832f07de1ae4667862b0dfa16c4291833105ce2ad42d5842b04be097455d8a63057608f255ac1271b122ad408483e502ae10ac23c85a50692139a55acbbb0bb2165427383491b42035a197c07b0b0e16bc712812705ce0cbc55a8bb7085604242d285ab02ae139c6c48de8976304cc5d88aa90c6e04242158ccf003616942d583ed015a32ac6f8432580f622d4441897b01da12144c185a112fe10fc20c832506020c0c4bc855f18de38bc2d783ef0d661aa42a88e1c9c5f2edc7178c8698df2ec46378e2f821215b40ab85409c5725fc4c18e2711061684076843f00c204bc71589511c5b35642c68d389c57049c4c185a10f261e5c1378e23084a38a6162825e9c4f220c2d080ed090a0f7421f87930f2e382c4a8840d1c46018409a8637199e0fb41f782db0b0e3896198852d0a56362410384e719560d241be4e23890a) (ReplayFast.packedGroup 6 0x1e4c3cb897f078604fc4c08525094e1b343678ccf0d3220f419080e51b960fb445a895105b60b746ba80f901fe25dc2f08929023a067c0308071063e009417e815912f203240bb419f80c625f44bd842d08fa1a7c4ba897f1302149441e832101ca0f0c45a84a70d9a333c1f682db1aea0b744bb85e1125204741f785870b761b44377813f029610540cf860b18122b7c1ec8bbd068e1b820cfc5c10bd215340cf85748bc3129c36886ef0d9a088436585510d5233bc1e181510c6e05944bc809b068e0e0c2a6857a864325f44bd869f12ea25fc4c085bb08fa129c36786990d7e149409f83c3085a018c0a2806106420c7c20385b10b0e0fa42c68951173a06f412645bb88fa129c36786bf085a018c131827118de33aa0bac643095104fe4be869f12ea25fc1e1897b08fa10b403184a90d961b343688551199e1bbc45a813f01ca04f41f683ef05ba161c4bb89810a4a35d40c38d3d068e05d44c1860b0b421b842f785750b7615342f041758ad617046a283a11a6e05d420d86069a8b128c21284191a8934f64be897b0d3e25d44bf898108fa0f0c21684a90a4a1b4437786cb0aa225e42bc855f13061aac6c24bbd87860c5c2bc46e180c61e4c3cb8559058a03241d0817f0612056c36c896301fe360a107c20f0b0904fe4be869f12ea25fc1e1897b085a11f425486cf0d32018c3c98797177a018409f807700e2061c4c08525063e0bf43704bbd916a25f434f897512fe0f0c4bd883d130214945de897707b602cc16e80a316b61bfc5aa4bbd80c625f44bd869f12ea25fc0c3811d085a0f0c23e84a90d9e1afc4c08ce10292103c5d885250da21bbc365855109262ef41a38d371306182c2d085b10b0e34f42dd84770be20abc064817e9a7b128c23c85e102e215346cb83a09a6f128c2e0847902e234da5dec06312fa25ec34f897512fe061c08e842d078611f425486cf0d7e26046708149082a149434c86cb0aa20f644bc82fd0d560c6c69e89830c1616846fc8bbc9a8b181c0b984789a7b1b443778579033f0b140cf4bb18826109c0a446e192f2032416286d88c6f0bf405d86e10c6e102c5d8466d816e19b41d04d378ad60e82695c5110a653386139806298df16344a84b1f8d5e1b4253ec929148b04740a5488388120e2a383c3a719811a7e031844b12fa25ec23e842d116a01f44c084ab0d9a333c6ac895104ea1a7c380c12102951a7e031897d12fe2604216847d09561b346678d5912a209d4351807d107a0f240c3811d19aa03941f785870d3e25dc05186c908b6054c1b189630a9a14ec0e6860a8d3f25f4216897f08fa260425586cd199e018c03e8d5912a209d441e8187023a335407283ed05b60fbc2c380ff01f2128c1e486cf0d7e1b2c2a886a908961e4c3cb84930d3e0f2c4bc86ab0dc60cdc296852b11061c0423881590b3e10ac05683831a6e154c3834883892611b41a4836708561784383cd0d0c151c06249847907c6387a371c7930f2e0c142a18dea8d5717046be8bb08d3f018c03e844b0f261e5c1998335060a0c0c29680251b1205646f5466780fa19660908cd48847108c213863f8b3e0cdc31dc5230b6118de19d89831b0a0e3a19dc55f071e0e34204832988b605a217fc2fb060225e42af838e847b0c041eb419f8ab2181a0a7c5390aad018e0a7823d107a25fc03183c7078225d4699897680c725fc0a78883107a22d411e8e19091a26040318441192e37144c185a105fe25d40348525033e04d431d80510d361c1419085b105b6161c33c42ff847a053c4c08441192e260c2d0848d110622d46e281af1c3220f469983cf1b3a25dc0598979067e0bfc2cd895104d20a7c31f8d4512c6056c49442ff814619e459782db05fe0d8431b42ff867e028c2c3867905b60ca41b08b290d5616bc695838880c725fc4bd806312ea386445a888301da20f4034814f1302149417c8977090a12340cf869f026a163431a86370c7625446778221199e1a6c33383ed063e258c16d82fd02a625e40b283cd068e366a0cfc883107a01a411e814f1302386429281110812102c089831f12521a54263855112c634f44c181158c12368a031c8b512f6121444180ed07ba08f40a78981091a38644bf883d1a66111c4bb80b3192e12f40518983079e29142d08d9d12f233841f7819f00c6045417f86e2833f20f445a8977014602cc11e8b1b035a198c32c833b110620f445a80b312f603b411e897701462c442c5858d0b12067c4a88b19034e08e40848b1f01b20802333c26f110622d411e84c7040624a40a887071b1d131621283a0829f053c4bd888312fa10e441e88b512fe0f2451d86cf0d7e1a6431c8491130236e44be897f029e25ec2488883116a20f41e48439047a110c6e2866712ee02cc0518b310d92182c0a881531252258c16184c48ccf25f44bf8981110622d441e83c914761b3c31c86bf029e25ec21c867b1b7a370a1b0c0a306c10e5617480ac829f22d444180ed12fa120421c883d0f261e5c4bf83c914761b343678ccf0d7e1a6431c83ef0b0e0e54233814f08ee1b2405189770bca17a44c08d590c1625441038cab0cce16a429583030ace14821cac883116a20f44be897f079228ec36786390d321afc4c083950ccf25d40348dfa872b220c45a883d12fa25fc1e48a3b090203b421c86cd199e0fbc2c386cb19de)))) (q (q (ReplayFast.packedGroup 6 0x50c20681ab066604341f98b608103353c1fb8b1305da06ac033c22d1669019609f84b900ae0f7c246806308921274032810100ce19e42e985d905c632640564067827e12e44bf8063107a1234224805705ca25d41e380650282000408080fb1302149421d8609130616841ef8181125212743c9879705b60bbc033828d12c6171c0408979068e11e40af80250612031c66e410d969608ac59a4081907a0f1c17e809d0d2a0c6a033c97f130225d429283c7027e123424e87930f2e02dc05d80cd12f233741848307004a14bc6c48c9916b5019609f897f130212e4031848d0892015c17289750a4a10ec41e83c70c12260c2d088b5030224a40a883f70d060b6c2c385b1177a1c0c327869b033d015e031813f116a25ec242848d030224a40a8883d089225fc03284bb00ae0394033897701460594323862b130210c436a82dd12ea0f3c4bc80bb1aad019e09f848d00c6112425d83a3116a12140c08929107a32dc1e6897512f210bc05d809d0d660fbc2c385e50b8e17044b18983051a16844c0405780ca25fc4bd83dd00c622d441e810d12ee02cc0518b1701e603c4073895104ea2604218805712ea0b742928b590dfe2d9a02bc13f091a018c22484bb07460604494883d02561e543c8830d00fa33541e78acf023e25e405d8067161e015c065806f01021bc2086c13f091a018c22484bb07460f7445a8cb7079a25d44bc842f05fa2604292809d0d2a1acc18f8d5900c2254413a8066813b018c09f8181125220f467786a90aa218da033c063027e0604494883d0176126c224849d02920c840888dfc80cb25fc4bd813f091a018c45a81811252054441e8449093a12e43048981086201944bb80b301460f0403380e502821b5416d82dd12ea1034199406780c620f445a8977014602cc4bd8b1301e6254413a80670b3202744ba82f305ba2d5204ec66700c5019e03180b3107a22d44bb80a312f62c4c079895104ea2d841f48b550dee0932032c13f0c12260c4c085a112f610c425c897f00c622d4242848d030224a40a8883d089201942c385d900ce03940a083ef0d661aec66786a90c921bf40b285b10136148c292838112ea0d1c6b8833912f20ed417f40678b0e04fc3048983130216844bd84310972018c45a8485030224a40a8883d013a25446ac8ccf0dfa16c4670852500ce25d204ec5d90b0e04fc4c0897b086212e403188b5090a12340c0892902a220f413a859900ce25f403b82f706fa0b8c1a580ac80cf018c09f844900fa35c40a48bb102220ccc0b482db1c0a1932032c13f0c12260c4c085a112f610c425c897f00c622d434b814100ca25446ac858d199e1bf42d885b50a4a370410b822312ea012c173810d0356037c613406580c625fc34b81430282039409f8609130626042d08431097222d424283dd030224a40a8849b107a04ac3ca8791042a19ec4ba83c70a4a000403380651b622eec187860d0c9a193c11086bf0c3205942db8117013a1c24136460d80c604ac3ca879102d605b408b80b90c1a184433f866304da06b46224bbb890a05441f686d50d660334677816c8cf704fc30489831302168425c8063116a12340c08929107a11243c987971ae20a344b185c7196a10c471182070cf51a5e09f8981097222d441e8c6f12ea0f1c292869712a203cc2c68bba8d2f31bc4ba813f0c12260c4c085a10862018c13a897d00c2018c09f88b504ea060449481511b621a5c2df8af712c51a5e0a685f108121a5c389497d80c604fc224897c98df04fc30489831302168421884b900c622d42468181125220f422487930f2e01f46b8828d12c633044a88d590b1a31bc69c4cc180fa09d465a8bb10492154c2aa8339041614ac27342fb999212aa0cfc31b05f6067a4bec121029118ee04480ac884717343034361884a0ce209fc97d00c604fc66088b5090225fc2228981086e12ac36786bf0d320d842c383f30c7633842118975078614942d88407063e33ae090863f80c2052a211cce100c611141ef807d0846334a31dc063027e33040808afd06c2165c0d58587116a25f44bf8481130210dc25586cf0d7e11141ef8141028618ec305863f094225d429285b10b3e071c371c51b195918fe4bf897d107a18ec1e4863e8cf70c0c655463b80c633040a18141027e040457e83610b2e06ac2c388b512fa12044c0843709561b3c35f8187038e369431d463f80c633040a0813f06c20fcc2c388b512fa25fc2408981086e12ac36786bf0d961aa408080fb092211141ef860b0ba612840c386e30c7d0d864be813f0922018c66080e5116a12044c0843709561b3422286790cf60d8266bc5c10bd10d864bf8977077a0b6c1b0883c999b0c041cc467b80c604fc22284910cf20b6c45a897d12fe12044c0843709561b3c57e89510cf625d41e18525199a089c5de4cc180c604fc248897f088a25f41fb868313020b6c2c38437198225d41e18525177a335a660c0630cb301f4139865898df018c13186588d6b123c35a83f70b0e0b6c67d4bbd8d7e1a6467d4685867e1a125cec47507011c2e023850d05ed1b8617e8cc08d3f11f421683b705ba376a321cddf07dd178617b85090701030e0bf80bd817a030c01245bb8b5e2fca190c06317620524088841d0b3e18620cfc40905fa05a44bc80b70e1504fe34f897512fa25ec23e842d00c6) (q (ReplayFast.packedGroup 6 0xe2a6edc0c90da5334601d8cd09ae7124c6b9419f885e067a6ebc0dd012200926e5c43505bd372629f850b0aad371e3b685250eb9311621b82df188a1b426e2c491092614ca00ec00f003a02b26e1c5090a1a14ea11fc50f047e16726e0c4930aaa179a6decdbd1846078c5a44dbd83ba076459e4db983ba076459a4c1f9682078c60d4b459662078c5e84b39967207740f18c1e96732d140ec8b389b6304241254da58016006c0844da3907622cc05189669b3b06a42cc82469b37202c29287ec9b2f058423c47ff8ffe365c3f783bd0fd1365e1e183b70ff11ffe40487ed075a1ffa6c1c62f0dad35f605180d691bf0f3425d485191be029c05088509aeb2c740ec8b1891bf208405288de9ae3326413d46678cce16da6b0c0710049357e64c897f0159353e3c5875301421c826a2c00f0022343269ec489088212fa0e2c331038a0cca69cc437095534de1c68d25889e12a2688c47f095133ae23f83bd095133860238cd1811202ba664c5c708f1330602483fa98df012402683f698cf12443414c458dde15da09bc43f026d116622c8388977b11042448b178cf22c5c3414b618d0619e406f8b178096041a587c3d9034a0f5a092ccaf024a05fc36c847506120e6a092c427024a0e6c1a7c34f004929f61cf839d084e28f623a817e834b110c0d2498381462d4a4c0c4d90a5d25fe021804707ed25f62928c908a8724a40be817b024a150a4bdcd0d0c0925e602286968c031804688860292ef10e4255497588e60df24b1c15b02f5254620b8427066d24a60ab812302f1190e23e8642916b055c6e44883867e0e3241ec4311c591e5e2e3828e8f2b11cc3014793824a375a3c8c0eb1749137e26f8556833f120c16e819e8e13136c2ce46ff80921bde28781aa8ca7044c3298d8e8de31144255451b8a36146421546c987720be2355c56907391936326821f147919363268c428d2f142c0d5467b8b1a120c6f8466783ee12a232fc43f0d7e18e42db840b026d193610d8c668c8f111c25f463f879212b231ec07d04e60484669410f99a23562085c10f001a042a31bc3bf01461b22308c0ed09291836005807e8bdf161c6e3459f81d609a424a455d808a02b22adc075004914161a380c90741133630b855d0ab61332206c2d908f10d9623e84a8865f10a40bf432982b6196a190c155056e16fc31e430f808a06aa17fc5a10b690bbe03a807b004908ae295852d09cd072e29682e7066106f605d8329071904fe05d816880cf1a4c32f40638a120bd202bc063027e11243c9879700ae019c0d783a305de03ec08082ff12ee325c4c0898312fe072c4ba8ce1061e25e40de8929023a052c038802502b202fc0bb41bd85fe25dc031806705de22d409f80570892260464b898312fe072c4ba883d014602cc670852508761684243810312a203940a88b211652059432286bf024216c40a5822b037a2c62187c5250876168424c833f05fa157c1c486ad0d5e020438a84570bdd072e031827300c6019c17788b500fa0bfc4bb848701ca04fc24480570892072c53e42ff80c6019c17788b5020203ec02b813f035e0e8c24483df089212743c987971a660f344ba883d12fe25e417e8c971302260c21d85250b42157c67082ff125204740a5806100e20c7c0128695069605642a886ab08f10bfe21d82fd092e054405d838f0d5a1ac40408655080a05a2141c0b7055e05f204ec15102d5019e4bd805700c604fc224809d12ee123464b8981130625fc21885a1116a0bbc03389510b1a356466786fd0b623384292828280cf03944bd843100c604fc22484bd0746120c03382751252072c4ba852519d60be20e5c15100c604fc22484bd00fa0f3c0a5883d12f2044405180bb03950bbe09f805700c611246708228850725d403e870080cf018c08e897b090604fc224827500ce052c0ac806100fa20f40bb897501460eec05f842f05ba0a0c4bc42e586660cbc19c419f87d637741b2415f9a4a16c204ec97b07ba015c031813f0892122c69984bd12ea0e8c1e6842f12fe25e424b82fd192e26044c185250b42157c04086ad0e263872040c6bf0d3218642db831f0222098c31f406780c604fc22487930f2e03e407f802500e2019613a814a80af02744ba813f00c620f445a806712ee028c24380b300ca015c57e895107be12340c0892902a2112424e897f010203940a18165169e191435f815f0b0e260421d852516ce16c4371859e82bf19e45b78d0704562cf2040c09d027e018c41e88b500ce25dc05180b300ae019457e8951091a11241fb8b171a0e020204ec13f00c620f445a806712ee028c24380b300ae019437283a315fa25442468181125205442248d4f079e25e405d833f013a03940b2864119de1aa4086c88302d102761fb8b1705da06ac040c22d1679019e02b813f00ca1b941d18063091a22d40c0892902a220f42248cb7079a25d44bf897901760bf404e86fb1bee161c4c0843b0a4a16c420585a102d2260c32885c11b0a1abc1c7406580c6015c57e8951027e123445a81811252054441e8449097218244c0898312fe168403289770166121c05183c1010225d421d852516b6019c07281010286059432286bf0b62043428281aa80cf0fdc5898d0700cd020609f8063107a25fc1e088b50146182425c8afd12a21234224849d1a9e01f404080e50202) (ReplayFast.packedGroup 6 0xfba777c3b113f53b2e13a8eca885f0184072842e9ddb1634241410f821e327a70ac6db1c293bae07f82e48c4f157c47745b78c4e16da774c2b904c13b9e07683ee9dcb0aa402b4ee38a9a396e30585e686ab0d547264de788fa03bc2c68de69bab0eac50745338a1214ca6c7cbe903be304a6c6cea512dd1fde16e87f683670ab40d943f380960fca30cc5870c311c1e1e182de8d87104c1cd464f8d8619aa24dc5251b190c461fb8dd50d05068617e8dcb0d961aa4383414d84d6044c21d849b0b42396c15a814d0df618d46c784570b6e0684188864e8de30a943d9411b81f2046a343c4370d0d1a2e225810112fd1a1e343868b0aa219cc3784ee183ea3a8276fc59b049d36a61608c97082a36a26dfc0f11b7d164e2c9820e8f3f0a9c3cf4edd8ad6243276dc199032e0a2a4f4cebb13d13b66153896a9a5f166c6974ed783e2181a76ac16316613b4e28485070cf13b4602181088d631ac432a816893db0a8402b49e59d4a26da4f0c9e107860eac4f649e193c20ec44f24ecf8e263b3635f85b09be709bc75e46f18de237ca08dc15d023517862f0837e9d9701dc07f81449c2b3854012465f81ca197a114c27104513b2605d8b7892ff0bb4373897f18de013a763c20304de095a370c3a50dc13af62d482c704bd114621b82b50b42044c72d84510d963af40a64ec584d6194a428c48b079a21446e94ec3879a12f2760c44909793afe1a481d50a953af622984aa9d7715ac7504eb985722ff2241c3b909053ade2d48e7f857a39fa35cc2b51d6d120e24182dd0a4a1ae275bc5a10ab610043444dab8b5636aa215c49f06020f8c2d2842a9d6b1b9c0a44eb38b52108e15e842285e731e428482f28d7310ec35c4eb1824209cc0a44eaf8b3216542734ead8b0e153465a4cfb8876120c16e83eb0b5e0c6a313c2270b610aae15586268d4f0f0405286a71d3d1bf622383cf09751ae61f586b9199e1a6c37e8cfa8d131a242da4ce58b9a339414883518a920d42755c5a10519093e220824e9d53111c18083cf0665345616b8d148c33080c754431186221862353c0d30c5e1a9a754c26f04913a9e31480d29d4b09bc69a403384de00ca751c50909fe0cc2750c5a9058e181a70bc26b087e168415a8e169c930c047244e9f878202942a783628807100c3504e9d8b52332a74dc4ff0a5d3a6619f8e4c9d2f16642ca86649d2b08b46164e9389aa13742974e918a3614ba6f8c4311be13a3e090825e9d1b097c12b85a5042534ae0268d2a9d17370c1794e898a0e0d1270bc5b50df633bc2a88e171b1d3a1e0d3824c9d0b012434b44e381be084a26bc4d709c6155a26fc4d309bd3a0e29f81d69d0314946444d0f9a1e2bea73fc56b08450c161828075066d021e08980869cfb02ec1c54e7b97e62e7c0988adc9cf3044c09f4411882211e273bc5070a120fea513c4310876289a73ac305067139ce1d38d109ce30c241d04e6f8b82179a736c5a10cf5067e2a6819e9c9339241cf8e6b818e0092734c43708fe16341db4691882a1a42733c2b71be9399662c81df1915379e21b84ab0d9e1afc31c8aba847b0cdc11e8334876f0edc16e8de70951398e2b5860708e639861ce83a106020f6a672c4a10b9a3394148427d84d209f272fc58d07dd0bae2f4844305d5358e2a68d629cbb105420b8e268cf7044c69d427d8cf6102c13e4c69888e0f3c1c24bef97de12e46344ce3856a156c2008ce29af335e42db470d822616843868e5b99de154472d41db82aa0ac40ed427d890609f266fc5ab060e337a386c26b087e1bec31a85b5046204da2adc5a1056a0b3c0ed868708ba1c32020c447079e0c0419883390082156a72dc2b51be611746c741d1856607447204e5999de15440b6845d1be534d615c8d349b5318246d44b87970607645c34e5785ae0f842154e558a9e15da729c1eb04bd046e10480e38236038a728c11f00bd393e182805e9a3710c468d4e4d87ba120c3504d538eca1d9c01245b98b42354a032c12100c916ce2d983ff0b710be61dc852505f1392e16385a9024209cc12f4e4981823312723c2bf12c519c657f84150ce139162d085bf0abe331a721c447079e12f233dc43f01de19ea6d1c127058a05f2428c41309791b264288da2885f10bc36442f9885e0be21a2c53f0aad0b4e169834487e714341f948df8916237a194c2bb065138ae2208e2a8dff090c37f4e418b7e0acc6f94e3f8b8e33fa2d1c20b0b4538f62af84590be50d3e1cf839d06120d3a684c3df1a1138ee0ad84a30b8e124c23c4d9185aa0b646c84e398882122433c47a78f361e9c2af87a09b7301f46dc4e3788ee179a6cdcd9b101136e616a82d708960cda60fcdb9183d17c615b85f11c6b102c0b54e338336079459c4d5d8b523572718c7cf05ba1f5a717c7fd0fe60b744034e2d811a075a09bc26b026d38ae24483f69c4f0ae412f43f387e60bda574c449192d1146228845d15d1185602385090c29339e30585e4831f063c6734e2588d611a4712828e94ff37ac53f4e2583d60a4a26cc4d90aad388e2ec824c8b1f348c6fe457d8afa163a53fce0514fd387602a8dfa9c3301540d94e05894212743054dfd80b237ee28b81b29bf302240654df782a212040b24365885a0d926f5c49d0946061a67bc6c10cd500c60188cf6897f112425f4ddf805a32526eec2fd0756))) (q (ReplayFast.packedGroup 6 0x78637f850f0dee0c3c013804d007e0b4479c81bb036e07847998c0b1cf62f5c28a805500de18741568e1883c307845cc8bdf17c62f745e983171e3e04c402a861f8d26188c03742d196222cac5928ac7037606dc27a8b2916362c8418b851500aa04c4037861f0c461a3c36082d10a9e149a58ecf2d163a077c5954f3b9786077c5e64be583ca07645f2486790ce304279ccadd03c22b62433c8670372077456c486790ce3042432c865014e20ba608c1dd03c62f0a433c06103ba219c5f386ff036e2e640a2881b1821219e0ee88671e6f06dc5ee486783ba06ec5f185af10cd33de67b8528903704c440d4871855a063a40dc81b014a029c40a481b903602844384f3583ba2fa2433c867014202944844f3398160c5c6004f3183ba2f9a797c1dd17c530460ee8bdc8b7730442dd8c0a9e5b079c0ee8be490cf219c05388309e570a9c4ca4c29863e30a2781c0bd0db11c661398c528cab04847814651856a38d21c7c6550e32194435780bb0abe0e3a6a3c2b51c6a351a794c26b03a133060268cc09e4f062c0c3811d1c0536866678da0840f170c1034f258902028478d4ee781da0fb2703c2b51ad91e561438e06898b121477341398f2a131209ac48501da0592099c3af1bd904be09c80e5026604d42d7812e9e47124423c4f21823a0afc7014f1d80ee052278dc4c909590436086864098cf161c633455b822609ac2ad4cb1884a0cca629c11d19612e4e0cc8256971713bc78e4b8982b61734161829088b70cfc22d838a95a72b4c5c64ad597262e2c18b8ad48beb16842fa4ad395a60c5c5c44aeb98a60c5c5754c33862e30ca6f8c2cb0192181c23984770742109c0bf468d84ce16842c68df089571a342554ef98b1a09a46f840b599f214fc05a81d69d9f039412742958332065c14a4ec387c6084a1afc35f0ade0c6a6aec4a11ab93a562d08ecf1ccd2e9e5d382311d2930961178c24843f087c5e3485b876a3bda170c02b09da0c5c1f482e11df214a2415c82b10b53a9e08f8e4e90a7122c761484d80fa0ce2415c82b0536214c752884c9bd337a42734e77879a3bf2658c181089232c4790484d9cee2132658ccb102f139de152882a9bc310dc6f08e409c373434665432f865e181a373c6e7062136b60938d83831605e2679c29b13d906466798190974739dc1fd868306f2110c6d64b9b9b062e6c1138ba29b0708941188bf4831b07940c6458f8b1e068a59cc3a107a92cce59c81e703be2cca670c57f0b06092a07bc0db01ed334627d8233006a068a63acce119a20cca5fdcc7517f612e463b4d01859615ac0648a7c985310f46804baf81763bdc753410d8d5233bc0a8810c9757036c07a423d847a0f6a10dc21b17560874614421b845a086c5d7430386060cda6bdc34d0741355e2af86b09a1705446f184ac8ccf10dc33345eb88ba13266c180d2894f0ab42f58e19099208020fbc4370a4a129c0fb85b09963052c0a3805b007a375a632c4ef031e30b6168868f0cc50c7e2008409063d309e0ad85cd196104be21e8409025e0c7a4bfc44312fd151e2a381d6978f2f1c613822318c92f1e10b821b18592e5e5388a7308f1183e16f860f1c810b7e21b82de8d631aa42a8838e8b6b10fc13585b48bef2f3c5cb83e9178d11fe2e0848d0c12179222ec47f077e12b21fec6e90de61aa433984ad05be113c1fe838888b735ec6ab440b81ba041a203c07d18d10e3e1c7838d080e386a1c8c3b31dee1b2c78d86b082df05bc0b684090816116c22e83911a1617da315c0bb02a205a4328862b1aad3c8608e818102f93c7e01484eb06ba3c7618b82d097673c144ff83c714392e9e5d9822f174d3c5e089859e9ce3031c7384ef78d5233bc77b4d378ca234dc35783fd071d1ac625682df089e1ac277dc2b51cfb0ecc229cdcd0d96114a727c0751c9d19c6304867081c705740714da1885a3bea107c5a5041d289e21b8a26810310ec04046b588761ad26afc3b50af119b6068866c95770f7c6af4605887e2aea262c4c50c09152e1a4854a8be305542a88cef0b7e17c2229c0bb07663c5c16f8453089e0ff40b68da11cf91ac620086b09e37114c25646b181761ac41c641bd81760ecc78b84ad055e1b2c3038cef0d5215640de425b856a096a78cc3c51b953c5e1d984ad1b9a1b2a71accef0aa217cc2fa845d1c691be637c81349e2b1bfc74285e89c7b17d42038e3c9ddf32fc0fa8ef29ce30d1c7384dd59dde37545004eef87863bba6e6c6a919de02ec0b7816d0812373272fc4371cbd3bd613a8ef49e27112c4a881489e2309ac32f4e219c42165427385991c4110361f0840c83b7044c13581da9e1f0f2416f4f059e0a21541e48a009e1b14942ba4f0b87060b8c1a383d89e130484139825c9e0f01c47584f05878a0f0c42f4f0384e6389a780c3e30b39038e10680e29dff2bf442d4efd868e0e72651c44b1945397e23e8e5e9df711f41f54ef580fa3352694c49f1a510bc617883f69b7702ec19d465f886e149438383c30d9e197c6dd4e6b818239aa0decef503793be634786dc837b0ecc0de4ef781763bda579c06915e53bde0de8ef588120e3a779c34707963332778c2c10c0134963288cef0d5e1b2c692838a821b0cfc05d810c9a6f194467786af0d9634da6fbc2e706f937561e18dd485f7120417d8df687df1704750415f82be) (q (ReplayFast.packedGroup 6 0x60c22d815903620c340b688c105c222c440e85a1091a015c14b88b30b8e376c36988bb016e157c1da86b10df61ba42da8d630aed0b860c1832900ae3ca445941cb91663a94458415985c2081c186816d088e116c0d8848d093a060c09382c506520fcc02b826b0536362c137878f0f1a097c20d84250b5613340e58cab1b12139c1a4847906fa0e040ac8394899b20ec05989670d920f045a543f3861a05b40c1832909720f4402b826b04de1332170c05705360b8415a82a508b61684246895d129e24946ed86d31072255c05b855f076a1ac437d86e90b6a3ab42bb42e188b60a6c13585a1087e0a944a785c705c203941f9824f0b0e1a22170c29b054a253c15c826b087e0b8449286d302b613c60f6829088b706c4434805707eb33cc4408ea507e90c6e23c83691c2506c618d8057036235240d8831b085f3a94679897083630c6c0d8842f1d4a116a266c0b305361b245a7442f863635a402b41b18f420c6c02b84f1056a11240b7829b054a06c4217894f12ae0ae446f80b313062552217c449091a12ec57e8ea512d225ac46f83cf0166259c364896505ba3a2c5ac41b180ae13c43d0831b054a0a6c0b785a1056a133475289690f1e1e340d88659060203e43a482078b2a081a0d8cafd1d4a25ac24284310f1a1e3c1398121089212344b283c70a4a10bc0d88eb10002039407f80f91776057c16d82dd0b0e259c10383470bc20df431d8cab069e147c66e41b1838631cc62381eb03e206e462a8b8d036230d2217c44909720f340a3814b085e259a266c05709e21e8418d82a5053605bc13982b502421124246894f12ae1e243c582b90caa095c21285a50b560834266874912a60f1c3a684b90296070c5fc474d856a31cc6568e9b19691d26224865900fa0f3c1998c69009608ac2b28e48899b1124291852502da254c25c884c8637015c27887a1056a09cc461831b11660ae475288b104ce31ac5f788c11a8e15c4671431b8b421d243a68057089212342f882971b6a0a3437d86950d661ba44588409016e02e405d8afd117622f441a88c1063605b445b84b90cb201f465f83011dd50c6e08c8117081210041e3852506363a5418f8579005e13e42c484cc906b12ec46f83a3079e22e446088b719f62bea3d3c29711651e863d0874f0e961c6445147a18bda015c3d082730536249c69a8d4a8f4309cc0908181058a05b431e8da31726097c0648c530b5613843d18e930f421e9c2b688178a4a303238cc2c50e3113c602b881d054a20e475284f0829b24c4460898b02a205322fac5a104d6343c2fa46c588ea0df2338c1271be505be1da816e8c571544354855f076a38f20b6c16d0c7a19c2278ccf31075116e679896e880702ec315840908b505be15a816e871f3914201871082db22dc0b68cf312c905b60b6898d130a015c45b84f104ce3a944a9416d8d8a263c4c58057116e19c4224848b097a20fc1d183cd130e0a6c4b2864b1256054415a80bb071e05b2362cae90ce11a4e2af86b10df505be2af838f017605ba338c693110a015c338892b0d8a263c2ad898c8d8b1a4c44286711256015c4c681db1b522592338c67100ae1a4c442898f131a09ac0e884c712c913c61a9883f0166028c2784693888e34cc34986c5110e21a42468c971c86223c44480b3102e157c0518b2d03ea2c1c05d8da310f91b163498d33088e123472186c48deb348c0c746c5992e02cc02b86c51172264c4ca829b0ab6259c263892c8d8b015c36288c3118a09ac0e8855b1166131c45146c580ae1b14422884705361b1e41d8ea5098e20e438688348d8b015c05186c509e32c8466181c10d4a13c459446c584d609944cc89a912be157c7528b2d12e207cc1598b228d4b330c0e081bf16522c6c563818f1a46377a349c8c1088e015c4d2888d0d26267421f8c97134e0a6c4b784c71262385c0a882b50b0e3b3c762469380ae22344d28d33132209f44ae829b1b1919de089862a821b05440868d2c8ca7028c583462398de1bda2c8c43d00d21a9226fc5c30cee137a2bec02f171505a60b486cb080212a227ac01f0046058420644f381de397a176c4430cf21a0c17686c687e703ac076895885c3054432942d186e602ca0f0c4450cf103de0ef82d117863cdc1f98bdf01ee0c341688bc30a9a06e456c8bd3005e015417081e10dfe08ec10a869285c30b445e181bb17c62f4c28a83f317be06e456c802f01ee13d41868be7044e0b842d785290dba1a3c4e8854f171500de01b8d1287e70b445e183f303722b621f9c4f317ba0b445e1804d0a2206ac10a80f7061a0fcc5f386ff04762e645ed802b0262036c5e980550af913ce16881b717850fce5e9805507e5129e06d84a687e713cc1688bc301ee0c340dd8be30b5e1454187ccf71b6503de1688bc3061e2b640dd81b717c62f4c5ee84eb0a2a188c5ef8511009a0bdc0d583e7042a03dc5f385af0b22386415686f481ef0854026851105ee0f9c1f9823b17322f6c015813101b603dc25386308c470b445e181bb17c62f4c28a830f15b201540db8bdd005e0c5c311821505c22f9c37f823b0d272e645ed813101b615f603784a70c390b8610a831709d616bc170852917321b7411c86c50afa2f6a311c54d05a22f0c18781b703762f8c56c831717ba07845f382270b5e270a187c2d103722f0a168c54d17c9) (ReplayFast.packedGroup 6 0x1de438287468d7b1af43bf4733893a0b641f0848d19911c16153814c8bfb17f45e046c78eae028c3df46bd821203b45e04453856a114a308cf271c8d180e15287748bf7098c2c38af6867735b408982cd0c210b062ac8eb282d3023c3e386d50e661dc440783b5067605a43fd8403098e1e120b4c33b0daa023c3e3816905821ccc3a28011003e006469987f100fe01a4258878501961af2258c2d907c238ea19dc08f0f8e05a416c83e1030638ec0b48183011e1f1c160833b088e17ec25887488bf70b5416b83318666070c198433b8ee21ccc3fd80a30022007c05786d502d2203c1da874500321fc403f83d50bf50b0604787c705821e1419d80b71c8e05a40c5433b85821e14399880b0daa023c3e382d907c238ec3b88d5b0ff50b0639981690e8a202c36a83b30176044c3b881511bc628ea0b4c08f0f8e1b5436382c10f0a202c3b884810e660ecc05d8d0b0e660ecc05d877102d215642408401081212a469286cb1d661aa4409833b101d05a62408151076602ec69b8ef702d10b0636a808f0f8e1c1440785590abe204c2e682c10c12180a382c6c70f0a112436a8019003e032c27083e105ae13743828d5d0ad91c163b8873301760b5440783b50806216c5c887fb0c520f4406a87f11d26018456a46c7811e1f1c36381b510151b1e04787c70daa1ccc1d986d30ee202dc79287a28d7b02ec568469f88960b5416b807d066519ce2df8ab48bfb12e45dc45fb80d22b2a2fac443025b124416a8011004604b41fb44f581422cba226c60b07290d961d983b10e61023e1b2808f09ea1b54226829b0ed21db438f85f50e6e09ac0ed81d10e8e04543b945f5876a09dc41f8773056618ac2af86e90af216b62918db889e7203441a8f2a889b0d9404784f50daa113414d87670eda110c1d8860f0ee60b5400883e100460b5c24883f70cf2166c6ae8106889b0d9427a808f08fa0a6c38f8de10ee617042d486d50eda0ec423e84ad0d9a333c0de8747024e1b1c225873709e637cc3a943658ec613d2096c87d0cf1023e27a87630daa13d4096884d09220b541b2844515fa19e42c3808f086e0ec422685ad0a4a210430787f28b5b16cc2d882670b4221043db444d8e0a19cc0e783b7852e1d4a047c12d06ca2bf427a808f052e1eca1b2c4f5011e04b43a6884d0f121244135865f108504b604785f50ffe0f4c27a8763144e3a4c36a849705aa11343f78809100a1fe417e83dd06ca11f434f82dd076e39a436586cf18f216b42d787b50d321af4636831d025a09d43a1444d811e17d427a87630fa617046c288870ffe0f4c5138e930daa0b543cc852518f2321c2fe85fb18e60ac43f486e1089a1df2370cceb163e1b823f4c7f710051e663ff87ed0fd61fa41b286d10dde1e62226c6c71c961132443c7ff07a63a4c6448d9b0a4a1fac3f483650da21bbc44387999caa1e62443cc8909c213542b7855719151f4e3ff83d30daa0b5427084dd0ada182c6468c7d0abe38ba2fac08f09260b5400882d9003e0f643e9435f81762e320d0c3b106ca1b3c34c86cd0d4611f421a82fd067e0b741af81a0811f17d424e8277091a1704304808e910b0b5400880231c5638e443ec59b020d17d627a85f5109b0a6c3b645f589ea17d43b1c29b0ee117d627a84e109ba15b474986d50ec6390438a86ef0e26157c2d084970bea210c17e83ad0a4a1e846488c8715861c6c25984b9010117d615985f51085211e6068b790abe211605d873490870a6c3ae484187c20b5c2228d5c89eb13d4395483b9c561bfc71c479b84c63af227ac83b0f3612342e08609107609dc250808f811e13d241fc4a1091a17043048d8109e91e6e41d879b1c961cfa3cdc7e50fb210dc36a87e1076a1d6c24084a90d9633bc41d829f0f361ebc338877890771b543f083b50fca1f9c2df855f1c121c5c339883b05be1f6241dc6d50fca1f843f3855f0b7e382438a86ef0f421f2c38884e109ba15b424b8011003e1d6c0a988350f9e02bc19f80a3090e294c350483585aa004416c801f09160f443e9c0ad06fd1e862928d5e8f37055473c478d9c662cca0bacbc7184a089c5e3409d82ea02723c5c29f0f5d194e05d86528f130a6c39b476385361dca2f9c5bf0abe17ca3a6c29b0ed11d262e3840c8dab1b543b1440d8946056c20646d58fa60a9c3cd46c997ca3cea363c4a3024e395a358c4671c6d1a6e15889f88d27124433c45b9891612ea2c8c1130b21133624684ba88b716a4305443d99a6112c6ca442f9e5e2ca21f9c153087a0b7405180ed0da90e562af8c1485c3124c69441b18c1232da0acc6091cdd05360a6815882db0ce419a82e91a29056670788c502b23a94679897282b3383c4628d4100ad053602b814d11860a94217895e829b116c1f9814c810f161c0758086829b015c1ca82e102b2168422d81b1053605340c184cd00a205b222cc2fd075a157c22c8e08899b060c363439585c205642d0845b07e60e5441f8057053620ec6ed86d3108202dc4218afb075a1a4a1f9c26b00ad0e5602b82e102b2168422d83f306520e540288d6887e70a6c2d089651b1601460348525078e2bec38187050d3601446144395854a254a170c15908b610fc45b82e1103a015c13588c10a4a0f1c0e885b91166376c45d42e19146116c2d0867b11663a94458870d00ad05660d8830d02da))))) (q (q (q (ReplayFast.packedGroup 6 0xd655180350bb22a9201ac5eb153e2a8c0188a97035a090452f8035031a1974319814d152e2a8c1208237152a11bc238829314be036c0fc821501ea33cc13a888083f304ac0c58a6a835b2a7c27b83e307be1674280850d153200e454e8031152e32540df8657146e21c4548405980622a5c1ef82150466297c139810a80632a4411180310cae0ab42fe8d05035a145c02c8aa103f2296a2fcc3df07ca00f42fc45fb86e217a2018c5fb07be00c22fec2630836107412f403189fa13dc54c8a9f0c2a29240f180308bf7068c013802d006a28dc52f8a6b07be0f942fcc141021117be2f58a8b03be2a0a2f5c1e503b22a7a2d6c3df07ca3b42208c40f0821158632785608b4b129c30e459f86ba2aba1adc35b1561164e225807d07090e5e24f8419072e11e227cc0e9030d087e50083bb10bd05d610f817489e73c2c1ed4129974e08941118227175102160d68085025113862d28d168953037c084447b862e2be2229c5cd1de111361618c26886700bc632442d885a11ea206c0711ca10d462198ee6831b08b40c6403789f200da129c5cf04a5025e04b8350880736440474395892638821b2c43b15e50bae24882ea86bf118c672432f876a36ea0afc43102bd0bc61e08e54858310d438342538b4a164a107c5ab1dd10276240809c839b0efc2f541bd8b9e083a0cec13100dd05a624782f08127065c005801f0126150a09cc1271d1904de2b58df081e30b2c2b580c9027237c42fc832e813f121404f80f102c903a624684c1099a11240c1408f881a171c04786d506be0d9407488090eda120439885a9037903a6206836506be023c36a80e90fb21cac160839081d310341b2835f011e059c0ce81690032007c06586d504a602ec1da8b7707ae0f641a9830d01760b545ba83b51d6615641c88ef716e21da40e686290c6a1ba43a080d50af2044c09b80e918c9094e0b4840d011e1cbc38f84a90e36044c2cf825286cb0d7c0ce808f02ce1b54270801f09ba00642b684030c16032c1b28b7f072a21121b2c80910221cc41b2845288071f8427084dd0ada0d7c0ce86d5089a1f9a1afc19d09c21374246835f0ada100c3f0808f02ce1b5400f80190fce157c065872b01762df2201c08f0daa100c3b6877302de1c7a201c40d011e059c36a801f0032100c40882b501961cc405d82b916e5100e04784e109ba15b4252840d02ce05a436a8011003e00640658403088e20d425e80af074616b439a865309e516b62af82b505722fea201ce93108e14943f9816f0e590d7e0ce8da9081907fe20a8cca833b103404781ff0b5a0d7c0ce81670c121da40c281cd839a1bc21afc35f03fe20243b687050b590d7e27084dd0ada16b40ff840d011e05a436a85ef0abe20343b9835f074612e42fd8cb70ffa100c39a45fb811e059c0b486d5003e006474987f30a4a032c39a80bb17290d7e36a8169011e10340ff85ad09c213742b685ef0abe059c2fd8e930fe60eb4292808f02ce1b5400f801901960d7c39a45ef82ce17f440687730c0612e42f785fb0fe5180e0b38603196e17ec3fe87350746100a301ce9312fa1fca2fec2b502de17f415c8c768bfb059c30584b90bde17ec39645ad83fe1034047816702d21b5427084dd0fc21f646bf87e70ada157c2d684b90bde1f2c2fdc69f030517be18683ad0a4a3a4c64345ad8fc216b43e58e9312f916b63ad8011003e32dc3e780af0e56028c5b644a9881a16a432a41ff894a023c0b38186825b0284069408f8952023c2d6873b0eae07fc3e188850f8203b4008802302121b5409681150f92138426e87c50ada157c5d085fd076a1c8a2d6c1ff098a04b40ad87328aeb3a943a944a9825a12a40da81ff098b1f643cf8768895304b40ff808f0f8611240c08c970daa023c3e487c50abe138426e856d02d211243dd818105aa131425487571c5608a43e087a9090a03cc34644c5823a060437644a98f8a12a43de8e93102d12c6356871308b112a6699872319261b1c59643fb820e0fea23dc0ed0c8507fe09681ff081b023c3dd8757054e1e3a0ffc1ff074f12443a442539d4a1c820ffc74904a605a421b86d5096207fc40387fd1ce61b3466787731ab20ca43db41ff896205a436a85a108f60044011801f003210341d38d5306521d4c13381fe874f10341d382a70f390e9e0e786cd199e356425481cf0d9a333c6ac83a70da60ca405b8d4f1e361c82206c4370f9e1d6c3eb8e730d9a333c6ac83290f5d094e2e6840d02d20b641f08e3b0922094c3b087f5039e1b346678d5909530ca43d842538da61b540b484371ce61b2c35483a70b9a02dc441855904a504b63a181690f0604b425484c50ef63a4c2928185181d13162548739025a1b543c184e1011e1ddc008802309ba06743c3856d0abe1d1c2fa86bc895304b436a87430f021e0c1d88169011e1ddc262819d0f0e157c2d084370e8e120425486cf0da21afc37785b10bde15d2096c12d0e8d131629285ad0ef504b636a87430f021e0c1d88169086e120425486cd199e023c3bb8603025a1ce400880230a4a1dec2fa877f0212356426286190ee904b639c86d50e861e043c183b102d210dc24084a90d9e1b34667808f0eee17ec248812d0bea1dec32f82631cb917ee01180110e721dfc0848d59098a33d42fd87748c071d0c305808f0eee1de40e686028e87) (q (ReplayFast.packedGroup 6 0x2722042c1c500a202144a087d70faa1c62042c051010a286c0e281db13ae3a941974231879a0a340fa82311ba50af61a38ef30aca15a421584e7195637da146ccdd0463109432a41db9056054422485a1093234ec73385f10b7e384414681110802101438b86fb0d2a19043748a0b016e076c3118487078234b422f80e504620cf44db8cb904e227f40a4852500c20c7a0edc0b7079a3bf465f855913fa14941e38578838b285406b8085143610dc67586d70c5e0ef43058051038a047441581db13ae056c15f817f0507015c05b812c83b7285421b8ceb0d9615441a983bd0902054c6fa830f0b7e0abc5058e090192156431241c5942a035c1a9882b030e33c2042ce4b00a301443828084818b032451e8cb8810b014404280bf854e2672042c0510c6a0144042809d854e267a042c051013a02fc1a980c51056062c05181c5010a182a0e2c18b027f02cc598408589861b5c317882b194e02dc1de8d7d00a609ac22b82af054e1b44377827706a616a475985590aee398c1eb81ef17aa02145f040c580a2027405f882b0316131c4a3855b0cee28bc75b8a2a813b014404e829b1129027602880bf013a049c415818b018a028c135829b13de13241418d3e818b0a6c4f8409d80a202fc41583c1018a28b44f8894905620272062c0c513de076c4a340c5853604fa05fc0bf00a2035c51688a1018a28bc15c855b194a251a062c0bf00a2035c31182a5057a272205fc0d700a20a6c4f74051942e286444c868d0ca635fc2468a1b0b4220ac356805113fa111c05f862301460f040628a0b1c860c041e781830da60ca463a810b136e090458940c5942e121c44c833f0cee250436980b70d4e053205fc44714321f5c3ea838714160f341a38d33197e0c040c180bf018a0ca471d810b136e0f94120802514c20ba40e24387905635fc50d848d093a285c44c8387076a157c33989fd088e34cc1e88183024e0ca40ad810b136e09045dc8a631b56336a356c26913c9194e3468899142a062c2638ea50ca51a3667989d6861f16fc24c830e8ce70f1c25886990cdb10fc0348d308cbf047c0a5465d9cc20f5a32bc47308ea0a3a327c46308e61792145c1210515035e06b85450c9d115e21b84568c9f23c414c88bc87ff17c43658f0f08020ffc69d4633925202f40be4583890218fa2a2ccf301af188c2a280d711c623c409087650ece0a2c46882a31179035e319854501ae193c3118ddb011e056c15c84a50b8e0a541398e4b0caa095c305841b0b56160c1068e3b195613b41a48d5100ee139c6768501038d193e2db89408c87171c27845b7854e24ba197c057055226da06bc5450c463a94725827301ae20aa145c5c70572080c107828b03aa0e52118c22504620bfa06bc6570c86073c36886ef0dae18bc36786bf0d961aa467784370b6e272c4ac83c9065e028409689c705f6035c05b834701ca018465f8bb11382149433645b78b4216dc29182a9133a0cbc29289970c9e262232bc9cd0552267a327c3cb0b25190e4d082a9139d1516252854511c624646a6887511e222ac228891b10563acc2ac83911db915162a286339db2275a09fc9d7039e1b2c67789371c0e044c0a889f31056170409f89e88a8b12946a68ea50c650af675982bd0cc2151476d85c70b9615ac04783948c6712940c286430216194c26186cb19de18cc75982a5126a044c0a8856b105604fc4e346338ca6129430586330c9e28c2329c9b712823c5c50c46339c0e18cc5d2464f92963c5c4e74643913218d6153888a8c6703ac49a4625947a398222bc6251e1d115622b84548c4728143198623120518ce4f3829b1205188e1528ea51389187630e81e503ce2cda30ecb6503c630ea22ac455198d186621d85251d990e3e15b85f2861f19cc19f838e84830c3c120886c895710e425544138826105429042938b8e0a4a1ccc2d705b20e6404742098412186a301c5470bcd082e2e3820b0b2a33842c245fd892e3a622fdc3df1e45150e05e85428bd711142488db70c4619e200dc01b001a02b201ec141007a041a2e5c5670b4e108a0ffc1ff15fd02760898439013913261e484c9193517262b78b288b4b056c148422f8dd215da113c5a5045e089c5e245a597ea088c5e7459f84161612293c149028a04740c3450d8a1a0a9414b88e88a1b235c14d89ae89ef09d478e44ed824e0b1406144d99c721c3c12744bf83720dc468181bb067110ce26784d887c31234721437f89260dfa1adc5c90b9619944bd43598252138c0ba401580120052187c0f301d62262156c00b1c01090607788f0846f060425f4233823a06040bc41f987ca3b0a0cec19d0b3e2ada0d9c26f0499068e0cb83e307c2068a0d6c19707c60f8429f850b09cd068e29f8d6a833b0d641ad418d847603d623784610bd1016620d841d04b900d60b1813110d100b601a8a37005a2a0c02c86ff14be00ac0db81bb15222a5c54e80550a2a03d454c8317033a06cc30e40f580aa00b454186ff14be00ac1ef8d031b6e0c3410a823b033a169454a4059806a00b4541846f07be1064230840f154606dc0dd8a91152e2a7427685af00b234ac68185fb0671016654e8515146e015454c8317061d00d601681b9150500c628a8526805b00c454b8a9103822a7407a8a37006a13ec01680590dea068a07ac031037e2a5a06dc3170865) (ReplayFast.packedGroup 6 0xcec479427f84fe37fa02ec05d19b91c1e2b485208e0b06d44ed47018f9a03543af46f5909e035441046f190aa0354412429b82aa0a6a362c6c510311bb64338b2a8dc3112438046c5909609a443046a58892291234dc8ad11ce39b443b44d189a22602332c861105616344254651876a23ba2a1c9290a8509f649088d5120e21dc13e89168c870ed46ab462b858a2932313c05111e118361de88568bff044c21c8de48bfb0dd4059451f8a3e0ce22dbca2101aa248216cc051122d02c600d8160807700ec05680b1055a069216bc2d705b216da058c0130c19022604480b08bc710740a445d1803a32ac05940098012004c05645cf811a15722e5c82f01aa217a2dec4670d8901b602a806c8b4711942f14241848222422bcc0d510ed15862338b9c8a2f04740bf4495943a035448e417b831605ea243c1870d91117e20a8cb0815f004405744598f2605fa054c08301511156022804d070510fe20d846f0bfd01b6014806c885b145c2b08e1c862b065c66c8546855704c45d540a980520334054403989fa00e402a8315185a37ea054cdfd055602a21facd2b19fe36da1c7c0a5120d0cee31388f6863f20cc052890a856f0c7c15b869b14450c7e4a1894d056624e215bc2b5056e276a153cb11164a0fa459742a59c720dc40d7409381263a0a14dc5bf0bfa1c441c7425b8a7a33320c8c9b305ba26c20b5ca0105ba2822053c0d50142029c42b4163878e1162040c5a10abe020417e84548103168424c852509620bf404040d58b461c1406a812b04d610fc0c881670226061414d82a5054e15e4703833b1bca125402880e502c6124412d85c1063e05ac6978ba30d4a2c8459784fb19850c7e4a788391d6602ec2b5895684b72584752897283230a9c12d819105363a94493425b832219c412d870501aa04ac200847708ce182c0b585e484b71c1406a812b1a9a32a20e7c5ab04bd06460c882a50b9d06460c882a5054e24920c8c0d502561b82091c12302ae360a0b5c0d50223161c2cd842d00a1035606a8e4b07e9035614d80d50e0a061c2bc845f02a2073c3658cef090e0ad40b5811104b616f42d18e590ca21c14305831f054e2f640f5851703222fa2243c5cb090d117e2e585790b46120406a845f1bc2199222fc5cb01aa117a0fecd6f03f9173e14d82a7129d172e06a83f50e0a0ae4139865508b6061c5fe82cd17ed0c7e3828bfd0b9e1e6c30542ff84e6061c69340e3863e172c2498cab196a3a5c2e88eae81ab0fd42d180e30af212046f0862b01aa0bfc391830e85ff035431581cf0d9e1afc2d184811bc210dc2d185a1023a0b1413982571092097c09c8267107a105406f82ff18ce20aa06ac62b0b4612046f082a701aa1e3c18740d5854a18ac0e786d70c5e168c2408de1023a0b14139825704be04e420a80df195e196475880b7135a01841e280d48c573c8415f815b0c850c3e08e82c5149a10541468271172608141874579854e18aa187c30f0af118ae37687051d4a25b2102c0f9040a22d2071c2a701c515e67838f02861f09c4162811d01fe03e422b8579017a3c0c21281411ca1038e1fa830f1c96038c14d897281c70b140e786cd199e168c0ad84291e42392c047865b0f4a25840718d590c562682071c2c504e62e4c32a84150852023c0ad811d01c6052403b84ec889b03fc743430f87ea392c1fa830f0e0a1132187c429011e047479086ed02361bc42e6830f05291bc638289a28ddb1c14152895a891f02cc2478aba87eb0a9c1fa46e18e0a3532319c3ad08b3149422c419f8b0e067a177c22b07a20bbc0b64579823a0b14319440388820b5404784030d26176446f44598abe15e437486a90aa21162356c3cf09ce159435646d589722d42363ce4f1e051a963528b20821b0ea4086435f88ea0d7a1a7c399069d17462e88ebe8d7b133c38444a78432129a2e7cd3f0b4507fe30481fe8b3f173c2cf4351890a0d420e7c1cf0b4504be21d812e8d6f3b6c70a4365878e0d92356c3991c910d7e236835e886b10d437044df89be14ea077c0ef1df116461d785908d4f345419c468d8b563662342c121194119de165835a82d31e4c14a4105820a05a2339c5a9026d180607d80e28287040409082c50c66047407d81431d190e9619f83a486b70d6c3004665854e249a1d2c3a51bd9194e1e38af4852b056c15f8295018518d666c8de88c5703ec08080bc8c4b013419a45b78736023a24bc4970d09168e2d182a5054e257a2d1c29b054e3a944b844f788e205fa264c51f19b5121e153897288bf0a6c49d4457823a38a2226c29b13ed08be1da855f0c5608ba215c3cd1ba510a60648f20880b02f47904401858a36b21c3c15b057e360a197c4930b8237042f385e50aa63a5c70d431f8b2a168a187c44d082a0a3607f84f681af02dc2ac80d683b7142419a41cd85960714494808f0a8507161658137019210a40be40d781ae1ada09fc5c10c0d035e16184291c0502fe2b5808f0cc902764f089f513c2278c4f083ad13d502161d78a0a80a3014405f8a1680a3014404e8a1880a30144382808480a3021406b80511056028c09f81cd016e071436985b6838b0a6c76c413f890e251c14d89ef1bb61b4c51580b7067e1a9c4cd405181ae20ac0518167030e0d4c0288e4b0c1604fa06bc08500a2035c311880110060a6c4f7828b054a))) (q (ReplayFast.packedGroup 6 0x2ffc25c8c8085af0b5c0fa839889e313c4262848d0e9214c43ad87570a830a6402b453189e21314246874901aa33cc3dd44f189360044011801f003203ac3b98d5308fa03ac3b884370eb6327c6f086cf0eae1afc0e283290ea5126e2e08ebb011d114639f80d50e6d0ece38f80d50e550e961ba85b886471e3402b42f3869202ac1be41cb85721982097c12f1e3107162d08d1e829b0ae40e7853080e715a421540578a8a230c0a688bf00e6071402b81870b0613c423e86731bb623146f088b2838b072c46281c505e601ca0e5c1c5029a22fc40e83231146015c22888690c7a09cc45b8bf7078a099c30781ca8647053445f881d098e015c459860f079223020e2c057029a0e9445c80730c160c8c0e288a28647053445f881d077e10dc68886cb19de0ecc45983231c9621a21d9c5a91cfe01ca1d2c81d029a22fc1d288b71e321b4437788c10c1617046c2849a874b053445f8073103a3bcc2ac84930a82153446083c9188901ce0a68057103a22fc45d83b30c5e1b2c2a8861b118a01cc4598e41118501ce45d861b118a207445f860d1146049c1d9862f0d9e1afc36586a90da60e1c05b8073116e37741d2833d1172195420d8e3a80e7049c1c384c70e9e1d2c03988b1118616841338d1b0b0613c2317c2df1185186e45d881d117e183445183ef024e0b2c72581f50c0918361c88efb1cfa156446282b11d6622ca302c18b02f9160e2c18afd0315160e2a288b100ae062c3d3874b0c021b4c08080bc8a8b035402b416983a605a2278c05701aa22f2271c4e31882077c61144e383b2079463044db940e035448244c381aa2402256c9dd01aa23a220fc7dd01aa1daa1fcc7ab01aa1d42188c3b5075e280217fc27305fe0ae41fc42ff862216ac26d8afd05fe138c78442ff87be11140908dab093a128c17f43f98242073a188c2730b56048412e81cf09b604042228afd09220f7c2f586551ca607cc271821307f20fdc758831101c2070c25a841f095a053400d878d0bae0dda256c4db15fa09cc2d5812104ba195427184ad039d12be154829d0546236a256c2c505fd0406090849104e60402247c4b907b511a60ef8b8088bb117458481e7170511760f281e31619115e22b81e503c62caa22bcb1903ce2f32214c9230d362482206c1dd189d0406222810087f733041fd4355982235d21a8cc3d03c62d9a080c1011d6908866678221026a0d541a8440588de11a428d8d8880eb01d473a407180e2197a1e5c30719890e9e12680df048d0d8e1b1842706121b621b1ccc5074211d422c433f817e181a187c3b1079220a215ecb610c362c5a14ac43902261be44bb412f825e1b3a141c3cb0d3e04842258148840b124c70f41a5818e10320a4c4930579051e15d829082871114257828d1ac103ae0758e4b01f703ec07580d50286286c57e8ee5137d050e06a80fb144628940a18cf313be160c3668ccf1ab20ca44df414381f6035443140fb828e050c0ad85ed094608142e385fb067a03ec2488481094a11741df80a30d9a1a8c771836281f703ac0a4814709221a2c0a183a70b8e081408e84a501aa10a414a80fb034a2c3c50484c3050508160a380eb0292050c06a84910d160e9c30087270809051e07581430852081424080d5028e282c2a2833f08ba1b3402b86a31d3e285a0a3c205193e1b2c0a381430bda03ac25280d507ae182c7908057016602dc050887f1406190c5044147828603ac21483530a8a081464f81430dae18bc0a480eb01aa051c2498749193e1b3466780eb076603543e88073136a35645084149828603ac2148148850703ac22281430b8e17b425184a501aa015c24780a10c162d8a0a4c20501aa375424084ad0dae18bc0a180eb028f0a0c790414399e603ac06a87b90f76051c0a489d7028619620a4ccf301aa27742408d390d9a333c6ac89ab028e1ee43dd807301d5051e67980d513ba12040a48d390d9e1a6435f80eb061e12444ed89d3078a16843dd87b9023a149433382630286051a187ccf301aa03ac4ee84811a721b3466789d71ab226ac3dd830e881b0c2420643a99dca212a102c1490b8e03ac0ad8f21057e13c20a4ccf30de9039e0738dbe80e701e4102811d058a115c05e8f03084a01cc7284147888a051c0a486b50751130e1e4860c89570ecc50742ed833235da088ced5174903ae08884a50316035438b8713098e049c075848109860a7c36789dd109e1afc31c82691bce181425580510b0e01a424889d3058a0bb2389c0d50e2e12940c584c70e251c5e06a8111094a062c26389ed13551c4e14f88928ccf0f0c29286668dcf03543e78d2d0e5504467528671094a182c373811115b61002373c0d500ae0a8444946c796ce2d3c2d78b6e87531114373424187520902058c08b016102be00f80ae824b0b5c09246a583021a922f5cafd0bd50af61e582bc8287040c0a1445784e2115a336c3c70cd912fe25f8d2a817b032404780bc8a830d1c1e58cbf0a82369a03cc44b00f103e608e8ef501f203fc05e86c68af315641f743b9915e03544a243658af22272097c3c700d21afc34c8639025e0d92179c56b1d390aae29283b905e633a203cc271024203fc03c8148805700ac155435d95662b141ae8a56848302ec6e68629014a034a076c3e701aa03b412046e782821b9a384c2670d7118ae093862a8677) (q (ReplayFast.packedGroup 6 0x125405180070b96288431a8167091211044798edf15fa166c072889d030639b44ed8cb5054a3b4c50484d9021a0f8450740a38b96035405c80a30046099c49040a38172028c31a80d5124209ac43b8afd122e11f46f08ea511cd02e60518635094a035432280c501722482062c0d505660ad447388ad024e09641c340b98d0e0b3a051c635092a028c06a80b911ce171c20f89210912110412980c50bda2bf417f81010c020ad4011826701de32d43418679040a142402b89070e1e09042a2891081df161c35c40c581aa02e447382530b8e107c49085a1091211041ef849d10ee3a94011870d115a0aec0ad81270da60af42fd8291016e161c2cb833d0a9216d421b86fb19be36ac35481328173035414b88d515fa03bc43b40a3892a028c05c80c481df03547948920818b035421440b981aa245c31a80b9124203542f68635018a008c2c68708818b107c14540b981aa21dc32283291242156c456400785b218d40038365017223cc2db85a1090a03bc7528022817323cc67989da800f028c16c84950b96001c04fc8f3011e008a003c8f306a618d420f82150b6e054c145815102ce168424287df0fb60f7424c89db056e16fc6da8e110be23aac7338119022e190405c8711013e1a043508617000e19f416984cb0a6e080414040a385b212542e58635093209f44798a09090a028c0da85b70b4210c4062844902a6054475289db0b7e36d470885f11d56399c2048a0f0d2a190405b871102ca3934072833d0d0a32e40308a01043e05ac18e41538c6e250a062c5b711e60d9406281359d4a276a062c0a3090a0f7424c81531cda16fc1f981350442250c50086410e22125c6fa8a0f024e0abc06241b58b96125413e88f314120b6431a8023053e276c510802301e612142d08d5901de1aec44e8649036a250c0a88d2c84fb0b6431a864b056a09f401185b70b4210c4133858d0d1109f606a827d08531504473427d84fa09641b2427d8c6a192c0b380d5025609f475284288c9703542f688ad06ca19142db8f290652239a322c12f004518e66e185971c7118de22d8d808bdb22b42f68d808c6b288c06a8922833f1ac40cf8ada8c5f002405684d5011a0a4222dc45b0bda18bc4a180eb092918be22d862f0e0a116c4a1462f99e617b6479845b81aa17b449188ad0c1204bc011811d08b609c47144133922204cc47f45ed8bda035445680d50a82192c47345ed8bda035445681810c15186e14c88e680a3014448b89190a4a23ea30cc48d0bd10c6e19a8def0635180e74186028c1b0a9c0ee8bdf17320fa45f3414d996e155a008c011029905a60088168880b004420245f5802239aa1b1c01106c508160088204828700440a141498022052207cc01101f1150e00885428ba300442e8431580220c5222cc01108b1038e00880e28b07004431a4575802219da2a2c0110d590bbe00882ee8a630044781432f80220cba145c011051513b600884ec81870044061435b80220d6a270c01109c113c60088eae88a7004422944e780221ada1cac01107290106008804089cb00446b944dd8022375a26ac0110db508ae008822a898b00446c4449b80223432228c0110db111160088caa886f0044273402580220092210c40f083a052a141c2831876076462d428383ca077c60e413d850607940f38b34820f08540948107009604f420b86930215041e10a812902ea037c09e8106880707bc191413d827a04a21fcc93d01aa229a09ec13d044d0fde6ea89ff141a0eb450e43b79e0a2ecc42e43b388361084690438f9842078c5a342d585aa2cf40f38c4085ab079416a42d797a207645f442d583c62daa141cc3703c62d720fbc1e7164d07865438a8908f1071643280a1071d02be20a8425066e0dc419c4017802e02ba097c2a300ad005e09780d50eaa171c0088021001e005c15c86b6825f0a5c1fc410381aa1dba057c7590f56023e1548056804726ec06a88d4803f11944ba401983c63072008c01909220b54008801f01aa1de43a480eb0f761314715888502061e2a00fc0230eda1d6c00c8491011e007a011c019092200443a387490eae1d6c57e83b68023004401180d500320ecc42087e10032124400f85f5110a11443e5812f0989008e00880190922007c3ad876d0046023e2fa888508a21d7478884c48047210400c401180221d6c0e280190922007c16a855b08a22bf40f087530b0e1c22008c01f038a16840b380190022008c06a815107660b5c05784c50c16361c3dd808f1c7e041c22887910f5d023e240801f086e03543f080190922023c16a84e5088a07841fb858701ca18dc0fb87cf05061f2a057c0d50fc2007c00c808f09ba135420180af07c21f3c29787cb0146149459442d781aa1f8400c8491003e023c16a80230306061c57e81e11c56100c01e858701ca3aa437387cb0c3219120e2c7e701aa1dca087c37506a9007e3b880d50fc9006600c80d50fca006406a82d709e2126c26287790fce1f5c6c3810f0f763a943d7401985ae13c424d80110046007c00c87731aa61d1c3b4847d0ee210dc1908c9f0eae1b3c35f875b038a15d216bc08f05aa0044011801f09ba135400c82d7079a0f3c29785310ee2354c3b0875d1b8e0b741cc453181aa1f9406a87e101aa023c16b83cf0f96035426a84dd011e0b5c1e7852f079a0b542928e310733) (ReplayFast.packedGroup 6 0xd5c5274011883610740db818d0132021400881b7037228e41ef80351a062a9c02c81bb01122aac5498aa902a620ac51483c101b502160dc819508da0f9420c8011008a022405e80850bea0e6a042c05907be20ac01a808501aa099205eca6302620012008c011036e06e410081a700ae108c0dc819507ca02f41554011836e015c285819508e2107400881d6813306dc0dc820100b20f7c1f0405980b2026407a80898a1600d4236841906ea02240a78b3881eb026402c805701ea07e401c81b7037206b4100818a83f3118420785d9097503d60d683df006a340c17f81b70836107412f81b9035a080423881f11b5e060a04cc243035a06dc02c81b90402015c28583df006a340c0ca83e307ca060c07a802d03f216740d380bd01310aae07a809884870aac02b41f983ba292c1218a40835b106c02c841d036e063664e8e84813311c4236809881eb06ec20c841b035a07bc29040998132098202cc059031a01640fc81b7032a11c420e80f50a1e0042121c3e914a908fe37f85e880b306dc02c4035837600d420c840f03720ce201ac40907be0ffc69583d106560dcc11f841d089a090c66a8429031629b45198a43006a2972214c3ff07be34ac1b98428889b0f7c1ff85111e0108fe1ef83e3047d10a615583d10315108e0c182aa88130ffc23783df0832118420784bf0bd10ffe0dd8419081e06e419b43e19132035443a43bd87be3c021d8c0b711210aae1ef8419081e290c0f381dd14ee00b425f81b903da28cc52c80cd037628cc5378419081e29d419b83170de100e61ef80b306a600e41d8861514de06ec0dc8a751466036c5344039877a0aac01c802c877b0c641d8c5cf01ee29da01cc0b306ea0f7c30a835308e211bc2368461011a07bc09d8a33172e29bc5338a79007229a21d6c1d9148d0e461de83c9104d0e3e36381e3185e310c2d78c3c81c3135404884dd01c205821c6c867164d0e1e1c781dd03b22cea1c0c86716610dee0588d2086b3177405585570baa348218ec5c70c5d0c6653b81e514cd08362b9857104190c4e18b857d005e187a0a9c31902a631b2187cbdd03ba2c82176c2ed061e0ed448742ff94de29741f48a7a85e306e419a42ef8612031c1cd42ed861e20b2153c5f703c60a9a049c1ed12c6024a16ecbe103b22f22169cbcb03c62ca2167c1e70b922cb215ecc3503ca3212130c41d08320f9413042b5970e079415a42bb8576077c0f28c1a8577315c0ec8c36856f2b840ef8ae4856b11a45c342b381ee302a158cb5d03ba315a155c1d914cd08c605980ad06f6175464c41d183a22d0c0f38c5a83a3077c0ee8b64803300640ee81d08433317c0ec8c3e841b2da40f18c3e83a3076459b41a58a7a193c283855682fb077c5b54179816e232200cc0191685040608081df03b230c2080cc1903ca314205bc0d5016e234c7078138816f035440f8139016e229408085c10b523a8473f85590722233a080c0d5103e04e42e080b7114a04041588e7d1d76233a09cc0d5103e035409c88d9016e229401184a50c160ad41ff81871d72231a09cc0d50046236405b88a50272233c0b7881e8273035446981390a82040209cc0d50b8e015c09c855911ae008c06a881f016e229446c82b50ab621ac15c8273034a195412b8425041a10ac27388cd016601dc1e080a50dc21b545a9413980ae008c06a881f016e229446c82b51c6a1ba417888cd11ae156c118886a81a7141c2ba40b781aa008c0bc88d902721b4c05b881f1bb6233c1da855f0c8618a437480d30aee079c02b4179996604e609c811502f2062c72581398202008c06a881f11b204e446983c9043104e606a810111b20b140be8caf0272074446b4139858a098c09c417d8202035446c82b30046207c16280c9119e0ed42af81f517f505e606a881f00460b1409384c702fa040405b80c9119e0ed40bc88d9056617cc2af8d570e2a1b2c357838d1b9e220c22788cb119a18fc69988d282f3049c162817908ee3b840be42198c1e235a0b4c19702d1085610a835880570864015429f84ea1132044c04501110a361768016850306642c0843684ff0c34155427d888e0bba01dc03b0165050e224828c823f047c0a1426b9aaa0df2133c9fb00d2225a033c06719f1021604289fc84cb24341d788fa84c3017c012423984723a12129cc990ab9092609481750216037c5de4241870233e43c642218442305c0f28c4c844307640ef8c2a80cf080c32b403780ce00da070c0e10491087e47a80eb143d080620785e283af12bc08082a1053223220dac85d01d6208a0b5c0d504ce099443c405d964e078c5e4405b89160c340958347079a194c02d827f00fd016e02d805c82cb20ac42a82dd10ad054e18b831315e105462d48260828f051c42e83c10929051e1df83bd10bd04d608b84ab10bd04ce24d8422822f045c50683b510b9045e1e483b110b1028e1fb80d50145043606a88148203231c06a89aa806313ac01840fd8c3623ca07dc9d901aa2392077c1d702b6116205cc15b028d028e051890f075a23f2051c3c3076223e204fc521086d001e051809f014623cc31a800701f6250c6c38134800f028c20f8495000e02e44a183291dbe03f42cd84410d26012c53f80c3824e12241ef82c50a86030c05e853108ee2b6c57784b9024a031429c868d0ad9031605a81fa8173)))) (q (q (ReplayFast.packedGroup 6 0x194030404380ae010c25c86c900ae010c087c4b9021d01de01681dd0759016e18387068047008c1038043810a182a011c08504d2015c1178eef079a0d1c1038023010a04e44d883c700b60aec60f83b1041e112403b80431d6108be11780b7136908be04280570046081c12f83d104d20ed415d8c1f0a9a175404d8139137e157c11781d7175e0abc2d2893284d302dc030425f810a097c05b816382c6008a12fc0b71361081e02b8493040e09a42f2420785ae015c24985c71a86370410383bd1b7a0dd41b784c11c7613e2103c05705ce06320dec6c900ad06262b58efd03e204fa042c5c10942005c02b82c71dc2383c7068ea11c96159c042825f03121b242ec844507c606f41bd41998332081a17bc49b027d0bb60d78ec11da10b9e0bc80b701d626e2172c3cd068e214442981f50d850afe43788730c6621ea081c1030fc50a3e147847882cb057c0b242b998ba07745b3406f891a0562035ce1d0cd2188429a805500de01ac1d783c708590ade06a89108563341c69582891a110aae2e6848d0c1219bc0ac850708a50a6e0c585cb105a3acc2ac85cd1d7620a417683fd03de15dc07b8056851f106c04f426d9872076462c402b8262129c318867f0056035413642818a020c54140828e82fb05f463081e7169105f60ee817c81b72b5c5da8bb701b62eb2148c3c1077e1252145c49501d623ca144c41506c109fe16a82718972115a134c5c703ad094671d8182849f1234155414b83c62a3a06ec4490295026630c8e390a1212741ef8489013202ac12840999c72093c025840b04de093c06e828d1c72012c24e8183081602640614259895a0a8414c88f484a70ac40f381df168108de6198ae28453195c67c420f8c76127c1cd84190461081e1258016840b011411842039816300456e80db17ad05ae6958d331a0505a61b5837106ee17ec01a85e082cb34641448d2082bf11dc235847108ce0a1c05a406d89de01b205ec1890179027e20c83e3013d05465ae8b5b0ade2d7a09acb7916fa15bc5bd4117826a045c24a41498022094a0a1c86d01d6226a073c2c901cd046e2258443021504661ec82e107b5044e0b588f504d221b2079c2af067d039e09381508133056c15f820902d20a42044c2ed01aa045a043c9b5076a212a036c3170a2a01b429440818dfe0c8a010c199001e00846d8407989f613f463f40658622283c1e389fa80c30184032884b00b2217464f86cd199e208c6ac886080cb019402c885d08fa218c12c884f06420ca441b405980b20186040882a80b30194411806100b20ea2030c86310c216841f3882310aa217c2928099040e018202cc4470e4e048402c88590292020402c885906020f3c03c844700fa0b9202cc329106e218c4118861010220ac242843107ba09c424c87270e4a016442f811310ae122c1e880870516213c0448db50be20cf41a0834302321acc1be82db05ce0fac1f685870b12162c30c80e70a261312043c85f091a021c2cd85d900ca20ac11b86fd196e20dc42c811310ad021e42f808700ca215c77f8afd065220dc03c8533022603cc42c411390c60a6c69a884e81e701f4754408790460194223849d196e015c2a985d50e4e04841ca8dab006a3594150884e80c3208c43088550a4a0cac032882310c621842d0809904e2080c6ce886300ca048441188610b420264101820f0236171c030848d0e4e03cc17b852f010e0e6425c82ff02c9021e430852f010d03ce0908142813320ac242886110961994079815e810f171c42a8525105610c443185a10e4e10dc04385b10b0e32d4102854d10ae059413f408790c61c9c35f84b110b2159415b40819046019457e83a880cb218419481b5013220dc032882b10c61684411867b109e02040ae8ea5065220dc411809910c2212c36280871779020615c80570cb60aa4425406590c6168433d8113109d01861a7886310c2112442f848d1d820e8c040885706ba212c032822900c2039417c835686bb3bb41abc63d0de10d3e4118eff0751020622488531a662164040885486530d3c41183290751044e43185a10226382c752884a836b02641a7885d104606d441b8d6d055e3c5c763884a869f208c195ccf3109d01c608d827500e23b2c2734163937a212c0b189be85ff11142f342d783ae015a01fc03f0c4907e605381f8856f17d41a742198432077c0f28c208557179c149c5c70a8d09966018c0f15be036c5ec4261856e07940ec8aec84bf06241aa40cf96fe033c598424381a2033c56681e5159108fe23b80b483f3208c05288ec835b061c1aa41779872078c5b1411d823a05dc0f88d9e833b010c1964133832e0754099418d830e0b5a0aac79703d60a4a0a9c40d0d8d04360c3845681eb062c22b40bd81ee1bb2018c66b0d82198c34783170afa153c018406d862e1b7436f868f0c4215f4052806c8133043440c408982aa16fc6ec8e66810b049c30240598e52035438e4011837200440db846f08c2016411f820080b3021402b8045032a01640ef802d011a07b41304059810a16b40dd801100b206dc1ef80351a062ac45568ac1147e299418b8131113d0216008805907be00d4681846d08c20e0c3118085011206ec04c84b907be014453a409987be11b4230838306ba188a044c01100b20f7c2368461006a340c1c1862307b602160ce8a4b14a2) (q (ReplayFast.packedGroup 6 0xebc04880fb1b961b4437788e70af21e82048c0d50eaa0242051ccb30145007e00f88ee8147236c075811501f502761e38e808133035404c81030122247a04cc0d500fe0264256815b01e20b0c2db82c10d961aa41e1815b0b9a128448982fd013a124c0518479067a0e2406b838a8147107420d817f1ba204fa04ec9130b6e1734250890906be06842fd8918813309dc06a807f020617042db83ef0ce615642b18567122610d448483950a19024623f848d0c12034c0ac408f81aa024203fc07f01aa023c46e8ea5012304bc0bc408f8a8201fa042c6390dca1104349853b06e2136203fc8eb010a01fc75289d2810b023c4d8407f99e623aa03bc609099901ce233815b016901ae47783b511e50196183807280bf0fdc05180d511fe24441d5849480ab01541894059832a065c009404b9616079c5c740438bae11e201ccb0116ca31c440d8bbe8067079c641402f98ba077c647402d98b207745b140238926131401185950bc9008e26284451a8500862d78c62803f03540758a0c8027008c02b80090026182c00f86710359007e00480130c16007c2ea85d90aaa154c0118a7f00ae124c1ba83790042061c00e803901c60dea010c60b059634045c48a7f003a01941f18d71193208c4711813b053e07040c5833505ba0edc14c809c8027004c004818d00ad004e00f801306ea00240118057004209b401785c3005900be24985e50b2a00b61ba85d1000e0224064803c8043004c011801d065d004e6de80568013015c0048dbd0026002400f837501d1004e00480230026133420a862a8027002400f804300ad002600f8057021e124c00f85d5001218242ec8023005a004c0df8325048e0e9c02f84bd030202640844013805a004c00f85d5001218242ec8023004211d40ab837f009600bc0848099054900be13a86a4804300241628609003e176402b801300ee008c53f85d506ee08540048553046600841378127039e0e52016c01f0bb206cc01140138926007c2ea80090bb2008c53f801b036635c417681810b590026042801f0baa17642aa8553004629fc02b849300260dd41b7837900120d641d98411005a12f401985ad0bf204ac0ec8a87146a2a045428a8d005e01aa019c24d0332070404f4009803e004c04280590baa17640118a7f092611c46b8824b01620a140048df903f5004e02b808500ee016400f85d50bb2154c0118a7f092609bc146824d048e0e9c1ca80330026002c1a58479012207ec12a805f0a3636ac0e3807f02820d5202fc449088212a2019c5ab006607c412a80c10616017c0e184b48183009407f80c0806707ec01980ca810b021402b80590c1207cc00f85530ada1474011826f1d1e03060c18354817f12e41aa40858c12016400f85530ada14740118085083a07cc5264085804629fc00f836f0baa006c24984791932072c0b0405980b20f341a38085004501661e68609003e17542aa802314fe015c2498e771de6214421584b7084e106418383971d22030402c8c1f070e00642b8800680b329fc00d8d7102c2082c2e8401f80460c8c00f834700b20f346c98047010a18ec73b408583ea07cc1cd8427084a293202cc057010a007c305856b090e04dc2128504803f021401180570926007c30585c10bd216642ca848714fe17bc1918c990c160b2c02c810080cb02fc17b4059803a02b405f80f30a96351200fc08500ae17bc191802314fe124c037801f0186001c0de84b900b2007400d82bb00ca0ed409488ef196a0a844ea40c3803e01bc042805700b20c8c00481051bf20ad436484b905760194068807d04c1007e061806f000e035404280570bde0c8c0118a7f092600740048df9056a041422482750d9212e415d801f0ba632646b8813b015a2ec4130804701a20ccc4198829104a18cc418401f84ea124c2f4824d0242050400f81c70a061012082c1830d91030e03780850646008c53f81bd097212dc0c0801d0036044c697859b020a171c061411380ae0c8c00d801d010a17bc0118a7f1da2044c0d98129892616542e98c99040e0d2413e411380ae0c8c00d801d0bde008c53f84930226007c2de82f30bd213c42d5862a8227011c3858aef09d902162718056807b0d1c3554023810a001c109803d0252008c0428057022602e40c64213807a04a46e084930bca350c0118057093a0ef46de837506de0e946b884c10036112410d825119f904a602b803d0046171c2e184e31b7a175c326801b0425044e151829d00c227641e4826d09c6010e1ba8dbc807b015c01e80850046010c08981bf038204a41bc827305520cd400382a300c223ac329886c82530214305803d00ae07040df81130aa6010c01180850552006460f80070ae20e1c094820f9dde111c28f856c82530a8c03083c711d500f608985d9004604a40ba80df041e071c01e8226842b38e4305420f85ae044c2ec8023010a083c124860a841f044c2aa8553002e04e627086548227008c02b849302720a0c0e081130bd232d42e182148227015c09c82830386070411085ef0646008c04284930ba6182c70282a91ae2044c2248eb0840f128c64c826a8273015c02182bb0046021409c8eef040e0214003420785460aa432880608273015c02182bb0646008c0428017092604e41a3837d008e0c8c0038571043207cc151829d05520c7446d41398546) (ReplayFast.packedGroup 6 0x3f2004c03100b20e8c0028eef000e022424e84471a6632dc00d81ef0012004408081b90376144419c80e5041e13240a485390ac1006e0188eef000e022465b8d33088e127403083b500b20e8c002801b002204040dc81bb009a144401480e500ea021c06182a1053201aa043cd6709aa160c353821102a9006e0188eef000e022465b8d33093a01841d1801303d607b400d85530baa176404a81d3011e0dac03e833508be08ac2cf80a300d60aa4043407d80f601f40778182811f00c47778089093a004c00d8cb70baa02542ec85550aa607b4699844707460014047828f0026074c002815d01c201ec0b6408f8026022424e81c1011e0a1c0ba8247016e021a04ac5550aa6001467c8e83016a025420d808f013d006e01880130746001400d8cf904820df4023832c803700c400981eb1dde02241d18005196a074c0ea801b05d20cb410685610c3a14ac140401b85c60df400d82290b0209f204dc40f08320cc2047c22b0a560f8c27240558aae000c0ed40338602127c08081b903760ac420b838480630e8c0028061016600cc02a844700de12f400383c100621c040478183019232ec0f98403024a06ec01f408f874601f42c981bb0646090c07340338066015603080d30522035426d839100d900ce03083a3000a111c03b84bd000e00c41808ea3029e034465d8407030500c61da83c101e603545014017834a0302002c4910926005c6958005074612340308031020201fa018c3c50776136a00bc48d0926119c00b80310bba02cc0c38dbd03da07ac02f4031892600c405982d480630014246849300c202cc08680f501a60a440b3845b01aa0e4426d4017800a124c00b85dd00c202cc6de81ed019d005e246849308ce02cc086811d01e90016246849308c600c404d8005011e041404780050062123424884931a5606e40f3801700c2062c05281bb025603fc6478c4b0066015458240178062079c04780170bb6304a00bc1bb011e00c40dc81e70922124c04d8d2b036e005a07fc1b90922124c69580fe811f0014018809b091a124c23185dd011e06e40818dbc811f00c40f185dd0136023c6de8ae703da2e140668060811f06ec28580310bbe177404d8493068a00860db8020800b00c404d8493000a17740bb8dc900590016018809b027a06e424884930062026c09e8d2b000a079c63d8107066a023c64241078062026c0dd813c820306ec1784031892602cc2468463006217742ef8b6307ae04046de81b70376008601080988063124c059848d08c600c409e81058646040e1eb810183da07bc7304031892602cc2488d2b037206ec07d803101fe2b3a018c493016603fc5ac803116cd03fe246849308ca118c1eb823d0c1615ac73084151dad00c65b58b3f0062063a07dcb5515962d6c19a808e81e70f041da890081e3149404c40ed866a01fc15e80ed03ca08da076c47b18f503ae52781e303c103a63ca84d11c5900de01b8cd081cf07b422e40e5896e347426240cb8a7601342888dc5019502fe05f8c1e81c311ac2388013032e02d426a8ea704a1037e20c83e304560ce206ec0e10355036653f80b481af155409940cb99ae182a05dc191136d024627f834480cb06bc0b5403b8132015c1728d3300fe01842a6800903da07bc0f581ff0126001c03285251d9200240f781ff000e0184699807f078e0264292857b0dd2154421d803b0b42399c6bc80c304c6074c0e3813b05a501c657f854d091612f41d18d3300fe0264292857b0de618b43748551192e015c03283750bb21754172849d038607040dd800903d6024406e8421020e02d403880b702c626d2048c07f0a4a01840488591017604b415f4091844e00ec73380c3012203540508267158d02466b2817880cb01fc04c852500c20f1c1dc8633019601941e68e9b1809023e18b807e80c302440308e0f011d024606c809100ad023e06b8061011e3a9437a80d70a82018206bce4b01ae035414d80d98a821bd206bce4b036a0262069c147140e215c1e48a0881a3053c12d8002819724fc06a88a881070adc507406d920e03545044053803e001a01dc91501aa284a01acf35166100960128a7f06ed008636381dd02a6008415c402988263472012c3df006a340a00bc5bb16562f5c56e8c0100da302a00acbf7002a2f4411180b702f20ec400b8ba5021634f417389b9126610e424082fb0bfe0a54066884a802f00545e88223016e0ec40bc80e501da04c408889b700762b7a00ac015044a0ec409881b915bd005600b8ba50216005415680491a7a009406c80df17da064c10b82e7016e05e41d889b90f5a24cc21c848105f635b42ff8295005209e4029808303f9030e47080d513a9030623184730bcd02c623f806f0c12141c1ad40998132096402b40998132035402b82a91d4a26f204cc05711ea02461518ea5016d017e28b817a803f0264058821f00fe0a2c0488277024e0b241f785590ce6017c00f8df31c96050c091840101ce33f4577854d1e1a1bcc34e866d065102c604882970ce202da04cc0990c123604058862708fe01bc283809100fe0ca42ba873d0eb201641f98700816311fc03785070c12170467f80170ae9026623f806f0a0e161c30485c100fe02642ba80d5002e107c02c870119fe120c3b2409199660242051c2a3016d0246051809901aa01fc37a867311c2))) (q (ReplayFast.packedGroup 6 0x240f781eb03da00640dc81bb036e007c010800d07b20134065832700ee1bfc293818b002d008600683d9003206ec0dc81eb03de00240028495000e170430385e90132105421285870dfe0b7c19b8b0f0d9a0b6c6d082d8803f0184000804b019a2c9c5a88b4b02a2061c166828a8033002400c813d03da07ac0cb800d04fe0f6408680f50c2203e40eb401983de001404682930bce00641f7860a8033001404682930bce17a4059800903de04ec13d832d008e00641b4858703d6065c24e80b109720f447158099000e01fc028801f038e098c2d987030dde15ec0f28bca803f023413d81c1195a1af4122831901d100660f5837d01da33e41148501026616043058e2b00ce167200bc01703ce2b745cf8beb17e62f5c10e802a802f0b3c595400f806603ec0ee8aea801b008400f80090166003400b830100f600b400c81ef03d607b4007865d1af611d4114805f021a0d140018509038e0cdc0278235023500b603d804d034e06ec0db83371cba075a00cc01f001a02cc00280390645005e05983db001e307c68381b9034e028c0fc81bb01f5003e05981ef03d607b453e818703ee01746e48c06801b007c0598021001a003c00580090132005c00c81ef03d607b414980b1197a001c01680371b923a2433782d3091e01aa01bc0b30012001430e85e7034e028c0fc8b5b16ca123c167402d8012007c010800b001e00340598099002e00640f781ed197a0a4c00281bb09a2000c09e808f0bcd0066059800d001e002c00c8041079e14b40688252803302cc00c81bb09a2000c19140198166006468381a7009206dc41d80a303f22d5c58a8b4d044a02ea00bc49f000a148c020807f00a2149400b800700a617042b582ab087e365a010c01f001200dc010807f016600b4129832307b606ec037808703a100b600f8037004202cc03f8009086600b460f83db00c63a6c028801880c7007c01b80b3005a36f2028c609010d00b6010801f00c6135c01b80b3093e002400280110a1606dc2ab814f0a7a02ac040805107b6398401682ef0192176406e405180fe20ec04c80510a4a01b404880068103007c01b8021010102460e28609033d020600480b3037600cc15c848f085d00ce5ad81dd18a9008601b801f0012001405980210066307c1e78039835a36f433985d50bb2339a019c01f0042135c0598301006e127c00280110066142c0db83cf029e155c0558d7b0192031c06e81870bb20e02010c01f016600dc004832304a606540dc81bb079e00e40658021047a15a4209403982fa0c8c18080810dee184c695860b194619cc05e4037803e127c002819703de07ac0f68363007211b423980170452384c01b85e900ee024465e810c812300240028e130bd201dc09e808f891e115a03bc23b0ded00de002849f007211cc00f846d1c2607ac114834d08ea065c0f681ef06c6372474483450122142403b839f013e023c1868cbd05d601840c38ca309520a9c31180a516322cbc59280371621027e0f681ef003e00e40488dc9000a127c239846d1c26065c0f58363013e32f40c382d2813f007c0f781ed007211b423980171b92024403b839f000a127c709848f05a5023e03f81190162021e078800680ef007c01c80911b92001424f847308da384c0f581ef084a0e4c180860700fe001c00480f100d730d40f18b5a807307b40f581ef032e007c24f8005074202cc20c8309060201fc01c8dc9068a13fc01e85c10baa001c04c852506a100f603b84788073021c0cb81ed03de07ac01c801f01660e841808e610162001c01e82710a7500f603f80990dc6149430e403983de07b41d0830100fe0c1c00f80870166065c0f58363037206ec1ed80b1000e06dc04c852500421bfc5d88183059e00e2010c0050bd232d426281a903ad007e24f800500b20d1c777803d079a007c0f781eb03da39c41d0842508320c1c035832d06c601cc04484f30042032a044c0590aaa1314272807789aa0312039c059021a1554262807309c901ae1e68347093e0014005829305c2181c0358e5b00e701642fe844502be01cc2c281870bb22d12035c00b052601641a98005037206ec22a804d088a057c0398585030e1764132401f807a0f341a38005002600440dc81b700d6007c0068455009a069c02480a303ae38ec0c38035028a17641fd805b973618344db401f802601ac1a38005003e36dc34b8382803f00f41e68013037601ac02d80590352008c00f80e30c15007e009803d035201641e681bb00d6016c01181b71dde018403f80990c16007c0c3842f061e2c7429285af0bb213d407e405b860e15a402d85050b4e061c305803480d700441a38059093e00142ae81490116011431d85c703ae06a42728569079500f61a38087002600441778eef00fe016400481bb00d601dc0eb81a9034e00f412980830aa6126c0c4403d80b2127c00281490c7600f426240838c1600b203bc011068e016424f80050b8e0b840a484d5009a0dfa035c061093e026403b8007013a149462a81df03ba32141028b5a80130e8c004807f00c20f1c1d7806b0106001c03bc56b00ee0fc40ff408783de07b41ce406b801201fc03083c7078a1252018c4c314050086681859b1b6d006e00981bb066a0dac1bc803f002200140b480430baa0082004c0311dde016400481b1022e022406a80a301c6) (q (ReplayFast.packedGroup 6 0x2cc1b482d106a6004c1e88455002206e40db855d0116003c00a8deb0635005607b8202801f14ec37f8f130316363a005c0030002002400282530576040401f801d016602b400881b90a2229fc1b68c99011613942e285c10052083c3058e648007003c0058a7f0002000c00981b90022155402c81bb036e00542fe837106ce0f4400c8303002e139200cc44b0132062c187842f006a16bc2ec8f31165d005e23b83710aa601641818394802b00040018013001606dc0dd800f14fe06e4004833500360de400a80590aa611dc2238d1d0729005600981a700b2020c00a81cd059603e40c54015830e10f400f400f8002000c00981b90336002403f806103760054571801900d2008400783650bd6340a00ac0010006004c0dd801700fe002c00685fd07b20054028842e802b026402c8014804301fc00480f10065005e03f80010006004c0dc80090376005c00c8033001e340c2f5818b00a21b9200cc0010006004c00581a70376018453f8011000a052411885c1000e027404c40178002000c00981bb00fe002c02c800d0bfa0f6425c8099002b0cbc00b400b8002000c00981b90022016400481bb12f2075c6db800b00fe003c1b38e3b002a061c25c82ab0132005e0038525057100560008003002606e44bc8db7036e3a140518697000a051400a85d91982016a005c0010006004c0db8db70372075c0dd8951015e389a001c001000a10cc26b80030372142c26280170376075c6db8f15036e0064789800b0172060a005c003002e36dc00284d70866142c2628f1500321a5c4bf80a30022002c00080350bb2183431340198006005c00284d70866142c2628db7037206ec008800b00020034004801900fd005e00181a7002d007e0c28be103ba2c9a00bc0030a16155c008800514fe02ac26b8433098a002c0dc81bb036e005c00f8447004614cc76f823900420a2419c842704b90086001802309ae10cc28584c507ea06dc04c81bb000a0044005800109720082011c4470006142c0db80990376001400884d70866131400581b900020cd44a88305004212e42f280230dfe3c4c0c1402382e205cc2284021800a219c323842f061e17642d78b2e803f06ec000800d001201fc17a801987aa003a00bc0030a1606ec002801109ae10cc262800b037200040068009002e01fc1e982f5001d005e00280030022135c219850b098a002c000800d00120f5c08085330bd6062c1c6400b808a29fc709400380020034004800301660f5c60f40038006000400480b3017d000e00080091b7a17f41364001801a00140f581ed0016000c04c8017000217f400c83451d1237241ea8509003e191c1c7866f15b606fc2e3895103ae05fc13a8182803f005c000800d00320f54223800b068a14242748dc9012e17f40cb81eb0162001c24e800300c207b40f780050baa12e4049801f014e07e4052831f006205bc1fc401f860a007c03d8a430079007e1828337083200f4596802700420cec154801e8043009c151801f96322c1c2c78b1a803300040cb81eb002e02c4003809900060184005854d03da07bc0e4800d00120d4c1e8807f0a4a15ec37586750032066c0dc81b703d2028400f84b917e230345fc82cd0675007e6248c91172a02a458140198bfa00ec25c83508003065c0f580170162001c04c800300c2002c0f681ef001200641a283530002023409d85cf06f20cb413d8335004e036c03f8525013a2b4c61a8c87188e176403c822d0b1d00060f681eb032e002400f8011037200040128db7004216e420980228043065c00285d501b2074c010402580c2040407d807f019a2b4a010c5d5000a36dc0268065004a0dac10484b709aa09440b6811f0bc1007e24e853f03da07ac0cb8009000a00ec035852500fe053422380750baa02540e9807d066a037c014836b05d2022200cc19703d6005c0588007093a0264001800b0a7e07b40f7800d0012001426784d30aaa142c28485d1012e01ac292807f00aa111c182809b00f613342ea803c802f002c29f81ed03d607bc0cb8009000a005c0c3801914e229cc60485d50c1602d417b80d70a1602cc02e4019800a07ac0f6800b002e061c001853f03de065c00685fd07ae0d4c2aa837105ee182c13281b91689005e251861100be008411f400383d6002c29f80030382005c00c801f0d2216e200fc017093a07ac00581ed000a175400f80210da602d2010c41d09ed007e00585d50032005c0f581c3038206ec0048005003e060c010846d08e208040ce80ea8043060c24e84ff0a7e065c09c80b4803f001434884bc8033005c0f5800b0a7e065c0f784ff05ee001c0018019097212cc04980708033002c27f80170a7e000c1e8852f0a320d9c2fe81eb0376006400f814b14ad007e005815f093a07040dd81eb000a1e54021860303ae02141268e8f1b4900660e08256802f00240f5800b0a7e065c0f784ff05ee000c0e081bb03da003430580170bfa0d9c1ec852b0456068c01184df03ae16042bf86111c4a01ca00bc177157a2afc0b28256801700642e7801903da07ac0f78197001201840dc81bb036e005c0588007003e002c25c8001009603340a8400b849e14ec005807704ad007e167813515ba03345954017803206dc0dd81b903da07ac0f7800d0012007c00b83d7000a0e0c2d182290bd233b437f8b0e802f) (ReplayFast.packedGroup 3 0x570002004c008800b0012000c0038ab90009002e0048001000e077c54d800580120004001800f000e0034009800b00fe00140a485c1010d003662a81df1909001e007800b00fe000c000800d07b201bc00380990a4a0acc25c802e8027003c00180010012094c0e8800b00fe00341ec805102f9003e0018001001d004600980b28017000c000800b001f06ec00980b30645002e0018001001a002c007801107ae05f425c8b1c80230004001800f064606dc0dc800b000a0f44008844b0a4e1bfc2f480cb0b4500460c58b1c801f002c0018001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23916 : (runProg 6 (evenMask 217) (s23916,get4 s23916 0) p23916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 15] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h30 h64 h78 h84 h87 h88 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u84 Z1228 84) 87) 88)
  have u96 := (R u88 (R u87 (R u84 Z1232 84) 87) 88)
  have u72 := (R u88 (R u87 (R u84 Z1233 84) 87) 88)
  have u120 := (R u88 (R u87 (R u84 Z1234 84) 87) 88)
  have u27 := (R u91 Z1360 91)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s23916 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4674,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1278 u27 27),(R (R Z5757 u96 96) u120 120),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2214 43),(R Z7379 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3260⟩,⟨⟨Z194,(R Z4955 u86 86),Z194,Z194⟩,⟨Z1492,(R Z6294 u83 83),Z1492,Z1492⟩,⟨(R u45 Z2333 45),(R Z7826 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3591⟩,⟨⟨Z500,(R Z5165 u78 78),Z500,Z500⟩,⟨(R u107 Z1815 107),Z6874,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2550 113),Z3861⟩,⟨⟨Z810,(R (R (R Z5470 u86 86) u96 96) u124 124),Z810,Z810⟩,⟨Z1993,Z7069,Z1993,Z1993⟩,(R u113 Z2928 113),Z4236⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4757 u72 72) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1316,(R (R (R Z5783 u96 96) u120 120) u124 124),Z1316,Z1316⟩,⟨(R u107 Z2236 107),Z7420,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3357⟩,⟨⟨Z261,Z5042,Z261,Z261⟩,⟨(R u30 Z1527 30),Z6438,(R u30 Z1527 30),(R u30 Z1527 30)⟩,(R u109 (R u107 Z2420 107) 109),Z3670⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R (R Z5187 u78 78) u120 120) u124 124),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1863,(R Z6922 u16 16),Z1863,Z1863⟩,(R Z2626 u83 83),(R Z4000 u72 72)⟩,⟨⟨(R Z906 u20 20),(R Z5498 u86 86),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2048,(R Z7185 u16 16),Z2048,Z2048⟩,(R u43 Z3005 43),(R (R Z4356 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4806 u72 72) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1349,Z6034,Z1349,Z1349⟩,⟨(R u107 Z2269 107),(R Z7485 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3451⟩,⟨⟨(R u87 Z342 87),(R (R (R Z5098 u78 78) u86 86) u120 120),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1613 87),Z6674,(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2485,Z3721⟩,⟨⟨Z602,(R Z5271 u96 96),Z602,Z602⟩,⟨(R u45 Z1904 45),Z6965,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2718 113),Z4104⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z5619,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z2065,(R Z7291 u64 64),Z2065,Z2065⟩,(R u126 (R u109 Z3134 109) 126),Z4532⟩⟩,⟨⟨⟨Z141,(R (R (R Z4865 u72 72) u96 96) u124 124),Z141,Z141⟩,⟨(R u91 (R Z1412 u83 83) 91),Z6194,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u109 Z2314 109),(R Z7629 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3498⟩,⟨⟨(R u65 Z449 65),(R Z5141 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1755,Z6780,Z1755,Z1755⟩,(R u113 Z2516 113),Z3800⟩,⟨⟨(R Z665 u78 78),(R Z5442 u86 86),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1965,Z7025,Z1965,Z1965⟩,(R Z2810 u23 23),(R Z4160 u78 78)⟩,⟨⟨Z1105,Z5718,Z1105,Z1105⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7326 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 Z3205 126),(R (R Z4576 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4696 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1286,(R (R Z5764 u96 96) u120 120),Z1286,Z1286⟩,⟨(R u43 Z2223 43),(R (R Z7387 u16 16) u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u65 Z221 65),(R Z4959 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1510,Z6328,Z1510,Z1510⟩,⟨(R u109 Z2356 109),(R Z7836 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3616⟩,⟨⟨(R Z507 u78 78),(R (R Z5169 u78 78) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u107 Z1828 107),Z6886,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2554 113),Z3868⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z5475 u86 86),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z2017,Z7152,Z2017,Z2017⟩,Z2949,(R Z4318 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4761 u72 72) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1321,(R Z5803 u120 120),Z1321,Z1321⟩,⟨(R u107 Z2240 107),(R Z7443 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3392⟩,⟨⟨Z269,(R Z5066 u78 78),Z269,Z269⟩,⟨(R u30 Z1536 30),Z6546,(R u30 Z1536 30),(R u30 Z1536 30)⟩,(R Z2457 u16 16),Z3680⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5212 u86 86) u96 96),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1875,(R Z6927 u16 16),Z1875,Z1875⟩,(R Z2652 u20 20),(R (R Z4011 u72 72) u96 96)⟩,⟨⟨(R u84 Z924 84),(R (R Z5507 u86 86) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z2053,Z7200,Z2053,Z2053⟩,(R u107 (R u91 Z3044 91) 107),Z4428⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4827 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1356 u94 94),Z6050,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2275 107),(R (R Z7560 u64 64) u83 83),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3458⟩,⟨⟨(R u87 Z346 87),(R (R Z5117 u78 78) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1617 91),Z6716,(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u49 Z2496 49),Z3756⟩,⟨⟨Z615,(R Z5300 u124 124),Z615,Z615⟩,⟨(R u109 Z1924 109),(R Z6970 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2726 113),(R (R Z4129 u78 78) u86 86)⟩,⟨⟨Z1042,Z5638,Z1042,Z1042⟩,⟨Z2069,(R Z7301 u16 16),Z2069,Z2069⟩,(R u109 Z3143 109),Z4552⟩⟩,⟨⟨⟨Z159,(R (R Z4906 u78 78) u86 86),Z159,Z159⟩,⟨Z1429,(R (R Z6238 u16 16) u83 83),Z1429,Z1429⟩,⟨(R u109 Z2320 109),Z7742,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3505⟩,⟨⟨Z470,(R (R Z5145 u78 78) u124 124),Z470,Z470⟩,⟨Z1770,(R Z6800 u83 83),Z1770,Z1770⟩,Z2522,Z3826⟩,⟨⟨(R Z746 u16 16),(R Z5457 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1973,Z7031,Z1973,Z1973⟩,(R u87 Z2832 87),(R Z4172 u78 78)⟩,⟨⟨(R Z1118 u24 24),Z5732,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2175,(R (R Z7331 u16 16) u64 64),Z2175,Z2175⟩,(R u126 (R Z3209 u94 94) 126),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4720 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1299,(R (R Z5771 u96 96) u124 124),Z1299,Z1299⟩,⟨(R u107 Z2227 107),(R Z7393 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3319⟩,⟨⟨(R u65 Z231 65),(R Z4981 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1516 u94 94),(R Z6350 u83 83),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7847 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3635⟩,⟨⟨Z512,(R (R Z5174 u78 78) u120 120),Z512,Z512⟩,⟨Z1847,(R Z6901 u16 16),Z1847,Z1847⟩,(R u113 Z2558 113),Z3882⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5484 u86 86) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2022,Z7160,Z2022,Z2022⟩,(R Z2972 u62 62),(R (R Z4329 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4765 u72 72) u78 78) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1326 30),(R Z5861 u124 124),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2245 43),Z7464,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3412⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z5089 u78 78) u86 86),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1575,Z6638,Z1575,Z1575⟩,Z2476,Z3688⟩,⟨⟨Z579,(R (R Z5218 u86 86) u120 120),Z579,Z579⟩,⟨Z1884,(R (R Z6931 u16 16) u64 64),Z1884,Z1884⟩,(R u49 Z2682 49),(R (R Z4036 u72 72) u120 120)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5608 u96 96),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2057,Z7251,Z2057,Z2057⟩,(R Z3073 u64 64),Z4440⟩⟩,⟨⟨⟨Z88,(R Z4851 u72 72),Z88,Z88⟩,⟨(R u91 Z1389 91),Z6086,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2300 45),Z7608,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3464⟩,⟨⟨Z360,(R Z5121 u78 78),Z360,Z360⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6732 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2507 113),Z3761⟩,⟨⟨(R u45 Z622 45),(R (R Z5433 u86 86) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1939,Z7010,Z1939,Z1939⟩,(R Z2759 u62 62),(R Z4138 u78 78)⟩,⟨⟨(R Z1068 u23 23),(R (R Z5647 u120 120) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2086,(R (R Z7306 u16 16) u64 64),Z2086,Z2086⟩,(R u109 Z3151 109),(R Z4562 u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4913 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u91 Z1442 91),(R Z6270 u16 16),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2324 109),Z7759,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3521⟩,⟨⟨Z477,(R (R Z5151 u78 78) u96 96),Z477,Z477⟩,⟨Z1775,Z6842,Z1775,Z1775⟩,(R u49 Z2526 49),Z3830⟩,⟨⟨Z752,(R (R Z5461 u86 86) u124 124),Z752,Z752⟩,⟨Z1981,(R (R Z7054 u16 16) u83 83),Z1981,Z1981⟩,Z2846,(R (R Z4180 u78 78) u124 124)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(R Z5740 u124 124),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2199,(R Z7357 u16 16),Z2199,Z2199⟩,(R Z3234 u64 64),(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4741 u72 72) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1310,(R (R Z5776 u96 96) u124 124),Z1310,Z1310⟩,⟨(R u107 Z2232 107),Z7415,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3327⟩,⟨⟨Z244,(R Z5015 u96 96),Z244,Z244⟩,⟨(R u30 Z1521 30),Z6422,(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3654⟩,⟨⟨(R u43 Z530 43),(R (R Z5180 u78 78) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1856,(R Z6917 u16 16),Z1856,Z1856⟩,(R u113 Z2603 113),Z3886⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5491 u86 86) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2043,(R Z7175 u16 16),Z2043,Z2043⟩,(R u126 Z2990 126),(R Z4336 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4800 u72 72) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,Z5990,Z1341,Z1341⟩,⟨(R u43 Z2249 43),(R Z7478 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3434⟩,⟨⟨Z302,(R (R Z5094 u78 78) u86 86),Z302,Z302⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6660,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,Z2481,Z3712⟩,⟨⟨(R Z590 u16 16),(R Z5264 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1888,Z6942,Z1888,Z1888⟩,(R u113 Z2708 113),Z4056⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5612 u96 96),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2061,Z7280,Z2061,Z2061⟩,(R Z3078 u64 64),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4861 u72 72) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 (R Z1408 u83 83) 91),(R Z6106 u16 16),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨(R u45 Z2309 45),(R Z7622 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3489⟩,⟨⟨Z406,(R Z5126 u78 78),Z406,Z406⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6766 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2511 113),Z3773⟩,⟨⟨(R u109 Z659 109),(R Z5437 u86 86),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1956,(R Z7021 u64 64),Z1956,Z1956⟩,Z2787,(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u30 Z1100 30),(R Z5712 u96 96),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R (R Z2100 u72 72) u120 120),(R (R (R Z7319 u16 16) u64 64) u83 83),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,(R u126 Z3195 126),(R Z4572 u96 96)⟩⟩,⟨⟨⟨Z182,(R (R Z4918 u78 78) u124 124),Z182,Z182⟩,⟨(R u30 Z1467 30),(R Z6282 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2328 109),Z7818,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3555⟩,⟨⟨Z488,(R Z5158 u78 78),Z488,Z488⟩,⟨Z1782,Z6870,Z1782,Z1782⟩,(R u49 Z2530 49),Z3854⟩,⟨⟨Z773,(R (R Z5466 u86 86) u96 96),Z773,Z773⟩,⟨Z1988,(R Z7063 u16 16),Z1988,Z1988⟩,(R (R Z2865 u24 24) u64 64),(R Z4216 u96 96)⟩,⟨⟨(R u87 Z1194 87),(R Z5749 u120 120),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2204,(R Z7372 u16 16),Z2204,Z2204⟩,Z3238,(R Z4636 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4676,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z1281 91),(R Z5761 u96 96),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u43 Z2216 43),(R (R Z7382 u16 16) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3261⟩,⟨⟨(R u1 Z195 1),(R (R Z4956 u86 86) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1503,Z6298,Z1503,Z1503⟩,⟨(R u45 Z2334 45),(R Z7829 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3598⟩,⟨⟨Z501,(R Z5166 u78 78),Z501,Z501⟩,⟨(R u107 Z1818 107),(R Z6877 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2551 113),Z3862⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R Z5472 u86 86) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1994,Z7078,Z1994,Z1994⟩,(R u113 Z2934 113),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1318 30),(R (R Z5785 u96 96) u120 120),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2237 107),(R Z7422 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3359⟩,⟨⟨Z262,(R (R Z5058 u78 78) u86 86),Z262,Z262⟩,⟨(R u30 Z1530 30),Z6442,(R u30 Z1530 30),(R u30 Z1530 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3672⟩,⟨⟨(R u107 Z551 107),(R (R Z5189 u78 78) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1866,(R Z6924 u16 16),Z1866,Z1866⟩,Z2628,(R Z4008 u72 72)⟩,⟨⟨(R Z907 u20 20),(R Z5502 u86 86),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2049,(R Z7186 u16 16),Z2049,Z2049⟩,(R u107 Z3037 107),(R (R Z4360 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4809 u72 72) u86 86) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1353,(R Z6038 u16 16),Z1353,Z1353⟩,⟨(R u107 Z2270 107),(R Z7488 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3452⟩,⟨⟨(R u87 Z343 87),(R (R (R Z5099 u78 78) u86 86) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1614,Z6677,Z1614,Z1614⟩,(R u49 Z2490 49),Z3733⟩,⟨⟨Z603,(R (R Z5273 u96 96) u120 120),Z603,Z603⟩,⟨(R u45 Z1905 45),Z6966,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2719 113),(R Z4108 u120 120)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z5622 u124 124),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2066,(R Z7294 u16 16),Z2066,Z2066⟩,(R u126 (R u109 Z3137 109) 126),Z4536⟩⟩,⟨⟨⟨Z146,(R (R Z4867 u72 72) u96 96),Z146,Z146⟩,⟨Z1413,Z6210,Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z7632 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3500⟩,⟨⟨Z455,(R Z5142 u78 78),Z455,Z455⟩,⟨Z1756,Z6787,Z1756,Z1756⟩,(R u113 Z2517 113),Z3813⟩,⟨⟨(R u30 Z688 30),(R (R Z5454 u86 86) u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1967,(R Z7026 u64 64),Z1967,Z1967⟩,(R u87 Z2828 87),(R Z4164 u78 78)⟩,⟨⟨(R u30 Z1112 30),Z5720,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7327 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 (R Z3206 u94 94) 126),(R (R Z4578 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4700 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1287,(R Z5768 u96 96),Z1287,Z1287⟩,⟨(R u43 Z2224 43),(R Z7388 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R u65 Z225 65),(R Z4960 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1513 u94 94),Z6334,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2357 109),(R Z7839 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3618⟩,⟨⟨(R Z508 u78 78),(R Z5171 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u107 Z1830 107),Z6895,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2555 113),Z3875⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R Z5477 u86 86) u120 120),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z2018,Z7155,Z2018,Z2018⟩,Z2960,(R Z4320 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4762 u72 72) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1322,Z5838,Z1322,Z1322⟩,⟨(R u107 Z2241 107),Z7449,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3395⟩,⟨⟨Z272,(R Z5067 u78 78),Z272,Z272⟩,⟨(R u30 Z1540 30),Z6550,(R u30 Z1540 30),(R u30 Z1540 30)⟩,(R (R Z2458 u16 16) u64 64),Z3682⟩,⟨⟨Z565,(R Z5213 u86 86),Z565,Z565⟩,⟨Z1876,(R Z6928 u16 16),Z1876,Z1876⟩,(R u84 Z2664 84),(R (R Z4012 u72 72) u96 96)⟩,⟨⟨(R Z934 u86 86),(R Z5598 u96 96),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2054,(R Z7201 u64 64),Z2054,Z2054⟩,(R u107 (R u91 Z3045 91) 107),(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4828 u72 72) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1358 u94 94),Z6074,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z7563 u64 64) u83 83),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3460⟩,⟨⟨(R Z348 u72 72),(R Z5118 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1618 87),Z6725,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2499 49),Z3758⟩,⟨⟨Z616,Z5302,Z616,Z616⟩,⟨(R u109 Z1925 109),Z6995,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2731,(R (R Z4130 u78 78) u86 86)⟩,⟨⟨(R Z1063 u23 23),(R Z5639 u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2076,(R Z7302 u16 16),Z2076,Z2076⟩,(R u109 Z3145 109),(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4908 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1432,(R Z6242 u16 16),Z1432,Z1432⟩,⟨(R u109 Z2321 109),(R Z7747 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3506⟩,⟨⟨Z471,(R (R Z5148 u78 78) u96 96),Z471,Z471⟩,⟨Z1771,Z6812,Z1771,Z1771⟩,(R u49 Z2523 49),Z3827⟩,⟨⟨(R Z747 u16 16),(R Z5458 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1975,(R Z7033 u64 64),Z1975,Z1975⟩,(R u87 Z2833 87),(R (R Z4174 u78 78) u120 120)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z5733,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2176,(R Z7349 u16 16),Z2176,Z2176⟩,(R u126 (R Z3210 u94 94) 126),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4728 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1305,(R Z5773 u96 96),Z1305,Z1305⟩,⟨(R u107 Z2228 107),(R (R Z7394 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3320⟩,⟨⟨(R u65 Z232 65),(R Z5002 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1517 u94 94),(R Z6362 u83 83),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u126 (R u109 Z2363 109) 126),Z3641⟩,⟨⟨(R u43 Z519 43),(R (R Z5175 u78 78) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1849,Z6911,Z1849,Z1849⟩,Z2575,Z3883⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5485 u86 86) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2023,Z7164,Z2023,Z2023⟩,(R u126 Z2978 126),(R (R Z4330 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4767 u72 72) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1327,(R Z5966 u16 16),Z1327,Z1327⟩,⟨(R u43 Z2246 43),Z7468,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3417⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R Z5091 u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1576,(R Z6650 u64 64),Z1576,Z1576⟩,Z2478,Z3707⟩,⟨⟨(R Z586 u16 16),(R Z5237 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1885,Z6933,Z1885,Z1885⟩,(R u49 Z2688 49),(R (R Z4040 u72 72) u124 124)⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5609 u96 96),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2058,Z7255,Z2058,Z2058⟩,(R Z3074 u64 64),Z4452⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4853 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1390 91),Z6089,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2301 45),Z7612,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3465⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5122 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6742,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2508 113),Z3762⟩,⟨⟨(R u45 Z628 45),(R Z5434 u86 86),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1943,(R Z7015 u64 64),Z1943,Z1943⟩,(R u126 Z2768 126),(R Z4140 u78 78)⟩,⟨⟨(R u87 Z1082 87),(R Z5708 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z2096 u120 120),(R (R Z7307 u16 16) u83 83),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u126 Z3185 126),(R Z4564 u96 96)⟩⟩,⟨⟨⟨Z176,(R Z4914 u78 78),Z176,Z176⟩,⟨(R u91 (R u84 Z1447 84) 91),(R Z6272 u16 16),(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u109 Z2325 109),Z7803,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3522⟩,⟨⟨Z478,(R (R (R Z5153 u78 78) u96 96) u120 120),Z478,Z478⟩,⟨Z1778,Z6857,Z1778,Z1778⟩,(R u49 Z2527 49),Z3831⟩,⟨⟨Z753,(R Z5463 u86 86),Z753,Z753⟩,⟨Z1982,(R Z7060 u16 16),Z1982,Z1982⟩,Z2852,(R Z4188 u78 78)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),Z5742,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2201,(R Z7358 u16 16),Z2201,Z2201⟩,(R Z3235 u64 64),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4743 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1312 30),(R Z5778 u96 96),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2233 107),Z7417,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3339⟩,⟨⟨Z247,(R Z5016 u96 96),Z247,Z247⟩,⟨(R u30 Z1522 30),Z6428,(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3656⟩,⟨⟨(R u107 Z542 107),(R Z5182 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1858,(R (R Z6918 u16 16) u83 83),Z1858,Z1858⟩,(R u113 Z2604 113),(R Z3976 u72 72)⟩,⟨⟨Z883,(R Z5494 u86 86),Z883,Z883⟩,⟨Z2044,(R Z7178 u16 16),Z2044,Z2044⟩,(R u126 Z2991 126),(R Z4344 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4802 u72 72) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1342,Z6006,Z1342,Z1342⟩,⟨(R u43 Z2250 43),Z7479,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3436⟩,⟨⟨Z309,(R (R Z5095 u78 78) u86 86),Z309,Z309⟩,⟨(R u91 Z1610 91),Z6666,(R u91 Z1610 91),(R u91 Z1610 91)⟩,Z2482,Z3715⟩,⟨⟨(R Z591 u16 16),Z5267,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1889,Z6943,Z1889,Z1889⟩,(R u113 Z2712 113),Z4080⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5613 u96 96) u120 120),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2062,Z7281,Z2062,Z2062⟩,Z3105,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4862 u72 72) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1409 91),Z6118,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2310 45),Z7623,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3491⟩,⟨⟨(R u1 Z414 1),(R (R Z5138 u78 78) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1731,(R Z6773 u16 16),Z1731,Z1731⟩,(R u113 Z2512 113),Z3793⟩,⟨⟨(R u109 Z660 109),(R Z5438 u86 86),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1959,Z7022,Z1959,Z1959⟩,Z2789,(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z1102,(R (R Z5713 u96 96) u120 120),Z1102,Z1102⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z7321 u16 16),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,(R u126 Z3196 126),(R (R Z4573 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4920 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u30 Z1468 30),(R Z6286 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨Z2329,Z7819,Z2329,Z2329⟩,Z3559⟩,⟨⟨Z489,(R Z5159 u78 78),Z489,Z489⟩,⟨Z1784,Z6871,Z1784,Z1784⟩,(R u49 Z2531 49),Z3858⟩,⟨⟨Z774,(R (R Z5467 u86 86) u96 96),Z774,Z774⟩,⟨Z1989,(R Z7064 u16 16),Z1989,Z1989⟩,(R (R Z2866 u24 24) u64 64),Z4220⟩,⟨⟨(R u87 (R Z1200 u83 83) 87),(R Z5754 u96 96),(R u87 (R Z1200 u83 83) 87),(R u87 (R Z1200 u83 83) 87)⟩,⟨Z2206,(R Z7374 u16 16),Z2206,Z2206⟩,Z3242,(R Z4640 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4680 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1283 91),(R Z5762 u96 96),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2218 43),(R Z7383 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3262⟩,⟨⟨(R u1 Z200 1),(R Z4957 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1504,Z6322,Z1504,Z1504⟩,⟨(R u45 Z2336 45),Z7833,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3613⟩,⟨⟨Z505,(R Z5167 u78 78),Z505,Z505⟩,⟨(R u107 Z1819 107),(R Z6880 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2552 113),Z3863⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5473 u86 86),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1995,(R Z7081 u64 64),Z1995,Z1995⟩,Z2942,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4759 u72 72) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1319 30),(R (R Z5787 u96 96) u124 124),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2238 107),Z7434,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3372⟩,⟨⟨Z263,(R Z5060 u78 78),Z263,Z263⟩,⟨(R u30 Z1531 30),(R Z6446 u64 64),(R u30 Z1531 30),(R u30 Z1531 30)⟩,Z2435,Z3675⟩,⟨⟨(R u107 Z556 107),(R Z5209 u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1873,(R Z6925 u16 16),Z1873,Z1873⟩,Z2645,(R (R Z4009 u72 72) u96 96)⟩,⟨⟨Z908,(R (R (R Z5503 u86 86) u120 120) u124 124),Z908,Z908⟩,⟨Z2050,(R (R Z7187 u16 16) u64 64),Z2050,Z2050⟩,(R u107 (R u91 Z3041 91) 107),(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4810 u72 72) u86 86) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1354 u94 94),(R Z6039 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2272 107),(R Z7525 u83 83),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3454⟩,⟨⟨Z344,(R (R Z5101 u78 78) u86 86),Z344,Z344⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6698 u64 64),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u49 Z2491 49),Z3735⟩,⟨⟨Z612,(R Z5276 u96 96),Z612,Z612⟩,⟨Z1913,Z6967,Z1913,Z1913⟩,(R u113 Z2720 113),(R Z4112 u124 124)⟩,⟨⟨(R u84 Z1035 84),Z5626,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2067,(R Z7297 u16 16),Z2067,Z2067⟩,(R u126 (R u109 Z3139 109) 126),(R Z4540 u120 120)⟩⟩,⟨⟨⟨Z148,(R (R Z4879 u72 72) u120 120),Z148,Z148⟩,⟨Z1425,Z6218,Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z7695,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3501⟩,⟨⟨Z459,(R Z5143 u78 78),Z459,Z459⟩,⟨Z1768,Z6789,Z1768,Z1768⟩,(R u113 Z2520 113),Z3823⟩,⟨⟨(R Z693 u16 16),(R Z5455 u86 86),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1969,Z7027,Z1969,Z1969⟩,(R u87 Z2829 87),(R Z4166 u78 78)⟩,⟨⟨(R u30 Z1113 30),(R Z5721 u120 120),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7328 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 (R Z3207 u94 94) 126),(R (R Z4580 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1292 91),(R Z5769 u96 96),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2225 43),(R Z7389 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3317⟩,⟨⟨(R u65 Z226 65),(R (R Z4962 u86 86) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1514 u94 94),Z6338,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7841 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3620⟩,⟨⟨(R Z510 u78 78),(R Z5172 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1837,Z6897,Z1837,Z1837⟩,(R u113 Z2556 113),Z3880⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5478 u86 86) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2020,Z7158,Z2020,Z2020⟩,Z2962,(R Z4326 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4763 u72 72) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1324 30),(R Z5854 u124 124),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2243 43),Z7451,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3397⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z5069 u78 78) u120 120),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R (R u30 Z1542 30) u62 62),Z6554,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,(R (R Z2459 u16 16) u64 64),Z3683⟩,⟨⟨Z567,(R Z5214 u86 86),Z567,Z567⟩,⟨Z1877,(R Z6929 u16 16),Z1877,Z1877⟩,(R u84 Z2670 84),(R Z4016 u72 72)⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z5599,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z2055,(R Z7209 u83 83),Z2055,Z2055⟩,Z3054,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4832 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1359 u94 94),Z6077,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2294 u124 124),Z7593,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3462⟩,⟨⟨Z354,(R Z5119 u78 78),Z354,Z354⟩,⟨(R u30 Z1626 30),Z6727,(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u49 Z2505 49),Z3759⟩,⟨⟨Z617,(R Z5309 u120 120),Z617,Z617⟩,⟨(R u109 Z1930 109),Z6996,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2734,(R (R Z4131 u78 78) u86 86)⟩,⟨⟨(R Z1064 u23 23),(R Z5640 u124 124),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2077,(R Z7303 u16 16),Z2077,Z2077⟩,(R u109 Z3147 109),(R Z4558 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4911 u78 78) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1434 u20 20) u27 27),(R Z6254 u16 16),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u109 Z2322 109),Z7748,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3517⟩,⟨⟨Z472,(R (R Z5149 u78 78) u96 96),Z472,Z472⟩,⟨Z1772,Z6814,Z1772,Z1772⟩,(R u49 Z2524 49),Z3828⟩,⟨⟨(R Z748 u16 16),(R Z5459 u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1976,(R Z7035 u64 64),Z1976,Z1976⟩,(R Z2834 u120 120),(R (R Z4176 u78 78) u120 120)⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R Z5734 u120 120),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2177,(R (R Z7352 u16 16) u64 64),Z2177,Z2177⟩,Z3211,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4733 u72 72) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R Z5774 u96 96),Z1307,Z1307⟩,⟨(R u107 Z2229 107),(R (R Z7396 u16 16) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3322⟩,⟨⟨(R u65 Z237 65),Z5006,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1518,Z6406,Z1518,Z1518⟩,(R u45 (R u43 Z2383 43) 45),Z3652⟩,⟨⟨(R u43 Z521 43),(R Z5177 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1850,Z6912,Z1850,Z1850⟩,(R u49 Z2579 49),Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5487 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2032,(R Z7166 u64 64),Z2032,Z2032⟩,(R u126 Z2979 126),(R (R Z4331 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4769 u72 72) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1336,Z5970,Z1336,Z1336⟩,⟨(R u43 Z2247 43),Z7474,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3432⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z5092 u78 78) u86 86) u96 96),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1582,Z6654,Z1582,Z1582⟩,Z2479,Z3708⟩,⟨⟨(R Z587 u16 16),Z5241,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1886,Z6940,Z1886,Z1886⟩,(R u49 Z2694 49),(R Z4048 u72 72)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z5610 u96 96),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2059,Z7272,Z2059,Z2059⟩,(R Z3075 u64 64),(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4859 u72 72) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1398 91),Z6094,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u45 Z2306 45),Z7618,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3467⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5123 u78 78) u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6745,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2509 113),Z3763⟩,⟨⟨(R u45 Z634 45),(R Z5435 u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1950,Z7016,Z1950,Z1950⟩,(R u126 Z2777 126),(R Z4146 u78 78)⟩,⟨⟨(R u87 Z1083 87),(R Z5710 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R (R Z2098 u72 72) u120 120),(R (R Z7314 u16 16) u83 83),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,(R u126 Z3186 126),(R Z4566 u96 96)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4915 u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1453 84),(R Z6274 u16 16),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2326 109),Z7805,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3528⟩,⟨⟨Z480,(R (R (R Z5154 u78 78) u96 96) u124 124),Z480,Z480⟩,⟨Z1780,Z6863,Z1780,Z1780⟩,(R u49 Z2528 49),Z3842⟩,⟨⟨Z758,(R (R Z5464 u86 86) u96 96),Z758,Z758⟩,⟨Z1985,(R Z7061 u16 16),Z1985,Z1985⟩,(R Z2861 u64 64),Z4204⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(R Z5743 u120 120),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2202,(R Z7360 u16 16),Z2202,Z2202⟩,(R Z3236 u64 64),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4753 u72 72) u78 78) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1313 30),(R (R Z5779 u96 96) u120 120),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2234 107),Z7418,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3351⟩,⟨⟨Z249,(R (R Z5017 u96 96) u120 120),Z249,Z249⟩,⟨(R u30 Z1524 30),Z6430,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R u109 (R u107 Z2409 107) 109),Z3658⟩,⟨⟨(R u107 Z545 107),(R (R Z5183 u78 78) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1859,(R Z6919 u16 16),Z1859,Z1859⟩,(R u113 Z2612 113),(R (R Z3979 u72 72) u78 78)⟩,⟨⟨(R Z904 u20 20),(R (R Z5495 u86 86) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z2046,(R Z7183 u16 16),Z2046,Z2046⟩,(R Z2996 u124 124),(R Z4348 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4803 u72 72) u86 86) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1343,Z6008,Z1343,Z1343⟩,⟨(R u43 Z2251 43),(R Z7482 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3437⟩,⟨⟨(R u87 Z340 87),(R (R Z5096 u78 78) u86 86),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1611 91),(R Z6670 u64 64),(R u91 Z1611 91),(R u91 Z1611 91)⟩,Z2483,Z3716⟩,⟨⟨Z592,(R Z5269 u96 96),Z592,Z592⟩,⟨Z1890,(R Z6945 u64 64),Z1890,Z1890⟩,(R u113 Z2713 113),(R Z4082 u96 96)⟩,⟨⟨(R u84 Z1031 84),(R (R Z5614 u96 96) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2063,(R Z7282 u64 64),Z2063,Z2063⟩,(R u45 Z3119 45),Z4520⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4863 u72 72) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 (R Z1410 u83 83) 91),(R Z6170 u16 16),(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨(R u45 Z2311 45),(R Z7626 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3493⟩,⟨⟨(R u65 Z437 65),(R Z5139 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1742,(R Z6775 u16 16),Z1742,Z1742⟩,(R u113 Z2513 113),Z3794⟩,⟨⟨(R u109 Z663 109),(R (R Z5439 u86 86) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1962,Z7023,Z1962,Z1962⟩,Z2792,(R Z4156 u78 78)⟩,⟨⟨(R u30 Z1103 30),(R (R Z5714 u96 96) u124 124),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7322 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z3198 126),(R (R Z4574 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4922 u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u30 Z1471 30),(R (R Z6290 u16 16) u64 64),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2330 45),(R Z7822 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3560⟩,⟨⟨Z495,(R Z5160 u78 78),Z495,Z495⟩,⟨(R u43 Z1789 43),Z6872,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2532 49),Z3859⟩,⟨⟨Z775,(R (R Z5468 u86 86) u96 96),Z775,Z775⟩,⟨Z1990,(R Z7065 u16 16),Z1990,Z1990⟩,(R u49 Z2902 49),Z4224⟩,⟨⟨(R Z1275 u27 27),(R Z5755 u96 96),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2212 43),(R (R Z7376 u16 16) u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3246,Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z1284 91),(R Z5763 u96 96),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 Z2222 43),(R Z7384 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3263⟩,⟨⟨(R u1 Z206 1),(R Z4958 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1509,Z6326,Z1509,Z1509⟩,⟨(R u45 Z2338 45),Z7834,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3614⟩,⟨⟨(R Z506 u78 78),(R (R Z5168 u78 78) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u107 Z1827 107),(R Z6885 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2553 113),Z3866⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z5474 u86 86),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1996,Z7103,Z1996,Z1996⟩,Z2946,Z4252⟩⟩,⟨⟨⟨Z35,(R (R Z4760 u72 72) u78 78),Z35,Z35⟩,⟨(R u30 Z1320 30),Z5802,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2239 107),Z7442,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3375⟩,⟨⟨Z267,(R Z5065 u78 78),Z267,Z267⟩,⟨(R u30 Z1533 30),Z6542,(R u30 Z1533 30),(R u30 Z1533 30)⟩,(R Z2456 u64 64),Z3679⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5211 u86 86),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1874,(R Z6926 u16 16),Z1874,Z1874⟩,(R Z2651 u20 20),(R (R Z4010 u72 72) u96 96)⟩,⟨⟨(R u84 Z923 84),(R (R Z5505 u86 86) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z2051,Z7192,Z2051,Z2051⟩,(R u107 Z3042 107),(R Z4368 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4812 u72 72) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1355 u94 94),Z6042,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2273 107),(R Z7552 u83 83),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3455⟩,⟨⟨(R u87 Z345 87),(R Z5116 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6715 u16 16),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u49 Z2495 49),Z3739⟩,⟨⟨Z614,Z5298,Z614,Z614⟩,⟨(R u109 Z1918 109),Z6968,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2725 113),(R Z4124 u78 78)⟩,⟨⟨(R u84 (R Z1039 u83 83) 84),Z5632,(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨Z2068,(R Z7300 u16 16),Z2068,Z2068⟩,(R u126 (R u109 Z3141 109) 126),(R Z4544 u124 124)⟩⟩,⟨⟨⟨Z154,(R (R Z4880 u72 72) u124 124),Z154,Z154⟩,⟨Z1426,(R Z6234 u16 16),Z1426,Z1426⟩,⟨(R u109 Z2317 109),(R Z7732 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3503⟩,⟨⟨Z466,(R (R Z5144 u78 78) u120 120),Z466,Z466⟩,⟨Z1769,(R Z6792 u64 64),Z1769,Z1769⟩,(R u113 Z2521 113),Z3825⟩,⟨⟨Z724,(R Z5456 u86 86),Z724,Z724⟩,⟨Z1972,(R Z7030 u64 64),Z1972,Z1972⟩,(R u87 Z2831 87),(R Z4168 u78 78)⟩,⟨⟨(R u30 Z1115 30),Z5726,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2155,(R Z7330 u16 16),Z2155,Z2155⟩,(R u126 (R Z3208 u94 94) 126),(R Z4588 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4712 u120 120) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1293 91),(R (R Z5770 u96 96) u120 120),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u107 Z2226 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3318⟩,⟨⟨(R u65 Z227 65),(R Z4965 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1515 u94 94),(R Z6346 u64 64),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2360 109),(R Z7845 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3633⟩,⟨⟨(R Z511 u78 78),(R Z5173 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1841,(R Z6900 u64 64),Z1841,Z1841⟩,(R u113 Z2557 113),Z3881⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5480 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2021,Z7159,Z2021,Z2021⟩,(R Z2968 u62 62),(R Z4328 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4764 u72 72) u78 78) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1325 30),Z5856,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2244 43),(R Z7452 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3399⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5072 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1572,Z6630,Z1572,Z1572⟩,(R (R Z2460 u16 16) u64 64),Z3684⟩,⟨⟨Z573,(R Z5216 u86 86),Z573,Z573⟩,⟨Z1879,(R Z6930 u16 16),Z1879,Z1879⟩,(R (R Z2675 u120 120) u124 124),(R Z4032 u72 72)⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z5605 u124 124),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z2056,(R Z7247 u64 64),Z2056,Z2056⟩,Z3067,(R Z4432 u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z4849 u72 72) u96 96),Z87,Z87⟩,⟨(R u91 Z1387 91),Z6078,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u45 Z2299 45),(R Z7596 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3463⟩,⟨⟨Z357,(R Z5120 u78 78),Z357,Z357⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6730 u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u113 Z2506 113),Z3760⟩,⟨⟨Z618,(R Z5432 u86 86),Z618,Z618⟩,⟨(R u109 Z1931 109),(R Z7000 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2750,(R (R Z4132 u78 78) u86 86)⟩,⟨⟨(R Z1065 u23 23),Z5642,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2080,(R Z7305 u16 16),Z2080,Z2080⟩,(R u109 Z3150 109),(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4912 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u91 (R u84 Z1441 84) 91),(R Z6266 u16 16),(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨(R u109 Z2323 109),Z7756,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3519⟩,⟨⟨Z475,(R (R Z5150 u78 78) u96 96),Z475,Z475⟩,⟨Z1774,Z6833,Z1774,Z1774⟩,(R u49 Z2525 49),Z3829⟩,⟨⟨(R Z749 u16 16),(R (R Z5460 u86 86) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1979,(R Z7036 u64 64),Z1979,Z1979⟩,Z2841,(R (R Z4178 u78 78) u124 124)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z5738,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2178,(R Z7354 u16 16),Z2178,Z2178⟩,(R Z3232 u64 64),(R Z4608 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4736 u72 72) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1308 30),(R (R Z5775 u96 96) u120 120),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2230 107),Z7413,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3325⟩,⟨⟨(R u65 Z239 65),(R Z5014 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1520 30),Z6410,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3653⟩,⟨⟨(R u43 Z525 43),(R (R Z5179 u78 78) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1853,(R Z6916 u64 64),Z1853,Z1853⟩,(R u49 Z2588 49),Z3885⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5488 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2035,(R Z7173 u16 16),Z2035,Z2035⟩,(R u126 Z2989 126),(R (R Z4332 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4774 u72 72) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1337,Z5978,Z1337,Z1337⟩,⟨(R u43 Z2248 43),Z7475,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3433⟩,⟨⟨Z300,(R (R Z5093 u78 78) u86 86),Z300,Z300⟩,⟨Z1588,Z6658,Z1588,Z1588⟩,Z2480,Z3710⟩,⟨⟨(R Z588 u16 16),Z5262,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1887,Z6941,Z1887,Z1887⟩,(R u49 Z2700 49),(R Z4052 u78 78)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z5611 u96 96),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z2060,Z7278,Z2060,Z2060⟩,(R Z3077 u64 64),Z4468⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4860 u72 72) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 (R Z1407 u83 83) 91),(R Z6098 u64 64),(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨(R u45 Z2307 45),Z7619,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3488⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5124 u78 78) u124 124),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6758,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2510 113),Z3764⟩,⟨⟨(R u109 Z657 109),(R Z5436 u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1955,Z7017,Z1955,Z1955⟩,(R (R Z2783 u86 86) u120 120),(R Z4148 u78 78)⟩,⟨⟨(R Z1093 u86 86),(R Z5711 u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R (R Z2099 u72 72) u120 120),(R (R Z7316 u16 16) u83 83),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,(R u126 Z3189 126),(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4917 u78 78) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1466,(R Z6278 u16 16),Z1466,Z1466⟩,⟨(R u109 Z2327 109),(R Z7816 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3553⟩,⟨⟨Z483,(R (R Z5156 u78 78) u96 96),Z483,Z483⟩,⟨Z1781,Z6869,Z1781,Z1781⟩,(R u49 Z2529 49),Z3843⟩,⟨⟨Z772,(R (R Z5465 u86 86) u96 96),Z772,Z772⟩,⟨Z1986,(R Z7062 u16 16),Z1986,Z1986⟩,(R (R Z2864 u24 24) u64 64),Z4212⟩,⟨⟨(R u87 Z1190 87),Z5746,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2203,(R (R Z7361 u16 16) u64 64),Z2203,Z2203⟩,Z3237,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4755 u72 72) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 Z1314 30),(R (R Z5780 u96 96) u124 124),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2235 107),Z7419,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3352⟩,⟨⟨Z258,Z5023,Z258,Z258⟩,⟨(R u30 Z1525 30),Z6434,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u109 (R u107 Z2419 107) 109),Z3660⟩,⟨⟨(R u107 Z547 107),(R (R Z5184 u78 78) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1862,(R Z6921 u16 16),Z1862,Z1862⟩,(R u113 Z2613 113),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R Z905 u20 20),(R (R Z5496 u86 86) u124 124),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z2047,(R Z7184 u16 16),Z2047,Z2047⟩,Z2999,(R Z4352 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4804 u72 72) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1348,Z6014,Z1348,Z1348⟩,⟨(R u43 Z2252 43),Z7483,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3439⟩,⟨⟨Z341,(R (R Z5097 u78 78) u86 86),Z341,Z341⟩,⟨(R u87 Z1612 87),(R Z6672 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2484,Z3719⟩,⟨⟨Z596,(R Z5270 u96 96),Z596,Z596⟩,⟨(R u45 Z1892 45),(R (R Z6958 u64 64) u83 83),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2714 113),(R Z4084 u96 96)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z5616 u96 96),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z2064,Z7283,Z2064,Z2064⟩,(R u45 Z3121 45),Z4524⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R (R Z4864 u72 72) u96 96) u120 120),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u91 (R Z1411 u83 83) 91),Z6182,(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨(R u45 Z2312 45),Z7627,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3496⟩,⟨⟨(R u65 Z440 65),(R Z5140 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1754,(R (R Z6778 u16 16) u64 64),Z1754,Z1754⟩,(R u113 Z2515 113),Z3799⟩,⟨⟨(R u109 Z664 109),(R (R Z5440 u86 86) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1964,Z7024,Z1964,Z1964⟩,Z2795,(R Z4158 u78 78)⟩,⟨⟨(R u30 Z1104 30),(R Z5716 u96 96),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z3201 126),(R (R Z4575 u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4953 u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1477,(R (R Z6292 u16 16) u64 64),Z1477,Z1477⟩,⟨(R u45 Z2331 45),Z7825,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3581⟩,⟨⟨Z499,(R (R Z5161 u78 78) u120 120),Z499,Z499⟩,⟨(R u43 Z1802 43),(R Z6873 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2549 113),Z3860⟩,⟨⟨Z776,(R (R (R Z5469 u86 86) u96 96) u120 120),Z776,Z776⟩,⟨Z1991,(R (R Z7067 u16 16) u64 64),Z1991,Z1991⟩,(R u113 Z2921 113),Z4232⟩,⟨⟨(R Z1276 u27 27),(R Z5756 u96 96),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2213 43),(R Z7378 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3258,Z4656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23916 ok23916)
