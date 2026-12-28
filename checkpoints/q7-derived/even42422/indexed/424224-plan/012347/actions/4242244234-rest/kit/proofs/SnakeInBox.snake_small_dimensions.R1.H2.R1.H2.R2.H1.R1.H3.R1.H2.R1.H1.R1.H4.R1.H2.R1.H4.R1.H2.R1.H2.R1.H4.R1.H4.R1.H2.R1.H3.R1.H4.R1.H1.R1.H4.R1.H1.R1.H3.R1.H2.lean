import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34246 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203057) (lf 3589) (lf 3589)) (node (lf 49633957) (lf 27688737816) (lf 49633957) (lf 49633957)) (node (lf 11687544482993220) (lf 11980288056364) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 65919723) (lf 8599298724896776) (lf 65919723) (lf 65919723))) (node (node (lf 13764332424324) (lf 202083) (lf 13764332424324) (lf 13764332424324)) (node (lf 32262677166) (lf 54041652) (lf 32262677166) (lf 32262677166)) (node (lf 16522794080456) (lf 28486707252) (lf 16522794080456) (lf 16522794080456)) (node (lf 15195757137) (lf 7329778860313636) (lf 15195757137) (lf 15195757137))) (node (node (lf 48050839) (lf 48842298) (lf 48050839) (lf 48050839)) (node (lf 8809037429298330) (lf 7892177451498520) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 63003) (lf 15420575760460) (lf 63003) (lf 63003)) (node (lf 13097123361892404) (lf 7330466860392490) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 15691169481860) (lf 12530341407790) (lf 15691169481860) (lf 15691169481860)) (node (lf 100933) (lf 16513910204446) (lf 100933) (lf 100933)) (node (lf 124611) (lf 16246162642992) (lf 124611) (lf 124611)) (node (lf 66973423) (lf 9023992073611324) (lf 66973423) (lf 66973423)))) (node (node (node (lf 83603) (lf 220475) (lf 83603) (lf 83603)) (node (lf 10633245968061454) (lf 28495620126) (lf 10633245968061454) (lf 10633245968061454)) (node (lf 62241485) (lf 17477865633836) (lf 62241485) (lf 62241485)) (node (lf 14656248365) (lf 6626775655276558) (lf 14656248365) (lf 14656248365))) (node (node (lf 53302923) (lf 205711) (lf 53302923) (lf 53302923)) (node (lf 7126927893) (lf 25818595386) (lf 7126927893) (lf 7126927893)) (node (lf 8600134121530516) (lf 14043233425462) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 15194169905) (lf 8174890991509540) (lf 15194169905) (lf 15194169905))) (node (node (lf 15482395) (lf 58803808) (lf 15482395) (lf 15482395)) (node (lf 50690747) (lf 11840183621656) (lf 50690747) (lf 50690747)) (node (lf 113245) (lf 15349711927304) (lf 113245) (lf 113245)) (node (lf 66973367) (lf 9023439901874218) (lf 66973367) (lf 66973367))) (node (node (lf 5513169417) (lf 51181620) (lf 5513169417) (lf 5513169417)) (node (lf 27041351) (lf 15414401744926) (lf 27041351) (lf 27041351)) (node (lf 64344805) (lf 16246165788732) (lf 64344805) (lf 64344805)) (lf 34560926401))) (node (node (node (lf 100997) (lf 211277) (lf 100997) (lf 100997)) (node (lf 62742187) (lf 62971944) (lf 62742187) (lf 62742187)) (node (lf 8389164252632262) (lf 8950048037044270) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16524543891628) (lf 6625951826855956) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 27829018247) (lf 212349) (lf 27829018247) (lf 27829018247)) (node (lf 48064167) (lf 34141699136) (lf 48064167) (lf 48064167)) (node (lf 108231) (lf 8953348182564922) (lf 108231) (lf 108231)) (node (lf 32408720081) (lf 9020140561659940) (lf 32408720081) (lf 32408720081))) (node (node (lf 29577262228) (lf 21917362200) (lf 29577262228) (lf 29577262228)) (node (lf 66942647) (lf 7472301445513240) (lf 66942647) (lf 66942647)) (node (lf 48671) (lf 14523474927652) (lf 48671) (lf 48671)) (node (lf 17625267687640) (lf 8388197859500080) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 25144679083) (lf 25812596800) (lf 25144679083) (lf 25144679083)) (node (lf 27030030985) (lf 30089963560) (lf 27030030985) (lf 27030030985)) (node (lf 27037223) (lf 6203737748031496) (lf 27037223) (lf 27037223)) (lf 208137))) (node (node (node (lf 43851399) (lf 221525) (lf 43851399) (lf 43851399)) (node (lf 15183667757) (lf 24473267246) (lf 15183667757) (lf 15183667757)) (node (lf 11829656495364168) (lf 14593515615284) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 32409243343) (lf 8597101312237588) (lf 32409243343) (lf 32409243343))) (node (node (lf 9714463336047620) (lf 51195928) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 11052023936472090) (lf 32266313806) (lf 11052023936472090) (lf 11052023936472090)) (node (lf 59093717) (lf 8459668263321664) (lf 59093717) (lf 59093717)) (node (lf 30729779) (lf 8597103728156710) (lf 30729779) (lf 30729779))) (node (node (lf 26147) (lf 26213896222) (lf 26147) (lf 26147)) (node (lf 33849917) (lf 8953343619162136) (lf 33849917) (lf 33849917)) (node (lf 54887) (lf 15348110221354) (lf 54887) (lf 54887)) (node (lf 16807942717) (lf 8317006091683900) (lf 16807942717) (lf 16807942717))) (node (node (lf 14642600485) (lf 17484863044704) (lf 14642600485) (lf 14642600485)) (node (lf 8177645701662856) (lf 14045636759592) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12674084653010984) (lf 7330462296989704) (lf 12674084653010984) (lf 12674084653010984)) (lf 197927)))) (node (node (node (node (lf 69253) (lf 219445) (lf 69253) (lf 69253)) (node (lf 89647) (lf 39909400) (lf 89647) (lf 89647)) (node (lf 11688645606021700) (lf 23117981740) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62772939) (lf 6624851509913614) (lf 62772939) (lf 62772939))) (node (node (lf 26883461764) (lf 201065) (lf 26883461764) (lf 26883461764)) (node (lf 15450532403) (lf 63540) (lf 15450532403) (lf 15450532403)) (node (lf 109267) (lf 17484844941364) (lf 109267) (lf 109267)) (node (lf 15195755057) (lf 6204153822991396) (lf 15195755057) (lf 15195755057))) (node (node (lf 48053911) (lf 50415168) (lf 48053911) (lf 48053911)) (node (lf 16794286651) (lf 12527360036888) (lf 16794286651) (lf 16794286651)) (node (lf 128733) (lf 15421649502292) (lf 128733) (lf 128733)) (node (lf 126583) (lf 9019316733239338) (lf 126583) (lf 126583))) (node (node (lf 5299825684777029154) (lf 16516071088174) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5840189336935760900) (lf 7190414955148318) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 117349) (lf 17620552187952) (lf 117349) (lf 117349)) (node (lf 17347443297) (lf 8390129521055848) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 5509637) (lf 213313) (lf 5509637) (lf 5509637)) (node (lf 23802500751) (lf 34132786206) (lf 23802500751) (lf 23802500751)) (node (lf 14919441935) (lf 16516057688110) (lf 14919441935) (lf 14919441935)) (node (lf 6561189211801688108) (lf 7331287736023054) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 105093) (lf 215409) (lf 105093) (lf 105093)) (node (lf 15719492133) (lf 28502960186) (lf 15719492133) (lf 15719492133)) (node (lf 45591) (lf 17479207811126) (lf 45591) (lf 45591)) (node (lf 6633810030940430384) (lf 9019315927932964) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 79499) (lf 62971971) (lf 79499) (lf 79499)) (node (lf 50689719) (lf 8456226920750104) (lf 50689719) (lf 50689719)) (node (lf 24422989) (lf 15346492262414) (lf 24422989) (lf 24422989)) (node (lf 126709) (lf 8315767530480688) (lf 126709) (lf 126709))) (node (node (lf 14103629321) (lf 14043243649078) (lf 14103629321) (lf 14103629321)) (node (lf 60661447) (lf 23367539752) (lf 60661447) (lf 60661447)) (node (lf 62245573) (lf 17617452580412) (lf 62245573) (lf 62245573)) (lf 34557248193))) (node (node (node (lf 69127) (lf 210255) (lf 69127) (lf 69127)) (node (lf 32123997839) (lf 45115436) (lf 32123997839) (lf 32123997839)) (node (lf 8389164117101710) (lf 7895478939196462) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17075330607) (lf 8596276678510612) (lf 17075330607) (lf 17075330607))) (node (node (lf 14179603649670) (lf 219517) (lf 14179603649670) (lf 14179603649670)) (node (lf 93847) (lf 30117249096) (lf 93847) (lf 93847)) (node (lf 126687) (lf 8458018995867712) (lf 126687) (lf 126687)) (node (lf 32408707761) (lf 8319476771639332) (lf 32408707761) (lf 32408707761))) (node (node (lf 41760399) (lf 13770107686936) (lf 41760399) (lf 41760399)) (node (lf 48062111) (lf 7895063669542936) (lf 48062111) (lf 48062111)) (node (lf 114335) (lf 15349719267364) (lf 114335) (lf 114335)) (node (lf 33355379) (lf 8601228238968880) (lf 33355379) (lf 33355379))) (node (node (lf 8245948290520738) (lf 26894727240) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 28104297097) (lf 14043220831272) (lf 28104297097) (lf 28104297097)) (node (lf 61197991) (lf 8385168833792008) (lf 61197991) (lf 61197991)) (lf 214297))) (node (node (node (lf 6977933276680327) (lf 218455) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10703752285149224) (lf 27426068526) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 30253883081) (lf 14044563013684) (lf 30253883081) (lf 30253883081)) (node (lf 32409231023) (lf 8597238751192084) (lf 32409231023) (lf 32409231023))) (node (node (lf 55913107) (lf 34344) (lf 55913107) (lf 55913107)) (node (lf 49641139) (lf 32267886676) (lf 49641139) (lf 49641139)) (node (lf 59093705) (lf 8953348987871296) (lf 59093705) (lf 59093705)) (node (lf 64874163) (lf 7331290957248550) (lf 64874163) (lf 64874163))) (node (node (lf 91811) (lf 15419376713758) (lf 91811) (lf 91811)) (node (lf 50690737) (lf 6415396690745374) (lf 50690737) (lf 50690737)) (node (lf 118501) (lf 14526160865322) (lf 118501) (lf 118501)) (node (lf 6849983639568037948) (lf 8317830725410876) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 23801976485) (lf 34134097020) (lf 23801976485) (lf 23801976485)) (node (lf 28089931) (lf 17482160576552) (lf 28089931) (lf 28089931)) (node (lf 61198025) (lf 9019449608791048) (lf 61198025) (lf 61198025)) (lf 208167)))) (node (node (node (node (lf 99973) (lf 214327) (lf 99973) (lf 99973)) (node (lf 6589009423) (lf 23395327006) (lf 6589009423) (lf 6589009423)) (node (lf 62233291) (lf 7894104281216044) (lf 62233291) (lf 62233291)) (node (lf 8812479994762410) (lf 9018488341415950) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 73355) (lf 199021) (lf 73355) (lf 73355)) (node (lf 12806297306258) (lf 26891292726) (lf 12806297306258) (lf 12806297306258)) (node (lf 109141) (lf 7894105623393334) (lf 109141) (lf 109141)) (node (lf 17343765097) (lf 8174478674646052) (lf 17343765097) (lf 17343765097))) (node (node (lf 9857674860046344) (lf 52528712) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8740170285) (lf 15413589069848) (lf 8740170285) (lf 8740170285)) (node (lf 114331) (lf 16522771751008) (lf 114331) (lf 114331)) (node (lf 31247927) (lf 8175716430542890) (lf 31247927) (lf 31247927))) (node (node (lf 24607805063) (lf 26220194868) (lf 24607805063) (lf 24607805063)) (node (lf 30791801541) (lf 7050089782607902) (lf 30791801541) (lf 30791801541)) (node (lf 27576869) (lf 17620552712242) (lf 27576869) (lf 27576869)) (lf 17347428929))) (node (node (node (lf 18098693) (lf 198981) (lf 18098693) (lf 18098693)) (node (lf 32124526247) (lf 47737896) (lf 32124526247) (lf 32124526247)) (node (lf 6020685853485730830) (lf 6768204634420270) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32408718029) (lf 8597925140658190) (lf 32408718029) (lf 32408718029))) (node (node (lf 10615537167) (lf 202101) (lf 10615537167) (lf 10615537167)) (node (lf 10844766129644564) (lf 34140126266) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 36375) (lf 8457468434743354) (lf 36375) (lf 36375)) (node (lf 32409246385) (lf 8597240898675748) (lf 32409246385) (lf 32409246385))) (node (node (lf 49102491) (lf 99964) (lf 49102491) (lf 49102491)) (node (lf 50687663) (lf 16513104898072) (lf 50687663) (lf 50687663)) (node (lf 59095757) (lf 14521860114452) (lf 59095757) (lf 59095757)) (node (lf 67496665) (lf 7331292299425840) (lf 67496665) (lf 67496665))) (node (node (lf 14105727497) (lf 24470419510) (lf 14105727497) (lf 14105727497)) (node (lf 102985) (lf 14591904996392) (lf 102985) (lf 102985)) (node (lf 60132005) (lf 16386429344872) (lf 60132005) (lf 60132005)) (lf 203659))) (node (node (node (lf 18616839) (lf 221519) (lf 18616839) (lf 18616839)) (node (lf 6589012521) (lf 26888671276) (lf 6589012521) (lf 6589012521)) (node (lf 15187877453) (lf 8459665847402542) (lf 15187877453) (lf 15187877453)) (node (lf 6597710796861000782) (lf 9018626585676820) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 13380115) (lf 213375) (lf 13380115) (lf 13380115)) (node (lf 48064167) (lf 27702369356) (lf 48064167) (lf 48064167)) (node (lf 126615) (lf 8458293873776704) (lf 126615) (lf 126615)) (node (lf 34557239985) (lf 9023439096567844) (lf 34557239985) (lf 34557239985))) (node (node (lf 25443865) (lf 14594741413912) (lf 25443865) (lf 25443865)) (node (lf 13219151830174) (lf 8458288505067544) (lf 13219151830174) (lf 13219151830174)) (node (lf 34553049809) (lf 16247770109988) (lf 34553049809) (lf 34553049809)) (node (lf 66975419) (lf 7331292567861298) (lf 66975419) (lf 66975419))) (node (node (lf 88621) (lf 16521171361876) (lf 88621) (lf 88621)) (node (lf 29180138121) (lf 15418152481832) (lf 29180138121) (lf 29180138121)) (node (lf 8671741968485542) (lf 7329775102217224) (lf 8671741968485542) (lf 8671741968485542)) (lf 218399))) (node (node (node (lf 9293625257364484) (lf 211297) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 25950510765) (lf 32257925166) (lf 25950510765) (lf 25950510765)) (node (lf 32401365705) (lf 25802342452) (lf 32401365705) (lf 32401365705)) (node (lf 8953355324476590) (lf 8175713477752852) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 14588969297028) (lf 45647406) (lf 14588969297028) (lf 14588969297028)) (node (lf 25416263323) (lf 58783840) (lf 25416263323) (lf 25416263323)) (node (lf 56988313) (lf 8458294947518536) (lf 56988313) (lf 56988313)) (node (lf 16807945813) (lf 8597928361883686) (lf 16807945813) (lf 16807945813))) (node (node (lf 5263726381306497570) (lf 28496930856) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 67470013) (lf 7893140329486366) (lf 67470013) (lf 67470013)) (node (lf 117411) (lf 16247771682858) (lf 117411) (lf 117411)) (node (lf 13449243308649566) (lf 8319479992864828) (lf 13449243308649566) (lf 13449243308649566))) (node (node (lf 31855040165) (lf 23125317656) (lf 31855040165) (lf 31855040165)) (node (lf 54367883) (lf 16521157978152) (lf 54367883) (lf 54367883)) (node (lf 63296201) (lf 8316449356544008) (lf 63296201) (lf 63296201)) (lf 207147)))) (node (node (node (node (lf 99975) (lf 212283) (lf 99975) (lf 99975)) (node (lf 14910510631) (lf 25811255326) (lf 14910510631) (lf 14910510631)) (node (lf 62235341) (lf 7895890987624492) (lf 62235341) (lf 62235341)) (node (lf 14657821229) (lf 8314938333350926) (lf 14657821229) (lf 14657821229))) (node (node (lf 40705675) (lf 209261) (lf 40705675) (lf 40705675)) (node (lf 8527424342803602) (lf 30112530486) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6128983214411523092) (lf 8457467897872438) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17343765041) (lf 9018903611069476) (lf 17343765041) (lf 17343765041))) (node (node (lf 56963733) (lf 54041667) (lf 56963733) (lf 56963733)) (node (lf 11122667829094444) (lf 11840164747288) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 128715) (lf 28364553770) (lf 128715) (lf 128715)) (node (lf 126647) (lf 8317828309491754) (lf 126647) (lf 126647))) (node (node (lf 15828877395078) (lf 30107549748) (lf 15828877395078) (lf 15828877395078)) (node (lf 8036632260609156) (lf 13215378472990) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30722629) (lf 14527776202812) (lf 30722629) (lf 30722629)) (lf 17343758913))) (node (node (node (lf 43324037) (lf 209221) (lf 43324037) (lf 43324037)) (node (lf 45962919) (lf 53516328) (lf 45962919) (lf 45962919)) (node (lf 28105870991) (lf 7472304398303278) (lf 28105870991) (lf 28105870991)) (node (lf 16524545476780) (lf 8390117441460238) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 27824823947) (lf 215971) (lf 27824823947) (lf 27824823947)) (node (lf 21318889923622) (lf 28504533056) (lf 21318889923622) (lf 21318889923622)) (node (lf 114393) (lf 14181209250874) (lf 114393) (lf 114393)) (node (lf 34557255377) (lf 8175715625236516) (lf 34557255377) (lf 34557255377))) (node (node (lf 96917) (lf 11222520970264) (lf 96917) (lf 96917)) (node (lf 66945711) (lf 6768201681630232) (lf 66945711) (lf 66945711)) (node (lf 113357) (lf 17620544847892) (lf 113357) (lf 113357)) (node (lf 125657) (lf 8597929704060976) (lf 125657) (lf 125657))) (node (node (lf 5372024291182269986) (lf 15418975371328) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 14112033289) (lf 17478134029352) (lf 14112033289) (lf 14112033289)) (node (lf 31248999) (lf 7328538151626760) (lf 31248999) (lf 31248999)) (lf 222127))) (node (node (node (lf 39654023) (lf 212309) (lf 39654023) (lf 39654023)) (node (lf 15179472425) (lf 32257400876) (lf 15179472425) (lf 15179472425)) (node (lf 13040392777) (lf 8953346571952174) (lf 13040392777) (lf 13040392777)) (node (lf 34288819947) (lf 9018901463585812) (lf 34288819947) (lf 34288819947))) (node (node (lf 7400970914441363) (lf 221567) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 98969) (lf 53540940) (lf 98969) (lf 98969)) (node (lf 23374361) (lf 7895893671979072) (lf 23374361) (lf 23374361)) (node (lf 9023792654426288) (lf 6274935152992294) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 38679904286) (lf 21917399064) (lf 38679904286) (lf 38679904286)) (node (lf 17480564694174) (lf 8458838260885528) (lf 17480564694174) (lf 17480564694174)) (node (lf 17622443342032) (lf 14525086070822) (lf 17622443342032) (lf 17622443342032)) (node (lf 17346914925) (lf 9020142440708146) (lf 17346914925) (lf 17346914925))) (node (node (lf 8199099941) (lf 16522781974624) (lf 8199099941) (lf 8199099941)) (node (lf 7614145052117128) (lf 15418957791272) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 12674084653025352) (lf 6204150064894984) (lf 12674084653025352) (lf 12674084653025352)) (lf 202021))) (node (node (node (lf 9293627408781828) (lf 220075) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 25816292524) (lf 48788532) (lf 25816292524) (lf 25816292524)) (node (lf 15421268400328) (lf 27412961332) (lf 15421268400328) (lf 15421268400328)) (node (lf 8953285932850350) (lf 9023986704902164) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 14433815) (lf 99892) (lf 14433815) (lf 14433815)) (node (lf 49108635) (lf 66649212) (lf 49108635) (lf 49108635)) (node (lf 47643) (lf 8952250549977160) (lf 47643) (lf 47643)) (node (lf 16807938613) (lf 8390120662685734) (lf 16807938613) (lf 16807938613))) (node (node (lf 23128786052) (lf 51181608) (lf 23128786052) (lf 23128786052)) (node (lf 38467) (lf 13215362738206) (lf 38467) (lf 38467)) (node (lf 118435) (lf 14523746509872) (lf 118435) (lf 118435)) (node (lf 67501819) (lf 8390123615475772) (lf 67501819) (lf 67501819))) (node (node (lf 46488229) (lf 25004373016) (lf 46488229) (lf 46488229)) (node (lf 14649955909) (lf 17484844941352) (lf 14649955909) (lf 14649955909)) (node (lf 28628523) (lf 7331836686534664) (lf 28628523) (lf 28628523)) (lf 210223))))) (node (node (node (node (node (lf 5637) (lf 208177) (lf 5637) (lf 5637)) (node (lf 62216869) (lf 28494047256) (lf 62216869) (lf 62216869)) (node (lf 11688643994620996) (lf 14041878652972) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 62248651) (lf 9021511193108488) (lf 62248651) (lf 62248651))) (node (node (lf 26879528068) (lf 207203) (lf 26879528068) (lf 26879528068)) (node (lf 32262677164) (lf 55617588) (lf 32262677164) (lf 32262677164)) (node (lf 108115) (lf 17483234322484) (lf 108115) (lf 108115)) (node (lf 15195757105) (lf 8174203796737060) (lf 15195757105) (lf 15195757105))) (node (node (lf 41758355) (lf 48793146) (lf 41758355) (lf 41758355)) (node (lf 96829) (lf 8455127409114136) (lf 96829) (lf 96829)) (node (lf 6237280849675981850) (lf 8952251086848076) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 64349909) (lf 8315629286219818) (lf 64349909) (lf 64349909))) (node (node (lf 85543) (lf 13217536180270) (lf 85543) (lf 85543)) (node (lf 11428729413) (lf 7893827524258846) (lf 11428729413) (lf 11428729413)) (node (lf 124579) (lf 16247773255728) (lf 124579) (lf 124579)) (node (lf 9024756340350174) (lf 8319482677219408) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 99987) (lf 203069) (lf 99987) (lf 99987)) (node (lf 10633245968059406) (lf 30106239006) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 8318658068976836) (lf 12530312833070) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16805829165) (lf 9019312975142926) (lf 16805829165) (lf 16805829165))) (node (node (lf 88715) (lf 209263) (lf 88715) (lf 88715)) (node (lf 15717393957) (lf 26892341306) (lf 15717393957) (lf 15717393957)) (node (lf 8600133718083732) (lf 7895892329801782) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17343750705) (lf 8315628480913444) (lf 17343750705) (lf 17343750705))) (node (node (lf 15480331) (lf 58769475) (lf 15480331) (lf 15480331)) (node (lf 49641133) (lf 11977603701784) (lf 49641133) (lf 49641133)) (node (lf 25475669) (lf 14527762571272) (lf 25475669) (lf 25475669)) (node (lf 64868023) (lf 9023989657692202) (lf 64868023) (lf 64868023))) (node (node (lf 14103629349) (lf 34134096948) (lf 14103629349) (lf 14103629349)) (node (lf 54366919) (lf 8952244912832542) (lf 54366919) (lf 54366919)) (node (lf 61196997) (lf 16247776401468) (lf 61196997) (lf 61196997)) (lf 67494625))) (node (node (node (lf 43330181) (lf 212301) (lf 43330181) (lf 43330181)) (node (lf 32123999887) (lf 63528) (lf 32123999887) (lf 32123999887)) (node (lf 7825252091006094) (lf 7895066622332974) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 122479) (lf 7329639273875476) (lf 122479) (lf 122479))) (node (node (lf 27829026447) (lf 213919) (lf 27829026447) (lf 27829026447)) (node (lf 48064151) (lf 27432884296) (lf 48064151) (lf 48064151)) (node (lf 126675) (lf 17479744682042) (lf 126675) (lf 126675)) (node (lf 32408720049) (lf 9020690317477924) (lf 32408720049) (lf 32408720049))) (node (node (lf 81439) (lf 26212329496) (lf 81439) (lf 81439)) (node (lf 49110687) (lf 7894513913724952) (lf 49110687) (lf 49110687)) (node (lf 115423) (lf 15348108648484) (lf 115423) (lf 115423)) (node (lf 128635) (lf 8319478382252080) (lf 128635) (lf 128635))) (node (node (lf 31590275755) (lf 26222852160) (lf 31590275755) (lf 31590275755)) (node (lf 28104298121) (lf 32241641512) (lf 28104298121) (lf 28104298121)) (node (lf 62771943) (lf 6625950216243208) (lf 62771943) (lf 62771943)) (lf 206095))) (node (node (node (lf 52240007) (lf 210263) (lf 52240007) (lf 52240007)) (node (lf 15183667753) (lf 25010140206) (lf 15183667753) (lf 15183667753)) (node (lf 28105874121) (lf 24997033012) (lf 28105874121) (lf 28105874121)) (node (lf 32409243311) (lf 9019313780449300) (lf 32409243311) (lf 32409243311))) (node (node (lf 9716666117399556) (lf 42810398) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 11056284680610858) (lf 54065230) (lf 11056284680610858) (lf 11056284680610858)) (node (lf 56994505) (lf 15418965147712) (lf 56994505) (lf 56994505)) (node (lf 6669628066400871474) (lf 9019316196368422) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 84643) (lf 11979107884062) (lf 84643) (lf 84643)) (node (lf 33849905) (lf 17475181279256) (lf 33849905) (lf 33849905)) (node (lf 58983) (lf 14523744937002) (lf 58983) (lf 58983)) (node (lf 6849983639570143324) (lf 8387374836385852) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 14645748269) (lf 32255047792) (lf 14645748269) (lf 14645748269)) (node (lf 104011) (lf 15420568410152) (lf 104011) (lf 104011)) (node (lf 12674084652486696) (lf 8174887233413128) (lf 12674084652486696) (lf 12674084652486696)) (lf 200999)))) (node (node (node (node (lf 71301) (lf 220469) (lf 71301) (lf 71301)) (node (lf 6589011495) (lf 34131213336) (lf 6589011495) (lf 6589011495)) (node (lf 54893259) (lf 17477865596972) (lf 54893259) (lf 54893259)) (node (lf 62772907) (lf 5992632319232014) (lf 62772907) (lf 62772907))) (node (node (lf 71179) (lf 202089) (lf 71179) (lf 71179)) (node (lf 15450533427) (lf 66649140) (lf 15450533427) (lf 15450533427)) (node (lf 108227) (lf 32244817972) (lf 108227) (lf 108227)) (node (lf 17343766097) (lf 6274522567693348) (lf 17343766097) (lf 17343766097))) (node (node (lf 48049799) (lf 50366016) (lf 48049799) (lf 48049799)) (node (lf 8202775085) (lf 13764315336728) (lf 8202775085) (lf 8202775085)) (node (lf 113307) (lf 8952252160589908) (lf 113307) (lf 113307)) (node (lf 33353331) (lf 8315766725174314) (lf 33353331) (lf 33353331))) (node (node (lf 5299825134215644166) (lf 23396677678) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 28642218693) (lf 7894102402167838) (lf 28642218693) (lf 28642218693)) (node (lf 28627557) (lf 17622162800688) (lf 28627557) (lf 28627557)) (node (lf 17347443265) (lf 9023998516062316) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 9703941) (lf 219457) (lf 9703941) (lf 9703941)) (node (lf 32124526251) (lf 45111336) (lf 32124526251) (lf 32124526251)) (node (lf 6020685853485732934) (lf 23386417198) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6561611424266754092) (lf 8175712672446478) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 105133) (lf 216433) (lf 105133) (lf 105133)) (node (lf 15719492117) (lf 30113579066) (lf 15719492117) (lf 15719492117)) (node (lf 61011) (lf 7190831030108218) (lf 61011) (lf 61011)) (node (lf 32409246441) (lf 6626916047021092) (lf 32409246441) (lf 32409246441))) (node (node (lf 95899) (lf 63014512) (lf 95899) (lf 95899)) (node (lf 50689711) (lf 8948808133663768) (lf 50689711) (lf 50689711)) (node (lf 32815701) (lf 14522663851022) (lf 32815701) (lf 32815701)) (node (lf 67497705) (lf 8597242509288496) (lf 67497705) (lf 67497705))) (node (node (lf 6587435529) (lf 14592999467062) (lf 6587435529) (lf 6587435529)) (node (lf 54365831) (lf 12530312829992) (lf 54365831) (lf 54365831)) (node (lf 62245541) (lf 17622165946428) (lf 62245541) (lf 62245541)) (lf 17695059853504))) (node (node (node (lf 3936775) (lf 213327) (lf 3936775) (lf 3936775)) (node (lf 62742159) (lf 24472742956) (lf 62742159) (lf 62742159)) (node (lf 107089) (lf 14179598638126) (lf 107089) (lf 107089)) (node (lf 15195741743) (lf 9018489146722324) (lf 15195741743) (lf 15195741743))) (node (node (lf 14179607584394) (lf 221565) (lf 14179607584394) (lf 14179607584394)) (node (lf 126647) (lf 32264740936) (lf 126647) (lf 126647)) (node (lf 114327) (lf 13769697693760) (lf 114327) (lf 114327)) (node (lf 34557252305) (lf 8389845516341284) (lf 34557252305) (lf 34557252305))) (node (node (lf 41758351) (lf 14040690628632) (lf 41758351) (lf 41758351)) (node (lf 66940591) (lf 13764328984600) (lf 66940591) (lf 66940591)) (node (lf 115297) (lf 14527769911332) (lf 115297) (lf 115297)) (node (lf 33355323) (lf 9023440707180592) (lf 33355323) (lf 33355323))) (node (node (lf 8245123388097674) (lf 15420594372684) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31329718981) (lf 14592978742312) (lf 31329718981) (lf 31329718981)) (node (lf 62770887) (lf 9018487536109576) (lf 62770887) (lf 62770887)) (lf 218393))) (node (node (node (lf 70153) (lf 210267) (lf 70153) (lf 70153)) (node (lf 10703754299202604) (lf 27694505006) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 32401366729) (lf 14594320924724) (lf 32401366729) (lf 32401366729)) (node (lf 34288293551) (lf 9019451219403796) (lf 34288293551) (lf 34288293551))) (node (node (lf 40184453) (lf 99880) (lf 40184453) (lf 40184453)) (node (lf 49641131) (lf 55638100) (lf 49641131) (lf 49641131)) (node (lf 115417) (lf 17480549988416) (lf 115417) (lf 115417)) (node (lf 65922739) (lf 8175715893671974) (lf 65922739) (lf 65922739))) (node (node (lf 84517) (lf 16514593382430) (lf 84517) (lf 84517)) (node (lf 98993) (lf 6556134180149278) (lf 98993) (lf 98993)) (node (lf 120549) (lf 14527771484202) (lf 120549) (lf 120549)) (node (lf 6849983638762731580) (lf 8388199470112828) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 46488235) (lf 34142485628) (lf 46488235) (lf 46488235)) (node (lf 54368971) (lf 16520352668712) (lf 54368971) (lf 54368971)) (node (lf 63296229) (lf 6909074462504968) (lf 63296229) (lf 63296229)) (lf 197931)))) (node (node (node (node (lf 71303) (lf 219447) (lf 71303) (lf 71303)) (node (lf 14911036967) (lf 41445406) (lf 14911036967) (lf 14911036967)) (node (lf 31864494789) (lf 12804940657708) (lf 31864494789) (lf 31864494789)) (node (lf 121453) (lf 6203875992292366) (lf 121453) (lf 121453))) (node (node (lf 79499) (lf 200045) (lf 79499) (lf 79499)) (node (lf 16655125669538) (lf 27428165686) (lf 16655125669538) (lf 16655125669538)) (node (lf 15725791765) (lf 7050093003833398) (lf 15725791765) (lf 15725791765)) (node (lf 15195230801) (lf 8315216164049956) (lf 15195230801) (lf 15195230801))) (node (node (lf 40185493) (lf 53560908) (lf 40185493) (lf 40185493)) (node (lf 16794286645) (lf 16513104891928) (lf 16794286645) (lf 16794286645)) (node (lf 108235) (lf 8953353282838624) (lf 108235) (lf 108235)) (node (lf 126707) (lf 8316453919946794) (lf 126707) (lf 126707))) (node (node (lf 31050256007) (lf 25007256628) (lf 31050256007) (lf 31050256007)) (node (lf 8036632798268098) (lf 7190827272011806) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30726757) (lf 17622163324978) (lf 30726757) (lf 30726757)) (lf 17346912865))) (node (node (node (lf 18106885) (lf 200005) (lf 18106885) (lf 18106885)) (node (lf 46489231) (lf 48788520) (lf 46489231) (lf 46489231)) (node (lf 6020685853350202382) (lf 7894104549651502) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 32408717997) (lf 9020137608869902) (lf 32408717997) (lf 32408717997))) (node (node (lf 9502945590383622) (lf 205173) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 93751) (lf 26893914176) (lf 93751) (lf 93751)) (node (lf 60951) (lf 13219136569402) (lf 60951) (lf 60951)) (node (lf 34557255401) (lf 9019453366887460) (lf 34557255401) (lf 34557255401))) (node (node (lf 79509) (lf 66668158) (lf 79509) (lf 79509)) (node (lf 50687647) (lf 20433627160) (lf 50687647) (lf 50687647)) (node (lf 115421) (lf 14522665423892) (lf 115421) (lf 115421)) (node (lf 131829) (lf 8175717235849264) (lf 131829) (lf 131829))) (node (node (lf 87595) (lf 26220230710) (lf 87595) (lf 87595)) (node (lf 9816541705) (lf 15416541862952) (lf 9816541705) (lf 9816541705)) (node (lf 8601235784829092) (lf 16386966215788) (lf 8601235784829092) (lf 8601235784829092)) (lf 207763))) (node (node (node (lf 10231303) (lf 203089) (lf 10231303) (lf 10231303)) (node (lf 8737021485) (lf 27425544236) (lf 8737021485) (lf 8737021485)) (node (lf 13040393801) (lf 15416549228590) (lf 13040393801) (lf 13040393801)) (node (lf 6597710796861000750) (lf 6204151675507732) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 47000211) (lf 215423) (lf 47000211) (lf 47000211)) (node (lf 50687641) (lf 28507678796) (lf 50687641) (lf 50687641)) (node (lf 8670640303869078) (lf 14044575602752) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 9023792654438608) (lf 9023988852385828) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 25461279) (lf 15419375140888) (lf 25461279) (lf 25461279)) (node (lf 17480565746862) (lf 14039206893592) (lf 17480565746862) (lf 17480565746862)) (node (lf 9022690991124688) (lf 17620549042212) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 65922747) (lf 8175717504284722) (lf 65922747) (lf 65922747))) (node (node (lf 6588487205) (lf 28505339988) (lf 6588487205) (lf 6588487205)) (node (lf 31327621769) (lf 24997033000) (lf 31327621769) (lf 31327621769)) (node (lf 119401) (lf 8174200038640648) (lf 119401) (lf 119401)) (lf 206113))) (node (node (node (lf 9293627404848132) (lf 213345) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 32392961709) (lf 45676590) (lf 32392961709) (lf 32392961709)) (node (lf 32405562061) (lf 17480549957684) (lf 32405562061) (lf 32405562061)) (node (lf 8460704723606702) (lf 8316450967156756) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 77335) (lf 51207214) (lf 77335) (lf 77335)) (node (lf 33738290867) (lf 34150087776) (lf 33738290867) (lf 33738290867)) (node (lf 111257) (lf 14045649344584) (lf 111257) (lf 111257)) (node (lf 16807945781) (lf 9020140830095398) (lf 16807945781) (lf 16807945781))) (node (node (lf 5263725831013024772) (lf 30107549736) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 67470001) (lf 11840988928030) (lf 67470001) (lf 67470001)) (node (lf 120551) (lf 16383600024618) (lf 120551) (lf 120551)) (node (lf 13449243308645470) (lf 8389848737566780) (lf 13449243308645470) (lf 13449243308645470))) (node (node (lf 49633963) (lf 23393754136) (lf 49633963) (lf 49633963)) (node (lf 8247326714725514) (lf 17483234322472) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16524007557320) (lf 8386818101245960) (lf 16524007557320) (lf 16524007557320)) (lf 208171)))) (node (node (node (node (lf 75403) (lf 215355) (lf 75403) (lf 75403)) (node (lf 14910510607) (lf 26885001246) (lf 14910510607) (lf 14910510607)) (node (lf 31867640517) (lf 8459665578967084) (lf 31867640517) (lf 31867640517)) (node (lf 16806894157) (lf 9018625780370446) (lf 16806894157) (lf 16806894157))) (node (node (lf 44899979) (lf 197999) (lf 44899979) (lf 44899979)) (node (lf 8201201189) (lf 32260022326) (lf 8201201189) (lf 8201201189)) (node (lf 32939281045) (lf 13218599698486) (lf 32939281045) (lf 32939281045)) (node (lf 15195218481) (lf 6274934884556836) (lf 15195218481) (lf 15195218481))) (node (node (lf 56963721) (lf 54101582) (lf 56963721) (lf 56963721)) (node (lf 11126790997698604) (lf 6415395885439000) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 104091) (lf 14522662278152) (lf 104091) (lf 104091)) (node (lf 66973427) (lf 8319477576945706) (lf 66973427) (lf 66973427))) (node (node (lf 15829951136902) (lf 30089971252) (lf 15829951136902) (lf 15829951136902)) (node (lf 8036632797480068) (lf 8950045889560606) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30722597) (lf 15352409923644) (lf 30722597) (lf 30722597)) (lf 67501809))) (node (node (node (lf 51712645) (lf 211273) (lf 51712645) (lf 51712645)) (node (lf 23533014671) (lf 54041640) (lf 23533014671) (lf 23533014671)) (node (lf 32132931215) (lf 7894516866514990) (lf 32132931215) (lf 32132931215)) (node (lf 8460567284127916) (lf 5992633124538388) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 27829018251) (lf 199555) (lf 27829018251) (lf 27829018251)) (node (lf 21318889923606) (lf 30115151936) (lf 21318889923606) (lf 21318889923606)) (node (lf 111303) (lf 8458842824288314) (lf 111303) (lf 111303)) (node (lf 34557255345) (lf 8316453114640420) (lf 34557255345) (lf 34557255345))) (node (node (lf 113301) (lf 13421544225816) (lf 113301) (lf 113301)) (node (lf 66945695) (lf 7894101596861464) (lf 66945695) (lf 66945695)) (node (lf 49759) (lf 17622155460628) (lf 49759) (lf 49759)) (node (lf 131817) (lf 9020142172272688) (lf 131817) (lf 131817))) (node (node (lf 5372023466279846922) (lf 15419385626688) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14114132489) (lf 24441808936) (lf 14114132489) (lf 14114132489)) (node (lf 27577895) (lf 9017388024473608) (lf 27577895) (lf 27577895)) (lf 198921))) (node (node (node (lf 43848327) (lf 214357) (lf 43848327) (lf 43848327)) (node (lf 15183667759) (lf 45152300) (lf 15183667759) (lf 15183667759)) (node (lf 15187876425) (lf 13218583964724) (lf 15187876425) (lf 15187876425)) (node (lf 32409245391) (lf 6274932737073172) (lf 32409245391) (lf 32409245391))) (node (node (lf 76309) (lf 39863832) (lf 76309) (lf 76309)) (node (lf 50424984) (lf 34144844876) (lf 50424984) (lf 50424984)) (node (lf 25473609) (lf 8458843629594688) (lf 25473609) (lf 25473609)) (node (lf 9023792653377712) (lf 6626778876502054) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 18979) (lf 26212366360) (lf 18979) (lf 18979)) (node (lf 17479759387806) (lf 8459662894612504) (lf 17479759387806) (lf 17479759387806)) (node (lf 17622443339984) (lf 15349719791654) (lf 17622443339984) (lf 17622443339984)) (node (lf 17346914877) (lf 9023990731434034) (lf 17346914877) (lf 17346914877))) (node (node (lf 14641550885) (lf 16522790363232) (lf 14641550885) (lf 14641550885)) (node (lf 8177095005538440) (lf 16518473613352) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12674084653025320) (lf 6626362533106696) (lf 12674084653025320) (lf 12674084653025320)) (lf 204069))) (node (node (node (lf 27017941639) (lf 221537) (lf 27017941639) (lf 27017941639)) (node (lf 16518490709164) (lf 50364468) (lf 16518490709164) (lf 16518490709164)) (node (lf 16520780028104) (lf 17482160576564) (lf 16520780028104) (lf 16520780028104)) (node (lf 123505) (lf 5992772710976548) (lf 123505) (lf 123505))) (node (node (lf 40185491) (lf 47793718) (lf 40185491) (lf 40185491)) (node (lf 65894059) (lf 6062590089247768) (lf 65894059) (lf 65894059)) (node (lf 42571) (lf 17481623730248) (lf 42571) (lf 42571)) (node (lf 16807930421) (lf 9023989120821286) (lf 16807930421) (lf 16807930421))) (node (node (lf 30646815394) (lf 34134096936) (lf 30646815394) (lf 30646815394)) (node (lf 101059) (lf 14039999604766) (lf 101059) (lf 101059)) (node (lf 124651) (lf 14525088692272) (lf 124651) (lf 124651)) (node (lf 67501815) (lf 8601229849581628) (lf 67501815) (lf 67501815))) (node (node (lf 31856089765) (lf 25809682456) (lf 31856089765) (lf 31856089765)) (node (lf 14651005509) (lf 32244817960) (lf 14651005509) (lf 14651005509)) (node (lf 29152811) (lf 8177086256685064) (lf 29152811) (lf 29152811)) (lf 216367))))) (node (node (node (node (node (lf 5639) (lf 211253) (lf 5639) (lf 5639)) (node (lf 62225069) (lf 30104666136) (lf 62225069) (lf 62225069)) (node (lf 11688645606021706) (lf 15416273430572) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 62248619) (lf 8389841758244872) (lf 62248619) (lf 62248619))) (node (node (lf 13764332424324) (lf 209251) (lf 13764332424324) (lf 13764332424324)) (node (lf 91699) (lf 58769460) (lf 91699) (lf 91699)) (node (lf 43603) (lf 16522768597044) (lf 43603) (lf 43603)) (node (lf 17343766121) (lf 8385310030842916) (lf 17343766121) (lf 17343766121))) (node (node (lf 48049811) (lf 51213370) (lf 48049811) (lf 48049811)) (node (lf 8740173365) (lf 11977602125848) (lf 8740173365) (lf 8740173365)) (node (lf 113363) (lf 16520087396428) (lf 113363) (lf 113363)) (node (lf 64342741) (lf 8385998030921770) (lf 64342741) (lf 64342741))) (node (node (lf 7394316839) (lf 14591925725230) (lf 7394316839) (lf 7394316839)) (node (lf 5840188786643076100) (lf 8456777481874462) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 100003) (lf 16383601597488) (lf 100003) (lf 100003)) (node (lf 131713) (lf 8389851421921360) (lf 131713) (lf 131713)))) (node (node (node (lf 6836920372497540) (lf 209815) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 23802500775) (lf 32253730846) (lf 23802500775) (lf 23802500775)) (node (lf 106063) (lf 12805191788590) (lf 106063) (lf 106063)) (node (lf 6561611630829422668) (lf 6626913094231054) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 105099) (lf 211313) (lf 105099) (lf 105099)) (node (lf 15717393941) (lf 27429214266) (lf 15717393941) (lf 15717393941)) (node (lf 45639) (lf 15417622970422) (lf 45639) (lf 45639)) (node (lf 6633810031209926736) (lf 8385997225615396) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 81563) (lf 58820192) (lf 81563) (lf 81563)) (node (lf 50690733) (lf 6556270813797400) (lf 50690733) (lf 50690733)) (node (lf 25475661) (lf 15352396292104) (lf 25475661) (lf 25475661)) (node (lf 67497717) (lf 6626917657633840) (lf 67497717) (lf 67497717))) (node (node (lf 6587436553) (lf 34142485556) (lf 6587436553) (lf 6587436553)) (node (lf 60658375) (lf 16513913380894) (lf 60658375) (lf 60658375)) (node (lf 61196965) (lf 17617452574268) (lf 61196965) (lf 61196965)) (lf 67494593))) (node (node (node (lf 51718789) (lf 216397) (lf 51718789) (lf 51718789)) (node (lf 45960847) (lf 66649128) (lf 45960847) (lf 45960847)) (node (lf 8389164252632206) (lf 7895341500241966) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17075330667) (lf 8174064210298900) (lf 17075330667) (lf 17075330667))) (node (node (lf 11978432910470) (lf 215421) (lf 11978432910470) (lf 11978432910470)) (node (lf 64843443) (lf 27701320776) (lf 64843443) (lf 64843443)) (node (lf 108183) (lf 7472856570040384) (lf 108183) (lf 108183)) (node (lf 34557254353) (lf 8177090014781476) (lf 34557254353) (lf 34557254353))) (node (node (lf 8140303) (lf 13424765463576) (lf 8140303) (lf 8140303)) (node (lf 66942639) (lf 13214573166616) (lf 66942639) (lf 66942639)) (node (lf 114383) (lf 14523743364132) (lf 114383) (lf 114383)) (node (lf 33356411) (lf 8389847126954032) (lf 33356411) (lf 33356411))) (node (node (lf 25144678027) (lf 17480969944128) (lf 25144678027) (lf 25144678027)) (node (lf 31325523593) (lf 32532520) (lf 31325523593) (lf 31325523593)) (node (lf 64869095) (lf 7329637663262728) (lf 64869095) (lf 64869095)) (lf 205077))) (node (node (node (lf 43855495) (lf 213335) (lf 43855495) (lf 43855495)) (node (lf 10700453750265896) (lf 25815449646) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 30253883085) (lf 17479744648244) (lf 30253883085) (lf 30253883085)) (node (lf 34288819919) (lf 6626913899537428) (lf 34288819919) (lf 34288819919))) (node (node (lf 9716666118187524) (lf 41453086) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 11056284680610842) (lf 34145369166) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 111317) (lf 8952249476235328) (lf 111317) (lf 111317)) (node (lf 65923827) (lf 6626916315456550) (lf 65923827) (lf 65923827))) (node (node (lf 85667) (lf 21918935070) (lf 85667) (lf 85667)) (node (lf 22007429494832) (lf 21238927390) (lf 22007429494832) (lf 22007429494832)) (node (lf 58987) (lf 14525087119402) (lf 58987) (lf 58987)) (node (lf 6849983639570143292) (lf 9020693538703420) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 14645746213) (lf 32263436400) (lf 14645746213) (lf 14645746213)) (node (lf 20748875) (lf 16520084232232) (lf 20748875) (lf 20748875)) (node (lf 63296231) (lf 9019312169836552) (lf 63296231) (lf 63296231)) (lf 202023)))) (node (node (node (node (lf 75397) (lf 210231) (lf 75397) (lf 75397)) (node (lf 6589011471) (lf 41439262) (lf 6589011471) (lf 6589011471)) (node (lf 31863445189) (lf 7893829403307052) (lf 31863445189) (lf 31863445189)) (node (lf 65918635) (lf 6625951021549582) (lf 65918635) (lf 65918635))) (node (node (lf 11279883) (lf 207209) (lf 11279883) (lf 11279883)) (node (lf 32664022707) (lf 25012237366) (lf 32664022707) (lf 32664022707)) (node (lf 124627) (lf 17486992433204) (lf 124627) (lf 124627)) (node (lf 17343766065) (lf 6626366291203108) (lf 17343766065) (lf 17343766065))) (node (node (lf 78361) (lf 51216448) (lf 78361) (lf 78361)) (node (lf 16793237045) (lf 14039194292248) (lf 16793237045) (lf 16793237045)) (node (lf 114379) (lf 16521161138260) (lf 114379) (lf 114379)) (node (lf 33353319) (lf 6909079025907754) (lf 33353319) (lf 33353319))) (node (node (lf 5299825683971458054) (lf 26218133550) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 30791799493) (lf 8457052359783454) (lf 30791799493) (lf 30791799493)) (node (lf 30724709) (lf 14525089216562) (lf 30724709) (lf 30724709)) (lf 17347437153))) (node (node (node (lf 18092549) (lf 220481) (lf 18092549) (lf 18092549)) (node (lf 46489255) (lf 45636648) (lf 46489255) (lf 46489255)) (node (lf 6020121941324106766) (lf 17478134032430) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32408721101) (lf 8316450161850382) (lf 32408721101) (lf 32408721101))) (node (node (lf 27425576068) (lf 218023) (lf 27425576068) (lf 27425576068)) (node (lf 15717386773) (lf 32261070906) (lf 15717386773) (lf 15717386773)) (node (lf 48663) (lf 7472306008916026) (lf 48663) (lf 48663)) (node (lf 34557255405) (lf 7330603494040612) (lf 34557255405) (lf 34557255405))) (node (node (lf 41760403) (lf 83580) (lf 41760403) (lf 41760403)) (node (lf 50689695) (lf 13214557431832) (lf 50689695) (lf 50689695)) (node (lf 32815693) (lf 14525079779342) (lf 32815693) (lf 32815693)) (node (lf 131831) (lf 9019454977500208) (lf 131831) (lf 131831))) (node (node (lf 14105727525) (lf 15417633194038) (lf 14105727525) (lf 14105727525)) (node (lf 60657287) (lf 13217510218792) (lf 60657287) (lf 60657287)) (node (lf 64342725) (lf 16383606840388) (lf 64342725) (lf 64342725)) (lf 199555))) (node (node (node (lf 6033927) (lf 216399) (lf 6033927) (lf 6033927)) (node (lf 8385998717799566) (lf 25009615916) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 10892384841) (lf 7895891256059950) (lf 10892384841) (lf 10892384841)) (node (lf 17074802255) (lf 6203876797598740) (lf 17074802255) (lf 17074802255))) (node (node (lf 14179607584390) (lf 210303) (lf 14179607584390) (lf 14179607584390)) (node (lf 48058007) (lf 52492360) (lf 48058007) (lf 48058007)) (node (lf 126663) (lf 8950600208781376) (lf 126663) (lf 126663)) (node (lf 34557252273) (lf 8390120394250276) (lf 34557252273) (lf 34557252273))) (node (node (lf 15277104901262) (lf 14044985595928) (lf 15277104901262) (lf 15277104901262)) (node (lf 66940575) (lf 8950594840072216) (lf 66940575) (lf 66940575)) (node (lf 33866321) (lf 15352403632164) (lf 33866321) (lf 33866321)) (node (lf 66975475) (lf 9023578146135088) (lf 66975475) (lf 66975475))) (node (node (lf 8245948021818506) (lf 15421642156099) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 29178038921) (lf 15417615608872) (lf 29178038921) (lf 29178038921)) (node (lf 62770855) (lf 6203875186985992) (lf 62770855) (lf 62770855)) (lf 220441))) (node (node (node (lf 9808654857) (lf 212315) (lf 9808654857) (lf 9808654857)) (node (lf 10703754299202600) (lf 28499814446) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 32405562063) (lf 15418957791284) (lf 32405562063) (lf 32405562063)) (node (lf 34288279215) (lf 6909076073117716) (lf 34288279215) (lf 34288279215))) (node (node (lf 55915157) (lf 51206188) (lf 55915157) (lf 55915157)) (node (lf 65895099) (lf 34146942036) (lf 65895099) (lf 65895099)) (node (lf 59093657) (lf 7262026287585352) (lf 59093657) (lf 59093657)) (node (lf 8813030826419378) (lf 8316453383075878) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7125357093) (lf 21918971934) (lf 7125357093) (lf 7125357093)) (node (lf 131777) (lf 7048715393062942) (lf 131777) (lf 131777)) (node (lf 124645) (lf 15971283161130) (lf 124645) (lf 124645)) (node (lf 130687) (lf 8599305704218684) (lf 130687) (lf 130687))) (node (node (lf 31856089771) (lf 21246262296) (lf 31856089771) (lf 31856089771)) (node (lf 61709003) (lf 27681397800) (lf 61709003) (lf 61709003)) (node (lf 32407669449) (lf 7331286930716680) (lf 32407669449) (lf 32407669449)) (lf 199979)))) (node (node (node (node (lf 75399) (lf 220471) (lf 75399) (lf 75399)) (node (lf 14911036943) (lf 24469072926) (lf 14911036943) (lf 14911036943)) (node (lf 54893253) (lf 7191378906877996) (lf 54893253) (lf 54893253)) (node (lf 16806894187) (lf 6626088460504078) (lf 16806894187) (lf 16806894187))) (node (node (lf 87691) (lf 203117) (lf 87691) (lf 87691)) (node (lf 16654588003474) (lf 27696602166) (lf 16654588003474) (lf 16654588003474)) (node (lf 6128983214411523140) (lf 7190830493237302) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 15195230769) (lf 8385584908751908) (lf 15195230769) (lf 15195230769))) (node (node (lf 40185481) (lf 53516355) (lf 40185481) (lf 40185481)) (node (lf 16794286637) (lf 20433621016) (lf 16794286637) (lf 16794286637)) (node (lf 128723) (lf 17484844955744) (lf 128723) (lf 128723)) (node (lf 130807) (lf 8386822664648746) (lf 130807) (lf 130807))) (node (node (lf 12530342511750) (lf 26221245492) (lf 12530342511750) (lf 12530342511750)) (node (lf 7473132551373956) (lf 7472302250819614) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28625477) (lf 14526165583932) (lf 28625477) (lf 28625477)) (lf 17346912833))) (node (node (node (lf 70277) (lf 202053) (lf 70277) (lf 70277)) (node (lf 62743215) (lf 50364456) (lf 62743215) (lf 62743215)) (node (lf 32132931275) (lf 8457054507267118) (lf 32132931275) (lf 32132931275)) (node (lf 32408705709) (lf 9021511998414862) (lf 32408705709) (lf 32408705709))) (node (node (lf 9505146761122822) (lf 207221) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 7395364375) (lf 27430787136) (lf 7395364375) (lf 7395364375)) (node (lf 6165082517612825622) (lf 8950049647657018) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32409244369) (lf 6909078220601380) (lf 32409244369) (lf 32409244369))) (node (node (lf 49624725) (lf 66649155) (lf 49624725) (lf 49624725)) (node (lf 66945719) (lf 17475181242392) (lf 66945719) (lf 66945719)) (node (lf 58043085) (lf 14523739169812) (lf 58043085) (lf 58043085)) (node (lf 64344793) (lf 8316454725253168) (lf 64344793) (lf 64344793))) (node (node (lf 7931189803) (lf 16517681700922) (lf 7931189803) (lf 7931189803)) (node (lf 14114132549) (lf 16516057685032) (lf 14114132549) (lf 14114132549)) (node (lf 118375) (lf 6624438387743752) (lf 118375) (lf 118375)) (lf 209815))) (node (node (node (lf 18632199) (lf 209233) (lf 18632199) (lf 18632199)) (node (lf 15179472429) (lf 27693980716) (lf 15179472429) (lf 15179472429)) (node (lf 15187877449) (lf 8952247060316206) (lf 15187877449) (lf 15187877449)) (node (lf 6597218146260130862) (lf 6626364143719444) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 47001235) (lf 217471) (lf 47001235) (lf 47001235)) (node (lf 98999) (lf 30118297676) (lf 98999) (lf 98999)) (node (lf 25473621) (lf 8950875086690368) (lf 25473621) (lf 25473621)) (node (lf 9023792654438576) (lf 6204154091426854) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 25461273) (lf 16514591809560) (lf 25461273) (lf 25461273)) (node (lf 17480565746846) (lf 8951007156935704) (lf 17480565746846) (lf 17480565746846)) (node (lf 15491736383696) (lf 17622159654948) (lf 15491736383696) (lf 15491736383696)) (node (lf 65918651) (lf 8386823738390578) (lf 65918651) (lf 65918651))) (node (node (lf 8200149547) (lf 17483244043348) (lf 8200149547) (lf 8200149547)) (node (lf 31329718921) (lf 14044563013672) (lf 31329718921) (lf 31329718921)) (node (lf 15194180169) (lf 8385306272746504) (lf 15194180169) (lf 15194180169)) (lf 198949))) (node (node (node (lf 4758337233296296964) (lf 217441) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 32397157039) (lf 34136980526) (lf 32397157039) (lf 32397157039)) (node (lf 32405562057) (lf 26876088372) (lf 32405562057) (lf 32405562057)) (node (lf 8953355324464302) (lf 8597925945964564) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 8139287) (lf 83508) (lf 8139287) (lf 8139287)) (node (lf 49112747) (lf 62978160) (lf 49112747) (lf 49112747)) (node (lf 47691) (lf 8458432386473032) (lf 47691) (lf 47691)) (node (lf 15733664309) (lf 8177090283216934) (lf 15733664309) (lf 15733664309))) (node (node (lf 5263726380768838660) (lf 30115938344) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 35395) (lf 7893277768440862) (lf 35395) (lf 35395)) (node (lf 124647) (lf 16795916888106) (lf 124647) (lf 124647)) (node (lf 13449243307596894) (lf 8600954971672636) (lf 13449243307596894) (lf 13449243307596894))) (node (node (lf 31859235499) (lf 39872536) (lf 31859235499) (lf 31859235499)) (node (lf 105037) (lf 16522768597032) (lf 105037) (lf 105037)) (node (lf 120427) (lf 8597924335351816) (lf 120427) (lf 120427)) (lf 212269)))) (node (node (node (node (lf 83595) (lf 217403) (lf 83595) (lf 83595)) (node (lf 14910508559) (lf 27421874206) (lf 14910508559) (lf 14910508559)) (node (lf 58038981) (lf 15416280793132) (lf 58038981) (lf 58038981)) (node (lf 16806894125) (lf 6626363338413070) (lf 16806894125) (lf 16806894125))) (node (node (lf 53288587) (lf 201071) (lf 53288587) (lf 53288587)) (node (lf 8201201173) (lf 47773750) (lf 8201201173) (lf 8201201173)) (node (lf 8600134121530564) (lf 8950049110786102) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17343763025) (lf 6626778608066596) (lf 17343763025) (lf 17343763025))) (node (node (lf 14863981684872) (lf 55617571) (lf 14863981684872) (lf 14863981684872)) (node (lf 11126791401138220) (lf 6556133374842904) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 128667) (lf 14523467587592) (lf 128667) (lf 128667)) (node (lf 64874167) (lf 8390121199556650) (lf 64874167) (lf 64874167))) (node (node (lf 8104935922943110) (lf 30115938356) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 101959) (lf 7895889108576286) (lf 101959) (lf 101959)) (node (lf 26511909) (lf 15971287879740) (lf 26511909) (lf 26511909)) (lf 67501793))) (node (node (node (lf 76421) (lf 214345) (lf 76421) (lf 76421)) (node (lf 32123999911) (lf 55617576) (lf 32123999911) (lf 32123999911)) (node (lf 27836386959) (lf 8457466824130606) (lf 27836386959) (lf 27836386959)) (node (lf 16524545464492) (lf 6203739358644244) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 23529856647) (lf 201607) (lf 23529856647) (lf 23529856647)) (node (lf 21318889917462) (lf 32262643776) (lf 21318889917462) (lf 21318889917462)) (node (lf 126681) (lf 8459667458015290) (lf 126681) (lf 126681)) (node (lf 32409232049) (lf 8386821859342372) (lf 32409232049) (lf 32409232049))) (node (node (lf 58030741) (lf 11979106311192) (lf 58030741) (lf 58030741)) (node (lf 49114799) (lf 12802256303128) (lf 49114799) (lf 49114799)) (node (lf 48719) (lf 14522669618212) (lf 48719) (lf 48719)) (node (lf 131801) (lf 8177091625394224) (lf 131801) (lf 131801))) (node (node (lf 5372024290913567754) (lf 16518487007296) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5912387943877872648) (lf 26862446632) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29150759) (lf 5851894024521736) (lf 29150759) (lf 29150759)) (lf 201993))) (node (node (node (lf 52236935) (lf 217429) (lf 52236935) (lf 52236935)) (node (lf 8737020457) (lf 34136456236) (lf 8737020457) (lf 8737020457)) (node (lf 15192072781) (lf 15417615608884) (lf 15192072781) (lf 15192072781)) (node (lf 32409245359) (lf 6626776460582932) (lf 32409245359) (lf 32409245359))) (node (node (lf 11422411283) (lf 42807320) (lf 11422411283) (lf 11422411283)) (node (lf 95803) (lf 28508203086) (lf 95803) (lf 95803)) (node (lf 25473561) (lf 14594331420736) (lf 25473561) (lf 25473561)) (node (lf 9023792384942256) (lf 7330466323521574) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 20003) (lf 17476664491032) (lf 20003) (lf 20003)) (node (lf 98881) (lf 8952244107526168) (lf 98881) (lf 98881)) (node (lf 52837) (lf 17620549566502) (lf 52837) (lf 52837)) (node (lf 17346910781) (lf 7331843665856572) (lf 17346910781) (lf 17346910781))) (node (node (lf 14645746219) (lf 30107564128) (lf 14645746219) (lf 14645746219)) (node (lf 8177644761352328) (lf 25802342440) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6489131342348980264) (lf 7330049980126216) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 207141))) (node (node (node (lf 27017941637) (lf 197987) (lf 27017941637) (lf 27017941637)) (node (lf 32258743468) (lf 52465716) (lf 32258743468) (lf 32258743468)) (node (lf 16522794081484) (lf 27681397812) (lf 16522794081484) (lf 16522794081484)) (node (lf 15195757161) (lf 6203878945082404) (lf 15195757161) (lf 15195757161))) (node (node (lf 41759383) (lf 47744566) (lf 41759383) (lf 41759383)) (node (lf 25145726619) (lf 6414433812757528) (lf 25145726619) (lf 25145726619)) (node (lf 63051) (lf 8458432923343948) (lf 63051) (lf 63051)) (node (lf 13097123365570612) (lf 6274935689863210) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 15691169481860) (lf 15416291016748) (lf 15691169481860) (lf 15691169481860)) (node (lf 102083) (lf 14177439082526) (lf 102083) (lf 102083)) (node (lf 120515) (lf 15349722413104) (lf 120515) (lf 120515)) (node (lf 67501807) (lf 9023442317793340) (lf 67501807) (lf 67501807))) (node (node (lf 49636013) (lf 26883428376) (lf 49636013) (lf 49636013)) (node (lf 14654151237) (lf 17486992433192) (lf 14654151237) (lf 14654151237)) (node (lf 28087851) (lf 8317823746088968) (lf 28087851) (lf 28087851)) (lf 198961))))) (node (node (node (node (node (lf 4650039322884967428) (lf 214325) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8316454742348964) (lf 32252157976) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 11688645605233732) (lf 16515789252652) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 65920747) (lf 9023985094289416) (lf 65920747) (lf 65920747))) (node (node (lf 26883461766) (lf 199017) (lf 26883461766) (lf 26883461766)) (node (lf 7933291059) (lf 62971956) (lf 7933291059) (lf 7933291059)) (node (lf 42563) (lf 30097326132) (lf 42563) (lf 42563)) (node (lf 15195755089) (lf 9018628733160484) (lf 15195755089) (lf 15195755089))) (node (node (lf 41758343) (lf 50364451) (lf 41758343) (lf 41758343)) (node (lf 8740173357) (lf 20414746648) (lf 8740173357) (lf 8740173357)) (node (lf 113355) (lf 17482160601164) (lf 113355) (lf 113355)) (node (lf 32946899156) (lf 8597104265027626) (lf 32946899156) (lf 32946899156))) (node (node (lf 5298136284355380230) (lf 15416559452206) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5840189336398889988) (lf 12528183700510) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8530729332999330) (lf 16795918460976) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 17347443313) (lf 8390126299830352) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 68101) (lf 211265) (lf 68101) (lf 68101)) (node (lf 46489259) (lf 41482270) (lf 46489259) (lf 46489259)) (node (lf 10892381711) (lf 15416541866030) (lf 10892381711) (lf 10892381711)) (node (lf 6561611630829422636) (lf 6909075267811342) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 88709) (lf 213361) (lf 88709) (lf 88709)) (node (lf 8201194005) (lf 27697650746) (lf 8201194005) (lf 8201194005)) (node (lf 61017) (lf 8952248134058038) (lf 61017) (lf 61017)) (node (lf 6633810031209914416) (lf 8597103459721252) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 79507) (lf 62998128) (lf 79507) (lf 79507)) (node (lf 25819444396) (lf 7893276963134488) (lf 25819444396) (lf 25819444396)) (node (lf 32817757) (lf 17620541702152) (lf 32817757) (lf 32817757)) (node (lf 64875241) (lf 8175030041076784) (lf 64875241) (lf 64875241))) (node (node (lf 14105727527) (lf 12806293058614) (lf 14105727527) (lf 14105727527)) (node (lf 52792967) (lf 8953344424468510) (lf 52792967) (lf 52792967)) (node (lf 64346853) (lf 17620555333692) (lf 64346853) (lf 64346853)) (lf 67486401))) (node (node (node (lf 51726981) (lf 218445) (lf 51726981) (lf 51726981)) (node (lf 62742183) (lf 23398997036) (lf 62742183) (lf 62742183)) (node (lf 8389164252630158) (lf 14042159683630) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17075330639) (lf 8314801699702804) (lf 17075330639) (lf 17075330639))) (node (node (lf 14177456166022) (lf 217469) (lf 14177456166022) (lf 14177456166022)) (node (lf 93863) (lf 28506630216) (lf 93863) (lf 93863)) (node (lf 114375) (lf 7895069038252096) (lf 114375) (lf 114375)) (node (lf 34557254321) (lf 8317827504185380) (lf 34557254321) (lf 34557254321))) (node (node (lf 10069194215795726) (lf 13765812719640) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 66942623) (lf 7472851201331224) (lf 66942623) (lf 66942623)) (node (lf 130783) (lf 14525085546532) (lf 130783) (lf 130783)) (node (lf 32831035) (lf 8390122004863024) (lf 32831035) (lf 32831035))) (node (node (lf 6556273527833738) (lf 15420049113160) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 31327621829) (lf 34124359720) (lf 31327621829) (lf 31327621829)) (node (lf 61198023) (lf 8174062599686152) (lf 61198023) (lf 61198023)) (lf 206101))) (node (node (node (lf 52252295) (lf 214359) (lf 52252295) (lf 52252295)) (node (lf 5480322201191733288) (lf 26889195566) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 32401366733) (lf 13769684058164) (lf 32401366733) (lf 32401366733)) (node (lf 34288819887) (lf 7330601346556948) (lf 34288819887) (lf 34288819887))) (node (node (lf 40184467) (lf 51199006) (lf 40184467) (lf 40184467)) (node (lf 11056284680606746) (lf 30120394836) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 56994457) (lf 16518476783680) (lf 56994457) (lf 56994457)) (node (lf 64349875) (lf 6909078489036838) (lf 64349875) (lf 64349875))) (node (node (lf 87715) (lf 14590448019486) (lf 87715) (lf 87715)) (node (lf 99005) (lf 11840970053662) (lf 99005) (lf 99005)) (node (lf 6381115388755739682) (lf 15349720840234) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 6849983639570135100) (lf 8177093236006972) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 10562741395806762) (lf 17487002139760) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 20223499) (lf 27412961320) (lf 20223499) (lf 20223499)) (node (lf 32407670473) (lf 7330599735944200) (lf 32407670473) (lf 32407670473)) (lf 207143)))) (node (node (node (node (lf 83589) (lf 213303) (lf 83589) (lf 83589)) (node (lf 14911036971) (lf 23126890526) (lf 14911036971) (lf 14911036971)) (node (lf 53843653) (lf 12530062748716) (lf 53843653) (lf 53843653)) (node (lf 61707947) (lf 8314800894396430) (lf 61707947) (lf 61707947))) (node (node (lf 11286027) (lf 209257) (lf 11286027) (lf 11286027)) (node (lf 32664020627) (lf 25817546806) (lf 32664020627) (lf 32664020627)) (node (lf 108179) (lf 34124396596) (lf 108179) (lf 108179)) (node (lf 15195742769) (lf 7330053738222628) (lf 15195742769) (lf 15195742769))) (node (node (lf 6564361) (lf 52465731) (lf 6564361) (lf 6564361)) (node (lf 16793237037) (lf 14588952203288) (lf 16793237037) (lf 16793237037)) (node (lf 128735) (lf 17483234342996) (lf 128735) (lf 128735)) (node (lf 33353271) (lf 7331291494119466) (lf 33353271) (lf 33353271))) (node (node (lf 5299825684776764422) (lf 24470383668) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 28641168005) (lf 12803061609502) (lf 28641168005) (lf 28641168005)) (node (lf 27576901) (lf 14527773581362) (lf 27576901) (lf 27576901)) (lf 17347437121))) (node (node (node (lf 9710085) (lf 222127) (lf 9710085) (lf 9710085)) (node (lf 23802498703) (lf 26664) (lf 23802498703) (lf 23802498703)) (node (lf 6020685853485732878) (lf 7893829671742510) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32408721069) (lf 8386818906552334) (lf 32408721069) (lf 32408721069))) (node (node (lf 73231) (lf 212339) (lf 73231) (lf 73231)) (node (lf 10844766129644580) (lf 48822330) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 60999) (lf 7894518477127738) (lf 60999) (lf 60999)) (node (lf 32409246417) (lf 8315765919867940) (lf 32409246417) (lf 32409246417))) (node (node (lf 41760395) (lf 63555) (lf 41760395) (lf 41760395)) (node (lf 66945723) (lf 15413589075992) (lf 66945723) (lf 66945723)) (node (lf 59095765) (lf 16247764342798) (lf 59095765) (lf 59095765)) (node (lf 126697) (lf 6909079831214128) (lf 126697) (lf 126697))) (node (node (lf 14103628297) (lf 15419383005238) (lf 14103628297) (lf 14103628297)) (node (lf 8106588688450694) (lf 14042147085352) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64342693) (lf 16248990390376) (lf 64342693) (lf 64342693)) (lf 201987))) (node (node (node (lf 10228231) (lf 218447) (lf 10228231) (lf 10228231)) (node (lf 90673) (lf 25814925356) (lf 90673) (lf 90673)) (node (lf 13040393805) (lf 8458841213675566) (lf 13040393805) (lf 13040393805)) (node (lf 17074789935) (lf 6626089265810452) (lf 17074789935) (lf 17074789935))) (node (node (lf 75283) (lf 211867) (lf 75283) (lf 75283)) (node (lf 64843431) (lf 34143796296) (lf 64843431) (lf 64843431)) (node (lf 102039) (lf 7895343916161088) (lf 102039) (lf 102039)) (node (lf 32407659185) (lf 8601226628356132) (lf 32407659185) (lf 32407659185))) (node (node (lf 17055257) (lf 14590446446616) (lf 17055257) (lf 17055257)) (node (lf 66936479) (lf 7895338547451928) (lf 66936479) (lf 66936479)) (node (lf 6345578553394901072) (lf 16246159497252) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 66975467) (lf 9023990462998576) (lf 66975467) (lf 66975467))) (node (node (lf 8245948290253962) (lf 15421668114516) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31325522569) (lf 24460160040) (lf 31325522569) (lf 31325522569)) (node (lf 60657319) (lf 6626087655197704) (lf 60657319) (lf 60657319)) (lf 210207))) (node (node (node (lf 9291426234108932) (lf 207763) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 10703754299201576) (lf 30110433326) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 30253882057) (lf 16518473613364) (lf 30253882057) (lf 30253882057)) (node (lf 8953355324476622) (lf 7331288541329428) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 55913093) (lf 45696558) (lf 55913093) (lf 55913093)) (node (lf 25416263339) (lf 32271032416) (lf 25416263339) (lf 25416263339)) (node (lf 111305) (lf 7473132521691208) (lf 111305) (lf 111305)) (node (lf 125557) (lf 8386822127777830) (lf 125557) (lf 125557))) (node (node (lf 5262036981152760836) (lf 26222821416) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 50690737) (lf 7470927861274654) (lf 50690737) (lf 50690737)) (node (lf 117443) (lf 16246161070122) (lf 117443) (lf 117443)) (node (lf 6886012574028586078) (lf 9021518172430396) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 45438629) (lf 39866392) (lf 45438629) (lf 45438629)) (node (lf 61710027) (lf 15421642156072) (lf 61710027) (lf 61710027)) (node (lf 61197001) (lf 8175711867140104) (lf 61197001) (lf 61197001)) (lf 203051)))) (node (node (node (node (lf 83591) (lf 210235) (lf 83591) (lf 83591)) (node (lf 6319525391) (lf 25005945886) (lf 6319525391) (lf 6319525391)) (node (lf 58041037) (lf 7895341231806508) (lf 58041037) (lf 58041037)) (node (lf 16805844525) (lf 7329775907523598) (lf 16805844525) (lf 16805844525))) (node (node (lf 104075) (lf 207213) (lf 104075) (lf 104075)) (node (lf 16655124874386) (lf 28501911606) (lf 16655124874386) (lf 16655124874386)) (node (lf 6128138514200037396) (lf 7894517940256822) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17343765073) (lf 8596691142857764) (lf 17343765073) (lf 17343765073))) (node (node (lf 40184457) (lf 53577292) (lf 40184457) (lf 40184457)) (node (lf 16793233965) (lf 17475181236248) (lf 16793233965) (lf 16793233965)) (node (lf 108187) (lf 17486992439408) (lf 108187) (lf 108187)) (node (lf 126695) (lf 9020141366966314) (lf 126695) (lf 126695))) (node (node (lf 15829952974498) (lf 25812566068) (lf 15829952974498) (lf 15829952974498)) (node (lf 8036082504795268) (lf 8457464676646942) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28625445) (lf 15350799304764) (lf 28625445) (lf 28625445)) (lf 17346904641))) (node (node (node (lf 39129733) (lf 206149) (lf 39129733) (lf 39129733)) (node (lf 32124526223) (lf 52465704) (lf 32124526223) (lf 32124526223)) (node (lf 28105873039) (lf 12805209093166) (lf 28105873039) (lf 28105873039)) (node (lf 16524545476812) (lf 9023161265868814) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 23529856651) (lf 203659) (lf 23529856651) (lf 23529856651)) (node (lf 21310432889878) (lf 27699223616) (lf 21310432889878) (lf 21310432889878)) (node (lf 111315) (lf 8458430507424826) (lf 111315) (lf 111315)) (node (lf 32409244337) (lf 7331290688813092) (lf 32409244337) (lf 32409244337))) (node (node (lf 96923) (lf 66684542) (lf 96923) (lf 96923)) (node (lf 50683551) (lf 12527378394136) (lf 50683551) (lf 50683551)) (node (lf 113365) (lf 14525081352212) (lf 113365) (lf 113365)) (node (lf 125673) (lf 8386823469955120) (lf 125673) (lf 125673))) (node (node (lf 5370334616419582986) (lf 25007290426) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 10890807817) (lf 23386414120) (lf 10890807817) (lf 10890807817)) (node (lf 29151847) (lf 7328125834763272) (lf 29151847) (lf 29151847)) (lf 220075))) (node (node (node (lf 37556871) (lf 211285) (lf 37556871) (lf 37556871)) (node (lf 8737021481) (lf 30109909036) (lf 8737021481) (lf 8737021481)) (node (lf 15192072783) (lf 16516060864558) (lf 15192072783) (lf 15192072783)) (node (lf 6597710727469374510) (lf 8315214016566292) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 47003283) (lf 219519) (lf 47003283) (lf 47003283)) (node (lf 93849) (lf 32265789516) (lf 93849) (lf 93849)) (node (lf 23374409) (lf 8458431312731200) (lf 23374409) (lf 23374409)) (node (lf 8495820645179568) (lf 6626366559638566) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 38679886872) (lf 16518886776856) (lf 38679886872) (lf 38679886872)) (node (lf 17480565742750) (lf 7895888303269912) (lf 17480565742750) (lf 17480565742750)) (node (lf 17622443342040) (lf 14522670142502) (lf 17622443342040) (lf 17622443342040)) (node (lf 17488499299514) (lf 8597929972496434) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 14642600491) (lf 17483252431956) (lf 14642600491) (lf 14642600491)) (node (lf 8177645701663940) (lf 14182002491432) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 15194165801) (lf 9018624975064072) (lf 15194165801) (lf 15194165801)) (lf 199973))) (node (node (node (lf 9293627408781830) (lf 218465) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 32397157037) (lf 47737908) (lf 32397157037) (lf 32397157037)) (node (lf 8459670569720008) (lf 15420568410164) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 8953355323415726) (lf 9020138414176276) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 14430743) (lf 34356) (lf 14430743) (lf 14430743)) (node (lf 65894067) (lf 34154282096) (lf 65894067) (lf 65894067)) (node (lf 63069) (lf 15420038889544) (lf 63069) (lf 63069)) (node (lf 16807938645) (lf 8389845784776742) (lf 16807938645) (lf 16807938645))) (node (node (lf 5263726381305709572) (lf 42793000) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 36419) (lf 8456227726056478) (lf 36419) (lf 36419)) (node (lf 118467) (lf 17620550615082) (lf 118467) (lf 118467)) (node (lf 13449173917031518) (lf 9023167439884348) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 62216875) (lf 24467500056) (lf 62216875) (lf 62216875)) (node (lf 10891859525) (lf 30097326120) (lf 10891859525) (lf 10891859525)) (node (lf 29153899) (lf 9020136803563528) (lf 29153899) (lf 29153899)) (lf 216365)))) (node (node (node (node (lf 99979) (lf 219451) (lf 99979) (lf 99979)) (node (lf 10628985224973326) (lf 27690310686) (lf 10628985224973326) (lf 10628985224973326)) (node (lf 62233285) (lf 16515792429100) (lf 62233285) (lf 62233285)) (node (lf 15195216429) (lf 8315213211259918) (lf 15195216429) (lf 15195216429))) (node (node (lf 44906123) (lf 203119) (lf 44906123) (lf 44906123)) (node (lf 15719492147) (lf 34139077686) (lf 15719492147) (lf 15719492147)) (node (lf 7755433910044820) (lf 7895342573983798) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 17343762993) (lf 7330466055086116) (lf 17343762993) (lf 17343762993))) (node (node (lf 79387) (lf 55617603) (lf 79387) (lf 79387)) (node (lf 25953662637) (lf 7893139524179992) (lf 25953662637) (lf 25953662637)) (node (lf 8811378329097370) (lf 14525078206472) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 66973415) (lf 8601227433662506) (lf 66973415) (lf 66973415))) (node (node (lf 6587436581) (lf 42793012) (lf 6587436581) (lf 6587436581)) (node (lf 20746823) (lf 8458839066191902) (lf 20746823) (lf 20746823)) (node (lf 62247653) (lf 15972898492476) (lf 62247653) (lf 62247653)) (lf 34560926433))) (node (node (node (lf 84613) (lf 218441) (lf 84613) (lf 84613)) (node (lf 45962895) (lf 58769448) (lf 45962895) (lf 45962895)) (node (lf 32132404879) (lf 13217525956654) (lf 32132404879) (lf 32132404879)) (node (lf 16317982808236) (lf 6274108103346196) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 27824823943) (lf 211325) (lf 27824823943) (lf 27824823943)) (node (lf 93875) (lf 50395200) (lf 93875) (lf 93875)) (node (lf 111255) (lf 8952248670928954) (lf 111255) (lf 111255)) (node (lf 34557254377) (lf 8597928093448228) (lf 34557254377) (lf 34557254377))) (node (node (lf 113341) (lf 13423691717656) (lf 113341) (lf 113341)) (node (lf 49114783) (lf 7050088977301528) (lf 49114783) (lf 49114783)) (node (lf 65119) (lf 15347303339044) (lf 65119) (lf 65119)) (node (lf 119513) (lf 8317829114798128) (lf 119513) (lf 119513))) (node (node (lf 5372024291182003210) (lf 16518897262656) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 31325523653) (lf 28476205096) (lf 31325523653) (lf 31325523653)) (node (lf 31247911) (lf 5992631513925640) (lf 31247911) (lf 31247911)) (lf 206089))) (node (node (node (lf 39657095) (lf 218453) (lf 39657095) (lf 39657095)) (node (lf 15179471401) (lf 45639726) (lf 15179471401) (lf 15179471401)) (node (lf 15192072777) (lf 24460160052) (lf 15192072777) (lf 15192072777)) (node (lf 34288819943) (lf 8315626333429780) (lf 34288819943) (lf 34288819943))) (node (node (lf 11422413333) (lf 39880216) (lf 11422413333) (lf 11422413333)) (node (lf 8202774059) (lf 30118821966) (lf 8202774059) (lf 8202774059)) (node (lf 23368217) (lf 8951424842508352) (lf 23368217) (lf 23368217)) (node (lf 124531) (lf 8174891259944998) (lf 124531) (lf 124531))) (node (node (lf 22051) (lf 17480959458328) (lf 22051) (lf 22051)) (node (lf 17070641) (lf 16513108074520) (lf 17070641) (lf 17070641)) (node (lf 54885) (lf 14523476500522) (lf 54885) (lf 54885)) (node (lf 17346902589) (lf 8176268602279996) (lf 17346902589) (lf 17346902589))) (node (node (lf 8200149541) (lf 30115952736) (lf 8200149541) (lf 8200149541)) (node (lf 8177645701663880) (lf 17480549957672) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12673603213496360) (lf 6626774849970184) (lf 12673603213496360) (lf 12673603213496360)) (lf 208165))) (node (node (node (lf 20437077124) (lf 200035) (lf 20437077124) (lf 20437077124)) (node (lf 16518490709164) (lf 53516340) (lf 16518490709164) (lf 16518490709164)) (node (lf 16522794081480) (lf 15421642156084) (lf 16522794081480) (lf 16522794081480)) (node (lf 17343766125) (lf 6626091413294116) (lf 17343766125) (lf 17343766125))) (node (node (lf 40185479) (lf 51211318) (lf 40185479) (lf 40185479)) (node (lf 33737762475) (lf 6766277536267288) (lf 33737762475) (lf 33737762475)) (node (lf 38427) (lf 8459669873934412) (lf 38427) (lf 38427)) (node (lf 6705727163172169780) (lf 6626779413372970) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 30644978820) (lf 15419380383788) (lf 30644978820) (lf 30644978820)) (node (lf 104131) (lf 15414394382366) (lf 104131) (lf 104131)) (node (lf 120483) (lf 15971284734000) (lf 120483) (lf 120483)) (node (lf 66975471) (lf 9023579756747836) (lf 66975471) (lf 66975471))) (node (node (lf 62218925) (lf 27420301336) (lf 62218925) (lf 62218925)) (node (lf 5984586550283113540) (lf 34124396584) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62773995) (lf 8388192490790920) (lf 62773995) (lf 62773995)) (lf 201009))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb782e67e68b3a2c89f1e6fc9bf616286f602289367da87315d4cb4e0bd9b8a01380660179bf26dc86f624da071459c2b62cd85520b843eb15f83e920dcbee31343eb6e89bc20b482f66e283ea148a0de0bd9b8a16e82b68368fd63f083720db8ac200283150facfd66e89bc20b482f66e282b600d801a011819e06b81aa0699b72017975283485262b68af636f8dd63748dce7008b3615682ea3ec8fb645b914244a8f8a459a0e2600839a20d9bda0fa9bfa07182f66e28b366919a4a24889266fc87321cd9f6a1fa9bf634a8c5120dc2f66e2855a2cd88366fe8ec28188c5520dc2f66e2855a0179a4669281c624889266fc88361cd58030bd9b8a01782b61568b360ba8fb64508f8a3f59bc26eea0a20dd8b762de811a6fd9bfe6db9802839840e81e81c5839c2f66e2805e0ad855a2cd82ea3ec916e44a8fae45e8ffe1029bfa83984ce7ce86ba3ac9c061259169839cd3239d9c05600c49660060e30bd9b8a0e883a60e69bb9834c2f66e2a0d2837c3be0e99fbd834c5ba0bd9b8a0ad837283657530bd9b8a3f58fc26e89bc20ad8ac20c5800a0299b6e5d485ba834a0db17a9bb9834c2b60e9836d5d4cbea0bd9b8a0699b7200d82d21498dce700855a8349bfa5d4a0d66ee8bf61259bfd834cbea2fca0d20e79bb9835c3ee0e660d32fc8bee6ee84866ff60cf00a8521161c58606a8529832c9c626960c7374a0c339f89a582fcb422f960bb3558be582dc0ce0cd60b32e789a57d7c08a7d760af048818982ad002445d16e44560a72ff8c71828c2be3f08fd60c5800a0dd609f3f78f623e7609b11d80c20e58ae60ce60973739c01824cb5631c608b8229c01823c296062608b3b08635821cc1a28f608345b912981fc3a27ff607b24889266fca0771bda07320f87353e6c6ea2cc89261c4483720d881a28f42f701f82f53dccf723e6516b3be86a537fcdfe0718f6645a606337f87ea818606f2fb8b6e81b42ff0b182fd81bcc4e2b3912245d90f90bfcb4a0bf42f70bc9bda8119c020bda00a6f082c60bf8b4a2d59bf66fe8ec281b8dba36b978a0d39ba23d298e212b848e615606f8119c020bc9bda6fe8ec28029bc234a82f6645606b2d5a0670b182fd818c92224987366fc605f03189a5816c6f61cd60572e18be5814d142459604f80691250bcc2c601f84020bc60430308331806d17a3ff60170ca832e0098ae60e75fa70b1a0410bdc2f67f651330b19fa50bde01a0bd82c644c9bce80585ba15f85261488dce0699c021559b7144cc3de6eea01a0bd85be8054f6b3da913180cd1763f0601b0afa0066ee4b270b18b25801c3de7f642f70b182f62c9c3a280142f70b18b262d584060bd4f5b39b9bf52c9c2c6810a0467009fda0f79bba6fe8b268029bc20b18ada2d29bf634a84026f6853e1558ec26f39b727ce9f1e448a0323d68fd6806604b0b1808e2d882fd811c2c62d7a04301f82fd807e01e3f04fcb09c9b713d8cf623f2510b3f98ace3da91097efdfbe6ee603f2fc837180ecc6e80dcc023018a3d806c3a280660331689f8580bcfc245d8ff980acf624458bb53e3c5de3e360273f58f5a808cffa134601f3d6910e2ed601b0dc8bf21019bf9805c4026f65feb1d88bc13f6d17a3f642fb0b1844a80482fa2b48ad67fa601300480160cc8ae60e5600f1128391802c3f27f6600701f82f1800cb5e7ff43030b183017ffc2c601f83017fec6f60238b621cb5ff71bd808e2d887313e3cc0a0e64f673d98f8d7fcc2c62d282f57fbd1763f55feb0cc80260e55fe72719fe329b89417f7d16e41a5fdb01f9fd17f5c44e0e35fd30b182f17d6c2c60239f597f3d12a7f2d16e3ec5fc72cb805e0bb5fc330781420e65fbf1779bd97eec6de1935fb73028c7d440cf624408acd7eccc160e55faf3149fab3f591764485fa714885260068ada0c05fa32db8bb57e7ca5e2708aa9320c40a31ecc7a2b58c813e7c2be029842e0c5419b4678f9d065c19600981997e6db8a6f6854e6dc5ce37e69ce222d889a5705f9b738959622895897e5c2d2093825614b5ce356895ae22a9585722dce2722855675c5ce3154855a7385f930278b760c55f8f0508a3d7e2c136302839d7e1dba26f084166ee5f8336885017dfca8624489c22695b8f0d3833e6e35f7b2a189d63d18aad7ddc24a0a65f732a29f4d7dbc2ba0ad82be73d5f6b1e5877e2695f673058ce57d8cc1a0e54eab18087c33aa8ea62c347b71f089761ed5f5f1bd89362d687357d6cb620c04c0f3048c0e28f5f57093825201250b34398bc746190b12f0cbc62ae8bc1427d1864394f6f1f88891256ca0227f8966258895a3b88c8e46b88563db909d7d4ca8a1d187d623188857d3c7462235f4b1d18a8623488857d1c7d62114cef305839d33accee2b98ce97d0cfa243c91ad7cfc38e0e582563068c1e28f5f3b2fc8c4d7cdcb6e2fd8ca97ccc4920ce5f2f14385757cac1ee06f82217c9c50e18285617c8cd0e3409ee1049c12604b8a3d7c7c1a614a5f1b0ad82e5) (ReplayFast.packedGroup 6 0x83cca7e83c612326d88be2a7611f2468a3d846cb922f960b72a189d682d46372448635845c552759611315d902345c90213e4d1723e4610f38b8e262c360638189199458d16e458610b33288813a7ce9e3a68b0d841c91a3a68dd9840c43679b4943244894124ec71624e60ff244893943bd0f243b41131d389a5043c10e004811181bcbd681b60bb2e18b3e82e60fb2d08e0d83dce8e1848ecd83ccc923b960ef299828140ad05e40a601b189a019825ca86275a09583acc0a0e560e74679199838cbe236e60df0768281836ca7e3878ee1835c9f23b360d32f88db5833ce1e81e60c707581ce01260b72998aad82cc7461ef5183461918142dd0b63b3917246260a31438561825ca663d38aad822c50e172607b29f8e8a3c5a01a3b8a0734609186468509f427918181bce2a2a38bca2c38e9e32c8f053e8d0f23e86063467904d806cf16803ce8a3b35f9f2a19f9d0b9c0660b95fd72718a6e24f5fc729a871624f5f4b1f89f497ecc12a11e9fb13f0c0e63ddcfc245d8f757efcc163385fbb2c68bb52e7c2ca2e7a0b57e6ce2e82c41af2bd8afe06b852d7e1cafe2b980b60cc4f9743c8f957dac3a231c5c07302812a8355c038068fad6eecb926ee5bff2d38c7d04fc13e28f5bfb04a9fd50fac2d20fa5bf727789a56fccc0a8035bc32bd8c716eec0c20ce5ba32fd84360468375691c45e2e4a041411c18a02f89a53f5c1a6148c2d21484fb3520947e3c994853e3cb86338463b046842e0dd4637297894118cc1366e841c704a8159013c57e18e82f66e286326fe804e0f283b67ef404f18c9bfa0bd9b8a0719a4a7008b3618e85ba01382b63e383fa6f690463b0863618c9bfa0138f8e0f59bba2fc81c66929c020fe9bda3b090460bd9b8a2cd863a16e82d20ad8006017837a6dc8fde7c7916e36f916237e4f8f18c9bfa0719a4a70082f66e28f8e0179b7209c9bda4118ec26044f8f0719a4a70082f66e28fb24118f8d3ecc2f66e281c66929c022cd863a0ad82ee8368fb245b912a3ea91763f586326fe82f66e281c66929c022cd863a16e804e0ada03e10486d61749bda13f8ec233d9f3918cc63a691825618c5a4b0b48dce14a5a4707182d2375852918cda46692851e18c506f437906d6e8c4520e5463301383fe18c50470b482f66e2855282585293adcb3e31b473780c8fa918dc2ee3ec916e411863518cc1c60b4852a177cada2bd8c7d071c63a0bd9b8a6919a4a00d801a06b81c60e887366f685de1799bba0ed86326fe47370e8863a0bd9b8a6919a4a0ec83ca6ee9bfa17f8633056851f208884228f41c70bd81a66dc863a147819e16e87366f69f9a3ad9bfa18c9c022d382f66e2805e0ad81c518cc2f66e2805e0ad8b360bb8fb23ed916e45090463e281c218c821a45ac6ba16d4eb706982f61cd9f9a6f69b7218e85ba6e282b67f18fb245b904682281a60bd87367e69b8a0ad9b727f18fb245b912a6f682f66e28b2e18e8e6e3999bf67018d223ae9f3a8364737174863b1cd804e45a86de1b99c0616a9bda0b482f66e285261488dbe373819e06b81a67009b727e68b363ad805e18e8dfd45ac57e45a45872078a3d071ce0e24881c63e291423ed85860bb516b1cd82d20bd9b8a0ad85261488dce06781a67009b722cd805e15682ee3ed91423e281c208685b51cdc04e0b482f66e283a21cd9bba0ec91691cdc3a21cd916b7ee9bd91cdc2f66e283ca6fe812a3028fc918ec04600680366919a4a24889266fc873618e9bb91cdc3d63f29fc22b58c1a1cd883a28f463b2499bf20bd9b8a0ad8b3601782ee3ec916e411912a6e88b462d49bf66fe8ec27ce863a20d8d221ae9bfe701846a45a5ba32499bf2248804600682f66e28b361cda07a1fa9bfa3b09b6f2fc8c55600cb8a2c357531b584661404fcb0f5839920dccfa20d458b33ea06d0dcc74e01242df1ba89261c3404f6f082f66e2804e0cf9ba216082d20d69bf62e4833603280ce00a9a46692a0c614a404f6f082d20b7858216285ba3f29bba01383360bd9b8a2ba8b9a2e49bfe6fd8b220dc404f16e80c25d49b6e373804e7004fcb6f082de162847216082d23f297520ca43730b482f66e282b60e9841e2fd83723f7916e3ec82e60179f1e6dc575316091670b4802a14a4fcb16e85820b48aea373833a70080c26dba0da013c2f66e28b360ad841a0e9811a0db8fde45b8fb201382e23e3dbda1568fc93d6c2d22b98af60ce802a14c458b0b785820b48f5a83385893d6c2de16082d22ba8525162c2de16082d20cd43eb00980360ce8aea14c42df6f082d26e882de10484227e184266db9bfe04d8c1617a839d0b7dbc20bd9b8a0ad83ea45d8faa0139bda16285860b782e5161c2f66e28b361619c01162c2d20bd9b8a0e883a60f09bba6fe812a3e345870bd9b8a2c88f590b7c05e3f2404f0b482f66e282b618183be4599c0237382de6fe8b2e0b882e67e6804e0199f1e0699bf224d85ae07842df0b48dce16182f66e282b66919a4a2d39752)) (q (ReplayFast.packedGroup 6 0xe56093302a0918b5cd922a962d33a58ee18b3c12a0e562cb33488ce22262c702da1a18b0c6fe28f62bf33288818aecdf685343230e2832201262b73a78f058accb4e8abcbfe2c3614f3a3a14d8aac46233962a729c8a3d8a8d0723ef629f276a2858a6cb521cb629709781720a6629305782998a3cc8e3a2a0e63b9628b1d789a58a1ca6685b628324a90ba204627f42391ad89ece8e281627707ca136387a27325a91a589bc5ca410d042465626b1d18881899c4867d9497b25e89a208e62630208729897c73e7e461df29189aa22c8706877625b05b817a0124a7b0308a79895ca727d582817d1c8ce7d1625338a8f05146c51a376624f2d8a059892c1fa7dd6247282828143ad09a43a624327e880988fc74623e623b2448a3e24f8082207a1f988dc1ee0886233020872d88be1923b1622b4218811889ca7e07b8e1e43291ae3b76223215a1263b7621f05f9f75886c12205661f7235a1f5885c2127dd621329581be37d8931883c076040620b2718e0a1c6a0fd881c0ae040620346981ee25a411302f811187fc9fa3b761fb049815921fcc0e21f87e587dc74622161f32d38c7187bc7da28f61eb2758f462ad420b085820942cd0b224a50bb42290b9879c862878e1263b961df24b8bc64398a9d876c20601261d73a28ee1874cb5a1cb61cf1f58881872c73e21861c7275a1c32998aa986fdf1a70084dd859c7ca216609b2c89f1981bc20606c603f3038ce5805cbc624b60132d1872d7e4c7ca2155f3f3248ee97ccce8a83c5f2b2d187256fec7461eb5bf301b807624f5bab0859b8f02e89a5467c72283f51872d38b523a0899a1eb420b082804945ec7fe215909242051770b39f3d45cce1e15e516f3cda06d457c9b27ca515b2359ba9451c4ba85942e72ce82e5450c2ca6fc51370b3a015449c2ce82648372c58835447c3d66fe4fcb0b38fc918ec2ba18e51070d29b8d43fc3527e450f30afa03d417c2ce804430f0ae830d29ec2ca7cc43170ae83150c7c2ba0c743130ae83110ddc2be0dd436f0af836d0dec2be0de437f0af837d1c2c6ea1c2470f1ba870d1c4c6ea1c442e30ad82e10bbc2b60bb485b29e885924cc90a24c492b24289292a7ca762a74ee329f8ee10a3ca820a34ee729f8ee53b7ca7e3b74eef29f8eed219ca7a219486329e8861215ca7a215485f29e885d0bac2b60ba50434179041405d05e40550cb43c90c941fd0f241f400f45b800d3ded16e3de50d345e90d1419d17a4194faf45e8fad43ed17a449508b45690893fbd15a3fb496b45c8969403d1724034dc74618dc5433d186433508746190853fad1863fa4a074678a0540bd19e40b4ff34678ff1412d04a45150df412911d42ad04a42a507341290713e9d0de3e94f874378f853dfd0de3df4f8b4508f892b3d1762b350db45d9135371d15e3714acf43e8acd435d1062b350d343f8acd281d0d628150cf4368a0525ad0ce25a50cb43489693d7d0ca25a400f3d7800d0c6c2ba0c6612329da121810c5ea0e48af60e3803614b493b2718a6a24e4eeb29f8ee97d3c8d67d35fd72449fd53e6c0623e65bbb0b29bb96e8c2be6e846330b386317ecc2ca8105f8b0b39fb17ddca927dd5f630b39f896e2c2ce7d84f6f2a28f6d33bc2ce33b47271bd87251ccc6f61cc4ddb2468dd906cc91e06c43370b283350cec2ca0ce438f0b3838d2acca862ac4aab2a18aa92a9ca862a943330b283310cbc2ca0cb432b0b28329251c912251493f244893d1f9c6fe1f9472b1bd87291cbc6f61cb48872a288852adca862ad475f1be875d0e7c2ce0e743930b383910e6c2ce0e643970b38395222ca8a22248832a28881223ca8a22348932a288913c1ca8e3c142f70bd9b896f3c04e6f3452f0b4852d14cc2d214c452b0b48529149c2d21495f1f0b49f1d0a6ca920a66083274a081701c2ce7015a470b29a457f0c2ce7f042fb0f482f986eca662abca862748aad86dcf0a82d61b32a189d62ab61af1d289a586ac02a07861a72f88e81868c06a03f619f08489a5866ca8a1d189a5862c50e77261871e289a5820ca8686151532a189de3d1a18941ae08241a507b4549079865d192423d0f2423619342f9191863c30a779618b23a8ab5861ca622378aa9860d05a1b2617f81886c97d3ccd27d3519b4678a7e4668ee185ece96836617724789a57d3ca920619f4d24bc90a24b61731f2880985bca862ab616b1cf8779454d172454610b2cf8b0d6eac74684250bf43c90bd6e4dc0a6e483466ea50934679091859c4c652c60eb0b3a0e9841ce82841a06d24ec91224e5fc72449fc5455d15a455616338b8bca3a0457b0c28579857d1aa3fdd15a3fd615b4609051855c7d628f61531e189a5853c61a3b3614b21d8195851c2428505fe72449fe5850c57684fc5ca4079033461903184ec90a1c1892984dce8a836613301a8159406d19e40660df29ba0dd431d19e431896984bce3638f8b0d7f8c9127f8612b2a188ea2748aa5416d05e416612746a909b4569099) (ReplayFast.packedGroup 6 0x2708a5e83f5b7b6de9b920d4835e7425d073ab8a3d702df0679e8d067c25bc733888916e9d24a0a891c16dedc0a77b834276551076de9bc64419d060d59ba5959c9161be8e72958ce5226945f317c8a3d76fe4021035b9b2739b99750c6fe1bea2bd6f1db7a6f19d420d09dbd8b8c6f61bea2e1957c9ca956ca6e24f6557272893d954c9e624586fa38c8202269654f174852d952c4aa7814fcb04a8fc941ec8aa85a907a35465473cda251950e42a31b8c023c1653f26a8a9d88bca5688b89313b5c8d66fe4a03297893d171cf1683645c31718a021704ecb3b289ee3b5651b30e8d4d90ec136305a4396b3c2a24f85a871cc884569fda869469ace0ef9a7d946c3aa9465a876be9a860ec9ac183ac12a83a865670165135b996420a89839690da426be5b0700480260565aa39449aa20ef83ca6c15aa36a183c66a860770208b5281d5b176aa9b560ef9b1594eccc632e8b0d4c6c2a250553174c5931a2c3653704aa0e994cc2d20b38601376cdda2c35ae36b89ace0ed9b456b8c3b20f29ae194bcc222c3602f029a02d43fc2ba43f652b02d80fd949cae60e565238df8bb5947c2ce0e68afa012651b0e99a91945e5161af86c26c565176be86c66d565136d19afa0f09a91943c12a0e3650b0a796e1941c29e0a9963d940c58e93fcb920cb64fb2d2a4f701c830193cd0da44364ef3ee8f7e03764eb3df8fb9939cd9e1415a2f68b8f2268864e321495c1690da420d59a91937cb9a0cd64db2bb832601264d72e48335934c0b602b8499933cb9202d8335932cbf20dd5fab7ea9ba1625cc8e62564c72e6832d930c0c20ca64bf62c8f123c398a192ecbee31464b72149f3592ccf2e3c598a9620d8763c4988192bda926be833e6ad64972e4a49592ac0b60cc64a702d8329928cb920cc649f1cda475662c9b6662649b2cd8dc237e64970cc80322c36493027a46d923cb9a0cc648b3ff84d168acf323c78f2a68a64871dd8bb9920cbf60dd647f344a47b2db8bb991dc0a610ea46d3d7c89e8b94dc73718f5d91ccb862a28a8e2ff8d56337646f2de831591ac11a7f557af04d8ced5ead7b25eb889e5ea64670398f7a40064630c5a45f2eea45b4378fd1915d41a914d47e0a893dd15ccb9a7ec456f15c896615b644f27789e6042644b04d84760e564470159f19910c0ce030888590fdfce3145fd72fd841e1349fd60dd6437029a43590ec4860e564372dda02f10884d280b831590ccaba2b08c5190bc0e641c8f8167ecc9e3b9485b1cf88a621659eb32588ae21759e367a99e222999f9676c8ba22b88be67659eb22788b267a642b2ff8c6d909ccc21d48881908ca6a1f588ce3188722211641f1e78b4601d8731906c99e1e28239404c9ae40464172cf8b4e3a0641326d88a62a7640f26da40b2938a9d162cb1616260f33a5a0f1901c8ae323894a3b7894e2578a9e43a8855252d1aa46b909a43b88562528a9d900c12a0e763ff01d8b461e7872d8fec3e27ff5d5f11583956e6c1da24f5b7b6e6835a0d383626de5b9b757835e0d19b99757dd5e6e063f7305a2cd8fcccca23c8db98fbc1a614c63eb0d1834e74e63e70c294558f8c8ca2a95e5355593f20a8942d74bdd2e76783ae7535e171519cf177ecc160e45d5f0d49cf9745dd1677e9e520e99d5d77ec3ae0ed9d35745de1677e83c27455fff2d59ffd29ecb9a29e63df29789c285b63db50388ba4ff63d72928a9d8f4ca4a22e8a9d8f3ca4a22c8a9d8f2c17e05c80498f1c8f236e887636a63c3021808e24f63bf29ba0fd8eeca6e0a063b72938a4a63c58078ed8c3a30d98058edd8f230f98118c7e31e43963b329ba2818ebc9fa215627f1f28c8e202a27e3b763ab7e683398e9c99e08388861f8c7e20125fc72719fc58e8cc061f9639f27187bd8e6c07a020893d8e5dbb20879ca58e4c07e81a638f3a38ecd8e2c12206463872b685258e0cbba8dfd0de3ef637b0928a720a063773a5a2e58dcdf1a1cd83158dbce1e15d636b14f85758d9e2a21c2606f096a06d8d8c24a0a0567b59b850e59e635f2ee80e68d6cf7e446635721d88f98d4c7ca21761db083a1d98d3ccce36a62f3298a2f18d2ce8e30d8ed1093c24e1f98a3d8d1c24e148634309382818a0c2561908281404ca521c1a281158c93240485618cfcc463b4633b404a0a18cdc3a60f083be78963330ec83b679a61ab004a1a98cbc0868cacb5e0c063272358db52e2cb8e2e289a58c8ca4624c631f42188098c6ca5220290ba24c631714395318c4c2a24fa630f0af83a60b962ff0ec83be78461178bfa30e8459eb18c3c53e1519d818bfdda68bf9f018b9e2e62a7502b40a90c18c2c70624b6307864a00d8c0cdce7c7436f046841a0db4ab32368ab183ac3ee83a62ff14d9eb50e1c3862c362fb01e81e18bdd02a46c501342f90118bcc8e62ac60a3186a0a18bbe0e685e5fd73f68ffd1c7c71e0779fd58bacf6a31462e746690e18b8c9de2f887ad8b7c016040512704d91257d9c8867d962db305847a))) (q (q (ReplayFast.packedGroup 6 0x9c7c62e9c767cb37da7299f1ca4e26a90b59f0cb4e38367bf3a28ed19eec91e246852989fceea257a27d9edce5e26967b32f28b0d9ebe7ae6758f2667467af3c68f12673591b9eb991e3c999199ebcf1a3c499159eadf5211ba77d988c7d6988671f30e8ed1435cbe21ed4def3788dee43566bf00c803e1be818a22161cf2a287d6233a71e8734bdb227a6bd2f3cbda2f367a701fa6ed2f3cbce2c362c3245a2c19e8ca4e3b4679b9e6956599ecd8a99e679f18599659e6c8be55e6797293a00d9e4c7d6222678f4278ed19d5ca4624a64273a38c3a9d564232448a8a1f588ce909a421855ca8a85562cb1f5a2c99e2c162571678720c8822220418305d818190be42e1c2678341991119dfc7d6231a2699b2c14a0626423908a6c9847cb0e1f0a11d8afc7d6233a2bd9dec7522695f437d0828d98cca4a98c6533095a531641c0562cb82e927ac9ea21558f763da1de64167774128fd19dcc93e8748941021c0867f4676f0d2a4917f9e2fa7f9676b021a62915ec1f215e67672d48b4e83f67633c18cce1a8675f2b98c71410c2423a390419d6ca5642d50430da861e30e85ce4108ed19cac62e9ca67571878ed19a9ca569a9675302b80499d3c4360df674b575959a1c195b19d1ca12180674353984b657a673f12994e59cec82a898673712d84c65db6733278a59201262432b78049239ca622398aa9451d14689094819cbc46213d672b30e8ec99acc0c206266ab1ffa6aa3b1625f9ac8cca2368a0e28488822668f05226c89a89767274f984b65036723095a0dd1c5c7166e6671f2608a3d9a5c7161ed5fc77f1814a9a5671b12d86c995fca62232a57e873671712d950d9c4c8ca2aa47231c89b919a5c71e9a5a2f99c3c156193670b4128fbd9c1d3fa22a94019c0c4c29466167227a1659bfc68a14066fb18494f19bdc6460a066f397280499bbc3de07166eb0e8a1f91c9cb521c966e786090c19b8c4ba51f633f296862a8cf66df296a0f59b6e15e11066d71f190cd9b4c9d22348aa59b3cc1e1f966cb1f08a3d9b1cc369b0cc3e52d463727086359afc95e7e443731be83719aec9c28e6a6659adc14608266b33cf8ab19abce423c166ab1c08dde6e466a706f90b59a8c3a67605f8f7e39175981ca5a981669f3df80e59a6c75a2e86697082a65989be26e85366937e68335741cb022be86fe7415bc72bb86fa2be86fe6f1668f00481599a2c89235c88859a1c1226c966830f68c7999fc3f28eb5b2702b818969ddaaa69d85426c9624f023a24d99ecd5e3c16677021a065069c1a614b66731d588f599be32e7fe9b9199ac32a0cb80ca7e65e937bd9e920ef9d9d999c9c218da1d228066630998a3d3dbccda3db665f050839d996c74e83260130ef9da1204cc0a0e6480720189ea204478f1e3a011995c6021949f1d994cb523018c6d993c0ae03f664b0f581c5991cb5a020a059990ce8e3a2997d98fc3fe31e663b25c8a3d98dcb4e2d48945965d65e186967573cdc0e0879cf12a0ca8296566331f2889e327894a3ba662f227a3d54bccb560c043230b3976e4bc832198acb5e81965f37f9a5f1989de2e78483be74c66231d58891987ca6e28f661b8eb9d81985ca8a1d1a0c9060c182012661343989fa4218801983ca0e28d8281981ce8e9814c5f3178b0d8fce3f236a660b22c9521981c61e8cf660358d82a25b465ff0a893ed967c8d6967623f1eea23e1ed65fb3a2a2e597dc0b604150b322c870642c8a9d97cdffa25165ef22c9595962c9ce96265eb0da85cd979c4c652165e31b2a15a3b265df325a351976c0120058189975c4c64f7624313184c25154ee3452914e83990863b889ef27ba2418bec1d20778049781c60a184860e6045c3f8be82816d9dd468cc9e056d7db026d78d126d95c1f7169c1e0ec9c3d974c6fa24589a5093c036247824d973d57288494f578fdb9a273a1d29625d2f74ba5ce0f083a678f65cf7a483b678365cb07d81b1971c7be1ec8b46816658f29b89ce96365c302ba5bf01a810596ec2a651365b7510a5b30a995cd96bd50a96ac2a650965a72789b9a076879208e65a322e88a256f40f3468903217240ef03b800203c659f334a269966cc8e3baa1268d46597090a2793dbc1763db659307f80f608e658f6e6a58a2d6a39a1cb658b0769fe1961c60e13086c9960c9d22348aa995fc9762aa657b32388a2353630b294a30995dd3da936c2a650264970b2a49590dc34e90d64073c6a4058d2ca5a8d2487f283887d461cb3e46159e30b2a4d9676d9da67865733879f3d95bc2060a6641b25da4198ccc3a68cc656b3c39f317c1ca8e7c1653f291a53d171ce8a17163e3298a3e1757cc1675763af01c9fd1884c9b2884515b2a391590b9c2b60b951430f69141447c2ce4474a032708a0189fcc8e8eb8ee51f8c88e22287561f860cb244a0c921fc13a21f517b1f291797c2c2620a65f0724586fa2798e2a2695def184a34942dcdf642d8931765c9ca8ef5d0b228a27d6e6ca6e6e65b93) (ReplayFast.packedGroup 6 0x48f824655c82a21969441575cf528bc55a7468903237c555326d88b298194db427a3d548fc24655c85aa48f94da510940654b82a2573552f091a09655c54db54b940607b9506554850e091957253695da387857640891a685e95a6a4455bba169c3d569cf1257554db091867655c40f314380f285e523f09185b255c4df33a3861e97a496346891a646c9032408905a170923e15b494b32787ca25299f9091d5d637c8962554a8fe091496325894da5768df2573a5b619fa905258cdf296d8df257395d63cb86921a1896255454db53694425758df21a682461a39551563c95e21954db37ca5b151eca667de4df329995d699795da3c58df254ba13646c905a7de95d254186261b284c651e4df337c94420a7a8f948fc4161b2523b87b8b0d37ccdf2554923a19f952d48ec9d648e95d648f8626541523f99795da5758f1684d91b24168df255486869c694d937ccdf2575523b5748f468a1510b033833137ce65e5768f162588212275a0b63d195d237c91a246a91824269dee5698a667dd8aaa1a4a082057889623294da56395ba324a1c937ce0f21a494d9326d16e3a6a545258d52e25895da387a1364699022326940607ba8f5326d52e25895da84d91aa42691a2460903209186123a3a29e8708f4622595d277b95a682088ca56395ba323873e21589fe172850e5414963997824757382aa501950654b95ce1438a4e3cb86123a3923a48fa916a4284125768e1e84da0ce96d91a246991b23798df207e903246090224169f7617285c23b49f2e1b2815e06189fe09183ae2fc896256e83768c08c9a442691716e86baa4286a5a44e096573626f3a3850e186a26da42e90e573a5b61a3869a1a7955254b94da54195d6143860a3cb947a12b830aa4286c9a43cf3a8a7690b413901a15b61c3276a1c1a41d52e5368f22575a13646c905a54186261b284ae51e690318986c9a3fd5ce0aaa8fb16b9405a3ddf2e54168f3818a179a3bdefa76083b678b68eb3188b0da39cea219366370e586560e6609f8278639610cf229519841251e636251894220f89c688c67af3be849633a652f11d8b927ec59cb245891a2898a2a94b59c39eb99c26728f0e67168e32d18731a37c7f61db87092adc9da2ad48c3340885223068db25f859aa3268d73cb98350decbf20de68d31eaa185a32cb9e0cd80ca269649f7f382ed7abe49e0ba5d6321494d573ac6d61405cd30eda8c9732cb7a0cfa02d724c026005810571fdc7e7ab9cca15485367345c7f71f9c9275f854a7555c9314e85567585c7f71f9c8214f9c91732deae732854673a5eaf156854e1509eada33c02600580fda32cb2e0bb8faa7fb8bf218e68c7341a4b9a30cd0292e5cdba30805e0199cd9a30dc820189d69a2fc59e93368bb08d87aa04368b72cd855a01782e9a13c05aa1380e5a2cc11a6e8816a3e18fe1a2bcb220ba68ab3f48fe6a29c3160028375a28cf169ef689f332a12e8ad689b278837201280f61ec4ab33d48ab1849e12667e627f8399092323a27da25c0ae8e2480342188018ecc1da8ec659b228a5996dbc3b66db689355a943a0a995a9a23d3e20a7941da22c3420d59dc5a21e5ae53d688352782aa52b623fa19a23e2406317555a316542687f95d93f5a1ee87aa1f9c9614e9d65a1fc54e14d9cd5a1edd8273b85427ac68776fb87727b268731d287b9a1bc03a0078159a1acb5a88c686727789d624068630198fae41982e630f8709a17d4e213194c9a16c02a00d8191a15c5223f581aa08e6853186a7c5a13e4ea0b9684b812a0662d287b9a11c1360e7684346490ee94f531f4c8931e8969845890c2c6890a065a0fc0720bf683b62e984e0c29781a0dc1360e368333738525200c706200682f09081f20a3682b2c58b761dd8d262ee68272c790fea08c70aa07d0663f167f72ce8fae419a7f60ba425b04880fe0129b26096a5c9a06cc1a0e668172a4824a8b061ff424a0e687f68131b3a361a03c24a8868299111c30a1114bdb83990923278bda3b7680b2758ab5955e556383680702984220c5439330683916fec8c66fe68033878f228b967ff244891a38361ff218885e257a1fd9fec682390839e3068f058c0ceea8498865770cea23c15c9b153855214d9c9a770a30276c67f706f870d9fcc7721c267ef17a8ced9fac0be03189a608c89ca86a67e7148852600a8aea0ce67e32758f3a85b67df29590b737d90b6253a0799d5cc1e0e5665f2758f3a8a1665361f8f2661e593364c8f2664d5a1f2f78bd23a759bb66e8f223cb9a1d66ed9ba3c499bd665d9963c48f2e666519f38289ca46765df228a5dd77bcf2a77b487f28d887d461c9de461632326aa321964c9aa9d5451b38e8519206c81a994630b26ba30995bc9e29644f5b096a56d168cc1e99743eb168847217a83ea3d6839d88aca5288a623b29ba2398a3cf0e8a363a7081a3a589dca7e89d5def2969ded9f6cdce38367d7180847e1ac59f73c893d1665d9963c899f59f4ccce95167cf2d78e0d)) (q (ReplayFast.packedGroup 6 0x53b868e53c934a53d932e07e9f76057a53e51790f641690e24068ff210fc4ae0c286ca10f85be15b531f4c795154d2d31e4d0c676545532f16c9341044c1128e2531f47a886253e931e4c9cf12544531f4c7934a4c98a4626a934653d866619694ee53c8e1e3a5a6328b988964cb534b09181ce07581fa7dd91f289694bd4c7d3462188f224c7889622794fa4c989aa29191ea4cbd1f24c9824607381d606d81fa7dd815e89694be53f8c9e4c8870224b90ae424a0e63b98eea4cac9fa563531f3c8934609181ce07581fa7dd815e4c9a53e438a1fe327931e52f532709181da48f531f3c8a53e438a0e61ae86921a1931e4c9a17a4ca532729189aa3b6932e8968e964c953474cc95014c8c1ce075814aa2648634cc9502218932219d93435448f2e53d533f38aa1054c8c5b24c898e23c8991d4c8cf123cb98e5218c24607698ba06d81fa7dd815e90490e240b9092839885a27f89fa218865a19d866e4c8991e67e98554c8c6664d198f6632985a0558df2605486307e9f76057824607698ba90490e2424885a27e873e229886243991822f1a0e626d8a924cf98be4d2934284da5524c858bf26d824607698ba90490e62f1918207e9f7605790e2424873e229886221689fa4cf81ce075932e63081fa7dd824607581ce26d88a607698ba057a412438909221689fa4398bc6460873e218933e4cba0e619f98d6638991ea0098bd635c67e545934784d99fa611532f1048692896931e4d1a8024cb58c316b86a54cfc24607698ba06d933207e9f761a3869e7c1933e6308ddea4a81fa7c1869e63e58c324c8ece635861263058fb52f8c86325950e63bc9e663ace2a63a533f32198564cf990232589e638aa3226458dde63acf363268e81091c5b209158bb29198f9091c24662e869e54558bb07e9f76279823a02b93328e242474cc81fa0919f762798f5fa258239091d33254094f61a198ba16b824a636a3b63d7a0de0914f5f3b698e9091cf2253b94f209194fe3878e9626a8f5d63ac1fa7dd816e1a189e608e80ae16b93320928a9209f806a85d91ea012a5ca1498af6375824d636e70e8de58bb21795094ccc85e07e9f760928186887817263a8eda16ba7464ce933262ea0c6387990e3a2a93a87591a2469918240885b21a998da9bc98ee8cf980a053804a972850aa0e856da4ed90e3c585b2636674763aa7463c88f1216b8eda07e9f76061a93a16c86a5a4ec65a638674716b98ea3b681fa7dd8186057824aa4e85b21a991ea9bca74638794ed9d1d4f653b94be517951253f84ae0c28e8a87591a246991aa46c91824088ff6416a33e15b843e1b294921428366181a7469bd693b07e9f7605ca21e47c91ea83166f307e9f7605ca21e0928a9229c87d68dea93a85d81529bc58fb293990163cca6e076a81163ad8ea1d189e207e9f7647c81728878a9247aa0c608e80fa012891e2698e2a54558eb47c91ea07e9f7605ca21e83198c707e9f76279a5c208e58532798239217e90e614991e614a1c2225a29e3c28a6607e9f760578f464cf9342645885e63a98f263e8c8e1cf886242691aa3b98eea3a58e1e631867e62f58f327681fa7dda21e05ca0c696f8239217e08296098f263e87ca323a59a2178e1e42698be46a867e3b98e9663158532999f7a47a85ae61461770928a92245a8161769d05614e096870a90e8a789da07e9f760928a923998e5a39da5d285d97521a1a95aa5f8272048a0c69fa8a2a9ee860294da9866379852a609b01a61db5ea609b633418d2a6d869836bd8ec26c3697f1a189da07e9f76092a0ee08e85d2096c0ae01a8259a5ee37e2f069773278eeda5ae96a41369733d3a1b1a5bcf2298c696b83999f9304cc121f96967399a58985dca66275a16e2aaa7e22a181fa7dd86a605b817a831a36208e864e396814e041a25a1e1a175a58c9de866494b292889e252695f3278e963bb47bf27787bda56c87633a69573c68f0e5fb67f32c7a7f1a29cb7a2fd8432a29695380c9fee3e78ac218e694f263897626789822e2878a2f9694b7889dd610b9c55807e01e0c569473268da5a50defe78b8432779693f55d8f12560693b19f85ee9ee8a3da4dc0c211d8329887c1fe88769337f08c0a04f8399a4bc8fa24e88fda4ac02e00e8191a49c91a14b692307e82999d6c1b69d658539c598515c2d7025c6850e5c2691f090a91b37da26da45d146527a91351a84be55e66f7095a6f504ec13a06440e341c8f82038690b07f9b8d04cc132092818da41c33608a9f999d7cad29d768ffa3e9f761a868fb08081fa1a84c8320c8c81a3dcda213f6713825949d981c6820e49dfa3c15bf72f98e326fd5f239819f227b38cfa7b466077b59ee63499ef18cce6068cda33277f660774e9d760eb9d1996ccd6e32662f3186984d872e66a7794cb732da269576c22e01ba64d573c42632a557307e9f09510d0928399f923b7c95e3b75407298a71148fc24655c923e16c940548fd52e48f95cd466ce8a387919a45f523f) (ReplayFast.packedGroup 6 0x1bd86fe245a2860929d9629b8a3e3778e86462a0d70aa93bd462d18a0aa935d462c6120aa933a828850e402900e40b918a83585c9980c6f695662c33a88a8629982568b0657b26c86269a965132728e32974650b88a91a18cac2561aa625f38c9fcf2a4821297458b328a8a1e269589f2fb8b2e3139fce9114c67302a449317cc66317585f1179fb1616cb426fd584b4128fe5611c9d63ce8e81609c3d293d565320a93452acc65a199866e19d98266178ab2612985a21798468ca96452acd8266178a4e2ac865a199866e19da25e54d986a62c8f1260fa13659491a263c91828ae989d897c66619ba25e53062f3293a8428ae625f19b98266178f2689785b24f9625f196866e531866e19d983e53a585f609a0962ac865a199866e19d985e61998aa6288f0e8978a5662698f2613983e593625f609867619ba09662a8ab26288f0e199985e387a1d646891821969866909948e055988a8bca349609c66e5394ab389798262998ab1609c24a8978f52609829a25fa285941c2fe8e1e62a3a0582719ba85a8978f5260986ce8f78a6670f633b048a68e8e2625f897866e539865a199866e19d94c253a94c616ca32a4f9632337da3218cacf1260f94bd897c66e537618b79d834e77961438e1a065781db860d29cfd60fce1e60fa179226d1aa42688996b3dbaa6fc80fd610ca3e205a1f960fe2f660c583b3cfa25d60cc1ee7cb58272768f528a158232729fe1604c8a230d8e8aa288c8e510917d2abcc361f28c8e510908220246bf528981282589d22998aaa225a5822aba0825278f7252d94a69b194aa2968f3a52e8e8a3239442452917e95e86bea28581f1cda445604d15252c580b8f0a3295b9d4a622c94a15b8ce3226956df1e98901590c1f2850563fa42810558ece2e3898dba8ac8db558dc1ee45c56334069f2d57ddace507558f7f382e54bfc05a9fc52fb37da3393dccf0aa678e2a3dc868a86d95f658c949e60f8cce1a5869e9d88e863a6958e3cb86125b8824294192fe4be916e606945663b864e149980a800850e7559ea61728346a64558f1a7958e60e5633a6786723dc55f786da99e3dc868a60898263cb8672527513376d9c4210b9dfd3dce99e9978f7216b85aa5279632a618f7216b85aa5279632a678f2e1a6a5093dce99e5159132279948e3dc949e57d96335908f2e58f55f75159132523a99ea208f73279867657d8f7294455f758c98093dcc9e619d865e3dc963a58d95f63a3850e5b6c61a0c2a9993dcc65e2728f72606982260c830a143a21240a856d3dcc9ca19d96de37d89de0a88f7203696d944ce99e3c296d644c948d5b5ca8e931a66a5b4ca2a8945133a679132197868e52794ae3cb958f0a996e544ce99e515958e16c86ce19d96d2606983a608980a0c291315b4e602515830a5b4963a0a896d55b4e98a44c96335b4963144cc50e1869dca1498fd644c8dce7279cfe1569de1563e99e38a94563c2949e60f84aea6d8f2e60798260c298123bf864e781958d604d49e3cba99e6108e9a609981e527864e781a18a60469b7515949e12b981a60e98220c28612a6da2523a6864e602a18b149a189a6dce2a3bf949e60e9822184864e563d58e76d69b3247891228b9c3da6bc48e93169ab163a4c55b7c2a25b756d30a896cd3dcc1be0a8a3224308f7245782aa527867616a96d1a69c06e078699f3c2a0b6a6769a308b9f5e1ee699f52b94ba3c494b5908ca6a90861431438242186a141a66c24284fe13e15b699708c8226269699340d902215b698f235a269a03c24aa03807a0a055d75758c7da35ce1e07c860a3a5a147143a14560fe8d660e8f3260f68d73caa8d5a62d6e60a89641a61c2aa60e633b06fa33a88469832cf8d5631c697f1748525059c42e0298f9e0598f863f3587b61e98a23cb98ad5d6d76e5d68f2e5d9478f20a878da4ecb4688c689b118a48da0ec9a6167a6919bccb769bc67472db8bba443a03210c90fd9bccbba9168f9d161c082161a1f9038c0960168b2a1db80e2a3765eb4368ca9918c5ae69263b70d4a3b5917c1224cc845e13c866693063b72dd87720168b2aa0990fe30fa45d0b7c0620b762a302c822a03f61ff01a82ca02da2c608a82369a48582167a5ca9748049879c3462dd80a691861071188331647e41e1e7a58a04359171e4934604058fb8a7890163dd112446a7f63df80e9635cb7680758cb01da29962fcaf62d3864e3838a6e095a03562ec99a3a058573a08e32605ce2614a558f3c18cce1b584f137fc92601881a2370854a37f550730ea5e14d2c60e97a534778f87294ccc45e9ac532f2ce870e4c8e2a20b9531f1cf85bd43dc06a0404ff387689a5217c85e0919509218e0723b945bf327a1e5091c86253e931e1a794be16f931e1a7933207e9f76a4a824516fd31e10fc1fa7c1424709181da54182464c7869a1a3934a4cb934606d81fa7dd815e26a8a4653d94f253b85be225889e53f93221c0892e42b90c23fc901a416843e51745bf4c7869a)))) (q (q (q (ReplayFast.packedGroup 6 0xef9455a60daca0ef8f72a5fce766bb62af24689162cfa2ada5cc912019a0766b44ce73588bfe339691b1e9a5bda37c7621dc87766b4a73a6b568db02580e5a2ce4322ed654f246891e95368af09c9a659d4c06a245891e048a751a26c3ca0ec9add98ec96e98e68830d0a861429c7f642968632dea4769dd8ca9a10c29e03768277fea76a83f68172db80560d787768e0e3827c6622f26ca22d9fdcb4e9ff67f32b48ad6338661f244a61d9fbc03200f818984ec9ae84e679756188ba5644f032668f02220487b2a2898221e8a3d9e2c2e67429ec117cc5f617c50a7974876e7f790a6230580338e98019d5d4de12d95dd87ac76a77a4e033809e8a3489e8d380ccfe3429e8537ee78a5394c57236a1e92ccd21a49584b64794acb361a63d2b1c066154a8ae3ef90de3da8fb68148b320f28ec237e8e022b28ac631587062ef528b048887603092899c1cd7a8d56703268a8d99b3c436a2c66c710a9d619afc05aa0966bb2cea8619a3c05e9fd5deb0199de937fcb3237f532f019932d981ce4298165d32caa8dd926c5469265b6f2cb9b6d7cfcf1e7cf50b329290b17cccb3a7cc5d070eb9d05824c3e2824584738a9845944c48ea6a63db2ffa98132dc57ea5f47df1f78cb50b7cb320b763bf120a7ed85ac6fe85a5bc76f1893d21fca2621f639f01ca6298d9c3f27fc4143050a6cd8b8c1429d5519f29a919d750dd4224f62c311d9fb22b9a4498aecf2a9c062a79c1940d85ae6be24f60e33c4a7957e4ca568ae4a5f297a6b97ccc0661c45e033d2a0e1146cea61465df329c8a6e8165deb2cea3660b95dbb02da899762c6a62ac86b515cc08281d883e8e7a299124c49215c5d0b2cb9f19741c41a046a4c9740c5421529da571cdc727409d3e0d39d89740c3460cf9e7971cddea76e835a740583322795c15ebcaf62b58e0d55ce3da502552f2cba4454f5c9e203e82394e7d39e77c842a70c539f109842271c5397522947e3c4948549dc4865eb52373ca9f31482c9167414bdb3278ee924fc93e2f691cd24fd396299893e486a9724e5493f4e5893e2a1a55249d493f47f893e48292361a2939d4e9cc8e3c78ee94e7d26249b92761bd9b9a47c929b476923d49dc29e47051db29591d948dcbda1ae86a21ae93968b08bda1ac51db18992992f6cbda4929276275a25e24f923648291fe498868e49b91da51e9255476c5c646a91563ca8c8e4e7922e29981562aa91da225a7014e7cc362968f2a3878e8a742527749d93972f6924943ac89e292894e2578a9e43a9f91488d0e294f4bdb4888bd94d7ce2a3cd9dc1405c9de1ee4bdb4e7893e482922e405865e49b92362278a961bd91ce6e992626e68f123a2865648fa53e4798bda4385017486893e482935e40552bf29287ca3a2a405488d2624e792224059219488d39e473939648d865e49b922219491fd488cf1229386f684d91ae43b82a290491c248893926e692be94f923d4e7d3964d7c03e00c935e4b4865a486539724f92094e4c8e28b8538b2eba1694e1e68e4e18f124e253673a88a8e1bf8916095a2a54d7d5721a181914cede1e78083be74752d30aa91c14afc8ae49552b7271a3bd4abcf1e83552a778b9e760eb9ef94a8ca028cb9b914a2c492064527f199953542cc9aa42c493f4a2893e4a8927e470924a49b86760a891cd24fc93e48692a64ab8ab247352a74ab92a647352af49f92a26e952a719992a2470923647f8e1ea5791a6408983247c52a316c92894a4dc7e47c528b24f921949fc93e49de096486493f24f9261462ce2a9d8493f46291c224f92762a1a55247f527724f928a49d82428a78f0a1bd9b9a54b927e47c493f24f92494a2c93e46292922a4928a16e843e245824a4a8939629c9d054a8d28a2a4a55210f935e4ce860a1bd9b9a4e793c229493be4a6cdf6833528b16e92894a4c5ba4a9928b2758a922458a66092a2863ce9d054a1c4c61b2527724f92d246292762a1a55216e86baa4386a949fca56a46493f24f90170a991cd24fd18a48da6c649f843e4ad843e2a4893e4a28212897a51227792a24a488a68bc928524fca4e10f893e4a8901643991828ae9285405e41294f929222588ae8b892ad24fc6f62729d9629b8dde24f928606da0f67c99016465527f9b1918a16e92362be8b024d98e8e2938eae4e492bea058a6e29c92a24a689aa227894aa00927e1a492894e4d3922798a9207ea5d23848a4e184926e81e8df609153931bd9b9a48f53679b18a9246293d64ada5524d9a17a46b90ee48d93a622b939257a53a71bda53e6e693a59b1cf2e462a68e10f92b59a3cf2249b518b0aa918a86d92494e4d23622988968b89391462d18a980c29e47348e727588e5462d18a2c085ba2be8eaea058a660aa9249835ce963238ee5462c29e46282aa99792d17f3c6f61bf8a72211518b997918a7f38e8e0aaa57a4ce5fcf997a0d5462e60282d918a7f366034628f3a7f3c2aa4e7518b46286f63999d95462ca8e38a89ca7f3a60206d89ca) (ReplayFast.packedGroup 6 0x15835e5a58fba3df84ca6af87266b9873203980960279a566ab8b9a61747332ef9a351c9da3601584ca6af8b220d796963ee8f7e3ef90de1cc9ad63eaa0322db88ea1c99ade33e8bb523acb6e1cc9ad60398bba0258d0a6959aee59f86e67e047331dd80e6025809e6959aae61784922da9ae63438bb9132da3601584f60e883565a58faa3ef8fae80c90de3ff84ca6b587326b98d1e30b84d26ab84129409ada2c8877691f473368d84ca6b580560d596963ef90de1cc8de26b6482713782aa03b473368d84ca6b580560d596963ee8f7e2448b861cca2ae0b2801e6ab809e03987621dba8e26b4473368d84ca6b580560d596963ee906e13d8912260896e6b7a5d26b48b460208732055a5c5132da3601583565a58fae3ff8fba3df8fb68148faa80c88962098bbe23a8aa6695809603789be132a5126ab44cb6b684f60e89a32241a8061088b822df830e13284d207b90c64528d4a6b78d32a5f4d4b6b68b863218c268ab8d4a39b82d23ca9aea9269ac52a9da362098bbe6b688ea35a87620b5887623f48eb68d88262ef9ada1d896926b9482768d835601596963ee8f7ea369a560b588266b688ea2a9939b35aa3552a9dada68d97de6b948eb13d83a260a48270d580565a58fba3dfa8da6958fbe4378b2291f9ae64a298fd0b5da36209939a6b68bbe68d88266af835651b88266af9a360d5939a6b68aa613d82d6244898225b88ea23787ba991a0766ba9ade103a98a34a97854e6dabe4e680560d596963eaa0326779ae630b9aae2e48fba3dfa8da69580c21638335677c35601596963ee8f7ea369a5612498ff6ab809e039582b1fa882a77a9ad14e6dabe2a987624e680960279a566ab96921249ae54e6c7624e657df01583565a58faa80c8c2e6ab848a940539b6af8aa601583565a58fba3df80de5a49ae62e1939a13d82d6103821ea2b569301583565a58fae3ff8faa80c84f60e88c2e6ab8b924e69ade34184d2104842a7ec9a554e6cb3e3608be530bc4269db4aa701583565a58fbe4378a0a25b9ad62a98c2e378c35635087762f0482768d939a5a48de11c9c9121d887726b488261c95693282896e1b9a16d4e6c05633d96926b78b2e4e69ada0d796963ef90de5f78d763689ae66b58b6e92157df4e69ada5a49ade2cb8cf6282896e2a98d7a7e89ae54e6ca0a25b8d9a3678aa5378da36140939a378977f0158a2e26296963ea8fba80c8f7e59f9a560a68096506a84251a569713d83a27c68b362c89aea39b9ad959fc41211b845e6b9a4926ab539b14084f66bb8f6e0fe83fe6b29ade3ae97f633f846a6b953372e1a2ad3dbc3429af4de30d78c2f39d9ad913dd6965df850613d99f65df8a0a25b8da22aa4bbf244a8dd2b1c912247855308ba9a513dd9f65a5967e5df8e766b6939a37885526b784f66b58d262ef949e52d8ec26b28ac60d19aae0a98a2e262a45e0a6941d2efd9f65a5977e39d9ada15484f66b59ade349939a59f8a2e262a89a6b2a98a2b183466aba45e0a6a8852b1cb364cd44f713d99f65a5977e2608da23d5808220a84fe0568f6e23e44f71549ade5df969667d8e766b6939a59f8b360ad9ad20198c2e36884f62b194562ef9aca30f9337948a98530bdad21ba9ade6b68a262448982282896e6b587ae211876a1fd99e660a870a6778c2e41b8ded154d77e67d8e766b6a9723638c7a13d87ea1549ad22efd77e5a599f64e6967e2cd933641b8fba446a8b62ef9a661d887723799a354cdcf9a4bf870a6999a361d88de708b810d154d9f65df8d8e13d8c7aa5c96964e6967e2cd8b522098c726b58bfe6b98d0e2ed91123eb82ea15485466b2a54e6b14de35df99f639d9ada3788d8e13d967e24497ee5f78df65e04de35df969667d8e766b6939a59f9ade9188ec26b28de23799336a64539b2dd8b6e6ab9ae635da72d379cc2a2fb8c2e6b98d7660d4de32448de637898fd4cdd67e2cd82b62448ace4e68df64cd69935df969667d8e766b6967e2cd8faa443a9860d1835e6ab9a3602d9dba6b98cfa2ec8762a648f563689ad61da9ad201d8105a64d9f63cd84f5a61e8b6a2b44f75a5977e0d184f69afc45a6ab646352da89a6b2967ea62990d67dd69659f977e918a6be1418dde25b89866bb8e828588d862f59ade3ac8d6e672938267d93b99afca2a2618f065df846a5a584f65df967e28a89863c18dde25b8d6e3a06463282896e85b62d71dca6bd5a5c6d65df5693282896e363a2d559fdaea9fd9aeaa61a89a6b28e6e5dfa99209c86de9ff8e662b88b5a6bba4626b49ada6998982262896e68d823a1ee821e1dc969659f8f2e5a464636998a2e247898a9d4829aa2182da150a4569189ac5a64ca0a25b8e6685b6987a619ae95dfdabe5df9aea9fd9ade0f0a9873dc8e666bb577f6afa9860f09ade5df835a0cf83566b69aae68da983163a4cd5dfe982a62891281d9ad2244977e09c8926699698b156a8ad640c92664069876af8f726bb8e766b6835a5156983a609ada0d69aca)) (q (ReplayFast.packedGroup 5 0x10d9ddd5a5d02e41356936ef8352799568f0d79cfd59fc91ea494f6f3db8e668a74f6f52d8f8aa43a58a3db94b93ede17e84d4f8b16b94953dbd23e47694913d9daba6a983426934ec32cba49e3144de336b8f5535cc476a0d43131098311352d7b65fd8f165fe4d0b10a84d12b1c2ce24689162b14bbf6a3835a6ce4ac7302a109070c34e0704aa721d8d729eb4907163848a93048eb24689168ac43132de83111eccfe64128ca51c9c41e92042d741b912e446a4322ee41a30689a7a0bc8a2e28a891a24782d618084f715f85290b5c91a247852e6b19aca1c9891a247852e6b182d668d81a269e807e13d9abe0bf9ada0d887b10b5daca0689a7a8e487266b79aca0689a7a244a39e0b5a04a6ba9a666b48ec264047b36b680d60689a7a260896e8129ad21ee87725de44f70689a7a0fc84f51c9c1a269e853a14f9a669da9ae913dc1a269ea0026ba84f6068808669e44f70689a7a13d9ff26b644f769981a269e9f5a6b4892613d898a25b823a260896e13d8ba61ee9a366b48772244821e5a344f70689a7a8eb81a20fc9a790b5c072244891e08b81e1068c91224782d6068855269941cb3628c6d068c1ca6b68b220b58916247805e0689a5613d9abe0d6806a5a58faa3efa03243781c26ab82ca02d804a724876291fa5126b944f71c9805e0729ada2c88cf613d9aae0d18b76948969513dc4f613982d61ccc58e92947270b587266ab845a92985aa14047270689a5601781ca6b683462dd80a65a58faa80c83161049ce9070cb76a0141a30b580ae0729ada1c981a20d6834603f9abe6ab845e16ba4a5068c7260b580ae03f821a9d4805e5a58fb63e282d26b181a215081c11c9c06a0b544e32c883462dd8bb9072c2d613d83a2244a41e6b480662ce84e26998e6e6ba892615682ee3ee906e3d982de1d8810e08681c9138cac60b544cb28ba2450b5ca262608a0a25b9a361c988ea6b582d62cf8b466b788466b487b21fd876e56142d71c99a360b583426ab8b920b284ca6af84f6241873213885aa93f49073618d6e67242d723a9ad668d890669580962608a2622182d6015969651d947e3ee88a69a7490768d87261329abe6919aae0d0890601596963eaa03259f8fbe3da8fba41b88ea6b584f60e88a2a289891a245891226085023618d6e6b79ae62208c222cba5d2a30a92a2f39ad21fa9f29241c4ca1b59abd23ac4ca6af86d668d87261329abe36785025df873368d84ca6af8f6e14047276b69a36) (ReplayFast.packedGroup 1 0x16b936163fc01a041582b9c594bd5f7cbb693c8ca55e1c0a62dd8422807568f5a39dd51d7cb961d74a7b29e9de55dfe04a2d7a5555dec42e))) (ReplayFast.packedGroup 0 0x19039d98daa2d18b4283f5363)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,7154040715702963204),(19,14317711826952),(33,45173397),(56,3840672102620681),(59,18151616032777),(60,1182883745952612248090),(67,52506761),(68,2272956331818542783631),(73,17209723298955),(76,27689557638),(78,14183504092806),(79,4511425704497862283),(80,27702433451),(89,1838984329988414986),(96,3735818307338051204),(101,27694546063),(102,211743),(104,55399466),(105,32529540757),(107,31590016667),(108,12252775786643),(112,20217631886863),(113,27425592964),(114,9058701609640652),(130,6838365632402564),(145,21380776500),(147,4511848055745124499),(150,3501068108042411657),(163,19657937923086),(166,21381065870),(181,1535804091871441199323176),(183,22280832846357),(184,10280715588489253),(185,20075359784997),(186,10280715587439108),(187,10280715588487684),(188,96933),(189,14311925762056),(190,23801450149),(191,61164164),(192,30646815364),(195,10347922430381574),(196,10351840516657191),(197,10351220965264902),(198,10351222039006726),(199,10351222040579590),(200,884773495727354132061224),(202,24473325190),(203,30917876903),(204,30915776134),(205,30917873286),(206,15829952974470),(219,10488935200347663),(220,7085755747341444),(221,10492233332577802),(222,10492441101620746),(223,10492234943714826),(225,2236207379969595496098),(227,12805221734026),(228,17273598859435),(229,16103756617354),(230,16105367230090),(231,16105367754378),(250,47011495),(271,34276720281),(273,5444222416819343886),(292,62738063),(306,55408788),(312,12674084645129765),(317,63530642),(326,32812922551),(327,8812409389685402),(328,25012299410),(329,32529542323),(330,32528492178),(331,32529540754),(332,16655125669522),(340,28493292681),(344,1071571583011992658964),(347,41621939238),(348,8354667072948872),(350,10915271640109599),(353,4511425704496552090),(354,1145755686969908156450),(360,27295046827),(367,1182883747329690066446),(368,21585984250922),(369,26267918565943),(375,32677140652),(380,7826077127374507),(396,16104159270543),(397,32808217236),(398,10492233063878159),(431,30244114476),(450,11406618723912196),(451,11406619797654020),(452,11406619798702596),(453,28642218649),(455,55939717),(456,16798347274957),(457,10492577332614666),(458,14595962014340),(459,15695473642116),(460,45698697),(461,151333),(471,16451656322694),(483,31327619716),(492,5390746096725707822),(493,15970888681608),(495,15970888682632),(496,8847113526539938),(503,16592989691593),(504,2198916836179791387780),(505,16108059989642),(512,7515246992599323721),(513,22829382801988),(516,16311525660298),(518,32274486981),(521,1438036402040573350924297),(525,12815647582245420),(533,11759150178276422),(534,11758256689549838),(535,41759284),(536,26199333860462),(537,11759150042745870),(542,8811239142405263),(543,16453804856975),(544,16383207118022),(545,14321487285390),(546,16383207117966),(547,16383207115918),(548,16383071587470),(550,26334344288841),(560,6056750865802366991),(569,63292109),(570,8636626986706594),(577,85647),(586,11970670340647492),(587,11969020535539732),(588,11970670340647444),(590,32805067465),(591,105667),(592,16797136956052),(593,16799419706004),(594,2310319821285005871),(598,2310319200527988247),(600,3534859624239880496175),(602,7588219999861902358),(606,33191962760),(634,11759151923371590),(635,22831403409485),(640,30254925972),(641,7444245549811274778),(663,15490524221588),(670,2365495309866712987686),(672,7444350964144305695),(679,12393708111573072),(681,34556715663),(682,30256771280),(683,605636534156079893880397),(684,50675246),(685,34418827417),(689,16317849118379),(690,31870785713),(691,7011619336587609122),(713,84525),(716,16518897294385),(738,8213862748890262),(743,52260007),(751,4186777297999651369),(752,24754071572520),(753,213845),(755,4367979984651125922),(758,13449243307580975),(771,8425243860378778),(772,16451657373322),(779,20218437193225),(789,63292111),(791,4367980190405057186),(793,16309646347919),(798,32274487468),(800,32274490045),(806,8988608281543842),(813,63535795),(825,8425382369387182),(826,17487022103726),(827,16448965138058),(834,5480325431006613519),(850,8953348988657704),(860,12804953034383),(881,295536211217073629822477334),(886,1182864974000693092902050),(888,1215995218341190040649904),(889,52505225),(891,3728498226572526126114),(892,11056490701675034),(894,14179598614031),(895,8536936703509),(896,4295746323644473904),(935,8989294401258658),(938,1088250721305268557792410),(941,16524545479372),(944,1034984972338380950020),(946,13378874294458428),(949,8495405637407428),(951,13449243308645447),(952,6651825392865812557),(953,26268053337198),(954,26268053335150),(955,26267917806702),(960,17556672978634),(961,17626477227246),(982,41756302),(983,3898370036462069903),(984,203559),(985,4619121350418694185),(986,208749),(987,15485007856172),(988,45154860),(989,151305),(990,203529),(991,207625),(993,207631),(994,23125584940),(995,8953355324478126),(996,215833),(997,219929),(998,22280833894933),(999,10351220562611727),(1000,219935),(1001,207649),(1003,201509),(1004,32271041064),(1005,2310320023143476784),(1008,10384342939601924),(1010,31455797931),(1013,25012299413),(1014,201515),(1018,213805),(1019,217901),(1020,595841864647958121852769412),(1021,217903),(1027,215861),(1028,4088820295309897),(1029,15969948371080),(1030,211767),(1032,215863),(1034,174903),(1035,211771),(1036,213819),(1040,1182847402695265638943),(1041,1163753641890540521332362),(1042,208751),(1046,222017),(1047,11980319313541),(1049,201541),(1050,187205),(1051,207685),(1052,208709),(1054,605507100067750834626568),(1055,219977),(1057,213837),(1058,217933),(1059,219981),(1060,211791),(1062,217935),(1063,195425),(1065,2003438906652758532),(1066,208721),(1068,4511584128113225),(1069,310085905487173550798301716),(1070,174925),(1071,219989),(1073,7444104811786046486),(1074,7732335187937758230),(1075,7516303143849202714),(1076,7083676930625537058),(1077,16589363972232),(1078,199535),(1079,208745),(1082,4511792034520653),(1083,220001),(1084,10492441102145579),(1085,26883461766),(1086,201581),(1087,20217631100425),(1088,7155734524663464994),(1089,8174891275718697),(1090,30922333351),(1093,203625),(1095,48849579),(1097,12530075127439),(1100,1737170469836129591343),(1101,12806296000167),(1104,16311526971047),(1105,32257376817),(1108,63292105),(1109,217969),(1110,17555867407561),(1111,9857472736277000),(1112,203637),(1113,32528492167),(1114,47788097),(1115,8988677403673762),(1116,10915890115400214),(1117,4006951485453719178),(1118,1016519721563463126084),(1120,213885),(1121,17624055783625),(1122,2365785725734975270046),(1126,26199333861943),(1127,60140237),(1142,4477016615448117),(1154,8952115813512346),(1160,28329629755984),(1165,13449174318350895),(1166,310071218169265385156247110810),(1167,108628),(1181,32126883471),(1183,16518620176438),(1185,11267810345121833),(1186,32132910735),(1188,8598412367317140),(1190,7467831050661429),(1192,15490522110117),(1193,2365441266262491559981),(1195,13449172698825275),(1197,32805065412),(1199,4477020381945421),(1204,26212352577),(1212,31854774916),(1214,4403895599917593),(1215,22279223282185),(1221,4367733418490394670),(1222,17475181265439),(1223,1182883747329690852878),(1224,22343102517285),(1225,17347428916),(1226,11760048774094350),(1227,2960444330364965),(1228,12185803234954),(1229,16455825729186),(1230,1921854294739407362602),(1231,2365785514631966057634),(1232,25945766964),(1233,14045668520580),(1234,5660818100069358106),(1239,34288819387),(1240,21917661238),(1241,34279360187),(1249,17480969945697),(1250,3027304756852862243336),(1252,32400315075),(1253,34150089256),(1254,8425106686974095),(1255,4295741783590068783),(1257,13449173378833985),(1269,13833189533829),(1281,30255718093),(1296,3811562971044052508237),(1310,123617),(1334,13414054901096525),(1345,1182847509692299632685),(1355,10281332988987913),(1364,2310247731867973165),(1372,8459669884412440),(1379,25091881586725),(1385,13484212375804442),(1390,2032968161515367116943),(1395,3377775690885187002919),(1397,4349824847988490924),(1398,39132809),(1405,11840996295212),(1420,14539262504233494),(1421,10915890115400217),(1422,1211208414530771687661730),(1423,2272956331817724875396),(1424,2256100423911631391),(1428,14389265904260),(1438,3357092140501198360),(1439,55407795),(1443,2143214871353915362313),(1444,2143215221273492738599),(1445,164667),(1460,34426707155),(1461,9024751760137383),(1462,591422126535503314178591),(1463,8460291059062921),(1464,7825802248416918),(1465,7191378912387628),(1474,4330012463664752158),(1492,63005327),(1494,7894516875156520),(1502,4294052922707957263),(1503,16868810246804),(1505,2021313870666157583),(1514,4042487291338588200),(1515,64345812),(1527,596053197844710287236136),(1536,4457805617201508002),(1537,14041888381492),(1538,8635318493599909),(1540,605636533837975690445372),(1541,33199580818),(1543,10386267629963785),(1544,64072340),(1545,15691842144905),(1546,16516045367345),(1548,8458420571382349),(1550,34288812751),(1551,4512334934207001),(1552,2309849960703845282948),(1553,34289602785),(1554,188203),(1556,20574709896),(1557,9023998002292370),(1558,1159197603054450474839702),(1559,30916562575),(1566,4331350159150866478),(1568,2346778490001213915182),(1573,3717096917742968366),(1575,1145719658164695091721),(1580,17281662946454),(1582,17624996098247),(1583,2264003845087568165548),(1584,17480565742745),(1585,26885304980),(1586,16313948932745),(1589,2021313870263504390),(1590,14113311374996),(1594,4602273200102016162),(1595,4602273200096232601),(1596,28639051417),(1597,1705439627506012945386500),(1598,9023720034242713),(1599,26882151046),(1600,2365533101122509712048),(1601,10281334062729737),(1605,7367579016694916),(1606,17486993211956),(1607,32810306185),(1612,4330223566001045558),(1634,3826102565609973824),(1637,8950600209580616),(1646,8951424843301460),(1648,8953353300148800),(1650,4295746193206367394),(1654,8458432946422353),(1656,8139638313653380),(1658,6020791612624887310),(1662,13449243308629551),(1671,8989294796833954),(1674,17484845736513),(1675,4584116881219182657),(1680,4023837646242478121),(1681,31319215759),(1682,32931145362),(1693,4619544387520626741),(1695,7859057904404525),(1697,1116585389422719347036292),(1704,8318861535430701),(1715,1163753714160276422340745),(1720,8318861533796901),(1729,53565575),(1733,4619545076330201133),(1737,11978432910473),(1751,4295746328354415212),(1752,8389851825363505),(1753,2180108711771348426797),(1755,12815647305127461),(1758,4295601049061874729),(1762,17271987721866),(1763,4439367835568378503),(1764,32808217284),(1766,55937177),(1768,20493313791503),(1769,30115967007),(1770,4439367835577029255),(1774,16036111404687),(1776,16731107346604),(1777,17487010552974),(1779,14311925769224),(1788,15147331818117),(1789,1135521152922279992716950),(1790,8177645568496324),(1791,16868142848172),(1792,156453),(1793,62223531),(1794,2199422119911302156368),(1799,2180108500249846241806),(1807,7755155661992082),(1820,4186670920545378345),(1823,8597929985124405),(1826,4185966406041653301),(1828,52500105),(1830,1681830089650018995237),(1842,2021521471534025231),(1844,1965401985063853572),(1846,6909078241572869),(1848,16520376848465),(1850,63005358),(1852,4620281193986844697),(1856,4620282292405036565),(1857,20493046666767),(1858,10281332988987908),(1861,4257672983957496877),(1867,4403828865614538797),(1872,34288804035),(1879,16447756654218),(1880,7259952758676495),(1890,17479759387694),(1893,64072388),(1902,32124522121),(1903,2180937797416389270180),(1904,17626476174523),(1914,2678969353654309),(1915,13378666515169851),(1916,30659676804),(1918,16448965138603),(1920,8495679439995568),(1921,1736990112672209195556),(1925,2365583970761425308180),(1935,14664681468548),(1940,15418168782906),(1956,2254760801819425822765),(1963,1025597568283200200196),(1985,34276717206),(1986,25140472974),(1990,10280714513697284),(1991,32528492181),(1992,4295746327954907708),(1993,5552520602782034452),(1995,10915272179083798),(1996,22276404709925),(1997,6597218146119605291),(1998,6561611630827821099),(1999,13449173378826799),(2000,26323727166478),(2001,8495681052187332),(2002,15489718099083),(2003,16589229743775),(2004,27836912270),(2005,13353362459780),(2006,51730597),(2007,32936921749),(2008,16311526184591),(2009,1135576492449437673150094),(2010,16524545476653),(2011,22860613667),(2012,16383207117454),(2013,41757838),(2014,63292124),(2015,16935246204054),(2016,17689007448750),(2017,31586864777),(2018,32123213479),(2019,2309849960699147671194),(2020,13378874286306869),(2021,63530651),(2022,8142874722520726),(2023,59091664),(2024,12674085459118120),(2025,116901),(2026,25097518732815),(2027,5390253308685359148),(2029,16317171194027),(2030,12674429190720552),(2031,8953355323399339),(2032,27295045803),(2033,2272956225921156214434),(2034,203557),(2035,31730014915),(2036,45173380),(2037,2021521471535075338),(2038,88229),(2039,203589),(2040,32805857940),(2041,4403021346264126598),(2042,24766018802216),(2043,199467),(2044,61167781),(2045,28506688165),(2046,27432946341),(2047,62216357),(2049,87717),(2050,90789),(2051,6849983777411741756),(2052,2365440418530687476269),(2053,14678217186379796),(2054,6849948454386434613),(2055,1034912775655315754502),(2056,13659239540611112),(2057,10527830424705064),(2058,13975906420312104),(2059,2021204812185488911),(2060,199463),(2061,8354875116201114),(2062,2217886738614036568218),(2063,1135576492943257451977882),(2064,24070674603),(2065,125605),(2066,101029),(2067,187185),(2069,16524813650120),(2070,15696548432516),(2071,4439367835568381575),(2072,196417),(2073,59853444),(2074,62212740),(2075,23932512403),(2076,196477),(2077,62236869),(2078,2292234781706977852),(2079,59853357),(2080,59087561),(2081,4241209726855632538),(2082,5660817756474075674),(2083,11977493386374),(2084,32274470565),(2085,115393),(2086,10281058111080964),(2087,1913118077396995599),(2088,5552840766824147476),(2089,16524814698668),(2090,185137),(2091,23395376774),(2092,8177645703238280),(2093,131297),(2094,32140284616),(2095,16868545252552),(2096,8671397023419542),(2097,6836921314907270),(2098,8670639898856598),(2099,2292234641039718455),(2100,9023792647082672),(2101,13449243306270267),(2102,26268053337143),(2103,28637738137),(2104,13378805574976060),(2105,211839),(2106,62227115),(2107,30248350868),(2108,13449243306260015),(2109,6849983638758523451),(2110,32946901716),(2111,16797136956100),(2112,2198555448270330287631),(2113,16454871502470),(2115,17005177570466),(2116,28946751841302),(2117,4620283948412502069),(2118,16524007018663),(2119,566865534806481813436712090),(2120,12393710260369481),(2121,11795577820454447),(2122,17624591612105),(2123,8989020060222626),(2124,27425576073),(2125,26268053338679),(2126,11970670339856969),(2127,2199871742326361114),(2128,12806297307780),(2129,1127379202644571864598),(2130,16452052139151),(2131,6849983638758520373),(2132,2272956331818945424521),(2133,8811239547181722),(2134,195393),(2135,196399),(2136,17624998465240),(2137,11758256690334734),(2138,27968494750),(2139,34418833624),(2140,11688645606022733),(2141,17484326206111),(2142,26268053304887),(2143,26336756529200),(2144,29772730366000),(2145,2273154701721233337481),(2146,2364576152228733417513),(2147,2364575797764532493865),(2148,195413),(2149,195405),(2150,8670227180917398),(2151,4439367835580984991),(2152,39916166),(2153,9024137058431177),(2154,28494080647),(2155,4439684908055106198),(2156,67224284),(2157,115329),(2158,67224265),(2159,1034821363151667218948),(2160,59089049),(2161,115408),(2162,620020381039898038594730022),(2163,4512095445861636762),(2164,16863704746628),(2165,26268053338742),(2166,6836922120737924),(2167,4510276845343252),(2168,23038237930606),(2169,1034912703362425965071),(2170,1894367009587613733),(2171,4511883240118262426),(2172,16868546303148),(2173,16589230019214),(2174,4511425704498387076),(2175,4006596684104668297),(2176,3534680502528812543513),(2177,13764333998724),(2178,30793640649),(2179,13770376155782),(2180,23381421615641),(2181,48053902),(2182,27425578628),(2183,27824829063),(2184,605636479971939107771462),(2185,605636479688952568639001),(2186,14679316294048324),(2187,1182847721010468499988),(2188,30655221957),(2189,9857678887364616),(2190,4511425430014735508),(2191,4331633837868157064),(2192,11358345694340),(2194,41759374),(2195,28507736741),(2196,34426713326),(2197,3699790403672804484),(2198,3500961729889246852),(2199,29042241183),(2200,28507738309),(2201,8460704180426383),(2202,16383207118025),(2203,1182847508248384006682),(2204,6903672856501586966),(2205,1182883853432964804127),(2206,3811507764698901149210),(2207,14539958841024591),(2208,29578589844),(2209,67224280),(2210,1163827537165161588665478),(2211,28398222369359),(2212,21381065743),(2213,27824827531),(2214,16313948932740),(2215,67224217),(2216,39654020),(2217,8458432396960280),(2218,4331880818486633127),(2221,2365785584796439774370),(2222,6633704478086300205),(2223,17555867409094),(2224,23130361487),(2225,43856009),(2226,16589230792334),(2227,31452649643),(2228,26268053335099),(2229,3699591022661129),(2230,16447085301386),(2231,13764332950150),(2232,27291900075),(2233,1182883749943451889744),(2234,7335808347709413420),(2235,28398357083703),(2236,2310247732943550005),(2237,196407),(2238,7507624615810182),(2239,4617890167421950501),(2240,1182883608653787073550),(2241,6147422235541944380),(2242,23376050819604),(2243,10278584881795109),(2244,20426549279),(2245,15418175045683),(2246,1071859813390835029012),(2247,12427517419887178),(2248,11971289486223892),(2249,4620181838529139376),(2250,17480564685979),(2251,32928516757),(2252,4258024827678390317),(2253,8316453904472613),(2254,14183638325391),(2255,6849983639559897645),(2256,29577259155),(2257,25012299419),(2258,6849983638351935547),(2259,4620674626440224943),(2260,11759150178277902),(2261,8460703375923343),(2262,185097),(2263,529875341137308364835844),(2264,29577264788),(2265,61170341),(2266,5588623342226401814),(2267,21320097883158),(2268,482604548669587120720900),(2269,1182883607762182381627),(2270,27563998868),(2271,185125),(2272,529875341137308909849092),(2273,9024135441238660),(2274,27694538374),(2275,6849983638758520891),(2276,121509),(2277,3176525669672703001),(2278,29584632453),(2279,64309897),(2280,16314218419850),(2281,1922197201079376878724),(2282,2051487103508289498246),(2283,45173385),(2284,28639065753),(2285,1967268544432590345),(2286,28637738132),(2287,32125048458),(2288,15147331832453),(2289,620110290868098563024445583),(2290,3735817413582200452),(2291,12393708110518857),(2292,12393710260367437),(2293,12393708110520397),(2294,32140284588),(2295,67224277),(2296,17622441762509),(2297,11827144316967),(2298,3392910653373043239),(2299,16655125669525),(2300,1211282129273552777613488),(2301,32123738283),(2302,62215845),(2303,31326309001),(2304,31455796395),(2305,2292128882443198026),(2306,12393711870980176),(2307,12393711870976073),(2308,12393708111568457),(2309,17625265851096),(2310,16038668087956),(2312,2226677025043123094682),(2313,6849983638355867181),(2314,16524814698700),(2315,923708835994003573764),(2316,12814822678501420),(2317,3947871807229455),(2318,32123213455),(2319,5282166917628467244),(2320,14321487269511),(2321,10280714513697289),(2322,16103487917711),(2323,29161229444),(2324,30104637471),(2325,30106267688),(2326,185127),(2329,10736186660490244),(2330,2021521471535075343),(2331,10351839440555526),(2332,32140284639),(2333,20218434833935),(2334,6489131755068493864),(2335,6489096157701104168),(2338,13799977028966440),(2339,32123735686),(2340,10351839440555529),(2341,8530729735642279),(2342,25580319041061),(2344,31318429318),(2345,24473325193),(2346,30915776137),(2347,4023837646518253609),(2348,4583550495292162606),(2349,3377775690813640562191),(2350,6561189349643294764),(2351,2347067846277272494126),(2352,24473325199),(2353,32125836455),(2354,10492439491008010),(2355,31320526473),(2356,8385998717784711),(2357,31320526470),(2358,15413580938776),(2359,32125832838),(2360,8458420575052303),(2361,16039740007084),(2362,150281),(2363,10311773024685060),(2365,30646815369),(2366,31317904009),(2367,31320530087),(2368,61168807),(2369,17625260313220),(2370,13483047643028036),(2371,25010198699),(2372,122535),(2373,17622165971009),(2374,3396511158398368112685),(2375,3356741605425482884),(2376,10316731723073576),(2377,15897598187146),(2378,22454276740),(2379,31317642895),(2380,33603810979),(2381,62217387),(2382,4367980327575576226),(2383,24206461151824),(2384,4620674970575816908),(2385,34291180270),(2386,2179892323958459750954),(2388,29847547545),(2389,8636831934548116),(2390,29046966420),(2391,55937172),(2392,8635455931780246),(2393,32941639318),(2394,26267918590511),(2395,27017947271),(2396,13449243306257967),(2397,15414409069080),(2398,2310249450926533145),(2399,32002907853),(2400,30256766665),(2401,11267810345121325),(2402,64072345),(2403,28641955993),(2404,23380216818244),(2405,4041780021495364120),(2406,2310319548554582542),(2407,16589230019247),(2408,15420841304653),(2409,14665352819350),(2410,21231862324),(2411,30106223156),(2412,8988607600222882),(2413,15421658409025),(2414,21238956609),(2415,52499078),(2416,52502153),(2417,1996074744839839223940),(2418,12252776573075),(2419,11977280841875481),(2420,11407237869474308),(2421,10460544131608),(2422,23395376773),(2423,11759356201950734),(2424,2310249041696684080),(2425,16672653873),(2426,7011549311978216494),(2427,8458008254521933),(2428,8600133716494996),(2429,26887393924),(2430,1182883855496568156240),(2431,12527371316255),(2432,26213909017),(2433,9024747328854187),(2434,7049394402925110),(2435,53311636),(2436,12428548212038212),(2437,16933634019990),(2438,4618312518551500836),(2439,17209721459866),(2440,16383072345223),(2441,2364576152508449184298),(2442,64309892),(2443,12393708110519885),(2444,2310319546407098927),(2445,16106306754186),(2446,17209454072986),(2447,32274487473),(2448,8952248670680672),(2449,32939022533),(2450,27426903684),(2451,20438651524),(2452,4330223016245231662),(2453,2310209297181206721685),(2454,8670639898832007),(2455,130785),(2456,8811378329097365),(2457,7931148401453188),(2458,7825802244218023),(2459,4060747981550340757),(2460,8458639104904839),(2461,59853461),(2462,8989227832695505),(2463,46484105),(2464,16524537586347),(2465,23395376777),(2466,9058972856847502),(2467,7082196636039131669),(2468,4006810749037784198),(2469,8177439544283784),(2470,8671741968469127),(2472,2364575727395786742315),(2473,1182847719083229604377),(2474,241265155160072067690461730478666),(2475,17626477223095),(2476,11979644804746),(2477,6838367111687812),(2478,7083641948377206821),(2480,11836422675021),(2481,7259952758678031),(2482,14110888107654),(2483,3910831337905670),(2484,17622442811081),(2485,7519155002404807706),(2486,13483180107256846),(2487,6849983638754591291),(2488,15406064755245),(2489,23450538506288),(2490,4511425704498366509),(2491,27425327748),(2492,1034912703362023575055),(2493,29577009812),(2494,12798616959540),(2495,17555729249969),(2496,15835331120791),(2497,8424486197093007),(2498,188197),(2499,27565062842),(2500,30244110380),(2502,11267810345121839),(2503,3507191623459506514477),(2504,28637755033),(2505,8456226908430872),(2506,6849983638764022317),(2508,1857398283120910341252),(2509,11973861605937),(2510,28509049029),(2511,11973849014829),(2512,16516060840497),(2513,529930735412725432733193),(2514,14595961976901),(2515,5372203513187933706),(2516,28362481289),(2517,8459665843192369),(2518,1376592682942696028213),(2519,32274501292),(2520,1211282291755597259435166),(2521,16317309628629),(2522,64309909),(2524,3970782161138690180),(2525,188199),(2526,4439684908055109270),(2527,31998188233),(2528,185157),(2529,16387099433670),(2530,1381111266239533025348100),(2531,6363594879812024380),(2532,16383207119502),(2533,7895344994361928),(2534,8458018991940160),(2535,3465317336850131501),(2536,6849983639568040508),(2537,53565093),(2538,14252499100335),(2540,4367979984658203810),(2541,8213243466714262),(2542,55405747),(2543,6849983777409644604),(2544,32946903764),(2545,1182847719701704894996),(2546,6849983638354029101),(2547,32946890917),(2548,34291180207),(2549,615316682265679036411360399),(2550,32943220915),(2551,605636534154152119396884),(2552,66962140),(2553,12806297312423),(2554,8670639482543751),(2555,26218151055),(2556,17487022115502),(2557,64346835),(2558,4620674413153048202),(2559,64342227),(2560,1173569424516829970999),(2561,10351221367918095),(2562,67224272),(2563,7754605910900374),(2564,29578575508),(2565,1035020967604187580937),(2566,17273598334602),(2567,166695),(2568,10386271933336068),(2569,3970782161138698901),(2570,6489025786398395913),(2571,19661703626254),(2572,32932195507),(2573,12805221734031),(2574,4006810751185267846),(2575,61164169),(2577,16105367754383),(2578,7613663604445316),(2579,1299467443392221702),(2580,1182847719701704632852),(2581,7612630668489352),(2582,27694540431),(2583,8457466807606313),(2584,1035021001272032513551),(2585,32269247180),(2586,32936923333),(2587,53565603),(2588,8178677567555720),(2589,2364720687567690043964),(2590,4618312934497517621),(2591,15418974089240),(2592,529930752651280512196105),(2593,30115183668),(2594,4617889892538796553),(2595,11840996278828),(2596,15420593617996),(2597,27694538377),(2599,1211282129203047132136610),(2600,6849948453312692796),(2601,5378642594998538279),(2602,3746602165178009931815),(2604,1722263835152777183516712),(2605,20081801185813),(2606,61190793),(2607,33212944009),(2608,6561154026619312172),(2609,6561154026617987628),(2610,4439649723683007655),(2611,39917193),(2612,4439755275991592073),(2613,4472889954560543),(2614,9293627406422532),(2616,16040144767620),(2617,17557205645996),(2618,2236405857767107429538),(2619,2365441265849369393197),(2620,22076165223991),(2621,9056771813760172),(2622,13219149722263),(2623,6768205737046670),(2624,11267811955730992),(2625,2051487103507346297478),(2626,4439367835569164935),(2627,66962073),(2628,16518461022765),(2629,32262674481),(2630,31327588998),(2631,1182846663342417537567),(2632,21381067406),(2635,8601509584806606),(2636,2310120247737564354731),(2637,24472538767),(2638,31326310597),(2639,8952249477036608),(2640,2365477294646656792623),(2641,2365785408875379393698),(2642,2143215012239865051183),(2643,16524007018121),(2644,13689750181400079),(2645,15410510225960),(2646,8953355317894287),(2647,13449173369910831),(2648,16933231366806),(2649,67480217),(2650,11302996611210799),(2651,2291987043023356463),(2653,13449173917015599),(2654,20149866631208),(2656,61165193),(2659,16593392080073),(2661,8670639495393941),(2664,2263913103353794081429),(2667,62745767),(2668,29583308952)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34246,get4 s34246 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34246 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168a08560dd5e256a8c36577582f60b9a229b09a0160be9de60d8c3660b5bc32b69bc1433cc1a3ab4edf7239ca60e99cad228c7ca32388a229f90ce42591a23b78855a77cc3a31199fda76d23ea75ce8a9a95d0f0d29d0da74c41672869cfa7396be31196a1a73cc3a30f96a5a72e9ca30e8c3e66969cb6738c466686353323a351a71d46a0369565a70d1a6408917127dde2e49d9efd22ac8aa26fc9be38789f5420c8a242049f7323873e27d69bf12c84458c0cc9e8c065dfa0f9bed849e12697769bb1dd9e6129edefe29e9c6593adbbe798876e7975e5b796854275440eb01580ea93a9ab9a6dcbf60278b7a10ca9b30c5a77632959230da99220c297a1a6ac30a15b69a753784ae51f69a313095eda67c926797699b2d5a429a64e492211698b12da17e7cf698712d9f3e324a6d93b8cc923b856530209651604ca5a60469473cda945573cb7a57340f33a580f11f8dd121f85abf2c59abd429c05a42964b7343a4b59c0ca0aa6c5a2b262a701670da2a670682b0d4a8296aec0566ae65d3016a5d11e3c0821e347df23587dd21fca1a21f48032948801a5fc14631e58f701798f5604cf1660467470d4a74508cc232a6856433a39641a51dd12a51533f3cd933d059c11a05961e72c8a1e592dc43692d66a726ca6a5a5bc85210ea8619dec1fe2694e3738da761391ca8a391a779889c8722695a2f1be86fe8895a133c59a2e17159bb12d94e9623d88e66e8f16684676711e8cf16b3c9126b366973cc8f2e57a523b332a54529ac9124678a6a1f0923987bc8e29a55a1738ba10e1f0a1ed226cc9e22699f943acc9e43aa96d650c9129d9a039623d9ba68557cf62399420c297cd682e40268d593f64f8f323cb9a0964fd9fe3ca9a015f1d88a64f830a5f14887221893da5ccbca36d66972f8a695a4ae03631c692738b8e26317689b07e8a928a5a626a268049653c4a653a58ab65397f20c298a93b5cbe23b568f37b39d6e0d19dd1268c97e2688e81a37cbe24cac9de3b54bdb3278bda4ca99f9654e8de65468eb3cb95e5a37cf163c89949654d9523cb994d818c6ca8188bd9a2bcf1e12da17e95c689b9a8a909a1fc5c648d94c1442c9a67e691094a1e8f24a168432d18be568be0626b45a2b68a9a2e3cb8f1668968270e580160c06103710a10277f676f16b893e2798f3638a8a8e2f88e6e45b933e246a76e14867af205882e28f678f920840d9dbc02a07da2899cbd2d2492671734b9e619afce9e89466ab131947d9a8ca2e0a656331439f26158900a254894e58c669f0c29c254e2c8aa4e2665354d8f323ca994998cca3289466278a5817e0126353228a35197cc33e75b654f81ca0f194ec74a33c4ee33b88d4d947ce2a93ce41695064bb387a6316b9c2423a59ae5677c39289456972938e8e18699dd4ebc60a14386ca5a585c94ead3ae4ea8049927cf1a95c6493316a8e98dac3b67a56227224893d888e10e269561f0908e9618680f1585d61e585544305085f13b4ce8a38781f283691a246991824088ec68da8ed127de22227da225420cc8e3a28a5a30d87ca510908245fa6a94e2c9be0369389625cc9262563c38f0a82698aa5f121ec9da6b6413b031898228f887a04e53234c89f31921c52a71f648301f82fd918dbee760835e7bb645f66e99b15efd7be3c497b18bfc2727f85d3f7a79da60d59c0d4ced33a74f83b28bf5d3f74f9d6d795c55a795635f0b69cf98cdc09e2dda35d6ecdbbe0ec9bb172adcba0e99ca98ccde2a10a9c392aecaba2af8ca974fd33a0ea9d3d8bfde1e0e99e61749e626749a6a279d5d278bf83aa7545d131be86fe220893d6d9e3326d99d120ea83c67495d1375183ba7445b678cca3360f29b65907c12a0e658bb25d98b984eca5284e62b336c8b8636e5cf773d9cfa0ea9cfd76addaa76b83a676d5dab0ef83b276a62af334893e94e5c8f7239c79891c42276b61a778483c2790613f74ca10a754564716c96454bcc0724bc60ff04aa51d201c8b61c18805602d80a83f610b0e983ae7684f8f2ff8d563e35c8f72983ae7235cbfa068a3d72bc3b672f5ca772b9ca60f09c75823df9a92a605386e88f5809cf268bc601f8f7a29e0786003520947230d94855f4d7d25fe8c365ff5fb352088ba51c5f433c997fd7cac5b2825a455587d61a1c1961d6bbca323bf88916bac9d62aa5ae72208886321815e7d08eed6b7ca4e3c9a71d6b6c1fa08e5ad72778e2a3cda1a56b4c4ae1b25acb30d8f2a3b25ac7a1f9ac60aa829e5115ac755d82a250c448712180ae21d8f756afccfa92e4f7704d8191037c0de3dda4916aecb220d79f19681da063c59a01628e7fe3a0587769598766288f2a6294ddb0b3a3be3765aaf29aa15569ec9ca2695a6702fa08d3adcbfe3ad5a579948f2e3cc98ad693c3ae106a02674154db3c994d968dc40e8cc8f711c8db921c8871a23d5a332dda09d67dc50e0c2a13d536c8ba536a349679cb762c8a01d5dfe76a5df568f5a39b9d677e78e2a7509f4278ec5) (ReplayFast.packedGroup 6 0x443911263d8ace4368fae419809a0288ca2641a8b61c38e163a4854226a8dc52d1cb467b280829924b476269efa1fd97c11dfdd822cb9bee0158a961df9ede616952e2d18fba3ef878e3df90de7bb988a1d88b727bfa706a369c65622dede2a5890233d8d7a7e89efd616dd826fb9b4e6d5a4620d08d9e77988fa2408b9239f9a2a1d1a7b52dcccfa91e4b477b29ede2a59bee2cb82e63ef90de1e589021d8932e94f90e226a9b4a6d48b467bba84e02680960289c66431a7062dc9efe33e8bb92d1e84e025809e622479733d8d9e35e9eee7bf877291e477f7609bee6d588966169eca0208b469188342a4e87961df9de69718b9268a8e5e8324b472258b2e6fb805654b8fba3ef8f7e437a1ca2b48b467bb8776349a82a2ee80e67798b6e024a1067bf61cb0209bee88ca05a1d889c60398092025809e7199de6691845e82ca389616dd822cb9bee0159b4e6d5876e1fda5d277a906e918834244b8fba779a8c20bb8b927bf9a2a35b846293f833216080ce616a1152b0dfd67bfa1ca13490023fe91167fb83762af8ac22ee61cb10684167198492779618f0e89f59862cb560fda4f5846c3a28eb6023357a3557d8e70676e9c667798346a548faa0b95caf1da87096eec072689c0ae041594765188ba97b594b0e88c79651d5ae22f9585629cb5288c589b1dd876e7bba93a7b24c7731d8c0a749588b7199a4677955bb6fb9d8291883422cfa11a779511f397a8c92e0e00227dc6ba12ba85d25fdde62fba8610abe0b625f82ae19f897e0ab868625f82ae196957625f82ae095868ea698b82892a0de930885e1b29de6413905262a97c6839918227d994a6518a5a37da00d27dc5c627d4b83a699b4e6d5911e277a66a77998aa1b2904e8398b8127dc9f66294b83537953227dc30a17197ed25fc2ae25f89f502acb8202a831525fd5ba6b185ae25f95ba6b1868a0959532579957683795e254291da96d55bb195897f25f9ac656e85ae1ac55bb511988a71995ba065497f16a897e79d9b4e6d585b2447a456277a542872497f25f84e61048cf616e846611a844e1169c667bf9e2e779811a2fd8b7a0df8fe64128caa21495aa52b9ede3649efa31195e1622d4de05895be56eccca4d7497f1b598361b586b253784f24d78ccaa6b81967799c6610b897d294c87689949f70ab8a5227d9e762a0d5de9aa957527dc65627d4a5327d8a820e09e2e72b884a0e8846611a845a7199efe77980a69b349f79d595de1b59e7653784b251f497f0f59e2d198e79657742af6898cf6198824a0aba286a028a668a7915225f89c223682827dd812201ea2060569bee0e895ba1048496119848a7bf9e767798c2e0d282bb80ca0210abc66227d8692622a18a198988a27d824a0a1821a892a0de122849611f9de67bf9e2e0ae8b7a2fd989a49195aa54c95e648f82ae2948fa65788dee833589b19889f61048ab255d581b0e88159447d40a043a4526fb49f76229a26198981a4479e76626858e5379de6109841627d511f1989a26622981a5379bba55595e64478e9612786ca163904e779a0e610c8ee56eed81a1999575648c06a993589b885981b1a9981a79d8ab229e9e2e6269f6249d8daa7bf9bbaa78589b719989a7dd581b1a984ee863a8369309e2e77994de648a3e6606618f6d39b567199f7625f8ab299a9de610b911d622c6621a686621a7988a198589b083842a1089efe9379de5622e9e65379532930a18e51f588762298861c19899a79df76537820ea7969eb3329aee3c169e754c947e0caa18da78c42677969df0e88505689e0b672b86626898692a7767979e595a9689e9e268986a6061a24a862679722da795862e18a50269e31a7a9df689a75755da7561409e75a71c9267b2511f4479e2d689da2672bd5de23e9ede96895a9689c5b219986766899ede8629571689c67616ca9c649f997a5adda2672b96b5a71c67609286665798ab23249efe21d9c660a6820e9379de610886d679d618b55595e654c971760f9509198c6625c5a1899b0d4ce0369459977d3e605894018fbd432532816255b618b51ea18a60d86a9862e18a1a5a7d22848a3a3a682828fba3167ac618b1a8983716b9ac55c5e18a5c5a09616a85b279495e654c824203c95095c5e0965c5974616a970616c9836580618b82586628629445950c34e0cf834a7bba5de760645356480da51f618b19c85b2914866a9508be227786d67bb96d68626543914810e6fb940a0369591947e30a48f5caf60f990960dd83e5bf4a7b105841a1078a7906bc1ae28f466360d85b2198583772b86628a79836279a51d72bc6621fbc5ae1aa466372b86628259445198dcae198a0961fb4a8331e982e7be47ef79495de56a95e26d28a5a30da34a7be917e1fb8a8193cce2aa19a4f11fbce2a950a4162d4a8667b287ee7b75caf198a65e6b15ca7296a7bd1ade9c64fd466382d9ac65799e5257786b6198953285e91a246095e28d295a91adc5aa1ad583760d9ef9723c40e76f9a03)) (q (ReplayFast.packedGroup 6 0x5339e2e1638a790bade767608b3e0ba859e2cf87ce90a9ede1f38b3e6d39b567bf8d1e2d1a26a2838a3680e47cf1d883560158cf63559efe51583ee78b841e7f584d2002a4650bacb3e79d9ede7609946a4e989a3559eca7bf82ea167c3a27ed9d250bacb3a0d5a446a1394a23ea800a0fb9fee1c99e2d0b8dbee79d9d820d580562a582e27bb8b2216787621f39aba0ba83a274981c604aa536204801a01e9ceea1ea8b67c0867a69247cf2c883560158fba3ef8f7e437a8da91f9c668089efd167dd822c89bee79d835601589023579efe6299ecaa1da47e4439112446a0323eb8f7e0b9a8da0e89d267198c6630b9de50b8dd8279d8b3e36082e20e88c750b8c78e7b28b3a2a58d82240876222583560158c26911932e77a8faa3ee8a4694fa0327fb8f7e439a8da4219c66202a0221f39efe1c98c2e78b9de611da535026c2ae02688c299f806a9929e2e7be8a966d39b5676083b60b8859e7b789c67bb8d260d19de68a882ca76ea2c602d8da6744822e08d9f569a4a1fe1608146a1e980d271ca96760859e7b7806a9929e2e0ed8b2e2fc9b4e8ff9eca01987f627187621ea870a41b912e31488ae568a2a2397a199271e3fe7b287f601aa64a78b8bf2651a5c233d8d6e7198c527ea9efd167c06a6d39b562b09eee0d19de68a8a2c602d8236041a6921e1831b16789a50b8defa01aa64a78b83b62cb8a962f09ede33b9eee34989c61d894567ec84ee1398da676e9de62dda6f21389c66443911202ba64e9a1a38a80c8fae43e824a3329d0a0b89f3a837948a000946a48f91da0c649c77bb9ede7be806a9929e2e2fc9946369a5c276e89c67194bc301aa64a78b83b62cb8bf22b09eee2f087621e49eca7d882e67bf8c1f3ef90de2dc4bc32b09eee01aa64a78b890235e9efe2dba5c20419c6602da09e7794ac336796dd230c09a01a82ae79d8bc2230a83e7bb834e77980b68e79f0203fa58a08ba24e73ba9c648f40631c2806273b497f8a881061e187a2a0e48c32a588c27b78e167b78cee7be48c379d806a7bea6ee78b92a625f87621e988c27bb9c6634a811a2b0497f01aa6ee78b9e767be890223c884a6ee9c6625f9d067bb8daa3f78cc23348f62307497f33da4faa468d6a0f780b67bfa94225f4bc379d809a6d39b567608bc20d6833e7bb9de602da4cea2f859aa34a5bd2f0defa79d9d8202682ae2f08d067be9d8279d83c22f087627b78dc67b2a3fe385cdba7ec4dc71fd9de9341c7620f087921e99eca7bb82e634aa9792f0defa2f09ede33b8dba6514cef8ff9eca1fd94712f0ca9624088f27be806a79d9d822128bc236a8cc233487f233b9eca4d1810d33bdc667bb9efa79d9d820f082e63eaa032307c1c292a9de52f0ccf60f0a3fe35a9eca7bf82e62fb8faa43695ce1c3e5f6779409b026a00a1c349c768c9de51c3c09a01f9bee0ab9e761c383620bf9eed1c3c07e1c383a207192a51e5c3a27fc470f79d9bee7be8a969209eee34a870e7b78dba1e587b689389c682c8b4760c95ad1c3defa7bb8b1679d8d2a1c387622309c6690d9a4e7799e2e04a83de8b69efe91fa0aa34248c37be9eee2c59e7634a807e048815a0f79e2e2fc8826779928a7bf8daa91f8b6e10788fa443884a97a48271058b762ee90dea2a470f79d9efa1c387f38f189011e5dffa6269eca1fd95851dfc09e3f08c2d1c3dc6601f890233d9a4e9bb9e2d047cc2e9dd95cd026dbee7be82ae760809a79d83560f0952e3ef90de1c387620479eee34a8bc1047c0560f0835654b8fba3df87622cb811e7b78d3603b82aa86f411f01583c20d5952e3ee8f7e1d8a8da7198faa7fb8a966d29b52225878e7b29dea4cb8a4a1fca53e438939a7bf8d06627877e78b8726107811e89e90f11dfc0560f0835654b8fba3df8762a369c663eaa03230ba52e779470f6fb9efa76082ae0269e760f0835654b8fae3ff8fbe4378fba3df8b2e0158a961c3877e7bb8d2a1e5a876a36a47e1389c667bf928a77947977be9d8279d83c20d5952e3ea9fee020879678b840e741a21a7194797020872a29b812a6d39b5624088f236a886a33485f233b477f0ab9d8279d83567be83c254b8fba3df8fae3ff870e2a5877e78b890233d8d6a7bf841e134477f79d83c20d5952e3eb8ffe3eaa0320ab8a962408cf635a9efe30b9de6342a52e719470f79d9efa7b78d366268825026dd826fb9efa1df83b678b809a918834277980a3112a501026defa760877e0ed9e2e04a83a27579efe2cb9bee2a5809a1d880a27b7a64a01e808273b9eca1c39eee2dc911263d8fae0259906719a87a114a0411c3e64a0209eca1d8812a7579efe36788fa21284fa2fb8412114844a7199de6a20a4769ae8fc5028c7620ed9e2e04a83a27579efe01588960289c667dc809621480e63e090aa2308c465f640a304a9d5e18c8452307a26a8ce409b7be812a7579efe2fb8b2e01582b62a59b4a6d48b467b7a64a24088f201e808233d8d9e2129cee7b29eee1ba87961dc8b6e) (ReplayFast.packedGroup 6 0xa50809e0d08b7a607831502ac0562cb87ea6919c666e88fde3f99fca7f78f6a0bba8c26db9ede20a9eca7cc8df639b9f01028c0620f580a2779834251540a3028806302aa3920184003443911280c90660c580021c240ab09380aa7b7806279d809a76082ae7bb8d4212183a27499f8a90e883e94d9de67199eca104876a87944877609e760ab9eee0d680aa7b7806202687ea12142af760806209382ae0e8a3d90abc09a0ab80620939e761e89de60cf87ea20f9eca77a876282e47a32e1848e92a424f01882ae026824e0e892f26d39b56749874b210882217c9c05093c0628e480aa7b7806279d809a1fa9d820939eee0d6848720fa1ea7b2424f76080aa7b79e767bf8d1e0939c661219cca7794487a6082ad093de767bf80620ab809a1fa824e779833e20f84867b29e2e77a87621d244870fb9455093c0aa74480620ab809a6d39b569338b920b28b3e01a8122970820a1e287aa6fd89a63168e3a2f340ab1c3806302a82ae8469efa018824e36e9e767bb8d2a121406309380aa0ab809a7be9eee2c59e7634a87ea20a80621e883a24a99f8a90e9de671987cf0d397851e8cb1679d8d2a1fa87a2779834e2dd8ac278b83de51547a301c9b4e6d580b6937810603f82021e187a20c640637b29efa7bb9e7601c9efe0189de615a834e2db8b1634a84926af406301c9efa02d810603f8762018856b0e89fd1018cb166af912a7f7822e018424f02aa83e0ab40ab7609e760939eee0d680aa7be9ede34d83c22cb809a1fa88c27798b7615a87ce7bf9c6629e9e2e2b0cbf2105a2eaa2a4a7b055a439230dd8279d824e02a8dba7be9ede34d82ae0f080b62308a7a10394b129ecb9a3059f8a11e9dbe0ce868233848c379d9eee0d69ede34d83c22cb809a1fa9efea308b6e124e02a44a424f7be9e7602a9ede34d809a76083c22cb87ea1249de60cf856a7bf87ce719824e78b8bf21058c52448912a7fb9fca9328006742424f093a4391f3cd36108a02e134a04e90c456b0cf83c22cba8c2109912244aa0327f2a46e0009d09124defa79d80aa7b78d3676083c22cb82ae02687ea2e4a4aa15a849211e9c6678b8bf27eb9d0515adefa79d80aa7b78d3676083c236c8487026815652c40ab7be9e7676083c22cb82ae02687ea20a9eca01980aa7bb8d2a0d69d0a3ef8f6a437a8b102add820199efa79d83c22cb8ba60b59de60cf9d0a77a93223ea8fbe26ba0323daa8c67bf80aa103945502ac8960359b4a6d4812a1219c6610880a6a0180aa0c38b7e1de9076431856a8ef9eb10b5c0b6a4642af0b5a3920ab470f20c80990b5defa0ab9bee79d82d60e892a61f39ede1c3a3f67e284127799ff27bb90fe916a8291c3defe7d6870d1f3dbee02687ea20a9eca1c39efe8fd9f8a1049de68b59ff27bb470f7b28b2a6fb809a1fa9ff27bb83620dde8760bad2fe9e08b710b5defa79d82d67b78d3609394b236e9ff20ab42d77be82ae6fb9e7602687ea20a9eca2ca824e7fc9eee34a8362a1d82d64bf42af6fb809a0ab9e76760835601587ea20c883e7b79eca2ce876e77a870a0e89d2641c8f82a3680e6719809e3199de50abdefa0939d8279d83c26fb8356515424f055809b0ab809a09383760baa18a76042eb0dd83fe093806a056870e7bb812e048a64a78b82ea1f38d6298f47cf2c89ede7199efe2228d0e21484367cd913e44e91163f69ba21f382da54047cf2db8bba1d89c911c3cd86a5f42eb0dd824e01a82e90dde39209383767b7806a1c381c60569d26048812e5b994a622788ba52aa1f652c470f09383767b79d8279d806a0e883ee0519e2e1c39eee350835a23087621f39eca1bda0762d49df22b08a7a7794ac30d684162714a7b0b280b67d5a2fa0a049c72c88b76138910e444a0323eb83160009f191f3de761f3841629e858e77948c30d68d426329eca1daa97a8c3470f0fb9e2e0e8806a6d39b568ff9eca1c39efe35599461e287aa2309fb11c3c06a6d39b56347841e1c3878a1ea87ce230c33e779a8be8a889a51f3e30e1d3cfae922470f01a874a0cf870d1d2e30e3ea9fee6e8a5c271943777609e7601a8a960dd81c678b874e7bf8d5e31e43772a5874a7bb835a2258c260e883ee78b874e7bf8d5e8d5890271987621e4841a0469eca8c3932e77a8faa291a53e7fb90e60dd90862fe88091d3c74a7bb8b220d6874e1d8879291f9eca4448fae8c3474f107874a7bb8d120d688f2632884a7b29f369c2a30d1d2cd825b7424f8e4824d167c852a1842eb0ff8d92a5f8159093c59e7bba4620ba9ede6fb824e0ff9b4e6d5874a1ed80822d49df287e8c0231f474b1dd946d167caca09342eb0938d9298f424f8e4824d0b8c05a2c7a8da8d6a47d093dbee79d9d820d580566d39b560b89ede0ba9eee35087762c8a33677982ca16787b61bd808281d8b5215c8a6e1d287461d39f5680d8b0e31f81460dc9fe6372824d167deee79d9bee7b79d820158d420d58b221dda33677999465618db6227958a334a536))) (q (q (ReplayFast.packedGroup 6 0x10e9eaea20884a0508aca15683751c3daf66be878e7979a3604a80d611f81c6943917601ea5da1a38a6e2999cba196821e6708be26999852585411f026878e003870e1e7811e29e41337bc83c275e411f1e7878e1c3948268d81c601e801204a8cf6047884a2f881312b2dcba099827617c9cbd2b0c2ce1f0a81929ec30629e9c5a4e79ef2230a47529ecf720f09d7a30b8426230e0323fe86c6136411f3dc9a362309ef20478bea11f8395230c3c275e8bee047413323c813283b48771e383a21c39d3a79a9e6e015a78a2cb8cfe3ef8f6a39b80a11c3c3a221d8d320e8870e21ddef275d8c2e01587369e2470f0e8870e75a9d7a2ca8bee2de8c2e1098fc63f4a03243e904a3fe87d73138ca63c584cd1c3c3a2018409b003809a3dc870e06ec1ba73f409b02683a200387a274e9e6a79b8cfe12447a3520879f34c8d1a7bc432382d99c1026c00e68d809a3dc879e74e9d7675e9cfe8b09c1a10a84722e4a4fe0cca50e417975e00a8c460c8479f003809a3dc9a3618c81b91c3c00e68d863311ca501154dc420f09c5906eddb60f09dd9026ccf600383a202681ba154459f7139c427179c5a2cea8c5154ddb673f9dda7779c2a54b9c0234241bb0039a3611c81b9137ceb239b9d7d124d89e3ac837739b9e7106ec00e68da4fe04aa7fa00385aa522946a3c59485028de6a79b9e722fb8eb2313409b0e89a3694b9db673f9dda018d52e3eb8ffe1b184dd003c00e8e480a2018800e358809a6d39b5676081ba0dd9bee76e9de60d19eee2cfa94e82e84631ea8e5e269845701aa2a10dddd822ff8d62035834291895ba7798b866919f528aa41bb00380a2018809a06e9bee1159e2e76e9de676083fe1189c668f69eee2dd8376a078f9d118c3fe358846e13e41bb760800e026846277981ba7b7809e01587ea20f9eca2ce876e90b445700380a2018845694d4463028800e018809a1188b9a33987d606ea4420cc41bb1c3800f02880620269efa0039eee06ea00a76044870fc9fd106ec2ae78b8bf21fa83b606e9bee76e9de60d19dba7798b760ab9e2e0ed8bf22c5a09e719846e02ba38a21d9ede349849231441bb2c587ea6ae8fba3ef906e3da92fe3149eca349882a7b7400f028806202681ba7798b8635b9efa1faa36676082ae78b8bf20ed859e0d09bee1219c66029811a18e8fde15480660034317a2e8315167e36676082ae78b83b62e18d6e1219c66a548faa54b82e66fb85537b2879ea10448735b846e73a42af1158c1609341bb028806235b809a118815613e40a3028a3920289efe0269d820ab9eee06e9de620c883e0dd9ede7b2906e343876a44684e10ddcb221fa883220f9ede7b2806672b41bb7bf82ae7bb8b6e7608b22028806202687ea06e9e2e20c883e7b79eca34380661da870a418906e436911a92d8bba719848691841bb06e80a10abc2ae0288062361819d0bbcb3a0198342027876ea08a46d06ec062112a535067c6d6141400f7f79fca0ad86ea2ce9f3200382ee248819e06e855273b42af02883fe01840a3018809a7be80a20e882ae0dd9e2e0eda6190ddca720e8812a6d39b5611391750bece6e64742af02883a27f69bee02883a27bf9efa2fb806202687ea6d39b567608b2e0ed9e2e0be9de60d0859e7bb8cfa0dd882a0ab9edea5b9c65167defe2de83427be80a20ed9e2e0158b2e0e88bee0268632719843a7aba4763f187a27b2882a7b78d0216747a34199efa2cb82b62fb87ea1ba9f32434892237a8dbe83e9f0118cc2ce018809a6d39b5611486328b88ae62bd8afa0ab84fa3678a72a6442af114812a0ab42fb7be80a276083b678b812a2cb9bee0e89efe018809a1fa9b4e6d5844a0be9eee91882ae0dddbee0dd9ec90bec0a20e89efa0ed9e2e04a806211283962be8ae62b582ce7bf809a6d39b56691a4fe719905e0cc820a0339bf63679ede4299eca0abc83a45d40a37bf9efa2fb806202687ea0289eee2db8cfa6af912244a9fee4369fde0ab87a26fb82fa2309e2ea509ba232a9c6621280ae119a389230d8260f48b5e2d89f027b28f9a0219ced0bec0726d39b560be80b678b9ba2719985e117a64e041a4a608089e27e647a30ab9efe02687ea6af912a7f792fe7b280620fc9f590abdefe02687ea6af912a7f291227fba0320189d826ae9bee0ab9e2e6e89c661219de60d1a8a5121c45e02ba38a9dfa5c10abc09a1fa9abe44a9fca7609aba6fb9116448a03233e82ce0ab9de60d184e2742a4760b987620179c667b2812a73b80ae1bda0c688342af7609aba6fb80621129f86093c3d68b340a3028a36601840a37be9efe018809a0289bee7608b2e1fa9b4e6d5824e78b82ae7199ba23f98f6aa2ea8c27b783171e9a91a0438e5ea4242af2cb80ae970a91a1d8879e7b79ecaa30806641a8709093dd822cb8bee1fa9b4e6d583d604a8a7245d8412114844a7199de62de824e7b78d02a30885297a9121093c7a693980ab16c810d028dd822cb9efe018809a0289e2e02a9de6) (ReplayFast.packedGroup 6 0x17ca81a0e698422b58af60999f969559c7d04cda3604a9aa20e883c26d0882a7b0882e20587ea0dd81ba1679ee204c876297041332ce80661c2a782138411f003871202640ef109a46d026c00e1e7806203b9d7a04c9be601a809a717811e36a9ee61d39dde0708b763f18fae1fe474f02d99167b182e63ef90de7fa8bf9047c78e0b59ec677782e6108874d026c00e01880ee6f99a3601a813275e9ef21e7809a777811e31287621e987927b99ec631684e1047c06203b83126f9409b026811d03bc00e0189a3603b83233dc81c601a9b860f09be103bc00e1e7806203b9d766e18bee0c89c1a290842a0b587a673fa86221288f28a7810d0c8c0ee75d80626e19a8e6a4800e1e79a360c8811e2309cfd0c8c06203b83126e140ef0e8800e1e79a3603b8322290cdaa52047fb0b987fa2908792898a3de2404a43713a02e77347fb6e79bde90d9b69133cb6e2de9dd50c8c78e18c83221339c5a7b087d791d87360b944cf1098b7a1e38b2e1f582e680b9c4d0c8ddce70a82e610a8fae3ff86c613340ef003879e0189a360b38a4203b9b466f883221fe9dda230c42611f80ae04a9b26064886e2e98ab229998791fec0ae6d183a268d812a11d84920b581927b8886e2c88ba629982762409ce61d88792017a47e8dfa7890c8c0626f8831302ba91a36a40ef0039a3601888c211f9a361e7811e2cb814e0e880ee299827624087621fe8322775831291f8c5b8df82e51fecb2e1e387a67369b9e9e28b7a10987d503bda361e7811e05380ee0c4832310997690c4ddce6e787924d1a20503bcb2e2fb9a360b38a420e8812a0b98faa3ef8fae80c90da3da8ffe03b8c4e1fe8eb20c49ab66e79b2609283227234c4b02b8bfb63e8101047c12a11d8492030811d2e9c24a17c9c8d290e75268f43231a3865a0c848c3003879e0189a3636a809a230847e2e947d72fb8faa3ef8fae4368f6a3ff87d5230c78e2cb8bee0e88a4209d9cda230a7892e9c78e05383a268d812a0b38bfa0b98ba63ef8f6a03b4bfb6f59dce6c987a602b842688191e6831a3612e9cb2e2fb83a20b987fa230cfaa3ef8fae80c90da3da8ffe3138eb223083132de84260c484ce8338ca5230db9e167c7a6970409b94b8da9018c00e026806236c859e1fa9d3a79a9e6e7988d022fb88c20e89af66be9a3604a8ba62f08bcf29c91752f0c47e68d4ba779a9e6e7988d020ba4b7f04c87130558f71167c0621c3800d0bac5529e4a4e1018c09a1fa882a0189d3a79a9e6e7978b2e1679e661dc82e9167c062003809a20b9e6e1fa9d3a79a8bee33f88c21679c4220a9e5e1ba8b2e01582b62df9db62dea4767ab8fc641990d21c48dbe37a892283e9e712dfc00e026882e0188b7d2e0c47217ca50d2dfc7ea74e9e6a79b8bee33f88c20e89af66be8b81167c3a26bd9afa68d812a16748c32cba43e54b4063003879e026882e20a87ea0188f7204c8b7e2309d7675a9c1a2fb8b2a10a8ba673f8b7a30b84db3f18fd280c90fa4128ffa3128ca63c584d92e9c82e0039a8e2e98f71230c00e3dc83c2154842a2f09dda2308c2d2f0c82e0038f720f09b422e9daa22e0da3604a847245d4b7f3dc9aa268d812a2df9a8e1674b7f3dc9aa268d812a0f09b42167c47e45d437735ca44a12482628214063003809a1fa882a205882e0dd83a21e780610ddc3a21e79a3604a859e6a49a8e75d9d6a2fb8b2a31491223daa0324018c2e3429cfe0dd9c19167c3a21e79a3604a80569e28faa3ef8fae80c8f6a3ff8c2e342859e03b9b426d19dda0ddc49211d85f20a49c8d03bcb2ea31409b0039a3602683763dc80ee7c88b7e7989d3a79a9e6e79987760158b2e2dc911a3dfa33603981ba025a2c27104b7f7c881322df9d7675c9d6e2fb8b162db877691f910e80c90da30b81ba8b09c1a10a885232a4b7f01583c27b49ee21dd8b2291fa33644681ba3dfa8da8b0855103bcf7236a9a3603b9d3a79b9e6a2cb9e6603581c601e808272e9e5e1dc8b72444a68ea738acb8a7a23d03bcf7236a9a3604a879e04c80ee75d9d722c58aca706842a0b89d6a02086c6a7284da400a6364458ad62dc87621cb4acb75d9d722c581c60209d6a1dca47e443a03230ba2c206e40ef3dc9a360f080ee7b842e31dc82e103bcb220f081c601e80827399ec21dca47e444911a9a38f7e03b47a31dd8b226aea37e91f449311da6b10ddc00e02683a20dd9d3a79a9e6e7998e022cb989e54b8eb23ef9e724378b721d88772a1a9e5d018def20189d790ddc00e0268daa1e8411f2e0832a19997b5026c00e68d812a0478db202684923dc9aa20dd9e6279a9af679b8d022fba96e710847e45d8a662a6982d29ec7621dba93a7b044930e88a7a7989d3a79a9e6e340849129ec09e1e782ba7bc9ed675e805654b8fba41b8f7e97480e67b18762a4e42bb30b84260ae48771fd9e5d0ddc00e1e7811e0dd470f1e7837736c9481047c00e68d812a026811e74e9afa79a9af679b80562cb8bee33f88761c39c42)) (q (ReplayFast.packedGroup 6 0x68d8c1682588f2334a40219685b204383769154e936d09b321fd9b2938eccf2385cad68194e032a48ff137ad47a37a4dff98aa16137acc760034dc78769f75307d3864f093be3c58c1d341c3de8fd4cef3758525339c67e6b14cc3996a05931dc6c6319e93e55f4bbf94485f22ef9a8e6d09b3a6969ab22cb9785307d3864dd4bc31209a352d2e14a196927523bccca24f8cbe32ca12e37647fb065868e49d441b1069c3a1059c29162dee27419e21106c41a89142c33058b9a9d941bb2c0a2ae85a40632f0800e01881ba1fea0b679a9e6e23b8b4a79985aa8129e5e1ba8c1e894865e2848a3a3a685260a0977e792808679c82c237083a23ac8589307ccfe2df4b8f01ca5292d2de6e33f8b4a39b8e7e99d9e727f8a04a72e8eb2a679a1923bde6e33f99c28948a123a68c1e23b977e6708e2a79c8e823ac89e668896be0aa99cd23bca320b18b4a6878e9e7fe8b8e79788ee240888123bc8ee79899da1fd99fd312d7b65fa8f2e5fd4c1f4df93ca3cb93b51fecc1e018479f1fe879d307e48236a4bfb2dea9b106ec1ba2f0c0622e9c07e2e0c1567f440bf06380be8174b7f57b95ea3c495dd2dcd57a57b8f1657a4b2b1c19ec1290c1f285149c792f98ad25fe1aa03f41335fd81325fa449304d8491230d99666347fb6818f2e3c89a0d1e7d9a666a8f12667474f2728a6e8f047137789dce2499c9d06ec71206e80620038daa1e7807e9bb874e16c80fe993a4d202894e11f5e29e86e810d1d3c74e8a799c238a89e68e78e811d3c0fe993a4d2028a85e5da471306ea83e01844db041810e279a9090c8c3220ba83627ba43230ba8eb20d89ee106ec4da018800e06e83221c39bde0d39b9d1c3c3620d29dd502fc0be063459f25d8e81138dfeea2944db018807e9bb800e1e78906028a62a0c88daa136957a53895ea19c95ee3c484df82595dd136d5ea9a58f16577984657b432392080610c4dc5a7139c127189c4a3ac8dfd0badbe23ac9be90add88261f41bb1e7a48229041333c497f9047cb9239f911d028e332107841a71740630039a3601880a274e813204781ba76da3ea79982b67988db279a9e6e33f9af66be812a0558bce3dc847e0ba42b76bd9afa0c541bb04c811e0c8800d047c0a206e9e6236c800e04c811e0e8806a79a9e6e33f8bee74e8b2e0ad9af66be80620c49db68fa8b7a799a3fea2ea2a27978b8a1ba80661fd8ec2314912244a8ace7f79f321c28dea1d8a0be79c4313003813201a9a3604a81ba74480a26bd9afa0b380b603f81060129f56278a0c697281f6160a69106ec132028806206e9db68fa9e66a4680ae1c341bb02881326bd9afa15441330289bbe00380a268d9d3a018834276d835e18c9e65028c062003879e0289aa20c4813206ea3ea0cf9d7275d9a8e0c58db213795e904cc00e028831204c832368d80b601a812a0b380fe041a77e24f81c3831a25504cc0d60e8832268d40a30038f72055800e1e780620c481c275d80a273fa3ea75ca3fe75a84da1c38131136e3fe75a9d7602ba91a04ccdb204c9d6d028c00e0c481c275e9d762fb9a8e6a4879e68d84e275c8b6e1549d6e0289c1a10a885232a90da3fe86c613540a304a8476a4d84927e180a1070c00e1e7806268d835a0cf81c21679dd6776a3fe77384da1c3e91a1e980ba043a29e08b88f29838891167c00e68d80621e781c20d6806a02d84e236a9ee67158bbe6cf85527b388520419f72570455302d806a25f44e30039a362e4847292a41c30cf835a97081c27759dda8ff87a677384db36c813277443770dd9b860d89d710ddc35a0d59bdd0c4c062026800e68d83126e1836218c9d710c4c00e018809a68d835a0d586326f741c304a8476124a93603083322b980a319f839d026de060d5833e6e7406300380620269e6a79b9bbe33f80a20e8811e0708db27988312710a79221497d50c4c3a20479af66be837668d41c30e8811e01a9e6a79b9d3a2cb9af66be9a3604a882a205882e2f39e5e0198bc22e081c1047c06a0719a35028c09a00380626ef8f720c48db2798815679a9e6e33f9d3a0289e668ff9e5e1fd97c9028de6a79b8cfe2cb8b6e0479e5e02891127ee8b7279c8762a1a40a379a9e6e33f8b2e3eb90fa74280a20179f5e72e431300380620269bbe01a9e6a79b8cfe2fb9d3a136831271084e236a9e6615480b676d843aa1889c6212876223d45532cb99162fe9e5e1d88c1e0b944e31e382d679787d676d44db2cb87ea20a8c525639e5d0c4c0620269bbe02b806a79a9e6e74e8b2e6459e5e0b98fbe437831231287621e98b72799431302680620c49bbd0ddc12a0dd409b003809a1c341331fd95ad047c76a371409b003809a2df800e026882a1fa879e0189a3604a811e0e89aa204c9a8e75d9d6a2ca8bce138847270684122fb9cfe2de84da91d44e368d812a6a883a26a3837711f8bcd04cdaa20e8882e205882a1e79a3604a83c26d09be27b0806a0198b3a2f3813211c81c31549aa20e8812a06e9eae) (ReplayFast.packedGroup 6 0x168808e05381468948d9e1e78bca2f8a93a3a4887630483221fd9d6a7b19b2e78684325d683426f588c304381063978e7ea4243236cd8e5e39f8e6e0c8963e043487774482ca617a4fe0cc8e32082802a03387e221d87f67b19e1a713843675848776cda0c1168c6d6168474f1968189168c44e10ec3d613c408f2f8808d0b7c43a7779dae10d9c29023cd9ea4e808e00b82ca00782cea1b84ee13981064898c1239b85a1023cd9e744a5b2a4e8d9e744808e0c48e6e0b7443b10e977a10c9c5d0c4c4e613a8f721e787f21fd87f90b7cd9e744808e2f28bd61f0a93a0c4874e13b8f720b787f21fe87f6534843a10c83b675e443b78a843a70e47fb75a83b678647f378783b675b474f1e785a2043a5c289286ad168c3221fd9d6a7b19e1a6f5834210c97590c8ded67879bda75b9eda10c83423ac976d0c4cd9e744808e2f2831213b8f726c183320af4313a4e8a1e28a9d1213c879e0538146304a4fe0cc8e3208280ce83042df6c18a32284a38a048818a220899ea0342bf73f81430ed9dad023cc1a3f28ea62f5a7b1018e0b6005c08e0508672018800e00587fa79a9e663488b7d050c312018c08e0038062005814279a8cd63348cba1fe8dba8119e7201f9e662c5893e33d9af66be83221d889de2388e829bb899a3898e328439dfe2d882be2fc9e5e1ee86ea1549db62dd8bb244391122b3906637082de7929f1e72e43232e988f1023c00e0059e6a02383221d387fa7998d22168474f023800e01880162ef81410c8c08e0c4c00e018801605099c238a87fa79a807e8e189de2e98312240a7150c4dffa2409e5e21d9e61023c00e018801605087fa0c4874e1fe80160038062050807e2e08dba1fc808e235832233c47f33419e6a7998b1636e8cf61fc85aa16ca4c60439db637a88ed1d3c7fa0038062005874e050831301f83122e9a3f11d3c14201f8dba79a874e29c81562308f711d3c07e1d3808e2358e391d3c79e812874e79782c2811988e79c87063ac8a5366599ed23bdc4276d913237647fb0058062003a482050da361209d3a68d9e6a23b81421fe865e1a08a527998d2234c4a538fd81560e88b869319db62ed8d2e7988902294878e1d887a67109e5e6ef80a60d0a84d2edcc4a61e830a54d487755e87f664f47fb0509a3679a9fbe2e18b9a7999db6348a3ea04c414368da3f6055814e23b9e6a050865a1fe9e6616a85b29319db68faa4551fec65e21d85aa9319db65f397c63c495b5050da368fd815623b9d3a6bd9afa2ed8cca1a387fa0508d4a17c9c4279282768fb9cba150a5ad2edccf668da3f6055814e0e89e6a74e8b2e1e788767998dba9449db68fa8b762ed91123eb9f1a0b99aba0179e5e6ef9cba1e48de521dcbd635a8be2798872e21d4e170d09bbd37fddb637ac3526ef4ddb02998d5352da3617a88ed335c2c60b39a3523bda363059a0906ec1ba0cf834e75c41bb73f835a7754017018800e06e801629ca1b205581520528f7235288ee2df84be4e548ef1a28cd60e688ed352c156054a3f623bdfd268d401723ba65e00549f752089f655e4c1377487f67734017003806206e88ee0058d4a33688fa19c8c1234c4d4b68d8dda3528c121684d4b01f8e2aa19a505168c5b219d8d49005c00e01881ba23b84823058e2a376865e68292760e785a200585b298aa8ce0bfa04a8198e8288f8ad225d9f65376ca826958d323cc84b251a4d4b577944a0a8940d105de1e1059dd134cd5de9a595792f0dea275b85427374b4b5608f0e55f48ef06e800e2d288ee82d8b7d2d2c00e01881ba9208bc22d24c1334c8d467b44b4b2d28bbf9fc9fa52d2ccea68d9fbe2e188ee2df8a668a7a0969b4810e0dd8d4923bcd3234f9ee106ec06200381ba23b8cce05581523dca3f67f49b6523bcba629c81560548f722f088c38fd9b660c09f5a2b48ad67d18cf11c4d4ea5398f12537431398a9ad5023c9de37f808e0c4458b50594123c494090c4c9dea1c807237f42c3230870691741bb018800e06e8cce32c82c2825865e682858a920a3f10b0c06206e800e0b08dba9208bd632c8cce68da4020b3812a3a88e6e23b42c30c482c2162e0466b5431335a8cca24f8cb23338a8e33d9a3690082ce04aa3f6050868e1a0825605381968ef82c22ef85b609da5ca9cc42c335a947a8fc41bb018800e37a81ba01f82c20bf8db90b0c00e0188dea06ea7a601f86ba33d8d6a0b085aa23589de37f832233c84128118e822618992266a84a7f485520e885b2812a64e03f86564ada1aa850831248f84d61c48ffa90d9fee162432301f8e150b0e0960b08cd223c42c38258d6a1fc81ba341807e16ca62a944810e1068ab2915832253941bb8259a360b09e0206e847a16c810e2d241bb0b08dba2f5a2b268d8c1604a82ce900865a06ea10e1f08e6e3764b4b02693950b0da361209a363b088d60b0812a30489de1d88d6a3058cf6900a3f633c8b4a0e88ad22baa162383892229ba2822ef9f5e6a4a4ae4cb9b2d3b0cd6a)))) (q (q (q (ReplayFast.packedGroup 6 0xc445a39b093e5145dba270644572309be50dec0c28e243130cc82be0c48a1e1dc9be10c4e3b62d89b850bbdef275d82ee6f8408f1fe9ec1018c5160038062023831213a84ee6c1a48e13b8f7235e82ae1fc8d6e0de9b060c7806a16c80fd0c4c00e0188312023442f7158346706437b2a6947d0cccabe7b8431394483120cc88ee35b831e38a9ad63a089e6043433335e83127508cca3338d6e33d837aa2588ee2a382ae38a845675b842e0cc445713c814601a874e168a24a279a90a04187621e7a94a115a8911e7d4de2a69ece774a1e6714474f6ac83466ce45a303f9ac600b8dc50decd6e0c788ed0c4e5121e282ae35b8d7a33d83120ad831e01a84f20e885a20dea68699395da16b885e1d3879e75b9cfe0c28a9a654992d1e7c346778855a727474f7229ee90dee94a10b8b220d19dae7769c2a778811a3ac9f3a448912a7fb91620dea49a16e9dca15f86a5168c78a0c7806a168a6869938b16092874d1e2c78a5ef8f2e3c597f1168c2b61e7a94a10b85a24e584570d18e7239484566ad9dda6ac8c122698782a1a431335b846e1399b060c485a201a80fe913815a892822e00da8866159c7d168c31e4e5431311b82ae1398f7220da86e104879e35b8d7a33d85a28ab8e069918311168c4121e78cf62d68e0a0c4c3121688b2a2944b836e19be22d8c3b66ed4b17970932aa25442f7469cfe10b9c191fcc7f27b4499f7b99e2210d9c551d3e0de99145a3623a45d023c08e145e00a018437f27985b50d4c99e4e5431f0d4968d0bac89223c42c30ca832e009a525045d35e677408f00380620238da633d85a20ba84121398f726c182c23b686961a2846620d845a7db82be1d380a601a9916056810600d81161d88a521fe8abe2c586ea2dda1e675e9d1a2fb8ca644f913a3d891023f6831e36f837e1458532755474f20d82be02983521d39ee26799d750afc2be77642c302384e66c18f7213a841233d879e119883611682c201a815a04180fe045876216ba24a1aa85ba29482be3118c32310878a2af8b762ec83464439d1a7fb837d2afdd720ed9e21294dee275da1e677642c31e78a520b08a6e272a39a78f9ac61a485b50b0e2620b04a531d88a1e0af8c461e283532e083460d49b85287def27b89d767899be27768b229d142eb01886d60ba487716ca45520dc4ce71642eb01882ea13c474f0b784ce0af874e0298abe2c58bfa7b9474f0b784ce0af80a66359ee66f7a9b678842c31e7874e7b89be27b087720b099962948f1667c474f1fe8c462d844cf70683b670e42eb168800e018808e3698cf60e884ee0ba9ef27b89d767898b6e0c89be220d9c5a21d843677683465d643232c8835e9489ab90bac14e01884ee0e885a2003808e3698cf60c888760b7975a0ad8eda8948e2a0ba84ce277878611598b1133c8f204180ba6bb42eb0b79b7a2e08bee1338b16329913e44e911643e8fda2ec874e1d882ea8748a1e1dc88c36ed9ba26da4877051814e13b873268b8bb64d788c223c887616386a12edcbb616b8bbf89286b12edc2ca68b8dc66b1499f16280da235d996564487727782ca2a4a1da1638b9e0cb832a1ee8ad238b8cc11e2d7ee5ff8f225ee472b6ed9be610d9b690c8c14605384ee0e8808e3698cf620d83223b68a8e5b48e2a1e29a6621d872a23589de044472b23c884a21c8ace1ca88ee6de8b822878bee1338b16328913e4458bb21dc9bb610c9b9d23bd47e5218f2e51a4877479975a6de8b822fb84ce2c58ca644f913a44590fa2ec874e314876223c887621c8a1e2b398861c18f2e61c43230238da620d814605384ee0e88cf623b9a660c8876223589de8e281960318a921ee93966de84ce26786a62e08b162ec911243e874e0ba9f5e9918a6e9bd4b8375c9bde0d09dd50baceb20ba9d7e0d79ee9267c9de16b8e329c089a50c8da66307879e23c8a8a21c88764e58a1e26786b205f85b62799b9a08ea0c60c899964e3499f1e78e322b3899e2d8c3222944acf2449a79287debe6f58352773499f2678c663c595e5267cf2e31942b70ada4b253948ef163a4c1230c2ca5b48a8e230a6ae390820a6bb897644248c32e7832e38fa9e921de23223c872a5948ae229b9ac6989824a074828120de5c2235a8951e2e4c21a693311d3cbee31388362cb9d71168c5a20184463224901623c43230b08706623408f0239ef275d83221b59e262fd8d9e7b49b466d08cf61d384121399b061169dda1199c5a214a8826f8806a041878a118474f13c8d9e7b49b466d083a2053874e77684325d68be20d088c26f8474f6918b9292a9c5a6f8809610ec8529b343230239d763679ed27bc8cf604a83d69929b0601a80826f89ec21db832213a905e093a50e7768bea1d38342a5b9c590c8dbe275d843a1129dda0d08be251b408f36785a202384ee13a8f720c887f10ccca9a53743236c18f722f8a93a1fe87f62f283320af832282b82de53443231998a9a5f1408f168808e0c8a25236783122f8a9390c8c4f2) (ReplayFast.packedGroup 6 0x2ff8b3e2e1a0ba3379f5231b47ab00587ae20480aa1ea81320c785b2a3383fe01a815a20f883211b481302a99c11ebc0aa005806e2ff8b3e3e38b8682e8cde9ea8c6d101c1ba1c3810b01ca06502ac01602a840601b80163558d6206e939502ac01620492f2005806e2ff8d623558d5e02a881206e810a20f85b211bc10e86889de02e87ad042cc7e2d38b522b6806a46185b216a8886042802a765852a11b48875e2978e3c49781204c06e0058d56358870e4e540ab005a39202a474b0a69ac510bc24a8ca424f1be86fe22140ab01b80163558d6206e878901bc06e00580aa38a9dc2701406f00580aa01b824e824406f1d2842e02a80160f6824e1d28c0a271a6828248c7246785b204c831ea33806e2048a728a049c7670824f00580aa8fe824d25fc0268b7424f1d2824e10bc1ba10b424f02a80160f68c0a28684ea093474b02a80168fe874923bcf0e644474b005874a83a80a91d2d9c200580aa1e283ee0058d8692b8c0a2cf8c7e2f28ac61d248c304aa13110bc0aa005a0ea1e242df10b8f1a0b7487701c8b560b18302913a9268e148372f881051c3c8361c39db51eac3f67ff470f20d870d1d3e392005470f1c39b9d167c8823c087528ad40ab005a39202a443353294de3cb94e510bd5f23c982dd0becabe27142ef1678ba10adcf1657840ab0ad80aa4e5867621d419f1d3976902ac0aa026806a06ea4ae0be8a1e6ac833e6a3406f01b897d02ac0aa00583fe06742df57995de3c395e1070c14a07040ab0b781ba02680aa0ad42df1b582b70ad87da0b782b610c8122005a4ae02681ba2cf806a10ba91a744a5c299387aa0bb99c29d4804a07d8b8a9af4433106849a61d442f02ba4d210698750bec1ba026a4ae6bd8a1d0adc2de0be82b65d6842e51a8bb2a6942b700582de06e8d827448b3e0be82b610b84ae3199212326442f76d9dfe10c9e6d0adc2b62f288c232642fb23b82de00581ba36082fa798a5f277441bb06e9db68fa9e650bec2de026849a9708896834409b0be809a76d42df00582de0ff84f10b7c4660b78b6261d975a0058d923618b82a3c8bd2214842e70a4bd30058d86364a8f20ad8a9a624a6322224b632d88bd12f7cf2a5784bd300583fe1414bb755d8f2655f4b630b780163618b6270a9c3a7179c1a7158b7a2fd8b220d18bb63b687892edccf65f74b632d888ed2eccf2e5214b630058d86364831e01aa8f22e088521398a9a4908b6256f4b837779ee60d19d792d8c7e28b28036056443b79b9dfe710843a79840a3028a1010ddc37674e9bbe0d79e652d0c7a601ca5f52cadbda6da9bb66f784566f9984a92d4b172ac94212afd4de3c694e9294c05693b952d289c0b26e3441b106913102acbe202a48a751f946e4e588a63329475287ce5e39fa2a286184d920dd6920d3834a6f742fb0268e1674e413320d81310bbc2ee0be47db1f68c49286c44e13c47bf27787be82ca539230cb062bf93164c18f2e4c3484723fa6222404837a559f425fc47fb994993264b47db1f68f2a3cc97ed1f6d7b23c997b9121c65e19a9135069cdce7e58281018d91a64240170698156005806206741a7069807e121801511bc1e271f41a711b81a51ecc5b28b141a70698062005879f11685011d3d7663c9976d069c1a611bc6d6005444b7ec947d069c06200581a6140435338090450bbc2ee3ca8f324ee42ef4dc8f264e041a70698062005890223e87460bb800d0c4c22a394a1990bbd9c2336a2521199aed069c00e01881a634c82ee7b48d227b342ef34b8d3a7b841a7005844e069846a018800e6709d120bb8bde2f4a6be0bed3c64ec8f2e4de42ef0bb9ed633f9ed10bbcd1634b9ef1069c06200382ee0e881a667082fa3369ce27b49ecea3c8d2231242fb018800e0be8015069c2ee0e880620038016a4e99c29bf82fa11ba0563368ada2d09ce27b69d6e7749ed27879eba7148066734855a1519cde0699ea10beceda104a25228c84662229ce27749ed67b49e1e7148cfe2de8bf61ec9ba10bbc0621418015023c0c23dd406300586d60188156005808e11a84f10afc0c68e2408f018808e2388be236940e32a49ac5023c062055801613c845a038806205581520238106970a24a7f4806229c85ae279802a08b828228b8a22095a90a1488e5271fa885023c062055801613c808e369882a0038f720548cf67f4801611384660c440e3018815600584f21168062043815602381520389fd20c740e3018815600584f200387721e2408f018801636781560548a7213c835202382ca2e4844a2f599ca038884628685ae047408f01883520be815202380e3a388e6e962408f018815600584f21d38d9e8d98466086815600584f2104800e3dc87ea11382be1fc808e20d80e20bb4353018815600584f20be874e00383521dcc69e6b142fb0188152041810e00b81fe02e82fa01880163679fce29c88462898a1a1f68bd6279a2210eddd7a0ed9e291d3c0168d9800e01881563dc844e2e0431302382de)) (q (ReplayFast.packedGroup 6 0x1a4829a2a988722b389a6898923e53e94fe52f87063249b591c3c5c646891828d294fd146d4f214694ee1a4982a54085738a3904e1b2451b17191a2460a34a05594fd0c8c6ba15c83f616b89d6a59a1c222584d61938f0a181851a0c8923e47694290c8ca663c2832296094061c3961e1ccd23e54895261cacdf61c4cc3640443231c3961e54a92ae468832248f470f48f91da546451b146940653c94ee53f85c681c9ded146c5be055851916fd50260485be82094fd16fd4fa53b923e1cf890a26ba27515cc4d61ae864e13e83a20fd89d62998f0a1819aea22585be212a5825018572144943a77b919641686ca1319419144ce8a0a7824246d91be4fe93fe77b917e464819a40ba0e641f85ca173a1d63b98512259894e2578e1a322828e6e8a6ce3f780964408baa1de45bf181859a50f98120559439166c29e500981205593fd15cd3f20a7942d146d6fa60496f5145d18272944fb509829e4fa44d70fd86ba3d18eda3c284d616b9536a5984fa21ea24a21781d60738e761a9848a05e816e11991da5f8a24244144fb54391da65d961e5cf44d70fd8f463c28416121d50e5568a666ba889609289d63a28a86503a57a60f923e54d891238c82121a489a60a694e21ce887205785be57043db29583d9118c8720af44173d183e310583e258144170a7940d0fdc3f6105827221e44170fd8f463c295ea1058433a4395f1105c5ae181841619194b6106c4c287088961b2904e414a0e654e8e1e8368eea4e989fa32195c695f88d256c959a963880248f441716b84165c7970e4a196c9105d55e544a8d654e43f73d180aa0fd95ea3ce86060ffc67e57c953aa2b868653943f702a94120fd8f3a3d18f0a57c811f557811e46c905a0ff411f83ca17a04743ff18186ca9d0869254e983e54443f73d195e90f8c29e51243db3a290b50c8d1827e4431b29f8e1e88085c50bed23e54595623a3a6a5067c272297411f54e869253940ab513829e504406f22e9569003c00e005c06e2418015028c01a01ea485005c06e005811e1cc401701b801602880aa0c6811e067935e450a2523a68d8633d9a2e0b286d613c84320e883f6317872a106899e2da83210b0cad2145419f3618d924e5871206784f20e883da0fd8b2a267835e106419f36184ee067872a267835e8e48419067c58e0b040ab028811e00583fe13e40a30c69a2e047806e0b2801602a819e32687aa94d80a2516419f68b82ca4e587120288c0a0f89a420dd8b922cfa4a293fa4962b1980200980ca442839e39a851902ac31a68b811e01b801610180aa121a25202885721ea819d02ac0aa0be431b047806e93180160c68d6216a879d0c6c06e047a4c610585ae16a831a10ec69a6b14417047806e93185aa101431b0058d5e3558bfe04787be2358c766efa9ba799411f01b845a04741f71668319047c11e01b801607d80b61189a2e135870e21d843a1e2874e86880b616b89e60cd8ad2858a7fe105474f6cf9afa0d69a911c3c06e07d84d610e99c1135c46202d8a8e5b48696105a1a1118c0b693785ae868443b01b87b207dc11e01b82ca005874e1358db61c3a39220c83761e28a8e1a5a7d238a843a2e78a323009aee2b4846231f88f281d8082051a0ca67881f616d470f19c811e005a3921c3474f047806e0058b9a1358cce1d3878a1eae3920dd474f01b801616a8336004a06a1c3c3764e544d7005811e8e483763ec443b68ba7d29af8a322d4809a118411f10e806e04780b60b7c06a20d411f10e8be201b82ca0058d5668b8c9a0478d82361878a2358c660b78f7212ea4ea20fa9390b7c01610e8d86360806e0b28d5668b8c9a0478be231a858e235a4d6004a29a31da4e9047c6ba005843a3559a2e3608d8633d806e2e484120b28c9a16aa4d6933801200980924e5a3920b79a42056a492246811d115cb46577443b005806e2e48b3e0b284561239a2e10e4457005806e2e48b3e0b285aa9358032115a6be042445793580322e48b3e2f989de0b28bfe4cda472843a8c910ee6be67043ef20c89010b7c3a20fb843a1358ffa7fb84560d582dd15cc2ca2e48b3e6878be5145cae631f441b75e9c1a10d9d19105c0b6279a9050f8cc0a0f88b56a0942df75e851674641bb59a96663c4965d02ae536028409b25d899a905406f02a806e0268cca3338416a2580163578d568e280c615c87b60658d621d381ba94d86765d688a60b7441701b80160268d56358874e06e80aa333a5361069459026c09a101cd322eda6962f742df1059e61026c6d602a8a8e01b80160b784061d3883e16c809a868806a11b802e4cd8a1d026c09a3ec44070b7806e005a99a3ad87ae06e94810b7c0aa005883293c801506ac1aa148410b0b78b7d02ac0162048b56042801601b80aa1ea8406221870e04c481310187aa02a806e0058812221c4963e3440702a840604c47af1eb8d4634e9e651ebde6234f9ecd101c0162218b561eb87aa10148871eb87aa02a881306e81311ebc0aa005806e) (ReplayFast.packedGroup 6 0x299a1762768a86047864e0558322121c18663043233b6a24a2a981fa23d80fa1e195ea97984160c886a6625850238c9b0a269441707e891e0fdce5a2694323496a259047e24a299819e1a1a89696080bb09c98c502aca663d38f0a18180ba0478f4627583e22aa889602a832219384fa0e893da4fc859a212940696085110c8c0ba0478f4602a83e22758a660678f0a2a186060a7942e13ea9da60f89126fc851638c9baa16f8101047c0ba299819e18180122749152820a5822aa87921e1811e0c883f64ff981250043f729989d22aa87861e4a58282091522a196625a88a5a0ff96b26e48dde392a0ce0fda0c90ffd1da54d82121a4a8967dd43233c28a86121879e0c891a246084d653fa9da60f89126e4874e392a19d047c19e004915202e8f0a504811e57a40bb19180baa2384160ff8f4602e8646299819e3c286061c383e20a79aea14684c22258e321cc80b2500a58243d470f10583fe3d180ba1918a660678f0a18183e21468e3202c90f616fe082960943a604943d105c0ba191a88e3d18a666ba88960ff80ba3c284160f884fa0a784c21cc94020f688d21c344170ff80ba3c2860613ea9da4f643ff02a80bb191819e18180121d891521af80ba19f8f0a10585be54340bb0678012454860657a8eda0ff40b302c80ba7df4013004803243d401343d897e004802e02b8dc5256c5c6129a17d21ed8ce21e9999235c24203c48a7587992921eced264947afa75908248f419f3ce8f4682587ae06795791ebe0961eb8e660678f0a09c863621e848b18184891ebe096399819e3c2860609c86361eb864622988351ebe096399827218d819e3c286061eb88a716b84891ebc19e825949e1eb8e6609c86363c28606218488767598e666f99aa1c49999218d58255f951e48fa13629587bd20dd432560957e550951e58794f5122d582122957d204d83e53d47bf81ca7bd1ebcc3a55f448b3a294f648fa6a64fd43f708495350c8ce8a48da0da835952a1a494d5067c19e0c88f3a545419f1ef87ae0c88a660fd86ba3d18f0a1818f3a06785aea59887a89281d60738e7685d975212299ba1a9a4c21b2864641480864609106515a7ca5f9448b896848a0b191064bd419f204815620486463ce83220fd8f0a181819e0be9415067c8121918a660fd8f3a6ba88961eb83223c28606067a5823999d961c095b62968c3657295621f2a34a86587fd204c6ba29987be0fd8f3a6ba889627587ae0c88f0a1938836501881248f94ba37da72a464918e42f9156884a2ba5aa8c961a19655204cf0a0fd83221eb8f3a20d86062048a666ba8dde20a9d9520dc60620d95b621887621af887748fa7ca46490be8849415218d23e37d88628649ac9218cdf6884a13a5a648372999aea2258606067876296086be30e95b629688366b29192423a1725724837377827218d47bf1ef86ba0fda96616ba90e1eb83223c2860620d86461aa483748f8df6204d4ba1309505200e21248f47bf3ce83221edd4161ecc29e51442f70bd9b721509bcd1ebc3223d18f3a57b47ab1a395ed1dec67e0f843db29988ca6ba43230c886460fd8f463c286060f6867e105950e52485bf1308fb653b44172999aea225867e2758f0a10585be525a8ae1a1948d16fc67e3a284c230e8fb616f952a1d38c8e820a51a548914a1de914d16fc67e5019526729917e8398686a1f441719f95363ed94b2129868653843db0c886460fd89d63a28a663c286060f685ae13e8416a239aea1308c3a22585be1ea943e6048c8e50ea51a820914a453877a50d47ab2759406960943a50d9ca646391563548bae506477b42491821cf89ea9c745bf30e84c20a785be5008733323a27e452a51916fd4064ff9ca615ce18246544d730d9ca50f6c32219183f63d18f0a18183da1358572a5985be3ed84c23db45bf870889616f88d223287311c4cdf640445bf3a2949654a923e32388629f245731818f460fd86461358f0a146e88e1308fb6145d3ee0a79429135d53647683e2a5995d10f6c32219183f63d189d629986060f6950e6baa582501889660184faa5994fa53b94fe48f85c61c1a5090f6cf0a54384faa5985be50943230fd86060c884d63b68a662a1824a48286ba3c2887a892885e16ba96606d81d60738e761a9817a05b8466122a2420f6804a44192e1135cf461ae8a660fd83226ba889609284d619389d63c28a86181851a15ca582501851638c82120a688722b3870f3a2923e95e8df64fe87124ff45175018606145870e171983e46887aa4ff470f299a5820678731145d51a55285c630d851646845732999aea225824a1c382121a4829a057877a05585711ead18277b457315c95a2535a54e77b4573604857212d94d11dece8a1de879f5539812552477b820954e551931e531470f1c3877a1718e1e60f80f246990227cb895a500477b055874f54a9812549470f3a2951a4fc954e26f9812551a082552451b2999aea09289d63c28a86146a58250194f21c394ee38c8212))) (q (q (ReplayFast.packedGroup 5 0x48f8706404a22a37d91a2221a13662d42fb15c99aa6348ed216b992909ad7265bc97225ca87125cc420b02a8f4e191949e02c8f46a728c7a004a1c2299819e2a188f603ea912141851902ccf3a02c8012106a1c102ccf4e9c386063c28f4e02a8f4602c801287088de232820a191949e16b957e30e8861082d9ce674999266d99ae26b890a1cfa27605dc5ae54d40133d3801202a93f502ccf4e9c38f4e02a819e00480b20be943102cc32257f40133ce801209a83fe08680aa2998f4e0678f0a18189d612289126fc820a484921a55a94f65608a5a30d8ed242084d6547956e45f8e3283980b295a810205d94c9082cf4602a8f4e55e401309a8f460ff821a02a8a663d3819e3c2860655e956a53d9432004a58255b87ae3ce958105de19a05d820915cca5648f426b08680aa2998f4e0678f0a2a183223ce89d615c89126fc919e820810200b803202c8e4a38c863609a9a1620d45733ce848b08680aa3d38f0a122417705d9f490ffc0aa3d3957d0c8e08200440ab3ce80a9047ca867f140ab0ff80aa04784c6522411f0ff811e02a8f0a181832255895b657c857277b4487892848623d4513a25a2490ffcf4602a95ed0c8c156166811f3d180aa3d3819e19183220478c7a57b95f252ea9a230e94ba141a3ae52282da751411f3d18646047a1c202a819e0358f0a0f6a08210695ee57c94ba572959e48fa9a230e89ae41e8bae522432302a95150bec686892819e0f6a895047c0aa1ed811e02a8a6606786060049aea1e483225058f0a0be8e666e4432329980aa3d1811e06780121d886461af87aa6ba87922758f0a545887609ca559047d5f202ac0aa0478f4e3b687ee06780aa0c886462769406299a58201a9c9205643230c880aa3d38eda04787ed0c8cf4602a819e87083fe23d86464518f4e14187621af8c7a1e49b9a03e8a663c28a8618185ae0c8851230e851b6c085da87e43ff0ff8519166cf4e193451b3d3a70d0ffc0aa870841a0ff86463d18f6e16b851230e84c219182568708a663d38a862058c821768a3e1419b01144d50e4a69535106c82a6e643ff19180aa3d18f0a18194b616b832310695e9047c0aa3b68a663d3819e181a24a85d8f460c8811e19381561218eda217a1c28928aa607e89da3c28a8623d80fa1e987869698416630824a3b68a662a1869205b84668968ae22bf8b0631b87e63ab8a3e0ff9b5e30d9b623ed93510ffc3fe4e8411f04780a90c8c0aa3d38eda3d1a1c2892819e) (ReplayFast.packedGroup 3 0x67c70626b8df68c1892902ecdde81e40b32dc8f1e3ca95f102acf1e60f40133ce8012a598012870889602c80aa3d38f0a18180ba3d1819e12185ae0c8826a08285720ff82fa30d84d648f887a45fa0e6404a13637d98b50ffd6f25c8972a1ca972d082d96663899362359731067c0ba004a1c227680aa2998f4e0678f0a2a180fa960878608285ae20d432367599be639993a5cd996a15ca91d0bed962637961e54d426b66999aa63497262299955082c93e8928416144921289640bb004a1c202c80aa3d38f0a3d1820a234957e191949ea72889602e826a0be857216b887a)) (ReplayFast.packedGroup 0 0x67ca5a06740b32dc80b22d24013004a0b5))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,1705716888382521411653671),(3,34418554940),(4,115389),(5,17622300164668),(24,8953353283625012),(27,7190821237727808),(35,14179611004559),(38,34421983943),(40,4404040798091414069),(42,2291808919449528857),(44,34154315905),(46,4418004655874802236),(47,2272956331818531495562),(55,1024624368480483019780),(56,30123327640),(58,969752651428557492742),(59,10351839843208710),(60,2310315555570870810),(66,34154332289),(69,4620674626693453995),(71,2273010269116684660386),(76,17487018132008),(78,4511425703014118543),(80,1737062238779564379173),(89,3591766269508623),(93,32252420150),(103,1182883853226136074293),(105,16865849075348),(106,25012299415),(107,2310084218940549592243),(110,8952244108290072),(112,3699790403674115204),(125,7825802248416935),(140,4421704454950695573),(147,54625934),(171,62743211),(173,15410510217281),(174,2021521471534288393),(175,27701107855),(176,31870261420),(181,31327604361),(183,32407622278),(184,2003297341852884489),(186,2199205137617264938126),(187,4620358173518319270),(189,7328538151643656),(196,4421141918120227465),(197,16041489572489),(198,1173623150363394993689),(199,4185966545633048617),(204,2180901767518229657645),(212,305071034699754559213655626884),(221,4185967232827815977),(222,27694550671),(223,56983734),(237,2198555244319261095981),(246,59088589),(248,16513920720961),(251,16524542845640),(253,9057668396846230),(257,32271073409),(267,34141727899),(268,30239161468),(270,17553581764248),(274,16522792706600),(277,8459670166495313),(280,28103761039),(283,15970887348361),(292,22995090575),(307,1737062170685143538190),(309,6849983777410947644),(310,8670639495910020),(311,32262905952),(312,7017952859361398823),(318,21246280244),(325,12528191046198),(340,15283964432009),(346,43321389),(348,55638621),(354,17484851773976),(359,1211282074947230722786466),(360,13767289101321),(396,61167271),(408,8459669897003089),(429,13769705029641),(456,4403973252630029006),(466,7894514196884622),(476,17553581760152),(478,8457124445216833),(479,2002134881976193540),(482,17484862259752),(483,61186757),(485,61164077),(488,1025688661241685363209),(492,17475986555417),(495,6904026972938090556),(499,3947878653644303),(501,67224201),(502,16522789585448),(503,32408182473),(504,4294759441364491396),(507,17480565734553),(508,2180469421953995798573),(510,8459668281688630),(512,23393109043737),(513,11688991352199753),(516,3463276849426886169),(521,271300924698901486188122151),(529,4331844944099613831),(543,32131618447),(550,2310319818868560431),(552,605636479794780565183002),(554,1182883749597433589273),(560,27425592969),(571,4583547402375708724),(598,1182883851849460112941),(616,34423820439),(637,16518489890865),(647,16041489535620),(649,8670640303837831),(656,2201912505165179423),(660,1965120303656866310),(666,1144938071127784680146074),(670,1116631217201213914511369),(672,16522789568561),(686,12885191690591278),(688,4529722125584520842),(690,2365514874241225405064),(691,16934843550870),(709,25949658142),(720,16039733447305),(739,22457692297),(745,105125),(751,8950049123414670),(752,1921854364693687203893),(755,4006599298135447178),(758,6893260624059194894),(790,24817003679781),(793,17484862259776),(825,15418981707416),(827,33737501875),(881,6836922118378628),(886,2021313870263504399),(895,1737170327032090877993),(896,1163698193149439382459524),(909,1211282291650044143168670),(913,8142461599575702),(948,1182883854808692582943),(949,16590439289540),(951,4257602202086955540),(952,605636407738285769908271),(1056,2079100287518652014157),(1063,6363594879814129756),(1075,17488499274923),(1082,2310318100881637935),(1166,34291180239),(1230,3753621669412905005),(1231,4602273197143450786),(1250,11548249968366105),(1258,2346560696264755838036),(1259,1182791668381598900250),(1296,4006951489757083307),(1334,2255782325351905339),(1415,2310320022336858655),(1420,548644595755258077800980),(1424,4406163342649887),(1425,13286226549784),(1428,28104034969),(1445,1182847227120903550517),(1453,1201698736519836862543415),(1477,4039737606025276953),(1524,8953350598482472),(1538,7755433906362533),(1540,2292234433139606076),(1542,27416660013),(1549,30115196574),(1565,8459668279591470),(1576,9024135444410579),(1578,4583551051088052263),(1582,34423820487),(1608,39919241),(1616,2217886527369828997274),(1617,16520107311697),(1618,32274487341),(1619,8948804628013613),(1648,17487018164353),(1661,1126334332071501910554),(1664,2171499380147937171098),(1668,2292231132048809513),(1673,26881102468),(1674,30928359063),(1675,62490254),(1707,8810758510844570),(1710,20080191621641),(1713,30115183768),(1714,6849877466760380988),(1715,2272956472969282793609),(1716,11267803901353513),(1717,34289607369),(1718,14864787777672),(1719,6849877879082478125),(1721,984165112332262958710294),(1722,59095248),(1753,8316454741559341),(1772,1737170467761924885000),(1776,32677943980),(1834,1737170468588169218580),(1853,1737170469839078444068),(1859,2364179410627099641865),(1860,62496963),(1865,4618312797868064813),(1871,2365584958408905254953),(1898,3392911073873251365),(1941,2253715536025596480021),(1942,2364396008106186006549),(1994,50674728),(2028,16520080302632),(2048,32265787944),(2055,17622424167556),(2057,2255782324950038069),(2068,9023722183040204),(2072,1182883606521600565295),(2083,4006810747964042377),(2111,6556135948094596),(2114,4620000817427274283),(2118,43323949),(2121,1182883749597434633742),(2127,2365440843636904319524),(2147,51726893),(2153,2365440843632050721829),(2171,16590036112008),(2185,2272956331818946997391),(2239,32805857981),(2240,1182883606522811145742),(2260,11760322838567438),(2263,1626309642524623655462),(2266,2365440840735095281189),(2299,7261198185168911),(2311,31455795371),(2336,119461),(2340,4367980190407951522),(2343,13449172703538735),(2349,12885122160547343),(2350,2310318100881632815),(2375,23393096471060),(2387,13414058934171183),(2423,7259958248484879),(2441,1912738515754624294532),(2471,1626308868605877178894),(2472,28361698446),(2473,2310249450925222425),(2496,55408792),(2507,30115967041),(2523,2356309553230627030169),(2526,4439367835580969607),(2531,8319548730202794),(2539,8811376986659482),(2598,595813447149213152348541572),(2603,4476189296061999),(2615,32400839364),(2618,8952241020533313),(2634,2217886738614036551834),(2641,8988608282337442),(2652,9023792653115568),(2657,2291988140648059918),(2658,2310319548550903855),(2665,15416541872689),(2666,21310432894505),(2671,5444331750446354958),(2672,13484349277884950),(2676,2364178847677147797012),(2677,2310320025827830297),(2679,32262677037)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x387941254489ba58d90264088f964698eeea578c86571858a56680da457a23648f81b68ee41bb01884d61928f4a82585b219d866607a81ba203978258897a25e6871e5fc480f5199462203948a3c4983e517480f2d2960d06ec4d6018864a3d28ab282585b219d866607a800e06e8b7255541bb2038b1620381ba2298f1227441bb2d2966a06e8b4a27493e9229cb4a545480f54695623c489d24fc44d77ca85b282584d62ca458b2f8a325135c0623d2a09616c85aa19281ea13585891c7d83e1868711162d42e4f6942650a861a14392fa1c49eb248f8a6e2b144d782585b216a84d616282a2579950a55588d254c458b1628b61135c5b282585aa19c84d6794950a8c595325378e8e5b644d73d2a09616c9e520a88b4a4fa4133076871e2b4406307a85aa16ca09601884d60558132203978a58a979e5e9983e19d97fd203d466229880d04cc67604c48a782588a654d979a5dd979226e9fb230d9695229e09651f8a4e26e9fb22a78676438a0e685e978e5f49695203e0965849622589960e5868a4e3c9861a30d867658b866e2299609135df2a018c062135a09619d8109018c06282595e201885aa54e81ea16a85b282584d60558062557880e544983e19d95f1203d66e59996a655c967a29286765b18e1e286a179018c4d6055a09619281ea20389ee266871219d8061266e09616c899a49f86765ad499b82585aa2669532825950a60f8676579499b82585b2965899a5a7a34a19d917e8bb96b927bc80e82581ea555480f05585aa07a880e54d951a26689ee2c5c61a53b49ef26e94da549499b16a85b24fb480f1358156825864a27b880e26687123c98b45266c99a19d95ee2afd83e543499b26e8a4e19d8abe54594fe38789992afc9ba60f861a53695b5203c9ee82585b2192880e1c48f261869661203c15616ca09655c89ee29385aa19d880e5b09662387a17a1438a1b8dd91a6254a111203c1ea1b686d62ac866e20349ef82585aa19281ea27b955a3c9866e1b686d62c549ef16c81ea4fc44d727ba09657889ee2af8a19018cb3e135861a01844d713599792cfcf0e3c99912186997d27bc9ee192a0961c481ea2cf955a2d1c61a5434b3f27b864a82587123c98b7216ca09607a9e5127be09616c864a07a89ee57a86da577940e79482a22d2970127bc9ee82585b22ca49ef82585b216a81ea2d48b6227b81ea19285aa16ca0961b68b622cf8a6e2b18b46794950a2dfc50e1869eb12cfc1ea0558b3d2dcc61a5424b634fb93da4fa93f258794152d4c6d61b6a09616a864a07a86720038b5227b8b172038b166198b4a6134b170a88b152d4c5b216a8b5220393ed2d4d6461869649203c4b20c2880d2d2c61a0034b470a89452509983e50b49ef27b95312cfcb3e2d195e65c59e512d1d23e79482a24be94252cfd5722cf9602597967658796b92cfde524faa02648f4b2b5048abe5784a5f3a38a5d2b4e56e7d54ac73f5a3421484a5f186a6a5290ce963878a41271c7127ac8fd673b48d33879641203ddc644da4c69309e127a684367114803441822e71f463f200863ea229d0d063e7ba06380be00a981507ae09607a432f0cba4fe99a8ad238b98a1200c63e6e5833e6eb463f6f2a88a75441eb1968656271863e29b865e19485b2502a45620395e254c95e653781ea2009171203d6ea5d197425c1973a5bf963640aa211200d01e2f18802542463f271863e19786521b686d6055814e16ca45651195e6537940a578a70229787125788ebe3ae8e8a07a950a54c810a56a8e1e45c830a407902640890862f18fa2469a2123bb88d248f8c8656f89ca2a2a66a640a0662b1842a0a389fe202880e225870236d8e6e7654ac77269cf9297c9d254c432b0cb832a2ba9165271c65619685aa29789c62afc2a25134a5f2718a1b16c9411271c9c627b865e16c89c62868f120a89451286e4560a894522749421271c5b2271a5fe57e49c716c865e91593da2718f124c649c7271931927bc2a250a49c74f989c64f649d358da2f684d49c707ca9c284d49bf9fb9bc526bc02a63f499f30d89ed266c8ba8dd49972bb8afa3389d111cac72a95c498f22ca40d25fd326545497733e9e81257ca92930a6a299a48df38ba1ad235c9126ab48d3387a975111c4a211148a71efa49d221c076645487b3c7a98911dc24e8e942e30d882e1023c476023437b117837921dc99668a4863004a0ed20dcbca9db47e718296311edce4e58e47af9fd98bd1eac626684413b26381391e7cf0e420474f76a9cf51c8c722a4b4733061893e896472b857a9bd005c01679d47133c28015110c8b2559423f0da8e961298c9283c91a246a90323fd934a110823e8a4470f29ca1cd1afe58a96d46372e68db516fc4661258dad166cc9e9b699f9146d4120aa957d144d4e606195c5135cf263c49981122c9aa66241173cd9dfa04544870908df1106cc3a952441729ca15680f43ff07ea06e4f5a6250c8c0126b142fb090a08909acf0e135420b4769535) (ReplayFast.packedGroup 6 0x105404729c804682580326e991cd011c93e2a2824a19d920900cc18a09386c224f89e650181562e28a720ce80222be8ade01182564d9830231c86fa00c828211a9b6611e86f500cc93e09381562be8ade06286c22a2804631c9fce23180220c0936627994060cea5522bb803219099c23d58baa1418336041863d1bec24e055818a1b086fe245893e2a2804629c825628f9366279940668b85da095833a0a084662be8ade31c80220c08b8a24f8a8a9549b6644986f716c822e2ea99c23d5863d1b0c93e2338cd274440470088032011824e055a0fe2e28afa2b78c7216c8302141864e6d9443f74d9d4e1529c790fdc79a4a99e120ee9e95093d1f21bd9b9a2c08ade383824d0fbc6c21c4424f24f8a8a00f802205680621bf89162bb824e004840209b827e0fe83ee28f9f0621d822a3bc83f618f91d50fdd21a4988f2e492424f2c0893e2a2a552011852a062824e744803e008815a01889e624586fa2bb8ade00c843e0fd822699d8336139947a2699f063968e5e84588021e2443f2c0893e2a2a552011852a00f802200ca24271f433b00880462c28732892424f00f8022056818a24f8cda0fb8cd22a2a5522c0804600c852a0ce824e89083f64a4893e2a286f6399a56639ba29e08aa23d0fbc6460fb43f7279893e2a286f624586fa089822e2698e5a3978ac90fbc93e2a2826e09f92090cec496062c03224f86fe1be803e0fb833a10f818a3be88910cec33a0fb86fa279893e2a2891610581fa0fd43ef0ce893e2a280222be89161be803e2bb8ade0fb841626589be338a77e9e181562f398c62e2830209c9b6526fc33a24f88ce7f3893e0ce93920fb84162798a8a95486f62c08ade8e49b9a6318e0e08b85b22e7499724f8a8a0ce83ee10589be265882e055824a13f865a48249bf24f88ce7448d627f3441724f89be233a1690fbc4160fb464b4798b320188bae12a9255105c33a24f86fa8af815616c84fd0fbc33a10fa16a24f803200f818a7d486fa8af89e68f883ee1bf88921be893e8af8a8a008891600f8aee2b781562f38b8a0c09b6609b841616ca8e50cecb0224f8a8a954804614a80321bd802200f8ade0569b9a0ce9f0689091f238380620899c7e191a8f90cec33a2e6864a26f4b9b1bd802200f9b9a056806224f8a8a954885e48f926e49891fe47692190cec03e008815a01889e624f8a8a95486f624580461be80322e68ed689081060ce8bd285a433b24f89e61bd803e008815a2e68ed68a780622bb80322a2a5520ce891601186fa89081062ec8bd307ea5622e74bb300c8022041893e1bf86fa00f818a2248d7a35a91062ead2de4ba82a64b04b9f8a78b02011852a07e885e08e827284593861c486c24dd4b9b8a786f66e680622c0893e2a2a552011852a008803e2b7803226f885e1a9a24219199c2383a1152e2cb9a2ec923e26a8b8a2eb949e52e8e2a2ea89e65248b9e1a3949a182869e07ea24a2a48f7252d864e8bc8e8e2e88a0a29c89a65b987468ce4bb32eb8b9e2e294ba2ea868e092864e8374baf2e294ba19d8b9f2ec941e2e682a616c949d2e0e56e2e04b8b2e68b8a0a88b9e5278f725079492199865a2eb94952e2d3e22e7949e16994962e7949e2e2923e8ec8bd207c8f72526a17a46990223879f2e5244bd32e2923e2e7949e63c941d2e7cb9a1ae82aa0a98bd22e794952f4d3e25078b8a48f8a6e19f864e2d14b9f52d85c646891824f88b9a2938b8a48fa58a377a01a2e74bab5278b9a0aa93e12e2cbaa5278b9a0aa93e22f4941e2ea949e2178b8a3e24bd32ea949e0a98b992eacbaa1698bd12eacbaa4f8472b26a8a461ca4bab2ea8bd2199941d2f4cb9a2f482a22f7865a5074bef3a58e1e2fb484f3e881f2090828e21390c92fbc1f2090a6d66b94bdf525949a3dca17a468918252d8f727e494912f4c5b24f84bb357d8b992eac2a22e6d4ae9c48b9a52d86265244b9b2eaa88e2e68bb252394ae29994b63dc9f7a52c8bb748d84b685f4bb32e686921a193e23dc94965248baf60f94992eacf6e52b4ba38d8a75a2174b9b2e694b92e7c85e5b34b9b99794ad2b1cac62df4b8b47694b52e1c24289b4b8305481c12dcc6263ed4b63293a5f9280df9e20a8a012c5c49e2c58b3d1e6d2a60ea83c679047831e0879a2694b53a3b8b5276883ba74c4b530ec83ca7904b4b0a991c52d1c1da8d841f703381f50e1c2ce0e1497725d9e7a7a18d027a2497725d8d263439e8d25dc97679f4b3f7028d1e34d9f112c5cd123509f0d2b4c3ba7054a1b7d69809198d94619849ef053a6b5266cf4a00348ef3a3a851237c5ae46e41bf37d81be88b48d3542961e555413304ca0dd229ce8e186923e06da7c5203df924fc472b30d909e8f4471f02ba0c6096439f680839d192c6fa1bf893e9fba689162c9de23744ef3248729135c8ee64241eb30d8e1e3b841bb46e91f6499983e48040db291923d018c64a01884ee1358676092866607a85b28258f4a2ac81ba52195e257c953a5578e96)) (q (ReplayFast.packedGroup 6 0x2a3868e1a6869e3bc950e007a24a07e835208e806aa25a7522e0435389281fa09282723f5827604e89a614089f6399853d082c20a1ae974e4f3a24a3d581ea07581ce1cc85ae2e6420b1ae8eda3d58352082a24a07a816e05e801e229420b54392d62ea820a5cf4bab004a58a6e681da04c8a02a1a420b16b820a5d24b9f3a286269f7435316b83523b686ba54d96ee3c2950e2e782563d5974a00491da837973d2e7d5365438e1e5c6970a8b4860a25843533b686ba0d48b9b217801e8928a923d5801207a81d607381220128e66396850227da7ea9ee853f6bd9af214f9b0d0d4c67e1ae8eda8928a92007885e3d5801207aa1c227681d60738122a568b0201280c6165850227d83526c29af6182986a327996d2e0e19a1364b730688b720ea83a66a34b736bd83b26a04b4b01e8266147a1f9168c43616845c393785c1138e0321384b3304a8bce6c14b0f1c49ef92c2c2769984b072c1a0f227c95a52c1e54e90940230088b8104cc02204c4387008838527bc02227b471f008871d060c0220604b03008a3c90ffc0220ff411f008811d167c02216743530088351070c0220704ac30088ac12bfc0223804afb0088dc52bbc022a264a6b0088a692b7c0229244acb008a10d1edc0221ed49bf008a1d926dc02263b499700898e9256c0224cf493f008a5b1096c022096493b008a89d249c0228474917008a421237c0228be48c7008a255229c0228314877008916d1f0c02284b47af0088e9d1eac0227d5478300887c11bfc0223aa46fb0088b0d012c02201246f742188051b0c6c276483b278d46c30f283ba74846470ea9b7d18fdd7e76783c675345c39358da9152caf62b6806231f45079e69575135c92648f447b6c483a66a944577699d862499c9506bd67e06b433b1b885b50c0de52185950a8c49425072da966a68a3d06ec45696881ba22b95a906ee5a256840471eb9bfd010ce2a38c86a5007c302007921100ed19a838401f00e8272007403b0728b4a07282aa46e803a1418b062b8802e3839ad6631403b49981ca0aa88de3b681ca4968a4e00786061bd84d647da0ce17191da37791a246c9182416a7be1b28c2612780462e286462d2923e06e802f07e8a9224489ce9629b9a08e98c63948781007c01e00b936e1bd84d6072803a4d885c100ec60a0b182ca0b4850e7ac9dca7558e767a983464bb402f007920207284d61bd803a00b81da229403b1bd84d60b182d20ce401f1bd84d6072825694c8a123a1801e0a982aa0a092da49c81b6189a7c683792cd007c1ca13586f694c8e8628482560a081b600b925a189a7c6007402f1be81c9007c68619f81ca13586f60078256837930a4d587aa4b8401f94c8e86284847a0958042007803a00b93d218982aa0a092ba06d81da9f193a9141c506072854a18f41570558b89152c54a141c6c248081ca0a9830207284d61b0925a21d86262a58afe0b382ca2bc86fe4b593121a385063d58ce2a50864619f8b8a25695351bfc1ca135925a21d86260aa86fe1a3847a4b1927219184b62e28c3a9788dde37da58a4b346ff49981ca0aa84d649688761898a4e2ed92c619f9302476a0ce37786fd21dc6c248081ca0a9868647146fb0aa91b91b0d25a1b084d607286f60aa86fa29386121a78e8e47788764aa84b61b29052415918243b9f923b39dee848929e377929624e928d21dd24e3a3861229384b61b290524609f923b38803377879b962923d1bfd27a96293091bec30207284d61bd86122938a960b182d23d586fa1438b7e4999d66833855a09c9cd51bec1ca0aa91ba16b91f51bdc54a1b0d1c60a981c9192c36a1839e2d18fc2a64b245c30aa92b1152c1ca21782aa4a045074f3868e4da44d70728f2e49641cb072924111ecea294c41cb997830248481ca490847a471829e47a81ca490926611e8012127830246ea29e16b8f0a1358506095a0de47d929a49645074d38b724db44d716e86a911ec47a010801e07aa01e13583027e78da247d869214044d711e80122998b460c0856616d447b010801e07aa01e0928a660049c3e870a24a3689751105cdde60841cb0729241103dd027859c95011c2ce0b182d2011433ba1e8e6671f41cb0b382c6004833629989d62bf8ae22aaa16e20c81c90cdc40e6d98b890c0c6ce47a80622eb8afe0b382c62b883361b59b6631c8f4a0b382c60188bae6d98ae22bf8c7e20c933a0c09d2618b8a9a4ee43371b580622eb8afe0b382c62b89b665758c710c0c0622eb82ce0b187121b59d25093d91a135990d051c1462e241eb29980128d8418b1918b89056e17a46890320188bae185850e170836a2ac40473b79d161529d2d00cc9b68f34023008803224f8c564924023011802248640330568032470415b0568a669f892560568a66275893e2a2818a092a286897920a5018aaa3c288961a191e6192926e49891fe07a922d062c0229809219056c02200ca72e486404700c92d100fc3ca7544023018802200f815a011865e1968656) (ReplayFast.packedGroup 6 0x25fd47a5428d2253d897e34894f634ba0965424d2f3488d2e53d4e073c890e9348c6ba34888832a58882a214e030748b01348d47a54248832178d224fa48078c290ba201459f0a0807a071409b48e8a323cd8ccaa518882026859d379cc9a86842ef38b82ed1cacf261ca4bb73c58bb52d8cf122d840a301f80a1373e4020cd4b073c38b05011c0461024bfb3758e012d1c2ca379483729b8b450b4c2d237386f908fcf1e08f48270d388251edc01e20d431339c8311165ce4a1ed420328b842e080823a01a8106165a9092e4c012051812a2fe8335034c0d20124ad732e8b822b59a8518dcb9218d4e0317f90cd26bc9ae6a09a9e0f19a8d26bc9ae0ef83ca6c049af6d083c26bd47e37dc89ae1f84df3237a66537acbf6046a74d379c1220308049371e55e9f34dc34fb9416476941136fd9c21a298750dfc37e3a0470748f95661c19569360d86259282aa6194d37250801234d42fb25086060be4547360941910fc43e36f9cb61519cc136fc542795455b74c9cb21569e4532dcdce32d432b1608329367dd52731855a7a74d87030a3a9360c16251a4d730189ac5178c5e28d14d6f269891e1cc4cef373a5551f0c01e33387c21a2869633b8f05354de5a7314d4b8bc9689103c40e7599eb61569cd5350c01235099c5351c942004806255d8d02555940a54c95e63c5983d350c942004995e5a1992e4be99b134fc7322be4443110957534ec8ba34e850522ed57622e957934ecd3a290a77e01b99a1290ca4255e4d3b577999e9df8a4122fd43622f944922bc01229081621b188ae50f4d375028d022979555290d57622b956d1b1c012511816255d46bf14695e1172c94200486060aa923e319a9d6560458f546836a530455f1638499058c16216b855d058c16200482a654c455f0a78286004a575058c2a605844231e693f1058c012058818a55584223c28a42058818a25085660a186ba0078012181850e0908d023a396423ca86c61728e1257790369d8900e4088e9a15b85261af8876157947e0d183fa793442300484225784b2f3338995108c94234d824214381620a186063a396424eb85ca388903640f902e40390223e8917e15ba82e02984221af9f261578eca017833e2cba37134dc012058818a5554a43058818a25080121818d3629082a65554d3700482a657941630a98161349d23a9f4a5dd058c0129b8828634086ba1af80126b18d36118860634995de1a281611afc6ba0049ac62508dde37d86bd058c01253789e63148a8e15982863cd923a56f819613c947e0cb81629a74d37340894200495e61718f1646c905a9b8a90134cc9ca8bf4d273ca9505343cc529f44d0300495e125aca568034943250801254249433408642250896a349942525acd020048286190a88507cce1e07c91a225a91a5341cf1a22ba27e4884d033438d060a18d0134bc5b28c44d0f16ca312341d4262508d2625fd426343867625f4943341a5a91d4c1de24488de2be80c62bf435327289423828e2a2448afe1d187520d4a77134ac7320104d27217965a348c2aa53d4d0f509885e4fa8d0653d93423418d0e53b866653d4d0f34194f6544945e274866e52f4d0721782aa4fa4d031188012018a8852cfcc160e64b172d58b8925dc9762c58d2a2cf4cff1c49b4d33cce1e8c04cdb46990228db4cd7247a85a21c8afd330c1ea0849f7607481de0489f7e03180492fbc9e62a4824a07ea24a1a9816e05e88a6631823a4f5a7520128a1e06c8e823898cb525ac96a1ce8bed2d2e24a8d886a605e88a50e8c3a22d24cbb0e8a41d2ccc3a22cc4b8b0e8a0a5177c3a217740470e880450e1c3862e249ef27b8b89286c3a228640630188b890b0c3a20b04ca70e8a219045c3a20454ca30e8a75d326c3a26c148c30e888c1325c3a26f04bcf0e88bcd2b0c3a22b04c8b0e8a929320e78e2e24c7f0e892a131ec3a2a4c4c770e8a50d31cc3a235c4c6f0e8a915021c3a20214c6b0e8a339317c3a261045870e88585315c3a29814c530e8a8e5313c3a2a3d4c4b0e8a8190e4c3a20e44c430e8a83530cc3a28b84c1f0e8a1f1304c3a27e34bfb0e8a66d071c3a20714bf30e8a4f92f7c3a28fd4bd30e89ffd2ecc3a28cb4baf0e8a2392e6c3a24494b830e89fc12afc3a26e2440b1028b89100c4022e243df0f78b890f9c3e62e243f30fc8b890fec3fa2e2414f0538b890f4c3d22e243d70f58b8913cc3a213c438f0e8838d13fc3a213f44e71398b8927dcc6a2e2477b0e88c7d0e6c3a20e643970e88395193c3a245d44630e8864d0e0c3822e243e3577a1b613795de05d846257b957a1de95360f895e91dec77a55e43e350383e21a194e22749481118d5ee556846254d81762af940d118c46205d940d118ce3255e95ea29989d62a1950e297829e48f944a244869208489a66ba84627dd48d701a807a6f8821e739453f1c49e2d0d4c7ae235417716c950e007957a2ea8176a4395ea4a695ed082c20a55e41c305481c1082c20a51286ba38a89e6))) (q (q (ReplayFast.packedGroup 6 0x2749465022c0ba16a808a55085ae0aa93f10bdc41648f408b02e808a1b185aa16982127dd869218185ae0928a9238c84623b682aa17294ca2728a6e2b3813a28c9ace0bd91a2460a0e21adcdde34c42f77dd8e9602e801e25082b63b9a0f267e8c8655e956ea6381568a5887255986b655a875222c82f5022c6c616a85a61a482b6181894216b93f64f9808a48f86ea7e4408b0ad860602e8e9616985aa1b185ae1a493e64fd8a4e0228dde83d86eb465905a6b493dd022c6924f993f60849f7600786060ad9d96608808a07493de2c09ad2a5a94011b1c5aa02e86c650c82a216b93f51b1c0ba05882aa16b93d9169c5a602e82aa16b9411169c5aa55f40bb250801218182b657880ba169923e37d896a45fa0e61b19556118a17a1ba46c7169923e00495e2250864255d86c6476867e54c45a702e801257882b625085a619095761b1867e54c85c646c905aa4084a61a194dd169c0ba00482b625085a65029556118983e1bac5aa54c45a700482b629b80ba578894207686ea190a812555944658785a654c46eb07689ce1b184622a4824a031c5da2eb40bb00495e23b682b62508606018818a55d955603195323518e1e47680f248f89f202ea589031c0621b182b60849f761a48a920628e321ba85ae34d923e29b89ca2b3a55e608a39a05581460318b5a1cba61606446eb38c80621b180120ad82127dd815e1a494de2a4818a55d95e23a2801e25081b62e7923e2b381de074873a2c095be67e8c9e46a909a9c388661f295a90adc6ea1bb8f220ad46ef3b685de31986eb1778eda51e80b1177c6ce8258eda16c810a018871225f861618b85de55743030c0871115bc56e1ba86ee0a992151bbc5b215b86ea0a891bd15bc6ea215921623287164818c8a49a885648586ea4978f2e15b923247286ee1bca24a19f868605791fa33c91e11c5c85648586ea4978f2e29391ca24391be1c59096091918283d88037e488011c5cc8a49a925e215921615b92321ba91ca1bb86f2892815e859885a219824648a921e3278716478923e1a491da47e4c8b21592161ba925e3cb856e48c91ca1bb86f224391be89281fa1a3869e0579206322a166216922a48789e21c58f5e48f81b623b91ed322cc8a49491ca1ba868e4818856485925e3cb8a4e15b9232425909246090e283da4123779ad64874c8b1ba91ca24391be1a791e2892815e21592164978f2e15b92321bc99ea12d90a2416a902091490f2158c8a485485749791ca215867649a48571ba8f1219991fa19691ee056920515bd1ca15b921619d926a21585b246f48571ba866647e890e1bb89ba07b925e29d8e1e3c4a27284d456f1ba91ca21588ca1ba869e478868e09185ae48191fa182850e474830a15b901a4139ad23cb925d215c8564974c8b0aa86e9215d1ca1ba86ba21588cb0aa91bd215c6ea892824616b81863268c8a1a946eb4978e22494924638292162998f2a38e926a3a286ea48c88561ffc8966ba46eb4918a666ba8e3a49a8e224948e0a48592461ba86f222588ca48a8a5a30d87fe422918ea28862647b48571bb86f2323a1e22154e3b9979245388d47a4914e0b8259245326c62e18980624854c8b47e8a4e19692160aa91be1a3926a476880283349832aa9ac5132c4ca244891e01f81e20b1898225b8b26a12814603d88a5132cb2610084c92e2c7127604a631c49f01191c6e600343b31b583b1152c62e2ca452f25f852e71f43b3018994a25fa0961b685b201883b209c800e18b854a177c65a2ca454b0ec82720188276099854a8e4807a071800e2dc981a69f812680d830219d8ead0efdaa60ef9b110ece0ea0ec44f771f897d0ecc0628e486ce2dc9a7e34b8c9a177994a25f83b213d9c7d0ecc5de0078b4e9f08e721de8a6e8e687aa80d43ab29883b20ea821e1919b81298ca622e2821e72a4b8b6ec83a66ed4a63720821e6e143b30ef83b28e543ab71e83aa71d441b30e841213f8e3a1069e8e3248a61106c41213f8c3a38e841a298ca621019e961a38f55298c01279a862a1a39581106cc3a10484fe38e8eda3c39e963d5801279a862a2f7957a30e8262004841213f8e3a1a39582324841a29883363829e8d298c0122a1994a2988b8a2d5a7f23884b8b3228b8a6c2441b104841a7828ca39fc8b8929ac1a238e841213f9ac255e840655f9e121068f566528ca23258a7229a824a80d8c8a307919e783923e37d894277f868e187954129ad57e10695762939ac2484943241095420958a6a9f094f648f8df67834e3b12984aa55e4e2379b83b27524e1b18b8e17185955d37ecdfa5134e0b9fca07d06ec89606e9f721984c4b3029f69137ca961374ad33128a3d034c98a260891e03444cf70784ce0f28ad11fcc7f238283ba0f29d1d382de320ec9d8d2b4cad27074c3365283351b0de3a7bc83b2766439330c85f204f43331b0833104fcc320e4813e0e34d2f00d801a6064d233489d2533bcb4e20f8ced213ca76387a17a8dd884e46b4d238e483f5) (ReplayFast.packedGroup 6 0x4fd8116195811e4fd8116104815a2ac93d9056d41204793f6018815a30e940e4fc819a468903204584ea3098e8a00e82b609085ce0d986da0fd419b04793f60ada17a16a93ed056c15a45fa0e604793f65048e8a0ad85aa83693ed056c11e4fd94123a282b69e88199047c11607993ee047867a4fc411f50480ba50289d6056940646e815a50480ba50281e64fb82b651e940e4fa8e320e4838648f811e4fe8626500a2a632392ae1cf91a246a918242689ea9ef439350480ba502947a503815a30e81550e1d41218482b602e940a51e940e0568a56a28917e275a0e6835940650041e750485c646a915605680ba502947a5038a660f694023239aea05588968ae415b4fa941218994120ad80ba502947a50393fe09a9196416a5d61b2411750493e604594160ad815a4fd80ba502947a299940e9c98c9248d91aa45581e64ff8c361ff8d4d079c15a4fd9412045941600e80ba502947a503a7264f98c92055862a13f8c3a79b8ca279a415b056819b8259409056d4122a58062045941600e93e605693f21878b06266940d056c6524fb811650582b6504815a4f6a136469902238793e615e93dd056c06204594160ad93e650486664fba1364688fea0568f4a50384aa1968199056c15a48f811650594120ad86664fba13646891824fa865a203415b19993ee045941600e82b65048a6e4fa865a2b193f1045c1161a6815a45a93f5056c676045e65e35c93e604584a24f74117045815a4fda09605693f61b49412079828f18b93e9079c15a19193f5056c6ba6b186ba13f941218a93da0588f3e60e88e697781964ff8c46a028d9271641174f68a8e4f9941205693f2090836a187848640e8fee04593f611882a677f9af65028a660e4411750493f21878e8e4f9819a5038f420458016250866a4fb99f64f7411750493f218793e60da80120459dfd066d4124fc861e4f9836a30e83cd056c15a19793f5056cea24f69412058862a0568f0a1c48f2a894a80a503a14a3499c41056d41218a816279d8f3a936413f2728afa34a875102ec6ba02e862622040bb1ae88823a282b602e813e4fb85c646891829e88c2646c905a46b90ee293a0ce37782a64f6824a2a491ba1ae803a3b68dc2a40a70248f849e29b89ca6089d968e681d205693fe8cf898e05193fa2be89be1d4858a882873238980420e19f1e1bf415b0928a6e2728a92055814a4678a1a16187522b28c1a0cd413f0a980ba4f691ba3a2803a0ad8e324fa813e4ffa37a05281b69f1923e272875104fc03a02ea7024fa82a64f686924f982127dd8e3209291ba0ad8e06500a29605fa9624fe819e48f8a6e2378281031c0ae01240bb16b82a629386ba2a580ba50a85c64689182a2180f280640bb00e883648f89aa07e8a922938e8a0ad885e18980f24768ba2838a07a2828a722799192384952643b89a68f5a62e982874654a408b28b8a261ea403b02280ba19f808a00e86420c840bb022864200e80ba031951e0aa93ed031c08a04f82622a4803a25086060ad815a4fd818a55fa9d648f89ca03182b600e93f6250860602280ba55fa9d648f818a3a281ee098801e06da13629389ba46891a646b91823e490ee9e89ade0888c4655e80d655a891687b956e9049565056c0ba00e89421818eda0aa94123708a4e83386b648f413f04f803a02e94320aa93d904fc03a02e81620a893f500ec08a02e801e18182b6095818a04f803a056944e19f81fa892953a1a185d2176815e387a73e53986caa2b904e41595ea424a0e643b8bda3ba95c6321a21e8a588a60ff959a00c870e56c415b16b80ba181894203ca0e2465905a00e8a4e833813e022818a0ad942a1a194c212986c900ec13e022864202e894218182b650c957e19f80f200e951d04fc08a19080ba25086060ad816255f80f2838917e16ba0e684d951d03ccdde37d8799022c0ba25086060ad8a7e02284163a5813e09080f254e8a4e0a893ee079917e464819a83990ee8758ee6259894e2558c860a3a40a281815e21488961f1888a54a413f022815a10893ee50a8a9210580ba25086060ad953aa7582aa48f951e2448a6e018866e16394c204f8b06272927e2868f4a74c82da518442302e82b6056808a54e841629381e646490ee50a917e839a1d6253a24a3b685b211886a6061952a98b82f70559525056c41625086060ad983e85e80f246889f2460815a4f6944e079c94218188028e3415b10582b607989420568461079c4160ada17a46b90ee46990224689182181894203c89fe27c850e3878e9602280ba0078eda018840a079a24a1a9841205e816e2298576254a2e622582f6144a40690495ea5668be216f42f725086068e39f920bd41e701884160ada17a46990224689182181894203c89f2143983e022801e3b693f65048dc28db89628e3923e07993e63779f7605e816e2379821105d55e105808a54680ba25086060ada13646891828388dde37d8421105c08a54680ba0ad82aa0a8954250b955e19b94c6)) (q (ReplayFast.packedGroup 6 0x560848650c9ac607c923e0ea94f655f961e55041f3547958250c947a55d8e1e0d984862428a4626a957e07ca1362d8954246882562f184aa06d853f8c894f512ad5760a08a0e29c956a227844255ba56e967a0ae87d439306f839251e983506fc1be48f839212a41bf38c921206f81da14f8cc206c453f6b18217122825106fc9ca29b8e32121921216b8282139957e288824a085a65a6b1848a06f44ab55f957a0d995823a28a5612a956e34195762758a661228aaa55a88962ab44ab60d8a66122a58206f439338c8366560921208481b219f86927dd81ea275947a2999542532815e048807a55e957e2aa8e962c18cd60558b020e49569106e58a6e68132a1a41b319f81b106fd56a55e956622d95822968c3606f956e32392be1cf917a55d879e1c141bf55e841a60d956a30d95823a28366094923e16b811606f94f5106d2121a4821219f81b27dda29629981ea05f9aea01e804a2758e3233542532999f7a55e956a55f8c3629695822758a860d984864848baa1e794f6045956e9608252547983e3b4954250c826207a8686650a39a07494ca2c0841a0518af9094ca662758aaa7de8a8612a84e623782520519942a778b91122e08255988e655e8a660d9958248489d62aa9406225956e89f9076122923e2ea81164e29469122c36629989d62aa8896501956e560957e239957a89f917e295958255f8e8a239957a0d9844753da71e05543ab9c89ac50e4e12655b4353204954107cd5823a58366387a2e6225a17a29d884e07c956d081c15e532956e54795765608366387a4ba327956a3ba815646a8ff6111946906cc036550824a55d92121a6869208495820d994ca0a68e9605781b22c0956e252956a055836a16684a251a41b31a683aa013c5ae045403714f80365478f5a081801a550824a55d921255f857a06c804e0a084861a7a85a0d483921228589013d57e5478f5a00a957629c8a6e55a923e26a804e55b81921a78575013d57e29c956a29b923e55d95425478a1226a858e16a824a081857a06c8f5a06183921a99566110801a00a824648e81160408406240804e087a1dd16ac24a0819542547857a06c891e0069576484861a4be85261c4811638989e68bc8afe22784421d1956d163cf5a1818486536869e55e923aa16458b55f95420a0860611885260558e9a55a923a536957915ec02a48488a6074811653d92fa48f453f00a9542484869a12195820d994f63a5957e18685ae045a6a648f8a6e07489ca1394393081891e077c042a584153077815255a41df0459ac60ea843a547957e0ea957626e81de14f8392053453f09295760a08a0e053868e31195423a3861e1c4a7a25369552464957a55990ee456a62e55b41df0ea81de53d923e4be868e55043ab55d8486054956a292807e0d989ba01e814e01a957e31183aa547857a55b889e1f2a31e98b43ab55f867e1a4954231d94ca0da861e0ea853e7898d8e29a457b5608e8a55d815255a8a4a0d989ba387a2e60d9958222e84427d394ca274946915dd582387889e2d8452b8de956913ac14a23744e70a0a39a1ea44ab38c8216996a6722b3444f8bc956103fe4d203f414380281410f3c07e32943b71b083b60ee83ca74a41430f384aa3cd85ae05043cf14a83ce35884aa15e81422b88b4e26d43cf12a85ae51e83ce11384e62d4871213a85aa050452b16b84ab51e84ea6b186921a781410d9c2b6560414313a85b60d98141116c9e6021a11a08e425f097816e0a6433312a8b89050c4ea16d857a2b683ce13981423638b4e2d58c621638d2e25f852a84585761c441431398b26119845a113857a2c483ce13984ea1048cf61338bd60cc85ca2d48da21fc897e15d858a0b68dda05045cb3c2a29e1c484aa25f45ab1a2828f25f86220a3458f3648d8e2ad45870aa80b911bcde620f846d15ec4ea16d84e681f897e0f3857a161947a1c4858e0b69d823999d7e169c0f255f458f13a9469161c4e681f857a161458b0f384e613a9d8235d8d8e366844e11986aa75e9d7274684ce16ea4b66128de9161c97e13a85b60f384e6161947a1c4947a51f95e20b680f27608e6675f45870f384e62a58712162923ea599d820b68585162ca961c485860b69d823999d7e37d82a60d9944d161c2a60d9941915ec97e15dc4e618b862213a957d12ac622105c62e55f43b70ed86c10f3c4ea0f38416121c03a560442300e94510dfc01e2b285ae0df43cf13984ea34383ce0ff82aa00e836650543ff00e816251443cf0f3801205883fe5d1841713984ea34343ff13a816200483ce181849e5d08f160ff8fb65c143ff00498350fdc97a0df43cf0f383db004803a57943cf13984ea0e4c68e11843870aa81150d9c46689241430509dd90a3c62e9e7419b066828e69a854e6a2428f14e853669841e73738c162ff8335066db1a6a3854269b415b37e86268fb411f0a78117056819a04794161dc8115066c11e9979415056c11e5058672045411f04793f601894120a3811e) (ReplayFast.packedGroup 6 0x3a8385058d05a9c640fb9eb88f103ac2520588e763c2816e03a80fa08281da27981622508df6064823209e9192097427b43b90be94fa59222b88be1c09bf9097c162250a7ca7e4818a50b42332508df60588012181823243991829f29f926b2818a5c4423326aa3d2a244193058801251140fb3cd816210880eb03a82723cd89e689281fa16b823a03e868608c40eb0078e760048f56082868e3be846210280ea06483fa25d419307e88fe240a21e8a588a663640eb07e80123d5868e118840a3be8ef21a7869a38a801e279a24a2a48e76140a4c225d80ea08e98da4f5878623e89a62478aed03ac762102801e89281fa0928a92086827a07381d608b813a2c0a84a26991060489b5e0649b620249a8268e80ea6bf416f05b8012a59a5b5076c162004a5ba5d0416f00b923d03ee24a07e8a923cd89e60078e7600484621a9840a05b85be05e8186229823a6368e5a23c81da03e8d6d094c942094856600d425316b951d08cc01e1a985d209642276a783ae6a04217a749cb100ac18a0188e76007852614881aa1788ada2ba8af6375802a24e87c2085a38a0a642171498dd29d84207250801259c96823529685080c202733854e756420314e853672141db21c878623c402f076802d069ca7206941f30aa83d906fc94204c80361a69431063e7ea8a241832a180e105dc3fe1214153007837208c40cf13c8142a7740cb03380ca5b8a669034c4c604c40bf0b182ce0cd408b16b818ea4386aa063801e8a78e5a02285ae05da1c2276a90e2998a86095886207581ce02f81520e0838a11c85f60348c5d054c25621882260758a66004a29e39685ae0079f7a87089da2a181be0518156229818205441bf11681b2a77833506cc832652418f16b801e05da90e29980121a181fa0978b49054c152180a7ba2694183a4385ae10b8862089a29e3998e5a39d8a667dea1c2276801262c85f60608146052845aa778c31060c1ce075801e22983721d6815259487822e988322d940bf00780122a18122060818e02f8a2a9f541772999f7a8a7a1c2a43801216b8e763968e66007a58a05d808a06c81be07c820208186261ac824aa489f829308dfe7994207a4385ae21786b1080c4325398a6607ca90e16ba29e7de81763c2953a13b815e2ef41f3a4385ae8a78e669628a667de817606c81be3c2a1c222581f25e797fe5e2976e95c8c92a2b91aa1889156353815680041f3517a58aa43862607c8df65e59762a2b97e507cc0121409e7106fc4c69cd84b652f97565dc91da5d841b3a438131022c9da29980122a1822e01a808a0a0415300a87560dc88f501bd4f600dc13299785b6547806e550850e55f861a3a389e604c85a655d8a4e484815251a81be1c481b2402a0a206d81f250c869e07ea24a00d823a148825907cc46210281323cd957e550861a3a38e2a54792120a182429d899f63a694ca21d83fa8d341b3406902e06c82fa50c41b306c813106fc50e18681328e38b8645f943240681b31a7a9aa5324153547806e550850e55f89e61699576293813255e84062e194321a781fa00d94ca148946a140895e0c284b276c406f169957655f825606ca0de48f81be55e840605490e642191829f2815655a806e2678729054c40655e9576095a0de48f89aa8f4a53e55a8d3a0558c8605441bf04c868e3a88e2a5478f361a2923a4d794ca8fb819651aa9ae0c29c2a70d8eba2a69c3299e9c2d06cc18a2798132169957655f868e06c957a101a72a46490ee42f81be06d81da8c8923d06fd57a04c868e0958ea255d8a8e2eb923e26aa40a01b8506290a56e1a2a6ca7d441b304c8ea2279951e2a38f361a2923a532832e8fb819615184f20c284a2709415355f862e55e8c3a51a8c6ea7782da79a9e6e2c59d3904cc366560813205494321228a6655a9f7a06f825255e951e55f923e15c8c363878e8a84d890a46886f6559a58255b88a20a2a599054c13251e81be04c8152085923d054c366560951e04c81ea054957e84d91a22f1908646b8e8a29989d62aa889604581ee3878a960a182b23e9947a55e81b629f920e15b890a24889b229590ca24b893206c956e22a87425598dee8208c2a1f4880a55a41b396094061c14153547813207a807a51e957a0d99582484a24a073815e1cc94ca13b946904cc13206c815104cc4864849ac607c923e837813207689ce288820107cc39255d89aa2918366560951e387957e3a2852a2d891a246081f255e844601b415355d84aa5478366560811605486860d441530549582547957604589ba387921208184760a58b0205f957e247958255d811626e8e1e121921214a8b624688bc613a956a22e84421f7a8dea588aca1c6a5cd13ad2128de84ea06d853e48f44774849f7611d88962d8957d081d4ca55d951e0d99582484956e081a4ba2be814a55a452b560836684d44ab560951e3878366121824620d923e29189aa55f85a63a2a1362d891a22f191828c8892a3b181b61fd852907cd47a5478366)))) (q (q (q (ReplayFast.packedGroup 6 0x508abe2d4871218b8e1600489d60368da20508abe2d4871225f862e27989ca0078d7a00e80e21e09c7e0ca82ed038c01e01e981a23381e2a1681aa2ca40db004803a0cd9aa226b818a2d980da27589de0388e7a36a40e304a8b3e2f78cc60958cd22b080f9036c0120cd812a26b9aa2036807a0998276606a7ae17d8209036c01213d80da34b833604a8085036c01213d833604a89ae6a880be2f38a722058b2e2fe8a3e17e80d900ec0e200e40eb00483ed038c6d6033408715f85ea14c8af60e6403b004879600e83362f28bd604a8ac26a88e760218b3e36c80db004812a0e68af613d819214b882e34b40871e5803a004833617a84f500ec0121e583362f28bd604a8ac226b80ea6a88e7601e81760998276304820a195867a25f85b603c83320b69485006c0121bf82621ac40131b3803a1b3801a004827900ec0860048c6600ea8ea05840870bc808603880620a680da250827209f855a1b7832236783b225183a620f845648f4087038806203689420bc827209f826e1b781260ec8b4e9fd81be208883e69d808628f41bf33b83b1038c27208a840208a83fa03880da00681be6e59c96087811506fc1fe071822a06f822507fc22a0718226036894232d8d5106fc22a053814600680e200780da25080126b18cb62bea06e34f8b4607f80126b182860a680da045821e06f82aa08594dd089c40a0a280e20a680da2509e467039da674f840e7c59cf254b8a523ea800a0279fee77da4ca16084129f941c7071822a10041c7377822609c82b106ac9be7c240e30bc80e201886de04983b220f8272036827e07182fa0e99c9676181aa25184d676941ab0ec883206a80610bec0da2508d9e33b8d51071c0e20bc80621b781260ec883209c829a036894215681ab0068e6e11b41270a680da84f832286940e30718cb6004801a03882f201a8272007894206a9ac681b827e0319f762be8592051812600e811600d8c520be40c701a812203141c70d4801a07143530bc806a09c80ce0368942103826e0a6855a367847a0c883a66aa8462179851e09fa6e90cec0b692843230a680da84fa10a8da42fb0aa95e50acc0da250857e103429b0f986ce08ac22a118428b190822b0068012339822700685b507fdbd21509b75071e8ce018801e004814e6488afa6b141ab03689426c89aa61509a71068c6ba2209509062c82a02081c505dc8e6071404705188de139402b2d38c49006c5ae006802a174a83100ac2f200a801a39b85b2279804605d83fa007801209c826e0538146055a5ca01281fe95b823a97d89021989c721514177011802a0fe840a0068e6e16b85b200780da004818a09c826e0538146055a5ca012a56e8fc86a9011c02a279801e09c9ada0538146892a06e34f871d00ac27216c8462095801a05d802a2d3a7f60118a72147883e021cdca955402b00a85b211880ce16b89e603689420048c6e35499c236f87fa1f6868a5b5830a8d7402b16c80ce0068e6e16b89e6036802a08e9ada07f85c2441854500ac01a39b80da16c80ce36e81761188e52279822a01a8086175802a74541772a48a8e05d408785484d900ac94206882723b78542089401b16c80da16b801a062802a021a11a1e583f500ac27200a416300e95f100ac01a062802a036894210389e60078012033843e31b895a058878900ac5d2006c0da16b89e611882720a2852659f81aa1488ada2ba8af6389801a0df802aa1587ee2a48a1d00ac9e62a3802a269a41a2f9428b0bc894209c80da10389e6007829a25682890a6c0da16b801e2fb86a90a2c012101427b10e85b5060c06a2308a7203681820a082561b68a2228b82ce2319c068de9ac68208a022b58aa22898ef638c86a9082cb822b4418306086da033418301a812a09988c20b386da036827a060820a26b828a11f8afa0ac9ac5082cbf21b6827a01a8266230829a820820a86a81010acca7204a82962059ae90a6c8c20b386da0a6898a9d487490a6ca7204a8bce12082962e088161a28de10a5c5f22b4427b09988c229c882220c9c0694d85f61a182790a2daa226b8bcd09ee63a260425f3d484dd094cd9623f423379a9ee23449ef1082df9e20a8c7d081c07e15a8061030c0c282b41f335f8d5a9a68add076dc0617f851d06bca3a2888a2e28585fa31e40eb03a9e91064cb8206b8cb903ac63e0f283c279c40db1b880ea036832105bca8a889416312e848504ecefa35d8f55036c0da12180da03a81f20454113277a96204440db3cd80123d580da1a39f76118801e053814626f40db036821203a8339036c27204e81620048f561a380ea2508f0a1a68efa35098da0368d3a08189ba05b8a9e4398bc646081921468942181a2128d29959064d23e88499a505bd9626738a5e66d413b0048f560928e2a2a48a6e2b38ef21a78139058c0123d580ea3c2816e3408012577868e064869e48f894200486068848a5e4308162360419300495de25096ae59d9f92465905a00486061a7a71a593416f) (ReplayFast.packedGroup 6 0x15a5c21d887a67b88b222dba381015c0120249d763219ed20159be202b810202581c657680fa0339ce67b89f220178b222dba09a3ef90de2ee87621da810601d9ec1025c01232180920159be20409ed279a83363478096004a52e776842611f9459040c01275d810279a83360d6833e7b8a52e77641030049d7657680fa7b8834677682ca117a4c2160825903ec0126d09b4601a8a1d03bde6a7b89a4677640570049d7603b80560049ed23219ee27c88b22a05405700480ee0159e6a0249d766919dda03e83d678940fb00483421388faa9118b3639b9ef503bc0120159e6a037c1be03340570049ed275d8c861278d1e0d58056025cdae52040570048096024849e0cd8056776849231c867e2e640570048096024849e048833675d83567b480566d09b461df876e0379ec220e847e1934097004849e0cd9d760d59ed234780967b8863203e40970d587a1024c01275d9c5a05d9e6a0cd842a0249be20d580967b4885234780ee34290023fe9fca4368aba91140ef0049ed271688523219476222a7922838a3616740970049c5a05d80926f89d760cd8096004817679a9c5a0249be20cd818a7b082e27b89d760d580ee5208e6e00e40ef0048cf63468c6e1b69ef9025c01279a83560258c8603d8faa3eba0323ff80ee3429dda18c823103dc0126ae82e67b8878e7b04093004817679a9c5a75d81ba33d810202d9dda0cf8b7a024a02e004806a0cd812a60688e60608b0d024c01275d817679a810202d9dda0cf809203b8fc63eb81e206e8cf601a833604a9c5a10a80f65949ec22ce82e6606882e2399f462c382526359ee1040c01207881ba01a81760cd9c5a79a9d76a469ee22db81f2069810107cc0120d68b221d888e21e4a47e2308c5a7b041a700480be01a87aa79a9d760d6833604a804a2299ce6972805e07ca09a00e81a660641f30049b426d18faa80ca80607f41e300481ba05d833679a80be7169d763218dae07881f286881c300481c107cc012716817679a9ed23219d760cd81ba36b81e29e4885202d9dda0cf9475078c01233d88c20b780b67329dd906ec01201a817679a9c5a32181ba7b4885234795c27dc888e9e486621d5a1c204041bb004806a05d9e6a7169d7606e9dda029833e03b8fc63eb81e20b99ec21e4965204341e30049d7605d9e6a776833e71680a603b8fc6419833604a80be3219b426d1981a31b818a1fa8a722059ec20198b3a0a5870a1ea8762825884506ec01205d9e6a75d8c860b59ee208c835a52041770049c5a75d9b426d181766f881e20f59e266e88fde3d881ba7b481f207fc55277641f30049b426d1a4760d183167b841bb00481e271683d67899ba23f9904a10d8bf605d9be2214a4b67b881ba33d814232a833a2de9dd906ec01205d9be207883d67899c5a6e88fe6412a4b67b881ba3458e767be41bb0049c5a21483d67899ba23f9904a10d8bf632181c632a8b7a77681568b1808a06e41e300481766f881c60334177035801206f9be20049d7671681e200480ce0f59e266e88fde7f29aba05d41e30049c5a078814203380122c380960f58156789a6ce21288528149ed1078c0122c38a6602280ce14083d684a85a278941c700486e61f58b0d06fc0121b9a0962c341931e583dd05dce767b841632128cdd037c01229e409f0d2809e10980dd04be65e0f8412700483620d59ee21e59d7503ec2ba77640e3004a65e3d08b0d032c01269f8b720e8402b00480ca2ec802a6528c1e69f8b722088c022c240cb00780122d38bb203280e200a9a7e04b80122ec9a7e2d380ca03886fa37283a22108779038c0122468b720b38c0a1be40cb00480ca0b088322398bb200a9d261c48b7269f8af22b9807a2d38aca2f28db62e5814a39ca99625f8afe15240cb0048bb22d3802a69f8b7204b877a03e8aea2bc80e23928e62032814a04940cb2bc8aea03281f104bcc023018b0903ec0122ec802a2dc9a7e2d3877a2088b0a372801e1be40e33628af20b0859605280e100ae5363028b4e00a877a20c88222108e6603e40e32ba80e2049c8de9f040fb23980fa331a97103ec01232e865609982ce2ec89266c5a51625f84161c440e30c981f1036c0120808bc1000cb760008bb9021c0120a0403b00e801203683360218dae1208bdd036c0da3d280cd036c01251e897e028808600e8da60ab8b521c4862218b957e2ca865a38640a316c80cd021c012036947a25f801e3688d7a050803a0218e8285889962618992028882a29c814a20588ce2d9864e2b28b520ed8c221c4878218b861661b99863279971028c0123a08e2625f8e32028947a26898ba050981a9928ca604b8b5213388921c4862e7dd8df9021c03a0368da262e8d7a27589de021814a048812e0ba408700e89ca277a73a2d989e6275897225b80da36881420218012285824a095864e0c08b51021c01225c896e036897e36880e29eb981a34b807a13d808600489d62d48712188862e1b5957d038c01227580da25f8da2)) (q (ReplayFast.packedGroup 6 0x4bc00e081806217d86d604b4047997865e0034013004804506fc012298419b004819906ec0120c741af00481e5069c01226b419300483a9062c01234841830048649008c01200841770048ba1005c012005416b0048b7d059c0122714163004871104ec0120dd41370048c8104bc0127494127004874d046c0124ce410f004a701041c012a1e4103004a65503fc01270f40fb004a36103dc0126b840ef0049aa1039c0128de40e3004a0dd037c0121bf40d30049a91031c01277840c30049ea902fc01276040b70048335029c0127a9409f0049e49025c01279c40930048601023c01277f40830049de501dc01279d407325f824d019c3c2000400f1b68012019806201c861e0034073019801201894f218b800d019d55e004806254486161b6800d017cc3a000403f0f1803d015c01227d9d266c588e6017805606b81d9017c0120ef8cfd015c01225f8bd2845802aa1e40533a68e35002c0129978f3600340070048419000c00a51e8012014800a825a65e04c8a960f889d600180027bc9b426d180561aa86ae1598e32104846a125848e12080be79a9c5a7769e2613080a604689ee0c389a63f18fce2e58fda3e1863a05a8bea0584057004800a825a65e04c8a960f88a6600180027bc9b426d185ba0958c0e015841211a8496123848279a9c5a7769e26130836e029811a3f78fe23d88f86a01816a2da8161015c0120009ef26d09b460028a660958c0e014a09699789d633a8ce21ac85923914053004800a825a65e04c8a960f8808a04589d629980060009ef26d09b460a1a2860929aea2358c0e2a99c5a7dd8212083a4de776805233a8ce21a9886a2da85f20599e25014c0120009ef211a80be79a8afa1308145001c0120028a960009ef20018062014a65e0f880d279a846a140405351e8009001c0120028052004805e0158cf600280027bc84ba04c8072097a80a0018d6a7b8405f00480560009ef20388cce0339e6a12e84a253240570028a9604b801200284be014de6a82580cd002c0122c386da00480027bc8b0e002848e7768496716846a79a8efa3d58e6633d8d667bd9ee22c687cd002c0120009ef22c3800a3be805279a805653794ea16194e5015c4ae015405b60881461d44057a6994861619489014c0120009ef204e8b0d002c00a16b806d002c13210e806d001c0120d683620d39be27768b8e75d4003001800a00480020149e69000c0060008056321879636b405300480027b48d1e0179481002c08e033400700480027b4805e01583f20f79e6a7898d1e001a46a716400700480560fc80027b4807e0178c860019be201d8dae99381568708449001c01201583f279a83de789841e0009ed2347805e7f584d2001800a4008f7a0398776019400300480920009be20209e6a225805e025871251a947e0a982aa50681168928836241923e77689aa291a53e02790e6014805a80540af0228115025c012020805e0158c8601f947a0bf82325204093004805e1b68b0e7bea65e0ad948901cc0121b6a29e2c3400300480b6776809602b808279a8092789841e2fd805601c805e3219a26a4687621e49ee208c9ec22c7800220987ea0f340b70049b426d18551025c0120208092789805601c9e6a0179c5a0468096776a5f62d087621e49ee27b08b1e91f910e7fba11a1c940970049e6a789841e0178c860c1849a516409301583de8468055023c01201786e62c39efa177a65e522405f01780830208055017c0120159e6a0179be20d881267b883de320405f004805601f9e6a0179c5a0b18c860238b8e0439dda0d39ee206487a603f9ed21f8a6c5023c056801801208d805601fa2a279a805e3219b426d180767b8834e77680b6823855e9a44077004805601f9b426d18a1d017c012015805e6f8801201d9e6a020c0de0fc40770048362019e4827b8405f00480560179e6a01d80667b84077004834e2419dd9019e482015405f07180ce0fc40570049d76024805601780666f880ae0049b426d1a91a7b8834607f4067004835e0d5834203b405f004805e0cd80560249b426d18066020809677680760538b4501dc08e21b80c20fa807609da06d025c012020806602480c66f880969a140c7004805e79a805675d8c2e1cd80f5025c0120178066020809202f9e6a1098b7a0cd805675d9b426d180ae031a896212886e01d882e22182767b0a06e0b985ea15f8faaa119d8a4368bea3b68cad020c012017833611f8091019c012024805e0cd847e0049d7602480560209ec201981220cd9e6a6d09b463108abe2cca0ae098867e9eb8b9a32988c277688d60279be101dc1360a485f20e7405f00480960179be2015809275d80fa01880f60f58faa78984e2776837a00485027e0807503ec01206f84fe3138b0e23988da31a40971198091020c82a0208ca501dc8da2c3405f00481c6015809275d9b426d195da0339ce6017807633d850211784527769e2613883163eaa09a7b840770049d7602495da739805e07180ce) (ReplayFast.packedGroup 6 0x2f8016009951a1848e8e092808a03880ea54c923e16189aa54f8032023952500cc08a54c80e248f89aa02f801618494da0029535009c01619f80be00985861a3953d009c67e02f801654c947a299868e1a19aea02c83e254f94c222584b6324923646a9156353a2ba30d82f5005c0aa005867e00c9539005c0165138102009403315980aa02795f20ad925a0058a921a194e6019808a89281fa578811a56c8e065718052887817228288a600c89e28668d8652195123968e520c29df60208556728403301980aa02795f2005808a578811a56c8256038923e26a8a460ad80629d288b200ca612a00411b019925a02a8686539809e57c8e1e00582b629c815601495129cf95c6188a061019d25a02a8686539809e57c8e1e0ad8016019947a29981ea6ba95ea9d0807a2259f3e324887a46891aa2f1909a4558d4e046815605283ba06a815ea61411b07a81b601e947a57a8a6602a809e57c925a56c8c3e05181aa057a352571a58205f806237ca51d02ac09e57c925a005955e3a580aa045808a578802600ba24a48f8a4626a811a54e80a2a00841205e8512070889e56c411b01380ab02795f25578e9600582b6496821a0a78066513947a29981ea6ba95ea01e80aa54e86928858212539815e048823e01089d633581562c095b284995c502ac016086806651e95ea02795f255780aa544409f0278126045a65e0058026892811e496a75201ac06a892a89607e868e2a38e2a03d84d9027c126045811e046953a997801600289e69d09512009868e73a955e01ca856143809d049c01699782aa578411f99780161a78025046c69a005a65e009407301c860a189955d042c2a20454093650809256d4107159806d040c08a047408f29c8175006c60e0da84a6023400f003801903dc00e077408b003808903bc00e04c40df003813d01bc00e01b40430038041036c00e2a040b300380b1034c00ea7740cf003a891032c00e9bf40bf003951d02dc00e55d40af0039431028c00e1a9409b003819100ee18e20f803a20e809a24d8085026c83e00e809a2d68dca383409b003883e02680a203381a5028c9121329ff5026c83e207883a239a15628f800e86380ee050897e2a4819602686228fb9a5e0f29a51026c00e86380ee00e81422a480d203d812a0e5838e06497ad01ce6fa544406700386bd018c062002959602880621a39546018809a56680663cc80a201882aa4fe869e00b824601c923e7e4a15aa4040a350d80660a98062026e65e5644063018959d025d94a29c81b26ba409330d800101cc06612d94cd018c07229989d685b80623b69aea2a5959a019801e024829e0f8802a05588f653e943618980562ed94cd024c00e02b807100acc3a18a802a000407f30e862a00d405f05588320174063566806651e806101cc0660189599019c00e55940631619591014e24a88780fa05c88a5012c5c607b8cd900dc7be171402b36281b1009e5ba578400b003800a00985b61a58f36997802a1a68d7100ac00e1a0828e3158162062402700280663cd8e2a007802626d8e822568cca3558035009c00a3cd8e6e009a54636a8a3a3a680e29f040270148e6e00280663cda65e0078cce01281ce075802602d812a2f78156054a3f1009ce2a3cd822e3328cbe2a3a41600a8d5e23a87ae27da9967d790d61d780268e88b09012c00e9978f360148cbe32c806638a800a39b804a90582d200787ae23a8cca33385ae2a38072a3e806226982be8924073095a536024404b3328cce2a3897e0078dba06b80b6095812a2f7815617aa5ca23c814e06683729de8049014ce6e0198f3638a807e8e140371ed85ea02d8b2604d400b003800a16ba65e10e400b0038f360198e2a007893e050a65e2a3897e01c832e026800a0288052055803602f815a065a8fe7089c3671b9dc20d18d7a0259c6902fc0360198f3638a801e24f8e8201c80a2014815600281420268a8e0cba65e25f81fa892868e092a83204195da7d780ca32f8d7a02f90d60258f6606340cb3cd8e2a2a3801e5b4a7ea05188a502fca8e35e8efe21f80da09d8b0a07285366c740a30288071014c00e3cd806638a801e24f80723a0a04a9da8b5e0f4a39e9578dc69f69ada2ba805209580dd026c00e38a923a0268a2a3a886a2a3e816e892409700397aa189948501cc00e16d4067003a65e279827900dc00e25fa65e03a8035018c00e462405705181860538af9011ce66025403f0039ac5005d57e003c6da005a096058800e01885b2197865a1528071005c206018803e82586d6005403f83aa09600f83b229c80620118c9600382568a081023a8810a00f83b229c806200382560118c968a0812e0404047018820600f86d60ec8056239800e20c811a2a6865219580460b292e64d6930e0c28125011c03e0ec88e60038a728a0806208186d603285ee015825620c811a2a68652011865631880de18d812617798a900fc2061b580b5005c01600f806602f403f00fa011005c01600f9e95))) (q (q (ReplayFast.packedGroup 5 0x9f29aca0559439003c0ee99780b600080ae042810616b80bd000c01a159806e003a65e005801a003802e012802606d85660928a92555861200c923e8c58fd60598ef23be8e6639da61e95180c276580a620695de33e800100cc1b6295950a37d87e5009c1ea555861205885665428032045802648f9822a0c8e6605a404b1a3800d00bc386003802e00cc0fa282869e07e89e601a823900be24a057802e48f800e1a7868e0058f2e06d81ce075801e21780722c088ee8c8a7c6531954e42b89fa002909267a9559003c01a00580420038a960aa8586045926600ba24a48f803256d815607080e618a817a06d81a2653a6e68c8403300b923e26a81fa8928a4e2a5803209189e618980f215890b206d806203e823a282804a572a8962278686113404b27983128668e5a06f403307e856609189e618980f214395621a194ea522895e0c2808239980c5003c0420068566005803217191b2416800e013802e04581a2012a9028c58686a69404f48f91da068400f006801600c85c64698f924688bc6010947a02281ea0f8811601e81b607b804a142800e48f890a29589b2275a0b60c6807e088892e1ce876605180d61c080621ee8e56007810e2bf400f07a807a299947a6ba801a1598a9200589128f789c2074801e00a81560518afa1d48d3e0378b0238b8e4a510872200340335798a6651e9aea22595ee005a0b600a804e48f80321899515013c1ea299947a57b815656d8c3606d808a04589b2201806296095ca1f2a31a37d9515010c0163c58f2e02c947a579403329b824a2a4801651e9aea27095ee0178091009d5562979509006c02600c869a03b801a00ec2aa013401b0849f76057869a03b86920928016010805203aa64255594de579861201583e20168c420da84a600681821668d8e56f800231195aa29c803a7d1405b1a680ee555869253795e6184a64203a8212010801e7dd815656a805a45f919283990be67e95be05f801248f806628280f6018819e068401329b89ca004405b05595aa1a680ee1a494de57980560f8801e9b78dde25f8df648f89ca01640671a695e61a494de084801e7dd824a2a4808601e8066018811216b810d019c1b6226a30a56f8e0248f405718492362c191a2055918209a95a9014c01e2999aea09282127dd812207a807a275808a29986923308cd603f4033009801602f951a47d861200c81160aa953251e8a6654da65e54f80a26ba805e549981230d952a00080960154033) (ReplayFast.packedGroup 3 0x50b94da50e40070078005006c00e00b82a6002801e005802e293802602280025129426026923e26a801a46490ee42fa1228f4a32201880ce06d802100bc00a003800202294460049532009801654280f200b95563a3824203693ad00bc626002808a03280da0118075009c08a03a800d004c0260038002005801e00b80322a1947a022a65e275a0b6045810e13e87b20a78626a75923e00e941a3998e76765a04a04e81ba03481f6004403b275808a2998a8638c9acd00cc00216b803d00bc00e0058f0a3ca804282d800a577402700e800d006c00e0008016509944a1898df6)) (q (ReplayFast.packedGroup 2 0x54291da026923d006c116001802602280120008016006944654c88d2579401b04580060038002005800b02e82a65144007009800e000801600b8a4e002801a001801e512942650b80f28539196416a586055401f00382a600b4007003801a01c800a00b800648f89aa0a98002005944a) (ReplayFast.packedGroup 1 0x3ca8012145a1c682da65e00a87b2055943a2968c3600d8626509400700380020058116001800a0068116001808a004800e000801654c95e6))))) (ReplayFast.packedGroup 0 0xe0058002001829e086803e51e944a))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  intro h8 h16 h70 h72 h78 h84 h90 h92 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34246 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 23 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u70 Z1138 70),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z1965 u6 6),(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z189 u72 72),(zb 48 2 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R (zp true [7,25,38] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2101 u72 72),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,(zp false [17,18,39] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1517,(zp true [11,14,47] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z2972 u60 60),(zp false [20,23,39] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z934 u90 90),(zp true [22,26] [16] 1 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1731,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R u95 Z3255 95),(zp false [29,57,63] [] 0 0 (by decide)),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 28 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z1172 u31 31),(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u70 Z1989 70),(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2753,(zp false [6,23,29] [] 0 0 (by decide)),Z2753,Z2753⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1315,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1315,Z1315⟩,⟨Z2204,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z2204,Z2204⟩,⟨Z2859,(zp false [17,23,51] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u78 Z1548 78),(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨Z2329,(zp false [3,29] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z992,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),Z992,Z992⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 37 0 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u95 Z1189 95),(R (R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2043,(zp true [22,31,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R Z2786 u126 126),(zp false [9,17,29] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z345,(zb 61 1 (by decide)),Z345,Z345⟩,⟨(R u92 Z1388 92),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.1.2.2.1.2.1,(zp true [28,55,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2878,(zp false [17,29,63] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u95 Z1611 95),(zp true [11,31,41] [] 0 0 (by decide)),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,23] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u124 Z3099 124),(zp false [23,39,54] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1070,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z1070,Z1070⟩,⟨Z1867,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90),Z1867,Z1867⟩,⟨bk49.2.1.1.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1216,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),Z1216,Z1216⟩,⟨(R Z2072 u8 8),(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2819,(zp false [9,23,57] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1487 u31 31),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨bk107.2.1.2.1.2.2,(zp true [31,47,55] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk49.2.2.2.1.1,(zp false [18,23,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u16 Z1641 16),(zp true [11,55,62] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.1.2.1.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3176,(zp false [29,33,53] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z1108,(zp true [47,62] [32] 0 1 (by decide)),Z1108,Z1108⟩,⟨Z1889,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1889,Z1889⟩,⟨(R Z2653 u60 60),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 25 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1148,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1148,Z1148⟩,⟨(R Z1969 u6 6),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,9,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(zb 51 1 (by decide)),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1261,(R (R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u8 8) u72 72) u90 90) u126 126),Z1261,Z1261⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2847,(zp false [17,20,23] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1523,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z1523,Z1523⟩,⟨bk109.2.1.1.1.1,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z2999,(zp false [20,23,63] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z958,(zp true [22,55] [16] 1 0 (by decide)),Z958,Z958⟩,⟨Z1756,(zp true [14,28,37] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2522,(zp false [23,63] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3267,(zp false [51,53,54] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 31 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1177,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),Z1177,Z1177⟩,⟨Z2006,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z2006,Z2006⟩,⟨Z2757,(zp false [6,29,39] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 55 2 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1325,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1325,Z1325⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2866,(zp false [17,23,63] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u95 Z1599 95),(zp true [11,22,55] [] 0 0 (by decide)),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨bk45.2.1.2.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [23,24,53] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z999,(zp true [26,37] [16] 1 0 (by decide)),Z999,Z999⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u90 90),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.1,(zp false [29,63] [46] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zu 63 1 [55,47,31] (by decide))⟩⟩,⟨⟨⟨Z88,(zb 38 0 (by decide)),Z88,Z88⟩,⟨Z1193,(R (R (R (zp true [7,21,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1193,Z1193⟩,⟨Z2048,(zp true [22,38,47] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2796,(zp false [9,17,57] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R Z349 u72 72),(zb 61 4 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u95 (R u92 Z1392 92) 95),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),(R u95 (R u92 Z1392 92) 95),(R u95 (R u92 Z1392 92) 95)⟩,⟨bk107.2.1.1.2.1.1,(zp true [31,35,55] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2882,(zp false [17,51,53] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u95 Z764 95),(zp true [11,35] [32] 0 1 (by decide)),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1615 95),(zp true [11,35,47] [] 0 0 (by decide)),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,29] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨bk45.2.2.2.2.2.2,(zp false [23,53,57] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z1090,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z1090,Z1090⟩,⟨Z1876,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z1876,Z1876⟩,⟨bk113.2.1.2.1.1,(zp false [3,17,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 42 4 (by decide)),Z139,Z139⟩,⟨(R Z1224 u8 8),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2080,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z2080,Z2080⟩,⟨Z2823,(zp false [9,24,57] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R (zp true [7,19] [32] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u95 Z1493 95),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨bk107.2.1.2.2.2.1,(zp true [31,55,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,29,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,47] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u95 Z1653 95),(zp true [14,21,26] [] 0 0 (by decide)),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨bk113.1.1.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3182,(zp false [29,39,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z1122,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z1122,Z1122⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u124 Z2662 124),(zp false [3,24,63] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 26 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1154,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),Z1154,Z1154⟩,⟨(R u70 Z1979 70),(zp true [21,28,47] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2731,(zp false [6,17,63] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 53 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R Z1301 u90 90),(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2155,(zp true [26,28,47] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2851,(zp false [17,20,51] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1530,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1530,Z1530⟩,⟨bk109.2.1.1.1.2,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk43.2.2.1.2.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z979,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),Z979,Z979⟩,⟨Z1774,(zp true [14,31,35] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.1.2.1,(zp false [24,63] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zu 63 0 [62,47,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 33 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1181,(R (R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1181,Z1181⟩,⟨Z2021,(zp true [22,28,31] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2772,(zp false [6,29,57] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z320,(zb 57 2 (by decide)),Z320,Z320⟩,⟨(R Z1330 u28 28),(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.1.2.1.2.2.1,(zp true [28,31,55] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2870,(zp false [17,24,57] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u95 Z1603 95),(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨bk109.2.1.2.2.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R u124 Z3090 124),(zp false [23,29,39] [] 0 0 (by decide)),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z1008,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z1008,Z1008⟩,⟨Z1837,(R (zp true [19,22,41] [] 0 0 (by decide)) u84 84),Z1837,Z1837⟩,⟨bk113.1.2.1.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 38 5 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1202,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),Z1202,Z1202⟩,⟨Z2052,(zp true [22,47,55] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2808,(zp false [9,18,63] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u95 Z1397 95),(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk107.2.1.1.2.1.2,(zp true [31,37,55] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2886,(zp false [17,53,63] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,41] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1619 95),(zp true [11,37,55] [] 0 0 (by decide)),(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨Z2478,(zp false [17,53] [46] 0 1 (by decide)),Z2478,Z2478⟩,⟨bk109.2.2.2.2.1,(zp false [24,29,39] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1095,(zp true [41,55] [16] 1 0 (by decide)),Z1095,Z1095⟩,⟨Z1881,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1881,Z1881⟩,⟨Z2626,(zp false [3,18,39] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 47 0 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1229,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72),Z1229,Z1229⟩,⟨Z2087,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),Z2087,Z2087⟩,⟨Z2835,(zp false [9,29,51] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1498,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1498,Z1498⟩,⟨bk107.2.1.1.2.2.1,(zp true [35,37,55] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z2952,(zp false [18,29,57] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z905,(R (zp true [19,41] [16] 1 0 (by decide)) u84 84),Z905,Z905⟩,⟨(R u92 Z1664 92),(zp true [14,21,47] [] 0 0 (by decide)),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R Z3234 u31 31),(zp false [29,51,53] [] 0 0 (by decide)),(R Z3234 u31 31),(R Z3234 u31 31)⟩⟩,⟨⟨Z1128,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),Z1128,Z1128⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u124 Z2671 124),(zp false [3,29,53] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(zb 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 28 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1161,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z1161,Z1161⟩,⟨(R u70 Z1985 70),(zp true [21,41,47] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2744,(zp false [6,18,53] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 53 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1306,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1306,Z1306⟩,⟨Z2178,(zp true [26,31,55] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2855,(zp false [17,20,63] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1540 u14 14),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk109.1.2.1.2.1,(zp false [20] [40,46] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [20,39,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R Z985 u84 84),(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1781,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨bk49.1.2.2.2.2.2,(zp false [29,39] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zu 63 0 [55,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u95 Z1185 95),(R (R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2029,(zp true [22,31,41] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R Z2782 u126 126),(zp false [6,53,54] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z341,(m.conC 8 (by decide)),Z341,Z341⟩,⟨(R (R Z1382 u28 28) u31 31),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2874,(zp false [17,29,51] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [11,14] [16] 1 0 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u95 Z1607 95),(zp true [11,28,31] [] 0 0 (by decide)),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [9,63] [40] 1 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [23,29,57] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z1064,(zp true [31,47] [16] 1 0 (by decide)),Z1064,Z1064⟩,⟨Z1853,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1853,Z1853⟩,⟨bk49.2.1.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1208,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u72 72),Z1208,Z1208⟩,⟨Z2060,(zp true [22,55,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2815,(zp false [9,20,63] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z455,(zb 62 5 (by decide)),Z455,Z455⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨bk43.2.1.2.1.1,(zp true [31,41,47] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2890,(zp false [18,23,24] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u95 Z1623 95),(zp true [11,41,55] [] 0 0 (by decide)),(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R Z2485 u80 80),(zp false [18,29] [40] 1 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3169,(zp false [24,29,63] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z1100,(zp true [47,55] [16] 1 0 (by decide)),Z1100,Z1100⟩,⟨Z1885,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1885,Z1885⟩,⟨(R Z2649 u60 60),(zp false [3,20,23] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(m.conC 10 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2097 u72 72),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2839,(zp false [9,57,63] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [7,25] [32] 0 1 (by decide)) u8 8) u72 72) u90 90),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u95 Z1506 95),(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk45.1.2.2.1.2.2,(zp true [35,47,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z2964,(zp false [18,53,54] [] 0 0 (by decide)),Z2964,Z2964⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R (zp true [19,61] [32] 0 1 (by decide)) u84 84) u126 126),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.2.1.1,(zp false [23,24] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R u95 Z3241 95),(zp false [29,53,54] [] 0 0 (by decide)),(R u95 Z3241 95),(R u95 Z3241 95)⟩⟩,⟨⟨(R u70 Z1133 70),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1949,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1949,Z1949⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 23 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u70 Z1140 70),(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1966 u6 6),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(zb 48 4 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R (zp true [7,25,41] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2102,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z2102,Z2102⟩,⟨Z2844,(zp false [17,18,51] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1519,(zp true [11,14,55] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨(R u45 Z2312 45),(zp true [37,47,62] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2975 124),(zp false [20,23,53] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z936,(zp true [22,31] [16] 1 0 (by decide)),Z936,Z936⟩,⟨Z1742,(zp true [14,26,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.1.1.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3258,(zp false [39,51,53] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 29 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1173 u31 31),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1990,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1990,Z1990⟩,⟨Z2754,(zp false [6,23,63] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 54 5 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1316,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z1316,Z1316⟩,⟨Z2206,(zp true [26,41,47] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2860,(zp false [17,23,53] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R u78 Z1553 78),(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z993,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),Z993,Z993⟩,⟨bk107.1.1.2.1.2.2,(zp true [14,47,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(R u124 (zu 63 1 [59,55,47] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1190,(R (R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72) u84 84) u126 126),Z1190,Z1190⟩,⟨Z2044,(zp true [22,35,47] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2787,(zp false [9,17,39] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z346,(m.conC 7 (by decide)),Z346,Z346⟩,⟨(R u92 Z1389 92),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2879,(zp false [17,33,63] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z724,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),Z724,Z724⟩,⟨(R u95 Z1612 95),(zp true [11,31,47] [] 0 0 (by decide)),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,23] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3105,(zp false [23,51,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z1077,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z1077,Z1077⟩,⟨Z1870,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u90 90),Z1870,Z1870⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1219,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),Z1219,Z1219⟩,⟨Z2076,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z2076,Z2076⟩,⟨Z2820,(zp false [9,23,63] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1488 u31 31),(R (R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2916,(zp false [18,23,63] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,22] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u16 Z1645 16),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.1.2.1.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3179,(zp false [29,33,54] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z1110,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z1110,Z1110⟩,⟨Z1890,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1890,Z1890⟩,⟨(R Z2654 u60 60),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 25 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1149,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),Z1149,Z1149⟩,⟨(R u70 Z1973 70),(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 51 2 (by decide)),Z194,Z194⟩,⟨Z1267,(R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1267,Z1267⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2848,(zp false [17,20,24] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1524,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1524,Z1524⟩,⟨bk109.1.2.2.1.2,(zp true [41,47,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk43.2.2.2.1.1,(zp false [20,24,53] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z959,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z959,Z959⟩,⟨Z1768,(zp true [14,28,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.2,(zp false [23,63] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3268,(zp false [53,57,63] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1178,(R (R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1178,Z1178⟩,⟨Z2017,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z2017,Z2017⟩,⟨Z2759,(zp false [6,29,51] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 55 3 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1326,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1326,Z1326⟩,⟨bk43.1.2.2.1.2.2,(zp true [28,31,37] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2867,(zp false [17,24,29] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u95 Z1600 95),(zp true [11,22,62] [] 0 0 (by decide)),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨bk45.2.1.2.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u124 Z3083 124),(zp false [23,24,57] [] 0 0 (by decide)),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1001,(zp true [26,41] [16] 1 0 (by decide)),Z1001,Z1001⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.2,(zp false [29,63] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u95 Z1194 95),(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2049,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨Z2797,(zp false [9,17,63] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R Z350 u72 72),(zb 61 5 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u95 (R u92 Z1393 92) 95),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),(R u95 (R u92 Z1393 92) 95),(R u95 (R u92 Z1393 92) 95)⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2883,(zp false [17,51,54] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u95 Z767 95),(zp true [11,37] [16] 1 0 (by decide)),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1616 95),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨Z2435,(zp false [17,39] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨bk45.2.2.2.2.1.2,(zp false [23,53,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1091,(zp true [37,47] [32] 0 1 (by decide)),Z1091,Z1091⟩,⟨Z1877,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Z1877,Z1877⟩,⟨bk113.2.1.1.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 44 0 (by decide)),Z141,Z141⟩,⟨(R Z1225 u8 8),(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2081,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z2081,Z2081⟩,⟨Z2828,(zp false [9,24,63] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z496 78),(R (R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72) u84 84),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u95 Z1494 95),(R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z883,(zp true [14,55] [16] 1 0 (by decide)),Z883,Z883⟩,⟨(R u95 (R u92 Z1656 92) 95),(zp true [14,21,28] [] 0 0 (by decide)),(R u95 (R u92 Z1656 92) 95),(R u95 (R u92 Z1656 92) 95)⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3184,(zp false [29,39,54] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R u70 Z1124 70),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨bk109.1.1.2.1.1,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u124 Z2665 124),(zp false [3,29,33] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 26 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1155,(R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1155,Z1155⟩,⟨Z1981,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1981,Z1981⟩,⟨Z2734,(zp false [6,18,23] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 53 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1302 u90 90),(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2175,(zp true [26,31,35] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2852,(zp false [17,20,53] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [7,37] [16] 1 0 (by decide)) u8 8) u72 72),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1532,(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),Z1532,Z1532⟩,⟨bk109.1.2.1.2.2.2,(zp true [47,55,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [20,29,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z981,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),Z981,Z981⟩,⟨Z1778,(zp true [14,31,37] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.2.2.1,(zp false [24,63] [46] 0 1 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zu 63 0 [61,55,47] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u95 Z1182 95),(R (R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2022,(zp true [22,28,47] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2773,(zp false [6,29,63] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R Z321 u8 8),(zb 57 3 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Z1360,Z1360⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2871,(zp false [17,24,63] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u95 Z1604 95),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [9,20] [40] 1 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [23,29,51] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z1042,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z1042,Z1042⟩,⟨Z1841,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1841,Z1841⟩,⟨Z2574,(zp false [53,54] [40] 1 0 (by decide)),Z2574,Z2574⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 39 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1203,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72),Z1203,Z1203⟩,⟨Z2054,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z2054,Z2054⟩,⟨Z2809,(zp false [9,20,23] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 62 2 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u92 Z1445 92),(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2241 107),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2887,(zp false [17,57,63] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u16 Z787 16),(zp true [11,47] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u95 Z1620 95),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨Z2482,(zp false [17,63] [40] 1 0 (by decide)),Z2482,Z2482⟩,⟨bk109.2.2.1.2.2.1,(zp false [24,29,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1096,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z1096,Z1096⟩,⟨Z1882,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u84 84) u126 126),Z1882,Z1882⟩,⟨Z2628,(zp false [3,18,51] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 15 4 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 47 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1231,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1231,Z1231⟩,⟨Z2089,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z2089,Z2089⟩,⟨Z2836,(zp false [9,29,53] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z512,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),Z512,Z512⟩,⟨Z1499,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),Z1499,Z1499⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z2953,(zp false [18,29,63] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨Z906,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z906,Z906⟩,⟨(R u92 Z1669 92),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R Z3235 u31 31),(zp false [29,51,54] [] 0 0 (by decide)),(R Z3235 u31 31),(R Z3235 u31 31)⟩⟩,⟨⟨(R u70 Z1129 70),(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1939,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1939,Z1939⟩,⟨(R Z2677 u84 84),(zp false [3,29,54] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 28 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1164,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z1164,Z1164⟩,⟨Z1986,(zp true [21,47,55] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2748,(zp false [6,18,63] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1312,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),Z1312,Z1312⟩,⟨Z2201,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z2201,Z2201⟩,⟨Z2856,(zp false [17,23,24] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1544 u14 14),(zp true [11,21,26] [] 0 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨bk109.1.2.1.1.2,(zp false [3,20] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk107.2.2.2.1.1,(zp false [20,51,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1782,(zp true [14,31,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.2.2.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R u124 (zu 63 1 [62,59,55] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1186,(R (R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1186,Z1186⟩,⟨Z2032,(zp true [22,31,47] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2783,(zp false [9,17,20] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨Z342,(m.conC 0 (by decide)),Z342,Z342⟩,⟨(R (R Z1383 u28 28) u31 31),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨bk107.1.2.2.2.1.2,(zp true [28,41,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2875,(zp false [17,29,53] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [11,14] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 Z1608 95),(zp true [11,28,47] [] 0 0 (by decide)),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,63] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [23,29,63] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z1065,(zp true [31,47] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1856,(R (R (zp true [19,25,26] [] 0 0 (by decide)) u84 84) u90 90),Z1856,Z1856⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,9,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1210,(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1210,Z1210⟩,⟨Z2061,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z2061,Z2061⟩,⟨Z2816,(zp false [9,23,24] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z459,(R (R (zp true [7,11] [16] 0 0 (by decide)) u8 8) u72 72),Z459,Z459⟩,⟨(R u92 (R (R Z1460 u84 84) u90 90) 92),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),(R u92 (R (R Z1460 u84 84) u90 90) 92),(R u92 (R (R Z1460 u84 84) u90 90) 92)⟩,⟨bk43.2.1.2.2.2.1,(zp true [31,41,55] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2891,(zp false [18,23,29] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u95 Z1624 95),(zp true [11,47,55] [] 0 0 (by decide)),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R Z2486 u80 80),(zp false [18,29] [46] 0 1 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3171,(zp false [24,57,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z1102,(zp true [47,55] [32] 0 1 (by decide)),Z1102,Z1102⟩,⟨Z1886,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1886,Z1886⟩,⟨(R Z2650 u60 60),(zp false [3,20,29] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 47 5 (by decide)),Z176,Z176⟩,⟨(R Z1249 u84 84),(R (R (R (zp true [7,25,31] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2098 u72 72),(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2840,(zp false [17,18,20] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u95 Z1507 95),(zp true [11,14,21] [] 0 0 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk45.1.2.2.1.1,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z2965,(zp false [18,57,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (zp true [19,62] [16] 1 0 (by decide)) u84 84),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.1.1,(zp false [23,29] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R u95 Z3244 95),(zp false [29,53,57] [] 0 0 (by decide)),(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨Z1134,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z1134,Z1134⟩,⟨Z1955,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u126 126),Z1955,Z1955⟩,⟨bk49.2.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 25 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u70 Z1141 70),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1967 u6 6),(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.2.1.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 48 5 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1254,(R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1254,Z1254⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2845,(zp false [17,18,54] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1520,(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),Z1520,Z1520⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 Z2986 124),(zp false [20,23,54] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z941,(zp true [22,41] [16] 1 0 (by decide)),Z941,Z941⟩,⟨Z1754,(zp true [14,26,55] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.1.1.1,(zp false [23,54] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3264,(zp false [39,51,54] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1175,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),Z1175,Z1175⟩,⟨Z1996,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1996,Z1996⟩,⟨Z2755,(zp false [6,24,29] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 55 0 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1317,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),Z1317,Z1317⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2861,(zp false [17,23,54] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1559 78),(zp true [11,22,28] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk45.2.2.1.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u124 Z3079 124),(zp false [23,24,29] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z995,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),Z995,Z995⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.1,(zp false [29,63] [40] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(R u124 (zu 63 1 [59,55,31] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u95 Z1191 95),(R (R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2046,(zp true [22,37,47] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2789,(zp false [9,17,51] [] 0 0 (by decide)),Z2789,Z2789⟩⟩,⟨⟨(R Z347 u72 72),(zb 61 2 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u92 Z1390 92),(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.1.2.2.1.1,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2880,(zp false [17,39,51] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z726 16),(zp true [11,26] [32] 0 1 (by decide)),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u95 Z1613 95),(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,24] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨bk45.2.2.2.2.1.1,(zp false [23,51,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z1082,(zp true [31,62] [32] 0 1 (by decide)),Z1082,Z1082⟩,⟨Z1873,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u84 84) u90 90) u126 126),Z1873,Z1873⟩,⟨bk113.2.1.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1222 u8 8),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2077,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z2077,Z2077⟩,⟨Z2821,(zp false [9,24,29] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1489 u31 31),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp true [31,47,62] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,24,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1647 u28 28) u31 31),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u84 84) u126 126),(R (R Z1647 u28 28) u31 31),(R (R Z1647 u28 28) u31 31)⟩,⟨bk49.1.1.2.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3180,(zp false [29,33,63] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z1113,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z1113,Z1113⟩,⟨bk45.1.1.2.2.1,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u124 Z2659 124),(zp false [3,23,63] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 26 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1151,(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1151,Z1151⟩,⟨Z1975,(zp true [21,26,47] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1293,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z1293,Z1293⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2849,(zp false [17,20,29] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨Z565,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),Z565,Z565⟩,⟨Z1526,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1526,Z1526⟩,⟨bk109.2.1.1.2.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨bk43.2.2.2.2.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z960,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z960,Z960⟩,⟨Z1771,(zp true [14,28,55] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.1.1,(zp false [24,29] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 63 0 [62,55,47] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 31 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u95 Z1179 95),(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2018,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z2018,Z2018⟩,⟨Z2763,(zp false [6,29,53] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(m.conC 9 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1327,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),Z1327,Z1327⟩,⟨bk43.2.1.1.1.2.1,(zp true [28,31,41] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z2868,(zp false [17,24,39] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u95 Z1601 95),(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨bk45.2.1.2.1.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u124 (R u92 Z3085 92) 124),(zp false [23,24,63] [] 0 0 (by decide)),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z1002,(zp true [26,47] [16] 1 0 (by decide)),Z1002,Z1002⟩,⟨bk107.1.2.1.1.1,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.1.1,(zp false [33,54] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 38 3 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1197,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),Z1197,Z1197⟩,⟨Z2050,(zp true [22,41,47] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2804,(zp false [9,18,23] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨(R Z351 u72 72),(zb 62 0 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u92 Z1394 92),(R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.1.2.1.2.2.2,(zp true [31,35,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2884,(zp false [17,53,54] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R Z772 u80 80),(zp true [11,37] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1617 95),(zp true [11,35,62] [] 0 0 (by decide)),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u16 Z2455 16),(zp false [17,39] [46] 0 1 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨bk109.2.2.2.2.2.2,(zp false [23,54,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1093,(zp true [41,47] [32] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1878,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1878,Z1878⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 44 1 (by decide)),Z161,Z161⟩,⟨(R Z1226 u8 8),(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2083,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z2083,Z2083⟩,⟨Z2833,(zp false [9,29,33] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u95 Z1496 95),(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨bk107.2.1.2.2.1.2,(zp true [35,37,38] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z2942,(zp false [18,29,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z894,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z894,Z894⟩,⟨(R u95 (R u92 Z1658 92) 95),(zp true [14,21,35] [] 0 0 (by decide)),(R u95 (R u92 Z1658 92) 95),(R u95 (R u92 Z1658 92) 95)⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3211,(zp false [29,39,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1125,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Z1125,Z1125⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u84 84) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2666,(zp false [3,29,39] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 26 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1158,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z1158,Z1158⟩,⟨(R u70 Z1982 70),(zp true [21,35,37] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2736,(zp false [6,18,29] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 53 2 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1304 u90 90),(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2176,(zp true [26,31,37] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2853,(zp false [17,20,54] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1534,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u84 84) u126 126),Z1534,Z1534⟩,⟨bk109.1.2.2.1.1,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [20,29,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R Z983 u84 84),(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1779,(zp true [14,31,41] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.1.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zu 63 0 [61,55,31] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 33 2 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u95 Z1183 95),(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2025,(zp true [22,28,55] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2776,(zp false [6,39,63] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨(R Z323 u8 8),(zb 57 4 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1374,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),Z1374,Z1374⟩,⟨(R u43 Z2225 43),(zp true [28,31,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,(zp false [17,29,33] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u95 Z1605 95),(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨bk109.2.1.2.2.1,(zp false [9,24] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u124 Z3092 124),(zp false [23,29,53] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1044,(zp true [28,55] [16] 1 0 (by decide)),Z1044,Z1044⟩,⟨Z1849,(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),Z1849,Z1849⟩,⟨Z2575,(zp false [3,6,29] [] 0 0 (by decide)),Z2575,Z2575⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 39 5 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1205,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z1205,Z1205⟩,⟨Z2055,(zp true [22,47,62] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2810,(zp false [9,20,29] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 62 3 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨bk43.2.1.2.1.2.2,(zp true [31,37,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2888,(zp false [18,20,23] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,55] [16] 1 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u95 Z1621 95),(zp true [11,38,62] [] 0 0 (by decide)),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R Z2483 u80 80),(zp false [17,63] [46] 0 1 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨bk109.2.2.1.2.1,(zp false [24,29,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1097,(zp true [41,62] [16] 1 0 (by decide)),Z1097,Z1097⟩,⟨Z1883,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1883,Z1883⟩,⟨Z2640,(zp false [3,18,54] [] 0 0 (by decide)),Z2640,Z2640⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 47 3 (by decide)),Z165,Z165⟩,⟨Z1236,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),Z1236,Z1236⟩,⟨Z2092,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z2092,Z2092⟩,⟨Z2837,(zp false [9,29,57] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [7,25] [16] 1 0 (by decide)) u8 8) u72 72) u90 90),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u95 Z1503 95),(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk45.1.2.2.2.1,(zp true [35,38,55] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z2956,(zp false [18,39,51] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z907,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z907,Z907⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,22,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R Z3236 u31 31),(zp false [29,51,57] [] 0 0 (by decide)),(R Z3236 u31 31),(R Z3236 u31 31)⟩⟩,⟨⟨Z1130,(R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1130,Z1130⟩,⟨Z1943,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1943,Z1943⟩,⟨Z2681,(zp false [3,29,57] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 28 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1167,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z1167,Z1167⟩,⟨(R u70 Z1987 70),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2749,(zp false [6,20,29] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 54 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1313,(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1313,Z1313⟩,⟨Z2202,(zp true [26,31,62] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2857,(zp false [17,23,29] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,41] [16] 0 0 (by decide)) u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1545 u14 14),(zp true [11,21,28] [] 0 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨bk109.2.1.2.1.1,(zp false [3,23] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,53,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z988,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z988,Z988⟩,⟨Z1784,(zp true [14,41,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.1.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R u124 (zu 63 1 [62,59,47] (by decide)) 124)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 35 2 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1187,(R (R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1187,Z1187⟩,⟨Z2035,(zp true [22,31,55] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R Z2784 u126 126),(zp false [9,17,23] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z343,(m.conC 1 (by decide)),Z343,Z343⟩,⟨(R (R Z1385 u28 28) u31 31),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1385 u28 28) u31 31),(R (R Z1385 u28 28) u31 31)⟩,⟨bk107.2.1.1.1.1,(zp true [28,47,55] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2876,(zp false [17,29,54] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z716 78),(zp true [11,22] [16] 1 0 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u95 Z1609 95),(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,20] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [23,39,51] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z1067,(zp true [31,55] [16] 1 0 (by decide)),Z1067,Z1067⟩,⟨Z1862,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u84 84) u90 90),Z1862,Z1862⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1212,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72),Z1212,Z1212⟩,⟨Z2063,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z2063,Z2063⟩,⟨Z2817,(zp false [9,23,29] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z469,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),Z469,Z469⟩,⟨Z1466,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2892,(zp false [18,23,39] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1625,(zp true [11,47,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,63] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3173,(zp false [29,33,39] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z1104,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z1104,Z1104⟩,⟨Z1887,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u84 84) u126 126),Z1887,Z1887⟩,⟨Z2651,(zp false [3,20,39] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 48 0 (by decide)),Z182,Z182⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R (zp true [7,25,35] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2099 u72 72),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2841,(zp false [17,18,23] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1509,(zp true [11,14,26] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.1.2.1.2.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z2968 u60 60),(zp false [20,23,24] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z932 u84 84),(zp true [21,47] [16] 1 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.2,(zp false [23,29] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R u95 Z3246 95),(zp false [29,53,63] [] 0 0 (by decide)),(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨(R u70 Z1135 70),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1960,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z1960,Z1960⟩,⟨bk49.2.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 25 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1143,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),Z1143,Z1143⟩,⟨(R Z1968 u6 6),(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨bk113.2.2.2.1.1,(zp false [3,57,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(zb 51 0 (by decide)),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1255,(R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1255,Z1255⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2846,(zp false [17,18,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1521,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z1521,Z1521⟩,⟨bk109.1.2.2.2.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [20,23,57] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z957,(zp true [22,47] [16] 1 0 (by decide)),Z957,Z957⟩,⟨Z1755,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(zp false [23,57] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3266,(zp false [39,53,54] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z35,(zb 31 0 (by decide)),Z35,Z35⟩,⟨(R u95 Z1176 95),(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z2003,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z2003,Z2003⟩,⟨Z2756,(zp false [6,29,33] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 55 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1324,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),Z1324,Z1324⟩,⟨bk43.2.1.1.1.1,(zp true [26,47,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2864,(zp false [17,23,57] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1567 u90 90) u126 126),(zp true [11,22,47] [] 0 0 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,63] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u124 Z3080 124),(zp false [23,24,51] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z996,(zp true [26,28] [16] 1 0 (by decide)),Z996,Z996⟩,⟨bk107.1.1.2.2.1.1,(zp true [14,55,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.1,(zp false [29,63] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(R u124 (zu 63 1 [59,47,31] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u95 Z1192 95),(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2047,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z2047,Z2047⟩,⟨Z2795,(zp false [9,17,53] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R Z348 u72 72),(zb 61 3 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u95 (R u92 Z1391 92) 95),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),(R u95 (R u92 Z1391 92) 95),(R u95 (R u92 Z1391 92) 95)⟩,⟨bk107.2.1.1.1.2.2,(zp true [31,35,47] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2881,(zp false [17,39,53] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R Z750 u31 31),(zp true [11,35] [16] 1 0 (by decide)),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u95 Z1614 95),(zp true [11,35,41] [] 0 0 (by decide)),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,29] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨bk45.2.2.2.1.1,(zp false [23,53,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1089,(zp true [35,47] [16] 1 0 (by decide)),Z1089,Z1089⟩,⟨Z1875,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u84 84) u90 90),Z1875,Z1875⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1223,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),Z1223,Z1223⟩,⟨Z2078,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z2078,Z2078⟩,⟨Z2822,(zp false [9,24,39] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1490 u31 31),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨bk107.2.1.2.1.1,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,41] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u95 (R u92 Z1652 92) 95),(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),(R u95 (R u92 Z1652 92) 95),(R u95 (R u92 Z1652 92) 95)⟩,⟨(R u49 Z2505 49),(zp false [20,29] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3181,(zp false [29,39,51] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R Z1119 u6 6),(zp true [55,62] [16] 1 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2660,(zp false [3,24,39] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 26 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1152,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),Z1152,Z1152⟩,⟨(R u70 Z1976 70),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 51 5 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1299,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Z1299,Z1299⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2850,(zp false [17,20,39] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,35] [32] 0 0 (by decide)) u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1528,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1528,Z1528⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z962,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z962,Z962⟩,⟨Z1772,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1772,Z1772⟩,⟨bk49.1.2.1.2.2.1,(zp false [24,39] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zu 63 0 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 11 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1180,(R (R (R (R (zp true [7,19,25] [] 0 0 (by decide)) u8 8) u72 72) u84 84) u90 90),Z1180,Z1180⟩,⟨Z2020,(zp true [22,26,47] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2764,(zp false [6,29,54] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z300,(zb 56 1 (by decide)),Z300,Z300⟩,⟨(R Z1329 u28 28),(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨bk43.1.2.1.2.2.2,(zp true [28,31,47] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2869,(zp false [17,24,53] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u72 72) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u95 Z1602 95),(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨bk109.2.2.1.1.1,(zp false [6,53] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [23,29,33] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z1005,(zp true [26,47] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1833,(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),Z1833,Z1833⟩,⟨bk113.1.2.2.2.2.2,(zp false [51,53] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1201,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),Z1201,Z1201⟩,⟨Z2051,(zp true [22,41,55] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2807,(zp false [9,18,29] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z406,(m.conC 6 (by decide)),Z406,Z406⟩,⟨(R u92 Z1395 92),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.1.2.1.2.2.1,(zp true [31,37,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2885,(zp false [17,53,57] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u16 Z783 16),(zp true [11,41] [16] 1 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1618 95),(zp true [11,37,47] [] 0 0 (by decide)),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨Z2456,(zp false [17,53] [40] 1 0 (by decide)),Z2456,Z2456⟩,⟨bk109.2.2.2.2.2.1,(zp false [23,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1094,(zp true [41,47] [32] 0 1 (by decide)),Z1094,Z1094⟩,⟨Z1879,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u84 84) u126 126),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(m.conC 4 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1227 u8 8),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2086,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z2086,Z2086⟩,⟨Z2834,(zp false [9,29,39] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1497,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),Z1497,Z1497⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp true [35,37,41] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z2946,(zp false [18,29,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z904,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),Z904,Z904⟩,⟨(R u92 Z1662 92),(zp true [14,21,41] [] 0 0 (by decide)),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3232,(zp false [29,39,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u70 Z1127 70),(R (R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u124 Z2668 124),(zp false [3,29,51] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 28 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1160,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z1160,Z1160⟩,⟨(R u70 Z1984 70),(zp true [21,37,47] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2743,(zp false [6,18,39] [] 0 0 (by decide)),Z2743,Z2743⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 53 4 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1305 u90 90),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2177,(zp true [26,31,47] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2854,(zp false [17,20,57] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1537,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),Z1537,Z1537⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [20,29,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R Z984 u84 84),(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1780,(zp true [14,31,55] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.1.2.1,(zp false [29,33] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zu 63 0 [61,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1184,(R (R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1184,Z1184⟩,⟨Z2026,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z2026,Z2026⟩,⟨(R Z2781 u126 126),(zp false [6,51,63] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z340,(m.conC 2 (by decide)),Z340,Z340⟩,⟨(R (R Z1381 u28 28) u31 31),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,⟨bk107.1.2.2.2.2.1,(zp true [28,38,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2873,(zp false [17,29,39] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u95 Z1606 95),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [9,29] [40] 1 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [23,29,54] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z1063,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z1063,Z1063⟩,⟨Z1850,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u126 126),Z1850,Z1850⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1206,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72),Z1206,Z1206⟩,⟨Z2057,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z2057,Z2057⟩,⟨Z2813,(zp false [9,20,53] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 62 4 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk43.2.1.2.1.2.1,(zp true [31,38,55] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2889,(zp false [18,20,29] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(zp true [11,55] [32] 0 1 (by decide)),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u95 Z1622 95),(zp true [11,41,47] [] 0 0 (by decide)),(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R Z2484 u80 80),(zp false [18,20] [40] 1 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3153 u126 126),(zp false [24,29,57] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1099,(zp true [41,62] [32] 0 1 (by decide)),Z1099,Z1099⟩,⟨Z1884,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1884,Z1884⟩,⟨Z2647,(zp false [3,18,63] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 47 4 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1242,(R (R (R (zp true [7,25,26] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1242,Z1242⟩,⟨Z2096,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z2096,Z2096⟩,⟨Z2838,(zp false [9,29,63] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [7,25] [32] 0 0 (by decide)) u8 8) u72 72) u90 90),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u95 Z1505 95),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨bk45.2.1.1.1.1,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z2963,(zp false [18,51,54] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z908,(R (R (zp true [19,61] [16] 1 0 (by decide)) u84 84) u126 126),Z908,Z908⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [14,22,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R Z3237 u31 31),(zp false [29,51,63] [] 0 0 (by decide)),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u70 Z1131 70),(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1944,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u126 126),Z1944,Z1944⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,29,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 28 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z1169 u31 31),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u70 Z1988 70),(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2750,(zp false [6,20,53] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1314,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),Z1314,Z1314⟩,⟨Z2203,(zp true [26,37,47] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2858,(zp false [17,23,39] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z618,(R (R (zp true [7,41] [32] 0 0 (by decide)) u8 8) u72 72),Z618,Z618⟩,⟨Z1547,(zp true [11,21,47] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨(R u109 Z2328 109),(zp false [3,29] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z990,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z990,Z990⟩,⟨bk43.1.1.2.1.2.2,(zp true [14,41,55] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.1,(zp false [29,51] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zu 63 1 [62,55,47] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 35 4 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u95 Z1188 95),(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2038,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z2038,Z2038⟩,⟨(R Z2785 u126 126),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z344,(zb 61 0 (by decide)),Z344,Z344⟩,⟨(R u95 (R u92 Z1387 92) 95),(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u95 (R u92 Z1387 92) 95),(R u95 (R u92 Z1387 92) 95)⟩,⟨bk107.1.2.2.2.1.1,(zp true [28,47,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2877,(zp false [17,29,57] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [11,22] [32] 0 1 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u95 Z1610 95),(zp true [11,31,35] [] 0 0 (by decide)),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,20] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [23,39,53] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z1068,(zp true [31,55] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨Z1866,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u84 84) u90 90),Z1866,Z1866⟩,⟨bk49.2.1.1.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 41 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1214,(R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1214,Z1214⟩,⟨Z2066,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z2066,Z2066⟩,⟨Z2818,(zp false [9,23,53] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z475,(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),Z475,Z475⟩,⟨Z1471,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1471,Z1471⟩,⟨bk43.2.1.1.2.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2893,(zp false [18,23,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u16 Z1639 16),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.1.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3174,(zp false [29,33,51] [] 0 0 (by decide)),Z3174,Z3174⟩⟩,⟨⟨Z1106,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1106,Z1106⟩,⟨Z1888,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1888,Z1888⟩,⟨(R Z2652 u60 60),(zp false [3,23,29] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(zb 48 1 (by decide)),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1251 u72 72),(R (R (R (zp true [7,25,37] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2100 u72 72),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2842,(zp false [17,18,29] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1510,(zp true [11,14,31] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.1.2.1.2.1,(zp true [37,47,55] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z2971,(zp false [20,23,29] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(zp true [21,47] [32] 0 1 (by decide)),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [23,51] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R u95 Z3252 95),(zp false [29,54,63] [] 0 0 (by decide)),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨(R u70 Z1137 70),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1964,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u126 126),Z1964,Z1964⟩,⟨bk113.2.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 23 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
