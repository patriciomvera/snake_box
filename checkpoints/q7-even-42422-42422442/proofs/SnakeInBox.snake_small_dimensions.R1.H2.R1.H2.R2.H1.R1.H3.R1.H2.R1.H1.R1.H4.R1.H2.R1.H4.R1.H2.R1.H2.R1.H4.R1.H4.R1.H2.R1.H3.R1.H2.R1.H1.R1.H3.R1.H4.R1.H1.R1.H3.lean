import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s15424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116008006647822) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 130849266171960) (lf 57728185999369) (lf 57728185999369)) (lf 794719) (lf 1008885487811002384)) (node (node (lf 7379454317793767399556) (lf 747672308692598792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11289920815357227327522) (lf 8120967233) (lf 1008889885857841176)) (node (node (lf 114910844559497) (lf 8560226075896518934540) (lf 114910844559497) (lf 114910844559497)) (lf 1581121) (lf 3440975) (lf 837756400163045406)) (node (node (lf 855771900802187406) (lf 7674638258362913259556) (lf 855771900802187406) (lf 855771900802187406)) (lf 44535523123217) (lf 100060054863918) (lf 927847081589604398))) (node (node (node (lf 7158066364012550996100) (lf 127557510103144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 102266058326154) (lf 15436628130) (lf 900799098364952592)) (node (node (lf 9731940485) (lf 936823494652952584) (lf 9731940485) (lf 9731940485)) (lf 1107986125593821334) (lf 3375385) (lf 3087368220)) (node (node (lf 3691192343) (lf 7674638246268285353998) (lf 3691192343) (lf 3691192343)) (lf 1630403) (lf 3539297) (lf 1008898681950535720)) (node (node (lf 1008911880453079184) (lf 7010528451209908797478) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 123709085524113) (lf 1008913531397734458) (lf 1008906380142968886))) (node (node (node (lf 11074117765) (lf 1044951123436044330) (lf 11074117765) (lf 11074117765)) (lf 34637770743847) (lf 8121032745) (lf 711652312061558808)) (node (node (lf 927820697673220230) (lf 6272631652368769122316) (lf 927820697673220230) (lf 927820697673220230)) (lf 105015911276715) (lf 3178789) (lf 1008911876090232860)) (node (node (lf 119307817394313) (lf 936838893184614436) (lf 119307817394313) (lf 119307817394313)) (lf 99135754527527676485877768) (lf 878307490117713936) (lf 5637521452)) (node (node (lf 11342749829) (lf 801734196187250730) (lf 11342749829) (lf 11342749829)) (lf 2023635) (lf 13087211604) (lf 8265042170506912530496))) (node (node (node (lf 79790579942186610048679940) (lf 6272523563778688778248) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719377) (lf 860209) (lf 83570937151512)) (node (node (lf 10035389090457605750792) (lf 7674611223571009454092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 35738356244511) (lf 3309881) (lf 864777994169057310)) (node (node (lf 10478164980977407000588) (lf 114359947362364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 14027366541) (lf 878304192522305566) (lf 1008911876090232876)) (node (node (lf 57727112241189) (lf 96761050234928) (lf 57727112241189) (lf 57727112241189)) (lf 8120901657) (lf 756683904920027152) (lf 116007604027400)))) (node (node (node (node (lf 1138821) (lf 950349691261059092) (lf 1138821) (lf 1138821)) (node (lf 128104984289447) (lf 936856480001851452) (lf 128104984289447) (lf 128104984289447)) (lf 12986944728738600517712) (lf 1008885487811018768)) (node (node (lf 10403029131) (lf 765686707470549000) (lf 10403029131) (lf 10403029131)) (lf 1466533) (lf 3547567) (lf 86864505847836)) (node (node (lf 3422724115) (lf 1044923084010487822) (lf 3422724115) (lf 3422724115)) (lf 35738222010417) (lf 3391829) (lf 8265006123018195828766)) (node (node (lf 106113677910169) (lf 8560090981101837107236) (lf 106113677910169) (lf 106113677910169)) (lf 6510223433) (lf 13087211566) (lf 113255335444526))) (node (node (node (lf 2483101701) (lf 950373881590972452) (lf 2483101701) (lf 2483101701)) (lf 26941055131661) (lf 7047274535) (lf 1008885489422041104)) (node (node (lf 43432789811215) (lf 6272532573176966791180) (lf 43432789811215) (lf 43432789811215)) (lf 31339772715033) (lf 3490073) (lf 5637505052)) (node (node (lf 10268893319) (lf 1044913185855307790) (lf 10268893319) (lf 10268893319)) (lf 109964384813188) (lf 3482023) (lf 1008898681950552104)) (node (node (lf 303139) (lf 8560090982201348735014) (lf 303139) (lf 303139)) (lf 1728659) (lf 927848738507571264) (lf 864793391090106426))) (node (node (node (lf 2617319431) (lf 116010288382000) (lf 2617319431) (lf 2617319431)) (lf 61026049810447) (lf 15638249672) (lf 756688308335345688)) (node (node (lf 1187857) (lf 738667308729532428) (lf 1187857) (lf 1187857)) (lf 104466155454618) (lf 3309861) (lf 1008916274136809500)) (node (node (lf 972865490711117960) (lf 93469226237994) (lf 972865490711117960) (lf 972865490711117960)) (lf 8560262142083443769540) (lf 89620398571544) (lf 900819985864507436)) (node (node (lf 88858040197222780681601030) (lf 855777391849963562) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 2023575) (lf 5829855753602429288464) (lf 927847084408291392))) (node (node (node (lf 79791760605869320014209028) (lf 7674476113383164837896) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 4362477613) (lf 8121147447) (lf 7379535382582227583000)) (node (node (lf 97316511015053) (lf 7231916387398939181068) (lf 97316511015053) (lf 97316511015053)) (lf 34638576148527) (lf 3375425) (lf 86869472018462)) (node (node (lf 10551960965571011592206) (lf 747687701855387684) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 100948774286038799349235726) (lf 92369916461096) (lf 109959216431148)) (node (node (lf 31338833174537) (lf 936845484885508144) (lf 31338833174537) (lf 31338833174537)) (lf 123159866572952) (lf 900799095143366672) (lf 116009215295500)))) (node (node (node (node (lf 1138823) (lf 116009483894820) (lf 1138823) (lf 1138823)) (lf 128104984289417) (lf 15101264032) (lf 7084387473004291375120)) (node (node (lf 11476787339) (lf 792708304966385672) (lf 11476787339) (lf 11476787339)) (lf 1499191) (lf 3293453) (lf 1008893184392282140)) (node (node (lf 1220629) (lf 747675607495917582) (lf 1220629) (lf 1220629)) (lf 11806208975238779568176) (lf 3424599) (lf 927828392710619166)) (node (node (lf 123708011454623) (lf 855774093315112996) (lf 123708011454623) (lf 123708011454623)) (lf 15101206735) (lf 900827140072210486) (lf 123153356161070))) (node (node (node (lf 2483200005) (lf 116009617293350) (lf 2483200005) (lf 2483200005)) (lf 33538393350181) (lf 15638257863) (lf 864774695634042904)) (node (node (lf 113809185431691) (lf 738678309214519308) (lf 113809185431691) (lf 113809185431691)) (lf 11511056563710617518104) (lf 3440925) (lf 123151745138716)) (node (node (lf 12282224791) (lf 8781587005880947834894) (lf 12282224791) (lf 12282224791)) (lf 13490512007) (lf 3506553) (lf 7379562412976084877352)) (node (node (lf 1368227) (lf 936839987327369254) (lf 1368227) (lf 1368227)) (lf 729111) (lf 105564055994432) (lf 900822188109135930))) (node (node (node (lf 13355786375) (lf 116010422599730) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122137102) (lf 1957999) (lf 900803493190008856)) (node (node (lf 26939175854089) (lf 8560027917512914272268) (lf 26939175854089) (lf 26939175854089)) (lf 35738222026781) (lf 3309863) (lf 113257751363612)) (node (node (lf 3959676955) (lf 1044928582776586282) (lf 3959676955) (lf 3959676955)) (lf 8560262142083443769480) (lf 89620399194136) (lf 100063611633708)) (node (node (lf 127004935774343) (lf 936842186350624810) (lf 127004935774343) (lf 127004935774343)) (lf 5973385289) (lf 6715299469142098378768) (lf 927851480038883400))) (node (node (node (lf 92918464454789) (lf 765699906710355976) (lf 92918464454789) (lf 92918464454789)) (lf 106114751733905) (lf 13872496543862660726840) (lf 7600923333064909127704)) (node (node (lf 114910844559503) (lf 855760899175546892) (lf 114910844559503) (lf 114910844559503)) (lf 106115691405471) (lf 3293509) (lf 86867056115742)) (node (node (lf 86441664369572064459407374) (lf 6567806592340562624548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 131405666967751) (lf 107214866432044) (lf 8053751852)) (node (node (lf 26940786647049) (lf 8560172052492199690288) (lf 26940786647049) (lf 26940786647049)) (lf 614427) (lf 7084261372214724771856) (lf 116007872430092)))) (node (node (node (node (lf 1335435) (lf 14161281080) (lf 1335435) (lf 1335435)) (lf 1044931881915957384) (lf 942183) (lf 7600923328666862616592)) (node (node (lf 1155085) (lf 8560081958509419560968) (lf 1155085) (lf 1155085)) (lf 93696104730989123407855638) (lf 3522833) (lf 864783491727163420)) (node (node (lf 10268876933) (lf 765690006005432334) (lf 10268876933) (lf 10268876933)) (lf 106115624206496) (lf 3408225) (lf 819747494782402600)) (node (node (lf 123708011454609) (lf 1071946878650122276) (lf 123708011454609) (lf 123708011454609)) (lf 123709085573265) (lf 107214598504502) (lf 7379562420672666271798))) (node (node (node (lf 10000343173) (lf 116009885728810) (lf 10000343173) (lf 10000343173)) (lf 11068316686594672508940) (lf 16040911015) (lf 711652307095502872)) (node (node (lf 113810124955787) (lf 801728703997820940) (lf 113810124955787) (lf 113810124955787)) (lf 34638710399027) (lf 3408159) (lf 1008908577555300380)) (node (node (lf 10330573028832560988180) (lf 8560081965106489327636) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 57729796874309) (lf 3416479) (lf 100059182383148)) (node (node (lf 10773096719422698307588) (lf 792726996932493354) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1777863) (lf 113262784872526) (lf 102262635135034))) (node (node (node (lf 7305658333200028598407) (lf 127557509644348) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719405) (lf 909417) (lf 83570937135128)) (node (node (lf 44531361882121) (lf 765688906225369100) (lf 44531361882121) (lf 44531361882121)) (lf 1423172670715166748) (lf 3424567) (lf 756691601769955358)) (node (node (lf 12550627475) (lf 10737909816) (lf 12550627475) (lf 12550627475)) (lf 1712331) (lf 123156241842204) (lf 102262634922028)) (node (node (lf 1384489) (lf 7674728333653995716650) (lf 1384489) (lf 1384489)) (lf 8120967257) (lf 7600743184681767469072) (lf 1008919574282502222))) (node (node (node (lf 110512261177481) (lf 738665109706276872) (lf 110512261177481) (lf 110512261177481)) (lf 105564995911824) (lf 1949886) (lf 900803493995544600)) (node (node (lf 114909770817677) (lf 1044912086343712780) (lf 114909770817677) (lf 114909770817677)) (lf 12819325111) (lf 3424585) (lf 819742001653530654)) (node (node (lf 105014032031887) (lf 7674611236765148987428) (lf 105014032031887) (lf 105014032031887)) (lf 1071970524325265550) (lf 123156241842220) (lf 100063611633710)) (node (node (lf 57727112224777) (lf 8560145031993947045938) (lf 57727112224777) (lf 57727112224777)) (lf 14094516378) (lf 819734300642869264) (lf 950340894765252622))))) (node (node (node (node (node (lf 155655) (lf 116008006680590) (lf 155655) (lf 155655)) (node (lf 97318121824421) (lf 1044939574134423608) (lf 97318121824421) (lf 97318121824421)) (lf 778319) (lf 79172890624016)) (node (node (lf 1138699) (lf 747672308961034248) (lf 1138699) (lf 1138699)) (lf 11289920813158002606098) (lf 794689) (lf 83570937462808)) (node (node (lf 114910844690577) (lf 765699907113009166) (lf 114910844690577) (lf 114910844690577)) (lf 35738356260921) (lf 3457359) (lf 7379562407478526738462)) (node (node (lf 855771900802154638) (lf 8560081973902582349860) (lf 855771900802154638) (lf 855771900802154638)) (lf 6510223439) (lf 102265520603182) (lf 105558753935406))) (node (node (node (lf 1089541) (lf 950352990869733412) (lf 1089541) (lf 1089541)) (lf 102266058326154) (lf 7047258181) (lf 927820696129224720)) (node (node (lf 79174300680324) (lf 1044909887320457224) (lf 79174300680324) (lf 79174300680324)) (lf 1107989974220062870) (lf 3408153) (lf 100059182366748)) (node (node (lf 3691241495) (lf 8560081961807954444302) (lf 3691241495) (lf 3691241495)) (lf 1663171) (lf 3285391) (lf 92367030157352)) (node (node (lf 8265006124671624741008) (lf 792724797640802342) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1008921229322158224) (lf 102265521111098) (lf 7379562422871689527354))) (node (node (node (lf 13221666949) (lf 1071972721200316458) (lf 13221666949) (lf 13221666949)) (lf 25841409253391) (lf 7047028777) (lf 756688303235072024)) (node (node (lf 927828394321764490) (lf 6493992581253686394892) (lf 927828394321764490) (lf 927828394321764490)) (lf 105015911211163) (lf 3195173) (lf 105561169854492)) (node (node (lf 720660063086346376) (lf 1044925284241702948) (lf 720660063086346376) (lf 720660063086346376)) (lf 128106595147913) (lf 1008913528579162128) (lf 123151745138732)) (node (node (lf 92370051022980) (lf 7010564482205951082538) (lf 92370051022980) (lf 92370051022980)) (lf 1728663) (lf 123156242038880) (lf 900825486644019264))) (node (node (node (lf 79791760605864921497911300) (lf 6493884492663606050824) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26941055115281) (lf 663601) (lf 6863008534118911098904)) (node (node (lf 10035389090457605734408) (lf 8560054939110678544396) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 35738356211759) (lf 3244349) (lf 900806791724892190)) (node (node (lf 10478164998020038606868) (lf 127554087092284) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1712269) (lf 878307491057238046) (lf 105561169854508)) (node (node (lf 31339370061863) (lf 1044931877552980016) (lf 31339370061863) (lf 31339370061863)) (lf 15101272265) (lf 79167790219280) (lf 1044909887320645640)))) (node (node (node (node (lf 1204357) (lf 950352989795991572) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 1044942872669356092) (lf 97318121808009) (lf 97318121808009)) (lf 123709622460577) (lf 79172890640400)) (node (node (lf 11476770955) (lf 7231889363602151653384) (lf 11476770955) (lf 11476770955)) (lf 1466517) (lf 3178761) (lf 900806791724777500)) (node (node (lf 10403094675) (lf 6272631653468280750094) (lf 10403094675) (lf 10403094675)) (lf 4362575929) (lf 3424597) (lf 864777997927317534)) (node (node (lf 123705863954585) (lf 90163980468260) (lf 123705863954585) (lf 123705863954585)) (lf 5436416017) (lf 837769597188259894) (lf 113257751363630))) (node (node (node (lf 4630585349) (lf 950352991003951142) (lf 4630585349) (lf 4630585349)) (lf 33538124898341) (lf 7449927719) (lf 756688302966538264)) (node (node (lf 43433863553039) (lf 6493893502061884063756) (lf 43433863553039) (lf 43433863553039)) (lf 66524279136297) (lf 3522841) (lf 123151745122332)) (node (node (lf 12282175639) (lf 936826793187835918) (lf 12282175639) (lf 12282175639)) (lf 1630279) (lf 3252619) (lf 92367030173736)) (node (node (lf 319523) (lf 91263492096038) (lf 319523) (lf 319523)) (lf 102762089264516544363790356) (lf 107215269298240) (lf 7600959380553625829434))) (node (node (node (lf 2617368583) (lf 950367285326413872) (lf 2617368583) (lf 2617368583)) (lf 61027123585063) (lf 15638249640) (lf 83565971079192)) (node (node (lf 9346855575561) (lf 7010501415318493364236) (lf 9346855575561) (lf 9346855575561)) (lf 104466155389082) (lf 3162407) (lf 109959216431132)) (node (node (lf 1269787) (lf 93469226270762) (lf 1269787) (lf 1269787)) (lf 7969930299079227113608) (lf 107212584615960) (lf 927841584031383596)) (node (node (lf 88859811084653856798556166) (lf 1044928579018096682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1108004269683425430) (lf 6198790635077291409424) (lf 1008911876090396736))) (node (node (node (lf 92918464454791) (lf 8559919828922833928200) (lf 92918464454791) (lf 92918464454791)) (lf 3288702993) (lf 2023655) (lf 8264979098121896673304)) (node (node (lf 114908697059465) (lf 8560081960708442816524) (lf 114908697059465) (lf 114908697059465)) (lf 34638576148511) (lf 3440961) (lf 819741997224280094)) (node (node (lf 10551960982613777399830) (lf 747687702123823140) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 100949364644900102929465358) (lf 10939121708) (lf 1008919572671741996)) (node (node (lf 57728185999399) (lf 1044931877553012784) (lf 57728185999399) (lf 57728185999399)) (lf 761931) (lf 79170474573840) (lf 950349690724188172)))) (node (node (node (node (lf 1335431) (lf 116009618112550) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 15101198496) (lf 837748701165731856)) (node (node (lf 11476885643) (lf 792708305234821128) (lf 11476885643) (lf 11476885643)) (lf 31339772796967) (lf 3375377) (lf 86869471903772)) (node (node (lf 46731190542357) (lf 8560036925811680657422) (lf 46731190542357) (lf 46731190542357)) (lf 106115691323553) (lf 3473751) (lf 86869472346142)) (node (node (lf 106113677861009) (lf 882795691481989156) (lf 106113677861009) (lf 106113677861009)) (lf 14027448465) (lf 1008906383028650038) (lf 7084387493895012302902))) (node (node (node (lf 4630683653) (lf 950356289807319082) (lf 4630683653) (lf 4630683653)) (lf 26941055082509) (lf 15638257831) (lf 83568521084952)) (node (node (lf 87420906365063) (lf 747685508469276684) (lf 87420906365063) (lf 87420906365063)) (lf 11511308769138242404392) (lf 3473693) (lf 8053440540)) (node (node (lf 1253401) (lf 765699907515662356) (lf 1253401) (lf 1253401)) (lf 15503843527) (lf 3539321) (lf 8265006128515753967656)) (node (node (lf 1400995) (lf 1044926379994873894) (lf 1400995) (lf 1400995)) (lf 581655) (lf 107215269593152) (lf 8265069188806141919290))) (node (node (node (lf 10134610055) (lf 14160461880) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 7449731119) (lf 927825091356885016)) (node (node (lf 44531361898505) (lf 747674507984289804) (lf 44531361898505) (lf 44531361898505)) (lf 33539064438813) (lf 3457325) (lf 123151745450012)) (node (node (lf 10671579283) (lf 96767761121328) (lf 10671579283) (lf 10671579283)) (lf 8560262142083443753096) (lf 107212585238552) (lf 864793387331960876)) (node (node (lf 1035927981128999074) (lf 1044928579018129450) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 8120901717) (lf 6862873421732043227152) (lf 109959216529480))) (node (node (node (lf 92919001325701) (lf 87970057519112) (lf 92919001325701) (lf 92919001325701)) (lf 12886352040) (lf 16577847487) (lf 864774696976515096)) (node (node (lf 88520417976457) (lf 855760899175579660) (lf 88520417976457) (lf 88520417976457)) (lf 12953575611) (lf 3342661) (lf 86869472034846)) (node (node (lf 88521357615247) (lf 765702100364902436) (lf 88521357615247) (lf 88521357615247)) (lf 131405666967695) (lf 109962102112300) (lf 123153356161068)) (node (node (lf 57727649128485) (lf 8560226095687728234544) (lf 57727649128485) (lf 57727649128485)) (lf 1728715) (lf 711647914015047696) (lf 116007872462860)))) (node (node (node (node (lf 1597579) (lf 14161281084) (lf 1597579) (lf 1597579)) (lf 32438747504683) (lf 1892547) (lf 864770298930003984)) (node (node (lf 24740957921293) (lf 74770817679368) (lf 24740957921293) (lf 24740957921293)) (lf 93696104730989123407757334) (lf 3178773) (lf 900812289282998300)) (node (node (lf 83572884127876) (lf 8560054940210190172174) (lf 83572884127876) (lf 83572884127876)) (lf 12953452704) (lf 3440993) (lf 837761893560320040)) (node (node (lf 864779649745617040) (lf 7674701308757696561188) (lf 864779649745617040) (lf 864779649745617040)) (lf 15101206729) (lf 878307492936286266) (lf 864791189650931766))) (node (node (node (lf 11074084997) (lf 950363986388828202) (lf 11074084997) (lf 11074084997)) (lf 26941189349415) (lf 16577781927) (lf 7084261376612771282968)) (node (node (lf 113810124955783) (lf 87970325921804) (lf 113810124955783) (lf 113810124955783)) (lf 34638710399019) (lf 3440927) (lf 102262634922012)) (node (node (lf 10330573028832560988168) (lf 765702107344224292) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 44535120437257) (lf 3383707) (lf 105557411610668)) (node (node (lf 10773348923201055662114) (lf 7231916403891613597738) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 2023641) (lf 123156241842260) (lf 1008908579166224442))) (node (node (node (lf 1122313) (lf 130856044576828) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 909393) (lf 837753097467314200)) (node (node (lf 44533509398541) (lf 765688906493804556) (lf 44533509398541) (lf 44533509398541)) (lf 1564735) (lf 3178809) (lf 6862945487022662680606)) (node (node (lf 12550627467) (lf 104464342564920) (lf 12550627467) (lf 12550627467)) (lf 1663173) (lf 123158389325852) (lf 900825483422728236)) (node (node (lf 26940786663461) (lf 8560172049193664806954) (lf 26940786663461) (lf 26940786663461)) (lf 6510288921) (lf 684626313834856464) (lf 123153356161108))) (node (node (node (lf 110512261243017) (lf 7231862342004387381256) (lf 110512261243017) (lf 110512261243017)) (lf 105564995911824) (lf 16510730430) (lf 900803496411463704)) (node (node (lf 114910844559501) (lf 1071933684510588940) (lf 114910844559501) (lf 114910844559501)) (lf 12819325087) (lf 3457353) (lf 7084387480700872769566)) (node (node (lf 105014031999119) (lf 8560054952304818077732) (lf 105014031999119) (lf 105014031999119)) (lf 1712209) (lf 123158389325868) (lf 864793387331960878)) (node (node (lf 31339370061833) (lf 104457765879864) (lf 31339370061833) (lf 31339370061833)) (lf 6510321749) (lf 864770297587662864) (lf 116009215311886))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1044951121556996110) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 1044939574134423612) (lf 92919941079177) (lf 92919941079177)) (lf 778271) (lf 864770297587679248)) (node (node (lf 1006739467) (lf 8560036922513145774088) (lf 1006739467) (lf 1006739467)) (lf 12550856883) (lf 3293443) (lf 1008889887468552216)) (node (node (lf 7674566190327676371080) (lf 87970460139534) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35738356260913) (lf 3539279) (lf 7600923336363444011038)) (node (node (lf 855771350710796430) (lf 801730897652367396) (lf 855771350710796430) (lf 855771350710796430)) (lf 53331750412305) (lf 107215269134382) (lf 1008911876090232878))) (node (node (node (lf 872488965) (lf 950356289404665892) (lf 872488965) (lf 872488965)) (lf 26941055131685) (lf 7047258149) (lf 1008885487811330064)) (node (node (lf 1171471) (lf 720654015100207116) (lf 1171471) (lf 1171471)) (lf 35737953558569) (lf 3424537) (lf 105557411594268)) (node (node (lf 10268893331) (lf 801718803024461838) (lf 10268893331) (lf 10268893331)) (lf 1613893) (lf 3375473) (lf 837761893560336424)) (node (node (lf 1008911880453030032) (lf 792724797909237798) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 696403) (lf 107214866939962) (lf 864793388674187322))) (node (node (node (lf 13221798021) (lf 950357389721616432) (lf 13221798021) (lf 13221798021)) (lf 61026049810471) (lf 66527500509225) (lf 6862945483724127797272)) (node (node (lf 927828394321764486) (lf 6567779557548658819084) (lf 927828394321764486) (lf 927828394321764486)) (lf 102816351084699) (lf 3227941) (lf 927851479636181020)) (node (node (lf 972861642219094152) (lf 91270203015206) (lf 972861642219094152) (lf 972861642219094152)) (lf 128106595131529) (lf 89619862323216) (lf 8053440556)) (node (node (lf 1368103) (lf 8560090984400371990570) (lf 1368103) (lf 1368103)) (lf 2023623) (lf 123158389522528) (lf 927847081992372288))) (node (node (node (lf 79791760605869319544422404) (lf 630578718649188360) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 3288703017) (lf 1657385142991847472) (lf 819738703118647320)) (node (node (lf 79724190736521) (lf 792710503989641228) (lf 79724190736521) (lf 79724190736521)) (lf 35738356211743) (lf 3277117) (lf 86867056099358)) (node (node (lf 10478164998020038606860) (lf 130852622024764) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1613965) (lf 1008913529518686238) (lf 109956800512044)) (node (node (lf 26940786663433) (lf 855780690384879664) (lf 26940786663433) (lf 26940786663433)) (lf 15101272217) (lf 79167924437008) (lf 950337596096102412)))) (node (node (node (node (lf 1335429) (lf 116008409301012) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 1044949469739221052) (lf 128104984289445) (lf 128104984289445)) (lf 15101264080) (lf 7084369458605781860368)) (node (node (lf 13624254603) (lf 7674611221371986198536) (lf 13624254603) (lf 13624254603)) (lf 1351829) (lf 3293449) (lf 927828389891653660)) (node (node (lf 12013756563) (lf 738668408241160206) (lf 12013756563) (lf 12013756563)) (lf 4362575921) (lf 3539285) (lf 900806792530427934)) (node (node (lf 106113677910161) (lf 855774093315080228) (lf 106113677910161) (lf 106113677910161)) (lf 6510223377) (lf 878304194132918326) (lf 123151745450030))) (node (node (node (lf 1409392645) (lf 950356289538883622) (lf 1409392645) (lf 1409392645)) (lf 24741897609229) (lf 16040927463) (lf 83565836730392)) (node (node (lf 43433863667727) (lf 639588116927201292) (lf 43433863667727) (lf 43433863667727)) (lf 66524279136281) (lf 3375389) (lf 8053424156)) (node (node (lf 10671546515) (lf 1044913185855340558) (lf 10671546515) (lf 10671546515)) (lf 5302198343) (lf 3424633) (lf 8264979106917989695528)) (node (node (lf 417827) (lf 1044926379994841126) (lf 417827) (lf 417827)) (lf 12544200349672429731860) (lf 1008911880586788928) (lf 900822185693216826))) (node (node (node (lf 9597689991) (lf 950373882396278832) (lf 9597689991) (lf 9597689991)) (lf 61026049777679) (lf 128108541313192) (lf 819738698689380376)) (node (node (lf 26939175854093) (lf 7231862344203410636812) (lf 26939175854093) (lf 26939175854093)) (lf 102816283967642) (lf 3211559) (lf 113255335444508)) (node (node (lf 2080612379) (lf 855777398426681386) (lf 2080612379) (lf 2080612379)) (lf 8560226109437932765320) (lf 878304192119652376) (lf 100061195714604)) (node (node (lf 88859811120682653817520134) (lf 855777391849996330) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1777753) (lf 684626311150501904) (lf 105561170018368))) (node (node (node (lf 110511187370119) (lf 720654014831771656) (lf 110511187370119) (lf 110511187370119)) (lf 4362477609) (lf 2023607) (lf 837753101628162072)) (node (node (lf 97317584773263) (lf 801717703512834060) (lf 97317584773263) (lf 97317584773263)) (lf 34638576082975) (lf 3547567) (lf 837756396002197534)) (node (node (lf 10551960982613777399822) (lf 8560036937906308562980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100949364644900102929432590) (lf 100066497314860) (lf 113257751363628)) (node (node (lf 57727112241161) (lf 1071953475719888944) (lf 57727112241161) (lf 57727112241161)) (lf 761883) (lf 79172890492944) (lf 950352989259120652)))) (node (node (node (node (lf 1597575) (lf 116009886548010) (lf 1597575) (lf 1597575)) (lf 1044931881915957412) (lf 123709555343520) (lf 837748703581650960)) (node (node (lf 13624500363) (lf 7231916385199915925512) (lf 13624500363) (lf 13624500363)) (lf 34638441930791) (lf 3440913) (lf 92361929850908)) (node (node (lf 10182728842672787832836) (lf 6494019603950962294798) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12953567408) (lf 3318163) (lf 1008893186003435550)) (node (node (lf 123705863905425) (lf 936838887815741476) (lf 123705863905425) (lf 123705863905425)) (lf 123709085573321) (lf 1008913531129298998) (lf 8264979114614571089974))) (node (node (node (lf 4630814725) (lf 950357389318963242) (lf 4630814725) (lf 4630814725)) (lf 33538393350157) (lf 16577847527) (lf 83570937004056)) (node (node (lf 113809185431687) (lf 765699906978791436) (lf 113809185431687) (lf 113809185431687)) (lf 11511308769138242289688) (lf 3522845) (lf 100063611633692)) (node (node (lf 31337759285257) (lf 87970862825492) (lf 31337759285257) (lf 31337759285257)) (lf 13893165191) (lf 3187075) (lf 864783495485456424)) (node (node (lf 1466531) (lf 1071947978161750054) (lf 1466531) (lf 1466531)) (lf 103367511432038938879508502) (lf 109964249989192) (lf 927843785873408058))) (node (node (node (lf 11208351879) (lf 116011630624828) (lf 11208351879) (lf 11208351879)) (lf 35737416622125) (lf 16040911055) (lf 83568521216024)) (node (node (lf 44533509398543) (lf 6494019602851450667020) (lf 44533509398543) (lf 44533509398543)) (lf 35738221912093) (lf 3457327) (lf 8053751836)) (node (node (lf 10671579275) (lf 96767761154096) (lf 10671579275) (lf 10671579275)) (lf 1695947) (lf 107214866432028) (lf 102260219002924)) (node (node (lf 1035920284480454790) (lf 1071950177185005610) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5973385241) (lf 7084234350616960499728) (lf 1008916275747618888))) (node (node (node (lf 92919001391241) (lf 6125057697579801018376) (lf 92919001391241) (lf 92919001391241)) (lf 11879645328) (lf 2015470) (lf 8265006119719660945432)) (node (node (lf 97316510998665) (lf 882782497342455820) (lf 97316510998665) (lf 97316510998665)) (lf 12953575607) (lf 3375433) (lf 6863008537417445982238)) (node (node (lf 105014166282395) (lf 765702100633337892) (lf 105014166282395) (lf 105014166282395)) (lf 1071971074416656582) (lf 10939433004) (lf 837769590141796398)) (node (node (lf 31338833158153) (lf 1044932977064640562) (lf 31338833158153) (lf 31338833158153)) (lf 1728667) (lf 7084306408210998558736) (lf 950373879980359692)))) (node (node (node (node (lf 1335443) (lf 116011228725310) (lf 1335443) (lf 1335443)) (lf 12483649698) (lf 1892515) (lf 8265006115321614434320)) (node (node (lf 9887652990688889487364) (lf 1044909887320424456) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 105015642841255) (lf 3195157) (lf 1008898681950502940)) (node (node (lf 1237015) (lf 792711603501269006) (lf 1237015) (lf 1237015)) (lf 565315) (lf 3473761) (lf 864783491727196200)) (node (node (lf 1008894837821472912) (lf 8560145024297365651492) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14027399313) (lf 107214866645050) (lf 864791192066850870))) (node (node (node (lf 13221568645) (lf 950367284923760682) (lf 13221568645) (lf 13221568645)) (lf 26941189349391) (lf 1908841) (lf 7600770210677578252312)) (node (node (lf 711647915559436422) (lf 87970325954572) (lf 711647915559436422) (lf 711647915559436422)) (lf 33539064487979) (lf 3473695) (lf 900825483422728220)) (node (node (lf 88520954929289) (lf 792723705108496420) (lf 88520954929289) (lf 88520954929289)) (lf 57729259970569) (lf 734170311808974864) (lf 109955994992684)) (node (node (lf 88255274378863047984037892) (lf 7674638261661448142890) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1777815) (lf 123158389325908) (lf 7600959383852160712768))) (node (node (node (lf 40133852274697) (lf 1044951125986181200) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622097) (lf 909361) (lf 864774695634190360)) (node (node (lf 44533509398537) (lf 7010528436916257636364) (lf 44533509398537) (lf 44533509398537)) (lf 35738356244535) (lf 3211577) (lf 86864505962526)) (node (node (lf 837756402512576650) (lf 104464342564924) (lf 837756402512576650) (lf 837756402512576650)) (lf 1663117) (lf 10939727900) (lf 927847081589604396)) (node (node (lf 31338833174565) (lf 8560226092389193351210) (lf 31338833174565) (lf 31338833174565)) (lf 8120901705) (lf 8264825971336519286800) (lf 116009215262728))) (node (node (node (lf 7379382255801213173892) (lf 8560027915313891016712) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1466419) (lf 991329) (lf 927825091759816728)) (node (node (lf 97317584773257) (lf 7674728317161321299980) (lf 97317584773257) (lf 97317584773257)) (lf 12819292319) (lf 3359055) (lf 837756397747126302)) (node (node (lf 720663361889681550) (lf 792723698129174564) (lf 720663361889681550) (lf 720663361889681550)) (lf 53331750412361) (lf 10939727916) (lf 102262634922030)) (node (node (lf 57728186064937) (lf 114354578489400) (lf 57728186064937) (lf 57728186064937)) (lf 6510321693) (lf 927820693310373904) (lf 950352989393338382))))) (node (node (node (node (node (lf 1106053) (lf 116009215361044) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 1071961172301299772) (lf 128104447402149) (lf 128104447402149)) (lf 1843297) (lf 79170474721296)) (node (node (lf 9597722763) (lf 6494019600652427411464) (lf 9597722763) (lf 9597722763)) (lf 837769598262853778) (lf 3318163) (lf 756691601501437980)) (node (node (lf 7674638247921714299016) (lf 87970460172302) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35738356228145) (lf 3375445) (lf 864777995511398430)) (node (node (lf 88521357598865) (lf 7010564478907416199204) (lf 88521357598865) (lf 88521357598865)) (lf 5436465169) (lf 123158389325870) (lf 105561169854510))) (node (node (node (lf 1409359877) (lf 116009483075620) (lf 1409359877) (lf 1409359877)) (lf 33538393350187) (lf 6778560549) (lf 79172890951696)) (node (node (lf 25840603766799) (lf 6051171644292049518604) (lf 25840603766799) (lf 25840603766799)) (lf 35737953558553) (lf 3473689) (lf 109955994976284)) (node (node (lf 10671562903) (lf 78069352562702) (lf 10671562903) (lf 10671562903)) (lf 11953940559313576148996) (lf 3457393) (lf 864783491727212584)) (node (node (lf 1335331) (lf 8560081975002093977638) (lf 1335331) (lf 1335331)) (lf 1728707) (lf 900827140743299136) (lf 8265006138411358617658))) (node (node (node (lf 1006706695) (lf 116010288349232) (lf 1006706695) (lf 1006706695)) (lf 61027123585067) (lf 128108608430249) (lf 7379454317788934766616)) (node (node (lf 927828394254614662) (lf 738667308461096972) (lf 927828394254614662) (lf 927828394254614662)) (lf 104466155454634) (lf 3260709) (lf 109956800512028)) (node (node (lf 972865490711134344) (lf 792727003643379754) (lf 972865490711134344) (lf 972865490711134344)) (lf 128107132035209) (lf 107212048367632) (lf 864791188308672556)) (node (node (lf 30239724216359) (lf 93462515351594) (lf 30239724216359) (lf 30239724216359)) (lf 1630359) (lf 684626310076760080) (lf 8265069192104676802624))) (node (node (node (lf 79791760605869320014209030) (lf 7231754255613330292744) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 35737416605713) (lf 2023543) (lf 7084387477402337886232)) (node (node (lf 88520417992845) (lf 792710504258076684) (lf 88520417992845) (lf 88520417992845)) (lf 35738356146207) (lf 3350935) (lf 1008893184392396830)) (node (node (lf 1302559) (lf 6494001601647080685604) (lf 1302559) (lf 1302559)) (lf 114362766885004) (lf 107212987891742) (lf 1008916274136809516)) (node (node (lf 57727649128487) (lf 882802288551755824) (lf 57727649128487) (lf 57727649128487)) (lf 14564270233) (lf 864770297587531792) (lf 950340894631034892)))) (node (node (node (node (lf 1597573) (lf 116008409333780) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 1071984262045827132) (lf 128104447385737) (lf 128104447385737)) (lf 123709555343520) (lf 819734302656217104)) (node (node (lf 10403045515) (lf 8560054936911655288840) (lf 10403045515) (lf 10403045515)) (lf 11946721428) (lf 3326217) (lf 86867055984668)) (node (node (lf 7748434236364146507923) (lf 747675607227482126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362543153) (lf 3359063) (lf 927828390294700062)) (node (node (lf 123705863954577) (lf 1044925280483213348) (lf 123705863954577) (lf 123705863954577)) (lf 14027448521) (lf 878307492667850806) (lf 8053751854))) (node (node (node (lf 2483134469) (lf 116009617260582) (lf 2483134469) (lf 2483134469)) (lf 33538124898317) (lf 16577798375) (lf 819738698689249304)) (node (node (lf 87420906365067) (lf 720657313635139596) (lf 87420906365067) (lf 87420906365067)) (lf 66524816023577) (lf 3391773) (lf 113254932529180)) (node (node (lf 10671546503) (lf 1071934784022216718) (lf 10671546503) (lf 10671546503)) (lf 13893181639) (lf 3449251) (lf 837761897721184296)) (node (node (lf 1351843) (lf 855775192826740774) (lf 1351843) (lf 1351843)) (lf 729159) (lf 1008913531800387648) (lf 8265042167208377647162))) (node (node (node (lf 10134560903) (lf 1044951123838697520) (lf 10134560903) (lf 10134560903)) (lf 91277957943850287122169870) (lf 15638003880) (lf 864774695634173976)) (node (node (lf 44531361898509) (lf 7674584201973245181964) (lf 44531361898509) (lf 44531361898509)) (lf 35738222026797) (lf 3260711) (lf 1008919572671741980)) (node (node (lf 3959660571) (lf 936842191719497770) (lf 3959660571) (lf 3959660571)) (lf 8560262138234951729288) (lf 878307490654584856) (lf 1008906378532012076)) (node (node (lf 100616656707719) (lf 882798990016872490) (lf 100616656707719) (lf 100616656707719)) (lf 6510288981) (lf 684626311284719632) (lf 1008911877701107776))) (node (node (node (lf 84122371432581) (lf 639585917903945736) (lf 84122371432581) (lf 84122371432581)) (lf 4362477585) (lf 8121032761) (lf 7379562404179991855128)) (node (node (lf 114909770817679) (lf 76969840934924) (lf 114909770817679) (lf 114909770817679)) (lf 34638307647519) (lf 3195205) (lf 864777994169073694)) (node (node (lf 10551960982613777367054) (lf 6494019616045590200356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 100949364644899552838074382) (lf 102265520603180) (lf 123151745450028)) (node (node (lf 31339370061861) (lf 7674728336952530599984) (lf 31339370061861) (lf 31339370061861)) (lf 680011) (lf 6198817656675055681552) (lf 950356287794053132)))) (node (node (node (node (lf 1204363) (lf 116010289201200) (lf 1204363) (lf 1204363)) (lf 1044928033423917192) (lf 843877) (lf 7379562399781945344016)) (node (node (lf 7453250302387237781643) (lf 7674638242969750470664) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 34638307680295) (lf 3457297) (lf 92362064068636)) (node (node (lf 10268876947) (lf 765690005736996878) (lf 10268876947) (lf 10268876947)) (lf 12953567392) (lf 3375457) (lf 92362064101416)) (node (node (lf 123708011454617) (lf 1044925280483246116) (lf 123708011454617) (lf 123708011454617)) (lf 114912858284177) (lf 100066497855542) (lf 837769594302578742))) (node (node (node (lf 9463472261) (lf 116009885696042) (lf 9463472261) (lf 9463472261)) (lf 33538124849165) (lf 16040911047) (lf 711652306961285144)) (node (node (lf 113810124972175) (lf 792721504743063564) (lf 113810124972175) (lf 113810124972175)) (lf 1531963) (lf 3359007) (lf 864793387331960860)) (node (node (lf 10330573011789929414664) (lf 936836693356052500) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1646665) (lf 3219847) (lf 1008898683561574440)) (node (node (lf 1351717) (lf 792726996664057898) (lf 1351717) (lf 1351717)) (lf 1777875) (lf 1008919579315667022) (lf 1008908577555513402))) (node (node (node (lf 13355835527) (lf 116012436029500) (lf 13355835527) (lf 13355835527)) (lf 26941189365777) (lf 16040902862) (lf 1008889885857513496)) (node (node (lf 26939175837705) (lf 6567806579146423091212) (lf 26939175837705) (lf 26939175837705)) (lf 1423172670715281452) (lf 3162419) (lf 123153356161052)) (node (node (lf 12550660251) (lf 855780696961564720) (lf 12550660251) (lf 12550660251)) (lf 1663115) (lf 107215269134364) (lf 1008908577555300396)) (node (node (lf 1035927981061849222) (lf 8560145027595900534826) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6510288969) (lf 7379382255796850196496) (lf 113257751412814))) (node (node (node (lf 110511187435657) (lf 738665109437841416) (lf 110511187435657) (lf 110511187435657)) (lf 12886352016) (lf 2015422) (lf 864774699392434200)) (node (node (lf 97317584773261) (lf 936825693676208140) (lf 97317584773261) (lf 97317584773261)) (lf 12953575583) (lf 3408201) (lf 7084369466302363254814)) (node (node (lf 105014166282383) (lf 7010528450110397169700) (lf 105014166282383) (lf 105014166282383)) (lf 936862535504150670) (lf 13086916652) (lf 864791188308672558)) (node (node (lf 57728185999397) (lf 7231979458684443410482) (lf 57728185999397) (lf 57728185999397)) (lf 1663131) (lf 79167924568080) (lf 1044951121422778380)))) (node (node (node (node (lf 1597587) (lf 116011631378500) (lf 1597587) (lf 1597587)) (lf 11476942986) (lf 1597603) (lf 864770301345923088)) (node (node (lf 9731940491) (lf 882780298319200264) (lf 9731940491) (lf 9731940491)) (lf 1107989974220161174) (lf 3293461) (lf 92367030124572)) (node (node (lf 2080579607) (lf 792711603769704462) (lf 2080579607) (lf 2080579607)) (lf 1614019) (lf 3514795) (lf 92364614238248)) (node (node (lf 1008911880453079192) (lf 765703200144965670) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 15101206673) (lf 1008908582051905594) (lf 100063611879478))) (node (node (node (lf 10000375941) (lf 950373881993625642) (lf 10000375941) (lf 10000375941)) (lf 26941189316623) (lf 8121032777) (lf 711652309645639704)) (node (node (lf 7600770206283894702214) (lf 1044923083876270092) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 34638576115755) (lf 3522847) (lf 105558753935388)) (node (node (lf 88520954912905) (lf 90170691387428) (lf 88520954912905) (lf 88520954912905)) (lf 57729796874249) (lf 864780748316999696) (lf 113254932529196)) (node (node (lf 10773348921001831055364) (lf 8560081977201117233194) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1728711) (lf 10939727956) (lf 900825484228100160))) (node (node (node (lf 40134926016521) (lf 720652915320127496) (lf 40134926016521) (lf 40134926016521)) (lf 4362477615) (lf 860241) (lf 927825091356901400)) (node (node (lf 10035389090457605750796) (lf 7231889365801174908940) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 35738356244527) (lf 3277113) (lf 819741997224263710)) (node (node (lf 33537050976269) (lf 107762877497404) (lf 33537050976269) (lf 33537050976269)) (lf 1712325) (lf 13087211548) (lf 105558753935404)) (node (node (lf 22542605918217) (lf 8781695107665167712298) (lf 22542605918217) (lf 22542605918217)) (lf 5973286937) (lf 684626316250775568) (lf 950352988990685192))) (node (node (node (lf 7379454317793767399558) (lf 6494001586253917896712) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11289668611578869858322) (lf 991297) (lf 927825094175735832)) (node (node (lf 114909770817673) (lf 8560172032700990390284) (lf 114909770817673) (lf 114909770817673)) (lf 864796144299327646) (lf 3408207) (lf 8264979101420431556638)) (node (node (lf 855771900802187414) (lf 792723698397610020) (lf 855771900802187414) (lf 855771900802187414)) (lf 5436465225) (lf 13087211564) (lf 900825483422728238)) (node (node (lf 57727649128457) (lf 127550328635448) (lf 57727649128457) (lf 57727649128457)) (lf 6241820701) (lf 79170474704912) (lf 950356287928270862))))))
set_option maxRecDepth 524288 in
private def p15424 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17421f841307221d74196834109ee288c5504aaf9532103c43d4aad82420ab42574aab8c9e0f843b14aa9823e02a409b8aa7894a2922552c32d01522a9452445098a120eb2552c4b506812a8e23682fd08f52a8608983ff07592a7e08f8529815214a254ec2fb08ed2a6e25b84bc9533193c3b1852d0d4a066c3af83ff02262a043a38121152f0ab452b4a9582e60dda545c03f01450ed61da84fb0681292e0ab8184949312ec28085288ea70d5c1b3413b82420ab409d452d90f61d4c1bd852d082528de08f814d02d128ae28b80c502d11d8652481688ea721ec1cf87528e470cb439147538a5a104c3af87610c9e0f6c51583fb0a3310243a98518946b114c1b64a2b8c9e044c3524a2187e20da239dc43903ad14b6352876310f6063c370875f0c9e047c0a683e107fe044c29684af055a1d1c39d8a83143b12e43a9ca2307591cee16d851e8a6f0f8c206452d829a1284062852c8a13142409b452f87fa2a3a296c16b0e760bbc176874714b21d4a028c051079514a62018a8a8a471014525450b87fe142a28ac3a5144110062008a1c837b109c0de4513836628d2193c1ad146d0c760f68a2a82db10140b641c983560722141c1ad05050a060d6828084ff06b413f41cb8356072a0ddc31d064d06a60d481ba86d3100c1b443ad874a0eb20b8c40502e105a6202816882df10140b7436f88060dba1b6c40306d90dae201836a837f06a40df41b9835206e2277c53709dd127629b849c898714dc26144d38a52134a24bc529092d1446297851089e714bc29644e789ce13ca246c5150919137e29184de876b144c1da45118a220ed2549c429039b06ac0e64a91824605ae202816a951f0f6c204c4010811233620288cc945f06cc5174a3d836228f2111c1b304452a3621c845686530c7c194410f8752043a0e1c1af0385075e0d881d683ab06c40ea41d38362074a10ec1b3043908860d98220850f06d4143440f87c6103a520c1b1148128c60d98a30951705a41f88368872f0cbc1cb835080ff03fc03f4a5188d62942544c32f0795103e1cd840e815f02bc0598020950f049c5084a85878e0d42541c405023e05aa27cc3ff0226058a276c47f0ee512d629784f8854b13b425a425b854a096a540c2fd0a3d0eae1d283aa94ff044c52b4939927223ac0af89ea94fb0eec23b4a7b865a0d02242c4fd09250016002851509090a7e17c829e94f3056c1ab83f894ef0e9408883ac90f71d8423e87628a771014177887a893313b424c4495894a125227ec53b09f9285e1f18a1694eb0234539c0370145087e0d9821e94e3062c3214a6f894a13aa12dc25b10ff0b8c18845278a52149a14fc285053d12be1ea84ae8e3b269c100887e8537071c14d44d58a521352251c4a30d2a1c72391c43f06811c861aa83f88e3f0e7c209471986e6030a36cc07714491a5623682f508ed190e1f284108a1f14ec28783b48a0711ac21044b78a52140a251c7190d2a128c38e8a6f0db229cc39081970c861c8c15683e10246053420284b68e2f017409d44b78e3e04e4250853b096e21ec17787168e3f044c38f4a6f8e46064423e87208e3b1c7423f872289471a5438c872309461b640918a6f14e61c841f286430e3e1c6e156853982260ffc52b44af822604e2251c69514de0eec1de83cd14e21c841f286430e3e0ffc0898a630e32190c0908723055a04e42518539095e1c740b18a110e3529c61dd8a6314e129be5378a7388fa1c8a538c72309021c72537c4110e41284617d8a1094db017409b4a6b85e2284225fc4ed097d29a61cf840e89b314bc26c4a678a36129629784a494cb0ed4250853b0a1d298e17b847694bb297425b495b87260d541b3495792b60c244ab4163829e0b440b14a61949e128a525c14d023e292c0b54081829204e203fc07f000e0202285c113074a142a52fc2850591297629d851682ab0554057817c94af0f541d28a5694b7032c0b04a5985f2147a52bc3ad02721426284853909452956179847694a7142429c84b88a170eb4285852f0962058a528c42d08e9293e29c84ae853f04ac236829e949b05345098a4b82c6292625b853b095906f601a81bc8a3f11b423b44a98a3e12a2523c0e90145291650c84489487024c1fc44e381d209da262c4e3098928d621c8a3503ad08262198209089529062198209147928fe1dd847489cb148c27244f18a2a13c229ac35d07f10cc619880208a57056c0ac802089c714ac271417b82f602f226bc35b07f112ae29a84d6891312242554a3d80aa0752265c535099528ee19183f8947306bc0e18009043d28de084827e893f0c7c0228328890f121c24f4a358022087a248c515092128ce0d78045038528c604a8220945f024410f4a2d8926031629d84b68187030c00880c49457012421481ca8447024411144fb8a5213ea514c39106aa0dda513c15500410d4e18482b0869b0d4c1dc834c8c7b029c31c80ab0c7928961f38146944714e42844a2187fe0eac0b08a1f8a1614bc2584a1d87fa058420484af0a72146250dc3e3072a103250cc32f06aa0e3c1bb4a178736103243fc87f112207ac44c4149896e14ec250414382920ef40a14a15942a1ae416786aa942b0b4416a8756942710140a688cc9423055c0bf48cd85ca21ee091816a811b022404683f890cf21ec017802910cd21ee466802510f5) (q (ReplayFast.packedGroup 6 0x1a6a2cbc43f0d35164e2c989d3132e08944f545938b26089c118897a8b27260c11589be8b2311f4358458b8b1616444e0823711ad1646115822d11d9162e4b88985045e231223dc47b132a08b447b447b845e08ac467418993a2238411b8978830309f446a827d058e11e423b846b03020eec0c485a508ae1b943b242bf81d203ec1bb418984fa0b1c23c847708d606041dd85030b46115c372859e8303062423b8695056e230421e81810f2a268415c899e831311dc23583c108f20624224844b11820c5c18a827108ae0d5450c82978b260fe20c4c189052e09f423b846b0d2a2354163847b057e0ae43a489c708de165c2cc842088f7162c2c68420871f07840f3897e83130c541c7818908f209f423b846b07820eec34a88d508f623042c88271062e115c1aa86e507f219542248a190b2705cc2c9465584fa0b1c3a48a03052615c63408796831309f418a88d508ee11e4460827d058e11ac1e083010ae21d24225844904e20c5c22b814906aa28640c483f90b27023c05e45718ade15c421045918896070c4eb899d0456281221ec1b30eaa08821c7c38f04fa11e446a82c708ee11ac1e0830108ae0c5c32a835507f205240c4815d0032006c352438f84fa0c5446a843d08ee0e3c13888b1132225dc11788cb01f6117c4cd438f88ee11ac23c845707761b9423b846b08f2115c13e88d5087a1a542c8838f0d4916460d78593052626321c7c01b0646003c18f80a306ce0e3c46e82930b3210fc2c848dd939227ec11788f091ab04bc10e48c382ba0fe2460c013002a140a21ec1b7062a10f40e2827d08ee230413a828f062e085c09f80390caa046a460c8c1139a08b447980f712b9230611b822b11ba03dc4a648b188f6070a43dc03b03851e5615e82bf135d1d9623e85a08eab006c281459f88fa167a3a6c46f11dd1d2e23789c68e931d2415f82b913a51d2650282bd13ad148620480e309321482287c3cf0a1d164e2c9859686330c642a5818d011a057429a46e587221032370c19708211b7e45a822b11611aa635d809b0c29164e23e85928d4f16942cc85750b111a0623e87948caf15e423e857c8a2314d4051815d0a22060a32ac01d003e140a288c0b708ad11ee006800f0a050fbe21c8aaa87d7010c010436b86d60fac204433585ee01c205dc3ef0a2102e605d80b9004106060eb846b087211ea097c2c70592056c10f412d897a12dc25d840501520cb428883ef06d102be0ab819c80e304b4057812d030606040978a2680d701c4035802082ff021c060415382ae060205ac335016a0dda096c153025a05fa178c2f10301020608983d5029a02022e6c123065a0bbc2e6465387a60f7433c465188220eec53143b588060cb41da464d87fe048453f45f9829a2a0a09dc3e100ba04ea2e6c0ad0aef1aa40b8408182460204548457585d2086c4e1454b8a9615dc2ba89b9046e23522bbc225046608c446d4575845608b4473454b8a9625fc461822f12dd152e2a588c1046a25d22a5c229044e2322262c3d90989152608f8081150514a609181210c8113161e983e10d0110c6218842f07950b6634183db0fb506a60d484c505b1149609081388a1f297429844a9855a1b7a154c64f06d9052627b82a9095219540a486950e9905260cc85ff142e1d941ef805d03221b942ba85770a1e1dc43aa813b029214b2287c2f30eb51426004807c895313dc15484a90d2a143a152c11f029a0f5408983ff0a120eb4283850d018a0a9452d81688a1f06442fc8637029a19340cc85cd0cb20f4c2348a170ca210fc1c5854b0a920e942878525084211ac23a84510c960984232450f880a048c06284fd0a1e05a4294832b014a28a432945f982260ffc0c885f90dbe048454b86e88bf30f5408983ff0332047c35385f90e36195c37087488e37047c38d45f982260ffc2fc8a568caf0f8c32b46a7823e0f5408983ff0d4e285c3b486e180ba1422353c1990c05195e50b840d0e920dec1c8805d0e960cb455442a9855217ee43d876e855313dc34a82a88a33010405142a98bf612a4154865708fa1962154c4f70552063435385f91566044c1ff838d0a311a9e08983ff0d4e1d3c0908a568d4f11f43a8860302420e3435342a989ee067406486e10a720aa4559c74f055a1dca154c11307fe11f43748751029a0aa42518271062a0b6c50e816a8bf317e4156860294cf09c418a4a4984c20382354ca9b06d91a9e09c8a670a611a8e25281368c5b022c10f45e385b60c52298c3fb081112a627b86ab0332178c31686a907aa1ab450b86a700ba10fc25486950d4512a61568469027612a4298847090f711f43b84763885a10823aec15105da05b2355c6ab08fa1ab23adc50308ed1d1e05481688dc3048408f85f9031a1b7a2fdc5fb0caa0f6c3b745fb87aa0f3c32b44f790f613dc1f285fb08211a9622a84208bf713dc43d86a503161b840a68405032a17ec1f28a17081a1d6c1bd83910eba0cb4054876307ba12fc233846d0e8e048c52481690a2212f41f784b706d112fe23a847708a20b6c25f836c956305340b544bf8a0a12fc0b64aaf810e028a555c05503ad14a6196852895332974204475f80ea050a0a3c075028d193e25b851c8a5b0bac0a88a9089ef21ec54c852d0bf613dc1c5840f0eb513de54c887b0ec62aac327852d0bf61a943af8aaf0eb6) (ReplayFast.packedGroup 6 0xdec1c8805d0e8a1cfc21f832d14f613d406284fd153e1b74328862788fe13da312ca590439186e07b80e902f9184e0fa81e912d5183e21685828c0f26c40ee89948bff061c54345eb831610522a1c1770a850bc60c882f08bb7049c0c58680825304a430d85db05e70bcc05745db92ba189430981290c3617fc35385db0c4e17ac16986950c1e0ab4303821d10f9257623e8626825311fc313406d825201b4512413982420ab409c430587860edc0a2430392ba0c141818958837f10940df42bb85260aea3b0c1dd037d149615385248e730e8429b471787be1c5a198c3e706620084036834a891f042408a44238216057218cc14d0ec20c621f6c2fb02ae11dc1e48a2f03090aee26584ab091e1064141406788460cf403381bb857606ea012c047004a032c03141ab88460fb40d543d982ae28bc165409d8e861ce43a283d90db90216042809c8e93012c11f81ca8e8325f44c781e712d10a6e23482ab053513be05b874887db133427781ba87b31a840a683d9015e0b6c1f6864b0e820ab42a4c1130a910fb6353847d0e850ebe089852286d705bc0b683b107d9006625e836b096e0ebc1b640138026006405e4749831e1d22096c3810259275e241861e938b120c3e4478b8152029c3c542c7870a0b1c1c289d68c9f02b44e243698c9e0da2199c33306ed27de1c180ad08a60dac0b7498d871226324fac01500360c8405e837693af13f406280a902de05b41d98a209393047c0b748f1814e23c24e2c2e702dd270e176879293830e9c51d459f836a167a4d4c05b028926861b1835d06e9195e0538656933b086c4cdc16d049e135425e43ed87da10221b5c4bd018a12dc28b836a93230b4c3d3498d87061ef24c4c2ef029a2a421d6c1130759261e5288448930b010c194477585ca1dd24bbc4c3037d0c1e53e841086070c0c183895492bb0c144ae4975816a14aa14dc12305de0a6a4b8c03f023515de1bf832d015a15da3d5c38907061eaa2bbc2ed08a615da4b7c32d14690136026802092af0ca41b3407380e604640a14953945a03823bac2e70ee9059604d8164882b0f9420a4731888210fc398494d85fe11da32fc0a70152197a479c0ad097d23c612e80de91db0f0423a433186420cc2470c46d08e9134603c8448800b001426848dd80f20d4220ec41d0891235e20d844891ab10c422448cf809a02f2225ca510895232e03c8218918b021c05e48c3814e098406f41cf877a0eec1508069039d230608f874690fb086c4e341cf839e00823cac2f308f114c617685308f03029c12b80de8b3f06bc1474495814e05b2136c007001202f2071c49501c509a613682690945165e2cf84450b2d1d96094805880d306d40d882a080cf019c0008068828f04ac0a34755850e0a3a1cac3e3072a10523a4c399082a0ee41de837707ee05f2323c441087e191a238c3e108e10b6626282d88dc30be452f46b1885a112a329c3e10ca51a9e1f286e08ca30644328447188d20ab4238469b82ae0fe2340c15702f9195e02e8a48860b255c181830512a51956138831a8bfb0c7c190841b07c60e841a4834b00f2112a2cac39d0b2911ee10581c2831311ec0c445a385860fe22c3c46d0b0d165618f832100ee0f9c1a54583884215d42c184830b6615cc210458b841a15922c3c12b0795143e17b80ae82d7143c0b5413182620a8a2c1c4210b8a15d623e847f0b5e15ce05782f305ee15be19183a7003e006c461450b87aa142a219c4330e7e029c2fe4433815a02a42fb431d800e002406341d58866080c0e1800703a906ae0d5831c8adb03dc0d0456b811608822b2c0410385156e10984a28a8703b4061453182a22a0a290c20f10f51446264848d00c113c621c81d289cf1e040548604887b132c21e448f8092073221ec04b049a10ac0e5434581e6084a18cc14d07fa0582163c517079e14c2162c439147906e601781b88577139c24741bd87ca065453441a7868a00f4194418181e603fc1b3412f825e263c4b681e910f904be09781dd03ea2212097c89d03be26b2057c1a70eb60c8c23b83c107f202bc21e82c5025d02be0d3875b064611dc1e083f9001e007c00d818107920eec34a8301015e070c144828d058e0c5c18a81bd041605140a486a708fa16542d085750b0d02be0d3875b001e006c0578317014603dc18a40af834e1d6c191847707820fe418f801f030211ac1e483bb08f21a541b3837b0576162c2a5828704a60c5c1458103015e0e4422b40af82ae052c057814500b60c6423e85470b82157c1fd83cf0136148218cc5950aca156c2a1809b01c6124c062853b0b0d0aee0d3875b08ee0eec180857f062e0524370847d0af506f6208819102b9069e0c08477077606d40d781b3034e0d942c5865706be10320d3c1a7037a299c2be818108ee11ac22584a30882160a0dec1b3036a0b1c0d7801d001a00640c0847708d60f041e484790b160c6407b8510834f11dc23582bb08960aec0d981b5035e069c0c0847708d607642d1858b0ad6261c4fb8035084e06f426484f103760cdc224456b836606d4163856f0d2a15b4174856a857706cc0da82c7035e06042b9898913ea27e44e2822b057615ba2b9c1b3035e06d40c085a30b1615f421f8573142e11f42bc45a3801a00640514583836606d416381b1135227d44fc89c5057609042c1459f8882))) (q (ReplayFast.packedGroup 6 0xbcc0cf4385829a0c7c191839f06ce02641eb84ad018a0e121ebc6eb0b810df61da85a505e206f42e283fb0b2a16d41be83d70abe0ff42048517018a106c17985b28837284c52c8598870b047c0a68169015a1622178c2f107f60ed42d2841b070a151c2a9800f0036005420785b500fa01742328567017e12ba178c2f1076a169420d8323074e107e34d819a85e30e1400a801b05e202fc1da86dd0b490bc61fd83b50b4a151c1c2841f0836154c2af82f10ace047c0a68169097a12dc50b87950b6a11443a1441f814a02a42b382f182ae0bc21c2c3b50b4a0e142328566870b151c20d85530b8a0fec1c280a9023e157c0a68a2b0a5d106e1f78547083e159c1fd80a9002a006c05f841b0b12190c0cb85b30abe053424a84bd096e115c1c3845312621d0c1cd85b4883f0ed42d2812702ae006c00a82fb018206121dac41f0836160c15b8433076912be054886c895327444de823112f1121620383ee876b0fbc1da84a908fe0adc2af85530ade2a042cc82a7024202ec2e043b5895e0adc1fd801b08360ed419b88d70b0a088422b845313be086c27b415182a215da1dac5b3076a12142a044af876a15042d9843f090b169c2fe8574876b16cc15b83fb001e00540648387090a12a42a783e10ade2a042c784690242285c46b85a700fa017421f87e3076912a615b8a710add12162ba85b288cf054446043fb8b720fec23f85a888cb055c4e043fb85e60fec2db84338ca215ba1fdc4070aea16e21f7c41f0836160a1f5c2d302c90f7648d846f122d0cbe08f832e87a728941f38a8487a320b445f43ad8722104a186c87903ca25aa17cc1dd13c5052602e83dd023e2a94237814885370f7c536414981520e04196811f154e1c5a058c46f121101b603680b109ee1bd41e9806d016213dc35383ad080e13d432882f3061a0be40a48411077611d410e83910186115c21c829a85f301b405884f70d4e0524036840f061a02c427b86a7075a194417c8391018610cc482430d87a602c427b806d061a11bc1e843d380da294450b8448861b19443538695061a1ab432c8603054a1dc21e8c06d016213dc35383ad072201b405884f70ca21a9c34a830d018610cc48480b109ee01b43538148875b01b40a48412865f0f7c02e8aa4861b1ba4254863685f31ba421f86e2853726b44948243139505ae0d881af042904b61f286e4816311fc05886e90d5a1dc40368a710cb22a043a88125854e1932058c47f0d5a1dc405882db05ca147c3a840b180da11fc058840d06f61044092851f0ea2020432c8195025a180a092c06d08fe02c4206837b0822059c1808407024a0ebc32c81950c0609bc096875108da13d413b80a705f2161c37280c30ffd04b60a6806d119a048c50b86e50ed21db41e8812d065a02a423384be824b059c23f830100da101c186830b09e2196427a81950c0609dc053891d0dca030a058c06d07760f9423b87710cb20b6c04ec4f106160eba036c29b09ee1a5404e847d0ea202742fd829b09ee11f41d683d30d56048c05782db029a05ac1bd838307120e342be857f0eda1da43018a19065e01dc1f380b10696064c03b86d900da050c09283ea87a711f428786e8875b027423e829b09ee143c374829b0bf6027423e84f70d2a1aac3a880af05b6053423e83fb079e2a4425c8a23075a196214dc48301390a66156864c849f0ff40a68a990a75027604e877282e30a9c0b8409d813a143c3134171824202ee27c8a61095d0276276847705b611d43b986e708fe13dc34a809d07de11fc27b876f07a61a543a7846902461144242875702a215ec2bc84210d4a183c21c876b015a05c425d84bd0176136426a85270ece0a6c25188cb0c0209841c38465049e11bc14c82bd124d232e13888ca87df1dcc23f84f70ede0f4c34a874f08d21b9c091809d09da11dc16d847508a212143ab81510af615e405283ef02e212ec26c829b09461a94307876b018602ec13888cb0ecd13b62bd85790a05121617984ed09ed0fb61f6843086db017419680ab07020384242836c8eeb1dd438b49d9935a07cc4d1495d8c26220a496c3b1081115264d2891f048626e2278c14d07aa15220e9c1d309e211ac23a43af87fe0eba1b8c3dd02590be6195837b05f20bf423a87590dd20dc40a888f30ed906ae19e802b03550aee08482ba91e301f4446c011014521f609a894890cf021c523447b807611ea422c845127608dc4a54845845e08b449f482d92a208bc4b1477b8452252a3bbc8bd044e22d23baca6f06211d160d281a1024e292a040c2e5054e0202291c3ff02260b8416885228e870cb41c0836c8e7f211c422829310591cf616a825506210eae08983aa8deb066438f46ed831e1c7a36ec19114d60ef436e46eb87fe044c0b046dd8322104220ac19508291a0624a8a2d11e1192e10d894a892b0b9c24a443182ae0bec16543c7883207321a1c3b9078e0efc2188211068611322fbc9d31366090c496440593b20cf4446436f8056219a05dc4bd096e12ec202832d015a02ec1b745f59462290c11044fd8c3e09843c3426984d213dc132826b0be90b7e27e85f70dea0b7c37545f785ba0b8c37644fd85c21dd2175c77b0dde0bac3bb44f58e8613f432584f5032e13dc23f874489fb1d0c3a2813309ea189c180814889eb190c325840f0e7a0f7c38f84130bee) (q (ReplayFast.packedGroup 6 0xc00081b307820f0c0368235145e00e4013821d043e0b04041880f10062164428801b005a07f40d6810910620a8411f804b00860a4c2c08004804f000c000802707ea0a24164821c804f000c00081b304a60a3c10e82850a2600e40118233046a209a011c21503de128a00dc3a7036200c2001c22900d900060018823051a021400188230aca000441c801b10660f041e1883706120a2441a80230a420814420882b05420a4c237879c8047202c0018823051220d408483f5059a00040428839003620cc41b830909ee0d9441e80330aca07641e183b70fbe051409a866705a6045433b849b08de0aec42082071055000600188230512202c41a81330002076441b8301010a006c4198003104606bc09a87df009a081410787fd105621041498043099e137c23782b2800304cc0ec8029101620d408488370602008c41582930562136c26e84cb09561274141848f083200040e64023826607640148835101620dc00d88330006208c10282070fbe2104013848f090e138401140298266000c411880b10720fd41668835106e02141e183b700da0b4c0d382931056081410387df028a21040308135005219a20d3c0031046076441b83011072006c41983270956136c159835308de04d442085210fbd04ce00188230aca021600d883310721fb4032c23500d901861df83b7069e0d841a8401b80c21f7c001882307860edc146880b0036159441c87ed02be20dc0a28135010a18aa00dc0610fbe000c411828d1016009c0ec8203041a20ac41b8841009210a400d883d067a019424584cb039a0a4c1448834803701240018823051a202c013849f066e0a24032801b106902160f48201105607544204061800611ec411404388521d2201ec3b7081900e6216802e806b03dc0d24003800620da017c3a70841000e001882b03620e9c0178843006310e4210402f88a223b2014c33d067e20f41b0883e804711bc18782b48007000c0ee8023099212340148427084a20f44208365034e1fb43ef802f009200f40318061066e04d44c2880a8053000c014803107562052018c1dd00721fb40218293106a06d4014804d107207140db8833042608c4251402980721fb4014803101e62052018c8150046010c149883505220ea41438839056e131c272803110660c2411882d68063021c0014029804600c441e80350ffa012c00180390fda132424687df010a00a406888151066021e1898276805307741e2802900c102160ee83a901920f14030880b026625c2021c839102a00e43f68023098e137c26084cb0006077418582b102660fbc405859f026a1f7c079804d0ffa012c54981c9108208fc4198313042209e201cc1b703ba010c41c8237007220d4145880b02be0c2c0d44039838a0fd41d483c1078609f415082cd010a202c01c811b027e2052042c3a902221d52021c023006220f42648491000607740e288150fbe00f401a81b7107208dc2ad83ab010a1ff2018c35f006100f606580d70ffa20541d5883280630d943f6802f03ba20fc018803d00861f7c405804901b20f12018c83f0fda1324246803108be2102018c1a706521f7c19b8049074900a609983ef1015008e01181dd0061000e0ee8003099a130c0148031884e20f41b287ed037208dc41c40298006133426180238ec2008c01480310fbe202c1fd8814800720ec14a81dd000612ac26080871526073442084170ec200d4014883d034e1f7a043c1dd000201243b081bf0fbe109c42081a71079000e41c883b052a0f041e181c5054607741fa83a905960a1c41a82b904fe0a0400183c6809b00dc1d383a9010e01321fdc3a9027e046a1f7c3a912e10f661db83f8878b077c01481350a221d8200dc2bb0915005600a801b01790dd61e2847306e90ed615781a0875705dc0768313033606841f286e50a8504b6096819a874b03640314297801e0fbc1c88413001e0fbc1c8831f06460d9c1908a29074e0054073829681bf09ac06f42eb85be0baa19ac2fb07b1019e0c68334805700ac033413987c204e21b7c3d50755016e02d836e870b0f5455042f986460be21bec095043d095e12e825709ed0be64fa800e82cb0b540b24065826a01920fdc98f03da25a20f1c1e305f21c740fe81fb11090be60f18881134607fc4d641e383c60be40f281e711390be60f1889103da278a0f1c1e303d607a444c41ef83de0be43a081e303d6260a0f7c37d13b207bc0fb89a686fb25a44b381fd12d90be60ed81e105f10dc605682e702d90abe209840d07ca066a060c2d500d9003e1c283b506fa0abc060800f07f616bc2ab89c10296100c52c858f08d2048c1b88541037a17f42a785a70b56194c19683a514ca2ab21b8c747142e0dc42d343b588fa003a06fc09b01bd0df617982af8182059c2b740c1801e0ed41be84850182106c2d085550a9a19442cd82af15021674326858c883711941be43d787922a72060c37d07ae049c00d801505f617fc0608a4a87af0df424283b514e216820a9c74502a50df61be8563070b11fc007437d876a0bcc2b042f1822226a200fc2db1561003e1da8323074e1694007869b0acd003e2af838506fa154c08f82f1063e003c191801f029a12142e2839f14d2103c1e683670b82046c2da809902261454375893709620cec351438586fa154c0b382f1076a16941fd855f070a) (ReplayFast.packedGroup 6 0x294c0d4417b94b202720a3c52304a61df2092ca81013b027433280810602049433681470c8214a4016867b05fe198423b830702a20eec0cd867f073210320a3c09d024a19b433083ff01021bb42ef8a170cf6051c33f835507221b941ec841307722a520a3c45301561d0c27f8a4f050e1962092c09d0cca15442a9808106020a0c3208a13097a12dc330802d0cf61084235847508aa19fc05dc37f04f9027604e81250df21de412984b914460e1204ec09d028e02ec3cb8153829e142a05dc11307aa04841538525017612943be84eb04be21fa0a3c2d1024a1e5a04ec2830103054c0a3808105b602740b840818a3e054c1038147010205c6241871482a72a040b88301039e0bec23c830105f605ec0a98a9d016e11ac22b417182aa081c0b88146840f120c3d041cf841e06940768152826311b417e813082f70694181415589061eea0a9ca9d05f60f24525414789061a1208bc6a50185038e149825081bf1eac3d787ab06fe1eca039c0df004601cc0718a710f1e1c4c3e6814d07ca10341bd81bd0252125425e8a170dca12dc3e9827d0fad038e01180b380e6038c3e6407388fe054a038c187028e0ee43af807502560554039811700e2073c010829d016601620a9c0df004605ec1f286430316065438381290f06029c130840d07361b943df8987018610fc13b892282670bec0a9402d805a103a06fc0df04da08fc09980df02420a9c10382810f1e097c17182830f720b4418884eb094a1bb4094871704450a06103823f01be1c4c0a688cd05ca0314274878f050201b2141c2fb08ee11e41dd846b0dca115a11fc0df047e09b623f8682847f04cc103879f047e29643dc423f847e2a04389423f8b8216fc08f88e10f1e1a943eb81510447285c3e9420788fe037a099c0df0046038e11f847f0fb5037e01187cd02f6037c3cd8673142e1efc4c3843f026613dc1038129027601741c5809b04d6038a103c0230ce607bc3838783131212ec279847082671f3450b87bf087e1e6c1f087a5040e04a409d805d0716128425380c509f614b409983410e0e1f14195839106aa28a4209885d02e60fe2103c39f0e3e10340c783bb129905ee01187cd08fa1f2a06fc0230ce608fc3e5851f14b22a0447082db0f061e9438380df02f6047c22887390f7e05443e28399081a0ee451484f7014a09644ce41ef831e28441de8a6882f7008c339812902ce066c20787bf040e1e0a099c3e100ba1c8a084c781014e042208cc1190265052605381ef1185037e0a6814f0df9008e179822300461a9c36987db0d4e1edc2de85bb00da1e34169821b043a271c210846f14a2274a011c2f304da285c011871f025210441dd8413072205241bd80df02f5052634186790a1e052431f417b8daa1b1c21f850f0529037e136802301be104c1c88411079a1c7c0948a170a1e05ec387870d0de2114402e80ab0545037e011826d0e3e04a4209839108220eec50b814d01be0ad415840df8f5a037c3e8426d85e6088c36980230f6e01b43c682d304360a2a011c2f30506285c0cc81910252008c36387ad0cf21c3406f826d0fa1037e0548467070e12f424b80df00d9008e14181910332285c011826d87220d5437283b9145209b4557895680470a0c0cc81290322008c34187130fae0e2c1ef805d01520acc1974023801e0a0c0cc81290322285c11180af130e0c4c10e806d0046140c0a486fd05221bc4169828482930ac40a482b5029a18ca158c6cd056219f215ac0a9065a0e0425f428384461b4c3db80af06260874036878d05a6086c14142b388b20a8a158c2070f110a8e1c5832d0e86140428284b509320d0423080e0852b18cc34786c7065e1b32148c6d303221a3a111c22308fa1b52145c21d12950a1e0a783ea8447088c11f806d050e0b4c05782b7043a0a12143c47d0f1d0a1610d894b06260a0e12c89b885030a9c39e427f873a0f4a13ec0ad12dd09e61bc800e84a7047c1738ab08447088c11fc48308fa1f32111c47d05e61ee2107c3d7142105261c08148822b01dc08a42078716029c32b81ef945a28da0dbc1e11101008e0d981af0362008c2c981ef042a06dc2378568840b152c25141fd938e090c49340b586aa02d20eac1d5123a090c4d141d5847608f448741cd8952075411581cc83ab07544ca41ed83260c6a0f4c9e711d208bc4dd41d58952089c4c041cd93a208944f441c985a61cb20e2c1bf038a08ac1188946838b24f4113893a837f24fc4a5822512a906e607f8218803f047c1c28507062a031400f41b7836e262c4e3822513c106de0db89b7046225ca0dbc22b044e25f20d6c00d003a046c2cf41a98f721aec1c2866c834f08fc4cf417d8442088c049817c821b04340ae417f821a14d200bc0170016028a0bdca3f0821051655182c5030504ce0c9806f028504561f383968213124c24b80c50a3a24b40b44085814e02ac23f87108107087c1be8a4280cb0bcc10e406185be0bac03082e905de1bea030c9c30ded012e23d835f093e28cc1068350807300e43c2847f0f21010e029817a807311f4241878680670b6426283cf07aa1a12018caaf000e05fa016c739033500a612182491369009e2a5806c8037224c0f689ea80070194001845d10b500160d9802e8007000c0008005101a214c11a815f03660e9c51786a1100208fc018882e800b)))) (q (q (ReplayFast.packedGroup 6 0xa40778141062a0d8c11c82f70e32006c0c580650409006e03281c3030600ec00d81ce828303bc0148239062a0c6c10c816b05ee0a5c3528141074503be0dc80290726115c21a8a5504720c6c07780ff003608cc0e741b9805208e40dc831a847310b4224845706e62862119c21d0305088e46987f3115a020c11f41f1941a228419e8a0883b7076c231845f13d5076e4f484611419075e0b6806c81ab22241168878819f062c43d801a819b035406680ce82f708a447b4145805a16b2038c321064601c206ac0d5115900a60148a2f028a00a2067c91f019e27a20a2c0850366051206ac8e701aa23da06dc0110a11033606d80cd12550376413884904661fca06cc17b01b227a406e88a081b3036406d889282f7239c06e88648037006c0bd89a4837f11ac02bc2970841000e0018848805300a402b81bf13da11644f541bf88ba1184507417b803605ea02bc057035e29442c141a9845222220bdc17b110500a602b81a9005203c40eb82710386001c004847905ee031c1aa81be8053015c0d48029007209c44588474835309dc0d4831308f106a602b8277035206bc18b82f7002a05120dfc37508e906a602b81af010a05120bbc345063505c60df806c828b140c23a407f82e205dc4aa405780ae009c1b1806d039a116c23189ec80af015c03f827103ad01fe0eb807f00da11e4072c31302d901fe13b836308f20c4c4b2845b12c1015e03f81db004e015c0a281ce80af076c013807f01ca073c0c181a905ee23140618057134107764138849044a00020edc07f03e2073e394847d0e55069e4cb88f9045a274a03fc07f049a11740d3416d908a22f203fc1cf03c208e40b6824d00fe116c111407f86860d1c03f844d085e04f20b6c831104e077442940e58346075c01381e702da03940ed41e7830600e20edc269034f076c4d241458306039c0a2418b831626941c789ea82db069c0b689a483af079c0eb8038849b26d44cc81dd1401092e125887280ff0d1c03f41e583ca21ca125c90701a62582095c00711190346068812a8493022c28c424787f2168c0498220847f090c46d423d8c0a00b42f241e7805200e20f2c8bd0196241a028c92b04862742027c04f00a1060e0c1854883b7076c4bf401b8036079c0f288a283b707740ed89e0834f05b40d3897e847324fc4a281dd12b1068e0d1802d0e6611f439a42238c0e27f2103c60b08fa18220f0c1e112ba26aa0f0c1e103be184c4c541e190f2077444d41cf839e07844ff81dd132d07fe0ff8a0b067e227a0ffc3390676228a0fec1fd13550446088890683e700044018243106107860e781eb03c2262a0f8c02903af06a41d58145828a25120d4c1d7035226d412089d483af27345038245135d073e4d9896b03ee26aa0d4c24b048e267a014c029136a267c1248910805306a40148245125d06a64ea824d1231069e0ef8892825704ac473414180f6067209ec141027a0f2a0d1c69f0d32120434e41958b221aca0c5c18b03b6079c4cb418b92d607cc4d941878c4a144a0c1c183123208ec4884183847a069a06ec0dd01ae23da0bbc17710e505f634480a90bc9000e00187f281a3034443280cd10dd034606880d7115905ee0ff81e51365014e02980be82ef03744b0417182ee068a0b6c30d03e2076c44141658876075a0b1c16309ce029c056861882c717c438280ab0ddd02a605380a90d5d0556349843f0d15054e4c5822d138d053e01b88f0828f0e4c1aa89750e4105164b28245129504c644989e90676279a095c8930196247a093c74d11f104960048124805b11fc01640e194460c94070412586ae255a040c08109f903861ff836e8183008c35f40b781e21c6204ec78b0de602ac388402d805a01ca042c321064609e2038c377001d01a653b828e805b00b41ff8301013a04ac14f806914e2190c0ca83b506f6020403880c1016e00b404e829f00d229c43218301032a0ed41bd808100e20304379846d07ca0c045388643032a0ed423a87190dca021403682770c4a086c48a40c18e021df40a6868101361d62038c46d07ca29c43218195053e01c430585f3029e285c372862102a6188a05bc2e1029e0f9420686e506f61e2c0b684b9097a293c24b816305e20382038c1bd0c2901a603480c9005a027414f830102aa2a041688277010206844aa406980d2120c3144069805a0274038812b08da01a414f83010ade11d423b845105b601b4352803904aa05c40a681550436266c05689c50fb101c6095846d00d20bf409881870306051405b800f00e10276060809d005a0f94321819503160c04092826f081a0d8c036809b04ee239a092c5450a8e17cc0a6860b142e1b9431086230a06054a088c9450486252a071c18b150d0276036848305aa027401683ff0b8617143d08715029a284c52682e5097212f40628111149e135427481650c521e4412a825b0e7a1cdc3af8075084211ac528847708ea114435284390fb2086410b80ad0a860a240718924813b00b41ff848300da0b543c883ed04aa1eec10d809d0c52026c14384b309a608e204ec06d04360fb4093818702fa252a040c25f04de182a016c14702f60274236808106020494320802d0cf611d4330866d029e15442a981530d4a19fa0a9c0ad065a0dfc25f4147813a04940bd851f05b6051c1d781530e01051e1688701028e) (q (ReplayFast.packedGroup 6 0x50c1138225104d050e424822b1049007e00f8235044e218203bc56510f60a3400a8077028602bc18988bb10be04d44574143815e066403b8a390aca005418988b5051222e415e887b051a050c17a82f303a6198c322817f0cb5066603b80150aca065c45e40779472005443d828d00da066400786a7015e0c4c2078873126a2564227813500ee20b20ccc06d045e28e400a887b0332065c438419980da08bc51c8015051a06640cb887d12650666036822f147221ec1468199028624cc4a4815f0c6a18ac15586950c5d066600a8197862602ba05ec8eb045e26fa00fc1db10c50056287806d0aca070c00482f30046001c43d869503a6112c0f18015001e060c0e4847d0d3900560f1806d0636065c0cc801f017a03440ee82d30d2e1a1c00a869e83bb1c9439780150db5076e1178886839301a40e441d78f760b4c36b40b9852e02e20eac2970eb5051e14b814680d70a5c0354067852e019a0c9c2970661046614b852a82030a5c3524021852e008203bc6470cf6110c324406f83261954036806f0d4e01dc34e82f302ee1cb203bc6a700de11f40c1406f832601bc18b86a705ea04040ec844b03a609fc03b812e820304640ec81c280ef0754034844308821f52037c1d703da01dc080806f01ea255a0ebc1ed08f6064c07a806d06fa02aa0eac1d90b2e110c36541cf931a1f041bf87c6838f080c2b241b990520fe20dac9bf11c608d44e941ab836606bc01341a9846e25ea0bec363081905b63d4802d0d7502ae42286df02d902a60be80a901561a3200fc5ef0bc2007c2e541a393c211bc4f54117942e113a00ac0a7002a11bc4028913124617d411d83dc802b20040ea85f507b9004e0098015022d062e4a989c883071cdc034869e822b18b41b3406985e6045401183cf02e20ff4203818303161a54057814d05b60b1c0d18571152212e451180690ae6140c3528474834711f43da411585e60452034c1b5035e01a20c5c47d0e01045601183cf0306062c05782db0d2a05c423e87010c2a1e5c3be81930246093c4fb831b07121ed413887b1089604520c5c183004602bc16d847d02e20f3c1fe87010cda044c50e85f88307101c0bb806c82ff071c459417187da00b428784f7080e003c1698170816b02d409540ef804603ba0bcc2210a9505de169800e828302b40a0417188fa1ea20b5c709005a1a420b2c25904ca1c9a0a2c00700761cec10c414181762a6c3ae40fb854e048416e877481df1c1c016868e81d71c0c016868a8053185c01685e8803701cc060400f801e00a402a801b08ea23840b240e583fe07c206ac1a910c9033e48c822d1219021606a88648053003c00d8475087606c404284208037003c21c81b10b05003e014800f003609ca038c1450ab100a6007801b0896033c0d1400f8036003c01484e30036003c014807101ea09da038c01b001e09dc00780290c5a03dc1b280e50281014607d82768053003c00d8277001e00a407880ed01d603ba014c00f003609dc007806d005211ec07e817102d900a60b5807101d600a402881b3043e0df400480930842255c1ec843706a1014600d803902d603ac2fb845f00a105ae007810302d605c640d808282d703ac007810102060d7c0a0c90712c6252c4a2887312be044612181aa81d7003c00d8277001e0394517820d01da075a072c02900ff10b408840438b6211f42d6400f805203940bb80e503b6003c0368029003603ac31681dd011a14d40728457028205ac2248039019a095c4d289b904822794239804302f22a2446783e700fd05ae0738170828300a4088ca4508ad0416016847f09061b5a075c1af0b0503961b1800f81ca003c014817f035e003c014845506aa04441b3400f81ca03ac00d81af06b20504007850308ee041401c80cd0306095c061884902f20fe20a0c029003611541b9802f0106079a075c029028203ac014816b02ff05dc22b416b835e00a422a895b02230c7c21040eb81ca00a41c98457086a11dc216801b007204140c180eb043104161ac8247051a000a072c02700da037404140cd819a11f44eb40cd8c3a11fc31440c78f9e00b436b401b818e006c13a801b015e03340728363062603be4b1845f12c1039606680290a1e031c216845708920d8c50c82f900261082066c0cd003601b405782f3043a0392066c01b015e0bcc10e83130a1e031c01481af08f603341b182f90d4a030c08883630626092c10340cd803600a4106847b035e01b405782f3043a0c4c28780c70ae6045c0f2820712c6088c0fe846f0c961aa2028c0511361031e014801b018e09c405780650626033407480f503c204440e740cd803602bc1898029018e01b4032816c818f09c423d8565147222c451981c314aa256c00380090016143c05786b102ba031c189810506b20fe4418885510b207cc0d587e0803703bc00d80290a1e0bcc032806d02d6033401381dd002f14d4046801702b90336032850f0aca03320b5c06d00ca0bcc28780ef003605ac01381dd013e14d4211815d02fe0a3a0b5c5651466070c4ad803b063a041a0a0c215042610b426840ef80ca01b40b580ef0036143c0b582f9028200a20bbc42d03b504f609e819c819b06bc17c8117019905ae036806502d605dc2a5416b8052006c2b9814183b606bc3b140ef8426009c0ee8a74819b060c06682068037) (ReplayFast.packedGroup 6 0x1b94016827702c6030c041807b02f2026c12c823c813b0274059816703360abc2088307076e081413b83630269031617d83c3066a292a059c02d14b20fb431d870b0dee0ab4090853901dd02760d280cd041e02740b5838d005a18ec04d80b3022603ba059c3fd151e146c25283db005a10040a586e10dee04e4385409d805a033404e8675071a00b404e867507fa0534066809b0212197204ec02d0166031404e81130f9503161ea87ca813b02cc066809d0166033404d802d02921e1204ec14d013600b4062809d0f95031608f84ad096203142528a3701a604da059c11f029a033404d83fd07b602cc0b08319080212c406986a28167044c0594043851a010c05ac027007a020a021c28d00862a2c0458089028614d2021c28d0c5a00fe04f836306ca050c0e68535021625c403781bd007e04140218021032602d40e7419d83420712097c1e10e1616c40df819d025e1f320cec00f02461e7452c818500d904be3e783cf08ee0b6c23a85b102021e1c4fb89c4803b0074097819d036e21da0cec1f903f506461068272822b0df408a40c184ee009a05bc0b70d8101ce03980b90da61204060418582da0b4c16786c282f301ec48a822f123d051612581fc826b04d40a28235045e251a0a2c77b12a904d63bb88b682571fa440b82351035049e049800907f204a400283a3024d04a61ad835f09ae00144ab412781161d4a00ec12f03ee007206ec6bb001a11f435c40b98daa00b43e640b788fa1b0a04ec02d0dd619d204bc385143e1baa043c38707161ef201ac1db0bce187c5388129006a0e1428380c50532183452c8a810c0a184429885f0809f07a4120401d83d6080443a401586c6003420980f704ed0036328806d001a0eec23586f502fa285c372844908ae1e5410e8127035e015a006c015001a00742cf86a70235005652a865100da11dc23a821d142e1bd44c380150626104c1c88363016e012e025823f009e22fa025c04b00da01861e8804f88de08aa025c06d013a241c1178902802b285c4c386f508ea2954036821d0d2a1a9c328831b0096018400a8519028a090c0d18057087211540098219013a01f4027840b00f6092c22f8461124101ee45588ad044e22a2030c1790286005a025c06d0022036c39d821900ee050c0468026807b08c406e8235046e209201ac03505e6174c2e7850f0b921a542e881230a7a00f42ee81bf142e11d42eb810102a2176201ec0690b8d00d62ea802d0b8d00ae23d828d009601042b2858b06c600d41388867076e05f42b281d9060a001424f83f3077e0ddc287819d103e201c3ee88190ff6208409a81e7005500d603d804b038e01b41fa83c107860a24150803d006a044430d82ff00c2207201ac47b051a0c1401a404b800a127c1f983670096021c08182768097021c03d8005093e0fcc1b38103012e06441c880c308f606bc03b8203038208740254097810e001424f83f3051a0fd41b38103062611ec18281af07520f0c0ce83a3030a02e40e08274810f01ec03683b70822003c10e823a80f711ec146830500f6021c04b87e9100e1f7440d881902be04d41858630812f0f0452a408788f606bc1fa8041038e219c0f2808b05120b3203dc1af00f6010407b8087025501ee002849f07ea0fcc1b3810304ee0c4c14482c880970fd41f9809703c90016025800500d9012e025806d077e0edc1a88207146611ec109807b042a09242068065034a07c2025c35f040d00161df83b7040e012c5198215088e001210ac00106ca0852109c3bf076e0e7446e420780da081c1cd839d077e0edc126824f069e11ec43d821500f600040328212849f093c106807704f5093e10a8001000a111c51c424d86c6081a121c001042b08543f982270fdd085611782291091084e0d2806d022207c2103c3bf076e0d2c290834883e30efc1db87e9103608bc11a8001102e012c23d8a2f0fba1fec06581f1041a09ea0f8c7dd103e0efc1db8821069e0cf4014411183e201041248aaf00020d943fd881f1036089c40b858b08f6071c41087dd0222204a0f8c1530c5a00020a9c2071035049e0d380c303e2033c04e812708de054a0f8c0c303e211bc04e8213045e090a0f8c1f1045e0852118c23101b9092e0da822f045227aa121c237121507a60f48229046a273a120c1e9044e237a0fec8e303fa23e2118c7ef04621faa0bdc9d102f627a211fc09d114908ee000822f0fd108e60e6845f0b2506a60d4896283e307c44774233867e0cec47f422b92b2252411788ba844b253c4b0822b1281088e4a188bf046e258a0f2c3c3077e0ea40f240cf819e084a103c22b102106a64168951117e08ac2b28942834f069c0d4822f040d08564b988d9046e271a109c8a9114e08ac456420784562342102c37d048d07fe222889883e70f6420641a3834602f60f98235045e02f423789b68347068c09382290e96274a0f9c1f311ca089c46c41f383e611bc0fec22711d507ce23788e283e3236411588c6835306a447140a9819202a204ec09d0c4617cc056860a83db1f0c01686ca83cf18f432f863883cb016401041e382320b320f0c6c302e21f3a0eec84f07f1076e30e81710bcd05fe0e7802d02fd07263d3802d0d7101ae0358218833328544c886c082ff05fc367837f0d9105fe1c483830d8904ae09580a30232022c16541438002))) (q (q (ReplayFast.packedGroup 6 0xb9c056838308a600640b7837106d60ecc1f88368805f0034032803f005a1acc025839b005200bc0a0812300c1019601f802d0d66012c03284150c6a047c017804280cb00340258167055d01860b68a590d69012e009803f005a0184349403f801a00fc30f806900961c2c0f083a10035012e006804b00721e1c229800d009600e43c380ad0d860534034837b007e187c035803307420192035c14d07fa00640b483b107660aa42044069801a012c01c803f0c3e1e1c3618013081a104c39c83bb031e00a4385832d029a0dfc479404b801a00fc30f8013073201a4361804b0e16105433b839906aa0eb420683b906ee02940738a3706ce038425c4069801a02e2025c00d007e187c27781e0807f004c006803f00c21c2a01fc00d0d861e1c01f803908a6012c0a68a1700cb00a42e6814102da29643ce403f801a032401f812d00c3285c00d404b8716010e50b8028807f00fc1d68038807f00340648787081e0204321802908a60db433b4039801a1b4401687c880670034063402f813602ea00dc013001a00a45408a71005e006c019879d0cee1b0c090838502261434244829b0dda00d2019c6ed001a29c44c38033056e019c036821d018209dc0df847500ae10e40d18565029e0862019c033005f11fc0174033801a00e401a80330d6e05c437681c8807300a41f6800d0d6e05c40e48a8102da1e4c53886670276122421f853308e100be006802d005200bc05986d7150229c435a863500ca1acc01c86ed0bd900e6006816d04ba03ec167806c805f101c0094029801a07b423f800d005e19bc01c8029037a004a01ec39f022900be00687bf001a1f0c00686bd005e00fc075871b007900fe0068039005200ce0f78012805f00343d1800d0f7e00343e1800d0d7a00bc01980eb05da0ebc169806c8067003435e8a81006500e600680390e06004c35e81ed150229c43cc866f055a048429c87be807b29643cc4039801a1efc00686bd00720a94337403980260f9400686bd02ce0324009800d00f601b2019c2990f3100be006877e8057004c50b800d089e00ac01687350e620034016806d02ca09cc021884f1272020c2b2803f035100ae34f800d08fe1a6200ac00d02fd004e01e800d00ce00ac13b8039002600541398289005e0fdc0a5828d00d20fb408280b7006601cc03080990ada03a405080970ebe012c33880ad0c750186006806d07da004c00a802b08f6019c1398289020a00cc101802f00d206fc23a847700ae070421b811900c2067c1d58764805700340098015051200bc015806900da003c01e8159020a02dc0198031017a29e403380410aca01c4035403d801a03bc036402f801a01b4009800f059a038a015c00d0026005403381bf08ea01b400783c307ea00bc000802b05120b3421c822700720a8439f821b0ae1004e006806900ce06fc23a847700da003c1be8187048e18b410f83a9001201bc01e827304ee084c03a81250206041405b811b0026057c3f4406f80da019c0df821f001211d423b821d058604041be82470c5a061c03481c3025200ac0938219030204aa034ca5100ae019e00681af03660052032c2fb03a900ce006812e80271f9c11b8808801b003400940238c5a007200bc39106aa255a009c2f30026003c03b80dd013e06bc03680570d2a143c03281bf14a215c40118069006611d4144806703ae089c21c806f017a1cfc00b409f843a0072009c21d002501de032806d00ee086c0194077801e01b4169819480cf01b40bb80690f7615c437f871b0cd500ce00985e3003a004c0008315063600cc03b81af05ee06fc02b847514a210e421b813d043100ce00e807700260c6c0078001038201b40d7806f00ce00cc0df805708ea29440808439086e086446580f307d206d40d183cb03ae047403481550d6627dc3684013832e004a025c0b11209004e00e831700ee0834138802b00da06bc17b8017037e11d400981010095007604f8015007e01b417980af05ee00740668016803b0054036803f038a027c1b1822506ca1a54179800d00de03a413880f5035a112c0e9801d00ae0d340d4818301a6037c0bb8596813f030c01fc015007e065c013403f802a0bcc00a819700da00fc00a81430a1e005a01fc06d01ee050c00a818d013e00fc29a810d051d01c60d88a7900ae07440104015802a29444c38057142e02ac059401580da00540628238802b030403680150166042408581a708fa117c038839f0311042e07b871f0155042600a80b3083a285c055c47d00e1005602b80c100da06fc23a8a51020202ac1b1836501ea03dc00a834d020a073c11240ab80ae29440368109015501d603a8216821301b406081030312117c0d340ef801e038e0cc847d03090306071806d018209dc0ce40cd82a60002060c0c106c6038c036843104ee0734066800f071a0662071c0c101c60d8c15740e381c6104c20683b7077611dc13b81750a6a009a071c2770189034e1aa83328143028415f83bf028d03161b18026818702ac03640b38b6200b42ae409d8056020a04dca9b0c9d009619d81bb004900c604d809d00620684088808d0a3209dc316819c8063055c09980c50e4200c204ec3ed0136068413b812b04ee020c09a409b813a0f94071807b881a0d8c13b8043081a00b40d5807b11da000c38c810102c61fe40af87e480f7) (ReplayFast.packedGroup 5 0x3dc4ab812506ce002c022815d003a0b0c0ea401586f600541aa81f30025005601c806706f60054206871f03e60ee41dd83bd01fa0d5c02a847506fa0a341448a8d00d60a84166810f004203b402c403980260dec29b402591fa21a4480834d0071008e3fa82370371003e4f7833d13e5001e003802300a6003c2c580510085003e007801c8047011c02e80490096008c48680cb006a001c030804700ba01240258023121a032c01a80531326265419d806e80470094007c02300a600f40074025808e08b402e802503ea271a012c04700ba012402580cf019600d41168053139e109c02d8007004a062408188448093001c5178047009601a40768844808f014c0038047115a012452080628093001c02388ad00a60124031c04301e201a2024c05d0096232446981df0092001c02388ad145e236c02988f5084e016c03188fb085609140e589770999018e034842d12b6115a023c007008e03240344047800e00d4032805d0096014c47a805b000e010c47b833b008e0294035820903b2234c031807f091610f447d4065820622f2025c053000e008c025807480bb008c032808500a6001c02e807580ea010a030c10300c101963f0808280c31c7c007405d820621ca029c053093e0ca40048055843e0072029c055004701a4003c00706ca003c0298023000d014e0038363000e15940218053088e261a029c043081a0f8c224402784d600d2003c05d00a6001c030849f004d001e003805300ca01be02a802880cb05ec098806506760352032c8f50452273a030c055000d0176025800680ab1ce40074053800e28bc083804b873e003a003c03501a228bc01a80d10096017406c8359001e0e6c1c88027026a102c1fc808f02e602fc029800700aa070c46a821880bb212406b87f2809709ac4494043869a0394014403f805203d407e806d0422088c21f801880730cf40144021804207043aa403580ee00e4236803500c2012c0a6806f0026296403288e1006600fc1bd810100ba010c1d988f2807301ec03b803500de00e40ea407b80ee012c006806c80870544021407788fe0062018ca1700250036006803080eb00340c84073801a107a038c00d010d00d6006803480a30034028406f801a14fa035c00d04e501a6006827680cb00343084061801a17c202ec00d0c31012e00685e6807f00343024039801a0bfa019c00d055d00be04480a2805b068c00cc00d007e00b401786350026006401c86b30166286c014801b0d2600cc2f68399081a040451f403384be03241c5800d02ce0b9c053819b03160e5402e8028805f004c1f280190dca00e200cc03f005a1acc025802f0066)) (q (ReplayFast.packedGroup 4 0x28a000c521077e0014000804d06ee00a400b8267044e01c442b401787ea212c426833903b9001e00b8007003615ac00e401b8026005c007836306ba05f420980330bd60edc0394017801602d4003c00f000e09240098a170052004c00780350016005c08b8020802f070400b81af00ae002c52881bf04322a3423a40078016008c0098007003e285c014801b06be013c19e89870289006e0098a17001e006c019402380260104007836306ba00bc0f9402180560064131805f03fd005629080b4801f003c0098739130d003e010836500720084079800701f2002c1a68029001e089c00a862d080a0ce419f888a802b001c005800f044e0d34014862d13ba276c19d888e801f0d3401480150046003c44b402386720cfc44a4015869a00540144021801602d400987390046004c1cf80290016006424f843f0041008e009800b007203fc2068019076e020c0d14021800e008411a801593e6005444c4021804a08cc4354015867627c2005c03100d200e4010801d08f601a408180f700160834227400b8052002c24f8014804318b404e8021000e01a40058023020600e638f80128047087c049837d0046020a010c06b00d2082c03c803e802b001c00a8025045e101200aca0d120208bc4ee400b80d2019c01c837b002a0fdc009871f0dda) (ReplayFast.packedGroup 3 0x6d0026003c003800500360884006800900221034000839b00f90006002801b002a000400580190006005c1108093146217d40ee82350fed000e0078007000a006c110800d082204fc000800b000617d200bc01b000a002c2378017046a211c2fa40178002006c00287f10be900361f183e501b5001600580010356001c00780170076007400880050512078a002c15b012202541fc800501b6004c1df80351452176c013800d01521ffa00ec21f0037005400580010059005e0058001016900560058001002a001a000c007001e00040458a728003001c01b800f006a002c033801d06c60d941ae8001011a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15424 : (runProg 6 (evenMask 217) (s15424,get4 s15424 0) p15424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h90 h92 h94 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u117 := (R u126 (R u118 (R u102 Z2768 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2780 102) 118) 126)
  have u58 := (R u122 Z2946 122)
  have u121 := (R u126 (R u122 (R u90 Z2979 90) 122) 126)
  have u124 := (R u126 (R u122 (R u90 Z2985 90) 122) 126)
  have u106 := (R u126 (R u122 (R u90 Z2991 90) 122) 126)
  have good : Claims4 f s15424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6130 u92 92),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R (R Z7738 u92 92) u94 94),Z1009,Z1009⟩,(R u45 (R u43 Z2383 43) 45),(R Z4808 u86 86)⟩,⟨⟨Z193,(R Z6796 u92 92),Z193,Z193⟩,(R Z1276 u26 26),(R u64 Z3283 64),(R Z5042 u106 106)⟩,⟨⟨Z398,Z7022,Z398,Z398⟩,Z1625,Z3683,(R Z5265 u124 124)⟩,⟨⟨(R Z774 u111 111),Z7428,(R Z774 u111 111),(R Z774 u111 111)⟩,Z2056,(R Z4375 u87 87),(R Z5544 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6274 u16 16),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1093 u86 86) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u117 117) u121 121),(R Z4873 u124 124)⟩,⟨⟨(R u102 Z286 102),(R Z6850 u94 94),(R u102 Z286 102),(R u102 Z286 102)⟩,(R Z1410 u92 92),Z3432,(R (R (R Z5088 u78 78) u86 86) u87 87)⟩,⟨⟨(R u43 Z522 43),Z7112,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u113 (R u65 Z1720 65) 113),Z3764,(R Z5322 u86 86)⟩,⟨⟨(R Z827 u78 78),Z7493,(R Z827 u78 78),(R Z827 u78 78)⟩,Z2093,Z4536,(R Z5699 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6430,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1159,(R u56 Z2646 56),(R Z4934 u124 124)⟩,⟨⟨(R Z349 u87 87),Z6933,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1503,Z3488,(R Z5152 u78 78)⟩,⟨⟨Z609,(R Z7301 u16 16),Z609,Z609⟩,Z1862,Z4012,(R (R (R Z5425 u86 86) u87 87) u106 106)⟩,⟨⟨(R u90 Z923 90),(R Z7579 u94 94),(R u90 Z923 90),(R u90 Z923 90)⟩,(R u107 Z2233 107),(R (R Z4684 u106 106) u124 124),Z5756⟩⟩,⟨⟨⟨Z162,Z6718,Z162,Z162⟩,(R u56 Z1211 56),(R u64 (R u56 Z2858 56) 64),(R (R Z4976 u87 87) u124 124)⟩,⟨⟨(R Z378 u16 16),Z6965,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1575,Z3586,(R Z5212 u86 86)⟩,⟨⟨(R Z693 u16 16),(R (R Z7364 u16 16) u94 94),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u102 Z1982 102),Z4212,(R Z5468 u86 86)⟩,⟨⟨Z993,(R (R Z7643 u92 92) u94 94),Z993,Z993⟩,(R u43 Z2252 43),(R Z4752 u78 78),(R Z5994 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6174,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1022,(R Z7776 u94 94),Z1022,Z1022⟩,(R Z2457 u16 16),(R Z4821 u87 87)⟩,⟨⟨(R u65 Z225 65),(R Z6809 u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u122 (R u90 Z1342 90) 122),Z3339,(R (R Z5059 u78 78) u87 87)⟩,⟨⟨(R u1 Z414 1),(R Z7063 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1636,Z3708,Z5272⟩,⟨⟨Z809,Z7439,Z809,Z809⟩,(R u56 Z2066 56),(R (R Z4412 u87 87) u124 124),(R (R Z5566 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6326,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1098,(R u49 Z2579 49),(R Z4895 u124 124)⟩,⟨⟨Z309,Z6888,Z309,Z309⟩,Z1421,Z3437,(R (R (R Z5096 u78 78) u86 86) u106 106)⟩,⟨⟨(R u107 Z547 107),(R Z7132 u92 92),(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z1781 u106 106) u114 114),Z3830,(R Z5335 u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7517,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 (R u107 Z2141 107) 109),Z4564,(R Z5714 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6458 u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1164,(R (R (R Z2675 u114 114) u120 120) u124 124),(R Z4949 u124 124)⟩,⟨⟨Z353,(R Z6937 u94 94),Z353,Z353⟩,(R (R Z1515 u94 94) u125 125),Z3495,(R Z5160 u78 78)⟩,⟨⟨(R Z617 u92 92),(R (R Z7322 u16 16) u92 92),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1884,(R Z4062 u86 86),(R Z5445 u86 86)⟩,⟨⟨Z957,(R Z7589 u92 92),Z957,Z957⟩,(R u107 Z2240 107),Z4734,(R Z5771 u124 124)⟩⟩,⟨⟨⟨Z167,Z6725,Z167,Z167⟩,(R u56 Z1216 56),(R u43 Z3009 43),Z5003⟩,⟨⟨Z382,Z6975,Z382,Z382⟩,Z1583,Z3614,(R (R Z5219 u86 86) u124 124)⟩,⟨⟨(R Z746 u16 16),(R Z7401 u92 92),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2018,(R Z4302 u124 124),(R (R Z5478 u86 86) u124 124)⟩,⟨⟨Z997,(R Z7654 u94 94),Z997,Z997⟩,(R (R Z2294 u106 106) u124 124),(R Z4759 u78 78),(R Z6038 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6234 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1034,(R (R (R Z2484 u110 110) u111 111) u128 128),Z4849⟩,⟨⟨(R u65 Z232 65),(R Z6819 u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1360,Z3378,(R Z5068 u78 78)⟩,⟨⟨Z459,(R Z7086 u94 94),Z459,Z459⟩,(R Z1646 u16 16),Z3719,(R Z5295 u124 124)⟩,⟨⟨Z813,(R Z7453 u94 94),Z813,Z813⟩,(R u102 Z2077 102),Z4480,(R (R Z5578 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6366 u94 94),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1106,(R u113 Z2604 113),(R Z4911 u78 78)⟩,⟨⟨Z330,(R Z6917 u16 16),Z330,Z330⟩,(R Z1434 u26 26),Z3454,(R (R Z5110 u78 78) u87 87)⟩,⟨⟨(R u107 Z557 107),Z7160,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u107 Z1819 107),Z3863,Z5373⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7533 u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u43 Z2214 43),(R Z4578 u124 124),(R Z5722 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6498 u94 94),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1173,Z2787,(R Z4957 u86 86)⟩,⟨⟨Z359,Z6941,Z359,Z359⟩,Z1522,Z3505,(R (R Z5175 u78 78) u124 124)⟩,⟨⟨(R u45 Z634 45),(R Z7327 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1888,(R Z4110 u124 124),(R (R Z5451 u86 86) u124 124)⟩,⟨⟨Z972,(R Z7599 u94 94),Z972,Z972⟩,(R u43 Z2244 43),Z4739,(R Z5796 u106 106)⟩⟩,⟨⟨⟨Z179,(R Z6766 u16 16),Z179,Z179⟩,Z1244,(R Z3076 u58 58),Z5014⟩,⟨⟨Z389,(R Z6993 u92 92),Z389,Z389⟩,Z1601,Z3639,(R (R Z5229 u87 87) u106 106)⟩,⟨⟨Z750,Z7412,Z750,Z750⟩,Z2028,(R Z4328 u86 86),(R (R (R Z5496 u86 86) u106 106) u124 124)⟩,⟨⟨Z1001,Z7668,Z1001,Z1001⟩,(R u45 Z2310 45),Z4774,(R Z6062 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6254 u16 16) u92 92),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1040 u92 92),(R u49 Z2496 49),Z4861⟩,⟨⟨Z247,Z6824,Z247,Z247⟩,Z1383,Z3399,(R Z5078 u78 78)⟩,⟨⟨(R u90 Z499 90),(R Z7098 u94 94),(R u90 Z499 90),(R u90 Z499 90)⟩,(R (R Z1675 u94 94) u128 128),Z3759,(R Z5315 u86 86)⟩,⟨⟨Z823,(R Z7458 u94 94),Z823,Z823⟩,Z2084,(R Z4504 u124 124),Z5663⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6414 u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1119 u54 54),(R u113 Z2614 113),(R Z4923 u87 87)⟩,⟨⟨Z341,(R Z6921 u16 16),Z341,Z341⟩,Z1467,Z3462,(R Z5143 u78 78)⟩,⟨⟨(R Z588 u16 16),Z7233,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1849,Z3875,(R (R Z5419 u86 86) u87 87)⟩,⟨⟨(R Z904 u26 26),(R Z7569 u94 94),(R Z904 u26 26),(R Z904 u26 26)⟩,(R u107 Z2228 107),(R Z4664 u124 124),(R (R Z5740 u106 106) u124 124)⟩⟩,⟨⟨⟨Z139,(R Z6582 u94 94),Z139,Z139⟩,(R u56 Z1205 56),(R u64 (R u56 Z2845 56) 64),(R (R Z4963 u86 86) u124 124)⟩,⟨⟨Z366,(R Z6961 u92 92),Z366,Z366⟩,(R (R Z1545 u26 26) u62 62),Z3575,(R Z5193 u86 86)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u118 (R u102 Z1972 102) 118),(R Z4170 u78 78),(R (R Z5461 u86 86) u124 124)⟩,⟨⟨Z989,Z7612,Z989,Z989⟩,(R u43 Z2248 43),Z4744,(R Z5844 u124 124)⟩⟩,⟨⟨⟨Z186,(R Z6784 u94 94),Z186,Z186⟩,(R (R Z1252 u87 87) u120 120),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z5023 u106 106)⟩,⟨⟨Z394,(R Z7004 u94 94),Z394,Z394⟩,(R u127 Z1611 127),Z3654,(R Z5255 u124 124)⟩,⟨⟨Z764,Z7417,Z764,Z764⟩,(R Z2048 u111 111),(R Z4350 u86 86),(R (R Z5529 u87 87) u124 124)⟩,⟨⟨Z1005,Z7707,Z1005,Z1005⟩,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z4801 u86 86),Z6102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6134 u94 94),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1016,(R Z7743 u92 92),Z1016,Z1016⟩,(R u45 (R u43 Z2393 43) 45),(R (R Z4810 u86 86) u124 124)⟩,⟨⟨Z194,(R Z6797 u94 94),Z194,Z194⟩,(R Z1278 u26 26),(R u64 (R u56 Z3284 56) 64),(R (R Z5044 u106 106) u124 124)⟩,⟨⟨Z399,(R Z7055 u16 16),Z399,Z399⟩,Z1626,Z3684,Z5268⟩,⟨⟨(R Z775 u111 111),Z7429,(R Z775 u111 111),(R Z775 u111 111)⟩,(R u56 Z2057 56),(R Z4378 u87 87),(R (R Z5545 u87 87) u106 106)⟩⟩,⟨⟨⟨Z35,Z6298,Z35,Z35⟩,(R (R Z1094 u87 87) u117 117),(R u49 Z2525 49),(R Z4886 u124 124)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z6851 u94 94),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R Z1411 u92 92),Z3433,(R (R Z5090 u78 78) u86 86)⟩,⟨⟨(R u43 Z531 43),Z7113,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u113 (R u65 Z1723 65) 113),Z3823,(R (R Z5324 u86 86) u124 124)⟩,⟨⟨Z828,(R Z7502 u92 92),Z828,Z828⟩,(R Z2100 u120 120),(R Z4542 u124 124),Z5708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6438,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1160,(R u56 Z2647 56),(R Z4937 u86 86)⟩,⟨⟨(R Z350 u87 87),Z6934,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1506,Z3489,(R (R Z5154 u78 78) u124 124)⟩,⟨⟨(R Z612 u92 92),(R Z7302 u16 16),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1873,Z4032,(R (R Z5426 u86 86) u87 87)⟩,⟨⟨(R (R Z932 u86 86) u114 114),Z7580,(R (R Z932 u86 86) u114 114),(R (R Z932 u86 86) u114 114)⟩,(R u107 Z2234 107),(R Z4698 u124 124),(R Z5758 u124 124)⟩⟩,⟨⟨⟨Z164,Z6719,Z164,Z164⟩,Z1213,(R u64 (R u56 Z2860 56) 64),Z4991⟩,⟨⟨(R Z379 u16 16),Z6966,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1577,Z3601,(R Z5213 u86 86)⟩,⟨⟨(R Z694 u16 16),(R (R Z7365 u16 16) u94 94),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u118 (R u102 Z1985 102) 118),Z4216,(R (R Z5470 u86 86) u124 124)⟩,⟨⟨Z994,(R Z7647 u92 92),Z994,Z994⟩,(R u107 Z2273 107),(R (R Z4753 u78 78) u86 86),Z6009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6182,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,(R Z7777 u94 94),Z1027,Z1027⟩,Z2479,(R (R Z4823 u87 87) u124 124)⟩,⟨⟨(R u65 Z226 65),Z6811,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u122 (R u90 Z1343 90) 122),Z3351,(R Z5064 u78 78)⟩,⟨⟨(R u65 Z437 65),Z7069,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u64 Z1638 64),Z3710,(R Z5274 u124 124)⟩,⟨⟨Z810,(R (R Z7444 u92 92) u94 94),Z810,Z810⟩,(R u56 Z2068 56),Z4470,(R (R Z5569 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6350,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1100,(R u49 Z2588 49),(R Z4905 u78 78)⟩,⟨⟨Z310,Z6889,Z310,Z310⟩,Z1422,Z3439,(R (R Z5097 u78 78) u86 86)⟩,⟨⟨(R u107 Z548 107),(R Z7139 u94 94),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1784,Z3854,(R (R Z5337 u87 87) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7522 u92 92) u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2177,(R Z4568 u106 106),Z5718⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6466,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1166,(R (R (R Z2676 u114 114) u120 120) u124 124),(R (R Z4952 u86 86) u87 87)⟩,⟨⟨Z354,Z6938,Z354,Z354⟩,(R (R Z1516 u94 94) u125 125),Z3498,(R (R Z5162 u78 78) u124 124)⟩,⟨⟨Z618,(R (R Z7323 u16 16) u94 94),Z618,Z618⟩,Z1885,(R Z4064 u86 86),(R Z5447 u86 86)⟩,⟨⟨Z959,(R Z7592 u92 92),Z959,Z959⟩,(R (R u107 Z2241 107) u111 111),Z4735,(R Z5774 u106 106)⟩⟩,⟨⟨⟨Z173,Z6726,Z173,Z173⟩,(R u56 Z1217 56),(R u127 (R u107 Z3042 107) 127),Z5007⟩,⟨⟨Z386,Z6977,Z386,Z386⟩,Z1584,Z3616,(R Z5223 u87 87)⟩,⟨⟨(R Z747 u16 16),(R Z7402 u94 94),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2020,(R (R Z4314 u86 86) u87 87),(R Z5489 u86 86)⟩,⟨⟨Z998,(R Z7655 u94 94),Z998,Z998⟩,(R u45 Z2299 45),(R (R Z4762 u78 78) u106 106),Z6042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6238 u16 16),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1036 u92 92),(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z4853 u106 106)⟩,⟨⟨(R u65 Z237 65),(R Z6820 u94 94),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1362,Z3392,(R (R Z5070 u78 78) u124 124)⟩,⟨⟨Z472,Z7090,Z472,Z472⟩,Z1659,Z3721,(R (R Z5300 u106 106) u124 124)⟩,⟨⟨Z820,(R Z7454 u94 94),Z820,Z820⟩,(R u102 Z2079 102),Z4494,Z5653⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6402,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1107,(R u113 Z2605 113),(R (R Z4915 u78 78) u106 106)⟩,⟨⟨Z331,(R Z6918 u16 16),Z331,Z331⟩,(R Z1435 u26 26),Z3455,(R (R (R Z5112 u78 78) u87 87) u124 124)⟩,⟨⟨Z565,(R Z7175 u16 16),Z565,Z565⟩,(R u107 Z1827 107),Z3864,Z5377⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7534 u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2223 43),(R Z4580 u124 124),Z5733⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6534 u92 92) u94 94),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1201,(R u56 Z2797 56),(R Z4959 u86 86)⟩,⟨⟨Z360,(R Z6950 u94 94),Z360,Z360⟩,Z1527,Z3531,(R (R Z5178 u78 78) u106 106)⟩,⟨⟨(R u109 Z657 109),(R (R Z7333 u16 16) u92 92),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1889,(R Z4112 u124 124),(R Z5454 u86 86)⟩,⟨⟨(R Z984 u87 87),(R Z7600 u94 94),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u43 Z2245 43),Z4740,(R (R Z5804 u106 106) u124 124)⟩⟩,⟨⟨⟨Z181,(R (R Z6770 u16 16) u94 94),Z181,Z181⟩,(R (R (R Z1249 u86 86) u87 87) u120 120),(R u127 Z3255 127),(R Z5015 u106 106)⟩,⟨⟨Z390,(R Z7001 u94 94),Z390,Z390⟩,(R u127 Z1602 127),Z3641,(R (R Z5232 u87 87) u124 124)⟩,⟨⟨Z752,(R Z7413 u92 92),Z752,Z752⟩,Z2032,(R Z4334 u86 86),(R (R Z5500 u86 86) u124 124)⟩,⟨⟨Z1002,Z7673,Z1002,Z1002⟩,(R u109 Z2322 109),(R Z4781 u124 124),(R Z6066 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6258 u16 16) u94 94),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1044,(R u113 Z2513 113),(R Z4862 u106 106)⟩,⟨⟨Z261,(R (R Z6839 u92 92) u94 94),Z261,Z261⟩,Z1385,Z3412,(R Z5079 u78 78)⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z7102,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,(R (R (R Z1677 u92 92) u94 94) u128 128),Z3760,(R Z5316 u86 86)⟩,⟨⟨(R Z824 u78 78),Z7462,(R Z824 u78 78),(R Z824 u78 78)⟩,(R u102 Z2086 102),Z4516,(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6418,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1149,(R u113 Z2616 113),Z4927⟩,⟨⟨Z344,(R (R Z6922 u16 16) u92 92),Z344,Z344⟩,Z1468,Z3463,(R (R Z5145 u78 78) u124 124)⟩,⟨⟨(R Z590 u16 16),(R Z7294 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1850,Z3881,(R (R Z5421 u86 86) u87 87)⟩,⟨⟨(R Z905 u26 26),Z7571,(R Z905 u26 26),(R Z905 u26 26)⟩,(R u107 Z2229 107),(R Z4674 u106 106),(R Z5744 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z6590 u94 94),Z141,Z141⟩,Z1206,(R u64 (R u56 Z2848 56) 64),(R Z4968 u87 87)⟩,⟨⟨Z369,(R Z6962 u94 94),Z369,Z369⟩,Z1572,Z3581,Z5197⟩,⟨⟨(R u109 Z664 109),(R (R Z7354 u16 16) u92 92),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u118 (R u102 Z1975 102) 118),(R Z4172 u78 78),(R Z5464 u86 86)⟩,⟨⟨Z990,Z7613,Z990,Z990⟩,(R u43 Z2249 43),(R Z4745 u106 106),(R (R Z5854 u106 106) u124 124)⟩⟩,⟨⟨⟨Z187,Z6786,Z187,Z187⟩,(R (R Z1253 u86 86) u120 120),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z5026 u124 124)⟩,⟨⟨Z395,(R Z7006 u94 94),Z395,Z395⟩,(R u127 Z1614 127),Z3656,Z5258⟩,⟨⟨Z767,Z7418,Z767,Z767⟩,Z2049,(R Z4352 u86 86),(R Z5532 u87 87)⟩,⟨⟨Z1006,(R (R Z7733 u92 92) u94 94),Z1006,Z1006⟩,(R u45 Z2330 45),(R Z4803 u86 86),(R Z6106 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6150,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(R Z7771 u94 94),Z1018,Z1018⟩,(R u45 (R u43 Z2395 43) 45),(R Z4816 u87 87)⟩,⟨⟨(R u1 Z195 1),Z6801,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u90 Z1281 90),Z3325,(R Z5048 u124 124)⟩,⟨⟨Z401,(R (R Z7058 u16 16) u92 92),Z401,Z401⟩,Z1627,Z3688,Z5270⟩,⟨⟨(R Z776 u111 111),(R Z7435 u94 94),(R Z776 u111 111),(R Z776 u111 111)⟩,Z2058,(R Z4384 u87 87),(R Z5546 u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6302,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1096,(R u49 Z2526 49),(R Z4889 u106 106)⟩,⟨⟨Z300,(R Z6885 u16 16),Z300,Z300⟩,Z1418,Z3434,(R (R Z5092 u78 78) u86 86)⟩,⟨⟨(R u107 Z542 107),(R Z7119 u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1731,Z3826,(R Z5329 u87 87)⟩,⟨⟨(R Z829 u78 78),(R Z7503 u94 94),(R Z829 u78 78),(R Z829 u78 78)⟩,(R u45 (R u43 Z2103 43) 45),(R Z4544 u124 124),(R Z5711 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6450,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1161,Z2648,Z4941⟩,⟨⟨(R Z351 u87 87),Z6935,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1509,Z3491,(R Z5158 u78 78)⟩,⟨⟨(R Z615 u92 92),(R (R Z7311 u16 16) u94 94),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1879,(R Z4038 u124 124),(R (R (R Z5428 u86 86) u87 87) u124 124)⟩,⟨⟨Z936,Z7583,Z936,Z936⟩,(R u107 Z2238 107),(R Z4700 u124 124),(R Z5768 u106 106)⟩⟩,⟨⟨⟨Z165,(R Z6722 u94 94),Z165,Z165⟩,(R u56 Z1214 56),(R u56 (R Z2863 u54 54) 56),(R Z4999 u124 124)⟩,⟨⟨Z380,(R Z6972 u92 92),Z380,Z380⟩,Z1578,Z3602,(R (R Z5216 u86 86) u106 106)⟩,⟨⟨(R Z695 u16 16),(R (R Z7367 u16 16) u94 94),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u118 (R u102 Z1988 102) 118),Z4236,(R (R Z5475 u86 86) u106 106)⟩,⟨⟨Z995,(R Z7652 u94 94),Z995,Z995⟩,(R u107 Z2275 107),(R (R Z4754 u78 78) u87 87),Z6030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6194 u92 92),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1028,(R Z7782 u94 94),Z1028,Z1028⟩,(R (R (R Z2482 u110 110) u111 111) u128 128),Z4839⟩,⟨⟨(R u65 Z227 65),Z6812,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u122 (R u90 Z1353 90) 122),Z3357,(R Z5066 u78 78)⟩,⟨⟨(R u65 Z449 65),(R Z7073 u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u64 Z1640 64),Z3715,(R Z5279 u106 106)⟩,⟨⟨Z811,(R Z7445 u92 92),Z811,Z811⟩,(R u56 Z2069 56),Z4472,(R (R Z5572 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6354,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1101,(R u113 Z2602 113),(R (R Z4906 u78 78) u86 86)⟩,⟨⟨Z320,(R Z6892 u94 94),Z320,Z320⟩,Z1423,Z3451,(R (R (R Z5099 u78 78) u86 86) u124 124)⟩,⟨⟨(R u107 Z551 107),(R Z7140 u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u43 Z1789 43),Z3860,Z5368⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7526 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2178 u58 58),Z4570,(R Z5719 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6470,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,(R (R Z2677 u114 114) u120 120),(R Z4954 u86 86)⟩,⟨⟨Z356,Z6939,Z356,Z356⟩,(R (R Z1517 u94 94) u125 125),Z3500,(R (R Z5172 u78 78) u106 106)⟩,⟨⟨(R u45 Z622 45),(R Z7324 u16 16),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1886,Z4080,(R (R Z5448 u86 86) u106 106)⟩,⟨⟨Z960,(R Z7597 u94 94),Z960,Z960⟩,Z2242,(R Z4736 u86 86),(R (R Z5776 u106 106) u124 124)⟩⟩,⟨⟨⟨Z176,(R Z6732 u16 16),Z176,Z176⟩,(R u56 Z1219 56),(R u127 (R u107 Z3044 107) 127),(R Z5009 u124 124)⟩,⟨⟨Z387,(R Z6983 u94 94),Z387,Z387⟩,Z1586,Z3620,(R Z5224 u87 87)⟩,⟨⟨(R Z748 u16 16),Z7406,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2021,(R Z4322 u86 86),(R (R Z5491 u86 86) u124 124)⟩,⟨⟨Z999,(R Z7657 u94 94),Z999,Z999⟩,(R u45 Z2301 45),(R (R Z4765 u78 78) u124 124),Z6050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6242 u16 16),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u92 92),(R (R Z2486 u111 111) u128 128),(R Z4856 u124 124)⟩,⟨⟨(R u65 Z239 65),Z6822,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1365,Z3394,(R (R Z5073 u78 78) u86 86)⟩,⟨⟨(R Z480 u26 26),Z7095,(R Z480 u26 26),(R Z480 u26 26)⟩,(R (R (R Z1673 u92 92) u94 94) u128 128),Z3756,(R Z5304 u124 124)⟩,⟨⟨Z821,(R Z7455 u94 94),Z821,Z821⟩,Z2080,Z4496,Z5658⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6406,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1109,(R u113 Z2612 113),(R (R Z4918 u78 78) u124 124)⟩,⟨⟨Z333,(R Z6919 u16 16),Z333,Z333⟩,(R Z1439 u26 26),Z3458,(R (R Z5135 u78 78) u124 124)⟩,⟨⟨Z579,(R (R Z7179 u16 16) u94 94),Z579,Z579⟩,(R u107 Z1828 107),Z3866,(R Z5379 u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7536 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2225 43),(R Z4612 u124 124),(R Z5735 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6574 u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1203,(R u127 Z2830 127),(R (R Z4960 u86 86) u106 106)⟩,⟨⟨Z363,Z6959,Z363,Z363⟩,Z1533,Z3540,(R (R (R Z5180 u78 78) u106 106) u124 124)⟩,⟨⟨(R u109 Z659 109),(R (R Z7334 u16 16) u94 94),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u109 (R u102 Z1918 102) 109),(R Z4148 u78 78),(R (R Z5458 u86 86) u106 106)⟩,⟨⟨(R Z985 u87 87),(R Z7602 u94 94),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u43 Z2246 43),Z4741,(R Z5808 u124 124)⟩⟩,⟨⟨⟨Z184,Z6779,Z184,Z184⟩,(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z5016⟩,⟨⟨Z391,(R Z7002 u94 94),Z391,Z391⟩,(R u127 Z1605 127),Z3652,Z5247⟩,⟨⟨Z753,(R Z7414 u94 94),Z753,Z753⟩,(R Z2043 u111 111),(R (R Z4346 u86 86) u106 106),(R Z5521 u87 87)⟩,⟨⟨Z1003,(R Z7700 u94 94),Z1003,Z1003⟩,(R u109 Z2324 109),Z4789,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6262 u16 16),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1090 u86 86) u87 87) u117 117),(R u113 Z2514 113),Z4863⟩,⟨⟨(R Z270 u38 38),(R Z6843 u92 92),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1397,Z3413,(R Z5083 u78 78)⟩,⟨⟨Z512,(R Z7108 u92 92),Z512,Z512⟩,(R u49 (R u1 Z1688 1) 49),Z3761,(R Z5317 u86 86)⟩,⟨⟨(R Z825 u78 78),Z7463,(R Z825 u78 78),(R Z825 u78 78)⟩,(R u102 Z2088 102),(R Z4532 u106 106),(R Z5669 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6422,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1151,Z2628,Z4930⟩,⟨⟨(R Z347 u87 87),(R (R Z6923 u16 16) u94 94),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1471,Z3464,(R Z5148 u78 78)⟩,⟨⟨Z596,(R Z7295 u16 16),Z596,Z596⟩,Z1853,Z3974,(R (R Z5422 u86 86) u87 87)⟩,⟨⟨Z906,Z7572,Z906,Z906⟩,(R u107 Z2230 107),(R Z4676 u106 106),Z5754⟩⟩,⟨⟨⟨Z159,Z6654,Z159,Z159⟩,Z1209,(R u64 (R u56 Z2849 56) 64),(R Z4969 u87 87)⟩,⟨⟨Z372,Z6963,Z372,Z372⟩,Z1573,Z3582,(R (R Z5208 u86 86) u87 87)⟩,⟨⟨(R Z665 u78 78),(R (R Z7362 u16 16) u94 94),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u118 (R u102 Z1979 102) 118),(R (R Z4178 u78 78) u124 124),(R Z5466 u86 86)⟩,⟨⟨Z991,Z7618,Z991,Z991⟩,(R u43 Z2250 43),Z4746,(R Z5966 u16 16)⟩⟩,⟨⟨⟨Z189,Z6788,Z189,Z189⟩,Z1254,(R u64 (R u56 Z3281 56) 64),(R Z5036 u106 106)⟩,⟨⟨Z396,Z7016,Z396,Z396⟩,(R u127 Z1617 127),Z3680,(R Z5262 u106 106)⟩,⟨⟨(R Z772 u111 111),(R Z7424 u92 92),(R Z772 u111 111),(R Z772 u111 111)⟩,Z2054,(R (R Z4358 u86 86) u124 124),(R (R Z5539 u87 87) u124 124)⟩,⟨⟨Z1007,(R (R Z7735 u92 92) u94 94),Z1007,Z1007⟩,(R u45 Z2333 45),(R Z4806 u86 86),Z6118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6170 u16 16),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,(R Z7773 u94 94),Z1019,Z1019⟩,Z2435,(R (R Z4820 u87 87) u106 106)⟩,⟨⟨(R u65 Z221 65),Z6806,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1306 u121 121),Z3326,(R Z5057 u78 78)⟩,⟨⟨Z402,(R (R Z7059 u16 16) u94 94),Z402,Z402⟩,Z1630,Z3707,(R Z5271 u106 106)⟩,⟨⟨Z808,Z7436,Z808,Z808⟩,(R u56 Z2059 56),(R Z4404 u87 87),(R (R Z5548 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6314 u94 94),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1097,(R u49 Z2532 49),(R (R Z4891 u106 106) u124 124)⟩,⟨⟨Z308,Z6886,Z308,Z308⟩,Z1419,Z3436,(R (R Z5093 u78 78) u86 86)⟩,⟨⟨(R u107 Z545 107),(R (R Z7128 u92 92) u94 94),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1754 u38 38),Z3829,(R Z5330 u87 87)⟩,⟨⟨Z830,Z7507,Z830,Z830⟩,(R u109 (R u107 Z2139 107) 109),Z4556,Z5712⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6454 u92 92),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1163,Z2664,Z4943⟩,⟨⟨(R Z352 u87 87),(R Z6936 u92 92),(R Z352 u87 87),(R Z352 u87 87)⟩,(R (R Z1514 u94 94) u125 125),Z3493,(R (R Z5159 u78 78) u106 106)⟩,⟨⟨(R Z616 u92 92),(R Z7320 u16 16),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1882,(R Z4040 u124 124),(R Z5444 u86 86)⟩,⟨⟨Z941,(R (R Z7588 u92 92) u94 94),Z941,Z941⟩,(R u107 Z2239 107),(R Z4733 u78 78),Z5769⟩⟩,⟨⟨⟨Z166,Z6724,Z166,Z166⟩,Z1215,Z2999,Z5002⟩,⟨⟨Z381,(R Z6973 u94 94),Z381,Z381⟩,Z1580,Z3613,(R Z5217 u86 86)⟩,⟨⟨Z724,Z7399,Z724,Z724⟩,(R (R u102 Z1991 102) u110 110),(R Z4244 u124 124),(R Z5476 u86 86)⟩,⟨⟨Z996,(R Z7653 u94 94),Z996,Z996⟩,(R u107 Z2277 107),(R Z4758 u78 78),Z6034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6198 u94 94),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,(R Z7788 u94 94),Z1031,Z1031⟩,(R (R Z2483 u110 110) u111 111),(R Z4843 u106 106)⟩,⟨⟨(R u65 Z231 65),Z6813,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R u90 Z1354 90) u92 92) u94 94),Z3359,(R (R Z5067 u78 78) u106 106)⟩,⟨⟨Z455,(R Z7085 u92 92),Z455,Z455⟩,(R u64 Z1643 64),Z3716,(R Z5292 u106 106)⟩,⟨⟨Z812,(R Z7448 u92 92),Z812,Z812⟩,(R u102 Z2076 102),Z4476,(R (R (R Z5574 u87 87) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6362 u92 92),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1103,(R u113 Z2603 113),(R Z4909 u78 78)⟩,⟨⟨Z328,(R Z6901 u16 16),Z328,Z328⟩,Z1432,Z3452,(R (R Z5108 u78 78) u87 87)⟩,⟨⟨(R u107 Z556 107),(R Z7142 u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u107 Z1815 107),Z3861,(R Z5370 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7531 u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u43 Z2212 43),Z4572,Z5720⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6474,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1172,(R (R (R Z2680 u114 114) u120 120) u124 124),(R Z4956 u86 86)⟩,⟨⟨Z357,Z6940,Z357,Z357⟩,Z1521,Z3503,(R Z5173 u78 78)⟩,⟨⟨(R u45 Z628 45),(R Z7326 u16 16),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1887,Z4084,(R Z5449 u86 86)⟩,⟨⟨Z970,(R Z7598 u94 94),Z970,Z970⟩,(R u43 Z2243 43),(R Z4737 u87 87),(R Z5780 u124 124)⟩⟩,⟨⟨⟨Z178,(R Z6739 u94 94),Z178,Z178⟩,(R u56 Z1221 56),(R u64 Z3070 64),Z5012⟩,⟨⟨Z388,(R (R Z6992 u92 92) u94 94),Z388,Z388⟩,Z1589,Z3633,(R Z5225 u87 87)⟩,⟨⟨(R Z749 u16 16),Z7411,(R Z749 u16 16),(R Z749 u16 16)⟩,Z2022,(R Z4326 u86 86),(R (R Z5494 u86 86) u106 106)⟩,⟨⟨Z1000,Z7667,Z1000,Z1000⟩,(R u45 Z2306 45),Z4768,Z6054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6246 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1039 u92 92),(R u49 Z2490 49),Z4859⟩,⟨⟨Z244,Z6823,Z244,Z244⟩,Z1371,Z3395,(R (R Z5074 u78 78) u87 87)⟩,⟨⟨(R u90 Z488 90),(R Z7097 u92 92),(R u90 Z488 90),(R u90 Z488 90)⟩,(R (R (R Z1674 u92 92) u94 94) u128 128),Z3758,(R (R Z5313 u86 86) u87 87)⟩,⟨⟨Z822,(R Z7456 u94 94),Z822,Z822⟩,Z2082,(R Z4502 u124 124),(R Z5660 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6410 u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1112,(R u113 Z2613 113),(R Z4922 u86 86)⟩,⟨⟨Z335,(R Z6920 u16 16),Z335,Z335⟩,Z1466,Z3460,(R Z5138 u78 78)⟩,⟨⟨(R Z587 u16 16),(R Z7182 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1837,Z3868,(R Z5409 u124 124)⟩,⟨⟨Z883,(R Z7568 u92 92),Z883,Z883⟩,(R u107 Z2226 107),Z4656,(R Z5738 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6578 u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1204,(R (R (R Z2836 u87 87) u117 117) u120 120),(R Z4961 u86 86)⟩,⟨⟨Z365,Z6960,Z365,Z365⟩,(R (R Z1541 u26 26) u62 62),Z3553,(R (R Z5184 u78 78) u124 124)⟩,⟨⟨(R u109 Z660 109),(R Z7335 u16 16),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u109 (R u102 Z1925 102) 109),(R Z4152 u78 78),(R Z5459 u86 86)⟩,⟨⟨(R Z988 u87 87),Z7607,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u43 Z2247 43),Z4742,(R (R Z5840 u106 106) u124 124)⟩⟩,⟨⟨⟨Z185,(R Z6783 u92 92),Z185,Z185⟩,(R (R (R Z1251 u86 86) u87 87) u120 120),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z5018 u124 124)⟩,⟨⟨Z393,(R Z7003 u94 94),Z393,Z393⟩,(R u127 Z1608 127),Z3653,Z5248⟩,⟨⟨Z758,Z7415,Z758,Z758⟩,(R Z2044 u111 111),(R (R Z4348 u86 86) u106 106),(R Z5522 u87 87)⟩,⟨⟨Z1004,Z7705,Z1004,Z1004⟩,(R u109 Z2326 109),(R (R Z4799 u86 86) u87 87),Z6082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6266 u16 16),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1091 u86 86) u87 87) u117 117),(R u113 Z2520 113),(R Z4865 u124 124)⟩,⟨⟨(R u102 Z277 102),(R Z6849 u94 94),(R u102 Z277 102),(R u102 Z277 102)⟩,(R Z1409 u92 92),Z3418,(R (R Z5085 u78 78) u124 124)⟩,⟨⟨(R u43 Z519 43),(R Z7109 u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u113 (R u65 Z1714 65) 113),Z3763,(R (R Z5321 u86 86) u106 106)⟩,⟨⟨(R Z826 u78 78),(R Z7492 u94 94),(R Z826 u78 78),(R Z826 u78 78)⟩,(R u102 Z2090 102),Z4534,(R (R Z5695 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6426,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1154,(R u56 Z2645 56),(R Z4931 u106 106)⟩,⟨⟨Z348,(R Z6927 u16 16),Z348,Z348⟩,Z1477,Z3467,(R (R Z5151 u78 78) u106 106)⟩,⟨⟨Z602,(R (R Z7298 u16 16) u94 94),Z602,Z602⟩,Z1856,Z4010,(R (R Z5424 u86 86) u87 87)⟩,⟨⟨(R Z907 u26 26),Z7573,(R Z907 u26 26),(R Z907 u26 26)⟩,(R u107 Z2232 107),(R (R Z4682 u106 106) u124 124),(R Z5755 u106 106)⟩⟩,⟨⟨⟨Z160,(R Z6715 u16 16),Z160,Z160⟩,(R u56 Z1210 56),(R u64 (R u56 Z2857 56) 64),(R Z4972 u87 87)⟩,⟨⟨(R Z377 u16 16),Z6964,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1574,Z3585,(R Z5210 u86 86)⟩,⟨⟨Z688,(R (R Z7363 u16 16) u94 94),Z688,Z688⟩,(R u118 (R u102 Z1981 102) 118),(R (R Z4180 u78 78) u124 124),(R (R Z5467 u86 86) u106 106)⟩,⟨⟨Z992,Z7624,Z992,Z992⟩,(R u43 Z2251 43),(R Z4748 u124 124),Z5978⟩⟩,⟨⟨⟨Z192,Z6794,Z192,Z192⟩,(R Z1275 u26 26),(R u64 (R u56 Z3282 56) 64),(R Z5039 u124 124)⟩,⟨⟨Z397,Z7017,Z397,Z397⟩,(R Z1619 u87 87),Z3682,Z5263⟩,⟨⟨(R Z773 u111 111),(R Z7425 u94 94),(R Z773 u111 111),(R Z773 u111 111)⟩,(R u56 Z2055 56),(R (R Z4360 u86 86) u124 124),(R Z5542 u87 87)⟩,⟨⟨Z1008,(R (R Z7736 u92 92) u94 94),Z1008,Z1008⟩,(R u45 Z2336 45),(R (R Z4807 u86 86) u106 106),Z6122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15424 ok15424)
