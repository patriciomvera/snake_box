import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s31449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 57349) (lf 57349)) (node (lf 6509764625) (lf 139648580960286) (lf 6509764625) (lf 6509764625)) (node (lf 614467) (lf 6494019602851450667020) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 130857453863016) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605869320014209028) (lf 3424599) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 131954818023496) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 801722102901522452) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114718443)) (node (node (lf 113810124972175) (lf 13087473688) (lf 113810124972175) (lf 113810124972175)) (node (lf 63225878470707) (lf 14966620196) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632900) (lf 1153011673150914596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089207)) (node (node (lf 954862087250813074) (lf 8855337954478412857360) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499317) (lf 6493992579054663139336) (lf 1499317) (lf 1499317)) (node (lf 1810587) (lf 1044931877553176624) (lf 1810587) (lf 1810587)) (lf 141304358953199))) (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 17046683688) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 107761535320076) (lf 117111747289221) (lf 117111747289221)) (lf 7449944167)) (node (node (lf 2885804043) (lf 3228003) (lf 2885804043) (lf 2885804043)) (node (lf 6936768500368374268044) (lf 138552693194836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120960038027404) (lf 127553281785876) (lf 120960038027404) (lf 120960038027404)) (lf 13577380161132323209296)) (node (node (lf 3288473615) (lf 13087637548) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834773) (lf 96762593935408) (lf 33538661834773) (lf 33538661834773)) (node (lf 974931) (lf 6936777503711955402790) (lf 974931) (lf 974931)) (lf 2105577)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 8560054936911655288840) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369941) (lf 9002857882564526833714) (lf 8389369941) (lf 8389369941)) (lf 17249067233))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 139649520484396) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 97866064740366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 108807456308923179341512744)) (node (node (lf 42334217805837) (lf 3506545) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819194023) (lf 9298239989218691383372) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 8560054952304818077732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852679219)) (node (node (lf 79724123619464) (lf 15033172035) (lf 79724123619464) (lf 79724123619464)) (node (lf 103915996995749) (lf 1098994320172548156) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023575) (lf 1153012772662542374) (lf 2023575) (lf 2023575)) (lf 17114816747)) (node (node (lf 12550660251) (lf 12080021532) (lf 12550660251) (lf 12550660251)) (node (lf 68723570860061) (lf 9445579717244617195528) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 8560172059089269456956) (lf 1843423) (lf 1843423)) (lf 3227913))) (node (node (node (lf 11208302727) (lf 3490125) (lf 11208302727) (lf 11208302727)) (node (lf 10994736873683535806474) (lf 123157516910646) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595131529) (lf 6936723450620822208532) (lf 128106595131529) (lf 128106595131529)) (lf 69826572574823)) (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450033) (lf 1153044109683851278) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 9445534696641506197540) (lf 62127843418129) (lf 62127843418129)) (lf 139104664576181)) (node (node (lf 29139004497941) (lf 927820693310341136) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 16376389748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564270233) (lf 1153014971685797930) (lf 14564270233) (lf 14564270233)) (lf 139104664395965)) (node (node (lf 105014032031895) (lf 819741997224230942) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148511) (lf 6051198665889813790732) (lf 34638576148511) (lf 34638576148511)) (node (lf 827427) (lf 140750240088126) (lf 827427) (lf 827427)) (lf 3424537)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1008905279020367912) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 6936768482219049484300) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 134156391448686) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 3391835) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350157) (lf 116561923440716) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 846758099175309332) (lf 44535388872717) (lf 44535388872717)) (lf 9372026984762366017742)) (node (node (lf 10671480967) (lf 1335324) (lf 10671480967) (lf 10671480967)) (node (lf 100617462112403) (lf 1153044111160246308) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311307415701) (lf 134151425392676) (lf 119311307415701) (lf 119311307415701)) (lf 16577880247)) (node (node (lf 2080579607) (lf 8855364976076177129488) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 8560027915313891016712) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 127555160834096) (lf 2056403) (lf 2056403)) (lf 9445881521099733975230))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049378) (lf 1080973869248479272) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 127552744914956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577798375)) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 846771849111306380) (lf 139653010145376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806735) (lf 9445831925420820168724) (lf 61028331806735) (lf 61028331806735)) (lf 141303419363561)) (node (node (lf 44531361882121) (lf 13087719478) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 1153037514895786032) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038938879508502) (lf 7231970444888118886438) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2056315)) (node (node (lf 10268893333) (lf 123155503644696) (lf 10268893333) (lf 10268893333)) (node (lf 7010609527555859234970) (lf 792708306576998408) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369885) (lf 9445588747533616136242) (lf 8389369885) (lf 8389369885)) (lf 141304224686305))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 112162266251316) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 9530114062) (lf 57729259970569) (lf 57729259970569)) (lf 15638241481)) (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583339) (lf 1004392885984198664) (lf 16040583339) (lf 16040583339)) (node (lf 44535523155985) (lf 6936768495413189017636) (lf 44535523155985) (lf 44535523155985)) (lf 16846315699)) (node (node (lf 96766755176584) (lf 16912769148) (lf 96766755176584) (lf 96766755176584)) (node (lf 134702322573477) (lf 14161526846) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385241) (lf 9445831935316424818726) (lf 5973385241) (lf 5973385241)) (lf 9372081034555501134010)) (node (node (lf 4093878299) (lf 13690830876) (lf 4093878299) (lf 4093878299)) (node (lf 68723570745373) (lf 107761266884616) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 1153024867290447932) (lf 1843297) (lf 1843297)) (lf 3195149))) (node (node (node (lf 11208417415) (lf 3490127) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 109963645616186) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 93468420816916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13503584177088541573198)) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695639569) (lf 14161182740) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192721) (lf 9002857874867945439268) (lf 62128917192721) (lf 62128917192721)) (lf 16443547861)) (node (node (lf 46732801187861) (lf 102264245534736) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 1153055659991761012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007709) (lf 140748897910826) (lf 1007709) (lf 1007709)) (lf 1153060609606779068)) (node (node (lf 999903581552459918) (lf 1008893184392364062) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325111) (lf 81373255860236) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 127556503011396) (lf 1892581) (lf 1892581)) (lf 3440925)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 1008908577555300392) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9002803818478277361676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6778560549)) (node (node (lf 684626317392527492) (lf 3318163) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511147) (lf 139651667968076) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249052440094493458444) (lf 8560145015501272629268) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 62129856913457)) (node (node (lf 1187857) (lf 10603487262) (lf 1187857) (lf 1187857)) (node (lf 133603213598867) (lf 1153037514224697382) (lf 133603213598867) (lf 133603213598867)) (node (lf 8117540287063797563540) (lf 6494019617145101828134) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023669)) (node (node (lf 10671562903) (lf 711652306692849688) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115755) (lf 6494001586253917896712) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 140749300564016) (lf 2056347) (lf 2056347)) (lf 2105473))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 6912811079) (lf 9445831921022773657612) (lf 6912811079) (lf 6912811079)) (lf 16040911015)) (node (node (lf 13624500363) (lf 3244399) (lf 13624500363) (lf 13624500363)) (node (lf 11879669903) (lf 7600977402648716738632) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 6936723459416915230756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140753663541480)) (node (node (lf 5435957257) (lf 13423370312) (lf 5435957257) (lf 5435957257)) (node (lf 64324987297813) (lf 14966734898) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777815) (lf 9445579733737291612198) (lf 1777815) (lf 1777815)) (lf 8523833459)) (node (node (lf 14563877001) (lf 86864103194652) (lf 14563877001) (lf 14563877001)) (node (lf 9224218816401005428890) (lf 6936777487219280986120) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832804045) (lf 1153019369732309042) (lf 14832804045) (lf 14832804045)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 131953475846196) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 6567779561946705330196) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8255299691)) (node (node (lf 112709673787531) (lf 3375485) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040386703) (lf 1044957718224109576) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192783) (lf 96768029491236) (lf 62128917192783) (lf 62128917192783)) (lf 68727329169461)) (node (node (lf 10403094675) (lf 83572547584016) (lf 10403094675) (lf 10403094675)) (node (lf 16443220149) (lf 127557509644368) (lf 16443220149) (lf 16443220149)) (node (lf 15101272277) (lf 96768432144426) (lf 15101272277) (lf 15101272277)) (lf 14020102025499227619388)) (node (node (lf 4093878293) (lf 16107044892) (lf 4093878293) (lf 4093878293)) (node (lf 139100906021045) (lf 127552476479496) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345474265) (lf 134153036005436) (lf 141302345474265) (lf 141302345474265)) (lf 3244303))) (node (node (node (lf 22541666230281) (lf 3375445) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550758539) (lf 123157785346106) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 7010555462912068419604) (lf 5302231115) (lf 5302231115)) (lf 16175194347)) (node (node (lf 9961593097067841052678) (lf 878304191582781456) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11879686289) (lf 1004399484933111844) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461164236816) (lf 104464611000356) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 139104664461493)) (node (node (lf 99516071190675) (lf 116557896908816) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388631) (lf 6936606350433440595976) (lf 12282388631) (lf 12282388631)) (node (lf 1007691) (lf 9002812845468741419056) (lf 1007691) (lf 1007691)) (lf 70927023792239)) (node (node (lf 2080612369) (lf 102265185058846) (lf 2080612369) (lf 2080612369)) (node (lf 17114325179) (lf 6936714439023520940044) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 15570108496) (lf 1876131) (lf 1876131)) (lf 3359007)))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 14227767336) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 7231970430594467725324) (lf 112713432342661) (lf 112713432342661)) (lf 16443547845)) (node (node (lf 900803498022609030) (lf 3473761) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511141) (lf 138552290541646) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 1044916484390387732) (lf 121509793800333) (lf 121509793800333)) (lf 70926084153425)) (node (node (lf 44531361898509) (lf 1008913529518686238) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 1153044111562899498) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729171) (lf 792724799251415078) (lf 729171) (lf 729171)) (lf 17248985321)) (node (node (lf 12282159251) (lf 94568200896536) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559979) (lf 8560036922513145774088) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321741) (lf 846774591849726002) (lf 6510321741) (lf 6510321741)) (lf 70926889525345))) (node (node (node (lf 2483200005) (lf 3440955) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 116559775957036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512007) (lf 747675608838094862) (lf 13490512007) (lf 13490512007)) (lf 1908841)) (node (node (lf 24740957921293) (lf 3408241) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040468647) (lf 8855446071655795523656) (lf 16040468647) (lf 16040468647)) (node (lf 1071978770998051014) (lf 91270471270436) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1153054011731804336)) (node (node (lf 97316511015053) (lf 14228414548) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685058227) (lf 950367286131720252) (lf 12685058227) (lf 12685058227)) (node (lf 2023647) (lf 9002866883166711824422) (lf 2023647) (lf 2023647)) (lf 16980599027)) (node (node (lf 3959660571) (lf 327708) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 7231970428395444469768) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 9445831941913494585394) (lf 794719) (lf 794719)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3375437) (lf 2617319431) (lf 2617319431)) (node (lf 10920940892388331913224) (lf 109963377180726) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 110514274869385) (lf 738671708118220820) (lf 110514274869385) (lf 110514274869385)) (lf 16846250155)) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071953479747289230) (lf 14161117196) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843418185) (lf 801730898994544676) (lf 62127843418185) (lf 62127843418185)) (lf 13724936101521842143284)) (node (node (lf 7748434236364146507923) (lf 1008885487810871312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 15571083368) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272265) (lf 9002857878166480322602) (lf 15101272265) (lf 15101272265)) (lf 141304224768189)) (node (node (lf 1302559) (lf 1080977167783411740) (lf 1302559) (lf 1302559)) (node (lf 138551150198964) (lf 9445804897225986129928) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752589668572) (lf 12751339582) (lf 140752589668572) (lf 140752589668572)) (lf 3227925))) (node (node (node (lf 79790579942186610048679940) (lf 3490133) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 112163608428616) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 9002803822876323872788) (lf 15772262603) (lf 15772262603)) (lf 140203907735759)) (node (node (lf 87420906365063) (lf 1008913528579162128) (lf 87420906365063) (lf 87420906365063)) (node (lf 131953275011216) (lf 1004407181514620964) (lf 131953275011216) (lf 131953275011216)) (node (lf 1990867) (lf 107763145932836) (lf 1990867) (lf 1990867)) (lf 2023543)) (node (node (lf 117110136316053) (lf 139647641436176) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577388711) (lf 7231790284410349322248) (lf 16577388711) (lf 16577388711)) (node (lf 1827037) (lf 9002866888664269963312) (lf 1827037) (lf 1827037)) (lf 115457138711704186097745982)) (node (node (lf 6509813777) (lf 116558836432926) (lf 6509813777) (lf 6509813777)) (node (lf 140200551833759) (lf 6936723446222775697420) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 15972810832) (lf 1892515) (lf 1892515)) (lf 3195173))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 90117) (lf 90117)) (node (lf 303139) (lf 8855446048566051340318) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 6936741460621285212172) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 134155988795496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432583) (lf 3473751) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898317) (lf 138551887888456) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 97866467393556) (lf 1679437) (lf 1679437)) (lf 140203773452495)) (node (node (lf 13892722831) (lf 107212987154460) (lf 13892722831) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 1153011673150939172) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 127554355527716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023655)) (node (node (lf 954862087049461892) (lf 7600977371862391160848) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499289) (lf 6567779555349635563528) (lf 1499289) (lf 1499289)) (node (lf 2056415) (lf 11811815472) (lf 2056415) (lf 2056415)) (lf 141304358887615))) (node (node (node (lf 1335443) (lf 3227955) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 918844280247222312) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 1044912086343876620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274535)) (node (node (lf 5033517067) (lf 3309923) (lf 5033517067) (lf 5033517067)) (node (lf 846773498580123812) (lf 139652204838996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990904631520952460) (lf 130851816718356) (lf 990904631520952460) (lf 990904631520952460)) (lf 13577380161132323012656)) (node (node (lf 5435957263) (lf 12080930868) (lf 5435957263) (lf 5435957263)) (node (lf 64325524299827) (lf 1044957720908464176) (lf 64325524299827) (lf 64325524299827)) (node (lf 778311) (lf 8560090982201348735014) (lf 778311) (lf 778311)) (lf 2105561)) (node (node (lf 1677893641) (lf 112160387203096) (lf 1677893641) (lf 1677893641)) (node (lf 138001528610987) (lf 93467615510536) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 9445579740334361378866) (lf 6241820701) (lf 6241820701)) (lf 141304358904033))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 100067638165556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 846754800640425998) (lf 1646665) (lf 1646665)) (lf 16175145191)) (node (node (lf 80999653353768227677749252) (lf 3178869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11476983951) (lf 9372026965513663807564) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 93469494558756) (lf 44535523156041) (lf 44535523156041)) (lf 16577896691)) (node (node (lf 792713258540826760) (lf 15033983072) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103915996995733) (lf 1153044112770859068) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002143725928598) (lf 127554489745446) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816699)) (node (node (lf 12550627475) (lf 12214255644) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 8560145008904202862600) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 107764756545596) (lf 1827023) (lf 1827023)) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 131953610063926) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1044953874296258756) (lf 7010510426915794632724) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 69826572574799)) (node (node (lf 918828891447050372) (lf 3408255) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055115281) (lf 950356288330924052) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192777) (lf 846766895268331556) (lf 62128917192777) (lf 62128917192777)) (lf 16980549861)) (node (node (lf 46731190542357) (lf 94567664025616) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 17181696128) (lf 1499191) (lf 1499191)) (node (lf 1777817) (lf 127554758180906) (lf 1777817) (lf 1777817)) (lf 1153060609606975708)) (node (node (lf 105014031999119) (lf 837756396002148382) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 6124985642184786214924) (lf 69823216705591) (lf 69823216705591)) (node (lf 876647) (lf 9445831948510564352062) (lf 876647) (lf 876647)) (lf 3473689)))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 12214255656) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 792710505600253964) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 140753461313646) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 3440987) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538124849165) (lf 123158993305676) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249052440094493458500) (lf 103364025614356) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1974385)) (node (node (lf 13892706439) (lf 548892) (lf 13892706439) (lf 13892706439)) (node (lf 102816485367955) (lf 1004406082137194534) (lf 102816485367955) (lf 102816485367955)) (node (lf 134705007206549) (lf 140748495257636) (lf 134705007206549) (lf 134705007206549)) (lf 17114783975)) (node (node (lf 3691192343) (lf 8855446040869469945872) (lf 3691192343) (lf 3691192343)) (node (lf 34638710399027) (lf 90169080578056) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728667) (lf 9445777897618454413360) (lf 1728667) (lf 1728667)) (lf 9445881521099197104318))) (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 1008919572671741992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 130851279847436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257863)) (node (node (lf 13624254603) (lf 3342697) (lf 13624254603) (lf 13624254603)) (node (lf 846773498580074636) (lf 138554572243056) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556295) (lf 6272640672762163413028) (lf 61028197556295) (lf 61028197556295)) (lf 132507192074417)) (node (node (lf 3288473613) (lf 12483584058) (lf 3288473613) (lf 3288473613)) (node (lf 33538661720085) (lf 1153044111965552688) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777875) (lf 846767994779959334) (lf 1777875) (lf 1777875)) (lf 8523849851)) (node (node (lf 10268893321) (lf 131951596797976) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029098) (lf 8560081958509419560968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305045) (lf 107764085456946) (lf 15101305045) (lf 15101305045)) (lf 17248952545))) (node (node (node (lf 13221601413) (lf 3260741) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 113261777895476) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333810761) (lf 1071934784022380558) (lf 57730333810761) (lf 57730333810761)) (lf 16175145161)) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040419471) (lf 1004399483054063624) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 7010555471708161441828) (lf 53331750412361) (lf 53331750412361)) (lf 9224480056519836713138)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 14966833214) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 6936768498711723900970) (lf 6510288969) (lf 6510288969)) (lf 2072701)) (node (node (lf 15944730714125) (lf 13825064988) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658617006051033448476) (lf 1044909887320621064) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6510288977) (lf 127555966140476) (lf 6510288977) (lf 6510288977)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 112162668904506) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258696) (lf 9445498659048394145812) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 13503584177088541540430)) (node (node (lf 9961376916589078724614) (lf 878285499884830736) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11216124826914660876304) (lf 14966489108) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901283135817486237712) (lf 9445579732637779984420) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16443547829)) (node (node (lf 83417800140907063963435012) (lf 109960827043856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503480342) (lf 5239505895649074839560) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761883) (lf 9445831937515448074282) (lf 761883) (lf 761883)) (lf 1139548161054572732)) (node (node (lf 999903581552427150) (lf 94568603549726) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015911309471) (lf 9445399575458545303564) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 130855037943876) (lf 1925349) (lf 1925349)) (lf 3473693)))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 13422362664) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 9445525676248111906828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443580645)) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 116562057658446) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052438445024641036) (lf 9002866873271107174420) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 70926084202577)) (node (node (lf 9346855575561) (lf 10940039198) (lf 9346855575561) (lf 9346855575561)) (node (lf 6863008549520194945170) (lf 1153044111294464038) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834406036) (lf 8560054953404329705510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249001705)) (node (node (lf 10268893319) (lf 86871619387416) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 6567788562548890320904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956932425629850) (lf 9445804919216218685488) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70927023841393))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 109962706092076) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528711) (lf 738668409583337486) (lf 4899528711) (lf 4899528711)) (lf 16577781927)) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040468651) (lf 8265060189303468556360) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465358) (lf 7010510435711887654948) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153054011731804336)) (node (node (lf 44533509398537) (lf 13691543628) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363464594523139899412) (lf 1153037515030003762) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1728711) (lf 7231979452087373643814) (lf 1728711) (lf 1728711)) (lf 8523833451)) (node (node (lf 972861642219094152) (lf 10603446300) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227823600260169882) (lf 8560090965708674318344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 127555295051826) (lf 16980353237) (lf 16980353237)) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 138550545711156) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877768) (lf 6936714443421567451156) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449960491)) (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040583311) (lf 14966390792) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412305) (lf 9445525689442251440164) (lf 53331750412305) (lf 53331750412305)) (lf 64328208916533)) (node (node (lf 12013707411) (lf 9663905808) (lf 12013707411) (lf 12013707411)) (node (lf 12148056213) (lf 1826896) (lf 12148056213) (lf 12148056213)) (node (lf 14564368585) (lf 97867943788586) (lf 14564368585) (lf 14564368585)) (lf 114852675792889672658288700)) (node (node (lf 4093878285) (lf 16912449564) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021037) (lf 130851011411976) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564942040) (lf 140750105870396) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293455))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772115115) (lf 131953878499386) (lf 15772115115) (lf 15772115115)) (node (lf 7181295691) (lf 7231916391796985692180) (lf 7181295691) (lf 7181295691)) (lf 140203907735783)) (node (node (lf 87420906365067) (lf 10939924496) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686381) (lf 846766895469658148) (lf 16174686381) (lf 16174686381)) (node (lf 696403) (lf 9002866882067200196644) (lf 696403) (lf 696403)) (lf 139104664330421)) (node (node (lf 117108257235091) (lf 123154966773776) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388723) (lf 8559919828922833928200) (lf 16577388723) (lf 16577388723)) (node (lf 614427) (lf 9445534703238575964208) (lf 614427) (lf 614427)) (lf 70927023726655)) (node (node (lf 6509813789) (lf 109961766567966) (lf 6509813789) (lf 6509813789)) (node (lf 140200551866527) (lf 738667310071709708) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925351) (lf 1071984262045827152) (lf 1925351) (lf 1925351)) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 15033172008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 846753701128798220) (lf 125908377215173) (lf 125908377215173)) (lf 16443547813)) (node (node (lf 900803498022609028) (lf 3490145) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390243469) (lf 139651802185806) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960038027460) (lf 9932767252) (lf 120960038027460) (lf 120960038027460)) (lf 70926084153393)) (node (node (lf 1140973577) (lf 1597480) (lf 1140973577) (lf 1140973577)) (node (lf 8929061901273685835922) (lf 950357389721616432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729159) (lf 8560081975002093977638) (lf 729159) (lf 729159)) (lf 2105589)) (node (node (lf 10671546503) (lf 98966247473176) (lf 10671546503) (lf 10671546503)) (node (lf 103916399648939) (lf 91268592222216) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 8560136024794692288562) (lf 8389402717) (lf 8389402717)) (lf 17249067261))) (node (node (node (lf 4630683653) (lf 3506491) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 123156845821996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843527) (lf 8560054940210190172174) (lf 15503843527) (lf 15503843527)) (lf 62129454243881)) (node (node (lf 42333143965709) (lf 3441009) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819243151) (lf 8855365009061525962828) (lf 12819243151) (lf 12819243151)) (node (lf 999912930287337614) (lf 9445480653445977653284) (lf 999912930287337614) (lf 999912930287337614)) (lf 140753663492272)) (node (node (lf 97316511015049) (lf 14228676692) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170917) (lf 116011093852220) (lf 12148170917) (lf 12148170917)) (node (lf 1826967) (lf 9445588740936546369574) (lf 1826967) (lf 1826967)) (lf 16980599019)) (node (node (lf 3959676955) (lf 113254932480028) (lf 3959676955) (lf 3959676955)) (node (lf 68723570860085) (lf 846751502105542664) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 855787288662622268) (lf 778319) (lf 778319)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 90169885884436) (lf 128106595147913) (lf 128106595147913)) (lf 15772246187)) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176731369614) (lf 950362884998135822) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535388905489) (lf 8560090981101837107236) (lf 44535388905489) (lf 44535388905489)) (lf 16980549875)) (node (node (lf 1220629) (lf 86871082516496) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 1153049062116687976) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843417) (lf 104465013653546) (lf 1843417) (lf 1843417)) (lf 141304224719069)) (node (node (lf 2080595983) (lf 1080987063388209180) (lf 2080595983) (lf 2080595983)) (node (lf 138551150198956) (lf 9445831918823750402056) (lf 138551150198956) (lf 138551150198956)) (node (lf 140752589668568) (lf 127556100358206) (lf 140752589668568) (lf 140752589668568)) (lf 3293461))) (node (node (node (lf 79791760533807327459983364) (lf 3539285) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538393350187) (lf 113263120072776) (lf 33538393350187) (lf 33538393350187)) (node (lf 13758980235) (lf 9445525680646158417940) (lf 13758980235) (lf 13758980235)) (lf 17114734831)) (node (node (lf 9731956871) (lf 10200834072) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 1044951123033391140) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1044925280483409956) (lf 1728659) (lf 1728659)) (lf 8523800691)) (node (node (lf 117110136283269) (lf 7527172381168909221904) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 81372987424776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 9445588746434104508464) (lf 1810643) (lf 1810643)) (lf 115457138711701987074490430)) (node (node (lf 1946361873) (lf 123155906297886) (lf 1946361873) (lf 1946361873)) (node (lf 17114325151) (lf 747674509326467084) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 16375513168) (lf 1990891) (lf 1990891)) (lf 3227941))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 90119) (lf 90119)) (node (lf 319523) (lf 11543085096) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 93467883945996) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 140753058660456) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499207) (lf 3490135) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350181) (lf 139651399532616) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921925) (lf 9002812830075578630164) (lf 44535388921925) (lf 44535388921925)) (lf 17114718439)) (node (node (lf 10671480971) (lf 107214866432028) (lf 10671480971) (lf 10671480971)) (node (lf 92487031319405306755432466) (lf 1153037514090479652) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632852) (lf 9445777891021384646692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023607)) (node (node (lf 954862087250813060) (lf 8265060158517142978576) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482905) (lf 6936714436824497684488) (lf 1482905) (lf 1482905)) (node (lf 1826971) (lf 1098975073886928944) (lf 1826971) (lf 1826971)) (lf 140204578824383))) (node (node (node (lf 1597587) (lf 3309875) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 927851479636181032) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 9395896332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927719)) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 792728653582860428) (lf 131956428636256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960037978252) (lf 134150351650836) (lf 120960037978252) (lf 120960037978252)) (lf 111225898279995991730552880)) (node (node (lf 44533509398543) (lf 13087703092) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 14161412144) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 97867675353126) (lf 974919) (lf 974919)) (lf 1908953)) (node (node (lf 10330573011789929414664) (lf 113259898847256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 6936768480020026228744) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369933) (lf 104465550524466) (lf 8389369933) (lf 8389369933)) (lf 17249050865))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 103363622961166) (lf 57729796874309) (lf 57729796874309)) (lf 15638257865)) (node (node (lf 81000833945388945089052676) (lf 3277173) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040419495) (lf 8265096221399022469198) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 9445498667844487168036) (lf 53331750412365) (lf 53331750412365)) (lf 16443662515)) (node (node (lf 96766755192972) (lf 16107462768) (lf 96766755192972) (lf 96766755192972)) (node (lf 134702859460787) (lf 104459175329854) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288981) (lf 134151559610406) (lf 6510288981) (lf 6510288981)) (lf 16846315707)) (node (node (lf 12550627467) (lf 12482723868) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 104462731952136) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089183) (lf 1044938474622943292) (lf 2089183) (lf 2089183)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3408207) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 138550679928886) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 972888033719779464) (lf 7231871355800711905300) (lf 972888033719779464) (lf 972888033719779464)) (lf 13503584177088541573222)) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695672361) (lf 950362885400789012) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750363153) (lf 8560136017098110894116) (lf 53331750363153) (lf 53331750363153)) (lf 16980549845)) (node (node (lf 46730922074117) (lf 98965710602256) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638307680295) (lf 1153052361456877678) (lf 34638307680295) (lf 34638307680295)) (node (lf 761939) (lf 130853293113386) (lf 761939) (lf 761939)) (lf 1153060609606975676)) (node (node (lf 999886538786652302) (lf 10603528222) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705567) (lf 6493920523659648335884) (lf 69823216705567) (lf 69823216705567)) (node (lf 876611) (lf 13153992772) (lf 876611) (lf 876611)) (lf 3375389)))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 1008906378532012072) (lf 1368227) (lf 1368227)) (node (lf 55530505183301) (lf 8560081960708442816524) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564549) (lf 140753863966836) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 3473755) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068316686594672459788) (lf 131955086458956) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 100344237589254090412032012) (lf 9002857866071852417044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 70926084202601)) (node (node (lf 13892837519) (lf 1597468) (lf 13892837519) (lf 13892837519)) (node (lf 133603213615283) (lf 1004407181648838694) (lf 133603213615283) (lf 133603213615283)) (node (lf 134704470204565) (lf 9445804912619148918820) (lf 134704470204565) (lf 134704470204565)) (lf 17114783927)) (node (node (lf 3691241495) (lf 83565568294936) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399019) (lf 9445471630853560107016) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056395) (lf 130853695766576) (lf 2056395) (lf 2056395)) (lf 9445881518900173848766))) (node (node (node (lf 1409359877) (lf 3506485) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682161262724) (lf 98967589650476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 134149814779916) (lf 1630279) (lf 1630279)) (lf 15638257831)) (node (node (lf 11476787339) (lf 3162479) (lf 11476787339) (lf 11476787339)) (node (lf 11879669927) (lf 139654083887216) (lf 11879669927) (lf 11879669927)) (node (lf 61028197556239) (lf 6494001601647080685604) (lf 61028197556239) (lf 61028197556239)) (lf 141303419363505)) (node (node (lf 5435957261) (lf 13087752250) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299813) (lf 846774592051052594) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777863) (lf 8560136018197622521894) (lf 1777863) (lf 1777863)) (lf 8389615723)) (node (node (lf 10268876937) (lf 138548666662936) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150620029082) (lf 96766150443016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305037) (lf 11946033202) (lf 15101305037) (lf 15101305037)) (lf 1157564759124345056))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 116560312827956) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 130851414065166) (lf 57729796874249) (lf 57729796874249)) (lf 1080992019110461640)) (node (node (lf 81000834017453136398098436) (lf 3187075) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12819161231) (lf 1004407179635572744) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434569) (lf 792723699739787300) (lf 62127843434569) (lf 62127843434569)) (lf 2007157)) (node (node (lf 3422724115) (lf 17046986878) (lf 3422724115) (lf 3422724115)) (node (lf 12685058213) (lf 1153044112905076798) (lf 12685058213) (lf 12685058213)) (node (lf 6510288921) (lf 7231916403891613597738) (lf 6510288921) (lf 6510288921)) (lf 70926889558077)) (node (node (lf 33537051025421) (lf 14227767324) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900734477227950124) (lf 9127460872) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8657838161) (lf 9445777904215524180028) (lf 8657838161) (lf 8657838161)) (lf 3293453))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 113262180548666) (lf 102815948431499) (lf 102815948431499)) (node (lf 1044953874296242312) (lf 6567833605142233874452) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 140203907735787)) (node (node (lf 9961593089371192508422) (lf 107212047613968) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369155862660481040) (lf 1153044110086504468) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 101553901350691461298487312) (lf 7231979450987862016036) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16443416757)) (node (node (lf 83418980840614172431630340) (lf 112159850332176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819292339) (lf 6124949611188743929864) (lf 12819292339) (lf 12819292339)) (node (lf 680011) (lf 6936777509209513541680) (lf 680011) (lf 680011)) (lf 1153060609204125884)) (node (node (lf 8191210140077751713934) (lf 98966650126366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866551) (lf 6272631652368769122316) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 134153572876356) (lf 1990885) (lf 1990885)) (lf 3490077)))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 13690830888) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747322053) (lf 97865930522636) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477)) (node (node (lf 900799099506311300) (lf 3408225) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460059301) (lf 123159127523406) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249052440094493409292) (lf 9445588731040941719572) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 70926084202545)) (node (node (lf 1140973581) (lf 10603749406) (lf 1140973581) (lf 1140973581)) (node (lf 8929061901273753084066) (lf 14161362986) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9002984002601856041108) (lf 93469628776486) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105591)) (node (node (lf 12282175639) (lf 10200875032) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 6936723444023752441864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 9445831940813982957616) (lf 1810525) (lf 1810525)) (lf 70927023841377))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 10846928731713944436742) (lf 112161729380396) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893181639) (lf 90169483231246) (lf 13893181639) (lf 13893181639)) (lf 15503777959)) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 12819243175) (lf 8855355999663247949896) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929432590) (lf 747687703466000420) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507124957360)) (node (node (lf 5436219409) (lf 13691805772) (lf 5436219409) (lf 5436219409)) (node (lf 11363716799950764785684) (lf 1153044112099770418) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728663) (lf 8560145025396877279270) (lf 1728663) (lf 1728663)) (lf 8523833403)) (node (node (lf 1269787) (lf 100059182333980) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 97865662087176) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 134152364916786) (lf 16980353229) (lf 16980353229)) (lf 3227907))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 139650057355316) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 7010501419716539875348) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7181262891)) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 855780697633505422) (lf 1153037512211431432) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843434513) (lf 6936777502612443775012) (lf 62127843434513) (lf 62127843434513)) (lf 13724936101522781798452)) (node (node (lf 12013723795) (lf 900799095143366672) (lf 12013723795) (lf 12013723795)) (node (lf 16443154597) (lf 140751649374288) (lf 16443154597) (lf 16443154597)) (node (lf 1777877) (lf 9445534699940041080874) (lf 1777877) (lf 1777877)) (lf 14020102025499227422780)) (node (node (lf 33537050976269) (lf 17046683676) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971885) (lf 134149546344456) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709958095064) (lf 9445831947411052724284) (lf 123709958095064) (lf 123709958095064)) (lf 3326223))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 138550948364346) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 792714903646765076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192058063)) (node (node (lf 9731956875) (lf 9664225296) (lf 9731956875) (lf 9731956875)) (node (lf 16174686353) (lf 950362886474530852) (lf 16174686353) (lf 16174686353)) (node (lf 1745107) (lf 9445588739837034741796) (lf 1745107) (lf 1745107)) (lf 134705544077493)) (node (node (lf 117110136283283) (lf 131951059927056) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292327) (lf 76974940848136) (lf 12819292327) (lf 12819292327)) (node (lf 1007643) (lf 103365904662576) (lf 1007643) (lf 1007643)) (lf 115457138711704186634747998)) (node (node (lf 2080579601) (lf 112160789856286) (lf 2080579601) (lf 2080579601)) (node (lf 12819292319) (lf 90169349013516) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1099005860212703312) (lf 1990887) (lf 1990887)) (lf 3490079)))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 16107044904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 103363488743436) (lf 117111478853765) (lf 117111478853765)) (lf 15369543845)) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 123159530176596) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 1098959680724140052) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129454063665)) (node (node (lf 26939175854089) (lf 113260637044776) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 1004406082808283184) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 96768163708966) (lf 974937) (lf 974937)) (lf 2007273)) (node (node (lf 12282224791) (lf 100065759117336) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648923) (lf 9445480638052814864392) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321693) (lf 103366038880306) (lf 6510321693) (lf 6510321693)) (lf 141304359002353))) (node (node (node (lf 4630814725) (lf 3244349) (lf 4630814725) (lf 4630814725)) (node (lf 12282290311) (lf 131952938975276) (lf 12282290311) (lf 12282290311)) (node (lf 13893165191) (lf 93468018163726) (lf 13893165191) (lf 13893165191)) (lf 62129453998121)) (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583345) (lf 8855446073854818779212) (lf 16040583345) (lf 16040583345)) (node (lf 1071978770998050958) (lf 6494019616045590200356) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1990771)) (node (node (lf 97316510998665) (lf 15033172003) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170901) (lf 14161510460) (lf 12148170901) (lf 12148170901)) (node (lf 2023623) (lf 1044926379995037734) (lf 2023623) (lf 2023623)) (lf 16980598971)) (node (node (lf 10671579283) (lf 123151745089564) (lf 10671579283) (lf 10671579283)) (node (lf 33539064438813) (lf 8560136001704948105224) (lf 33539064438813) (lf 33539064438813)) (node (lf 1040479) (lf 104466221613116) (lf 1040479) (lf 1040479)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3440973) (lf 9597689991) (lf 9597689991)) (node (lf 10994520700901422022666) (lf 113261912113206) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668906181) (lf 9002749779680795328532) (lf 128107668906181) (lf 128107668906181)) (lf 1126030764498567338)) (node (node (lf 774698310208405636) (lf 3539325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176731336846) (lf 78070896263182) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192781) (lf 97867541135396) (lf 62128917192781) (lf 62128917192781)) (lf 16443662549)) (node (node (lf 46730922074131) (lf 9664004112) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702859460757) (lf 1153049062921994344) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272217) (lf 107763548586026) (lf 15101272217) (lf 15101272217)) (lf 141304224719037)) (node (node (lf 4228112399) (lf 1135039055815114780) (lf 4228112399) (lf 4228112399)) (node (lf 138551150149804) (lf 6493893502061884063756) (lf 138551150149804) (lf 138551150149804)) (node (lf 843877) (lf 8781695118660283990078) (lf 843877) (lf 843877)) (lf 3375385))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 116561655005256) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 6936777493816350752788) (lf 15772278987) (lf 15772278987)) (lf 16175194319)) (node (node (lf 113809185431687) (lf 10939990040) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439284441139) (lf 1044957720103157796) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 11006509092) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 810731505810817156) (lf 7600959357463881646096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 6125057697579801018376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 882802289357127728) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 6509797401) (lf 131951999451166) (lf 6509797401) (lf 6509797401)) (node (lf 1144019321196298398) (lf 8560036924712169029644) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1990851) (lf 17180917840) (lf 1990851) (lf 1990851)) (lf 3309861))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 155655) (lf 155655)) (node (lf 352291) (lf 12080021544) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 6567833600744187363340) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 9445831971600308535400) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 3359067) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 113263388508236) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 9445534687845413175316) (lf 42336231399437) (lf 42336231399437)) (lf 17114718415)) (node (node (lf 13892706443) (lf 286748) (lf 13892706443) (lf 13892706443)) (node (lf 102816619602099) (lf 1153011673151037476) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726246480931749908) (lf 130852890460196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114783987)) (node (node (lf 1237015) (lf 8855355968876922372112) (lf 1237015) (lf 1237015)) (node (lf 12215287960) (lf 7010501413119470108680) (lf 12215287960) (lf 12215287960)) (node (lf 1728715) (lf 1153018270220681264) (lf 1728715) (lf 1728715)) (lf 9445881521099734106334))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 1008916274136809512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 1152998479011381260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463)) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 846773498580123788) (lf 138553498501216) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 140747421515796) (lf 1695823) (lf 1695823)) (lf 13577380161131920359472)) (node (node (lf 1140957193) (lf 12215148598) (lf 1140957193) (lf 1140957193)) (node (lf 64324987412517) (lf 14966718512) (lf 64324987412517) (lf 64324987412517)) (node (lf 974871) (lf 9445534697741017825318) (lf 974871) (lf 974871)) (lf 1153056760913527000)) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 7010555456314998652936) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 9002866889763781591090) (lf 6241755165) (lf 6241755165)) (lf 17249050849))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 109963242962996) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 1044913185855504398) (lf 44535120437257) (lf 44535120437257)) (lf 16175145189)) (node (node (lf 81000834017446539126980612) (lf 3309941) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819193999) (lf 950349690455752712) (lf 12819193999) (lf 12819193999)) (node (lf 62127843434573) (lf 6567833613938326896676) (lf 62127843434573) (lf 62127843434573)) (lf 16577880243)) (node (node (lf 96766755192968) (lf 16107724912) (lf 96766755192968) (lf 96766755192968)) (node (lf 99517816152213) (lf 1044957721847988286) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 140748629475366) (lf 5973385289) (lf 5973385289)) (lf 16846250171)) (node (node (lf 837756402512576650) (lf 13422362652) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810909) (lf 9445588724443871952904) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826975) (lf 12617121852) (lf 1826975) (lf 1826975)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 12550774955) (lf 139650191573046) (lf 12550774955) (lf 12550774955)) (node (lf 1044945627757707400) (lf 91269397528596) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13503521126143666995278)) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 1004407180440879124) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843385361) (lf 103365099356196) (lf 62127843385361) (lf 62127843385361)) (lf 16980549813)) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 1153055659186454644) (lf 34638307581975) (lf 34638307581975)) (node (lf 761931) (lf 134151828045866) (lf 761931) (lf 761931)) (lf 9445872513900345000124)) (node (node (lf 999903581552459926) (lf 927828389891735582) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216672799) (lf 6936642381429482881036) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 1153029265336959044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 12482723880) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 96766418878476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852564517)) (node (node (lf 110511187435657) (lf 3490139) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 138552156323916) (lf 97318390292645) (lf 97318390292645)) (node (lf 12248998395249496195084) (lf 9445579723841686962196) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 62129856913489)) (node (node (lf 7600770206283894702214) (lf 123158389325852) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133603213631667) (lf 116009617457190) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406084) (lf 9445831934216913190948) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781943)) (node (node (lf 10268893331) (lf 10200776728) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 6272640657369000624136) (lf 33539064487979) (lf 33539064487979)) (node (lf 1663131) (lf 134152230699056) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 100067101294636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302198343) (lf 140746884644876) (lf 5302198343) (lf 5302198343)) (lf 16040911047)) (node (node (lf 11476885643) (lf 3211631) (lf 11476885643) (lf 11476885643)) (node (lf 12819243179) (lf 139654889193596) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 6567788577942053109796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 141303419314353)) (node (node (lf 3288473609) (lf 13423108168) (lf 3288473609) (lf 3288473609)) (node (lf 64325524299797) (lf 846774592856358962) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023641) (lf 103365233573926) (lf 2023641) (lf 2023641)) (lf 8389615675)) (node (node (lf 14563877013) (lf 139648178307096) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150619963546) (lf 9445525674049088651272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980386013) (lf 1098976173398556722) (lf 16980386013) (lf 16980386013)) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3375433) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 123157382692916) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 140747018862606) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1925227)) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040583335) (lf 1044951121154342920) (lf 16040583335) (lf 16040583335)) (node (lf 44535523123217) (lf 8560081973902582349860) (lf 44535523123217) (lf 44535523123217)) (lf 64329148440629)) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (node (lf 12685058197) (lf 14161576004) (lf 12685058197) (lf 12685058197)) (node (lf 5973286937) (lf 8560081977201117233194) (lf 5973286937) (lf 5973286937)) (lf 14020102025499227619420)) (node (node (lf 1946329101) (lf 15033171996) (lf 1946329101) (lf 1946329101)) (node (lf 103916399665325) (lf 1152996279988125704) (lf 103916399665325) (lf 103916399665325)) (node (lf 106390194929471084095537232) (lf 130854501072956) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3211535))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 116560715481146) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 6936768486617095995412) (lf 1663051) (lf 1663051)) (lf 132507192090831)) (node (node (lf 9961593097067841052682) (lf 878288798419763216) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1369155862660448272) (lf 950356289404665892) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901350691461298454544) (lf 8560145024297365651492) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 139104664461525)) (node (node (lf 83418980840616371454885892) (lf 113259361976336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282388647) (lf 6493884492663606050824) (lf 12282388647) (lf 12282388647)) (node (lf 1007699) (lf 97868346441776) (lf 1007699) (lf 1007699)) (lf 2089087)) (node (node (lf 2080612377) (lf 100066161770526) (lf 2080612377) (lf 2080612377)) (node (lf 12819325087) (lf 6493992581253686394892) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 140750642741316) (lf 1876163) (lf 1876163)) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 13825065000) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 9445534683447366664204) (lf 125907840344261) (lf 125907840344261)) (lf 15638241445)) (node (node (lf 900803497552822404) (lf 3440993) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 131955220676686) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 107762072190996) (lf 112713566560397) (lf 112713566560397)) (lf 62129856716849)) (node (node (lf 26939175854093) (lf 13087522846) (lf 26939175854093) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 14966669354) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 6936768496512700645414) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023657)) (node (node (lf 10671546515) (lf 1008889885857480728) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559987) (lf 7010510420318724866056) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321749) (lf 7010609522600271380530) (lf 6510321749) (lf 6510321749)) (lf 70927023743073))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 113261241024556) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 9445471634152094990350) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266164902)) (node (node (lf 24740957888523) (lf 3375473) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879637135) (lf 8855365006862502707272) (lf 11879637135) (lf 11879637135)) (node (lf 131405532684431) (lf 8560036937906308562980) (lf 131405532684431) (lf 131405532684431)) (lf 140753663541424)) (node (node (lf 79724190736521) (lf 13826023502) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716799950764670996) (lf 1004407183125233724) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827015) (lf 104464745218086) (lf 1827015) (lf 1827015)) (lf 17114833147)) (node (node (lf 2080612379) (lf 102258474024988) (lf 2080612379) (lf 2080612379)) (node (lf 33539064504365) (lf 9445534681248343408648) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232471756) (lf 140749434781746) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 3244363) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 102266795671606) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 7231862348601457147924) (lf 128106595147973) (lf 128106595147973)) (lf 16040943787)) (node (node (lf 112709673787525) (lf 3441021) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176731369638) (lf 1153044109281198088) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395977) (lf 7010564478907416199204) (lf 53331750395977) (lf 53331750395977)) (lf 112434676543674628493180980)) (node (node (lf 12013756563) (lf 918813493921284112) (lf 12013756563) (lf 12013756563)) (node (lf 16443154581) (lf 140752454680656) (lf 16443154581) (lf 16443154581)) (node (lf 14564368537) (lf 103365502009386) (lf 14564368537) (lf 14564368537)) (lf 14020102025498824769596)) (node (node (lf 85837127663780156267462668) (lf 918844280247222300) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916332548268) (lf 140746616209416) (lf 103916332548268) (lf 103916332548268)) (node (lf 1153045214564942040) (lf 1044939574134571070) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 3473749) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 96766955749396) (lf 13893214411) (lf 13893214411)) (lf 16175194343)) (node (node (lf 113809185431691) (lf 13087408144) (lf 113809185431691) (lf 113809185431691)) (node (lf 132503030833297) (lf 1004406082002976804) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728707) (lf 882795692287361060) (lf 1728707) (lf 1728707)) (lf 9298262528114529304756)) (node (node (lf 117108257235077) (lf 138548129792016) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282290327) (lf 6493893499862860808200) (lf 12282290327) (lf 12282290327)) (node (lf 104576584825608356753915930) (lf 104465416306736) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457138711704186634616894)) (node (node (lf 6509813785) (lf 113260301500446) (lf 6509813785) (lf 6509813785)) (node (lf 17114325175) (lf 6494001588452941152268) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1153049056546455632) (lf 1892547) (lf 1892547)) (lf 3178789)))) (node (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 16912449576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 104463000387596) (lf 125908377247941) (lf 125908377247941)) (lf 1099005867796758692)) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 103915460010125) (lf 131955623329876) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713499443340) (lf 1153002877057892372) (lf 112713499443340) (lf 112713499443340)) (lf 70926083956785)) (node (node (lf 44531361898505) (lf 11544059948) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538661834789) (lf 1004407182319927344) (lf 33538661834789) (lf 33538661834789)) (node (lf 680007) (lf 9445525690541763067942) (lf 680007) (lf 680007)) (lf 2007257)) (node (node (lf 12282159239) (lf 102264782405656) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 6494019600652427411464) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 8781496953679609561138) (lf 6241820749) (lf 6241820749)) (lf 17249067249))) (node (node (node (lf 9463472261) (lf 3277117) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 138550008840236) (lf 15503646887) (lf 15503646887)) (node (lf 15503777927) (lf 96766553096206) (lf 15503777927) (lf 15503777927)) (lf 13282160193960349040680)) (node (node (lf 24740957888517) (lf 3482023) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040468623) (lf 9298167931624653324364) (lf 16040468623) (lf 16040468623)) (node (lf 1071978770998018190) (lf 6936741473815424745508) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8255348851)) (node (node (lf 792713258540826760) (lf 15033720928) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16443154611) (lf 14966816828) (lf 16443154611) (lf 16443154611)) (node (lf 1630359) (lf 11140726822) (lf 1630359) (lf 1630359)) (lf 17114816755)) (node (node (lf 10671579275) (lf 11543085084) (lf 10671579275) (lf 10671579275)) (node (lf 68723570860077) (lf 103363220307976) (lf 68723570860077) (lf 68723570860077)) (node (lf 778271) (lf 882808886426894396) (lf 778271) (lf 778271)) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3457357) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380184383522) (lf 116560447045686) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 119310502109321) (lf 9445471637450629873684) (lf 119310502109321) (lf 119310502109321)) (lf 1957999)) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176328683662) (lf 14966439950) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750395921) (lf 9002812838871671652388) (lf 53331750395921) (lf 53331750395921)) (lf 16443662517)) (node (node (lf 46731190509587) (lf 900799095143464976) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 16376291444) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777865) (lf 11409162282) (lf 1777865) (lf 1777865)) (lf 141304224522429)) (node (node (lf 86441664369572064459407374) (lf 1144046255204073500) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 6936615359831718608908) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 9445777905315035807806) (lf 876645) (lf 876645)) (lf 3408153))) (node (node (node (lf 79791760605869320014209030) (lf 3408215) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538124898341) (lf 123158724870216) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 7010564470111323176980) (lf 13893197963) (lf 13893197963)) (lf 140203773485263)) (node (node (lf 10671497359) (lf 10201096216) (lf 10671497359) (lf 10671497359)) (node (lf 30240126951443) (lf 14161313828) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327135043605) (lf 1098968476817162276) (lf 64327135043605) (lf 64327135043605)) (lf 2023667)) (node (node (lf 954846693886673028) (lf 8265042144118633463824) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282405017) (lf 6272631650169745866760) (lf 12282405017) (lf 12282405017)) (node (lf 2056413) (lf 107763951239216) (lf 2056413) (lf 2056413)) (lf 141304358985919)) (node (node (lf 6509797393) (lf 138549069316126) (lf 6509797393) (lf 6509797393)) (node (lf 565315) (lf 91268860657676) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1153055653616320592) (lf 1990819) (lf 1990819)) (lf 3326245))))))
set_option maxRecDepth 524288 in
private def p31449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x198c79481ea9c57171c7154f6581ae009a715c10d1c553d8e27985029e93171c2d78f489ec30f7c07f81ea9ebf17042eb4f5d885e114a797ceb51e5d22ee46588ba9eb7056c77ac5551de93d66205844e8f73002444887b89e071bcc781451389ea16cc2894f5785ea051a797ca3b03e63cba7aac561011e05240a380a501c6012c0238f5388ca14fc0d94f2f9d6a3cba7a8c8550fc53d3e0818e289e9b227443c4f4b8b823d262ae85d690c723844314f47807e0372763c7010f363b1c7a2c7271dca3a727a0c5c51e813bd627a8ef49db713d476d4e9389ea3a4a7a1c417093d3d063ce867b0f1522f645f88bc9e7f1c0c32187269e7b150c393864b08813cee2da87628a1f106c2874f398b8a1e6c3808788904713d42d986f310453cde1f985c51d293bd63728ef49e6b1e9435b4f338b8e3a52798c5c71c2d3c0e27a85b31e053cbe51d89eb0b8e07f44cc83ef1d293cb63d28eb89e5707f44cc4f29821a28da793c4f51e0505d60bd8175004d3c962e3819d038207b2791c5b30ed53c8623b85929e3f1fb444e88da9e3b0eec3a94ea78b8e3a9a78dc5571dbd3b0e2c085791d853c660448083004d3c5e1b48393106320c478ac8d5106d3c4e3958eb6905f23844174f118d023c32787c42f10fb238443e85289e1b1c1c38586028a27155c2894f0b91ce219e45f88669e131bcc2d987669c3f0bf470f4f078b8e0fcc70b4f058b5e175a781c1790a253c062a584e30b9d3bfe0808e309dfb18b43264efb9c26009a778c77709963bc277cc6470c061cec3b14ef78c2e08a277ac5b30a253a1e27a8e869de716b42ea4ef19d7e173a777c3691067232c4194eed912e1f8646587e09dd71c0c37f86029dd31d0439f86029dcf011c0be801d01c53b9627c873f0d951f6e27a87da9dc717143a183f30f1d3b8608084ba9dbf13d42d885129dbb13d42894edb882a143a76cc47709393b5e23784a29dab02d409f4ed389ea143a44dc89d11353b460a983129d9f17141fd867b0f19026e0cd84390a85026604c800b01353a763238e9c9d9b0bf46d14ecb8d021a143014ec98dbe1bac3014ec78f3e1c042e286db0dc61cdc7634307860e0ea2763c7871d8b19b433986029d8706740f34ec1837e03cc0f24ebf91263af647088de9d771cf475cc5b50ed13ade2de86fd07ce1dda11fc23f06f93ad62e08e989d6710d423548d391aa234a758c8d71d521412757c8750ea6232c46b445588aa3ab64398eab91aa2142754c8cb10e93a9e1f5819d1c2d3a964698ea391aa238a750c87311aa1f7a74cc55b1d313a7e31387869c6738cc4694e9d8e02171432186030e8219b43c34e9b8db61b8c30147f5913a1fd23f3c8d50fcd3a662d787a70bad3a5e39587529d2b064470b4ab78b822ada10dc03d04353a4e2d884150a21200603e8801119a1efa734c70d0f1118d610686351cd1399e3818e669d23011c0714e8b81520372739c0471c260372332c7730d1a1992072c13901b90386070800d01c90dee10886c706f639cc1214e8984223a2a459c6531d1120fe459883e9d1f07fc4c74e8d83e2263a745c15306963942744c0a104c13a1e2d585129d0b0dec2a14e8383ba27aa740c5931c26125c0714e7f83420e1a73ec1531cf7011c0be4e79852609d273bc439004d032e04f80ca9ceb0ffc27f84109ce7005c18d4e71813a045c0614e6f8aa6150a736c04f0a1a060a735ce430c9939a603582429ccf18d42a14e3b809e38ea732c1c50386009a3e4c8cf0f911ebe3d780088f671ecc0044e639cb60bba463c3ff0c1a13fc20948238aa6144a3ddc34d1cbd1b5e2c684a082df1b5c0b787bb118d1db641188c910211d963b2857f0ed910ae201842a9cc301ac2a148c58c4e1932425c84b1166231272fc20b00920a7c1134e5d8c36082c1aa82288f63082c3d84805919a20023dbc20b00a21874116463f8c7e200225bc7b71009019e2028067096e18bc2204e5b9002233440d4e5990360baa407c8cf101d395e20180510c3a109a406c40300a2187421447db8aaa14523ddc7bb0fb51296466880c893f12942be849e9cab11ec25047cd91221f32729c7cb109323244244e518d8a0c62727c20b00a218741154abb809203723fdc8c90ff502c632d80b104e922960a986c507360c623d8c61b0d8a0c64007822e8c7f1ec4452863e91431edc45085e6956f16ac2a885d49563081c02d82368fe323843f8497d92fa2aec72784d9098626224becab11c9e2604263897c95632ac455a84c9156d2ac627084d515612aee27384db099e2aea727c983130e13344bd4e4d80b2188c11b4855917e2152725c5c10ab217525c4c24d048a2e22724c5c10ab61eac2eb4e478b8638aa722c0a905260372721c45d08ae150a720c3b11c7f1d1c3a286029c7b38640f6846d837e009a233c46d0a5a119a71dc4030a1a18642154e39912a38de46a88729c6b21d446587e89c67235444a486988e212323dec7bd10d138c62e1843508ee12ea717c73d04ce0f4c1d74e2d8b8238ae21a84be9c5310d42e084ba9c4f1d0c3c545d38b8216b42e94e258e7a1daa711c477093538863fa889d11d1387e0dc83b907253876223840f09e20eae42388cf10d50ea61d585910751386e31086530ccd38660cb81bd03d9385e0e081e69c2b1a3c6e54e13814e02ac2c94e1182a60c5a707c2030435) (ReplayFast.packedGroup 6 0xc1211bc205046d08ee102823a84c3081c130425d840e0972131c20704c5097e103825e84cb081c132440f87fe103a208c3ff0821104e1ff8412843f080c10f44b18b7612c2282c4f30a09140627985008a0f13cc28345cf8b72173a3bbc5bd0eed077e2df81de8ef316f43bc47758b7a1dd23bec5bd0ef912d62dd84b4895f16ec25744b38b7612ca10ec2030439221644e888490af227442b47ed913a1fb2004c8c900111f6646487d88f8323243e047b3919e1eca423c8cf108d1fe646787f890bf22fc42f480b917e202a43fc8cb10fd20ae465882a91032354440485b91aa216a414c8d51051220e4708882906b238441a4841908222d2446c841115521be420886e909b210442647d391221f4a3e1c8910f85179e46685e68f5f23343d7488b919a22b22f3c89f0bcd222645185e68aef22342bb4887911615da442c88f0aed220e4438576910322242bb4529910614a243fc8810a51215e44285288f6b21fc294447590ae11d2004c7b5001108e610282389d8316e47804eb1867e1b140aa8371062d3a7e2a985b11db53a660c881e68ef716f43bd450f8b66143a48fc5c5123d3a562b08f688c670844768437b8c660dea463c03b118d22ce10388b29ca3084472847b186921ec2713c5c51c4d08be105822e845b082c11644238806108a214c40308511b2e27c86ca82b313ec0ac4229841608a2115c20b0455089e10582268487083412145d58b82175228bc4f50a2d144627a85108a2b13d428a4481880e1202212c4030849109e20184268977170c25d4441880a110213ac20f04e912f62e184bc8973170c25c44bf8b8612fa260c5c309811e3e2e2878e8f0f17143c3478b8b8a1e2a18cc21106310c6e108831a862f084418b431384220c4a18ac211062938461088e1083d7171c0f541e58b8e07920f3c5c703cd1e262e287888f1b17143c64e838ab23bc21f5c3eb1e49386639b8f389c2f1c1c77240b1841e02c2520c5590ba528fe2e38e18947b063c0d94a3b808a024251cc19d07ea07b62e381ec946f10dc2a14a3589fe0692519cea7070d28c626e8dfc945f11c42454a2d88ee1282502c55f0f4a27ae3258726933303fc4b1c1c107de07a62e381e8924300fc048450f89ea1bbc287491f8e163a7a46fc5c3086a150a45dc24f196107260e488bb156e28ea45dc1c90aaa13d474c8a3f123e24840fe81ff03e626644b189eb0b8e064443a8385070622ec1ee8a2d145e28cc1e38f6902e605dc01380f90136079438a87010dfe0704520831514621e5476648bb8a9607f44cc81f313d606442e381ff12c616e474c8a3f0b520e141c18a2d145e0f1c45d8a3d0f323c0474a8893146223840dc872f05fa20d47b08392917707f47b6899890eb171c760487388121192281c45b0a8512163688eb0839321cc43a855f14723a6451f8879147a22ec3c887a1148216f43958e171de228d42428e4b0a063d544cc854902c607bc0e489eb0eea1de437e83df1d8628ba281ce4b0b0215f451e85c11e9e28dc2638df9057e0af46248dd903d23a0a242ca3d1efe28120e4cef1146a13cc2d488df11c6238446a8871116e234444485030eaa10240e4857708e2121451b86a1086a18e42314ef18b823bca70bc5c10cbe198c51b8435097215f42ea48bb90ea21cc2edc5c10abe176a43cc5c10abe1eac2ed487390ea28e474c8a3f147615142dc855f09e616a40fe81ff03e626644b189eb0b8e06447b4838302b628bc1c28a2d078e1b44282887310f2235444e88e3105a0cd417e8a311e6e385c52083df0e561e54794487590ea158c2ad8f7c90eb28e45198e99147e3bc445d8f891f0e21d451e48bb8f223e1a43ac8750f42290243acf8d0b821cac42e8f8a90a722ec429485d8a8e13cc2d4840b1f1e140c43c8875113a232c46d885d0eaa074c24a4f8f8b5207440e78755092a236c430c89d10c13e362e084d91f1717542d68a349d6313cc2d483c71d613e263d58f878b82176a755c42f10d21144755885a9de328ec0fe8ef09f0b185c3264ef1933228ec5198e99147e3e1c2a384f30b5207fc0f9896313d63a5451883c10e5e0e147c28a2d1d631d4c0b48eb09d2b06442e385b91e6e3a540e08ea714820f7c0f28a2f0e56040437e8ef1146d3e1e51f879514820e1451681691f0a0f1c27985470b52141443c889d105a0cd40f989eb1e6e0e0c51882fd145d3e16368838514593e0e756844e9eff258c17c82e91efd3e0607980f9004d3dfe4b18a3501c202ec6074f7d933207f451d4f7b8b823a527bcc34f070d3bde1058ef69eef16bc7254f738e761ce43014f718b0216443b548439196214a3f7c8430fdd3da60c8808f036538ae33e8e2a9e831cdc1fd8f409e570d3c1eb45d78b8216bc3d485d69e0b23842de88df0eed3a8e2e08f049d333dc47958ea30b8a3da474c8a3a9ed33a8c39b8f3907f63da2797c6350a853a8e5208f711e5e28c47b98ea314793dd639a85bd07c63ca637e87769d471e5c0f989eb03220e0c1c28a2f145a1bf47b78f29106f3a8c41b4f739eda3dc675a8a3a9edb07fc4b18f6d1ed13dbe39a83e31c3d3db648f89211ed706442e382f501fe051c0f28083011206f423645d98b82176276bced7095d3da60f989ea9dc3171c21a8ee09e07155c7814e698b8e0fe47344f6790c6213a794c7350b7a171c3bb877507be)) (q (ReplayFast.packedGroup 6 0x43760178e0ea1b700d4707501d8ca60bac80e8260a1b3016c3118e5b85d6396c11b50d7909a1f1286ac55d1de1434e3628316a11b00fc09b908c94631e6451841a780be069c85c50d18aaa16cc3728ed2a19f19d421d84b8a19b16c423b841f09353e962da8fa4a197118430a8045085143262a584cb0b9d431e2a5859b0b9d431617b86b4a187268474f89a2a183134433190bf0eea147429285cf1f9212ba85fc8e711d2219c44d84af0a36173a71ec6631c7a1bf47de50bd8aae02240bb81b2a177152c2718f049a47011430a8461084d32b614b804901c52ece45e8898972316cc2da842a970318643b24b7d9702094c126825716f92e065c0825504922e425c0ccad17012e4e5d9825504922e4a5d9cd23048e2eca85cc041012d42de0d68180a16b307467382811aad42ce85982830516330a859cc0504fe2fd2858c139097542be005801702fd42b66de8d5b0506307a855cd7719e20a146de50a98c3608a2853c049044d429600880dca1470c9c6544cad849e32b2850cd5319ba0a0460a509f803a060a84eced30305426e0238182a133169c06081d6a12f16cc3778762a12b16642e750938b3213742e750918b32135c2e7508f8096423605280dea11702a406f5089809a145a843c04d00a21442842c571095d3fde238866309223fdc3ba50839da63b74027817ca10315fc2c083aea0ff099c151507d8a7e066c25d907b88fe009a83cc4bf097a14fc2c781ec9d27154c7495077808e012c2884f81a0ba3e0483ad05d03d607a40cd846ca0e73c343c6507181ea03ec01347538e5e1d4a788c7891e221e2a804d009082141be2f68314a0db190444687fea0d7073c43450698e6a3c12833c58d093541960e081e8a0c714c429f8468a0c310f407e84baa0bf003c18b505d837a065c0f3505b86460da276dc1bd1db54166320807d11531f0c45450579ede20dc7ba5055837a164a829c03f01bd4146262904f88e212ca5f3c0c117cd41360b48c8ca097099c1d450498e7a0eb279cc19b1e7138f626c8471085e38f27bec4d908e23df2823c5ad0bb1217626c885ca08b15642354f0f8b763c3a42ac5bb085e215281fc72f0ea9365e08681e8997f0bf41f083bb1b2d32f644288da98071fec3e54c018a623d7a5f6cbed180632f46a5828b1801300e13c8287050a300a65ec27f050230225f6cbed19922fbc1418cbc97db40fc5f68289197d410e13c82851aad410613f8d74a07f09f413d8bf0a07b013481dc61b045d40e60818146a06f20cc4728f749d7f1dec75f85cea06b18ac3148542a05f40bc25d50338b2e1412818c4d908a940be16984b8a05b3dcc815c6130ec940a637e8f059e0a173a813c40b1ec5409644d85cea047099c1d7502184de180a777cf7507c6062c17e86fd1dde239280fc18b10630bf41f186fd1ede20c41b4501d901e207280dc6f10ec9406633d878c9e0b3c1444941858b6a126a0c0c185001e060280bc55f202b192c2315013801a024a808c5471ef9403e056802688eb228423a500d821a1302805c72b090940262f38844a00f19f425e492180c22482802c0450855400e33c84b89e3b1b4478e5001881636fa7ffc6271dd108f611e80269ffb01241174f1d8e5e3c727fdc57309213fe62208542917f22fc2484ff790c223a27fac6d102d20f1c6464ff38dfa21fc4724ff18812128a7f7c0a501b93fb63a1878e9fd714f42354fe9886a12e27f3cf730ec53f962b884909fc711c44414fe18dfe1b2a7efc52f0a8206ca7eec04b08493f6e2c784a09fb3012c30c84289faf10bc7664f618b2e151426b840b1ec13f560f68fd3820a04240134fd18f361cdc7e7c7010f0d0c3e18786ca9f9b1bf47944fcb8c3a10aa7e4c86711313f1e2628ecc9f8b192c23584670a7a38ec5024fc38d0a1a0474d4fc18a7a13027dfc3f903cd3ef643388e70ef51156205859f08aa3d8a7ddc04b084d3ee62de818b0dfa215c47487749f6f12bc78587749f6b16840b386d10a093ece2c684a29f631c341fc878e9f5f124442f87ea9f5b0fcc7d34fab81263ea600b817c9f4f1d0c3c44fa59ee6164a7d1c72b0ee93e86022803f093d3e7e02380dc9f3b11e43014f9b8ae21dd242ac52910aa114a466c55111993e660e081ec9e4b00740be4ead8d0e12f2280cead0a0106660cc8f249f2f10d425d4f959e7e3dcc3b34f9388f612727c8c42f09613e3e02284249f1b11e42c94f89814a038a465c55b1f11067e0cf88ca9f17156c7784f839c7214027bfc1e90a8216443c74f7d88163d8c2458f6d90be21da7b4c3fb1c313d867b18e37112a173a7aac59f08163e0c7b147bd895e1a843de88c09e73065c0134f298e561dda792c30902b13c0630c84269df310bc25a4ef388e212c2772c60b1c1d3b6e0cb815891131ee44444ed78b521cbc1e087529da3014430e822e9d9b11c42574e9d8ae21d52746ced31cf3013c2134e4d88ee12ea71ec663095d387630a8422937f10d423141c9839226fa5c4c09711c30104022851091ab018c2a148cf883e3b4a466c5ab1ebd232e0cc80269193122c25788bf90c6216245ac5bb1dad22b63218ef891570ffc70e48a58b8e38f2451c79f1d3919963108664913f07d4746421b8c22086a04dc5c7013522761078e789123092c5c4434386862292447c24f1c9908d610282348607082418143058412) (ReplayFast.packedGroup 6 0x45d63db8466a2e7186c11651718cfa45be08184bca2db170c21a8e6ea2d7099c16b51698216009a8b3c58f09754596397916485bb0884155423d85ba08f416d5165877e1d528b1c4c5152d45863958f0481ef10d407b4f8389ae102c7c185ce9303135c4c0515f8c361daa8aec8e103653f966fd8c9b09fe379261ec8b711723af442d87770ad23f92460c86111810e4666890411aa10e3e6228c3504fe30f21c5c38b1ab636941c78dbc87170e446ab838b1aa50e461c8838d1b39456e20284f70a85456606780d5004d28f62ab81731479455e1859152a2ab363c13c8d66a2a7063c0ac51518482090a8a7c19300d9453617a9038a2972f1c6ef825519e9452621c806ca28f11ac23291458c2a10aa8a1c05d007e0252280c8e31e2a0e4a040c4f30b3e220203fc501089d000603f80010101103626c840d09154506331877b1e16413a89fc193010e06ca798c3ef1e6130060f481eb0b02300289ec1031f2d44ee2c085d4a27306741fa81eaa26f198c26386a2a26b175429685310976163c0f250278b3e409a86cc24d21b143063cb90c0a07f169481f50318a8e40c222ac54708a93d562a38f54848308341205133832e0792820c279208144962e29124a20f165c883450d8c321432656c0a9195944c602182269f7f06747df4fb58a923ed210dc20304350d0e1088342a1db1544876503d86be40f2287c5530a1d44be1868e16a10b198c8428778a0f712fc25e843d20f544b676084e3113222f435347078e161c1c7748ec50f1539be27a8e6ea257132c21784ae919311c446451298382171c39e85b50b25449e0e081e4a24b13dc20285630e02150a891c735218144863738764a23f357c6c1827b1b8d2cc65988b01064e2d82757c6d11d5d409681288da9d5f3abc2824ff7898e3fda65bc5510b563b4a5d5c407080a2e6608184ba96fb102c6f4490f8b221da2448cb7d1756224465b8251173123e648781f303e223e2487c90f03f223b285ac1f311d942ce27b84050e3e1c442a15003a16642d21d0c3a10b2506162018407030940062018405011e15842324d1b89864002667c407080a400a5d5cb7d1756333c1238d1aa02f100c2029016a23b1554288511b8ac613dc2028705032a150a88cc90103fa2432889c935081624ea44ec0a91139214e2668f5d10a61a9a07bc0f708fe12ea886c79f1f9d3df62d3854f02c63df2883c5450b9d43fe27086a2a1ef197c31c86b2a1db16ac288450d8a1a10a23abc3f11f4d1d463a885690ead396e214849a9c372cfc5808285164d2d8e51089e507ce282a5a6c1f912a12d1e33b86710c052c7e1c28b1e9687084410783b09633016c72d488f840a223a490c13d12412b2e030809095932b245654b138022038a586c61715db01241154ae18ca6097a182c6c10609087e01a821e95a31f04408483f8c2e204e021822a8ffb1f0c03c45f780fa1f0c3fe433f8bee0bcc5a390ed067d0f360f98952867f17dc56882bd056a0abc15d82f3168e09dc18e85c50b8e0cfc70d8b4316322b845b28b131166189402d8811102612dc41f823b06c60ff487b838907960f340e88aed06962d8a19fcb470af2160c3b38b4715a20cfc87b837f163d2bf62c2858320452b465a385830af22b443b48afd067e2d8c87f4afd968e160c57e8585075a441a57ecad10bee0bcc5a385830af22d343b48e1a95f326cc573c1f9139d2b462fb82f3168e43b2564cac915a2094457e4ac984a62b22344c2d50c621a22566c6310485263648b81f3121917de2fb9113131a17142e38b0d15ce0d4c1c083fd159a2be2573c5f722262d1c5734b1f8b824432573c5c50b82171c1c0838507fa2b9a586c5f7222617142e38b0d163d43e601a809d043f43e410f510da21a2c8e59189cf03ee263a591c1ef15e307cc4d445f78b062d1c2c2826707620cec15142418bee09040134acb95e22b2c12a8b22a22f18b4121511580c2017416c5113968e16142c183df2046441a11ec269047944460f789ae968f0f3c8838b46a21f07cc554510d8b82171c885c9fb136607f44c9510994e207cc4e25107870217142e3910721e6207640e8a00a20f17142e389ef14ce44161f28a5686fb0ce41be4e1b9c3643fa5a3cb4b079e171c2e28b0d87020ff23b6c76d06052b36129824504a22d1c5868acd220718b4880c061048543fe2e085c7154e27fc59bc1f313a52b9e59b8ae703a2263c4d981f7139d43f64e990e383fa26b2564c257159106660b881989c371d2c70d90e30b8a170487e4e1b8e961e4c8714b1d8952386a585caf7163a091458550fd8f322aa25b1cb3f16c61d345b050fb8a9629f287ccc03018543de2c285830b8a171c1fe8267076143d60f989e4a1e70f9c1f189f0a1e3073c0614a2780b2289a40ec3e114ed1fe63fc881d05d543be0ff89fa8473016411c50ed8b0617142e085790f5a1b9c3b550eb8ca60982874c11101bd439e1cf83fca1cb016c51350e38b8a17045568aab0f2a2a92513c625046d2896050901c9447289c51284c5144527a64a8895b03de254a4f1c9e5137b07cc50d49b19436285c2628a14932f1f0440f499180ba043a4c6c3850b8226444cb898d137926462e389911361265e0f78996932317042e389e903fa26424cbc1f3132d26360fb898c936f278c0f989b6a1c3157c2b18096a1bf00dc2078e530189))) (q (q (ReplayFast.packedGroup 6 0x317263ecda118fa0c9c6464da186620cac1928da0a58b00540068090a58704f401f8e4482db05340b652c1814222cc95fc0ed0fa6205295ec237000a0982847d08f211a119295dc59103d94a161f38e3ca0531e5481450859d7a218c331928503ba421295cc67d0d6d47ee08691389f27023c2b085b1082a3a4c8fd846502e639dc0688f92a283131c8a052b783fe254295ac96503fe293a0b5c14d02d5347e12382511a3d2d364c98b4d13514ace95992b518be0c8467052b586560c7c64352b399d6323c1928da286970d2c70852b18d22382a957c00b002e060c89f4fbd898e3ef2956c3130c6605540d952ab82a2071a86bc66325094136368904c815b02b415349e183e6278255fc5a70b522afa6bdc7b7045a185c2344d3b8c12112400090d7081d2f1e6bd8d3b049a092c1228ddf178e33d4954c043254f185c11652a589f613d40c14d8ba54a362c3478d86a54b1a5c3488df6a2bb155c0bb915ca5331b1418a518f837606341f081de86bf0d7c8c7484780ae00ac089807c90071824447840f108e200a94bd299252d3c9e03a84db1799154e2ab8f2680a7154c0294c4b8cb209d2074c0e918952cce9248b3287d703fc1f5528590c63af494252a38cf21cdc88652a186aa45ca94fc09d018d4a7602d8236a537018404b5299a5320a141438c1ca533303c1458d74a52f33445fa828919cd4a567338ff8a5271bf41b5529185e62d1c359528f87a64942946c3d522414a2e2dd85991fc54a262d987370ec54a1e0a8817c8957147c2558880a50b12d425985251f3544d608091350afa160425d92838a7e0792916c67d24594a060c881ea8f0f1d0c3c3527f9382293c0f989eca4fb003c00583170bea090a93dc00f001a0e6c14a827524f317ec18c5277822248bc53f84e7154949d62ad87a11ebd49ce5518797153d49c6531879914c9249e1c18926a4df29dc3318a72a4db2a843ca8aa2a4d72a0c3ca8a84a067166c3cc9164919f1ba42aa88ce8e131514819430f8e120c3a813c547204d450e09b9142a27f158489f5133837a44ca79ecf3f1e7949a62d98762915b1e9445650bb8f2e42ea83ec19720f93f162af8fc49d57130c75548ab806222aa891c7972245499e23c865ca4cb1b9474f52638d8a1bda930c9790f2e25d292fc64524bb10dc231525b8cbe49661f88feca4af19ec88652558c7a44b2929c04d045d494613382f1054d493e2038403094549363958754a4971cf4796524989f613e418b52478a6612ea842c77b0a4a4212922c9ad0f3226aa921d243155e1e6455652438f2e1e5455552418f2a26b2911ce31057e48aa903d223240e2a02911c4e3244548fe2aa8edea47b192c233523b8c2a1ad291cc2851a0102ce23d80b2a46f166c3aa52358cbe44aa919c4d314f548be917896b09d22a02918c3b714e948be27284e312e948b6081916988ee12f2790c5c31e4110862108510a00f11dc8034107820e45a2453c847114d48ae23b8fe8a45310d48f852278b6a1282903c4e3240d2f2e5e58cfb048e34f2912c3bd14e1488e2688a7aa44307cc4844efb8a6a064c77d521f8cbe0b6283fc2f120fd487621d8542a4370f0c84c5219876a0f4c84c81c89f7b198c7de8ecc9c4338840ef521785e207228b1c4dd22c548561de81c8a427198c4e5423f87d208fa908c1630a09483e05a8148a41b384c071520b9dba145c2a98e568e0f1c1c3c4520989c6137453c520789962a5a353c2e50d4d412e1e9904a8a1b013c286520590822022901c5111e023b72900c5b501b228b28ffc04d044d455e0b89156a3fb0bc413382d4a3f715840bb8052a3f30bc409f4a278496289a8fbc211041e0ea28facb8108553c8e3798f22a3e71cdc79d51f1820619f425f51ef953a07cc4e651ed85ee0aaa8f5c1f314fd47a62e18477219a433c71f859323cf418473251e5885e130c22851e3816a075a8f0c1f31391389e1f88e26a3bf0b6c8eec0650485476e7cb8a94a3b309c416f4f51834a3d447ae51d7808e05fa8eac2f70391474e0fe899ea3a307cc4e351cf831a077a8e6c42109393abe2d08eaea39705140a480f52393017401351578386455a8e3c7a30bb54696041915902891bd637a841f0a2d107624591a50e9d014e20e88e120ee421c0294fd789863f5a8d3cecb234d471606c849ea387105423351c18aba17528dfce650b2546f60528148a37716943aa8571091546e613382a4a36f019c2a14ef3898a3bca882c3e7220946d62388a4a8acf064c2b3519390e221dc75e885f23261dda8d9c70f146d0fb638683ed1fd9451e21a9146a36311bc4404f5989b23d62240c3af0cb612028d7d1a509253a1e2a88e86a35b156421a84649cef101473b51aba28e012c23251a98aa241dc8c451a78e1a0fdc3c751a588121b3465b4eaf82ce3aba8d1c72b0e5e29da8d0c4710101467e447805910014676377876aa33701248b95199a0c606ca8cbce670485465616784c0a32715c42464fcb80a23f2a443c87f110d108e5c08422a3230d4c8c7c04d045946360a98318a31737446c782851a1146262a88e871e0243b28c3c2e7017a303a2b3c4391cdd12561428d0a8543082c10782a0891f123c2b38494a30b054c19e8316a30701dc0d2518180ba02428bfc61b05362bb28bec70d0f1945ee2629094a2f303f40a3426d84da0eba8bbc3c50ea1) (ReplayFast.packedGroup 6 0x3e6e37e8f9a920b198c37e877491e32634245890503fe23c27cdc6631f3526364c69373891624b2947c63d1eb944762d8911c931b26644c6528b8e021d5a8adc7010f3e3eb2892c0d9251d446627f8c8aa227424c7e48fd6997b1cbc2dd847119793e0e07391389233342c61782811ad1240e47b890103f62432476c19d03d515de2a28f82891715dc2459119128523ae47581fd11d923e647c891911de07fc4814577891615dc47b894320d707fc48650298a3222022cbc3c1207d15de24589372052250c20185771296434449d84f3121a06e42cb88631d7a41ac3c88185126a4a2c7eb87290e6a197c7e7894ea0d74dcc2b1915b032224a47ba91248b2f250c265893b0b2e21644388185127624d4889906b204d40062c887628aef250c80089310a96132c2bb890ca6e707cc48b5029a00224c22bbc59b0e5e158c0f9891722b60644494912507c640a2245c9370b7617049b9911b125243544658eb5126a251c4a58471098e2434397840303720f04245893b196e16ac37688cd24ea24943c89057129d122e2d284f30aee221442f88db09161d5420587910bb624c29b9c9370ab64dcc7788934a6e74dcc49d8901121a0094009817f02c6232c4a384c719354de648081ef12193fce0c58ff31ee94dde39a86630ef14dd6380879f1d9d4dce2018013004a43b465b86ed02f914462ab8510a2b71c142e3819d22b54dc62c485830a85243e04581488cd71604487466985ea2b9a2f1c6690bc619aa887d10f140140b68168768a6df0a6499c536d8cca4dae420881686b301341ac8226800304c42268000a6d3181c2248e7488eb0a3c4094431885e10c423a53678a8e3a848135365a5421c9a7b3c42f081611c48f28f6709613e561ad91728e131b4438448699f2a100c86847b58b76130c21784f30b3e102c3da887d10b6213c4344f958aaa3e52837d06f04594d8e5c2824b19614d8633192d6a6bf07942c78ee0a6bb1a1c7e8535b88d6119c20c8e76a00f043480347fd80561ff29acc7a71e914d5e2c7849aa6ab0fec940c0ff25014d4e0bc930aa6a31bb4743534f8e56169427084710cc643fc96b812b269b21642484cbd997a40fa9a5c191269303fc0f2534783223cc29a2c10d12c521a68f2806f10d14d0e30c9004a52b398494a407f8a8e102c261842f00fd415627d9054a683035c642533f8e0a150a41bc6fd0e6a3dbc41b877ca67b16d4711434b8d8a0d2a99dc57f0cb94ce61ad90a89f5701047d553378a8e14127ffc70119be3ffc3c453358afe49d2755c40b1d553e5686886e50b662e047ca5333a1521d92750cea1034942268549089044d4cc63c88f4aa65f0e5c19c83149563016c55880eb0fa6201a740c04b1d013eee30a8fbaa57f028425492bf04c94cb610380a100ae1eba995c5571da54ca601f813d1fdd39d601d8e748357017c0d58090860b053418240e5814a0392993c53d0e4d4c96244812912f54c8e393870526431bfc18b416f89fe00ec0a686c1065205ba98fc65f0ef54c4e9899026a1130144844531d9f7e16447d8531b81fe44e2907cf390a8521a69078868896b10bc26784b49d8f158c7634f458e023d127bdc3ef1ef53e6e7cd912aa63316d4921531782c63d8a98ac5b30dca1d8a989c87110c63f5a7d3c7011f4d4c4607f8f8120ee238409f51af8fd61fbc42f88dd0eaa1d442b891aea61f07042c952118b464842986c7011f59014e0bd8052a6171bb491f530982ea3b7278fcf1f03ad4c1e3768552a60b15ec2a14fc39f863f42981c6dd0dd23b2a6bec40b1af94c063d08756a5ff163c2c0841901ae127297ec55f08d50d7e30d835ea57b07043a183f3075d2f2e3128653257918fe31f8cb5049e2f2a31fc21304aa2f2a11bc63f046d4bee2d8841509354be62ad8f86a5ef4b2435852f587f604343c7858d0b22130429f81eca5e725cc3ca8978a5e33f4c163905ca24b44944a752ef83220792173d2ef143a0b9c4ae52ef85c60b944ba52ed823604545b752eb832623525eec20d041e0b625bbcb77024e2f7277dc18f1df518a631490351c864ba62aa84289c2b373c70a8dc6a08304e40f24d4b99ce410c8208d4aa5cf1aac96452e5837e0792971c087011a09b60138e6504d945d6325917511214b86041808f03563fe296fc6031c7e1b7c1868fe0a5bb06b4020813b23014b6e67e86111bc94b660c89126a1ff198c26a872b21fe22dc96bc8631d7a3b3496ac5250ee94b4e2d483c90ea94b46752903e9c6738cc84a450185fa14047ba43938e5e0f040dc8392a597070496552cf8f4a4a32966cf8d0c054b2e1f78e2ea593228c39f910ca58f096c15252438e7a0f4c3b4520391c2480a8c4c5ab11c24622877c72b0f261dd26d0c0d301b6009a674c19d03cd337e380878c8db3183436c4c8da4862a945548793154d321630a8428909715747c346d989fe39d442586d898fb14c41bb8c6098df49f41164c618c6a090c034854298bb1a5434f8df89813037405381e497f329fc2678a9495cf2fe46048ae712a530260f881f312e52fe64d990ef12b52f8e00a800d01292f865f08c5d039e07445fc824518112f865f18be103a6314a5f1cbe303a631bc1228c6097c72f941228be298a331446d08c7d065a0c7c6424c5d839e07445f84c5198a23174674832919a93176190832f19bd31466288c530646)) (q (ReplayFast.packedGroup 6 0x367e2aa85429b3716d424e4c27984e049c5e74d6d885a34862af846499ab357c612828119f932fe02c888f089a00b440043e18f320f82597c2a31a960722596c2c3027d1d0639f87411d9641ca501c1fd03de280a48bc73f0e823b14839477f816a4b1a394c00b1f5112b606c84a087c31374719903e839734849ce8d9b0e7e1cdc3a1859107b23efc93a933507c21dfc2568363062a32fc0e58e9913f5072e3bf83c105fa32fc3cf87910b22163439481cb1d3227e46cc89fd09c613744f992fb13e912b61f0877f266a3efc69083830b2229840f98e9913dd0f8699a92751f7e1cdc3a183d91a424e746cd83c107c20e0c53084ad0f0b07cc4f744ad924e0e0c49485630e021cfc3a087370e5216242bf85c50322150c2568a6324e2072c52f93a90c0618ac21b8dcd14b218f450544ad8e023b3a1f0cfbf07c216446b643e19a424e746cd83c10e861cfc1b183150e6e0f6493a82fd165e2cb499a8fbf037216a42c68729122e07cc1f08cbf1c3e1e1441d8d9f0fea22148c780e7095a12f454a49178e861cfc18a8da30ac61c043a087370b1215fc2e289fb1226245c3cc89fd1e8a228c66a89e4969f2d3c5ca52759f7e16442bf92751ada49fa7dfd3b10b224cd47df93a113393efe99a93b11a42164449b81fd1f7e29829d8c363070d4ebe4668180a75b05a40b089a69e4b003479253ab93d207ec0f88992a75315549d44d9b9a42366c3a1857f24ea07cc5384d9b8e8615fc6cd927514e14ea69d286e90e4d366e69081fd0e8616444f8899f1adb0fec74c4d2193824e743a189c507764ea44c7890d12121cdc1ec873f0e8216242bf85c50e02158c4dc93ab275a4ebc4e888a31e8a0e0c4e182fd19ab366c33d878d276217a437b8d2119aa421c9504d218492094c69082b51ad94ec63018c610c3634841248cd4a75f4eac9d4898f13824e743a189c507761cdc1ec857f0706270c17e8da30f323d2c4e753aba752263c4e0939d0e86271439b83d90b221dfc9d6838327554eb63a1873f07060c529d5c9c3197e3a644d953a98afe49d40d08591126e3efc1c3416782ce27329d0cfbf126d4e769ce873713a54e769d483fb27524e749d053a9a7421cdc2bf93a9154e3d2c39b93a90f422a9a9d4c737274f07cc4ff53a58c2a184c76953a383de27fa9d0d3a10e6e26b29d0c1fd0e6e4cd4553539f801e02525f6c383126d28465f681c8846f016c3118236941b283417e8a10969f2d3c6964f1f9e3206ca317c62f08813b5e2d481b91e3e3b5a9cec5911d3132c602692a6969f09546584afb95d22d7c27f8b4e959f20841764ac7958e094c1288ace958f2b1c12b8afaa73709ac0e45399855607229cbc7cd104917962f28260918f120c46353918b0e13d42bd9390844308840e4539589fe27329c9c44310194e462508fcaa53b188c94e538f8c1609243118640a71b110c04c5387869e4e1a182c3890609200e2248802a7170e241ed538980ae047403e5387808e4a928e4c58709ea15ec250842489ef079457344eb807e13dc27d80a523910eae20783ab09d5481631290e5240a199a9c2c4a921ca201c3e980eca70709ec60e5381981e35441418d74a0db41b4143827d198541b65fa82791809381e310802f04aa11348368e0e956b13942748ab497b73524703824f17b52ace55984e109ba25fa559c97b09d22aca9bfc57d09710e8e1d18deea64b111c99243a39bfa122461743a187460e829bec7ad0e321daa9bdc15302fd4de64d4937392e607ec4e750ff88922f32208c44908211b663c990fe8a4700ec36c44ab8a4612aa401c031100534ee0188d3a815b0294056494b8262252a434c7a510d105be306816e80ff167c03f483787c620da98bc549262d46262a89188a2f302148bc52b18d364ac22bbc5990aed104e3088412860b0ca4182532f86da4cba908c549242139d63068e74a4f7010c94d4341868249ea55fc59d157d2eae5d5848aa603010c9504f3d85362c32467c5b1119d333e667848a97bb122c79e423d97ba08f27a8c54f1ea14bd62d28490a023167c80851ed81b247b278ec5a11e3908fe387823ea35316ac8d44413807a104a25ac7751e1612d288dc191217a3e02885c03f1fdd0c3e3a2830ea1833814685825517ad39460268353044d0d161a2839d02ae394280bc3250652343a210c5b10841396e72d9017199a093467d5017849209146c04e5b9a7a34641298cb4981708a411385eb001a09d2591c561011a06ca4a5c12f024e302a49bcb23221524c655b85ad1d06396a475c68725e9072e2a2848481033f5c432885b0b4e11c42dd840b262602040e5848c8917122c48b937311d643044a748eb91d6446c2d68937126a252c26384c3128e405c498494b91d6446c2d5893b121a06dc49b85bb0b5e252c39585ad126a11c404088e310ca4c044658946a603198c766852521dd446e475893726021e443d589470b824de488d8e4b21aa24a4498928512694c062ec88eaa18323ac380930091d723ac4a1448ba182122a9a7c793269d122e48688f7091624b49a381fb120143064cc937298fb150463e50b5898a166428e85250b9e3f24766506b9126441a4c6c06f0c723d72478c59908e242fc96b8775112614742e748ef8b3211c439590c091d741ac47547578e021e6c3ab48eb931a23ac85a88ee91d723c44c6934711d5) (q (ReplayFast.packedGroup 6 0x1e94938c73d0ec5495ea209138a43f1b943d2876284b708c412d921ea47f48fc9384ddf8396495a6eecd772562377434a8ddea5131b943cd9288a897155437486470e4d3a3632e92670afa3a3476e516b84ce45aaa24c4c31f21511e3259430884305dc21052ab89ea16c423b92ab1e4241842018e64a88b44bc9fbcecb24b14c2621a8d20a59b0fbc08693f7097549762ad8a41082a3a7c36e871924ba4b328f9c5550dda4c223b3d1f30ecd510e70b8ecaa59b13d446785b11c7e4b32a20c17302ee3f4a7c6c7031dd638fc7c6543b81fe391a3b3c79b0e6e1c042e384f50aaa16cc3728ef521a2425c3b387271cf20d3c7218191287550fe80181c8a87b1cf498a543b839639a41c351c38c96470aa1cc20d041e0b528f9c6e50f3647caa1bd4150ba93d9e2a384c31ecd50d675e8f28a86701d45e64fe3891641c26a8c34f1aa128162dd8fe28a7b192c502853d2863023c97e500d968e101c806848aa85f150c03386b2a85b1eac425542b9b8a338c1248d2aa853192c35d4fe78a62150439349bf8c96157c4df4f9d8b6a3f9a76cc5b51db1128624f84a1082e3e72a13c0d301b63ce47ea502383820fbc8115425821a4b62674c3f519d141b6047872120d9477e1e98764a2d7477c8b55423885e130c7aa542187f6507c82e848b2791507e1fd88eb021a15040f552bb8afa19723c5c78d0f16150495d541d87e607041d94be3807e2f8c06f48a38706122c2b1879f0e021714325871d11463d1427c8ff90625506e15193eb054d3fe600b818f1ff15066151919b054d505e3808fad126d3b2e343848b1d953ba67748fce866b05a43688334a82b16040f24e4d82023932352c63d0d494a3e266928ea827113482c541189ba1a8aa07c8d10ea950363439258a81716bc2ea504f81f201b2718c10d1c613a76263904e89671a8c45b88b910c6234c74e84b2a8034bfc73253f583de269a23ec47d0cb9451e2b0808f228d422e84582a2a37b46f40a353f38afa38829c1c0c109214cf61e083e0922f4cf45c093828e0f245c38344b58cc612d249dc93b07064fd29f8c2f701b205240d69400a4e741747e981ea9277500c9fa93f31276297c93981ff12e24d545519057070a2932939d2731ed24fc249dd40327ea24eca05540185ee471474a9400a81724e40ff8f6b12e1501e2bf8fb2a803501ca0054098f4a1aeaa03c149028a432ca02c2cb0d69500e0f989f8a803203415253ffa38a432c35d53fd9ee63ae29ebd3d705494fce4e68a6f27e607cc9fe42dd81b60b729fed34713f14d062da92272682126a9fdd1c50f6e47b2260c4c109153f0623b86871f8249629fcc2f50d7509ae13582a6a77b1e9491386bb1e7611e49de4f6581a23d929fbc53f1f314fd60fe89a6a7e7269c0fe89cca7e32a843cc8a9ea52b023c836505b9852340c1458dca9f730de41bb92948e9f1cac37e818d07ce3adc47188e511a620cc3a7905b0ea915b67db856d1f711076331872b0b4a11c496b885911a210729f7c3e526ed4a3e2a78077251d35462ae8d50a61f171c18b831324921b2498753ed862e314245dc8bb17094fae02492a6a75b08441058c5082cf4eb40b3898ea7d3291452983c113812f065e08ceb04aa37329f3ce9b0ec94f960a3803f02894f8e1f7867d20f149064d79241135149b69368a9ca7c328843ca8a1aa50719e494153df8cfa4a0e08084bd097e163c94152e1a7aa426a901c581076135c62ab81ad240528260d892e0936f0cc46b849b5941226dc17e89b4982b30b41948c14a7bb112482c529d849a398e731929ca7b7002c00a80e2a0b301643119058a0871cf41d84bfd880e2ff2410c62d23b9199e3e988208bbf17742ef86669a97101420384b909150e466a5839119a209ec6614391a0860e429ecc71d0ec94f4e05493d2a64f02a413a52bf8a5a4c9a8d0c3552665303632992be97fb101425d848a968f19f42458b469627007c5894b738b7646825b6cb6d049a092c5b94b6d96da095c5fe4bf796de2fdc1278c0ca7af050c16586b6a70716348678f72a7034e049eb827d27054f5e6ab828918094f5600e800f01c54f4e01f80e29cbf397c11393d1808604fa9e7ccc52786334a9e6c0110046060a9e5c0170016060a9e4cfd320e94eee9dd8d76a78f1364205848e981300fc8858c088a2f16cc28b53c597d209f463b41c782ae071a9e1c2791a154f0600e800f01b9427e006909ea77f01040be53bd8c863a6a9ddccf104f2356a9dcc61b1ff94ede18a83130bf6007413a53b58af2160c3b142879a160a1c617470b8d0a1c2c92c53b3a63a0b440f546c38e7e1b0c3c753b18f2627829d0c8cd03054e762da876aa66b01348c685ed04594bee2749024a5a31c043c452c78e02072c3c4430d861a1b2a955c5b10aaa3b4a93ac55b0ba927867ba83c125a126f64f289bd137126d64f089b4a4e3109c28a506d8ac23aca710c4b90976197c0738e210ef912762c7858101ae040424e804502813efe39b879b0ed135460c881b2969b1d0c1d94a0da0da33446a88281181d28265068a0883eb2d347df820103ea27ea8e8c15125560f440c1519f983e33c41408d5aa31f384c74849eb8abe1c043cf89eaa0e738d48134fbf969a25cc0fb895a9f53157c1c383510e4d383e30582551c1d3b3e2e68abc9d8b47444f94e338db61b2a6d1c02b233d) (ReplayFast.packedGroup 6 0xf742ad904d070643544658bab226a3a9406088dd18393a965478a4915122a345438a5b0e563a9470f504d84ee0f747c580e111ae307281cc38313dd40c613b899b156e06040b38eb507ba322a76ac9a3083a2692589ca8108162a3246ecb1327aa4b842f748d7817203044b6433580e60cd455489af1d6a235c52a81b704ee2abc1ee85a91daa2a8c0b486d103ae1fbc46e91769dab2abc2d488d7036e16ac86a8e4b152246bc60e91a903ad235e0609456866b2aa450089af1ef60e0c4d78a011d6a0cd2039c07303de235a6ebc26905b62b3416a48d79bae01cc0e489a9149e2aa4826838311ae41c489d8aa5149e2a7455481d914c22b9c8928a8b143607640b48ae70dfa0f9c2d181b705e23b5453f808f20722a548a084c701ce421409f87e523c53b5637e83e7250a409c26c863d2062102c54a919300de040c76a507191ae07645738ef502ee05cc4a1893f208b0bc483891a491af2aa45278aa711ae4032817c2f7202303640a24dd79d6a01cc6eb899b14a629547aacf550e5616a4a0e8f129eab0e0c5214dd79bae0e0c7aa81b70b7e26b42d4872b202223344d3816709e6402c368854728a6268446888db1482220c3f68f4d1346075c2438506a0233d544d6872b0b5206dc2df87ab135607c44a88ab7134e13cc80586d10a3a151ca2989a111a23af444190ef08de198c7a789a49eab0e0c4d74dd7a022375c425944e9baf1eac390944f03e2516453289771556287c1f386fd21aa2a3c55b8aa102d2375c541808f252a411454c842d1f79375e53283e715564a1426c863d1eaa2a6421692751bae15f481754598b521cac46b896714c6435452d875511a2236c4318ebd1e9a516c0ee8e9d14ba2adc94a9458a02326bc42589af155e1eac3908aad144207c44bc90d5152240440479295208a2adc2338a9b0c6a3f2c263945d8c7e2f32808d0d515222a1426c8ab7154605a442e85712021516e794851d20162adc52f545994be2964a2ac169204d3a763318e9ca89f26b44ce88d78b521d3a415c1f112cd01ce46b882b03423ad44fd8073289b4c6c1c34ff18b4613cc71b888125c611bc7f840739056235c75a937280e301c44ae807712d501c60398071142551260fd8974a86b49bc536540f8dca0602939c163191d235e41588d713f6293c0fd897324e64c6c5305273a4e62aa22b6c4cd0ad949ce82b91b5933229c246bc8d713da27fc500872b1d3e2adc4fc48d78ab6235c5298a550b521cac0fd8965226a3bc44658a4b14922944263866325ae503a2b6c54f0dfa15b246bc55b0342058455b818111ae07ec4bb91351de2232c54c8a8f1556131c644899907b1235e46b872b1d3e46d40fd931b12e146d63958e9f14be415c53781fb133225c220ec4c708393ed608690648adb198c217856c91af2abc55b8aa31f6a1b4475488d70ea120ae4158eb5135207244fd900d1552293c82b92cb14e144ee1e987a51ba53c7682b8966905720ac78e913aa2bb1cbc242513b949e26a4554904d94e2415c806c38314c13b0e1fa81911d8645748064f1d905627ec43cd347135120ae415887907b20e0c4d6899b156e269c0c08167209a1c6c6474879a89e20ae43c94490aba513419a882b156e3c741ef913a9e3b1cac2d485bd03223c745218a45149a3f340dc84f311c622048e085810b5a0794524810d23693c7678e8a57286a297a78ecfcd20ae238c53788d31c3f1b44a29482b94ea5154529433594aa2abc5338a7705fa387c5518f1d11ae20ac19a4e1f94ce295453b91a3129e25340c885ab22ba49cc1ef8e1f106a234481f9457a1aa2a42a2ad05714c9514e2d48e96a8a327bc82b8a0090f351447bd89ed13de27fc50086fd0e56514c3ba865f156e27e4805854713e621e44fe890513ee4dfe725843526fd514e39585a9283951464ce89ad133626bc4c985a90e56258c08689a5156e269c368900b1d2e151c46889a11d7a21e448289aa9d4b3a944825435a0163c7428e943511a1513e1c18ea7132551364f789f11402415c4f6513ba2763a62a24c99f1336267482b89aea83b238c386c8d30ea90df60ce83f90e1a0df2a0ac13d0365429600f90a4a7ff3a540b98e76a7c71cac96953d784fa0e5299ac5a30b4e2a228d2d1a5028d4c5e9ff80d927ad3d2ea0a8f4aa353056c8d452f790ce3b32966c47725991c3e23b870f1f493eae7d5918891e3131447852f18f3e4bc2280c7350a0141ee6a5907a9ed710147b54e5581a2395263ec10d27c510463048410963b1a3c58e44c18a6a31f2202c4050981383e3a1941c868f0d1c99a4745805e383a186c745061938ce37f8e32a21704dc88552e38b464c5a210c557084119ce7e8866d0ce64a8c2458e9a886347dc9714401880210c28d7c5a5235d18a62f486289f371e5c7cd52f19a964bda7a2c79f1e893bee29d8efa8a030f8c280408189860202889c54b22252ac60508ab08c7f01bc31f4eaf841e4bc274fc5491d5d3a4e73b846a86bb3a4c1ae8e9ea40b12a4902531187f61d0283bc0ff28724c421a7c34f20ed487617991b8a0ef0d44743500d832a0fd4939447d9db617ba137c66f04de11f2387c5c30e1e487278fd077210e0a92788c471289117be0c888751e3d096e37e8735105e20d475e836b072a096c3be44c18bde17f48064407880a101c26047418e823c42958c6e50b66))))) (q (q (q (ReplayFast.packedGroup 6 0x45de9ec9176a5ab082c1078b2ea557273c3cb89d4a52b2cbca0c9332a4e7083c32b93e6a4d7274c3cc89cea2ef45dc6e9924713a145de8bb867b1ba6232c5a05253802a003404b4c899b32338c1928c88a48f1a7c6e3469b8d36372a909c9df081649b2907ca9515361e5454c51e784163b248cd51e38b8e483a8d7cf3903d946b650d81f913c946a69798976a2ef45dc6ba4acb80862b2a7d9c7b70b6a1d943b4919b1f6545f602480cd80a2128a064c0c9000603321fbc3f722f9277e9358a7e93bb2a3c5488795151501fe4e489c7139601fc4e649db93be276c3ca89dc854f0a9c9c081c8a34b025404c856325d52d064e789d30f2a275259ccb41167213fc5724bcb894a2f2a7abc62d0e4a3d5a8bbcdd320e21adc4e8513ba6c609441228b94a24b04d46e348a78b9a2a92308c4df154900f6308803d081e229c9c7511d83ba256a86fc443084d436e7dd8dc2a1734a5c9cc5083841e38fc62550718d2a373a826c03f027a06aa601c4430c99032e0658c0321b5032e01a80caa063110c04a5003835a42e2115c2770455398e34e8e6297672ecc849437986f2150a4bdc97b156b137c55a48a9823a0baa423c847115219027f8c09d0232261a7c2c1290912437a4c0c6271f0925ee4bd84dd1301261e22284890c12437a4bdc98709c625ea7c8c33b075137361248dcc9f1323347e54f578e2e31827aac62d1f091ed62a387b49e972a2c54e840b14fd3b9e55483e714c11e2e1fd867b0f1539664028e589db3484c4ea4ea584ee0be2743c9c513aa0f8c4e14e1f83223d2a4c2c4d91309314e4a889a100ea26525f3c9c507ca27525ccc38307f92bce2d2924c8e931d245484a5f9366227c4a9474987ca29aa32cc6590e9125062668f9091bb169c2d48a8e9057058c2d187e723c63fc2414cc5b18d209e463b47f5a26a3e2c54c8a8f016f11c433184c7016d1fae39a8b7311c64fba239d31b08e51b4e5369435095f131c96b44739512278452f442182c613cc0dc85a9207e234446d88830fda3d340eb848725c5058641589ee816f16f4440886511c64b542574073816e0684210807308e605840c0447380e6108411780b7191e058c5268161919a293a039c073045e108405b81a102c1108622584210f4e293a210c44b045e02dc0d0807304ee11cc3d3842103023c942d986d321a21b9476887e984ee38943b58c4b07211b4e0d081810b663c9413b90d10dca1554768804f21064a1c0a786d304ee38943b58c4b20051b4e8208936884302dc11784208d4b07bc4fe4473816e112c0d087a726f1112e239844b045e02dc0d08a4f119a06049398a4c88e701cc05b81a1045e112c0b0c161191e4ebc0b08c8f04ee286c10a8e5119d5112e03980b7045e112c52780b702c201cc117844b034209dc5538aa90f5a1cac74f8a9d08e624dc36986a515151b4e7929379128624fc13b88cf24a61b4c02392871e724d22369c2f5252d11ce2398ea518a511ce2aa82771da2447428a8a8b27722f9a225c44b034211cc0c08a4d0d9f058c64544738896068413b855108e63bc45248c8b0d4b3b9c0608c1c88e7056c38d8e868897068455b81810843058464543358e563a7a146c24b197508be05b81a100e609dc1eb828d045e0bfe7538936851b39fc05b422f84ee3ad41ee40bf82b6426205bc8dd066a01cc4d48a4f016e2a2c826822f13f606dc05f8a9d02d242643f287e90fe23af4754902714fe023c1c18a61031a0f9c37e81df0ef6039c32f8e47152a198c7ab8aa484670854172828c817f2a2c0db80bf154e3bd40ad90990fca1fac75e885f201a434420480c10b4e3adc2b88492845f3e2452740bf8b4e1cac96988d11d7a02fc4fd874f201902fe940931b07be3f3453040b791ba293c4d48335206227ec0db844b11ba01cc19a89a9045e40c44fd904d08422a742da8a4f0e7a0e0c53086a5154a02fc05b853f04662a5423b8b98846724f44a08232816f022406b8563127a25040d98a1b009e02dc57940bf953a293c4a1893d127e250405f8a95046702dc50d40bf88ee040c923887e816f085437e83e7031a05a42d184f3036e16f4331877b11c6239447487e7105220cc3fa81d7066e0ccc94981df017e02dc36786d305fe08cc02d88890e6611cc4404af39db22a52352c7a51e761c749fc4421836e293c210844b889629c2210c93f1f2629fc37284210e7a4ac49558aa5152a198c2669085116e286c17286a490ff11dc8f38f2088971404806422f91ba293c4d48335154e40c44fd822f153a387c4688ebd1e264032117c8dd206201cc13b83dd149e26a419a8421209a233c1178f5513f62a9c3d6922d084209dc467822f127e3e4c53f8a4f0b7a2a5421783830e42298450d818d0dfa3c4c10a88e515e6338c672844b10fd413646e8ae7206323744d48a4f066a3e261c18a6120ae4d1c5384f5599d63a9610a8a1a91bb0cd403988dd1d6a09dc1ee8f8b156e3a947c48f5514a53e2613b83dd07063e245508a8f02d2030464592e118393e2699a81b70e561d543a788db0fda297c52d816924353a964cd818102ce322a716c1532135237619a807320623ad455b827707ba23744f689ff13f216a4395900b0da2387c0b4851d0a8e234446d89f31d7a3d343ba85070cbe102446589fd0cc627dc8d68e2d24560234047913105f23e2494b48dd84ee) (ReplayFast.packedGroup 6 0x13b4030910324f643840ca8bdc89db2efc03b83852481133e370876486f7078c35b4347870220820f1c01b055a006c15c81e304ee13b46e584cf183a355c04f801b1b9e194c15a826126da36f20f1c01b0572355c6e7865309da34ac0e484cf00360aa47278dc31b9613bc60e809f056a42b433288b1115e2124407826507120e2c1bd87b1068e1e343b28dd11916231c0f144ed89de006c26782a9057213b2277c4cf00360aa460e82b7188a371c08c82f30392393c9a4849f05ea235c4ab44ed841a18b430b82b7080e3ba4646902d1ee64aec9f344cf9aae133c088813d02722efc6228dc70b9a34a402b80a11b8e373c5de84a901da1f54437884109de13b458e8443088e120c86d8dca899f006c15c84cf05e6140c56184cf85f2006c15c84ce8a0734ac5528503027a1a6a281cd2b0036140c09c840702722a9410682b527ba17349d78c431b7601240ee907513f9140e69585029a530ae400d4ac380360adc203862d041a0bcc561902b1ee64f9c95d8768983345a44b74ba581520a5c55d4ac183fa26aa511c1f303fa27f497789aa923707f44a8469b8d3625d2281c50312e91a6e0ff89d08d331cdc75c45038d32274227bce8f26f1006e00d8dd2821f017c46a401b821e006c28184f70d351dce9238d748a07043c28186ba8d9f010c8b9469b943a1a6c6ba44f78036043c28184f70c4e34b448d87650dce49ca27bc4f71439140e00d810f0a06246c94a867b2731140e08786b689ef41c46ba401b8036140c92384f68a07043c6ba433f8e2e1c940d585032349037613b80dc803734bc08786bb0d9e1dcc98087650086043c96a8617107e4aa48c8833f0676192c3928717070a025c00d805f00c63d146cf854321962ce493649dba2a63c623b9c10f1aea0914673473f80c6478a367c10f1aea092c5df46118b024d5a202d13b174a3322111c2f11ca1043e0878dd283c7276c0608ac0826304c45b8410f821e10143678773191a088c39f86110c3a082c20180510e0230649b28fff27221edc2e28bbd118a390c23083850282078c49b4611880a1dcc367873f0c3a3234105840300a21c0460c93651ffe088c308810f0dae288c7e74c198aaa157c4064a2393a2187464687010b8a4e444628e4308c22a940a081e3123f07cc4fe46d78afe1b5a39fc611021e127a111c611080a1dcc64686cf021e0be439f857f249e088c573473f8e023f3c15e87888d3307fc552422384164c441fd8223258d184620287730d9e043c308873f0d324bca39fc10f080a1b3c3b98611151a1a669a482f11c9d184664687010416184434c8bbd0c2e3b2c15e873f0f11184654689d112ea02ec3088c1a8ee71b3c202810f0eca1b9c7d987b70e3a1a649a48a8c8d9f10143678c8d021e0aa415782b319bd1b3e08782a9041e10143b286cf27aa1cdc7e886571236287474d891f0d311b3e3b987650dca1c7451186991d9e50aa202c6cf080a083c15992f08d9f0bd4367840497bf16047ed4a23a69230645c090048ee73ae42c692268d9f0abc1598dbd1b9e1dcc36789d4928b06440f646cf92f207fc5544405821e101415482f71c9e127c6e18111041625145ef8ccf0e024b9c6e5860925e2288c9a488132262512c1c28a891346272472886ce97bf127c9a489dc928b101417b810f12891016179810f17be0afc154820b03922b9c20289451a524c446a5c6170d6134a65a091a9017230724a2c94505512f7e1548bdf102644c430d90a497bf0724573878b055225145a091a901722dc45ef811f183525168d08764821f374c087813d1a96251414d8c191a5a1d9438e869914392516087813d1a964f7460c820b009245fc1138765191a5084453c385126d13de4538dc6821f374c994829b1a964d8c01f84f7014a0aec15f9143211a460402e922b021e251466f8c8c928b19ac74c44f79a964ca414d9363007e13dc646894528422b9a4a2cd29128913de6a5932905364d8c335904d09ed4d8e9ee8b4f26c61c5c38e82bb057e1d943c68c8ca7bb4f549ec8d2d9a5a28729eccfd1057a38629eaca1d14361e5c5105363969e1c5c38e8765191a2b9c1fd87890b2207a2994cd4b05f142963b290a50f162b9a852cb41070a49040fd91a89a97374c17a8d4b05e619dc33d867d057e0384852848b188a371c994812323514ca69fe8eb90b6a2e048334dc19372286c0ff895c9a97374c17982f5099f429407086b11a96190c323864b25924ff46e393c12732277c8d4807509ca133c5df893f152a00fc994907a9a5b286c3cc8a1e9587323415c82b519bd2b065618abd0f2a2b02695cdcb0d1a373a694c93f0f322522559c4e7156530666738d2f048e2efa34ccdc70d32372a5decdc70d26373a5dccbbd1b8211345dc4a238d16288c6df8dc1183234a45dc936327a9288e34584671a5a4e6433c8a231b8a2f346958c1b0c1200ac9ee4a2394462ef6222844717794f560159412a75f3714671825517754e669f08a1ea703046c0918bcc9a5b34b469753499b8e4d2460e4d2d977e093c6e54b858ac60e1a5a7cb4f1a5a09241278b849a5b33945de82471a59367e27a8d9ea6c737045dc824f1a514d262448dc285530aa4a1f5177a2ee35d294ac7650dce189c939d27325294bce547879915152e961238ba4a5d7053400451779ba645dc34d89d122ee1aea94ad2950ec9)) (q (ReplayFast.packedGroup 6 0xf7c6cb434f88e6001c3bc83810f4216a43a5868b0f220ed42ad8ef1069e2a8a3bcc4730f2207ec3d0855b07023bc47674473800e34ac3c889930f4226bc3958473079e0e040e4899d25a61bf44688ebd0eee24141ef8fb5134911ce69587a1135e001c4c985a90f220ed44cf81b90ef244d47c589a51daa268c65e84728ef31e844d781610f220e044cf899d13c2268c74180988313197c0818ac2800f1e9c6958791076a001c81690711382263c3d08e9f13a9001e3c883b5000e40ac3d089d51f162a6c4e44007800e1e841e781c91a561e441da81f11dd23e2c439911111ba06dc2df872b27c6234446d88d90fda22f40f789a32132056c4ca935105ca269c89b84f310ba269444189a108de3d3a003cd2b0f220ed4003898f205627140c487a10ab61cbc0dd89d517ce3bc44e48af311a21fc475e81df27de1de407389cb0cbe2b0a003cd2b113e1e846959111076a1e4469583db04ee0f6418e8f8b03de26b44d1899f15e623443f888351d7a001a774c1d913d134ae3d3838507b21e442e483b5205a43543d0822f138227544e485a51dd226cc7538d2a9dd327543a78ee8a05b1e442e4902d13a541c63c885c9205b1e84039502b8f4e274a809c5c121da462422c8e6ea00b07c44ae4dd7a872375c0134f298b564c1a695c9c3139234ac79447eb83761faa7f9c5bd1fe53f6e7b2849e954717240398a0113fe2a8c4f84fb792ee1cac0e483db27c60e0446889671d7a2414966896e96ef267c7ba899c96d706dc4f847458e8a3592090c12125da2dda090c12f024204ac5b5481d933e0f8c4ce46fb8df620745334b6f96de25e2721c9ff07ce29925b7cb6f12b51bee88286fa82c31e8472189d51f6e263c0b089c10f220ed43d389d31d3f1cac74f8ab713993ede0b08e430f220ed43d087a713aa0f644e9855d0706270c79488e311a62bcc77889c89e531bf47948f1307be3ccc4d94e4382c21e442e483b51aa31e841174bdd97ba25e2621c9a306ba26823b6d05d279105863d5879102c21e843d389d3155e2aac3b6838510e627fc3facf8b226a2a3c54c866308e2131c4cc8a750e6a1fd428f85211f6d1fd67c588dd03721cd43fa487383de26b23b6c1610f4e25dc5de87a713a6354462146fba1e627ba0b0cf8b02c10f960fd89aa82c30f940b044938ae221cc24943e58f221e8472183e5070a268a1f2ce4307ca149e1c289ae87cb0ed457988d11d7a3c4c1c08393870a2672003cf130e5606dc1f293ef07263ca43bc83950a4e1bec0ef92c11166001c3b64ee98706270a721ce4303de2722721c1ef076a275454dcaf311a23af4789838113850b9e1c289aa82c3390c54d87910f42058417384af870a264a173c3b51aa244d44d789a3134a1cac5798663095d05863d087ab0f223aac17383cf1dd2264c50089f513e227841c181609dd335444d789a312a2267c4f0934f133a47ec4d24a9b9c861eac3c883b50f423ba47d985a9153628044fa872b15e6234446d8ebd10c22a8c4f883cf039203041c089ef0dfa24143ba89f70cbe040c8b78e4708de27cc26c8490954727d44f0838113dd2a6e4cc83810b520ed41a7c34f152229ac52d86d39eea108647188d324990d3e1da834f234644d42d4875511a210843698a76884344d42d481b908422a6c5518cbd89e632f2210c5bd084211ca7d9c9b31392275489a8af30e56272c76c84af895e2342774c7a10f561e4475582e7079e0e0477442e78392038446b82e705f2303a774c1fb1d9f25e44b6896913c2259a755c7a10f220ed44d989c913aa2bcc39588d11d7a0e044e189051eea3f344e589c507be3ed2721c7ab13a227f46a889ab1c861eac3c887a1155a3a3e4cc872b0702298c89a8a97151a29cc0dc8f7511c62dcc55b84729c871eac4e887ab2891383e38583f122d536fe12a8cf09b770fec07f8d292872035483a4d179a2e41921bec37d033a0fe49d94d2d90b6234c8dd4d2b91c6234c5794d2981fe47e25a6c3f11699345e16583391c1d2ea62cf8eaa96df0f944b4494b92962ea40968b6e99bf2ef44bb4ccf93a6310e0f889fe97bb07ec4d74bbd935a07ec4e94ac3958612fa5ddc1f113c92cbe4e5895309922722561c4bd0a5a288e2be85d49407015c60647459a0e0a0461545f7805e095422685f70e89257e4af8e4712c1203e90989dc86f32ee4407437786ee0de2202c40509ae131453d441180621042463c4c909be2a52458c08f126d21be93589d083c725d40f18972826321bc0968130915f055418944f79dce27ea277c4ef09ed21be60d81271775203e6e28bbb089236fa3eac04304591ec603184628f1b253449f87738f2a2522370d26112e51a6e00a90128ccb003c18941a788c2011432691c9034e18a22fed34715cd140e66792c889df08049bc44ed83222b9a202ca7f09862a521bdc4052276345a0f1c79912ed006e6e981e30ee6006c0f1917706f62a9427684ef05a218c438085c5059e4b1c3c48385098216444d581ed140513be66f83fb123d13b60f1917706f62a94646876522421b9454f8a5102d2006c33584ed06be322a276cb2f0586288a1bdc1e306f61aea267c06115960e0c121437b86f6078c00d84cf058a0a9a267c37b0cf60dec00d82c503c62cbc9f58b1f0092191c00d837b0c6208343388b470cfa13e42fe84cf2732192c8f38eeb13be) (ReplayFast.packedGroup 6 0x273c003835d154a0ce4646852714e20f3c0e48775070229823bad3e311a23af43958fcd120a0f7c7da8a948a4f001c1ae8339191a0e241ed800726f24c6c07f82f114c227848088a8a86bb0d744e9838521c50d761c0835c87270ce44ea81fd135d0d761c2833906ba001c646893707260e142938ac113a1149e395859b076a149c92688d11d7a270c4828775138a50944e54775876a166c92688db1136234475e872b120a166c760898f138e272c2a68e3121262722293c3850a4e07f44ce45278e56166c37e852703924f8c0ff88d111b63af444d89050eea3b040fe89a50cbe2684a1d89508a4f0f3c8e94393914a23aa1aec35d000e229a1aec007067232341ae885305cd0d761da85270e5e0e242cd83931d0e270c7e686fd11c623a485d88d31136271c81f89c906ba28d64e6910709d23ba21c9ca3503fa0e4a51ac72f0b361bf47ba83e303fa278447490bb113628d42a2893b070a310a51ac59b21760e143aac9a30eaa2682293c9d503fa149a475c9af268e29da452c1fd13a9214e0fe89d08f13153c8c14339870a0ce23a9cc771afe13fc6c744b3a442244a228c54521f50df638093f70dbe51121a8c1f313e10d36107900f11490ce6003893706fa2f740038351143626a44a1893f154e1c041da845114e20f3c8ad930d07e63b8c0e489cf154a1e4432f82e50b521d4c53f88eb06722a544b9906509aa039c25943398abe1c0477181c107e61d0c2e28f310e1603fc340853518c23b24a228649069a0ce41d98271056646bc04588908ea7286c2a780770c7a214c4758a9488a3001c1a889a90e021d4c3cf84510f124dcc0038a1b14fe01dc3cf838914c2062c352c00714fe2a744e786a502c64d9c54547538712001c1a883db26f2001c51a875295373b8407b857d23e528d64a1893f07f60bc43b6808b1b751d4e4e78aa514c226a450d818b0e0229fc9bc863d00ee250c47583fb05e203fc54a84cd1ea2058c0f481eb153a160429890768e1b26b42cd89ab248a0b941f08ba91b2e49544d1875312a10d4600383510e1a24dc9ba92448e1b001c386886fa6ea24da3c4c64b1f511c361a8800710dd0d460038351126d11463cf87010dda1554a2589eb1ef20ce476a435186a21144386899e8ea71d4c4d0470d8e023b8c1f98d1688a30d4454d8e8f0b3615341a887011d560f3c1f98ee30392197c0fe89d11372114410085cf12a613448328101139511461728899117a0804351895309c6137426889c71db227221a8c35108a24dd44d5445186a2263c4d6870108a21c344d3475583fe173c4a884d10ea73bfc4d2470d876a1cbc2cd88eb134a1344883869b8e1a2252228c1b9135a1cbc2cd83b50dda15547bc930b1dba268c2be875507c2234428c854b140a26844d281ff1dc225421a8c38907b61a6c38083b50a9a3a3c2cd83510f3e3ea43c481fd138627344dc89c7031601dc10089532506272c26590c9085e225444b88d310861f843a98a3508a11e2637685550e4d0d463c481fd13a226e41da854d07c227244e6870106720d4470b8ece9dd3254c2688ed99dfe272a767c90911d60fec4e584d1220e080444b89531086036494789c71e863b2c36b878e8f1315341da8f79261607f44e883e113911a6e38086390d361e244cf89ad11fa26541e7915b261a3b8c2cd81c913561c64172912f225a26843248eca9537456c75547898d361c043908fad1d551a6e1c483db0e020ed4392834d1ef20ce41a887211db63b3c4d6890111fa3d144d58a9b134e15141f089a307f64c443c486150b221a6a54dc9950e421c942e284f5261614547ab8d2315353b5698585150806109c0088f449d9f1c8438083fb0f12164410081fd03d203fc4a94eab83fa2712437c1fd10dd3a7e0d28eed0b9d3a3e0fe89d2923713bc48d89529c6b139426f8a789b2f166c81984d12049354600389ce9a5745c454a4cbd800e2b9a5eec007126d2ea62cd92fb20652bce06084c708e24bd237ac5b10de92a8e0fd899a9537342c6a3824717ad27a62d380c11f5e4262470c72f0372220a246c87710f6217c3f7848d0ae6075a467c1fb1341227e3c98af28feb151c5d4477982b63bd40b34007800e4be239fc40b02c64b8c71a9098837706ec4e246a587b60bdc8e2880d262d1a6ea1394068d131e4c4ea44b59db22742239ca911eea296a1a7c7350729062634482da82c31bf425a409382e2454a003c00701261eac3d38aaa8127001c0b087ab0b920ed43c880070f4201cc0498aad0ab606244d581fb12ea3bc474741898f4217241da8791070a01ca049c0070f2217241da87a102c2024c03941618f562742049c7ab0126001c35240938f560b9c003c09320561e9c0498189000e05843d087910fea2aba0c4c0931a561e9c66f41618f4e27fa049c74b000e34ac0b08791076a0624484890d131e26cc3d089d508e60d3c4e083d9066a273404989c91f5610744e583870e0a06748b640938b56156c47084f503821704467925d1f1a1a6c39f809288e73e2c7d9434f8312001c7c58eaa83131e442e483b51aa2001c3c8834f079e072423987a10ab63bc44cc83810b5227bc50089f50e564f8c37e80c111a23fdc75e89f703121dd2239c34f079e072423985a90e9634ac3c8838103f627a44b381c10f422f7439593e31f6e1bf446888d712da3af47fb8fcd12de))) (q (q (ReplayFast.packedGroup 6 0x19bc9f343e18a320f82029c05328991dce0e483d70786061a28ec3d9030e4fa41e38421877229d21a7c2f701b21b5c9de405383fa014a17cc773129902fe3cb8a9080a7172402980bf05f2028c0c38791261a267c1e0928d13590be62e4881d259e4902029c2f903fa0e0421086e7017e4b3c2ce88fd120226ac42981ff069e3b044a8851b0a3a15144d089a70b66430c0298f8107be236c4d78fbd05e226948bc8a9a90a7224c75e8b77135e1e6c946442183fa26b44cf838108424dd41e08853135d10861c089ad135623f405f85c912360bc407f8421135e4f94a104421933a267c9d8901113450d3e760834e817f02fc9ba82f903fa02fc05189af084226b4451c7a52241108605185c90392267c1de81870b3a246c98d8420903b26ac3cb89ae8e1b0f2438640bf817e0be62e48999123502fe17c81c9114607f44d580a30b92267c1de8187037226742ce8f690dce26bc40e873516ee1bf447188e921761f9c44d834f0a8a269c77a80bf2185236e39b879b0ef9228e0fe931b256d1c361de8a7485f3438c0e480a30b9221541e488a305c20be446d81fd0e19236e798854100361eb492c82b325791c361e4859d0b7226ac4ca899f22ca06e4397870d24aa236c28c85451342218444289a708de1bb489e90c315e62692451c1fd0392028c4d689ab132a0f241728d7490ab061c1e481c8909f16a4470482b898e4d82405c4471f091f8e2a38f58830b061475c47df97fa41f208fc11f14051d1e0888ab289df0444277422f814608ba137c74704dd1f762af925e8a77028c791430781460c1a260c53b09811dfe051901a8efb028c784436181460d821eec0a307b90f5e05183d687b3028c1ec47778e7238ca12dc3e304b51d5632188a28e7f0c744da44a18bd63a32203d24f094108f6203823c830b061448b46d389f63fe232ac24f20b115960518e5e8a9f16cc90f441d8f26107224ecb6d17ed10061278da287ab093c65f43d187823b5a11bc24d046d0f3e086848b1fa50e565fe93e51f010ce63cc9410830f1e4400d40a38146001c0c389ce860311dc8308f21037e06f424e802681470e140038339126e3da41c280a3030e001c1c0893726f226a419c8187000e29840c58aa907a229c41f181b907aa072449f8943076a159454582f501fe0f3c12d8a7f0fca1cfc84c8f5b1539028e1c28007030e2a94554838114c224dc9bc8007030e26a4051854f1539028e003818706720f4453883d5039203fc39a85bd03720ed427985a302c6028c545873f213229fc3f282599106281423791da81470ed419c83d503920f440c3800714e20f8c37e85a302c61b4c12c87350b7a06e42da80a314fe38c454a86630efa20ac47142598e6a06e434a877d11c61f9c78a93d703ad028e24183b5000e0ce40c383d114e2058c2a485a309e6062c37e83e30e6a16f40dc893d1e2e286c18080770c7a06943ee87df0fc620d4441887d1c6e202c1ca865501461004908860f04b11b4e0b185a309e61cd42de81b91eea238c3f38e37110242640eb92e308de2a2c05a84091b35153e19c83d507a2153a2b2c6e70f4a1592352c797140115962da8e551e76164436b873901ae22b479c904128110e4e2be858d0ec50d6e17a85c3245a47c48b881030a6615f42c6814527ca48320c3c007114e001c0c383851235061e19c818726360e4c7a083851386275437e898f03160ce44c7854d05ea0f541e887a5079e26e41ad89c700ee272c26585650a9e27322b2c4f310aa18e435d4393830e27441c28339030e0f444c7854d2636270c4e28f6913aa3a1c3cb87350dfa1ddc474889b212627241c989c724ca28d21c9c7350f2e15342b68ec113961594726842d1fe5061e1c281fd0672061c7b489ae830f07f419c800712364c6c4ce86fd07a2267c39a81b901fe16741ea85b90dce0e4c4d582f5079e0d6c4d089a50a96061c2a7cf2b1de9061e4d0842f0f4a269c27983db03ca14c40c38541110e1ed4393846f2682268a1edc58120010f3e17a87a528510e4e19c899d0dfa0f444cf8735103a06e42ce83d503920ed43cb90bb16ee238c47487e711360d3c2a289a71dea02fc621434fa1261d5219cc339000e2a9c1c290fd06730d3c19c800707262aa21a7c38507260d3c6a8435d85ea243c8e5435ba3e2040c8a693e5087a025a1a7c007069e0e4c9bc434f800e24dc0038393236a001c1c989a9070229841e7835d071206e41f183db05ee153c1c483db037216a419c8007076a1b34376835b24da058c908887110f620d43f7834f0efe075a2a7c35d07120f6c17b800714c20f8c4d4818b0f220ce41da939901fe40bc12d8a8b109e1f74a14800714fe153c03b86a5034a15540ad85151dba10242be91e51a550f3e5608393079e001c2d483b507021b4c5304ac18726001c9bc827707b6001c475c999126d1dd6696889487270e145ee838511d60e141c98775133227123bac39303fa26644cf4393870a001c49b83930eea23ae003891a914b0bdc06a890e8eeb0e043ca938b0e5e0e242cd835d06720ed4429854d03fa3a1c4e186fd1eea3c14474889b0eea271c07f9229205e272c26289c890a71e541c4859b084310845bb4775a192135c4e589c9020240ba293c2871b210d76003835d154e0ce4003835d15520e142938bdc879f001c0e483cf14e1149e1c2835d000e) (ReplayFast.packedGroup 6 0x1b74187483982063f8a40ec1b7239d05960b2897b12fe26144c547558b12160c81a8f728e8f155c3db908722e64caa0b2cab50e8e2ae426d8abc82bb05940ae80088dc316a40b486d1266d1ac61da822e8ccb1d0c73283ae8a9f0bf437e854e8bdf166c2a68e9e8a9f40dc1b445218cca41ba245c3b900e511ce2d98d7088db0d4c905428d88e611b468f828c890f492416d82d50c622b346308017264111ce2368b8d048a2e72236cbaf1a3e334a228c5ed062d112e36391848807005c18b4303835623540484301830e01ca17cc3c7089509b60108015001a00748fb826c85e34a7c9cb8302837b005c9cf409b8a8a1e54805405383fe014c9a381bd01360bc47b48a76837b014c04d819105e206f4783809b129a11420dec96926aa29da04dc05305e2026c17c81bd0f2250f44958402837b07fc2e4805305e2026c3cb82f9268e24ac0de42f981361dbc17c845081c309dc070409b8a4207fc178892b0ede11444968053032216744b48301090e21d48688ef502e605dc88d934b0f6e51040138f190b1e026c536843d232a11b204dc76f032221d41c1934b0b22295c37e892b125a446c1ef8ef502e63c640bb8027141e13d42b1848b08e63dac04d82cf056a49bc38a88e089171dbc534854f0a96132c9378ebe86bb477c0e441bd8f2224b44b48a730ac60e149a58a45037a1dcc2f78183114a122a180c52100a6158c243845105e20644496896914de29141c181692696295c2c0858b0b2206f42f7818321360d744a7830114d23d84535435d8dfa06f42c78545125a29b43588a6925fe29ac8bd889325020d7475e83df286a1dea358cf61244e29aa290d34700a511460ff845100a64d1c17880531ed625a228ec4d7218d114624385c90f5a0bc4029934707b229d452283c700350bc60298451124e17241c482f1070a248c17e851d0f22148437285b30ec616440ff934b11e51486491821112724f340b48c8288a3014c22885c905e21e441c483850a3a100e2d981911dea1b94868876308061644a2081e488a307fc2e482f10712121c28e879100a6148422885f98ac619cc38092a30eaa1c9a292d31321ee508a228c5c905e2138c24385210f22014c228864b07060bdc4bc896512ce20dc32f86b085ef0bdca1444518b920bc42718389090e147429087910372014c2ce85b908a2122c4b8897912ca25ac2798735077205a41c189671ede20e441d8ea90fda22147b1902703ae11bc204896d016a366a245c5630322171c17b93df0706122c9a588530b02162c2c881bd035a1d8c84d871d0e2250bc09f452185e217e402985250b920bc424384e30dc23a54047934b037a1482292c2f10a4a17e624385c907123da428e45258b920bc41c484870a3a014c3708383269606f42c88581032221d42b184e30f22171c3b190b310a63c64290d09b1a51138e1c483d7242a061a178c48709c60bc429081ff12ca259c82b8ddf12f10b7605182dc89c7014c17884e30a4a0e140c890bd011e3a5443a94470c96470c9ff84671c76249c49189eb20ae2532292c05309c60bc474a83851039138e02982f109c60e149ef81910b8e14940298f6b05e1149600c85f9124e248c22090571b3e1c044a644e38a42121c27183b900a60bc49ef848b08a20e242b1852511b624ec029856305e24f7c245838922ba245c4298633124a3d8452c8a8320ae3b1c542492594b62a3c82b8ec71521214e42985ee922f24bc7b0893291b7056c0b48853127217ba292c05327be4fc449d83d702d2149440ed3cd1ed514962b1848b0322171c4298c8f03662b942f787150bf22822271c05305e2121c9ef85210b3a290c5238a4b2192224c75e8f7526aa2952178c2f109c6149424381cb00a6064438081ff11e625741fd942103d61e3c963808d1646013416882bf0fcf1c844484525a45e121c2908053071216742e481ff256a25d44b3896b05fa152c76088971086149431987e70f3636c23f3c3b9245e0e241ec8d988a4b158c0c881b300de257431e8f5d283e25ba271c2f1090e138c290c38300a5138e2e481ff256a3c744bc42aba1160aaa243c38500a511ce0138e77209d0bc6178935500a50bc602982f1129a249c82b893c85e3245c029819110ea0e242e3859d0b92158c1c28383124a24a41dc934b0b02162c2c781bd261e3c642f788db08e6415c17e8a21090e006c5db8ce107ae09441788d72890f1c5439085430c6a2e4c66d8caf049e2e0a239c59d00a60e141c1934b037a163c492819110ea3c642c589290772158c2e38a6714c6282c2398a59103a3b842438a5d0e3a1c8432491231f3a11c452d44878b8e3acc52e912308de11c452d846b26b6119c2998437037a105c7d2447394ce1cd402981b90b3a16e42a58ec109c618f44498895112e3af43f3884325024d2c1ef85810b1616440de90bb26ee17bc292852114ba056c22788810602075c24384729253290c5288a551eea1bf41f1873511d242ec44d8a471252292c4a7c10126bd24a689184d108e2441c524926514992496494894f20ae249248bc053071217241ec891700364d543d6493d870a248a48bc3c1077224061c28a5291c3364c5ec82511a1911b60c8846c91b70d7c3db804d2139214e0c885c7037a3b6c0f28315020217d436386d288db07948a7846c903b1c0c51b40538b92014c48d46758cea)) (q (ReplayFast.packedGroup 6 0x47fa77dc2771f3d345e13b8d1684df09bc0e44ef7a05e0722776d1fd03913bae8dc81c89dd33c7c0e44ee3a046072276cd41b03913b5ea0c81c89dab09dc9064ed184ee4b82135c26b03913b3e9fd81c89d9309dc9ed456584ee1592763c277231d39ce13b8e729d8709dc9dc4abb84ee2aea757c27722153aa690081c89d3f09dc9e04e9b84ee4eda604c2771811302e13b8c0a9ca309dc728435984ee0d62748d1c503913a3e13b93389d1b09dc99940e584ee0392409c27710253a0613b8e809d1709dc7684e89a632072273bc2771ded399613b90a89cbf09dc7fe443188620722727d2430391390696581c8989709dc6254af395e60722056c0ad039138fe94681c89c7347b40e44e3384ee40ea718d251039138be83f81c89c03412c0e4423d847a0722560cac1039120fe13b883e961b09dc5864afd95fa07226fcd0c50391375e13b8fee9b7709dc8984d8584ee40f2556c2771d21122e13b8e4e816309dc05843e59c5e072214cc29903910a7e14f81c887a70f4c0e44297852e072214dc29b03910a7614e81c881b7036c0e44295852a0722147c28f03910a4e14981c885230a440e4426984d20722069c0d3039108a613b8228844f09dc11342f385e60722071c27701c509d613b8274854b0a940e443dd84ee0f721ebc27707ad099e13381c8819f033c0e440d581aa0722173caa501020b9c55589d107ca07c424589fc87cb0f944e842e78e962a94040888713a2361417381fb13a12a5e9828f5e94c707c44e848878f224be23b8c19d2365020655289e10f2236ec4ba8aad0102233454f408193fa1e442ed8a810a8e44d454b842f208e2a3423889d10b4616f4279855b1d6a3d7c55585810e5602043b8899926364d2c5398a63135606e40c588869b771e444e8884b03de26aa4f0c9751b7626ac5528aad13a227845288073078e375a4f0c9e11baf3ad455549e18702298c4f08f8b151927864e881ef13fa26644f08a729b772a9475a8aab13a20e146c2448b89163d2206cc0d90391215e42b88e90ef5368e01f8047177e068c6454da18f224c3464647a19b4617243d387a1155636844e84db1a4b63f1a6d1caa513a207cc245c9d1091627f40298aa48917274424589fd1b463cdc5394da38b921e9c55583851b431e446c2c2f914a1122e4e887a10b921e441c2848b14a131d66c28c75066233326ccd2e5004d365e09e8f469b2716bc3b54d8d86a60d5428a4d8b9b1209ec6b14d2d9a5a1d4c1448c21185a13fc5f44d71839e05ba55cc0d71571282e5668a0a979720145e54d2d9916370c27f8dd08eab195c301401380261d52470c01311c124e60098938820f004c083447d802611f2695c0131b4119d60098674869b004c1a6434f80260d3a3b6c0130ed934a600990449a3f004c6eb4d178026420a43fc01310fd336e00991e2997f004c8d74caf80263b0a387c0130e1d310e009925697fb004ca004bf780263d925ecc01327cd2ede0098eea9767004c7ea470780261c1a3a0c0130e812eae0098ffe9753004c9814b9d80263ce25c1c0131d5d2dde0098f448863004c2184b6d80263bea5aec01325bd2bce009929095cb004c8d34ac1802645620cfc013033d2af60098e649573004c7c04ab580263f0a559c0131ee52ac60098ec8915b004c4564a9b80263c62548c0131d3505d6009817494d3004c7864a67802638fa52ec0131c81180e0098602804f004c0134a5b802616c427a91e894b3340c13f8d629247248c6e346658026199251bc13d093d28d66e58d03050a3622508c0131fb5282e88b86b293b7004c0d689da940b0f144e94a0385520acc94b49e3878a287a4dad20714fe2a542668aa49237246c9bc49499372001c4f14947a45e49dc4b9422f876a26e487a822e92870a6c72749359a16374c1458c2e924733f41458c248803112420048f9822a2fca384d1071c721c22259c8f9096624360298908896712cc47c48fd836a1402151c2a3039123e649f88f90f4223f247cc923127e001c1078211121223e448988fd0f2223cc1e383b9129224ac0e0904291fb248c466890c91f32424491893f000e008c00888f9275a4e8475a879105f2252247cc93f11f223f449f8909124616ac372894926620be247ec90903de23f2486c0070416008c0088211030623e46284903a02e428c62f42a1841e082c1508a1087230a8c1c881c891f317fc2f88eb50ded23de2bf906686730ce452740fd887a03f48a746018b9249fa19cc05324fd037e744918d0d921daa05dcbb30671004e5d58012804b1e8497c40218a964242009c9030026158c47b890d004207fc4a140219de2232c49a8947017613846124013802600943008021079e2ff2010c0130042158c06f8ef111f125ee4bd8d9093170774558498588f2126a4c0c839027d1f9e3f3828c92ff166c8b049179f424d6a487c90f122d25ee6e9827b1ad1254622c845f0a8525366e98d0b04fe35a2377ca8b098e2a5220fc5b30dde4e9420f861e927b16cc8ce4939841e4082499ca4f077229c2497c3c3076e271223dc0d108f6489a496cb0916ba095456b49299b16382a493cd89124b360c3478d8c922f37c434b8e00921f1a4434e8df891e7014c03948f18e5623c2470c4f50b62035c8df48dba52e3a2c1c848d58a7e118a429c981121e4a9a350c4c71056198c45b86a0861f) (q (ReplayFast.packedGroup 6 0x373c13f8d069d6730ac6e7828b1a0d296652c8dca88a3089c114800f08a126fe4df864b0abe3acc0228869030a47d27fcc8cb1edb0ce44e04a2f898a28ba731cb470d65364e8138f6d278d1a6608880e08cf319e497845ff8f361a62186c5ff0619032e14080ca92ff155491f40bb8f3202ea3cac79512fd324e1268e6298bb31746494c178062305a502c3c314090e9e36483a6901308344044755841e1d52506c0071b2503f604180fc88972834152437386e6112a362c2110d8a180a2fcc7370f3a4b443398b770eca0e5c051836d0bf20e1a387c5ab13f115a62e1870e892715a42494ff79f963f7485c4fef825e3fba5d3c40b174d3fce55987689fdf3d9c08b87f49fc701940a34f278afe480a774c26705b1245e006891698a705fc1b049178022003c48b4b9784922e5a32cc3c90786294a17cc31d05f101c60388c52874f0e9c32c430787d20c1a734caff167a0a145924ddd977e2f543a68bd69bb70be44f64dbf9c8e06f483d4db99392271c4a98f2713710c36558830c9b4b455c0134d95975a2e2c1428bbe9447288c25c4a5fa756297a69bc0531371099632980a104c920260528065004d200602c8801144d200e55e83b08f87223c404888d100e1f0c31180590c1211244018641230e01f2648d2ef15cd2f160e083d68eab189c3aa4ba78986379a1dec92f148a0ef44e04b4994c2014c4e1497392e62bce02989528e7f0b2c0a241a78c2a069a285c3830ac6028c2598fa5000e0f6494c86db0eba1b8c38e87111922386437d850b16922bcc6ed8ba727aa1cfc6d44ba7978a0a645d38d36978b36fc5e24ba7849e09345d34b49814612cc0038af301022d24670d21715cd2d266ee8b4b169218c4630450b87060f6405184b31922386437d871d0dc61d7436d80070a1601845668ae715e6485c6ee808099232ad41fe450b835a028c367871d07064a646d280071f4a1cfc67883251922092463143b394ce07241d94343814612cc0c08f250e520d0c0a9850b1dd2009a669d28b1919324e6fe86971c152ea63808ba924b1321e1c18b85970a1c9a63cc443012d0eae22280370c1212241d54c6d835206bc7334ac5912206b41c347718b8e1dc2264ca8912e2137c2648ac491e327544e989c9139e23c44e54b1b93fe27ec3ca8a008e0f1e7c38349b7936e31b41938c78936f0c944db4ae396362b8a63fcc9318fd31ee6628c6b066235aa1a2ceb10d8a0d1499781e69827334c63d83311b292c6e1928b1a96cf072c7344b339f4a028c5b38b32975f304c0938bae96cf2c141938b6696d3136453f493b92762a7259acb3516120c9c5b4415781460e740ab831286eb0dd416d4903920633846438db89b4f1bec1fe8de319ea0c9c6d44cd78c4e18b416b4c93992633cc1948cd699270cc41928da698ff31fc62a8327192537fe6f18cf5066232526d7d34719ff266448d4c9d993a33fc66c832918b132767f18daf064a327264fcd011bfe0cc464f4c878662321a7f6c00714c229c47d28d511352407c5544fe3864e0cc46404fdb8b1249241d94fd59faa25cc2708aa49fab137c26e89749fa73f4c4e54e0f94d249621f6c3ed1c1d3f4e0f989f68ddf1bbc7e6c68b1f993f0e7e18a9509aa25ca7e1c4e909a225ba7d9c0071f863f347d784c71f653f368b184d1150d3f0e552916315193ede4fd89f709a227f27dac00713693ece0038a949f5f001c5454fad8146001c519893686eb0dd416c4d4982e6009a693cd4919760c9c6934fa98e023fb27d2c00701463e945274e978b423a5a7d2c0a31f523e9402989c09f571e5c268908520d53ea60ec8fa882b305640134fa9814618027d2c0a313d935de32b82749ab736f46bb827b1ab53e864e9879913a13e7e13a81c1197d3d0691289ce8e1b1c347a04f9d830e3e364e78a7107822a9a7accf5913a53e164cc83d69f033e2c3d64f798e361daa7a2cb9d03c93bde21f8f72924f18748c8490f921e249a499c05312660c020cbcf45032e3bda7b9cbb71b3d3bbe4e189d5131e270477789c49eb716d4245822b0f7623dc8af41979eb6122c0cb8f650c2241027b2c48b093d065e245820b0336065c5084f5b9e8a3d6c06881449eb7082c7a28f5b173a079424586109ebb44cc0a28147224e017c5fb4f5b80924f427a7c6170d693d167a2848b1e9e03e41058c3114213d660298aa69e9f3d147a3ce8b1e2e127a7a2c0f301f2082c7488051004e30c43db48559682014c42a8aa69e8327141df89d2819b171c82a820b004e2fdc0664edb804e30c61a9833b1db5305e30484490ca92fae60b8beb065230c26b9cc7b1ae60ca46ca4f39a3c227d2795c9f5000e3c8e8f08a8a9e432a9c52dc053274d23862d890cd08ee418486785c314ce296c47091cc9e3f1dbc0404f1d8e062acc3b54d97870618ca531c9d1123f014c48f42e787ea1db2040c9d105ce27f453181f30101298e1738a6313f90b9e4e8805305cd09de13b8d969cbb09dc72e4f1984ee4c9a78bc277214d24e613b9088839324e40e448db84ee236a271c27709c534ae69581c885bb0b740e444ad895a0722155c2ab03910bde17b81c884db09b40e448a5914a07223b9c2770ee50d6e13b835a90ab09dc42a434f869e0722786d21d03913c2613b8f469c1f383c0e44d299a52072268fcd1f03913c1613b93d295db09dc5764eff84ee) (ReplayFast.packedGroup 6 0x7d43348d5483eb0bd409882b12272297a098c2f5026219ec15f82bd05161ec418388ed03e90c1e3d881310cf60a2c35586770d5a0bcc1db848b04162eac17a834d08ce1ea418385af1d1a1dfc7f947b182621ab442581310d5a1aac33d828b05e60edc5d582f500360dfc46a43f799de2b9a098c7b107ee04c45d58dd3030e0e0c33447b187ee04c417983b709162eac17a87a91ba6061c91e834d891620fc1a647a9813201c45df43f782620edc5d582f307ee0a2c183876506aa3a32183c2f3140a1c341838ff882630edc17a82f30262038455d8f8b014e1e2e5738cef123504c63c586af05e60edc2458bab05ea1ea46e388bb069a119c0988bb912d51ea617983b705ea1e8e5738d6b12351e2e35783b705ea0bcc46a878b0f461c343d88c868f470edc5d5830705160fc47c8478b85e61e8c3d4878b0515041e083907a91ab122c7fc8f471b760f0c2338db88f170c1c38643b78f160edc45dc79f11a90f161b6836f05bd0ede3c58383076e2eac45d82f3129a061c3c58c87051619ec7138385078923561c1828a917722ec0f680a905661e2c17a82f31df6235405c828b0bd622747ef925891ab0e0c3c548c7842a31aa45dc1ed015209dc17948558e7a312a3c5cd55076f0edc0f6cbab05ea0bcc3c586ad0552248c15782b110aa246c573819103da41e45ef8b2f12e6014c4638a8a90ab1eac3c5c8cb0f1502f646b8953017a27221fbc3f705e51ec61bf891a87ef0fdc7138c870e191e2e5d582f505e6246c49a82a915ce0abc158878b128919a6012828b8cd221541458cef0b024702145c0b90516185c30d88550cd21eac2ad8e491a961c9c2c082bd0a822eca2f8c67d021a12fa1a6c043013202442ac87b0851721547c582f305ea19a40708bab05520abc158828b0d5e3002145c8551f160bcc17a866901c22eac15482b1055e02e42f885eb05160264962855904ea3e7c7cc804511a90a2e42a8f8b05e60bd433480e117560aa4157828b056202e42f5834d001a258c13a434d8cd20abc1588a3f055a0acc42a8f8b05e60bd40708c87017217c42f58bab1f3e22ec00a870d1d0e0d345b885310a7e11aa42ac8551aa922ee0e083ef079e476465f48559b8219a42e38c87017217b42f48bab05ea0bcc0c888551c3e2b641c28ff9042a2bd467586af0e2a1c6c3918ce518c2187c45d89511965387e64382f3140a0e147fc4bb38be20e1c61882251765370617a891b05e619a46b5c1911a6b158c1c28e511b7606ca677c19103ca0aec74c4ce3837e04140f24cb3835a06f48074cab9c862aba334c8cb0cd1321e05c8bab0f4a17a42f885eb17b1251670f89450cd621525f9c275015e2fc64a28ae68427084c4ad4bc3849e32aa5cbc191056e0ad40f54b87a0920abc82143c5878a3fe24aac9551a26091c5d0495584aa09245c7427f84fe34d41238bc284ff09545cb421384fe084c52c8255174502e646580b8876f3e2c6b54185876e33ba05cc0b9070a355205ccbab05ea0bcc7fc8229030a02e410a895519c60f0c502892f12a6273c92580e1190e27224aacff917560bd41798f8b01c225544a989c9017a2fca4aac3c311ae2fc205cc2f51b820bcc17a8f8b01c22eac4ae89b901720f0c60d43b79966093c5c34185830a0e1c6ef8955285a2eac17a818712e623cc4e784d3076e272a4aacddf17560bd44aa88cb0602273a4dfc8cb15cd25562e48ae6876f401c7158954830b3fe42598bab05ea0bcc1e183b71d2e3ad44e789530f4a137c2698185150e26fc71a41859d7606145364e97940a0bca5b8c8d700e22dc26eac57d267518de15686369ad70bd407082f29aab0bd448d4d3780923d6a5d5cbab05e60f5c5e280a31a0b33a49a38386999b02640388bcc990f02f426f8bf298d7341465d824f17192fe65fc84e524652fa61ee92b107ad2eae17a8cbc972b383459dcdb70652329a59ccd5518d60ca46b54b25982a2fa258ac3cd12f12bee2598bb7190d2bce7ef8b8495b746b456ccd37143522ee45d825504922e524adccb91a06093c5c549598152038a1e2c3c5246123fe1648baa8caf195c1c843bb87760f1c4e248fb8da23a5a29ac05d004d0f361e68af30a6921d6003838312350f364ad83cd0a6b001c295876f0d622562295c887183d13ae01987c9018a057c47f88fb0f651046761829a83ab0ffc01d8411265a2112066c1d50f6e0e1427a81d5019a3f2a0eac87506a621d41aa84eb03aa14d4299852b1e7a0a6c234813d01c113ae59281d510ea028c56c8b3909d6082c27d85330a561194231883f1ba913ae43a80a3041613d4299852b12e2119459d84eb024a2b6a56cc1d5199a2c5413d8afb15b1333629a8cac95b3075410584f509f633346ea897115b214cc29590149bab02145604ad994320ba454f41d590ea028c6ea8ad9167a07545744dd589ea2bec4e6487590ea3336295853308c921d6299852b2552118a29ac5870af6126a066c58b0b12161c29a857b1d06246c49b887503ca03e406642ff800e0bfc1eb49d7809a4a924abc1871ba925564aa89d709ca255a4aac4df09ae255265acccd049632d2807d3ed1ff131461b08c511ff133c6392854306e222ba60fc97315cd0a2e6788c1f051636f221ec68f1d65042e21e810b097540066e38fff9abe09fc67e4283984a0a0c6af4ffd9ac60a0c6144d659aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ad4479835f0eba1b6c371871d08de06b43b08007053a2e5c6778291242e163c0a88e6d0946119c0b28d610746340496d8c2f28ba032a117c23f0eba3e94003835709660f4c6c2834306ba06bc9a383930db61b8c55a871d070608bc237808103ae149c48c82ad076511be05c8e62845f427c1e9800721363bec9fc8081045e075e0eb8797017e2752117cfa5045e24b419b88c68767231c11743938dca08fa1aec23f06ae503a1a1c23f06ae06b4a074337802e13ec0a7919685e73f3c16992d0853f0594613423f800e0f641ee823f242e17f448d423f87b20f741af8eeb07b20f7438e871106ae1c7c9c38047053e08fc17981ad03524d1c4a48ac515923cba179c357070d08fe259838307d206047928343250e1b74374819f047e0eca119c0b91d49075e4e780bf83ae221c17989fb017e1a2c64680130dce293c3b983c30dca2a740b486cd27aa085419b882d1e9a484443c40bf85e6221c3458c8d00261b9c0eb89fb0466221c179868b191a02fc0eb89fb07a63fb412cd31b123502fe1c181d7110e0bcc4fd868b191a004c3738aa9017e08ce499873d1dc502fe53086e7149e1b9454e85a309e616f41e98a7103721cd47b788371076197c3318885152a11bc1194013910e0bcc55481d713f61a2c6468791017e004c1c1838514c2293c3b283d314e220dc32f8663152a0e4c119c10d0979004e44382f30f221a2c64681d713f624fc009825904662a7212cc4f50aaa43442d98ef5287a096402784270eca3fb43b18771156508ce1798887135202fc1ae868b191a1e4427e81631c7e060464d40bf910e1a2c646877f110e0bcc3c8868b191a138c538943d153a004c05f80c106ba0ed47d28169091e206411993d4891f03042d387ed10c23fec84c40138f521a2c4438c8d05e62aa40eb89fb0f22123c7448f3b0b22004c6748fec80271e4479d87390b1a3a245388fa5014624fc2b183830322298418a883705fa1a543468db31ade004c14e86151b35123e3d48fa50d16221c64685b50f22123a1aec88705e62aa40eb89fb0d1632341ae87a91f4a124c4da894708ee3934754853322521dca249cfa50b6a1a4c49f87910abe124c7448f3b14e216242c6859111ee1b5c41b84ad0832105c0698b491f862e742b444938f223e942da848fa4e21dca1aec1d7110e0bcc4fd868b191a1e4405f84d91faa131c53f8a9507263b82179c1d700a61a920ebc1f303ad09662d990d127522e0484b87050e7a3fb20ebc88703ae07bc4d441d7910e1e443458c8d03ae2a741c18a61031a2aa41c18a610b664c1c52786e524d21cf44188a7083af06dc3458887191a13f40f787b1017e07cc55489a903ae1b343738a4f02d2096454a82f314fe3d2c26c902710e221dc43d883510be1fbc90d838314c23dbc53883d3030e074c24742f3949e05a41c185a309fa3b9c53085bf03e21fcc1798e37011e141c204930884b307cc443868b191a075c3738a4f02d207bc4d48aa90f6202fc0db866303e20bcc12c838314c220dc53883d304ce485c76b4259898e11c41e189e883af07bc44381f313522aa43d880bf0b4613f43458c8d03ae146c2a38a7f04b2124c54a8663098e3b341ae8864892707bc44381f31352075c2a38a7f0f6202fc1c18a611dce1a2c64684fd0b462aa428d82590b7e1fcc1aecf1506b909660ec80c109262a54573810304b116fe0ec881d15ce039c12c449388e2198c26388bf1d99096604791472612012c0a041d7910e07cc55481ef13520e0c53086fd031a3b9c2b187b1017e168c27981b70b7e07643458c8d03ae21c443b87f1106a21f442f881d085a2b9c073835d01824f1c53f808f092609621aec791070629841c28a4f1ede0d7453841d783de221c0f989a903ae0e1452741d78f22221c3458c8d0f6202fc0f981ef135222ec554838314c2168c2798169204e3d8c0f88a7f08120bcc04787e503ae4c2454a8663106e29c41e981d3030d075e0b485a3036e075c1da87648fcb1bf40c685bf0fca35b443e48bb95520e0c53086fd031a168c27981b70b7e0e145278169204e3d8c90d81f114fe10243f282f310fa023c6b647b183e61a2c4438c8d0f6207bc55489a9201a1b9c52785b509fa13cc0ec8791031a1bf41f388bb0fe220d440e8f6f15ce039c538873d1d12235453f85471e1e2a545168fd91c45235625992af011e2ff40a08bf709f61c7497e84670a6e3a0245dc1690d9a168c0db81d90fca21c42838409093e02d40eb8ae707863a423d8c68b110e32342da81ef0f221ea47d281f3155226a41c18a61031a20c49388a708f531a2c4438c8d0eff1e443b240bf910e02fc54546ab842200440118c52887f1bb425986dd0dd23dcc21f86028cd30ba417940df9c4a037a240c20b041e0e4213fc4810b25061613f8184876f27444e484c713950d366e38d83050a33f2183c02505e7307c14582f285eb0a2c52f42f394be3ad42e489530a5625dc17c838512c90a2e4b98eb512e6232c4a9897305e625dc029852b05f225941c0828b12cd0bce012897285173e2c4b6897912ea254c9d889690e563a9c4b3852b12f2258c9a280e712de3a74785890483eb09d490b4131a22a024205cc1f502620bcc1db828b18160dfc14581f502620ac415782f505e602e433485eb17e50a2e0fa813105620bd496c828b0cd22b9a145c38303eb) (ReplayFast.packedGroup 6 0x23cc00389cf242e1e3c100897280030994192800107a61e441c1879b05010c9600083d3138a09947d283b50f220c940dd879b0706275428089c2864b09941c1800700020c944b983d304ca1e443cd8359800e2d244e289cf1f4a0ed44ea8e870a023dd437e81b50ad615cc47392ef10ce039c08689cb09a612c428d9068864b00041e989c504ca3e9400383b50f221e6c4ea8325169223f49a5432587060992140c0a3076a01cc4798fa503e651444f8426584ca1e6c000879117ba001c05183d304b23bba132c79104ca07f43cd86b084cb001c10bc78f15e2264a0f6c053139906be6038c1106522f920b7c4dd16d101ee00391ef13f100067d2807b042a00041eb89991291000603d800102de1d747d2800707ae089c1cb839921420c9c140407b800205bc192844b04660f5c00388eb1f0a05bc03d875d1f4a0f5c1cb8239035a06ba03dc1a1022205bc1928cc30002112c1eb83890e42340c5fa875d0ebe467c799835918b6144c01981cf06e22e2c10b894903da0ae415b89d10e8a30d431e826500ae2b4403d437182222fd4661809f0896001c09d8089011e335461a8949130e077467c89fb13e6109431e84cb03da28b44ec4359835a0f5c79981af82de0004192844b07ae1c8457f8b0103da25244ad81af18da0fac38a8c60864b0f5c0b787211a0600045fa875d1f4a001c1cd83990472089c0888999126e06840d68b8b04f232e44ad80590ad2223a13cc2ad1659089e57382199e66246a10bc11107aa340a000c16f0eb21d7c3ae822700023e946848c5b15fe2c0411c821907ae3a041cb851719f213fc06ecfa5000e059c54e89cd1e66500a000c75d02de3e94113823904321d643af8721042a00041988ae919422bac70983d71d020e6c64b882904ee03745bd40019f4a1d740b782270472000410b80a30966001c1eb891b126e0e5c55c42179f4a08e400383d701c224dc1cd839720ca04e48aa40018eba3e941138b6116be05bc11c82190eb21d7c0008e81042d00063af87590eba2d7c0b78fa5044e08e410c8b610b26000424b8dec84330e741eb42178eba37b47d28b610e42380c5af82150eb21d7c76a803f17aa03762248467142500060d0875d1f4a1d645af875f16c2384c3908e03042e086410a84831bf61114207884d0f8a00045ea803f01ba023c5094239847209e46da8325194909e61988327190508e66848c5b06523372113c16f0e421d743af875904f24e1c7d28b311ce6044476384831c260f5c02380a309660d641c990d1030206841b889db042a08e41938db3044e36aa11cce03047237b21c9c0a303824a1c99591d086e333e4681811107ae028c259887f09063e94598849b0b1e43440c08183034206bc4ed8b8b08ce34ec4ad8fb9066d0d661eb875f270e1d647d2816f0eba1c8413c8b311ce6011c05184b31d8e21fc7098e8103824a1c8e88f9306b20dc467e43599f4a1d741ac83718f4a3ed21accdad064e37ea13cc3d7008e4e1c05180071c5a0d6473e839b073a0e5c2848f331d022d2c5738537162e2c045ac8279164e039409e8adf16a611ac56981dd089a27ca1acc0a31c5a4cac73e42399a762f52113cd3b176905be0518e8b0ebe1d7439083591e2e24e4113816f1c0637a46148ca1039e4e52113c00702221e8a0b7c3d7014605bc2288ea706e2001c69a893682df028c78b8dbb06b23a2c3ae874b1f4a2c943f287ed0802089c0b783b30726095c161856512b905be3a5875d06b2028c78b8fa5164a3a2c3f68227055a05ba113cc671a8a35c4692416f84660d647d2875d01463a2c3f68dbb0fca3c5c59282290c0a089c014875f12721d2c00382390b7e05bc3f7c169127505be04f880b02dd16fe1eb82331332028c11485e906b2001c6338937098234d20b7c1111bf611240b793691a4a21340d182b70f8a16fc62047ed9bda325c1948daa87ab2e2c67e8cb907aa316a3f2cbd516f60ca45da43eb9d4a0e0c00383eb126d1f0e67e868f1a0d1ec61de81868f530e146ef4797804a29c23c7c98f00a626a23bfc5670ee506ee0dd81b916d506ee0dd89b28ee705dc6a4477194c62a92140cd09185a0a046b347618c2a39aa374c015002e49e413a46a5826a252a350c3731fbd1a36534878e8b7f015c03d45698ffa201a1a0ca1b13722b6487a42879ff2294213ec287185e0a2413e8dd31ad23e947478e0d0ad201341a08b3a8ad30a246e980a3044d14ce1b690e68a0f27d48f0927515150c861908c8106563362190c321063e3162271c0bf00e512b627981cd016d128e39586a08927196450289c08767363c63b83291add0e4e0518e8b1d1e3e941c983b3278a3054610803b1b762dd42478bff04961f0c73b8c28891f0dbc22843b39d1e30141c9cfa504fa08e21aecfa5000e1eb464689028473359c11c835918d108e618e8e8b1aba0ca46a98dbb174639dc2288d6306c60dbc9b48d15108a188c127880504710d0e371871d0e361b6c37384b308de2ad416982f3921e0202148ce8f1d860a9a117c71b045e32340e582f2845f1c7438d86ba82cb2e0c89940cb847e1d74003835709661b6c3718ab50e3a11bc04081d706ae08fc3728181045e0f5c28585c706be0e0c0d6871d09662ad438f875d076a23cc74380cb13720a348a582c1066e426c15240cb876a0d5c11f86e5030208bc1eb850b0966)) (q (ReplayFast.packedGroup 6 0xe0c051853d0c9a17b418a8fa526ba3ecc64e453d8a7a000439b87630af63f442b187010e4e3cec70c82cf276a07e40d780a309661924a21935d19e2116c2b585730d3e33f22b9ca1d1f6632d45e6456b9f4a15ac50e8251048a2e6a2b5c69f1bf60cc464d453d80021cdc3b1857b1fa2158c38087271e7606bc1c18fa50146334429e89b7062a22bc2f688c511be3ecc63a453d80021cdc3b1857b1fa2158c3808727014612cc94493b5062706a46cb93cb0a860c4c324944286273f449ae862e83f30c4c0fc800107b633ba0fcd3d903f10c9e0008fa518d62f6c1938b928a4f158c00080a30bd217cc81a8afa862700041ed93b507062ccc2b18fa50626240c0d481ad08a21f9c733800107062ccc2b191dd18c2079438081f888a3001c1e6cad912910c4e00093b507062ccc0d785631f4a028c00383150d92365c2f685f50bf61bfc79d8afb19e23184326843508b60a3464f8a1b1f9a28720d7c0010ac6028c25985f9035e0c4c1e683d70ad607e21e6c0010e7a3cec05192b107a60c4c0d78fa5079a3b44481839b18f64f0c05c8c12879b00041e98313035e02e42934313835e00041c18fa501461eec18983d308a23bfc13e80b91ae50c4e00083d7062507e6000838307fa1bec7d280a31b4e365c6ff41af8ae6000400383d717d21cf479d81f9035e0f342cd853d15cd166e003859a835f001c56c80b9035d16760038a8b00a63caa0d7cfa5042a00041eb873d1e76028c25985630bf20e0c2ce8b1501c202f417181ae8b3b00041eb873d1e762fa40039347079a14f42cdd1eb13e50f36795933507ae0f3406084d7280612367d283b502d2102c2469026879b3e9400389fb153a3ebc0db816920e648620fcc0010ae60f5c39e8f3b014612cc2b185f9070616745c2859b03f106be7d280a317de114477f81ae83f31be45f480011aa2273405c86b30cfa272c4e489d51366270c0c681f9079a50a43da89c68b3b3e942b980a31372085400083d70e7a3cec5f48e770c9638742cd89c7139a354479585cd081633da2cdd34707ad15ce0008313862615ae0c883db0ad6079405c82d31e6915ae000831307b63a621f1ce8700a62d2455483e314e10c4e65e8001276a0f4c05184b30ac617e479f83831f4a47542b585ed09f21ddc37f873918c2055c2908d9706261d8c934934b001e2e4437d83fd129215cc6658d79066231c22b9c573048a01ec6998d3909fe318a2b9ccf319da315427f807a8ad700048ea86bb07a600041c180a3062a0bdc8ea93b50966158c2fc8f3f0e2e22b4323857b0b0216cc301934b0df60ff42b586d3141215cc56081488ae73e94051800b27964a9c63f456b8cde3cd2009c013255515a664687910ad21c0480c45698ad21e440128e1915563e9c5398aa507b2061c1e08fa08ad338642b487990ad627fc02989d28ad71e6459b45698f223e9c70c83d9004a38643c88fa71f3915965298799149d14de52d8fa08a2f3c6415990b881e307744fe40ef81de0014078450984923472280d405028d134e12a825719a1132e1448b7487d70fac6c744b184f62e8a24dcc6904f631da23fc6fd0f29113e6ba8dcb0d22373a1f5cdd104f6359a1b0c36109650f5634e8d7487671d0c62543258e7e1ad2000c00107b20c947d64393a3461cd453a43258002028c1da8791064a0f641c981911e0e23ca1cec781236d0e4e000832507ba028c25987211f4a001c1da879115ce0e4c3d6807323aa158c1c1859d03e627bc4ff8a0101361bf44fc839d0cbe3e8c474889b076627cc04788a5147a46f474943b3800e2b9c1ec80a30966432428e8fd311c23caa1cec0010e420f7400387ad1bf22b9a1c9c00715ce00041ee83d90e42028c2e283830e0225241ce92590f06099c38583b307aa0e4c126824b14122f421c9c721000e2b9c1c9800107ba25241ea879f01461e8490b8d890c7a093c53f808f17590f5600083d9000e0f7457383830e02028c92c870b0b8a158c3c182670766318490b8d1d00020f6400383930e420f7457383830f3e1c0405187a124b21c2c2e285630f06099c1d98c611292350c31e825714fe023c5cd43b38b163f6a1c9c393073b00041ec870128190e4e192800103e627fc3908fa5000e1e443cf8fb7072601ec0b4870887270f744a48383000e2b9c1ec80a30e02171427a85630966485c1f8870b175231847768e5b01f603d43db87730fb50dc679983d886d711fc0134325864a001c4e7800113a6166c1ee890712160f6439080a3076a1e443cf87010f42158c1b58383137250344e584d106e2271c0478393139211c41ce925b1f8e23243de886510c6182431d885b11a6224c24892370ea2441c01b872d0d7e40221cec59b085a146c23485cf08121dd21c9c08f01b250c47a18635122e08b4a2e437189a21c042e2854b219218f42178893112e218c421844f07e2485c92c82670812197c77c911301ce272424380d9116a16045a6436b864a00041ec89531e6e001c57c4325800e273c000832513660dac0fc8c1e86d727543c88001000e1eb419289b307ba0e0c4e183e713a61cac75b88e510661bf40c680a323aa26e41b5823106e2271c047917486e33e944ea83b513a61cac4d989c31d6e238c46988fb139a23a444d8007139e0f6405184b3218e132c26b8fd311c22722192c1911e620f62132c3b50146) (ReplayFast.packedGroup 6 0xf64000800719a606240ab80670256004c1ec83dd0002158c05184b3000e3cfc5bb86470c962d045338fe115ce028c259860304de072400389df14ce475415280b501b2277455f8405091a49b45a384a080f70004033812b0312055c00983d90ac64a2c65e80011f4a240c1ee83d9014612cc003835d16823cfc323864b23aa299c4ef8fe10392180c152826f016a035406c897f13ba2afc03d840509190626051801303120f620abc56300020e0c009812b00ce028c5c287030e02055c1ec800715ce06260e08d0482af14e40008fa5000e055c48181ad079a3e94000890307ba028c259832704860cdc0058d2882af0f74000800703c5019e095801307ba0f6400083830ac6028c00383971f4e019c5c2932306e6055c0c48f330352078e64681bda3aa1aea0d4c0011f4a001c6ff84f706ce327c0f985cb13fe28044f9900b09ae01ec76f89f4831306f4350415780260f641cb829f00020e0c0518067170a023c350406780260f64000839701460e0c924815702560f7400380670ad2062470881530bda17d437f864d035206b474c8ae71292078c56b8b0904a2485c59541e39292001c5738563014612cc0008f570ec2150c1468439053a28441d18f2a8313004c1ec8001072e3e9c0338081000e15a40518383249204ac2b18fa50e2e062432281e3197a064446f8fc3193d078e7d2812b0002004c1ec83971bfe3e9c1c183dd1e66023c5b1921707061f9c89f824283133e94095800700260f641cb80670ad200046ff839b1f4e028c1c1924907ba158c1318f3316c6485c66b8189054a44040fc41898e2e485c66b87e70c9a477463085eb0b860622033c01307b20e5c1ee806723aa0f64003822680cf192c00983d907360e0c09583dd0ac6028c152806700963eec64284971dbe036424c8173261e26fa033c01307b20e6c3258563072e028c1c1924903c61f6c7698e110af21bfc7ab81a90a860b5c03382d483c7004c1ee83d9073604ac152864b014600041c19249072e158c25981e301a6036406d8717197a06447cc832919b5078e051801307ba0f641cd812b054a38b4325856300023cfc1cb8fa70706078c121910100d206ca0f1c3dd054a00047d2800703c637fc14c8be3051a0b5c33e89b1193d0a661ee82a507b200047998b63051a07e609b82d483c73e940039399168249b4407816918e631941228c568257004c1ee83d90ac600047d280a3000e1eec3db829902560e5c7d381e3191a4e645a08f3f06262c5417b849f066607e49548cb10a2a49b4407816918e62de41258c6483f3004c1ec800102560e5c7d3800703c607e4646433380020e0c2b180a3048649f400b92a726450ca603386b68627044400983d902560e5c14fc00706e22b9a131c01307b20e5c7998cbc83c7004c1ec800102560e5c7d380a307061edc3dd8f33093e378405187b70f7600041b383a30b3904ae00983dd0532028c3db87bb00020e0c0038263025632c45c281ad0e061c040408c8d03c62c5409f91dd1bde30bc140cd4717ae100470241e380022ebc00382e915b504ae131801307ba0a643dd80011f4a078c095811100260f640038da115cd078e131801307ba0a6405187bb07b200042b18007050232340f187010f0e214c39342818502000459d8fa485030004706426380260f7414a829901461eec1ec83890002158c2598fa50d163cfc140829f0c2e32c45338b3917d635cc7f0809f0c06193c13184a510360bb40008fa502572fac0958d728503158c00983130502028c3db87bb000e32c428a849f0b6d0c4e00980a30966158c5bb80071682000479f83dd05320f647d2874724da05a414f8617254e192c53389df1fc2180c137831313ba1494907431388f245f214fc013050300040fcc3dd05321aea0d7caaf07ce27fa009c0a303f200041c1829f0a421ddc14081af0ac612cc003852700250a7e189828083af075c0404281814607e4000838305020f4c6dd8e771dfe2bca140c29f1c32028c0fc87b721a200041c180070a420ccc14c93b507b60a04194839987c61bea194c0011f4a378c6d4832919290a062b18001014606a44eb93cb1d32465c37d8bc7050226e214fc0a303f21edc3dd81af00020e0c2b1800707320f6c22881ad196201345c292bf1af61c041fe934b162a127c14f4451800207e41cc80a30706148419983db053206bc7d280071ae614f41fe845115b114f605181f900020e0c29087770ac612cc293c7011fa21c9c30b8eca88a302041fe934b0cd10cce0008fa501460cca1ccc0011f4a028c1e9839706673bfc5ca41f980023e940fc838907a614f4228821506660e5c1cc8903035a4f3c7d2821500022e3466282bb057a30dc686811f1a010cce7d281f907a6114410a853d00020e0c0518007258e33d479984f706660d9e4ea89c307ce26ca199c1f30ad607e41e98fa508a2085429e800101464b1c7998cf516122c1c58183831666158c1da89f9140227bc2a281690dfa317c0d481ad2796149c12188c719761c5c1b283670a860ccc216887d104d15ae0fc80010e7a49a229ec1f9062706bc000800706264a2c0eb431380024a2c04041f986264f640fc81af000e004a189c1f9035e001c189801380260202189c001276a158c05184b30e023f4439b92890e4e1d8c2bd83131fa200042b187010e4e189c39b8f3b035e))) (q (q (ReplayFast.packedGroup 6 0x1ab409c86af1b9e45a46228dcb095209545158053137508fe0008e39072208fc280428d8002065c71c8ce71b8e1a2c146829f01a204f475784811aea0e447ae8c45072a35dc78c82c11b9e193c697824524090a7e0008197017242e2146c0b90002065c71c8ce71f1635d449b89bd04a6091410a8dcb1a5e3fe41bf9102832f065c14f828c832f3e2c0cb88a71e8d0a7e00081971f163a4414f82d51b96432c2d89307126d0b5600091d51aea0364153868b022218e435a82cb188a4364152c2c51a5d0a7e00091d51aea03641538f8b003604445df8143280a000414c868b0d520b0c6e7829d9a5e396451342998002092c14ac2c31a5d0a360008f471d9d0a0e5898dc2850306f4040427f9536051a13ec001064232220d9c1b327d109be245846684cb075c37384b30f221cdc7e786db0dc63b2a131c001030e3e347d081f31f42014c4fe879913fd09760008765030e1c34000876519a5090600086131a2e1b141d6423f8e32011a109cc91123501c60008212808f02e4000823f0e4201c432188cd01622c343b287170c8e12041c8918b0d6e02a43a6865705961d5447f8d7705920c3418790ab1ff20cb41978c5b008e3e7c655423f80021c840388643119a02c458687170c8e2534054823f1c160acc32b87551aee462c1868ff9065a342a11fc65f01721ada058c001003501c605c8001161a192c1c880a901623c246ca823f070601c211fc001161a0e44054823f18a202c474f86471e1203847c586431cd2386c39087650e2e1c943258c6104ba1adc95c86570eaa0c341208ff884bb0c6c2fd827481630004586823f18a20e440548481119602c41b6839f059209d474d82c70a0617ec12e9133063502c60008721161a08fc62887650d6e00043908b0d072202a495c86430c8e345c7348e1b0e2e195c3aa8d77061a0e941318001161a0e4470d8e690162191c05484810e2e1c9439080d70d6e0b2c3aa8311004e043c0a34263800216dc13f40b18e2e192c32180b119e21ba48b8844084bb00041c883810a661bec855424180020d3412087e713c6374a120cbf90a5508fe0008b0d0722190c32380a91a2e1c5c39086b70cae1d546bb830d1c5a1b2a117ca9d1526131454442279f9200820fccb9d224d078e01f80a50a69028e09e8232805322cc254936b0bc5004e16582c903d500060098000800f2a9402989d080032f7400080a3000e2d9c014406799fe24da014c0a300260e1a003c0070052028c009800100ce0f64372838707b633a2033c0290026028c51940078052004c7d280a3000e078c0eb816703f2014c54e891b00ce28cc02980a30966000400383d707b20d3ca148a8b14fe14949ef8a9483f3001c009891b000e078c0eb8fa5002600a403389cd1682059c05184b300020e1c17f93df069e0bdc4e589c90a4a271a0f1c0a3076a00a4479801303c63eb477741e3802600a40038258839317240128072837b02fc34480bf13a506ce1dd842113a506a62fa85ed15664e720c4c52f1fd5055e3908d008257196427140dd800e16bc7f940cb84fa3642061c2831b8d01ee3ce876480cf028c009838700263eb40098007126e0f5c43a91d500260004051800716ce075c132402997ba004e1c1807b0052004c2b180011f4a028c94c834b21a60e6c1cb800f031e3e9c8b980c30dca019c1e980cb282a467c1b38b63042a316c0b480dc81973e9400393bb10521fbc1b340c38026028c01490d3001e45cc94c8001072e3e9c0c7801707360d2c2b180c307ba1c740d9921700020f740de8081054a243c09b8acd1dd9030e65e807b80520d14009406781464a6486983d3073608cc74f844a8053004c03380290ac6028c367835f000e13b40d9406780ce030c03d80130e3a028c25980011e1a02e415286b3273619dc54883d880cf019c01480070bfa0f62033c013005201ec1c180a30966001c1da83d3156a019c0958b148187030c0148cbc81874d1c03d829d00520e0c0518007076a030c58a80cb0257075c47983588197004c38e80010d66004c05184b307b21b8c36d8b468187004c05184b3156a0f6203dc01307ba00a41198cbd178a4bbc1a18e988053004c38e87110706158c05184b300f6032c23e812b00520f7405184b308fa3e9490b89491dd60354067815701862b1c5718aee82af020c55e89da81872244564863518c2150c0c7824080530004945811100261c741c180a30f761edc30d822926de1b3c7ca8295005225240d4849d0186055c0c48b9f1a9e10046a641a99f2a002c9b7800114162b3417940c380024a2c1c4811100261c740518007093a027c12e88150f9a030c0d48d91045e04fa0d4c09f04ba129440d82ed017e0a046f74189849a092c5d04157971e344c12b8d10825701ec1ec40cb80f608fc009407b80261c7405184b300021b8c36d846f0026158c051812b00f60f4c73280cb000e075c05184b300023e9423e8d0b042a252203dc0130ac6028c259807b06be062203dc56300260e0c09581570e3a000400381a9035a019c0eb807b07c6452a0d4c563014612cc0c4c47d00cd055e05184b307fa032c23e412b8026028c2598ab480f7001c56c406780260f5c285401383122524033823100f60624095801307ba000400381a9035a3384146406782ae019c0958383035200047d28b33166a3d5c69341a98026) (ReplayFast.packedGroup 6 0x1a2063c00100d6372c30b91911916081c0188c1d005601946228057013a122c73b8e5d1b860c7419d8dd107fe36740a687af0fae21140b680771ce901ae0008065188a01a41278d2f055a355c035921680f3031c3e587c7001212942f2406b8002122c72e8e511b86374464584ff03aa05346ce833b091d00c6000806900ca3114088813d177e371c02b806b1e7a372c03c8031049e34bc19d82ad056a0ae46ab838b181a373a018c00100d204f45df806b00f200c40168353191500c600080691b8e04f45df806b1e7a372c2268065188a015c018811100fa1efc402894308ce28a44478e15057234ba03ccf17053501ae0008069027a2efc673802f1b8e0194622811100d6047c69780791aae0acc1578dcf1b7a12a487281dd100e1f4c0774079800201a409e8bbf005e01ac08f8d2f00ca311402b8dc70222028403c8dbd057a4e146e74079814200bc02b898b03ba177407587d10ff612dc3e0821d046a01e418e83631cfd047e000806900ca311409e8bbf00ae371c088820d055a0ad415c8d571b7a373c05081dd0952047c075838b0fa20f143e0863500f212fc6d1876d13cd01ae00080691b8e04f45df8065188a2cf459f824704aa34bc6e582ad056a0ae46ab8dcf023e0e2c1e28f5680d30004034806b089e373c0cb8d74847b000401887210e3a006c6e987650437009414041978d2a03c20c4cb0d052d03c63908dd281bb12a46e340698002120401880691a5e18c40cb80f10c2e0b3c39080010036374c3a080dd050103c60008dcb000201a469786311aea01946228031031244046e3931b059e1a740788dbc832f00040348d2f058a0e42034c069000235d40328c451b9604446498dc6831301940a3414b9c1e09d2034c72100d10196000806500d2371c0a583d50e42372a0a5c06500d701a43c8803102221dc42e4802513c101a60008dc71aea00c400d8dd305aa411c2ed869f1fee0a0c54f40658562000409c8c1d1b8e04ec5df81110552082c90b82bf056e03fc15d848b1a5e36f46e1849f080212246e586170a0e27d42bf8dd521021a343a4403d8e420b5201dc91f154900c60008031017235d2018c001007a2efc0348dc31b8e111c032803107fe00ec106868b02220b840358c450286015c0cb81890d6e0b146ab8391040e028458682ed1582207c0a58008832f00045df8dc31b8e111c018868b1b96095c11f41898002015c34586a91b9e12a4146823e80d700041708065007a00ec16886b50436445c161839107024faa032c03b00ca00f4035814682bb000412b82511b962c34673406b800200f45df80691b86371c223803b00ca3114035815d0d5e1ab42338dcf097e12a453d415d8002475401e8bbf00d2370c6e3844700760194622805507fe065c345811100360b5442585c9215e3b246458c1d0912027454484f1115621b443585e102ba13aa034c0b9000208f46e5803d177e00ec6ba825700d21ad456682cf058a0dbc1d4838b141d01a601e823d0076065c088806b00d200045df8b3f0312339c15283908313395c7e581891cdd08f6000803b167a2cfc179845d08ae08f41bb9116847b065c11e804b0c2a10ac16a86af007a3f8c01d428d800209446738b0d052e4b046ab423d807a00ec05c821b80022cb4153403d8172000401e803b041a065c0888dc70d6a18b469191031b860d8c10d8c1d21720a9c244803700863d3c41f92a905820b0c9cd8603047a0c741848c450d7a052c1788d9c8437000401d803d0d6a440c6e38dcf1aea065c3458111026e3114254821b06ea0b046de81dd05da199c077421b800220fc146403d800200ec030820d032e0b445668c45059e0b1433e8dbd054e0e4402482e71b8e07744fb89f5098a232c4fd403b8002065c34581111a5e0a7c5df803b1b86348c6e580b91aea00f409b929d188900f600081971a5e0a7c5df803b1b86348c05c86b51b9635d412686230d16044485c82a709162c641658c4480770004697829f177e1a2c01d8dcb043604f48ea813b183a31146e38489088a3fc401e81cf19ce08de7288c8a843700046e5829f177e065c6ba824d0436311409b8c1d1b8e122450a421b8c121a2c11b403b800234bc14f8bbf032e1a2c088803b19ce02e46ba83912172091478287f9043500ee0008d2f053e2efc10281970d16044441f92a923aa35d416b8c1d026e0a5c6228d570142016c00083ff06760d4c6ce8c8b029a00ec3dc8ace85af00049548dc709121c8416a8a8900024c041a991191ba10a7e000868b02220a7c1258247049e35d46738dcb23aa1abc79e8e5d0916006c60e8dc71ba2370c2e484890c1a22aa14fc00105ae0a7c22182ef1b860bcc6e5844d1b8d0bce00081971cae3eec70e82d50d5e42e2177c001088e371a16bc001006200bc0168dc319ce249c645429f80020164345811100fa1f14446829f1b96305c9c786551b86339c30387b706aa374216ac001119a006a14fc0010e42232c00d428d9e0a0e4211fc2ef132e4e220cbc0011f16065c673828d177e0a7c6ba8251047e26f214fc001047e0a345df819719ce3e2c00d86af1b9609544de423f8002065c673828d177e3e2c00d823f21721abc6e5825515b108fe0008197051a3e2c00d829f047d0a96000802f1b8e1a2c6e586b5089a182c32a82a4853f00041468bbf032e339c6e38f8b0036)) (q (ReplayFast.packedGroup 6 0xbac0018005103e206c3e084a5179601f412f8d2f089a0b344048dcb07164fac184882080370024018895c8013000401880090056006c622802900d2307408a802d00b634bc15a828b223a36f2016c001001200ac018801b188a00a40348c1d022a08cc1478d57116620543e9809d01d607641838ae680570004004802900d600ac1478d5680570004014800900363114015806b177e3074089805701ba4b02015c03101890026000801b188a00a40188d75001200ac5df8057023a095c0ae88f51b960a5c76c86172322355c19d8c8b040e02844598d9d005a031a015c001005200240248d750cbe00c40158acb1a5e09346e58189026100ae014800900622e9400081b1006200a40048049035635d400d865f167a2cfc0158dcb049a34bc0308375232d00ae0008031005200240248b3d167e0cfa004c001005200ac5df8043003631146ba8c1d022e00c401780350faa464418e833b191636740e7814d041200cc08b88f5013a39c43e587d9001205ac02a81a1012100d60008029003631146ba8c1d022e00ac5df802f0cbe00c42f486171b96113c86c84cf1a5d00be0009301183a00c44098e51091636ec69689710dea02f2015c001003631146ba8c1d022e0a9c014803100ae095c125802b1b9634bc30b862d05824644017822b0452002c88b837f05e900be0008c8b0036311460e809d0052082c32f82672736180c017833b06de1482017c0011b7a00c447a8d9d041205343d987cf01d607645b786c31c2d006e000802900722efc04a801b1aea0a64153401b800200a401c8bbf012a30740188035046600bc1478d570ca6027c13088111092000430b9191191602e438e864d1ba2110c3908e750036370c5208f88805f0004018802904662efc15b8d2f00b200bc60e85f505620aec6ab8dbd0ca6027c1308811096e08ec1b183651b3a0cec82f92a6806b000401c8bbf1b96093c01a40c7a5d6204204ac001006202546ba80c584660a6a04ac00104ae092c6e58d2f068e4faa01cc001005200e40348d75014a082c0f180951b96062403c4095800200c40219181031e017404a8561167a2cfc1268d2f059a465c82e8377086a264203cc001005200c402191810416078c0c7805d012a158432f8b3d167e185c9f5845b08c240d40b88543211e184447b915324ce1b1c301406981460a6a01cc001183a00a401c803104660a3c6ab809f1b8e43ac40a87cd00024b746458033025a43c201cc0010062010c59e8b3f1aea0a9c1618d2f049a0cfc6e5402f8002189401a4029800200a4673865f0062371c0178bbf00ba01e406292dd00d208cc6458dcb1c2a00e430586211dca1ffc44686410886111404a80451b8503160008029005e2efc03c8d750002371c018813512b901e60008ce700f235d41c88245052901e60008ce700d2372c124803480d300040188b3d167e0ac4154803f067d00d615b8d2e805f00046738035005e00046e3865f1b9638543058e06805f000401a802f1aea00a467382b71a5e091c03480791aad01a6000824717961fdc03490dc80f300046e3803105263074094895c806b0004017806b1ae900be000802905c20e4414a8001006a00a417090b919ce09446e38133005e00c440084471b86012c6eb403580020b841c88ce704a2371c34b813300520b0c14e40298002339c6228035005235d403c8bbf04a2371c2548697018a22a440f881b0ff6222c2ef90dc818b00046ba8dc7188a12a408e865f006225848b480e080f3000401a8029072235d4622865f0062371c09284a9183202a40189052805300046e380b9000200d403582931aae3114459881710822c746e580c7000231141498d571e3e00a2035c031046501a6307871d1ba100d60008ce7217200d4154403d8886143201ac001041e311460e865f1b8e04642548069177e00d46e58e150756370c02280311b7e02e44c44035800201a45df8031188a30746e3811911ea12a41078035013a080c32f82ad1a5e016c07687d10f9e212400487c9007a370c24f84891306104c0628dbf02be0104645403d807a432a034c001188a371c2548c1d0232027432f80691b9603c430a806b0886047c0b681971dfa34bc1238078832f00043578f8b003505b60008dc7006238744be86af05a9047e30a820f097e12f48b4852d087615f432d8e1d1cf2180c36e8edc81e300046228c1d1b8e04640188dc3093e4c942448e47130501ae0008dc700d6091c078406b80023114254865f0062257a034c60b0c421a3c12a844d108d019600087911f0e061a018c00100d200c403582a9022201946228c1d013a047c6e3816d1a5e01e41598dce82db0004034803100d60ab4154411f800208f46e5803100d60aa46738069049203c61568d2e818f1a4c078406b800201ac645822300d101e602d938480d700040358031183a073c4dc406b80d2485c000806b177e371c0188c1d00ca311441f848b1b96370c7f881cf046d01ae0008065188a00c460e809d00d2015c015806b1b96185c03c8d57051e0ab4159848b1cee08ac6978dcf1b86003402682050c4a0ffc6458e5d067637446ce860d029a1b0444487b90c9e2094182827480f300040358dcb0c2e00c460e802b00ca311402b809d0222464464580c709fa1c746e884ff1b861edc7e5833b090636740a6848b040e01e2063c0c7242e) (q (ReplayFast.packedGroup 6 0x15c2598d2b03261c8400986b480cb02e4259824d06ea191c32180651f16087402b80a9012e0dec1338376812f015c7c5835d1a2e061c0b6849280cb02e41268065043901fe0928331069901961ba8643049a3fe42598065119602c41e183c706f63c82032c3750c963eec31c824d0172377c7fc84b3137227244e380651196038410a835d030e2d0412889cd1da2102c62b835b065e01fa032c4b3049a0dd4321837b1392025c2b1864b0172015c13381b3138e27244258065139e135c063409786ea192c4e389b90c86191c31c824d017212cc4c7807706f20dec4e9805704ce4e6c0d98bb70c0613e41c5803f25361c9404b8197021d0e2e38e831286f702e411f939b05110de66ef8ff90966232c1ae89cf1682135c128877908aa27321b2c6770d710a561b28130849b02e412686ba84870dbc2018242849b232c12680b90966190c14a939b04ce0a241bbc1b301610dd605c86ba86e7014c0f98b1a849b232c05c824d0926061c78b80ca808f011c10e4371858a015a1b2c32d065632a2098cd0f02620cbc62f40098ce60022188c9c900a62a2a04ac095000509963d28a0483bb077418284a90621098e0c98e6084233d0400141d78422098c0eb89cf0f22061c132930d14e20ee41a58a4e84cb27ec4e781870f224a2c53883b903de293c1c289a88423075c1318f6904ca08441c286008423075c1318f69126d008e39b82110022008c10584b3070a1b9c3be8c5284970d9412582571a790d966c0824f1a310d8633f86830511098e1318c8c84cb1e441b0826502990d860c38365063a1e441b0930d13fe07cc7d043618366061a131c18704c60e141b08371154e0f1c4e7437184c614dc1c28361030e0d961e38fa084c7098c3c8941686c31594143435d9b2212540014159957a05620d4c48b1ca2397417a4113985e313c0898bd6800300040d4435980020de21abc0010a2d0d3e00083ea869b00044ab434b800244821a3c00123150d160008480868700045a7433f800239a2061c00101850cde00091f481bf000406f433380023142194c0010cad0c9e0008b8686430004759431b800217fa189c0011bb90c460008d64861f000421e430d80023652184c00114b10c1600090008603000479342ff8002200a17bc00106990bd60008d2c85e7000477142f1800224ca177c0011e390bb60008d5a85d700049ce42e7800238e216bc00112690b560008a0285a3000451a42cf80021992166c00112450a8600082a0855700044bd42a980022532153c00112790a9600088da85470004155426d800209b214fc00106010a760008674830f00040c3429b80021fa214cc0011ee10a560008ed8851b000482d428b80022f02135c00104d50a260008bd8850700047df427580023fd2130c001054d097e000937c84a30004434424d80023a3211fc001054508f600092bc84770004218423780022f8211ac0011c2908a600092b2815b000405642238002389210ec0012171084e0008eba841300047184207800238ba102c00123ed080e0008b4283c7000421141dd80020e3a0eac0011a35073e000911e8363000470d41ab80022bf20cbc0011615062600090aa83070004840417f80023ae20b6c0011e5905ae0008a5c82bf000457b415d80021daa0a6c0010ec904d600087688263000467541258002323a091c0011761047e00083ae823300046e2411780023322078c001183503b600083b081d700041d440dd80023562063c0011b9103160008d3081430a24001409f8936000a04ec4b1175902566c18289184901ee53f8053138d01560298a94806300040188477012a0e44154807b0dce1e9c7b88055114e410429f90b0806300042da807b0dce1dac7b880950f4e0e44154807d0062400447b804b114e08cc068813920824bbc5ce89b524ca1aaa04ac001224201ea03ec001114601ee000803100b61e447c58ebb0f6101c60008071169d01ae0c7802680b701ac02d407980020aa2035c03100d61cf41de800280d700042da8f7880b700044a6803080af00041c8405580020e4411980308073000411983908063000415480d90062016c06d803900d61db402a805680d708441b040699546270202dc71b00af3e2c000866b00720aa406d80d301b2015c5738b9d03cd015e0009121096500e675a800100720aa41c8866b01b20aec109403980020aa401c80d900ab1e9c573403980020aa406c839100021e9c48d871b1ee233ba018c001055200c402a8001096634ac06d81830dca00e49ce40558002015401882a901b60e4402b83571ee233bc55b817e80b3243449f4057870a000415480d91235015600082a901b23ad457340398e76160c0c18e7b0aae107c0c98ef7156500c675a8030806b27040298a4e8063000415480d9006100ce000871d0e421d92018c00107222b9c017d13305764172016d157153500ae0008dc92472361a014c0011b9a33aa00dc00106f50026000807a800700240018031060d00260018031183d000e00080090002000c6e78dc702460afc62240038036000c0008009a24a35d2001c06b0002371c0018c1d025a006a001c0011b8e0024014829b052e35d46ab8697000631140928a2480070004014829b1aea0a5c6e386970012197c0018bbf00f21ad450e4003800200a414d8d75052e355c3298dc70d2e01240048133203a) (ReplayFast.packedGroup 6 0x24dc17080ad10c6081c2388f2113f6169c060849110b6217c44a88d9212a165c28d8db103bd03060e98002815b11c448985a710b2224c4689383145e12448838021081202d40e989f900f61d442b3808f0d9a04fc51e8515015a05dc01340bb88e227ec57385a70176216445b88d127061a8c2cb92170cbe0fb40ef40bb88e216e443180bb0cbe49644f883c107c2213a05dc0bb0a363f1a003c0c1121226cc0038f6b0f5903061c18791018229844fd8385001e3d6417c80348183081c047838300a627bc836800f13ee1eb4262864b288e2f3431a80b90495003e3cd80071d6a03748878eb5040e03742d383630f4a1dc400b879b0f22001c00783df09ee0e641f380c113ee11c4331871501da0b940f386a281db198c889807b0e7a0814700826d03560f942c581c301da441c4fc877f1de903b60d58267242e158c44990d701ce08fc77684870442098c8a840c1840a1e44836807b0c7a008444c88bd0d4e0f940e180fc802f05bc26e84c720da2a52007c6fd0b7a3ad410380dd0b4e1e943b88791000e158c00784711c7a198c7de914100f61dec85f842d0a3e039c04788e313f6216c0db93831102485c39a813f03be0354133823f070a35ea007c0dd000e3ad400789f703e62a52007c6fd1d6a081c06e85a70f4a1dc43cd8791000e04441c2927f20da415c03d863d0182077c39e800f13f6244448a90bb0a9600842b887310e663afc44a865f0cc2216c2068103242e099c450823f05b21f444088f5501de2b8461d400f896641b403d863d03e6063414f81d104ce03b400b800f05fe054c3908c9881db099c90b81030966170c37e83630f22158c07e80ed05f6492418b86c706d217d44198c6111ca4c7c16c40fda42e040c2e185630b16071454d8715027e2b0413180fc83bf0d4453840c1818230f435340dd86c63ad43d287710f361e4400382070e9604444858907139e27544d983670b72166426e86fd031a0824449889511321fc44178ebd210a216c45e8eb70ef6272c2ba856f0ae2194432f906d03be01ec31e854b081a1a9c43e829d1eea1cc433088a10bce10cc4e089c5107a230c96086e704ce0f2c36a80dc853b06342a789c5252608c408192171dd1082626e8791212a008428d807b1f7a41b44e54007870a001c9a5871b053101564ea80531551001e0c88eb5040e02c44e78599000e023c74a894f1f8a272c4e88471139e36bc7b489c522462752003ceb5139e0e0c5a4807b000e275403281d713a2008444988631d7a3e6c7ba8055284a2712103ca8b06223ce2058c0b125f20a74198831b077229c41e1814d0412466c103429d863602c41dc83c303a20cc42d392f90966014c0f989f10e7a0a741bc803b03ae13741b08545220e225471b85050d9a05321bcd1d5114a1aec9538206853b01ec1bc81d723aa393c2d989f90a4a0a744fb437980f61cf47b08361a62a27e2058d2f901610d6e047807a86630c6c97c8f21078e02c218dc28713820ce44668a4d0636292419889650bb601ec425899b03de3df44f6913514950cc64e083390b920a1c0f8806913da3d247bd81b309c6176c004431b9382411c19c42ed88ce01ea128c6fb07fa0bb210cce8300f507b6725800883cf23049c141cb88ee04667f4807a80ef13342618a8c80130094003d375283e26d41fd8007001208641c4807b00ee0e140d992c7049a1c8431e811880ef072c5a4941f00aa26d41fd800903ae3d64003878f03161e3c03d824d199a18f403b928f01fe2f347a88843112e07ac0f490c70a62066c2c089cf1712058c54e41cb87f606741c081cb16ce3ec439181e680131e6c00441e78b8a07ac12881e680131d9c00441e39e96102c0f640098e6e002401280231f9e197c18d836100aa001c0eb807b03c60c448898ba7153900263ce80230011015602a89ca84330cc43cb835b004a08621adc9990f2e0cc602989c50b9236ba10cc3f304310a0602989c4817f0efc001407b80f602fc75a8a82817f02fc4d0807b05021e44425428186f21d2c4e3807b017e26842e482f9070a291a05fc07b017e2adc53e40bf871629e403d80bf12d60cc44f9913514f611c44e3835b150616a42798379150a1cac4658a810502131c05b882b10b2234424881cd249902fe4e3807b06f20dec05f88cb15010dee1bc807b0b92271c1ad837b15050e2e7c5807a86f70be45238385119d0de6012807a86b73ad403d434d804a0d064658280866307bc4e3407b94fe01ec762429d8f4a475414e8f3484a3162c1ce424d868226e4198895d03f626542ae8251143a09342eb8a1e849b221c4dc89950e9609343b785c9069909464ca835b1d0628542ae8251142e0de44f28191021a50da1bcc9b906624012128c9b9066225745dd89b9049a221c1289359143d0dde2d791c086b726544dc824d24ea16b450a8a130ede221c2e48eb5143e1cac17c8a071e52217450c434d85f20e1450343319d6a3e2c50a8ab71432232c4dc824d143a1dbc1408a1f04a2285c89a89e50e56156c0f7885d132a3e1c8368a1284a31cac2d48471098e20ac20e885911a2286424884ad113d09360128a20808700fc021821c832f1c6c1994193939613544e8416d843a3c6402b40c784ce015a04bc0650f560b9c48d806505ce02e410e80db00ae1eac04b816515cd025e03282e70f562b9c03280b9043a))))) (q (q (q (ReplayFast.packedGroup 6 0x219c0cb85ad23822ef20cbc66311ba2a3c766851f016d01ce4e988870b9206240cb81b300e5065e0c380ed06fe2ef20c4c18701da2ef40c380ed1ef6333a0c3c9d3030e299498d89ff070621ca0c3c187135a15740c4819101fe50da0c4d0d5151e157455786fd110e27fc0d7928522823ef403d80e7085a023c0c48140830f2abc4e9818713324e8a0c3c88714ea0e4c0dc8f750ada238c03d8e83156e2a3c5b98aa082d716ec97b852882b3124c0014117998e0c8c08b4131a736015a04fc5491d423d8a03fc00b02620a5403f40658f4a0192005c1d700161e44032c34b00c9018e0888ae6808f158403d400b83ae002c43781d70f52002e00581d70f220dd2005c1871682002c1b98f8c8017075c321864700161e4403280b904ce015c105819714ce19c432e858f067605aa005c06303ae1e4403280b90022002c023406383ae02e402b8261030e122c576861b069e39443ed809f24da13fc125404783ae1e4403283852482011c0c3400b83ae1e440328273032e099c0318159001608ac30d86b31fce4afc16282cb00d9065e1058617032d0566138827303ae1e44032836504162ac45ae835306763f9c1128158832f190c5ae406383ae1e44133883f0d75011e7c681fd1681007e129824c8013004410e80d901aa015c0548345211a0e1400f803b03ae011c4878063126e2e747a2814b0b021644042800904be31746c34063803e087400880d9211a0d1403188a6808f0e1410e801100ae02a406a8345008d0546560814fa26624da016c2991e8a24da00fc02d070a0874008805701aa0d1400f80a9008f004c49b402d870a08740088057015203541a286b5032e004e5ce80128023015c10e80a9068a011c18680431e0a3abc784802d00223e2c3088f45114d00b610e8047061a015c0548f091d5e3c141a2803b029e243c19483571eba00b40a8414f843a011c18680571e0a3e2c0eb872106b9011e037821d008e015c054804b01c60a94008803b0346053c30c80c1053a1c642e941a380ae006c162890e829f087402380570152012c07182a5002209340a784d305a1053e39087250ba609741ae4047829e0a1402381d706ba1c84037800304da0b4423380fc808f01bc001826d008e48f413b414f834600ec0ee814e834701bc001826d247a09fa0a7c285196e0d1c037800304da0cfc02b821d01520aa40a78c77034613fc4d3414f8ab62c7c55691d7215e174c0a783810e42465c00d41a3834631da154c03b050a32dc0018057043a02a486a8aad049a0b9463b875303a2273214ec1d70e320d72142c06f000609b4142871d08cd0a6e0e08ae6850b01ec224871d05a109fe03d844705ed09ee42a86e705d509e60f9800684ef01ec22482d084db35fc1428cf8849735fc13d8d5c84433c8c4fa421588ce01ec6f890ff1bc9084e01c8bd1088e37a2038c46700e201ea104c53f0a62122c41f84628023004417341df8152077a0f6c4971261079e234807a83c7392c03d41df876621543d641dd85ca09320e3c5b510aa057209fc35508d9048609f8120838b09e41618121824203b20e1c1910295029600a80a50295065e465893683133a0c55b91aa82ef15642b0893682df1c54087415f926e50843d64063a266033c01f8ac1173a021403181e522ce26d20a8cf8b126d052e8998d98823316d411140fd889201ea077c43500f503b61838c1e81cb156403d40dd89b20462066c2cb057e112a02cc00907f600ec02c91c7127e033202cc5c900760164066cddf13d61bac383403b81022744012803a815f02043b885ad03da27f486a89ab03de2742056c5c1152d029e02b813d00f101f6352809480e30d640618ffd007311142268bc8803722441264011815a2f7c05c80ad1f16122c008801b0d6a007e39086b68037015c05380671aed00460568039049a02e424580570022006c165807c803702e424580ad015e00e4008804b00ae3dac00f8189049a1a2c35b8071026e0b0c00d8265050e03340e18838819b0dfc37d407d8b0216440258b6d00ae029c2c283291aee0b140e18abd153622448a48047087e3212038c0b9091602b401c8011014e01c40a8827e80e31adc03881c304fd01c60e38196803f015c2c785850b1616041d08b988023082c107807d068a004400f820d015e02b42c78f8b00f21e3415486af0d5a039413b84bd03ba01c448e40af817202b42c883450916015c06680af0cf648ea066c66d221902be057867b029502b6056848b01720872060c55f25d102b624c80ad0072395424580c10172015c68b80b18cee02c2060c48b0932395430c8615082e02e403d85830b12015c17b829b05a21aec1d983a7089a0ccc18687150e46043c80140398916012c01c82a48163190c35a40398096391401c40ad815a02c405dc4f5019a2032058c0b9067d02b624b84990b262c7c7fc8e8b049a08540af8265125e084c5024017870613ba007c31103c601ea003c8a7049a26cc5738937040e02c4003800f2071001e00b8ae7126e1ea4056807b000e0932056cf21002e24dc3d48a010e561a2c4fd82070b4e1e4428e869b078e0e1414340179e4227ec5738937040e1e443b887ad0ac6005c38080bb015a41b4a06807b13e2152c99e40bb849a1c045738937002e27ec2d3879124aa01ec83680bb13ed02b610389f70e02171479089fb15ce) (ReplayFast.packedGroup 6 0xac021800d054a01243d3800f05061e94015801b001a03840ae822303be01c41c1825103223022038c0490f4e003448d4049803600ac0a6800f026a1cec39e930102d9006e00d87a70036003c2ec401b809200ac005835d013a1cf4024800d0056003c19f80570362006c32d829b0b25006e03880490056015c054809d001e088c39e8065001a030c02b8ae7003607041f782c303d1030e02b825f0e160fc414d8240813b0124015800300220ef2024c04900e3000c00680ed0056050c04a81290266303a024c0f10056000c04e800d01da04bc078802b00060274024800d01da046c6eb8c3e80734bbc3c7400d81860034015807100ae012401c80e3039e03f406e80f70ddd030e3d380710056030c1554071801e01c40064039805600e40088d37001900e600680d701a200ac1a2815710aa071c719833f01963abc01c800303f20ef2065c02b001a035c0688157038e38cc0a0800f10aa04d40a388090195055e015800f00ae0a4474588f702b9050600680d7001e13ec01580d1038e38cc0b28855026a00e40a382c301971c6400d4039801e04d401c8ff904ca000a01cc00f0056003406b8e3300720bdc75a80d7068a26d4001887f077900e672588b0801b3ad4006802b01fe0512006c02b04c2032c150800f126e39740ae8855001a00744c0883f011e093401c807b0c7a03f2065c02b0439030e75a800a815f37dc2248de6805702e401581411be202bc11980cb005605040618305027a09ba0a0c0cb0056030c79e83048273055c12387211a8103c669b8cac8197032c159802b001e1d2c01d824d091603c411a8df10c7a379472e8e51044637ec64d892f0a4503c600786170456003442a81350e320572070c6e71cc9032e01582cd001e01c6054885500e102be03d803b0c7a0932038c1350e360572015c0af1f1600ac03d807101da139c27280b9154901c603880af817200ac01d8eb501b901c605c802b08f6038403881c70566032c078828d061e02ba078c0b900f604f409c80d722d2084c4da861903d9032e23d8071038e00ac00780cb0c36127c4c286111cbe22741a4832680e30384018848b1a6e28dc03840e188f603840188f3d1ec9038600781c710aa1c6409a40cb901a1bcc745402b8056038406584370fba1914381848b00620acc31b40e1801e1ce436d815c81973ad401592230466038405c80af001e11ec2038d37000600c413d80ca81c3082c10780308197032c1e18a4b09a2293a065c9cb09a2273a052c2b10566391a015c02b046502864e484df139d01f626a84e1150d00ae0078e4b001e02e401d86ef00563e5c723858f057a07a44588f970b1e16342c384350b8605047408d20805702e401d81030ddd003e2be85b50b5e003c03e802b017200ec377913d01b900e66c480a1185100ae2da800f019601f42be85af007209841928145005600ea01cc5b5001e03c42d98fcb019600e4021807d041616bc07180e100f6023c10480a5126d03862da85af001e110c06e80fc8073000c233807b01c232b401c8d8a81c3000c07084470287132c5d640e1984202846bf40cb81e220fc30b807d0b6616d47e5800f0b5e002c586822b0196050c026875b02060bd4117407d8b6616d4078800f0b5e03b4070823302ee20fc03e417781da05dc03d80e11f9608cc48d856108c610d40d484c882ef139426d8a8a81e3003c2d785b50afa03c410e805701c23c140a3802b01fb01943b840f1801e16bc2da85810afa1e2c05c803b0dde03747f48f9702720b5206ec07b24121364545402b8dde0b2c08080dd0441003e00780b50b6616d43a5809501860b347e5802b1b7611d441f831d049a1bc405c803b1bca37c46fd863d06a6148c64d402b8b6616d400780b5059a3f2c5e68de50066119c07e8df0801f16bc2d985b50b0203c4070802b039e04f482081970a6214fc232800f1bc900ae2d7800b1bfa16d407880e1005604f40e7402b8b6a03c42d9802b1fba1c8410a402b8b6a03c42d785b3034600ac0d78177015224dc55680e31646012c390906282ef015c7e58177126e39445869198839f0bdc65681ce835f22c4070402b81e2068c2da85af001600ac65682aa8057002c01541a38b6a16bc2d980e1027a000c0cb84671e7a3ffc0548177126e2ab47a9419780063f2c02589591ffd03c60cb8233032e0b842d7800b0b6616d42ca857d017200ec07889cd1392273c88388951132216c45e8491278e1a8c238807b0cbe3fa44e540f1832e03c405c803b0b5e16cc2da857d040e074449d8d93034601ec0d7913d152906be2da85af040e0b84005859508e24e0c42d88b9226e4f6455441a38b5e16d40c34197981e01940ee803a830f014c13c407393a63c844658aab030e065c0398a98832f065c2ad81a303ae08940d78e28844b10d408182cb057e423c13041d7a6fe065a0d7c57d1c95068e741819793a6068c54c81af226a27fc43981a3153206bc89a8187032e0e0c655419783462a640d791c10afa01ec55b8aa10a8e13cc89a89ff032e061c55785bd020645bc1c184bb0cbe299421686fd031a215a0d7c9d301da068c54c8197030e2abc6678cdf23f64d1c5328a7520ae24020d1c8cb1556061c03941978016061c1a04189948201ea0c3c9d3004a3c82039c07313a6221c557818701da299426a818914ea0e4c0dc8f7511ce)) (q (ReplayFast.packedGroup 6 0x7bc4fd81a104b1058e0b181a100ce08420b1c1ef13f607ec07f800900e644e44b18b491f1a062c0b181a5813e06e45a480ff02b216a4005803b26ea015412d88d12499058e0f789fb01fe258c04f913916920024039893f0016058c18893b10b2e2aa4468941f036250844318a950cbe3f5c045416383de27ec07f8159029703640a2400983de27ec0d0800b0266027c27780ff22722d241368055006a3dd447287e102c60994126806f031603fc899800d127e06843c481a5011602142a4876d0296009c54e81e104d2033c059800921a109960f789fb034213bc07f8265028d09b60f78f6913f5058e0ad81631dea2a72132c00d03f6056212fc00d079201ca12ec0b901ba1aea055c4e70155041e33e810684a305640818144849704040a34243815243a2120c10f18f1024601f8195033e0244067423b82a606b419e93be84670cec1b78c6f045717b42f48242844b243c109c6b500750816075809e83f3037401d41af81a206ba0e0c47702e9027e04f8a711d5607020fac00d01b2127a04fc2050ab6027c53785ab0ba9027e0fa8eb50ab608ac0458085013e01cc0128a77010224ac0fc80ff1f16052c535853f0fbe048c5368639029d07e60e081f91389027e75a821300e6168411281c108120e0452b818b013e058c4e2422b84563e2c535422b9d6a02040398025037a0204012822b14ed08be0228126842702040128a770382084c522422580de08140fa421380e606f40d98334836303fc0d883fb1efd08160e081fb138907061098a710382009453b41c1842629c4040821314e208144cf821314e215747788a6b03820894039879304571cac42e89c48443018408841c1933e084c538822500e607041108a6d269e43545354221933e084c538822500e61e4c2ae81c11de203bc8e08a6b0af615f411084b90cbe08ac87788e7117a1a8c174824c8457267c1098a710aba170437c86fd0a86065452b422584263ad45384221933e084c53881c109c2020210ac7911d4606f2109c99f138a07fc0e0420fa5520872104cddf0075081655b8a6e83eb27140e0899f03ea07e60f789f083eb07540ac81ed81fe051a0f4c67d0075077e06c80ec8383070453881df050227c20efc1c1221107560978002838b06440d841c1a38216bc039884b0f2216542c08025070629dc52b81c113e21d3c0e241d383aa074c3fa41dd810602240c880ff0295075e079814a839f18f404041cd82b203ec09041c78f5200ea0e2c385148907060c880ff03c906c61fd80ff03d506be05b8122835303bc25f41a3815e03bc03d4197821a28e20bbc10f012105d607784ba822304448184091822202420b6c11127190526088823281db05240764145828a03b20a3c14701d9022e04580ec810b0214076416586b603b206cc0d901d9056690b80ec827b04f40764103820603b207fc0ff01d903e607c80ec81f703ec0764101820203b2079c0f301d9033e06780ec81ab03540764083810603b2044c08901d903d607a80ec827704ec0764139827218fa0abc74b1bb5004e107801282a30ab40e2412b801a04aa0a7c7930945050e10282ce82831d2c17c4137801a056209ac00d092504ce0068e40825f00343864129888610a2093c443084901ee235807a8247118c03d411b88ca01ea07bc41500f503c620c807a8117022c03d40e188b201ea06ec64b00f5035e20d807a81a3191403d40cb8c9201ea061c46100f50216042807a810f021c03d408d811a01ea05ec43900f502de21b807a815f157c03d40ab815e2f3a053c30b060102964d281ef13ed00d6029803507720a7a04ec38505e1026626384710b4e1cac05b882b039a4d32040c02511960202047c3c7039101c675a80728093049c091404380e60f1c001402d8792000a00eca6116921e1200cc0510c3a3f2c5c8813f0f6d003e022800f003218747e58b911e061d1a00cc045003238ec30c8ef5085500660078377001e011400c8f03084a003404782a305320fda00cc00f1a4601140068299003a00b404780ed0546414c12680790032283404782af05622fc200cc2990e6e02e415982ad014a020411a807d003200ac67d832d1be900b6016800e803b0034021800f003a00b62398f8e803b003c0d68459001a0114151801d001e144c21585ed00920a1c0168238809303b400e8299001a09a403c908d015612ec03e801904fa00b618c831706da1cf411d4019938207c467789ec801f0114006800f00120064212845f005a4b14021c269014d00b60168f77096602140138043043a04dc0a740438276053a016d40b1235006600484b3008a003400c8043019e04dc55b802d1e0202140a8402d896601140164043801e00640069217043900660048a3b0e523bd2004c00f008a00642138f8f054e1cf402284270bd63e3c9298099014e07d455b80088033003c022845f003215ec2d985af066e2c7c00680428033117c58f800f008a003400c842b066e1bc40ae85891d6a010e38a8303242e0022015c7c30037092469f40198a76208c28784f508be2c7c007800d00320214053820f04d205d200cc73b008a00645db83028033006451d400f808a18745c88fcb027e1f52006c02b0036012410e800d0c3a204a006c02b0092087400d8043001e0034a03815d0c3608aa006c02b00920034076824d05c602f460740498036) (ReplayFast.packedGroup 6 0x5e00684b302fe053439d86d711ee1b943718a9101b6426c01e818101822edc0c7802c8003001c4e08eb5001600342598ef5000205fc0a6873b0dae23dc371919b1522034c06d80c1176e08a400e8129005900060188007138200cc00680d91d6a12cc38d80010232005c18a40338e360bac11c87b711ed00c6913871b009d00b605b9370803b12cc0aa819f21a5003e2168122800f00d40038ab7003a001c007803b00621d2c0168089149a29242798083036600cc52a80991496156c046899b00d2007400385c9008607bc0ab408d803a29543958a4d000e17247bd815710ba001c2ad801d02c6099c2e080ef011a290c0ca83e90e0a4dc42a1858b023d02360778007036e1cac37e818d07ce4fcc93a4083803a1d2c01680828113003c018874b005a00740478006810707240034023811a008a016c21b000d007600e802d010612ba016c1f10059020e0fd802c80db1eac12e4049818e027a018c03100e500b6003803100e601b4024802d02b2033c06a814701f6000c1e0809f04ce156c2ea8345014e009a03bc3f102850126001800724ea097c01880730782027c133806d019e020c01f8007156e15fc2c08301014e080c9bd802703a24be40428007049a073c2be810b0af6020c01a85c10ba2003c024810f00ee1c4c64c408380da00fc0188073000e4704041857f0b02000c12f83c1019e027c1018da480db058c0188073000e05640a282a101da03ec07a806d03c6022c01380030782027c13380a680db0564076806f028a03d407d80e70542094401a8007156e00742e0806d013615ec2c0809d0aba0224013824d031e06640b88093232e0cec11b409d800e2adc04e93f50e1d027604e81ef1346074c4d2409d93ee3d9c4fa409ba4ea001a036c22f024e03540764049814a007600e8163000e056407f8345009101560ac80ff028901262ad8145286e033c06a8b9c808717542be8101097614fca1b401d806a0e140fd89a30702267400e803303f6001c4d78eb500e64ec49a7809f268a2692020c09f026601ca01acf8b000d00ce012800680633ad4003402f805e0644671876d004e0f3c15a8087017a01b2011c087004d0076007803a8033099c04f400f9196001a004cea7013d001e0048383003a010c003802300e6003c005833902d20f1c13a871b0249001e01180430062001c0f980188063008c039804306720f1c00786d10966056c1b18009001636bc479809f0c6650840e283d105fa010402440078062008c039800913f6001c0ff802d021100c60078547004601cc004800b0062039c0198103006a2a541c28f6d0dc212140f088710ae200ec4318940806b00c4019810301fe008c0398009001e168c00581f313ee432444a8e370dc204aa019c00f0a8e008c0398009001607fc0f889fb1b5e027c8ae812a806300240188035001200cc0fe803a806700d40198207004601cc004800b00aa2a5423b8ead028204aa02ac03513f607c4011807300aa00b40ac4055806a27ec0f88033040e008c0398055005a03640904055885e13340078547004601cc037824d0c7a114c4288e370dc2010c19c405386fa027a021c385001100d601180730012003c02981f3006a280404d812a806b00240ff81f30066081c0e3802300e606c4029800f0b46002c7608893112a218c469803525a6052a01ac5710e5e027c1f88fc11f5248d44fb40338906061c0118043001100c60c88daf03d6027c1fd8034804700240118055006202744fd4031806601540188a8b00462aa4004800b03e2019401d8161070605745308103250a2a520b0c03300aa00c4545806500761364007806f049a18f422a81d100050576019805500622a2c032803b09b200340f8815903b2003c2058023155200242d1800b0706048453084f7016a1bf48c9945502570e1419c403380aa00c4545802315520034004800f09fa002c023812b13f607c40ac816500ca0e0c01d8a6109ee1bf40ae8a950fd63ef404f842d04ce08fc7e5803303cd0576081814682570024011809c806b0e1401a403180aa0034004815d021207c44fd8daf0062027a084c159025500c60048055127e008c006819119c600d40d28e9925de33bc08482c705ba009c618803082bb008c02a8aa9001205740f889fb1b5e027c39a803500ca2aa4005803b034a4bbc67480e7021a29840b08a94834b1b9c14c415d801a003c27e815901b208749c981f480ab0034004800f09fa014c0ff827902b20152095c16503bd015600680d9043a07d430e805101da04a40b240239fa21e6c340868500460a22027c57d0b1a0572004c009042d003e0048217034a2a74108800f2512010e1c280198086293a007c385013a27ec01d855709ea24fc0058a4f09c604ac0a083b900e6027c2d9873d07060a9c0f8815900aa1b9486893151dea0bbc027800f003206e406787210ee609345628ac904c502766d7809c842306940fec385149e078600580650f52050403941cd8266027a0d2c05303e607fc13c89f90b6206940068f0301b205643a3821c834b069404f80730782000a0dcca3d039a048407a8026834b014c13c81ff034a06c60b18158834b01540b1c25f0005015613380d904c100260fe81fb03de27ec07f800900e6058c016815903622d240c5893f0342019c090809f1f1a035406c9421062201549d881a48363))) (q (q (ReplayFast.packedGroup 6 0xe240974119a68a027a08bd40d013d024e3458092811b0e240464115a5b2027a088c3890365043e01d8c7d013d042e7bd809e81f74d1c04f40f1847a027a075c389255903a6111809e81c3258c04f40df8306027a06ec68b0f5903661c483fc8003017427783850001034627792ef00c50326031805c818b3e2c00540c39b5e018a060c48b002900a601480c48173005424f40978916087202ec05d00d73e2c0ea806700060e1409a4061857e070202ec0d902b2009e013849e805702bc0d74027802a087200bc02702b202e40358061002e00ac03e8219007600542738ab702521854126945d00ba044203ec02b00d601f455b812680fb00ac01380170562018403580b902b2005404b803b049a01f4060945d211a01e2060cab72289025e01580e501de288a015c027002e0aec035815900c6021c3b64017804e056400b802b00c502466808d41049237da015c017004e02e401d81590056009c0ac806b012202e404b801700c20054055c5c7001602e401d824d09de021c0e1802f0c7a00c467d87230191025e2e386150186432c601816d09ea06443144091804e05640608017004e02e401d81590057139c26a84e903522a5200bcac3002a009c0308091049a02ac04b80d100c2009c06e829305be0fec12680b90076024400a802b02b2005c0498df2802f18540618d23219605b46019353002d0376013824d0122170403080b902b2037407480df1872091c1248bcd01c2311a074c0b917f6091c1248bcd184603860d380c31a46432c38e8f1b02d9037e013811502b10376013809102b2005447c8c3281a3024401380b902b2009403f809301d2010a064c0c916a205ba064c249161e05ba059c02b1be102ae05c803b0ab6009410a4091804e02e401d815909ce06a40484061804e0adc05c803b02b2018427381a901550246273821900f9018601382ad056a083403580b90076056405980c912420184110804701860384068809f035603ac55e811f0b12037488080911d0903768268e6681a308d46ec838d1abd032601382b702b203069c08c488167009c156801500f101ae01380150096037c0228027017200ec0ac801500d6002c126809709ce138427480f1151501ae75a8045004e02e401d8159049a01ac07884e7286501ae00a802702b202e41268045009600ec059806b012f04e45e6406b817200ec273807d03520ac403c4027804e0892028c9290d7200ea013c10b0016005412680fb0192034401387e701f6042c06480d1002a04c41a28bb700ae09a4060800b0186432c27a80970c06190c0288241021e01ac314405180761c8402840978b6213d42fa86dd1806025c58f85530481009e00a8131068a015c13480c10c5a0b04161860301ba018406190cb004e31e40b986dd1dbd037609080d90eda018a068c0c901f6042c0058015026210ac86f84f501a2037408b820d176e00ec39084c100a21d8208bcd230216002c12680150fcd0326085800b049a005402280c90fcd042e00a810b00960872085c0fb02122adc21541098ab61c842e940c9809601140644105820a09a416d40fb8c2a089207cc2bd0592015a07bc2b906e103564488343030a0acc1c680d481eb019403f86d9009d03ce10e80df855a01e206ac95516fe2f0c66040cf870a0272064c1510895031e0fb80428113022402140bd843a015c0258242816700940de405196ae2cac34b8b64802b1edc1c280150c3a014486f820b016602f42778055126d02f6277815881770c0404f405580aa03fc0679133028e0214013402d87de00b2059c0151f9616ac09f402d82b23cc407f905d0336347a00ac0510c3a005401680c6802b0e1449b80d5051e032406c8051041600545ce81bf01e602ca00ac0c901b2037c1058051002a2c7c028861d0176082c8c88c3101824c2c0138543025202f206fc0510416150400a80df01f23b6a06fc20b00a2150400a8bdf1e89005600a81d681ab0e1449b80c901b2014430e820b01aa05140798b9d01762c7c06c80510c3a030406f820b03ae3b6a06fc10f01f2048206ac0d904d62eda064c38509dd031e10c81292542464476f40b789d2135454a40b1817200ea003c007043d02b600390f88143001c05040ab800e064a053c00706cd029600383b6813b001c4e0409b800e23c204cc0071ddd024e00384b4811f001c7f8408d800e3a1a044c00717cd021e00389088107001c064407f800e272a03bc007139d01a600389c280cb001c4e4405f800e273202dc007131d013e00389d48087001c4d9403d84e2027a01ac0dd034500ce05582ec805b03942a88128803b1c8439285d300fd005e09b85e901b608b400b80570002000c13381b2802f036406d80170e42001c38180d901b6005c00e8293049a00044e085e9045a00ec2fa802d016e02bc0d7807b01ee1bdc8269371216e08e40198383010e0c5403b8f80806717d42f4800109660e1c5728f80805b18f42738df0802f007412680010bd200ec2fa8703005a005c37b87270ab602bc0058030802f2334005803101ee005a018c63d09ce37da016c70301a218ac2738075179a04440b6805f0ac602b40058dfc803b02e40584017816e02bc091400180ca000400b8031000e000412689c11d6a002c01d85b5001a0364174801d05d6037c47b87b700b60a4c6c78003065a045a00ec0010e36) (ReplayFast.packedGroup 6 0xc1af8015049a342c860831f047636da00ec0150e3a1c6c00e8d911a16007c702401d802a1c7438d93011b222f5c00e8e04802b0d340054007858a396a002c059000a011401b8d7f002a020a002c059006e0a4c14782b3008237ac61580ab025a182c03080ad000e3134002813b0bee2f4a030c00306560cb465180611c11016601b8041011a023c15980a91bd6012e0258058811f00dc020808f0642122c6f5408f8566023601b80451afe025c02580a900b100de0228639081211141768037017a02641658c3f011e023460740bd8c72102422282ed00824b0c05e812d056630aa05ec6390812111417692c3008204ec1598c4d011e30aa01bc4450c12010401b80bd05260a3c6158bf505722ffc124824c817b01143048445006e303c14b808399a2026412682c50a1100de0968489006e103c729808281731a1c07780c3005d02ce07780c2802702cc00940018026000407a40b7800202f2019c033002502c6099801281571f0c00940a5829e004a050c0130002029204dcfab0025026649280128127024c00940959056004a048c001202502360008f0481171f8c00940858ada004a040c8ef002501f6849801280eb448c009406b9462004a032cec1002501860008e3a80bb0ba400940598002038a02ac4d90025011634e801280831a3c009403b89ba004a01cc4e1002500d631e8012805f0374009402180024d0a009c013004100b639a872b0081008e1c1805a802700040098081014100860098021004601fc04080ef0252018a011c0210026008c01d8062804700040328471004200d402785bd005e004c01188e311ce23a4433889b007601dc2cc917b0262146428d873511023bcc0da80e701a1008e01c8035009e00bc01191c1021616047ba8ce900d1008e01c8035005e00b444980450cbe008a022c001094e013c032809b25ae1cd40e6402d80ee00d40278087005e441c098805f1eea32bc0344023806a013c017802300d23dd409840238002225400980b1008a01f41fa810502620004431806500ee166423880390042011c0588035009e16f404380130e6a00b40738ef3085a12ac08d8123036a008c8468199041d00b61fa8a39147e06d40118883179a2b7408e8b208043000400980b1008a0194017808100ee018c010889310c63af402c807f08e244ac016805480b300d4027802f03d2043c0868f7520f20fd40344055800200bc032808100ee00844498ebd0026018c0588039006a013c043805500b2039c02f81151eea01a46218a390b02144202ccfef1af901160008699012900e6009808109dd00d60e3802509de004a017c081001500b632f8016804f00040324013800200bc03280690102002c03b85b90b3200b40d0802700fe004c23880450086016402786fd01fe038401c8035011a1cd40da88e3205241a202cc1c700590116013807f010201dc009802d005e071c00081d900ca11c403b85990b72002c034804f014e1bf407e80730e563c4c3ca88e711d2146428d8867110a076c7794027800200b40408077005e01a40438065008a03f4093802700e6013c05384d70a9611fa022c02d010e0774022402d810200b449b40359eea0382016c001010201dc02d854d001600b40438065016200d402c807f02020114899803f020d016601088971086224c43184d700aa3f5c073865f028e26341124035810202c401a8001001603f402c81f90136197c1094035805a021c080804502ea44cc01f808506d500b60408035005e02c4076814500c2039c104802d04a201fa016c00100ee002c032805502ca022c02e8099005900d6058803501020186000807700ca03b40a280950026135c080805c806b0204000806100ee002c03f8065016203b40a280e700aa00d402e4061816202040a28101114d01760b2893680ab089c7884031818e01da017c08117da0004032808100ee00bc018800b006a0084449886300aa47ec03f4055800201947c18f10808b02c41254035816207b4043808b00a900c604080fd017e01ca017c08100122fb2009c0010025009e0b28034803b095c126401380ca131403f40019f160324013802f00d60074000805d0062018400a8017019a004c15982b9057a09347c580dd283e03c405b80d5008a02aa009c02f00d6018400b8015019a015c0908269008a004a013c02f00d602c40134061805e127a018c02f00d602e4017806b0062005c24f4031818a007402e807501620ae41268031012201840c480b680eb01ac013802f9f160174035802f00ea033c06980db068a018c5ce82d301f2005430881e4819f01740358063005e0d1406d876c80eb00bc00e8224805f3e2c058805d00d6036c12680630002031400e84ef010e508401780dd0061018603081ca803b007402e810909dd0076067824d000201cc02e871d03f21c8400e80750625033e12680c500ba0ba400e83830e4204d45ab8d8716aa2f3c0728f57027100760d683850e3a033c954801c826b017427484e7031201da072c05d1e7a052405c40c381ca048a000ceb5000100be043802f00c5027e061809e81130e24044402d805a027a036c757013d00ee036803a806b00d401d4107820e00ea099c68b02bd04c66d7809e825f0e241cc412b871206ea033c067013d04a62f8803a814b1a2c05241278cf200ea04cc38901310496179809e823f)) (q (ReplayFast.packedGroup 5 0x9c002800b00ee00ec2a6909511263af40168007012a01fa003c00b23f604647ba8b48800b01c4001c74b000300043908015000a000c0144005800218e400a80730e421c946c88005004a093402e8027009e029403f8f5f1bfa040c2be805502e9001639080408007000409b8073017e1c8439283851f0e019a000c00100e609340608003026e004405f8005006a001c03c83050146068c050400780b20ab41598012800b0c24146803d0095000e00080c1049a000c11280051b1203dc6a182451a0500160008003044a030402b824d000a001a001c00102b203041268021016e052400b8cfd1be203dc00d4001849a000400a801d005e000c1a98d8d00be007c7f24003813a0004001801d001e380c191832f1b6632840a9804d232205f42f683832309003e00e80730006044409b809d0002003c02f87db232217b400c802a801f00d404e84fd0da2003c5ea8257049e363c6a2828f04660ad4102400f813a42dc652816702ca00846fd400180e6000c00e824d006613f4000809d0da23424701825506562f5485b8ca48003009c039824d006600dc00a838500b600bc007805d040201dc01280b3000100de01a8b7c805f02bc39180351c09003e1c08069070a016c0c580330a9213cc013801500e600bc03b8025009e1cac37e8037014201fc0498085001e05aa01bc027002a040c00f8dfd1bca102c05c81a8805f01cc01385c9006e00bc0354037802a0e1402d838100d200cc013803b220e224c75e8003003a187c44a885b006e01fc01c8701022d00e60fb8f750086507c0274037804e00ec03985a5010e11c40408491009e02d4029821d023e0562019c24d00e6009c0438015003a017c65b87db00ee056c01d803302f20e040bd805b00d2062c2f7806f01624302019c05f003a000c65b85551da615fc09b811100660494031403382b20122015c31d003a044402f85550fb63b4c06f80bb06da4612010c039004d007e0138055007602840598076803b005400e83550e361c7400f90c10499007e00f801d0dd61bb436f83550e361c743888385163e1c7c0108033007e09040bb813d068a014401583290c0500ce10e82d70053056401380391bf9007e00e83550e361c741c28b05003e09345ad8b0504a609245948b11124203ca00fcb5b15aa0954126401d8052007c00e80150e3a1c6c04e8033082200dc145824c806700a409b801d002a1c7438d803302b20afc0894033826e056400b8032805300a438d8015003e4c04388809d04523ac404880730083009c035807680531c6c00a801f26021c7404e824d0452498c1158029006f342c1958ca6803f1c6c18d871b0e3a) (q (ReplayFast.packedGroup 4 0x2e01380770076002c003804f10ca218c4698893220e01f402f854d2512016c0398385022240fa001c005000601a4006807f01de009c03b85990016019444b8843085a001c027824d006a022c02f92890001003601380770076002c2168043031a001c027800125123f4402f865f09e6151485a816a80070014003804f001a000c0368072801b003403b800b000e013c000879b001e0532006c04300ee07dc02d856300c6001c027808702ca01ec06580010ac60e147e88ab501d6510a003c0270b7a1dbc003800d0e6a016c002800b00ee166401d801300fe0044077801500860224095838300d2036437e8f75031a2d1447191b11c410056013800d000a01dc009807f002203bc2e1803b0b32002c0008087000e016c3b78191002a01a409786fd20d2151402f85b30dca43446cf80d705dd0056003805b032200340028077002601fc00880ef008e170c0cb858b267d0046013800d000a002c03b859900ca224c75e8f75002201a2009c0270b3211c403a400d804e000c00980fb0ede010c039800d0032005402f859f000a002c03b809f0076441c04d854502b2224c03f8383105e040c03480a70dfa063475f865f05b208c49494015800601cc2d986e501d1004e003805a8023001c011400f804e1b34372857700bd001e0008eb50062) (ReplayFast.packedGroup 1 0x8043000a000a000c027000a01dc0008007009e00241fc931d033a07ac005865f01ce4144a0f807e800707645f680018002000c0038f69009d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31449 : (runProg 6 (evenMask 217) (s31449,get4 s31449 0) p31449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h54 h78 h84 h87 h92 h96 h104 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z795 16),(R (R Z5276 u32 32) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6959,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z7843 u54 54) u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z167,Z3719,Z167,Z167⟩,⟨Z1101,(R (R Z5757 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1939,(R Z7242 u104 104),Z1939,Z1939⟩,(R u87 Z2828 87)⟩,⟨⟨Z335,(R (R Z4084 u32 32) u96 96),Z335,Z335⟩,⟨Z1267,(R (R Z6336 u54 54) u118 118),Z1267,Z1267⟩,⟨Z2176,(R Z7478 u104 104),Z2176,Z2176⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R Z508 u78 78),Z4872,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6781,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2317 109),(R Z7673 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R (R (R Z5381 u32 32) u84 84) u96 96),Z926,Z926⟩,⟨Z1775,(R (R Z7018 u54 54) u118 118),Z1775,Z1775⟩,(R u49 Z2576 49)⟩,⟨⟨(R u1 Z206 1),Z3769,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1142,(R (R Z5777 u32 32) u96 96),Z1142,Z1142⟩,⟨(R (R Z1993 u104 104) u118 118),(R (R Z7283 u54 54) u118 118),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,(R Z2861 u54 54)⟩,⟨⟨(R u16 Z361 16),(R (R Z4332 u32 32) u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1313,(R Z6469 u104 104),Z1313,Z1313⟩,⟨(R u43 Z2217 43),Z7513,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z565,(R (R Z5012 u32 32) u96 96),Z565,Z565⟩,⟨Z1506,Z6813,Z1506,Z1506⟩,⟨(R u45 Z2335 45),Z7703,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z981 87),(R (R Z5472 u32 32) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1833,(R (R Z7124 u54 54) u118 118),Z1833,Z1833⟩,Z2651⟩,⟨⟨Z267,Z3831,Z267,Z267⟩,⟨(R u87 Z1185 87),Z5833,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,Z7418,Z2048,Z2048⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4571 u32 32) u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1338,Z6594,Z1338,Z1338⟩,⟨(R u107 Z2240 107),(R Z7556 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1529,Z6855,Z1529,Z1529⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7777,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1065 u23 23),(R (R Z5667 u32 32) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1879,Z7206,Z1879,Z1879⟩,Z2792⟩,⟨⟨(R Z297 u78 78),Z3881,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1201,Z6168,Z1201,Z1201⟩,⟨Z2065,Z7443,Z2065,Z2065⟩,Z2979⟩,⟨⟨Z471,(R Z4792 u84 84),Z471,Z471⟩,⟨Z1358,(R (R Z6696 u54 54) u118 118),Z1358,Z1358⟩,⟨(R u107 Z2277 107),(R Z7622 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3203⟩,⟨⟨Z762,(R Z5196 u84 84),Z762,Z762⟩,⟨Z1584,Z6902,Z1584,Z1584⟩,⟨(R u49 Z2494 49),(R (R Z7814 u54 54) u118 118),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5347 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,Z6973,Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R (R Z7849 u54 54) u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z178,Z3735,Z178,Z178⟩,⟨Z1109,(R (R Z5762 u32 32) u96 96),Z1109,Z1109⟩,⟨Z1956,(R Z7259 u104 104),Z1956,Z1956⟩,Z2834⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1283,Z6348,Z1283,Z1283⟩,⟨Z2196,(R (R Z7484 u54 54) u118 118),Z2196,Z2196⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z519 43),Z4885,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1466,Z6788,Z1466,Z1466⟩,⟨(R u109 Z2323 109),(R (R Z7678 u54 54) u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3260⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨(R Z931 u84 84),(R Z5386 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1781,(R (R Z7027 u54 54) u118 118),Z1781,Z1781⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1146 u118 118),(R (R Z5782 u32 32) u96 96),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2006,Z7292,Z2006,Z2006⟩,Z2871⟩,⟨⟨Z366,(R (R Z4476 u32 32) u96 96),Z366,Z366⟩,⟨Z1317,Z6490,Z1317,Z1317⟩,⟨(R u43 Z2225 43),Z7532,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3105⟩,⟨⟨(R u92 Z594 92),(R (R Z5016 u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1513,(R Z6823 u104 104),Z1513,Z1513⟩,⟨(R u45 Z2339 45),Z7711,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R (R Z5609 u32 32) u96 96),Z993,Z993⟩,⟨Z1853,(R (R (R Z7159 u54 54) u104 104) u118 118),Z1853,Z1853⟩,(R u124 Z2668 124)⟩,⟨⟨Z271,Z3854,Z271,Z271⟩,⟨(R u87 Z1189 87),Z5972,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2053,Z7425,Z2053,Z2053⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z4582 u32 32) u96 96),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1342,(R (R Z6614 u54 54) u118 118),Z1342,Z1342⟩,⟨(R u43 Z2246 43),Z7566,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3153⟩,⟨⟨(R u16 Z674 16),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1539,(R (R Z6865 u54 54) u118 118),Z1539,Z1539⟩,⟨Z2435,(R Z7786 u104 104),Z2435,Z2435⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1071 87),(R (R Z5708 u32 32) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1887,(R (R Z7223 u54 54) u118 118),Z1887,Z1887⟩,(R Z2811 u23 23)⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨Z1220,(R (R Z6218 u54 54) u118 118),Z1220,Z1220⟩,⟨Z2069,Z7459,Z2069,Z2069⟩,(R u124 Z2986 124)⟩,⟨⟨Z478,(R (R Z4849 u32 32) u96 96),Z478,Z478⟩,⟨(R Z1383 u28 28),Z6712,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2300 45),(R (R Z7629 u54 54) u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z774 u80 80),(R Z5203 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u87 Z1609 87),(R (R Z6913 u54 54) u118 118),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2506 113),(R (R Z7823 u54 54) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5368 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z6980,Z1755,Z1755⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z188 u84 84),Z3756,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1123,(R (R Z5767 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z1967 u54 54),Z7267,(R Z1967 u54 54),(R Z1967 u54 54)⟩,Z2847⟩,⟨⟨Z353,(R (R Z4213 u32 32) u96 96),Z353,Z353⟩,⟨Z1299,Z6398,Z1299,Z1299⟩,⟨Z2203,Z7489,Z2203,Z2203⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨(R u107 Z545 107),(R Z4921 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1477,Z6794,Z1477,Z1477⟩,⟨(R u109 Z2327 109),(R (R Z7684 u54 54) u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R (R Z5454 u32 32) u96 96),Z936,Z936⟩,⟨(R u43 Z1792 43),Z7036,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z239 65),Z3821,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1177 87),Z5789,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,Z7402,Z2018,Z2018⟩,(R (R Z2887 u104 104) u118 118)⟩,⟨⟨(R u16 Z371 16),(R (R Z4556 u32 32) u96 96),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1327,(R (R Z6520 u54 54) u118 118),Z1327,Z1327⟩,⟨(R u107 Z2230 107),Z7538,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u92 Z611 92),(R (R Z5057 u78 78) u84 84),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1517,Z6830,Z1517,Z1517⟩,⟨(R u109 Z2360 109),(R Z7722 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,(R (R Z5613 u32 32) u96 96),Z1001,Z1001⟩,⟨Z1859,Z7191,Z1859,Z1859⟩,(R u49 Z2692 49)⟩,⟨⟨Z277,Z3873,Z277,Z277⟩,⟨(R u87 Z1193 87),Z6012,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2057,(R (R Z7430 u54 54) u118 118),Z2057,Z2057⟩,Z2965⟩,⟨⟨(R u65 Z437 65),(R (R Z4741 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1346 92),(R Z6654 u104 104),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2269 107),(R (R Z7574 u54 54) u118 118),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3180 u54 54)⟩,⟨⟨(R u16 Z683 16),(R (R (R Z5153 u32 32) u78 78) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1552,(R (R Z6874 u54 54) u118 118),Z1552,Z1552⟩,⟨Z2473,(R (R Z7792 u54 54) u118 118),Z2473,Z2473⟩,Z3385⟩⟩,⟨⟨⟨Z158,Z3707,Z158,Z158⟩,⟨(R u87 Z1082 87),(R (R Z5712 u32 32) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1892 45),Z7230,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u87 Z2817 87)⟩,⟨⟨(R Z325 u23 23),Z4008,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1230 87),Z6304,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2075,(R (R Z7464 u54 54) u118 118),Z2075,Z2075⟩,Z2990⟩,⟨⟨Z488,(R (R Z4862 u32 32) u96 96),Z488,Z488⟩,⟨(R u92 Z1389 92),Z6722,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2309 45),Z7641,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3216⟩,⟨⟨(R u16 Z779 16),(R (R Z5258 u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u87 Z1613 87),Z6937,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2510 113),(R (R (R Z7833 u54 54) u104 104) u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,(R (R (R Z5376 u32 32) u84 84) u96 96),Z901,Z901⟩,⟨Z1770,Z7002,Z1770,Z1770⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z192 u84 84),Z3761,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1132,(R (R Z5772 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1987,(R Z7278 u104 104),Z1987,Z1987⟩,Z2857⟩,⟨⟨Z357,Z4236,Z357,Z357⟩,⟨Z1305,Z6448,Z1305,Z1305⟩,⟨(R u43 Z2210 43),(R Z7506 u104 104),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z4956 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1494,Z6801,Z1494,Z1494⟩,⟨(R u45 Z2331 45),(R Z7699 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,(R (R Z5467 u32 32) u96 96),Z960,Z960⟩,⟨(R u107 Z1819 107),(R Z7089 u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2628⟩,⟨⟨Z261,Z3827,Z261,Z261⟩,⟨(R u87 Z1181 87),Z5807,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2043 u104 104),(R (R Z7407 u54 54) u118 118),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R Z2891 u104 104)⟩,⟨⟨Z382,(R (R Z4566 u32 32) u96 96),Z382,Z382⟩,⟨(R u92 Z1334 92),Z6574,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2236 107),Z7544,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z628 45),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1525,Z6849,Z1525,Z1525⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7732,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1015 u28 28),(R (R Z5663 u32 32) u96 96),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1867,(R Z7196 u104 104),Z1867,Z1867⟩,(R u113 Z2725 113)⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨(R u87 Z1197 87),(R (R Z6086 u54 54) u118 118),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2061,(R Z7438 u104 104),Z2061,Z2061⟩,(R Z2972 u60 60)⟩,⟨⟨Z455,(R Z4763 u78 78),Z455,Z455⟩,⟨Z1350,(R (R Z6676 u54 54) u118 118),Z1350,Z1350⟩,⟨(R u107 Z2273 107),Z7603,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3188⟩,⟨⟨Z724,(R Z5174 u78 78),Z724,Z724⟩,⟨(R (R Z1568 u78 78) u96 96),Z6882,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z7804 u54 54) u104 104) u118 118),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3415⟩⟩,⟨⟨⟨Z162,Z3713,Z162,Z162⟩,⟨Z1096,(R (R Z5753 u32 32) u96 96),Z1096,Z1096⟩,⟨(R u109 Z1924 109),Z7236,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2821⟩,⟨⟨Z331,Z4032,Z331,Z331⟩,⟨(R (R Z1253 u84 84) u96 96),Z6320,(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7470 u54 54) u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2999⟩,⟨⟨Z501,(R (R Z4867 u32 32) u96 96),Z501,Z501⟩,⟨(R u92 Z1395 92),Z6757,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2313 109),Z7665,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3235⟩,⟨⟨(R u16 Z786 16),(R (R Z5271 u32 32) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1617,Z6950,Z1617,Z1617⟩,⟨(R u113 Z2514 113),(R (R (R Z7837 u54 54) u104 104) u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5303,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6962,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7844 u54 54) u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z172,Z3721,Z172,Z172⟩,⟨Z1103,(R (R Z5759 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1943,(R (R Z7244 u54 54) u118 118),Z1943,Z1943⟩,Z2830⟩,⟨⟨(R u87 Z336 87),(R Z4124 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1278,Z6345,Z1278,Z1278⟩,⟨Z2177,(R (R Z7479 u54 54) u118 118),Z2177,Z2177⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R Z510 u78 78),Z4876,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6782,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2320 109),(R (R (R Z7674 u54 54) u104 104) u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R Z5382 u84 84),Z927,Z927⟩,⟨Z1778,(R Z7022 u104 104),Z1778,Z1778⟩,(R u49 Z2579 49)⟩,⟨⟨(R u1 Z213 1),Z3773,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1143 u118 118),(R (R Z5778 u32 32) u96 96),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1994 u118 118),(R (R Z7287 u54 54) u118 118),(R Z1994 u118 118),(R Z1994 u118 118)⟩,(R Z2864 u54 54)⟩,⟨⟨(R u16 Z362 16),(R (R Z4430 u32 32) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1314,Z6476,Z1314,Z1314⟩,⟨(R u43 Z2219 43),Z7517,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R u16 Z576 16),(R (R Z5013 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1507,(R (R Z6814 u54 54) u118 118),Z1507,Z1507⟩,⟨(R u45 Z2336 45),Z7704,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u84 84),(R (R Z5588 u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1837,(R Z7139 u104 104),Z1837,Z1837⟩,(R u124 Z2659 124)⟩,⟨⟨Z268,Z3842,Z268,Z268⟩,⟨(R u87 Z1186 87),Z5834,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,(R (R Z7419 u54 54) u118 118),Z2050,Z2050⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z402 u104 104),(R (R Z4572 u32 32) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1339,Z6600,Z1339,Z1339⟩,⟨(R u107 Z2241 107),(R (R Z7557 u54 54) u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1536,Z6858,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7778 u54 54) u118 118),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1067,(R (R Z5668 u32 32) u96 96),Z1067,Z1067⟩,⟨(R Z1884 u104 104),Z7207,(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2795⟩,⟨⟨(R Z298 u78 78),Z3882,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1213,Z6186,Z1213,Z1213⟩,⟨Z2066,(R Z7455 u104 104),Z2066,Z2066⟩,(R u124 Z2983 124)⟩,⟨⟨Z472,(R (R Z4803 u32 32) u96 96),Z472,Z472⟩,⟨Z1360,(R (R Z6700 u54 54) u118 118),Z1360,Z1360⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7623 u54 54) u118 118),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R Z3205 u118 118)⟩,⟨⟨Z767,(R Z5197 u84 84),Z767,Z767⟩,⟨Z1585,Z6903,Z1585,Z1585⟩,⟨(R u49 Z2495 49),Z7817,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5353 u32 32) u84 84) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,(R Z6976 u104 104),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R (R Z7850 u54 54) u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z3737,Z180,Z180⟩,⟨Z1112,(R (R Z5763 u32 32) u96 96),Z1112,Z1112⟩,⟨(R Z1964 u54 54),(R (R Z7261 u54 54) u118 118),(R Z1964 u54 54),(R Z1964 u54 54)⟩,Z2840⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4151 u32 32) u78 78) u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1286,Z6368,Z1286,Z1286⟩,⟨Z2200,(R (R Z7485 u54 54) u118 118),Z2200,Z2200⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z522 43),Z4894,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1467,(R (R Z6789 u54 54) u118 118),Z1467,Z1467⟩,⟨(R u109 Z2324 109),Z7681,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z932 u84 84),(R Z5398 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1782,(R (R Z7031 u54 54) u118 118),Z1782,Z1782⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z227 65),Z3800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u118 118),(R (R Z5784 u32 32) u96 96),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2008,Z7398,Z2008,Z2008⟩,Z2873⟩,⟨⟨(R u16 Z367 16),(R (R Z4514 u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1324,Z6492,Z1324,Z1324⟩,⟨(R u107 Z2226 107),(R Z7533 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u92 Z599 92),(R (R Z5017 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1514,Z6824,Z1514,Z1514⟩,⟨(R u109 Z2356 109),(R (R Z7714 u54 54) u118 118),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,(R (R Z5610 u32 32) u96 96),Z995,Z995⟩,⟨Z1854,(R Z7160 u104 104),Z1854,Z1854⟩,(R u124 Z2671 124)⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨(R u87 Z1190 87),Z5984,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,Z7426,Z2054,Z2054⟩,Z2942⟩,⟨⟨Z406,(R (R Z4584 u32 32) u96 96),Z406,Z406⟩,⟨Z1343,(R (R Z6616 u54 54) u118 118),Z1343,Z1343⟩,⟨(R u43 Z2247 43),Z7569,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3158⟩,⟨⟨Z676,(R (R (R Z5150 u32 32) u78 78) u96 96),Z676,Z676⟩,⟨(R Z1540 u32 32),(R Z6869 u104 104),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u16 Z2453 16),(R (R Z7787 u54 54) u118 118),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1072 87),(R (R Z5709 u32 32) u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1888 u104 104),Z7226,(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R Z2812 u23 23)⟩,⟨⟨(R Z321 u23 23),Z3976,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1224 u23 23),(R (R Z6220 u54 54) u118 118),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2072,Z7460,Z2072,Z2072⟩,(R u124 Z2987 124)⟩,⟨⟨Z480,(R (R Z4859 u32 32) u96 96),Z480,Z480⟩,⟨(R Z1385 u28 28),Z6713,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2301 45),Z7632,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3209 u118 118)⟩,⟨⟨(R Z775 u80 80),(R (R Z5212 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1610,Z6916,Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R (R Z7827 u54 54) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R (R (R Z5373 u32 32) u84 84) u96 96),Z883,Z883⟩,⟨Z1756,Z6981,Z1756,Z1756⟩,(R u113 Z2550 113)⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨Z1124,(R (R Z5768 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z1968 u54 54),Z7270,(R Z1968 u54 54),(R Z1968 u54 54)⟩,Z2848⟩,⟨⟨Z354,(R (R Z4214 u32 32) u96 96),Z354,Z354⟩,⟨Z1301,Z6400,Z1301,Z1301⟩,⟨Z2204,Z7496,Z2204,Z2204⟩,(R u124 Z3083 124)⟩,⟨⟨(R u107 Z547 107),(R (R Z4927 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1489,Z6795,Z1489,Z1489⟩,⟨(R u109 Z2328 109),Z7686,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z945,(R (R Z5464 u32 32) u96 96),Z945,Z945⟩,⟨(R u43 Z1793 43),(R Z7076 u104 104),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2616 113)⟩,⟨⟨Z244,Z3823,Z244,Z244⟩,⟨(R u87 Z1178 87),Z5791,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2020,Z7403,Z2020,Z2020⟩,(R Z2888 u118 118)⟩,⟨⟨Z372,(R (R Z4558 u32 32) u96 96),Z372,Z372⟩,⟨(R Z1328 u28 28),Z6530,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u107 Z2232 107),Z7539,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5063 u32 32) u78 78) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1518,Z6834,Z1518,Z1518⟩,⟨(R u109 Z2361 109),(R (R Z7723 u54 54) u118 118),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3319⟩⟩,⟨⟨⟨Z87,Z3654,Z87,Z87⟩,⟨Z1002,(R (R Z5615 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1862,Z7193,Z1862,Z1862⟩,(R u49 Z2694 49)⟩,⟨⟨Z283,Z3874,Z283,Z283⟩,⟨(R u87 Z1194 87),(R (R Z6016 u54 54) u118 118),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2058,Z7433,Z2058,Z2058⟩,Z2966⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1347 92),(R (R (R Z6660 u54 54) u104 104) u118 118),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2270 107),(R (R Z7584 u54 54) u118 118),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3181⟩,⟨⟨(R u16 Z685 16),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1554,(R (R Z6878 u54 54) u118 118),Z1554,Z1554⟩,⟨(R Z2482 u104 104),(R (R Z7793 u54 54) u118 118),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3388⟩⟩,⟨⟨⟨Z159,Z3708,Z159,Z159⟩,⟨(R u87 Z1083 87),(R (R Z5713 u32 32) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1904 45),Z7231,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2818⟩,⟨⟨Z328,(R (R Z4010 u32 32) u96 96),Z328,Z328⟩,⟨(R u87 Z1231 87),Z6313,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7466,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2991⟩,⟨⟨Z489,(R (R Z4863 u32 32) u96 96),Z489,Z489⟩,⟨(R u92 Z1390 92),Z6726,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2310 45),Z7642,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3220⟩,⟨⟨(R u16 Z781 16),(R (R Z5268 u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1614,(R Z6940 u104 104),Z1614,Z1614⟩,⟨(R u113 Z2511 113),(R Z7834 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R (R (R Z5377 u32 32) u84 84) u96 96),Z906,Z906⟩,⟨Z1771,(R Z7003 u104 104),Z1771,Z1771⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z193 u84 84),Z3762,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1133,(R (R Z5773 u32 32) u96 96),Z1133,Z1133⟩,⟨(R (R Z1990 u104 104) u118 118),(R (R (R Z7279 u54 54) u104 104) u118 118),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,Z2858⟩,⟨⟨(R u16 Z358 16),(R (R (R Z4276 u32 32) u84 84) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1306,Z6450,Z1306,Z1306⟩,⟨(R u43 Z2212 43),Z7507,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u107 Z556 107),(R (R Z4981 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1497,(R (R Z6802 u54 54) u118 118),Z1497,Z1497⟩,⟨(R u45 Z2332 45),Z7700,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z962 u23 23),(R (R Z5468 u32 32) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1827 107),Z7102,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2635⟩,⟨⟨Z262,Z3828,Z262,Z262⟩,⟨(R u87 Z1182 87),Z5819,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2044 u104 104),Z7410,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R (R Z2892 u104 104) u118 118)⟩,⟨⟨Z385,(R (R Z4568 u32 32) u96 96),Z385,Z385⟩,⟨(R u92 Z1335 92),(R Z6578 u104 104),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2237 107),Z7545,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z634 45),(R (R Z5081 u78 78) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1526,(R Z6850 u104 104),Z1526,Z1526⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7770 u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,(R (R Z5664 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1873,(R (R Z7198 u54 54) u118 118),Z1873,Z1873⟩,(R u113 Z2726 113)⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨(R u87 Z1198 87),Z6134,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2062,Z7439,Z2062,Z2062⟩,(R u124 Z2973 124)⟩,⟨⟨Z459,(R (R Z4774 u32 32) u96 96),Z459,Z459⟩,⟨Z1351,Z6686,Z1351,Z1351⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7608 u54 54) u118 118),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3196⟩,⟨⟨(R u16 Z726 16),(R Z5183 u78 78),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6883,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7808 u54 54) u118 118),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3418⟩⟩,⟨⟨⟨Z163,Z3715,Z163,Z163⟩,⟨Z1097,(R (R Z5754 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u109 Z1925 109),Z7237,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u87 Z2822 87)⟩,⟨⟨(R u87 Z332 87),(R (R Z4081 u32 32) u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1254,Z6330,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7474 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3011 43)⟩,⟨⟨Z505,Z4868,Z505,Z505⟩,⟨Z1401,(R (R Z6760 u54 54) u118 118),Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z7666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3236⟩,⟨⟨(R u16 Z788 16),(R (R Z5272 u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u87 Z1618 87),(R Z6953 u104 104),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),(R (R (R Z7838 u54 54) u104 104) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5317 u32 32) u84 84) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6967 u54 54) u118 118),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R (R Z7845 u54 54) u118 118),Z2522,Z2522⟩⟩,⟨⟨Z174,Z3722,Z174,Z174⟩,⟨Z1106,(R (R Z5760 u32 32) u96 96),Z1106,Z1106⟩,⟨Z1944,Z7246,Z1944,Z1944⟩,(R u87 Z2831 87)⟩,⟨⟨(R u87 Z340 87),(R Z4148 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1279,Z6346,Z1279,Z1279⟩,⟨Z2178,Z7482,Z2178,Z2178⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z511 u78 78),Z4878,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6784,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2321 109),(R Z7676 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,(R Z5383 u84 84),Z929,Z929⟩,⟨Z1779,(R (R (R Z7023 u54 54) u104 104) u118 118),Z1779,Z1779⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u118 118),(R (R Z5779 u32 32) u96 96),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1995 u104 104) u118 118),(R (R Z7288 u54 54) u118 118),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,Z2865⟩,⟨⟨Z363,(R (R Z4432 u32 32) u96 96),Z363,Z363⟩,⟨Z1315,(R (R Z6478 u54 54) u118 118),Z1315,Z1315⟩,⟨(R u43 Z2222 43),(R (R Z7518 u54 54) u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R Z589 u28 28),(R (R Z5014 u32 32) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1509,Z6820,Z1509,Z1509⟩,⟨(R u45 Z2337 45),(R (R Z7708 u54 54) u118 118),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R (R Z5598 u32 32) u96 96),Z990,Z990⟩,⟨Z1849,(R (R Z7141 u54 54) u118 118),Z1849,Z1849⟩,(R u124 Z2662 124)⟩,⟨⟨Z269,Z3847,Z269,Z269⟩,⟨(R u87 Z1187 87),Z5838,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,Z7422,Z2051,Z2051⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4574 u32 32) u96 96),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1340,(R Z6605 u104 104),Z1340,Z1340⟩,⟨(R u43 Z2243 43),(R (R Z7562 u54 54) u118 118),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1537,(R (R Z6859 u54 54) u118 118),Z1537,Z1537⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7782 u104 104),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1068 u23 23),(R (R Z5670 u32 32) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1885 u104 104),Z7208,(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R Z2809 u23 23)⟩,⟨⟨(R Z299 u78 78),Z3883,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1214,Z6198,Z1214,Z1214⟩,⟨Z2067,Z7456,Z2067,Z2067⟩,(R u124 Z2984 124)⟩,⟨⟨Z474,(R (R Z4828 u32 32) u96 96),Z474,Z474⟩,⟨Z1371,Z6708,Z1371,Z1371⟩,⟨(R u45 Z2298 45),(R (R Z7627 u54 54) u118 118),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5198 u32 32) u84 84) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1588,Z6905,Z1588,Z1588⟩,⟨(R u49 Z2500 49),(R (R (R Z7819 u54 54) u104 104) u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5358 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1743,Z6977,Z1743,Z1743⟩,⟨(R u49 Z2530 49),(R (R Z7851 u54 54) u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z3738,Z182,Z182⟩,⟨(R Z1121 u54 54),(R (R Z5764 u32 32) u96 96),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1965,Z7263,Z1965,Z1965⟩,Z2845⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1287,Z6372,Z1287,Z1287⟩,⟨Z2201,Z7487,Z2201,Z2201⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z531 43),(R (R Z4905 u78 78) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1468,Z6792,Z1468,Z1468⟩,⟨(R u109 Z2325 109),(R (R Z7682 u54 54) u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z933 u84 84),(R (R Z5433 u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1784,(R (R Z7032 u54 54) u118 118),Z1784,Z1784⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z232 65),Z3818,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1175 87),(R (R Z5785 u32 32) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2012,Z7399,Z2012,Z2012⟩,Z2875⟩,⟨⟨(R u16 Z368 16),(R (R Z4516 u32 32) u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1325,Z6497,Z1325,Z1325⟩,⟨(R u107 Z2228 107),Z7534,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u92 Z605 92),(R (R Z5019 u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1515,(R (R Z6825 u54 54) u118 118),Z1515,Z1515⟩,⟨(R u109 Z2357 109),(R (R (R Z7719 u54 54) u104 104) u118 118),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z996,(R (R Z5611 u32 32) u96 96),Z996,Z996⟩,⟨Z1856,(R (R Z7167 u54 54) u118 118),Z1856,Z1856⟩,(R Z2677 u84 84)⟩,⟨⟨Z273,Z3866,Z273,Z273⟩,⟨(R u87 Z1191 87),Z6000,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2055,(R Z7428 u104 104),Z2055,Z2055⟩,Z2946⟩,⟨⟨(R u1 Z414 1),(R (R Z4586 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1344 92),Z6628,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2249 43),Z7571,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3171⟩,⟨⟨Z679,(R (R (R Z5151 u32 32) u78 78) u96 96),Z679,Z679⟩,⟨(R Z1541 u32 32),(R (R (R Z6870 u54 54) u104 104) u118 118),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u16 Z2455 16),Z7790,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3378⟩⟩,⟨⟨⟨Z139,Z3691,Z139,Z139⟩,⟨Z1076,(R (R Z5710 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1889 u104 104),Z7227,(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2815⟩,⟨⟨(R Z323 u23 23),(R Z3980 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1225 u23 23) u32 32),Z6232,(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z2073,Z7461,Z2073,Z2073⟩,(R u124 Z2988 124)⟩,⟨⟨Z483,(R (R Z4860 u32 32) u96 96),Z483,Z483⟩,⟨(R u92 Z1387 92),Z6717,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2306 45),Z7634,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3210 u118 118)⟩,⟨⟨Z776,(R (R Z5237 u32 32) u96 96),Z776,Z776⟩,⟨Z1611,Z6933,Z1611,Z1611⟩,⟨(R u113 Z2508 113),(R (R Z7828 u54 54) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z894,(R (R (R Z5374 u32 32) u84 84) u96 96),Z894,Z894⟩,⟨Z1768,(R (R Z6988 u54 54) u118 118),Z1768,Z1768⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z190 u84 84),Z3759,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1126,(R (R Z5769 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z1969 u54 54),Z7271,(R Z1969 u54 54),(R Z1969 u54 54)⟩,Z2849⟩,⟨⟨(R u16 Z355 16),(R (R Z4215 u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1302,(R (R Z6434 u54 54) u118 118),Z1302,Z1302⟩,⟨Z2205,(R (R Z7497 u54 54) u118 118),Z2205,Z2205⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1490,Z6797,Z1490,Z1490⟩,⟨Z2329,Z7687,Z2329,Z2329⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z957 u23 23),(R (R Z5465 u32 32) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1815 107),(R (R Z7078 u54 54) u118 118),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2617 113)⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨(R u87 Z1179 87),Z5792,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2021,(R Z7405 u104 104),Z2021,Z2021⟩,(R (R Z2889 u104 104) u118 118)⟩,⟨⟨(R u16 Z373 16),(R (R Z4560 u32 32) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1330 u28 28),Z6532,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2234 107),Z7541,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z618,(R (R Z5076 u78 78) u84 84),Z618,Z618⟩,⟨Z1519,(R (R Z6835 u54 54) u118 118),Z1519,Z1519⟩,⟨(R u109 Z2363 109),(R (R Z7728 u54 54) u118 118),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3321⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨Z1005,(R (R Z5616 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1863,Z7194,Z1863,Z1863⟩,(R u49 Z2700 49)⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨(R u87 Z1195 87),Z6026,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2059,Z7435,Z2059,Z2059⟩,(R Z2968 u60 60)⟩,⟨⟨(R u65 Z446 65),(R Z4759 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1348 92),(R Z6670 u104 104),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7587,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R Z3182 u54 54)⟩,⟨⟨Z688,(R (R (R Z5156 u32 32) u78 78) u96 96),Z688,Z688⟩,⟨Z1563,(R (R Z6879 u54 54) u118 118),Z1563,Z1563⟩,⟨(R (R Z2483 u80 80) u104 104),Z7796,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3390⟩⟩,⟨⟨⟨Z160,Z3710,Z160,Z160⟩,⟨Z1093,(R (R Z5715 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1913,(R Z7232 u104 104),Z1913,Z1913⟩,Z2819⟩,⟨⟨(R u87 Z329 87),(R (R Z4011 u32 32) u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1237 87),Z6314,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7467,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2992⟩,⟨⟨Z495,(R (R Z4864 u32 32) u96 96),Z495,Z495⟩,⟨(R u92 Z1391 92),(R (R Z6727 u54 54) u118 118),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2311 45),(R (R Z7656 u54 54) u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3232⟩,⟨⟨(R u16 Z782 16),(R (R Z5269 u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u87 Z1615 87),(R (R Z6942 u54 54) u118 118),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2512 113),(R Z7835 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,(R (R (R Z5378 u32 32) u84 84) u96 96),Z907,Z907⟩,⟨Z1772,(R (R Z7005 u54 54) u118 118),Z1772,Z1772⟩,(R u113 Z2558 113)⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1135,(R (R Z5774 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z1991 u104 104),(R Z7281 u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2859⟩,⟨⟨Z359,(R Z4286 u84 84),Z359,Z359⟩,⟨Z1307,Z6460,Z1307,Z1307⟩,⟨(R u43 Z2213 43),(R (R Z7508 u54 54) u118 118),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R u107 Z557 107),(R (R Z4992 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1498,Z6805,Z1498,Z1498⟩,⟨(R u45 Z2333 45),(R (R Z7701 u54 54) u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3601,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z979 87),(R (R Z5469 u32 32) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1828 107),(R (R Z7103 u54 54) u118 118),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2647⟩,⟨⟨Z263,Z3829,Z263,Z263⟩,⟨(R u87 Z1183 87),Z5828,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2046 u104 104),Z7411,(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2893⟩,⟨⟨Z391,(R (R Z4569 u32 32) u96 96),Z391,Z391⟩,⟨(R u92 Z1336 92),(R (R Z6586 u54 54) u118 118),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2238 107),(R Z7552 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z5083 u78 78) u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1527,Z6851,Z1527,Z1527⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7772 u54 54) u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3674,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1063 u23 23),(R (R Z5665 u32 32) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1877,Z7200,Z1877,Z1877⟩,(R Z2731 u118 118)⟩,⟨⟨(R Z294 u78 78),Z3879,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1199 87),(R Z6145 u104 104),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2063,(R (R Z7440 u54 54) u118 118),Z2063,Z2063⟩,(R u124 Z2975 124)⟩,⟨⟨Z463,(R (R (R Z4789 u32 32) u84 84) u96 96),Z463,Z463⟩,⟨Z1352,Z6688,Z1352,Z1352⟩,⟨(R u107 Z2275 107),(R (R Z7614 u54 54) u118 118),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3197⟩,⟨⟨(R u16 Z732 16),(R Z5188 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6889,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2490 49),Z7809,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3432⟩⟩,⟨⟨⟨Z164,Z3716,Z164,Z164⟩,⟨Z1098,(R (R Z5755 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u109 Z1930 109),Z7239,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u87 Z2823 87)⟩,⟨⟨Z333,(R (R Z4082 u32 32) u96 96),Z333,Z333⟩,⟨Z1255,Z6332,Z1255,Z1255⟩,⟨Z2155,(R (R (R Z7475 u54 54) u104 104) u118 118),Z2155,Z2155⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z506 u78 78),Z4869,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1412,Z6779,Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z7667 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨(R u16 Z790 16),(R (R Z5273 u32 32) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1621 u96 96),Z6954,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2518 113),(R (R (R Z7839 u54 54) u104 104) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5342 u32 32) u84 84) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6971,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z7848,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z3733,Z176,Z176⟩,⟨Z1107,(R (R Z5761 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1950,Z7247,Z1950,Z1950⟩,(R u87 Z2833 87)⟩,⟨⟨(R u87 Z342 87),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1281,Z6347,Z1281,Z1281⟩,⟨Z2180,(R (R Z7483 u54 54) u118 118),Z2180,Z2180⟩,(R u107 Z3037 107)⟩,⟨⟨Z512,Z4879,Z512,Z512⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6785,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u109 Z2322 109),(R Z7677 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(R Z5385 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1780,(R Z7026 u104 104),Z1780,Z1780⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1145 u118 118),(R (R Z5781 u32 32) u96 96),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1996,(R (R Z7289 u54 54) u118 118),Z1996,Z1996⟩,(R Z2866 u54 54)⟩,⟨⟨(R u16 Z364 16),(R (R Z4474 u32 32) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1316,(R (R Z6480 u54 54) u118 118),Z1316,Z1316⟩,⟨(R u43 Z2224 43),Z7521,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3099 124)⟩,⟨⟨Z593,(R (R Z5015 u32 32) u96 96),Z593,Z593⟩,⟨Z1510,Z6821,Z1510,Z1510⟩,⟨(R u45 Z2338 45),Z7710,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R (R Z5608 u32 32) u96 96),Z992,Z992⟩,⟨Z1850,(R Z7158 u104 104),Z1850,Z1850⟩,(R u124 Z2665 124)⟩,⟨⟨Z270,Z3848,Z270,Z270⟩,⟨(R u87 Z1188 87),Z5970,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2052,Z7423,Z2052,Z2052⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4576 u32 32) u96 96),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1341,Z6612,Z1341,Z1341⟩,⟨(R u43 Z2244 43),(R (R Z7563 u54 54) u118 118),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5148 u32 32) u78 78) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1538,Z6862,Z1538,Z1538⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7783 u54 54) u104 104) u118 118),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1070 87),(R (R Z5671 u32 32) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1886 u104 104),(R (R Z7211 u54 54) u118 118),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R Z2810 u23 23)⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1217,Z6204,Z1217,Z1217⟩,⟨Z2068,(R (R Z7457 u54 54) u118 118),Z2068,Z2068⟩,(R u124 Z2985 124)⟩,⟨⟨Z475,(R (R Z4839 u32 32) u96 96),Z475,Z475⟩,⟨Z1377,Z6710,Z1377,Z1377⟩,⟨(R u45 Z2299 45),(R (R Z7628 u54 54) u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3207⟩,⟨⟨(R Z773 u80 80),(R Z5201 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,Z6908,Z1591,Z1591⟩,⟨(R u49 Z2505 49),(R Z7822 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5363 u32 32) u84 84) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,(R (R Z6978 u54 54) u118 118),Z1754,Z1754⟩,(R u49 Z2531 49)⟩,⟨⟨Z185,Z3739,Z185,Z185⟩,⟨Z1122,(R (R Z5766 u32 32) u96 96),Z1122,Z1122⟩,⟨(R Z1966 u54 54),Z7264,(R Z1966 u54 54),(R Z1966 u54 54)⟩,Z2846⟩,⟨⟨Z348,(R Z4172 u78 78),Z348,Z348⟩,⟨Z1293,(R Z6378 u104 104),Z1293,Z1293⟩,⟨Z2202,Z7488,Z2202,Z2202⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1471,Z6793,Z1471,Z1471⟩,⟨(R u109 Z2326 109),(R (R Z7683 u54 54) u118 118),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R (R Z5444 u32 32) u96 96),Z934,Z934⟩,⟨(R u43 Z1789 43),(R (R Z7033 u54 54) u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z237 65),Z3820,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1176 87),(R (R Z5788 u32 32) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2017,Z7400,Z2017,Z2017⟩,Z2884⟩,⟨⟨(R u16 Z370 16),(R (R Z4554 u32 32) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1326,Z6499,Z1326,Z1326⟩,⟨(R u107 Z2229 107),(R (R Z7535 u54 54) u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u92 Z607 92),(R (R Z5020 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1516,Z6828,Z1516,Z1516⟩,⟨(R u109 Z2358 109),(R Z7721 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R (R Z5612 u32 32) u96 96),Z999,Z999⟩,⟨Z1858,(R (R Z7169 u54 54) u118 118),Z1858,Z1858⟩,Z2681⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨(R u87 Z1192 87),Z6010,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2056,Z7429,Z2056,Z2056⟩,Z2956⟩,⟨⟨(R u65 Z434 65),(R (R Z4588 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1345 92),(R (R Z6638 u54 54) u118 118),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2251 43),Z7573,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3179 u54 54)⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5152 u32 32) u78 78) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1550,(R Z6873 u104 104),Z1550,Z1550⟩,⟨Z2456,(R (R Z7791 u54 54) u118 118),Z2456,Z2456⟩,Z3384⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨Z1077,(R (R Z5711 u32 32) u96 96),Z1077,Z1077⟩,⟨Z1890,Z7229,Z1890,Z1890⟩,Z2816⟩,⟨⟨(R Z324 u23 23),Z3984,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R Z1226 u23 23) u32 32),Z6302,(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2074,Z7463,Z2074,Z2074⟩,Z2989⟩,⟨⟨Z484,(R (R Z4861 u32 32) u96 96),Z484,Z484⟩,⟨(R u92 Z1388 92),Z6719,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2307 45),(R (R Z7639 u54 54) u118 118),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3211⟩,⟨⟨(R u16 Z778 16),(R (R Z5248 u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u87 Z1612 87),Z6934,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2509 113),(R (R Z7829 u54 54) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,(R (R (R Z5375 u32 32) u84 84) u96 96),Z900,Z900⟩,⟨Z1769,Z6991,Z1769,Z1769⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z191 u84 84),Z3760,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1127,(R (R Z5770 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1976,(R (R Z7274 u54 54) u118 118),Z1976,Z1976⟩,Z2850⟩,⟨⟨Z356,(R (R Z4216 u32 32) u96 96),Z356,Z356⟩,⟨Z1304,(R (R Z6436 u54 54) u118 118),Z1304,Z1304⟩,⟨Z2206,Z7503,Z2206,Z2206⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u107 Z551 107),(R Z4947 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1493,Z6798,Z1493,Z1493⟩,⟨(R u45 Z2330 45),Z7697,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z959 u23 23),(R (R Z5466 u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1818 107),Z7081,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2626⟩,⟨⟨Z255,Z3826,Z255,Z255⟩,⟨(R u87 Z1180 87),Z5798,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2041,Z7406,Z2041,Z2041⟩,(R (R Z2890 u104 104) u118 118)⟩,⟨⟨Z380,(R (R Z4564 u32 32) u96 96),Z380,Z380⟩,⟨(R Z1333 u28 28),Z6572,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2235 107),(R (R Z7542 u54 54) u118 118),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u45 Z622 45),(R (R Z5077 u78 78) u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1524,Z6838,Z1524,Z1524⟩,⟨(R Z2381 u78 78),(R (R Z7729 u54 54) u118 118),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,(R (R Z5653 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1866,Z7195,Z1866,Z1866⟩,(R u113 Z2720 113)⟩,⟨⟨Z286,Z3876,Z286,Z286⟩,⟨(R u87 Z1196 87),Z6028,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2060,Z7436,Z2060,Z2060⟩,Z2971⟩,⟨⟨(R u65 Z449 65),(R Z4760 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1349 92),(R Z6672 u104 104),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2272 107),(R (R Z7601 u54 54) u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3184 u54 54)⟩,⟨⟨Z696,(R Z5157 u78 78),Z696,Z696⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z6880 u54 54) u118 118),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R Z2484 u80 80),(R Z7803 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3412⟩⟩,⟨⟨⟨Z161,Z3712,Z161,Z161⟩,⟨Z1095,(R (R Z5716 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u109 Z1918 109),(R (R Z7234 u54 54) u118 118),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u87 Z2820 87)⟩,⟨⟨Z330,(R (R Z4012 u32 32) u96 96),Z330,Z330⟩,⟨Z1243,Z6316,Z1243,Z1243⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7468 u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2997⟩,⟨⟨Z500,(R (R Z4866 u32 32) u96 96),Z500,Z500⟩,⟨(R u92 Z1394 92),Z6736,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2312 45),(R (R Z7663 u54 54) u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3234⟩,⟨⟨(R u16 Z784 16),(R (R Z5270 u32 32) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u87 Z1616 87),Z6947,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2513 113),(R Z7836 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,(R (R (R Z5380 u32 32) u84 84) u96 96),Z908,Z908⟩,⟨Z1774,(R (R Z7012 u54 54) u118 118),Z1774,Z1774⟩,(R Z2574 u118 118)⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1138,(R (R Z5775 u32 32) u96 96),Z1138,Z1138⟩,⟨(R (R Z1992 u104 104) u118 118),(R Z7282 u104 104),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,Z2860⟩,⟨⟨Z360,(R (R Z4330 u32 32) u96 96),Z360,Z360⟩,⟨Z1312,Z6464,Z1312,Z1312⟩,⟨(R u43 Z2216 43),Z7511,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R u107 Z558 107),(R (R Z5002 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,Z6806,Z1503,Z1503⟩,⟨(R u45 Z2334 45),Z7702,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z980 87),(R (R Z5471 u32 32) u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1830 107),(R (R Z7114 u54 54) u118 118),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2650 u60 60)⟩,⟨⟨Z264,Z3830,Z264,Z264⟩,⟨(R u87 Z1184 87),Z5830,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2047 u104 104),Z7414,(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u49 Z2898 49)⟩,⟨⟨(R Z400 u80 80),(R (R Z4570 u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1337 92),(R (R Z6588 u54 54) u118 118),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2239 107),(R (R (R Z7553 u54 54) u104 104) u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1528,(R (R Z6852 u54 54) u118 118),Z1528,Z1528⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7776 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1064 u23 23),(R (R Z5666 u32 32) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1878,Z7201,Z1878,Z1878⟩,Z2787⟩,⟨⟨(R Z295 u78 78),Z3880,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1200 87),(R (R Z6156 u54 54) u118 118),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2064,Z7442,Z2064,Z2064⟩,(R u124 Z2976 124)⟩,⟨⟨Z466,(R Z4790 u84 84),Z466,Z466⟩,⟨Z1353,(R (R Z6694 u54 54) u118 118),Z1353,Z1353⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z7619 u54 54) u104 104) u118 118),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3200⟩,⟨⟨Z750,(R Z5189 u78 78),Z750,Z750⟩,⟨Z1572,Z6892,Z1572,Z1572⟩,⟨(R u49 Z2491 49),Z7811,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3433⟩⟩,⟨⟨⟨Z166,Z3718,Z166,Z166⟩,⟨Z1100,(R (R Z5756 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u109 Z1931 109),Z7240,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2827⟩,⟨⟨(R u87 Z334 87),(R (R Z4083 u32 32) u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1257,(R (R Z6334 u54 54) u118 118),Z1257,Z1257⟩,⟨Z2175,(R Z7477 u104 104),Z2175,Z2175⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R Z507 u78 78),Z4871,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1442 92),Z6780,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2316 109),(R (R Z7669 u54 54) u118 118),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3241⟩,⟨⟨(R u16 Z792 16),(R (R Z5275 u32 32) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6955 u54 54) u118 118),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7842 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31449 ok31449)
