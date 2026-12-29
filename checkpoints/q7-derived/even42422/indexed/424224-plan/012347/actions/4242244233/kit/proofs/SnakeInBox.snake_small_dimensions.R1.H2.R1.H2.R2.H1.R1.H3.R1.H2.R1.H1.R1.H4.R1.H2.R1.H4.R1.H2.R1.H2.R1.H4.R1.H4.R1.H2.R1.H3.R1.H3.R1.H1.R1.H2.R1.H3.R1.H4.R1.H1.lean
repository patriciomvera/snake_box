import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s32092 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 198921) (lf 8389848737566780) (lf 3589)) (node (lf 7661178377) (lf 8740312165951504) (lf 7661178377) (lf 7661178377)) (node (lf 67207870) (lf 8953901428043860) (lf 67207870) (lf 67207870)) (node (lf 8601235784829092) (lf 27938287628) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 22722974341) (lf 215393) (lf 22722974341) (lf 22722974341)) (node (lf 32123999887) (lf 32253730846) (lf 32123999887) (lf 32123999887)) (node (lf 105037) (lf 14526159292452) (lf 105037) (lf 105037)) (node (lf 32408718029) (lf 8596688995374100) (lf 32408718029) (lf 32408718029))) (node (node (lf 38083720) (lf 51211318) (lf 38083720) (lf 38083720)) (node (lf 5552520258378024980) (lf 53540940) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 8458639374389392) (lf 16246171031632) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 17624595028176) (lf 7331290688813092) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 8138255) (lf 17483252431956) (lf 8138255) (lf 8138255)) (node (lf 50161307) (lf 14041354377256) (lf 50161307) (lf 50161307)) (node (lf 63051) (lf 8175711867140104) (lf 63051) (lf 63051)) (node (lf 17625670871256) (lf 8319477576945706) (lf 17625670871256) (lf 17625670871256)))) (node (node (node (lf 83603) (lf 206113) (lf 8601232533936208) (lf 83603)) (node (lf 31317117577) (lf 28494047256) (lf 31317117577) (lf 31317117577)) (node (lf 28642216581) (lf 16246152157192) (lf 28642216581) (lf 28642216581)) (node (lf 16270021193) (lf 17618526308364) (lf 16270021193) (lf 16270021193))) (node (node (lf 53288587) (lf 205173) (lf 53288587) (lf 53288587)) (node (lf 17063441) (lf 24473267246) (lf 17063441) (lf 17063441)) (node (lf 16247379040970) (lf 14526159816742) (lf 16247379040970) (lf 16247379040970)) (node (lf 6597218146260130862) (lf 8316588406111252) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 24333593235) (lf 83580) (lf 24333593235) (lf 24333593235)) (node (lf 16792832788628) (lf 66649212) (lf 16792832788628) (lf 16792832788628)) (node (lf 32940337813) (lf 11288257239048) (lf 32940337813) (lf 32940337813)) (node (lf 6705586425683814452) (lf 9023164218658852) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 33297) (lf 22586347536) (lf 33297) (lf 33297)) (node (lf 50690741) (lf 8950048037044270) (lf 50690741) (lf 50690741)) (node (lf 113245) (lf 16374323223564) (lf 113245) (lf 113245)) (node (lf 6849983639570143292) (lf 8597929972496434) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 13491068014725) (lf 214327) (lf 13491068014725) (lf 13491068014725)) (node (lf 28595749) (lf 6415945641256984) (lf 28595749) (lf 28595749)) (node (lf 10890808901) (lf 31730751500) (lf 10890808901) (lf 10890808901)) (node (lf 32407669417) (lf 6625951021549582) (lf 32407669417) (lf 32407669417))) (node (node (lf 21378702983) (lf 211867) (lf 21378702983) (lf 21378702983)) (node (lf 5516420680164066322) (lf 32259498036) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32132402831) (lf 28366630962) (lf 32132402831) (lf 32132402831)) (node (lf 34288279215) (lf 8596416264948772) (lf 34288279215) (lf 34288279215))) (node (node (lf 40185491) (lf 14044991363118) (lf 40185491) (lf 40185491)) (node (lf 8739122741) (lf 8739764289181726) (lf 8739122741) (lf 8739122741)) (node (lf 111303) (lf 7329637663262728) (lf 111303) (lf 111303)) (node (lf 31780407) (lf 9020140830095398) (lf 31780407) (lf 31780407))) (node (node (lf 8034428933981316) (lf 8455126335372304) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 25954184863) (lf 8953897133076532) (lf 25954184863) (lf 25954184863)) (node (lf 118501) (lf 13078728558604) (lf 118501) (lf 118501)) (node (lf 8989227831901374) (lf 13081949796408) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 5509489161) (lf 212301) (lf 5509489161) (lf 5509489161)) (node (lf 12342799) (lf 8740313239693336) (lf 12342799) (lf 12342799)) (node (lf 31329723081) (lf 14525081352212) (lf 31329723081) (lf 31329723081)) (node (lf 65919723) (lf 8601223675566094) (lf 65919723) (lf 65919723))) (node (node (lf 7259959083209862) (lf 13422886408216) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8201201189) (lf 28504533056) (lf 8201201189) (lf 8201201189)) (node (lf 29663817) (lf 14526165583932) (lf 29663817) (lf 29663817)) (node (lf 29678161) (lf 7330603494040612) (lf 29678161) (lf 29678161))) (node (node (lf 5047131659050690568) (lf 26222852160) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16257413673) (lf 7260510164118568) (lf 16257413673) (lf 16257413673)) (node (lf 23374361) (lf 7330049980126216) (lf 23374361) (lf 23374361)) (node (lf 17345860153) (lf 6909079025907754) (lf 17345860153) (lf 17345860153))) (node (node (lf 31052357287) (lf 12388865697808) (lf 31052357287) (lf 31052357287)) (node (lf 17071673) (lf 8951424842508352) (lf 17071673) (lf 17071673)) (node (lf 117349) (lf 13491852301324) (lf 117349) (lf 117349)) (node (lf 33878641) (lf 16798721298488) (lf 33878641) (lf 33878641))))) (node (node (node (node (lf 69253) (lf 208137) (lf 9023442317793340) (lf 69253)) (node (lf 10766857) (lf 17061790150672) (lf 10766857) (lf 10766857)) (node (lf 102083) (lf 17486992439408) (lf 102083) (lf 102083)) (node (lf 29150759) (lf 34393321484) (lf 29150759) (lf 29150759))) (node (node (lf 27022144137) (lf 202083) (lf 27022144137) (lf 27022144137)) (node (lf 13080233331854) (lf 23397948456) (lf 13080233331854) (lf 13080233331854)) (node (lf 5984586550283113540) (lf 16246159497252) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32274502860) (lf 6908388878345236) (lf 32274502860) (lf 32274502860))) (node (node (lf 54600328) (lf 51216448) (lf 54600328) (lf 54600328)) (node (lf 32932981427) (lf 33340059726) (lf 32932981427) (lf 32932981427)) (node (lf 43603) (lf 17623379935336) (lf 43603) (lf 43603)) (node (lf 30729779) (lf 8597928093448228) (lf 30729779) (lf 30729779))) (node (node (lf 25677346447) (lf 17488084270200) (lf 25677346447) (lf 25677346447)) (node (lf 65889963) (lf 8458840408369192) (lf 65889963) (lf 65889963)) (node (lf 113355) (lf 9020136803563528) (lf 113355) (lf 113355)) (node (lf 128635) (lf 9023439901874218) (lf 128635) (lf 128635)))) (node (node (node (lf 3412485) (lf 204071) (lf 8601235755161704) (lf 3412485)) (node (lf 31182900360) (lf 34131213336) (lf 31182900360) (lf 31182900360)) (node (lf 8036632260609156) (lf 28362950668) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6489413298765219912) (lf 17620136927244) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 20193805) (lf 214393) (lf 20193805) (lf 20193805)) (node (lf 21009) (lf 27694505006) (lf 21009) (lf 21009)) (node (lf 14919441991) (lf 16247770634278) (lf 14919441991) (lf 14919441991)) (node (lf 34288819943) (lf 8389843368857620) (lf 34288819943) (lf 34288819943))) (node (node (lf 28628560517) (lf 13426109218846) (lf 28628560517) (lf 28628560517)) (node (lf 15986880051) (lf 8948396622106654) (lf 15986880051) (lf 15986880051)) (node (lf 8600134121530564) (lf 14311925749768) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484557013) (lf 8601364067310628) (lf 33484557013) (lf 33484557013))) (node (node (lf 26147) (lf 25807585296) (lf 26147) (lf 26147)) (node (lf 17062723127) (lf 8953896327770158) (lf 17062723127) (lf 17062723127)) (node (lf 32815701) (lf 19878914060) (lf 32815701) (lf 32815701)) (node (lf 130687) (lf 8317004749506610) (lf 130687) (lf 130687)))) (node (node (node (lf 10231303) (lf 205119) (lf 10231303) (lf 10231303)) (node (lf 31269) (lf 7260370577680408) (lf 31269) (lf 31269)) (node (lf 14112033289) (lf 14521858541582) (lf 14112033289) (lf 14112033289)) (node (lf 33483510473) (lf 6626363338413070) (lf 33483510473) (lf 33483510473))) (node (node (lf 27824824975) (lf 219519) (lf 27824824975) (lf 27824824975)) (node (lf 24609384083) (lf 25817546806) (lf 24609384083) (lf 24609384083)) (node (lf 8389164252630158) (lf 16247773780018) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8953355324464302) (lf 6626366291203108) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 41758355) (lf 26219706420) (lf 41758355) (lf 41758355)) (node (lf 8739122729) (lf 17063669198878) (lf 8739122729) (lf 8739122729)) (node (lf 126675) (lf 5992768952880136) (lf 126675) (lf 126675)) (node (lf 65400551) (lf 9023439365003302) (lf 65400551) (lf 65400551))) (node (node (lf 5298136284355380230) (lf 6766963657297936) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 34276212383) (lf 8953897401511990) (lf 34276212383) (lf 34276212383)) (node (lf 117411) (lf 16239836547084) (lf 117411) (lf 117411)) (node (lf 33881725) (lf 16792815695928) (lf 33881725) (lf 33881725)))) (node (node (node (lf 4758337232222555140) (lf 211285) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 29122087) (lf 17062863892504) (lf 29122087) (lf 29122087)) (node (lf 8177095005538440) (lf 16247765915668) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772939) (lf 11289873106964) (lf 62772939) (lf 62772939))) (node (node (lf 4464137) (lf 13770107686936) (lf 4464137) (lf 4464137)) (node (lf 15717393957) (lf 34141699136) (lf 15717393957) (lf 15717393957)) (node (lf 28105874121) (lf 16383604743228) (lf 28105874121) (lf 28105874121)) (node (lf 6633810031209926736) (lf 8597240898675748) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 14863981684872) (lf 17069324955720) (lf 14863981684872) (lf 14863981684872)) (node (lf 5624718865320142872) (lf 7190828614189096) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 31765065) (lf 7330599735944200) (lf 31765065) (lf 31765065)) (node (lf 6777925770117427256) (lf 8386822664648746) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 8104935923207842) (lf 8949356815739920) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17070649) (lf 17068232601664) (lf 17070649) (lf 17070649)) (node (lf 27576869) (lf 16378081334284) (lf 27576869) (lf 27576869)) (node (lf 34560930497) (lf 17624968783928) (lf 34560930497) (lf 34560930497))))) (node (node (node (node (lf 99973) (lf 197903) (lf 8599306777960516) (lf 99973)) (node (lf 14103628297) (lf 22588444696) (lf 14103628297) (lf 14103628297)) (node (lf 5840188786643076100) (lf 14522662278152) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61197991) (lf 16243057784844) (lf 61197991) (lf 61197991))) (node (node (lf 7048439726935172) (lf 202089) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16380782791822) (lf 26887622696) (lf 16380782791822) (lf 16380782791822)) (node (lf 31863445189) (lf 17620549042212) (lf 31863445189) (lf 31863445189)) (node (lf 17075330667) (lf 8597238751192084) (lf 17075330667) (lf 17075330667))) (node (node (lf 40708755) (lf 53577292) (lf 40708755) (lf 40708755)) (node (lf 25414683285) (lf 33341632596) (lf 25414683285) (lf 25414683285)) (node (lf 108179) (lf 16799283079276) (lf 108179) (lf 108179)) (node (lf 8813030826419378) (lf 7331840444631076) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 15281266961550) (lf 6132545443344400) (lf 15281266961550) (lf 15281266961550)) (node (lf 17205419922586) (lf 16515255558184) (lf 17205419922586) (lf 17205419922586)) (node (lf 114331) (lf 8388192490790920) (lf 114331) (lf 114331)) (node (lf 130811) (lf 12943168139314) (lf 130811) (lf 130811)))) (node (node (node (lf 9705989) (lf 203057) (lf 9023998516062316) (lf 9705989)) (node (lf 61691531) (lf 6415121007530008) (lf 61691531) (lf 61691531)) (node (lf 54366919) (lf 29975139340) (lf 54366919) (lf 54366919)) (node (lf 6489413298764681256) (lf 16386939738124) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 10615537167) (lf 201607) (lf 10615537167) (lf 10615537167)) (node (lf 57873) (lf 45676590) (lf 57873) (lf 57873)) (node (lf 11759150178276366) (lf 28364533802) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 34288819887) (lf 5992772710976548) (lf 34288819887) (lf 34288819887))) (node (node (lf 14588969297028) (lf 26213939230) (lf 14588969297028) (lf 14588969297028)) (node (lf 5588619561984085014) (lf 12390744746014) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8600133718083732) (lf 7328125834763272) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17075377129684) (lf 12941557526566) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 91811) (lf 28491950096) (lf 91811) (lf 91811)) (node (lf 17062194719) (lf 8738255413472308) (lf 17062194719) (lf 17062194719)) (node (lf 114383) (lf 16237689055244) (lf 114383) (lf 114383)) (node (lf 13449243308645438) (lf 8319478650687538) (lf 13449243308645438) (lf 13449243308645438)))) (node (node (node (lf 52236935) (lf 198981) (lf 52236935) (lf 52236935)) (node (lf 55869) (lf 8738251655375896) (lf 55869) (lf 55869)) (node (lf 5912387943877872648) (lf 14525348215822) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 8742248285587656) (lf 17611278544910) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 23529856647) (lf 13421542128656) (lf 23529856647) (lf 23529856647)) (node (lf 48064147) (lf 28501911606) (lf 48064147) (lf 48064147)) (node (lf 21274189) (lf 28369779768) (lf 21274189) (lf 21274189)) (node (lf 15195757161) (lf 8315216164049956) (lf 15195757161) (lf 15195757161))) (node (node (lf 48049799) (lf 14594749278262) (lf 48049799) (lf 48049799)) (node (lf 16255315497) (lf 6767379195386920) (lf 16255315497) (lf 16255315497)) (node (lf 126663) (lf 7329775102217224) (lf 126663) (lf 126663)) (node (lf 66973415) (lf 8175029235770410) (lf 66973415) (lf 66973415))) (node (node (lf 5299825684776764422) (lf 8948394743058448) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 50159263) (lf 8739493974675520) (lf 50159263) (lf 50159263)) (node (lf 118435) (lf 12941557517324) (lf 118435) (lf 118435)) (node (lf 33881713) (lf 16793084132408) (lf 33881713) (lf 33881713)))) (node (node (node (lf 22720877191) (lf 210263) (lf 22720877191) (lf 22720877191)) (node (lf 6319525391) (lf 23395327006) (lf 6319525391) (lf 6319525391)) (node (lf 20748875) (lf 15347303339044) (lf 20748875) (lf 20748875)) (node (lf 8812479994762410) (lf 8596276678510612) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10876099081) (lf 51199006) (lf 10876099081) (lf 10876099081)) (node (lf 15719494197) (lf 32264740936) (lf 15719494197) (lf 15719494197)) (node (lf 28105872017) (lf 17622165946428) (lf 28105872017) (lf 28105872017)) (node (lf 34557255401) (lf 13491047002148) (lf 34557255401) (lf 34557255401))) (node (node (lf 29031213192) (lf 16520106008652) (lf 29031213192) (lf 29031213192)) (node (lf 50166427) (lf 13216720650280) (lf 50166427) (lf 50166427)) (node (lf 56994457) (lf 12937530994696) (lf 56994457) (lf 56994457)) (node (lf 33485089513) (lf 8598066337709098) (lf 33485089513) (lf 33485089513))) (node (node (lf 86569) (lf 13213499424784) (lf 86569) (lf 86569)) (node (lf 33337) (lf 8458294947518536) (lf 33337) (lf 33337)) (node (lf 61196997) (lf 12943168136204) (lf 61196997) (lf 61196997)) (node (lf 34560667840) (lf 8176268602279996) (lf 34560667840) (lf 34560667840))))) (node (node (node (node (lf 99975) (lf 198933) (lf 8319482677219408) (lf 99975)) (node (lf 14107824649) (lf 25809682456) (lf 14107824649) (lf 14107824649)) (node (lf 27567426181) (lf 15349711927304) (lf 27567426181) (lf 27567426181)) (node (lf 64868007) (lf 14319173532684) (lf 64868007) (lf 64868007))) (node (node (lf 3938827) (lf 205711) (lf 3938827) (lf 3938827)) (node (lf 57903) (lf 33330098216) (lf 57903) (lf 57903)) (node (lf 31867640517) (lf 28363485222) (lf 31867640517) (lf 31867640517)) (node (lf 15195741743) (lf 16237689073684) (lf 15195741743) (lf 15195741743))) (node (node (lf 11415071237) (lf 62998128) (lf 11415071237) (lf 11415071237)) (node (lf 12943601780884) (lf 62978160) (lf 12943601780884) (lf 12943601780884)) (node (lf 6128138514200037396) (lf 17624990548084) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 16808995413) (lf 8599302482993188) (lf 16808995413) (lf 16808995413))) (node (node (lf 33311) (lf 8736188997316624) (lf 33311) (lf 33311)) (node (lf 17070645) (lf 6767929756511278) (lf 17070645) (lf 17070645)) (node (lf 128715) (lf 11426502024204) (lf 128715) (lf 128715)) (node (lf 17346914877) (lf 16241715605554) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 51712645) (lf 205107) (lf 51712645) (lf 51712645)) (node (lf 22029) (lf 11565305712664) (lf 22029) (lf 22029)) (node (lf 54365831) (lf 28369254412) (lf 54365831) (lf 54365831)) (node (lf 33481412297) (lf 17624968783884) (lf 33481412297) (lf 33481412297))) (node (node (lf 4866635143709728262) (lf 215421) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 10703754298413072) (lf 26890768436) (lf 10703754298413072) (lf 10703754298413072)) (node (lf 28105870991) (lf 14527771484202) (lf 28105870991) (lf 28105870991)) (node (lf 32139746991) (lf 7329778860313636) (lf 32139746991) (lf 32139746991))) (node (node (lf 14592728181380) (lf 12530316241966) (lf 14592728181380) (lf 14592728181380)) (node (lf 16930540709014) (lf 8457464676646942) (lf 16930540709014) (lf 16930540709014)) (node (lf 60999) (lf 5851894024521736) (lf 60999) (lf 60999)) (node (lf 16868812368052) (lf 16789862903846) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 30783394469) (lf 34129116176) (lf 30783394469) (lf 30783394469)) (node (lf 50691759) (lf 8742241143152692) (lf 50691759) (lf 50691759)) (node (lf 24206459842640) (lf 11704333781004) (lf 24206459842640) (lf 24206459842640)) (node (lf 9024756340350174) (lf 8390122273298482) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 43855495) (lf 206149) (lf 43855495) (lf 43855495)) (node (lf 28604941) (lf 8950045084254232) (lf 28604941) (lf 28604941)) (node (lf 31327621829) (lf 14521860114452) (lf 31327621829) (lf 31327621829)) (node (lf 8742248285573288) (lf 8316450161850382) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 7258857692533894) (lf 17068640497680) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8202250803) (lf 34139077686) (lf 8202250803) (lf 8202250803)) (node (lf 29663823) (lf 31733897272) (lf 29663823) (lf 29663823)) (node (lf 33874543) (lf 12254093272100) (lf 33874543) (lf 33874543))) (node (node (lf 6564361) (lf 13769707917376) (lf 6564361) (lf 6564361)) (node (lf 16257413685) (lf 6767791512250408) (lf 16257413685) (lf 16257413685)) (node (lf 111193) (lf 11700579357704) (lf 111193) (lf 111193)) (node (lf 127609) (lf 12942094397482) (lf 127609) (lf 127609))) (node (node (lf 24606232199) (lf 8737700825816080) (lf 24606232199) (lf 24606232199)) (node (lf 34275683999) (lf 14044575602752) (lf 34275683999) (lf 34275683999)) (node (lf 124611) (lf 12254897001484) (lf 124611) (lf 124611)) (node (lf 17346916929) (lf 16245742149688) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 27022135943) (lf 218459) (lf 27022135943) (lf 27022135943)) (node (lf 23533014671) (lf 26885001246) (lf 23533014671) (lf 23533014671)) (node (lf 61710027) (lf 29973573668) (lf 61710027) (lf 61710027)) (node (lf 29678157) (lf 6626364143719444) (lf 29678157) (lf 29678157))) (node (node (lf 8713) (lf 51207214) (lf 8713) (lf 8713)) (node (lf 8201194005) (lf 27702369356) (lf 8201194005) (lf 8201194005)) (node (lf 32401365649) (lf 16246166313022) (lf 32401365649) (lf 32401365649)) (node (lf 34557254353) (lf 16377276035108) (lf 34557254353) (lf 34557254353))) (node (node (lf 79507) (lf 16521179750484) (lf 79507) (lf 79507)) (node (lf 65895091) (lf 8458015774642216) (lf 65895091) (lf 65895091)) (node (lf 17071611154584) (lf 16785836371976) (lf 17071611154584) (lf 17071611154584)) (node (lf 33484559065) (lf 9020691122784298) (lf 33484559065) (lf 33484559065))) (node (node (lf 14103629349) (lf 13763255242768) (lf 14103629349) (lf 14103629349)) (node (lf 50691260) (lf 8742244364378188) (lf 50691260) (lf 50691260)) (node (lf 62245541) (lf 16241715602444) (lf 62245541) (lf 62245541)) (node (lf 199555) (lf 8317830725410876) (lf 199555) (lf 199555)))))) (node (node (node (node (node (lf 5639) (lf 200969) (lf 9023167439884348) (lf 5639)) (node (lf 14107824679) (lf 8742236311314448) (lf 14107824679) (lf 14107824679)) (node (lf 67207868) (lf 17483234342996) (lf 67207868) (lf 67207868)) (node (lf 118375) (lf 31165804556) (lf 118375) (lf 118375))) (node (node (lf 22722978441) (lf 217441) (lf 22722978441) (lf 22722978441)) (node (lf 25681546895) (lf 33327476766) (lf 25681546895) (lf 25681546895)) (node (lf 14651005509) (lf 14527769911332) (lf 14651005509) (lf 14651005509)) (node (lf 16524545476812) (lf 9018901463585812) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 27955371144) (lf 50364451) (lf 27955371144) (lf 27955371144)) (node (lf 5552520258781464596) (lf 34144844876) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 16520780028048) (lf 16383609986128) (lf 16520780028048) (lf 16520780028048)) (node (lf 17624595026128) (lf 8175715625236516) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 16530967) (lf 17074693664880) (lf 16530967) (lf 16530967)) (node (lf 50157211) (lf 7473265665678376) (lf 50157211) (lf 50157211)) (node (lf 12182188888462362) (lf 8316449356544008) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 17144231350488) (lf 8600952555753514) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 99987) (lf 197927) (lf 9023445002147920) (lf 99987)) (node (lf 22726396040) (lf 32252157976) (lf 22726396040) (lf 22726396040)) (node (lf 30791797381) (lf 28357172236) (lf 30791797381) (lf 30791797381)) (node (lf 16270021161) (lf 15970863194124) (lf 16270021161) (lf 16270021161))) (node (node (lf 44906123) (lf 203659) (lf 44906123) (lf 44906123)) (node (lf 29655599) (lf 25815449646) (lf 29655599) (lf 29655599)) (node (lf 16247378252996) (lf 15971282112550) (lf 16247378252996) (lf 16247378252996)) (node (lf 34288819947) (lf 8317000722974740) (lf 34288819947) (lf 34288819947))) (node (node (lf 28628560531) (lf 99964) (lf 28628560531) (lf 28628560531)) (node (lf 93751) (lf 6133646834028574) (lf 93751) (lf 93751)) (node (lf 29718055573) (lf 12250333583368) (lf 29718055573) (lf 29718055573)) (node (lf 33484564181) (lf 8390120394250276) (lf 33484564181) (lf 33484564181))) (node (node (lf 19799807111184) (lf 23391656976) (lf 19799807111184) (lf 19799807111184)) (node (lf 50428596) (lf 16516060864558) (lf 50428596) (lf 50428596)) (node (lf 47701) (lf 11289867855884) (lf 47701) (lf 47701)) (node (lf 6849983639570135100) (lf 8316592432643122) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 69127) (lf 220471) (lf 69127) (lf 69127)) (node (lf 16012813) (lf 6767789364766744) (lf 16012813) (lf 16012813)) (node (lf 14114132551) (lf 32804497420) (lf 14114132551) (lf 14114132551)) (node (lf 33481411273) (lf 8314800894396430) (lf 33481411273) (lf 33481411273))) (node (node (lf 23526186631) (lf 213375) (lf 23526186631) (lf 23526186631)) (node (lf 10774258872239122) (lf 33333243956) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 8389164252632262) (lf 14525089216562) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8953355324476622) (lf 9018628733160484) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 41759383) (lf 16518892544046) (lf 41759383) (lf 41759383)) (node (lf 7664855593) (lf 8950870523287582) (lf 7664855593) (lf 7664855593)) (node (lf 126681) (lf 8174062599686152) (lf 126681) (lf 126681)) (node (lf 33353271) (lf 8319477040074790) (lf 33353271) (lf 33353271))) (node (node (lf 15692243223684) (lf 8736601314180112) (lf 15692243223684) (lf 15692243223684)) (node (lf 34276212407) (lf 17478939375668) (lf 34276212407) (lf 34276212407)) (node (lf 120549) (lf 13491046991884) (lf 120549) (lf 120549)) (node (lf 131713) (lf 13494268229688) (lf 131713) (lf 131713)))) (node (node (node (lf 9804456457) (lf 210255) (lf 9804456457) (lf 9804456457)) (node (lf 29122091) (lf 14588962711576) (lf 29122091) (lf 29122091)) (node (lf 31327621769) (lf 15350788818964) (lf 31327621769) (lf 31327621769)) (node (lf 62248651) (lf 5851895635134484) (lf 62248651) (lf 62248651))) (node (node (lf 74257) (lf 13423691717656) (lf 74257) (lf 74257)) (node (lf 8201201173) (lf 32262643776) (lf 8201201173) (lf 8201201173)) (node (lf 21271057) (lf 15971287879740) (lf 21271057) (lf 21271057)) (node (lf 33874537) (lf 8175028430464036) (lf 33874537) (lf 33874537))) (node (node (lf 20574972553) (lf 17480969944128) (lf 20574972553) (lf 20574972553)) (node (lf 16257413657) (lf 8738253802859560) (lf 16257413657) (lf 16257413657)) (node (lf 45641) (lf 8174474916549640) (lf 45641) (lf 45641)) (node (lf 16267915833) (lf 7331291494119466) (lf 16267915833) (lf 16267915833))) (node (node (lf 31050256007) (lf 6767925729979408) (lf 31050256007) (lf 31050256007)) (node (lf 17071673) (lf 8742242753765440) (lf 17071673) (lf 17071673)) (node (lf 28627557) (lf 14316489167884) (lf 28627557) (lf 28627557)) (node (lf 33878593) (lf 16386939738168) (lf 33878593) (lf 33878593))))) (node (node (node (node (lf 71301) (lf 198925) (lf 9023579756747836) (lf 71301)) (node (lf 27546149) (lf 8953892301238288) (lf 27546149) (lf 27546149)) (node (lf 104131) (lf 17488066181240) (lf 104131) (lf 104131)) (node (lf 62771943) (lf 13494268229644) (lf 62771943) (lf 62771943))) (node (node (lf 5921439234722948) (lf 207203) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 16380782793894) (lf 24203257896) (lf 16380782793894) (lf 16380782793894)) (node (lf 5984586550283113484) (lf 16247770109988) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 31871060172) (lf 7330601346556948) (lf 31871060172) (lf 31871060172))) (node (node (lf 75283) (lf 52512328) (lf 75283) (lf 75283)) (node (lf 24340417173) (lf 54065230) (lf 24340417173) (lf 24340417173)) (node (lf 109267) (lf 17623383081064) (lf 109267) (lf 109267)) (node (lf 64875251) (lf 9020140561659940) (lf 64875251) (lf 64875251))) (node (node (lf 15277104901262) (lf 34142485628) (lf 15277104901262) (lf 15277104901262)) (node (lf 13081980261530) (lf 8740315387177000) (lf 13081980261530) (lf 13081980261530)) (node (lf 128733) (lf 7331424369671176) (lf 128733) (lf 128733)) (node (lf 33356411) (lf 8601364872617002) (lf 33356411) (lf 33356411)))) (node (node (node (lf 9703941) (lf 207143) (lf 9023448223373416) (lf 9703941)) (node (lf 31182899336) (lf 6414433812757528) (lf 31182899336) (lf 31182899336)) (node (lf 8036632797480068) (lf 29973563404) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 6489413298765219880) (lf 16248963387404) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 9434636550935556) (lf 215971) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 57897) (lf 28499814446) (lf 57897) (lf 57897)) (node (lf 14919441935) (lf 16795915839526) (lf 14919441935) (lf 14919441935)) (node (lf 32409243343) (lf 8390118246766612) (lf 32409243343) (lf 32409243343))) (node (node (lf 28635902613) (lf 14044987168798) (lf 28635902613) (lf 28635902613)) (node (lf 8470687271) (lf 6345165384997918) (lf 8470687271) (lf 8470687271)) (node (lf 7755433910044820) (lf 16236078438408) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484556981) (lf 9023988852385828) (lf 33484556981) (lf 33484556981))) (node (node (lf 84643) (lf 26881331216) (lf 84643) (lf 84643)) (node (lf 17062723119) (lf 17478134069294) (lf 17062723119) (lf 17062723119)) (node (lf 32815693) (lf 12939141589004) (lf 32815693) (lf 32815693)) (node (lf 17347436095) (lf 8177091893829682) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 37556871) (lf 207167) (lf 37556871) (lf 37556871)) (node (lf 18957) (lf 8738114216421400) (lf 18957) (lf 18957)) (node (lf 14114132489) (lf 14522126978062) (lf 14114132489) (lf 14114132489)) (node (lf 33483510441) (lf 8315213211259918) (lf 33483510441) (lf 33483510441))) (node (node (lf 27829019279) (lf 221567) (lf 27829019279) (lf 27829019279)) (node (lf 47539859) (lf 26891292726) (lf 47539859) (lf 47539859)) (node (lf 8389164117101710) (lf 16795918985266) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8953355323415726) (lf 6696735035905060) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 48049811) (lf 13218609922102) (lf 48049811) (lf 48049811)) (node (lf 8739122713) (lf 8953894180286494) (lf 8739122713) (lf 8739122713)) (node (lf 108183) (lf 11425701448712) (lf 108183) (lf 108183)) (node (lf 65400503) (lf 12254898578474) (lf 65400503) (lf 65400503))) (node (node (lf 5299825684777029154) (lf 7189176125509648) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50163375) (lf 17479207811126) (lf 50163375) (lf 50163375)) (node (lf 120551) (lf 16377276024844) (lf 120551) (lf 120551)) (node (lf 17347443265) (lf 17617452562488) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 4758337233298133510) (lf 212309) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 16539151) (lf 8953893374980120) (lf 16539151) (lf 16539151)) (node (lf 8177644761352328) (lf 14522132745252) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772907) (lf 6625951826855956) (lf 62772907) (lf 62772907))) (node (node (lf 8719) (lf 14044985595928) (lf 8719) (lf 8719)) (node (lf 15717393941) (lf 27432884296) (lf 15717393941) (lf 15717393941)) (node (lf 32401366733) (lf 16795921606716) (lf 32401366733) (lf 32401366733)) (node (lf 32409246441) (lf 9019453366887460) (lf 32409246441) (lf 32409246441))) (node (node (lf 29031214228) (lf 26894727240) (lf 29031214228) (lf 29031214228)) (node (lf 5624718865319612440) (lf 7472303592996904) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 31765017) (lf 8175024672367624) (lf 31765017) (lf 31765017)) (node (lf 6777925770114281528) (lf 8597928898754602) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 8104385361822854) (lf 7190825392963600) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17070649) (lf 8953898743689280) (lf 17070649) (lf 17070649)) (node (lf 30722629) (lf 16790399767564) (lf 30722629) (lf 30722629)) (node (lf 34560926401) (lf 8316593774820412) (lf 34560926401) (lf 34560926401))))) (node (node (node (node (lf 71303) (lf 203023) (lf 8601230923323460) (lf 71303)) (node (lf 14963209) (lf 23393754136) (lf 14963209) (lf 14963209)) (node (lf 5840189336935760900) (lf 15348369744904) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64872167) (lf 16380497262604) (lf 64872167) (lf 64872167))) (node (node (lf 7048439728771718) (lf 207209) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 24105) (lf 27424495656) (lf 24105) (lf 24105)) (node (lf 29717011141) (lf 17622159654948) (lf 29717011141) (lf 29717011141)) (node (lf 17075330663) (lf 9019451219403796) (lf 17075330663) (lf 17075330663))) (node (node (lf 47000211) (lf 54101582) (lf 47000211) (lf 47000211)) (node (lf 32932981413) (lf 55638100) (lf 32932981413) (lf 32932981413)) (node (lf 109141) (lf 16799286225004) (lf 109141) (lf 109141)) (node (lf 125557) (lf 8176265381054500) (lf 125557) (lf 125557))) (node (node (lf 7824008685366414) (lf 6343651677450256) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17205148865690) (lf 17065011376168) (lf 17205148865690) (lf 17205148865690)) (node (lf 108235) (lf 8599298724896776) (lf 108235) (lf 108235)) (node (lf 128755) (lf 13080607617074) (lf 128755) (lf 128755)))) (node (node (node (lf 18094597) (lf 207153) (lf 9023998784497774) (lf 18094597)) (node (lf 16103756350602) (lf 6766964731039768) (lf 16103756350602) (lf 16103756350602)) (node (lf 60658375) (lf 28366627852) (lf 60658375) (lf 60658375)) (node (lf 33483510503) (lf 16799258171404) (lf 33483510503) (lf 33483510503))) (node (node (lf 4865508142411944966) (lf 211325) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 17060369) (lf 34136980526) (lf 17060369) (lf 17060369)) (node (lf 11759150178274318) (lf 14525087119402) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 32409231023) (lf 6274247689784356) (lf 32409231023) (lf 32409231023))) (node (node (lf 14592728181394) (lf 12529536101416) (lf 14592728181394) (lf 14592728181394)) (node (lf 25683650215) (lf 7190140077239326) (lf 25683650215) (lf 25683650215)) (node (lf 45651) (lf 5991532002289672) (lf 45651) (lf 45651)) (node (lf 17075377129652) (lf 14315952304166) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 84517) (lf 32250060816) (lf 84517) (lf 84517)) (node (lf 17062190623) (lf 12531136490548) (lf 17062190623) (lf 17062190623)) (node (lf 130783) (lf 16787446966284) (lf 130783) (lf 130783)) (node (lf 13449243307596862) (lf 8389847395389490) (lf 13449243307596862) (lf 13449243307596862)))) (node (node (node (lf 39657095) (lf 200005) (lf 39657095) (lf 39657095)) (node (lf 55821) (lf 12527378394136) (lf 55821) (lf 55821)) (node (lf 31325523653) (lf 15352397864974) (lf 31325523653) (lf 31325523653)) (node (lf 8742248285587624) (lf 6909075267811342) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 27824823943) (lf 13422884311056) (lf 27824823943) (lf 27824823943)) (node (lf 63794867) (lf 32260022326) (lf 63794867) (lf 63794867)) (node (lf 15187877453) (lf 31193878584) (lf 15187877453) (lf 15187877453)) (node (lf 29679213) (lf 8385584908751908) (lf 29679213) (lf 29679213))) (node (node (lf 6414433838244998) (lf 17066900647990) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16255315481) (lf 7259960408300584) (lf 16255315481) (lf 16255315481)) (node (lf 102039) (lf 8174200038640648) (lf 102039) (lf 102039)) (node (lf 66973367) (lf 8315766725174314) (lf 66973367) (lf 66973367))) (node (node (lf 24607806119) (lf 6415532250651664) (lf 24607806119) (lf 24607806119)) (node (lf 66944687) (lf 13769697693760) (lf 66944687) (lf 66944687)) (node (lf 124651) (lf 15965226028044) (lf 124651) (lf 124651)) (node (lf 33881665) (lf 15969252575288) (lf 33881665) (lf 33881665)))) (node (node (node (lf 27015844487) (lf 213335) (lf 27015844487) (lf 27015844487)) (node (lf 8468057615) (lf 24200636446) (lf 8468057615) (lf 8468057615)) (node (lf 54368971) (lf 14523743364132) (lf 54368971) (lf 54368971)) (node (lf 121453) (lf 9018489146722324) (lf 121453) (lf 121453))) (node (node (lf 8717) (lf 44123688) (lf 8717) (lf 8717)) (node (lf 7664323093) (lf 33338486856) (lf 7664323093) (lf 7664323093)) (node (lf 32401366673) (lf 14526166108222) (lf 32401366673) (lf 32401366673)) (node (lf 34557255377) (lf 14315683868708) (lf 34557255377) (lf 34557255377))) (node (node (lf 41760403) (lf 17069861826636) (lf 41760403) (lf 41760403)) (node (lf 65896125) (lf 8950047231737896) (lf 65896125) (lf 65896125)) (node (lf 65385161) (lf 14311925772296) (lf 65385161) (lf 65385161)) (node (lf 34559356649) (lf 7331841249937450) (lf 34559356649) (lf 34559356649))) (node (node (lf 10767909) (lf 8950044010512400) (lf 10767909) (lf 10767909)) (node (lf 33849913) (lf 8458432386473032) (lf 33849913) (lf 33849913)) (node (lf 61196965) (lf 13492926047244) (lf 61196965) (lf 61196965)) (node (lf 34560663744) (lf 8317006091683900) (lf 34560663744) (lf 34560663744))))) (node (node (node (node (lf 75403) (lf 202005) (lf 8389851421921360) (lf 75403)) (node (lf 22726658697) (lf 26883428376) (lf 22726658697) (lf 22726658697)) (node (lf 30791799493) (lf 14527762571272) (lf 30791799493) (lf 30791799493)) (node (lf 60657319) (lf 16243326221324) (lf 60657319) (lf 60657319))) (node (node (lf 11279883) (lf 209263) (lf 11279883) (lf 11279883)) (node (lf 17063465) (lf 44103720) (lf 17063465) (lf 17063465)) (node (lf 8318658068976836) (lf 29974097958) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17074804303) (lf 16787446984724) (lf 17074804303) (lf 17074804303))) (node (node (lf 11422413333) (lf 63014512) (lf 11422413333) (lf 11422413333)) (node (lf 16792832795812) (lf 34154282096) (lf 16792832795812) (lf 16792832795812)) (node (lf 6128983214411523092) (lf 17624993693812) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16808995381) (lf 9021514951204900) (lf 16808995381) (lf 16808995381))) (node (node (lf 17052177) (lf 10464720334864) (lf 17052177) (lf 17052177)) (node (lf 16794286645) (lf 8738254608165934) (lf 16794286645) (lf 16794286645)) (node (lf 104091) (lf 12938336279564) (lf 104091) (lf 104091)) (node (lf 17346910781) (lf 16791473516594) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 43330181) (lf 214325) (lf 43330181) (lf 43330181)) (node (lf 55851) (lf 6345164579691544) (lf 55851) (lf 55851)) (node (lf 60657287) (lf 29979867148) (lf 60657287) (lf 60657287)) (node (lf 33481412265) (lf 8313701382760462) (lf 33481412265) (lf 33481412265))) (node (node (lf 21378702987) (lf 219517) (lf 21378702987) (lf 21378702987)) (node (lf 91699) (lf 27427641396) (lf 91699) (lf 91699)) (node (lf 32132931215) (lf 15971283161130) (lf 32132931215) (lf 32132931215)) (node (lf 34288291535) (lf 8174203796737060) (lf 34288291535) (lf 34288291535))) (node (node (lf 77335) (lf 13424771230766) (lf 77335) (lf 77335)) (node (lf 16929599868054) (lf 8738939655454750) (lf 16929599868054) (lf 16929599868054)) (node (lf 12041175985327126) (lf 6274106492733448) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 17075373451444) (lf 17614499770406) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 12392097727620) (lf 5921851526102032) (lf 12392097727620) (lf 12392097727620)) (node (lf 50691743) (lf 16516866170932) (lf 50691743) (lf 50691743)) (node (lf 52837) (lf 12254091692044) (lf 52837) (lf 52837)) (node (lf 9024756340341950) (lf 8601228507404338) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 52252295) (lf 209221) (lf 52252295) (lf 52252295)) (node (lf 89647) (lf 8458288505067544) (lf 89647) (lf 89647)) (node (lf 28104297097) (lf 14522128550932) (lf 28104297097) (lf 28104297097)) (node (lf 8742248285049000) (lf 8386818906552334) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 7259957204161670) (lf 26210269200) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 7664330277) (lf 26893914176) (lf 7664330277) (lf 7664330277)) (node (lf 21273161) (lf 32804497464) (lf 21273161) (lf 21273161)) (node (lf 29679185) (lf 6626916047021092) (lf 29679185) (lf 29679185))) (node (node (lf 14955029) (lf 14182024780864) (lf 14955029) (lf 14955029)) (node (lf 7664325145) (lf 8738116363905064) (lf 7664325145) (lf 7664325145)) (node (lf 45653) (lf 6626362533106696) (lf 45653) (lf 45653)) (node (lf 17345866345) (lf 16240641863722) (lf 17345866345) (lf 17345866345))) (node (node (lf 31052354215) (lf 11976548834320) (lf 31052354215) (lf 31052354215)) (node (lf 34275679903) (lf 8950875086690368) (lf 34275679903) (lf 34275679903)) (node (lf 124579) (lf 22831715340) (lf 124579) (lf 124579)) (node (lf 33880689) (lf 16795500060728) (lf 33880689) (lf 33880689)))) (node (node (node (lf 20573393541) (lf 207763) (lf 20573393541) (lf 20573393541)) (node (lf 32123999911) (lf 27421874206) (lf 32123999911) (lf 32123999911)) (node (lf 54367883) (lf 14525085546532) (lf 54367883) (lf 54367883)) (node (lf 32823909) (lf 6907839122527252) (lf 32823909) (lf 32823909))) (node (node (lf 21242377) (lf 47269428) (lf 21242377) (lf 21242377)) (node (lf 15719492133) (lf 28507678796) (lf 15719492133) (lf 15719492133)) (node (lf 32401363601) (lf 16795922131006) (lf 32401363601) (lf 32401363601)) (node (lf 34557252305) (lf 16789594468388) (lf 34557252305) (lf 34557252305))) (node (node (lf 79499) (lf 17070935568468) (lf 79499) (lf 79499)) (node (lf 49632923) (lf 8950596987555880) (lf 49632923) (lf 49632923)) (node (lf 47691) (lf 17610473238536) (lf 47691) (lf 47691)) (node (lf 34559349465) (lf 8177090820087850) (lf 34559349465) (lf 34559349465))) (node (node (lf 14963239) (lf 8458287431325712) (lf 14963239) (lf 14963239)) (node (lf 34410429628) (lf 17482160601164) (lf 34410429628) (lf 34410429628)) (node (lf 64342725) (lf 16791473513484) (lf 64342725) (lf 64342725)) (node (lf 203659) (lf 8388199470112828) (lf 203659) (lf 203659)))))) (node (node (node (node (node (lf 9735) (lf 201993) (lf 8390123615475772) (lf 9735)) (node (lf 14103629321) (lf 16512034332688) (lf 14103629321) (lf 14103629321)) (node (lf 35395) (lf 17074675052656) (lf 35395) (lf 35395)) (node (lf 29151847) (lf 31703724044) (lf 29151847) (lf 29151847))) (node (node (lf 27017945737) (lf 218465) (lf 27017945737) (lf 27017945737)) (node (lf 32128196263) (lf 41482270) (lf 32128196263) (lf 32128196263)) (node (lf 10891856397) (lf 15971281588260) (lf 10891856397) (lf 10891856397)) (node (lf 32274502884) (lf 12251945788436) (lf 32274502884) (lf 32274502884))) (node (node (lf 54600334) (lf 50415168) (lf 54600334) (lf 54600334)) (node (lf 25414690469) (lf 28508203086) (lf 25414690469) (lf 25414690469)) (node (lf 16520780026000) (lf 16248990390376) (lf 16520780026000) (lf 16520780026000)) (node (lf 17624594501840) (lf 8316453114640420) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 16530959) (lf 32263436400) (lf 16530959) (lf 16530959)) (node (lf 65896107) (lf 8458428091505704) (lf 65896107) (lf 65896107)) (node (lf 114397) (lf 8386818101245960) (lf 114397) (lf 114397)) (node (lf 17625670865112) (lf 8390121199556650) (lf 17625670865112) (lf 17625670865112)))) (node (node (node (lf 6836920372497540) (lf 200999) (lf 9023582441102416) (lf 6836920372497540)) (node (lf 31182900388) (lf 33325903896) (lf 31182900388) (lf 31182900388)) (node (lf 7473132551373956) (lf 28358748172) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 15194165801) (lf 16245742149644) (lf 15194165801) (lf 15194165801))) (node (node (lf 53302923) (lf 211321) (lf 53302923) (lf 53302923)) (node (lf 29646353) (lf 26889195566) (lf 29646353) (lf 29646353)) (node (lf 16247379040964) (lf 15972892725286) (lf 16247379040964) (lf 16247379040964)) (node (lf 32409245391) (lf 8599300335509524) (lf 32409245391) (lf 32409245391))) (node (node (lf 28635900563) (lf 66668158) (lf 28635900563) (lf 28635900563)) (node (lf 8470687283) (lf 6415121812836382) (lf 8470687283) (lf 8470687283)) (node (lf 32941386389) (lf 18268297224) (lf 32941386389) (lf 32941386389)) (node (lf 33484564149) (lf 8601226628356132) (lf 33484564149) (lf 33484564149))) (node (node (lf 20003) (lf 24196966416) (lf 20003) (lf 20003)) (node (lf 97855) (lf 8953346571952174) (lf 97855) (lf 97855)) (node (lf 47693) (lf 11702186289164) (lf 47693) (lf 47693)) (node (lf 6849983639568037948) (lf 7331842323679282) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 3936775) (lf 198969) (lf 3936775) (lf 3936775)) (node (lf 28604971) (lf 7049264343574552) (lf 28604971) (lf 28604971)) (node (lf 14114132549) (lf 34415116300) (lf 14114132549) (lf 14114132549)) (node (lf 33481411241) (lf 6626088460504078) (lf 33481411241) (lf 33481411241))) (node (node (lf 27821153927) (lf 215423) (lf 27821153927) (lf 27821153927)) (node (lf 10774259140674578) (lf 47249460) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 7825252091006094) (lf 14525357653042) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8953355324476590) (lf 6274522567693348) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 40185479) (lf 14594748753972) (lf 40185479) (lf 40185479)) (node (lf 7664855577) (lf 8740314044999710) (lf 7664855577) (lf 7664855577)) (node (lf 111255) (lf 8314800089090056) (lf 111255) (lf 111255)) (node (lf 65400563) (lf 8390120662685734) (lf 65400563) (lf 65400563))) (node (node (lf 85543) (lf 8947707548285968) (lf 85543) (lf 85543)) (node (lf 25954180767) (lf 8738942876680246) (lf 25954180767) (lf 25954180767)) (node (lf 124645) (lf 14315683858444) (lf 124645) (lf 124645)) (node (lf 17347443321) (lf 15968178829368) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 9808654857) (lf 216399) (lf 9808654857) (lf 9808654857)) (node (lf 16539175) (lf 16513108074520) (lf 16539175) (lf 16539175)) (node (lf 8177645701663940) (lf 15972888006676) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248619) (lf 5992633124538388) (lf 62248619) (lf 62248619))) (node (node (lf 2285640201) (lf 13424765463576) (lf 2285640201) (lf 2285640201)) (node (lf 15719492147) (lf 33336389696) (lf 15719492147) (lf 15719492147)) (node (lf 29663761) (lf 16246165788732) (lf 29663761) (lf 29663761)) (node (lf 29676113) (lf 8315765919867940) (lf 29676113) (lf 29676113))) (node (node (lf 29165431433) (lf 14045667956808) (lf 29165431433) (lf 29165431433)) (node (lf 5622748059043647512) (lf 8949360036965416) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 62041) (lf 8315212405953544) (lf 62041) (lf 62041)) (node (lf 6777925770117435480) (lf 8175716430542890) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 31052353159) (lf 7190138198191120) (lf 31052353159) (lf 31052353159)) (node (lf 33343) (lf 16518476783680) (lf 33343) (lf 33343)) (node (lf 30724709) (lf 15965762901004) (lf 30724709) (lf 30724709)) (node (lf 33874497) (lf 16799258171448) (lf 33874497) (lf 33874497))))) (node (node (node (node (lf 75397) (lf 199949) (lf 8601230118017086) (lf 75397)) (node (lf 7661177353) (lf 17474107537424) (lf 7661177353) (lf 7661177353)) (node (lf 100933) (lf 15344343197704) (lf 100933) (lf 100933)) (node (lf 64869095) (lf 14318905096204) (lf 64869095) (lf 64869095))) (node (node (lf 7047339141565572) (lf 199017) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16378768215182) (lf 24471694376) (lf 16378768215182) (lf 16378768215182)) (node (lf 28105348805) (lf 16383598451748) (lf 28105348805) (lf 28105348805)) (node (lf 32274499788) (lf 8175026282980372) (lf 32274499788) (lf 32274499788))) (node (node (lf 13380115) (lf 52528712) (lf 13380115) (lf 13380115)) (node (lf 32930883237) (lf 34145369166) (lf 32930883237) (lf 32930883237)) (node (lf 108227) (lf 16386966215788) (lf 108227) (lf 108227)) (node (lf 65923827) (lf 8316590553594916) (lf 65923827) (lf 65923827))) (node (node (lf 15281266963606) (lf 20438855696) (lf 15281266963606) (lf 15281266963606)) (node (lf 17205419926698) (lf 8951421621282856) (lf 17205419926698) (lf 17205419926698)) (node (lf 113307) (lf 7331836686534664) (lf 113307) (lf 113307)) (node (lf 66975475) (lf 9023577340828714) (lf 66975475) (lf 66975475)))) (node (node (node (lf 18092549) (lf 208167) (lf 9023997979191400) (lf 18092549)) (node (lf 45962891) (lf 6766277536267288) (lf 45962891) (lf 45962891)) (node (lf 101959) (lf 28363475980) (lf 101959) (lf 101959)) (node (lf 6489131342348980264) (lf 16798721298444) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 73231) (lf 219513) (lf 73231) (lf 73231)) (node (lf 33297) (lf 32257925166) (lf 33297) (lf 33297)) (node (lf 11759150178276422) (lf 17620549566502) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 32409243311) (lf 8601224480872468) (lf 32409243311) (lf 32409243311))) (node (node (lf 28635900549) (lf 17068644167710) (lf 28635900549) (lf 28635900549)) (node (lf 8470160935) (lf 7471477617092638) (lf 8470160935) (lf 8470160935)) (node (lf 8600134121530516) (lf 16785836349448) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33484548789) (lf 6626366559638566) (lf 33484548789) (lf 33484548789))) (node (node (lf 85667) (lf 27418204176) (lf 85667) (lf 85667)) (node (lf 8470158879) (lf 6767930561817652) (lf 8470158879) (lf 8470158879)) (node (lf 58043085) (lf 13488899500044) (lf 58043085) (lf 58043085)) (node (lf 13449243308649582) (lf 8317829383233586) (lf 13449243308649582) (lf 13449243308649582)))) (node (node (node (lf 39654023) (lf 209815) (lf 39654023) (lf 39654023)) (node (lf 55845) (lf 12389939439640) (lf 55845) (lf 55845)) (node (lf 5912387943877872708) (lf 28357193742) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32407655081) (lf 8175025477673998) (lf 32407655081) (lf 32407655081))) (node (node (lf 23529856651) (lf 42803216) (lf 23529856651) (lf 23529856651)) (node (lf 63793843) (lf 27428165686) (lf 63793843) (lf 63793843)) (node (lf 107089) (lf 28369254456) (lf 107089) (lf 107089)) (node (lf 8953285932850350) (lf 7330053738222628) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 41758343) (lf 13770115551286) (lf 41758343) (lf 41758343)) (node (lf 16257413687) (lf 17475986585630) (lf 16257413687) (lf 16257413687)) (node (lf 126687) (lf 6626087655197704) (lf 126687) (lf 126687)) (node (lf 66973427) (lf 6908391831135274) (lf 66973427) (lf 66973427))) (node (node (lf 5299825134215644166) (lf 8737288508952592) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 50163359) (lf 7191381591232576) (lf 50163359) (lf 50163359)) (node (lf 124647) (lf 16789594458124) (lf 124647) (lf 124647)) (node (lf 33881721) (lf 16243326221368) (lf 33881721) (lf 33881721)))) (node (node (node (lf 4758337233298133508) (lf 214357) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 29130287) (lf 17475181279256) (lf 29130287) (lf 29130287)) (node (lf 8177645701663880) (lf 15346766466084) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65918635) (lf 7329639273875476) (lf 65918635) (lf 65918635))) (node (node (lf 21242383) (lf 16518886776856) (lf 21242383) (lf 21242383)) (node (lf 8202250789) (lf 27701320776) (lf 8202250789) (lf 8202250789)) (node (lf 28105874065) (lf 16797532219452) (lf 28105874065) (lf 28105874065)) (node (lf 34557255405) (lf 12941289091108) (lf 34557255405) (lf 34557255405))) (node (node (lf 14863981684872) (lf 17481641819208) (lf 14863981684872) (lf 14863981684872)) (node (lf 50166451) (lf 8457466018824232) (lf 50166451) (lf 50166451)) (node (lf 56994505) (lf 8315762161771528) (lf 56994505) (lf 56994505)) (node (lf 6777925769845846072) (lf 9020141366966314) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 8104935117636742) (lf 8457462797598736) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 33341) (lf 17480549988416) (lf 33341) (lf 33341)) (node (lf 62247653) (lf 17615036634124) (lf 62247653) (lf 62247653)) (node (lf 34559353537) (lf 9020281221839932) (lf 34559353537) (lf 34559353537))))) (node (node (node (node (lf 75399) (lf 204047) (lf 9023443391535172) (lf 75399)) (node (lf 27554345) (lf 24199063576) (lf 27554345) (lf 27554345)) (node (lf 28642218693) (lf 28355620872) (lf 28642218693) (lf 28642218693)) (node (lf 62770887) (lf 16792815695884) (lf 62770887) (lf 62770887))) (node (node (lf 7048439728771716) (lf 209257) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 33327) (lf 28498241576) (lf 33327) (lf 33327)) (node (lf 31864494789) (lf 14522670142502) (lf 31864494789) (lf 31864494789)) (node (lf 17075330639) (lf 12939141607444) (lf 17075330639) (lf 17075330639))) (node (node (lf 7400970914441363) (lf 55658068) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32932981397) (lf 34146942036) (lf 32932981397) (lf 32932981397)) (node (lf 15725791765) (lf 17623916806252) (lf 15725791765) (lf 15725791765)) (node (lf 16808995443) (lf 8598477849266212) (lf 16808995443) (lf 16808995443))) (node (node (lf 15897) (lf 6414020422152208) (lf 15897) (lf 15897)) (node (lf 17205417301146) (lf 8953895522463784) (lf 17205417301146) (lf 17205417301146)) (node (lf 128723) (lf 8601222870259720) (lf 128723) (lf 128723)) (node (lf 128747) (lf 14317562916914) (lf 128747) (lf 128747)))) (node (node (node (lf 39129733) (lf 197939) (lf 39129733) (lf 39129733)) (node (lf 22053) (lf 7470652178059288) (lf 22053) (lf 22053)) (node (lf 52792967) (lf 55341068) (lf 52792967) (lf 52792967)) (node (lf 32407670473) (lf 17623895037964) (lf 32407670473) (lf 32407670473))) (node (node (lf 4866635141830415366) (lf 212349) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 29655593) (lf 24474840116) (lf 29655593) (lf 29655593)) (node (lf 28105873039) (lf 15349720840234) (lf 28105873039) (lf 28105873039)) (node (lf 34288293583) (lf 11429459545124) (lf 34288293583) (lf 34288293583))) (node (node (lf 7471476828873860) (lf 13770111881256) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 13081309170838) (lf 7050089782607902) (lf 13081309170838) (lf 13081309170838)) (node (lf 45639) (lf 7328538151626760) (lf 45639) (lf 45639)) (node (lf 17075377121460) (lf 15965226037286) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 13914661) (lf 33323806736) (lf 13914661) (lf 13914661)) (node (lf 11193036840655902) (lf 8738942608244788) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 114335) (lf 17612083832844) (lf 114335) (lf 114335)) (node (lf 34560925375) (lf 8600953629495346) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 43851399) (lf 202053) (lf 43851399) (lf 43851399)) (node (lf 16009741) (lf 8738938850148376) (lf 16009741) (lf 16009741)) (node (lf 31327621831) (lf 16246153730062) (lf 31327621831) (lf 31327621831)) (node (lf 8460291869348008) (lf 7331287736023054) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 27829026447) (lf 13426105548816) (lf 27829026447) (lf 27829026447)) (node (lf 8527149196461202) (lf 33333768246) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 10892384785) (lf 31197024312) (lf 10892384785) (lf 10892384785)) (node (lf 15195755089) (lf 8596691142857764) (lf 15195755089) (lf 15195755089))) (node (node (lf 78361) (lf 24470419510) (lf 78361) (lf 78361)) (node (lf 8739121705) (lf 8456229068233768) (lf 8739121705) (lf 8739121705)) (node (lf 126615) (lf 9018624975064072) (lf 126615) (lf 126615)) (node (lf 64868023) (lf 8597241703982122) (lf 64868023) (lf 64868023))) (node (node (lf 23532490375) (lf 6767375974161424) (lf 23532490375) (lf 23532490375)) (node (lf 66944671) (lf 8950600208781376) (lf 66944671) (lf 66944671)) (node (lf 120515) (lf 16240104983564) (lf 120515) (lf 120515)) (node (lf 17346916977) (lf 16244131530808) (lf 17346916977) (lf 17346916977)))) (node (node (node (lf 22722974343) (lf 214359) (lf 22722974343) (lf 22722974343)) (node (lf 14910508559) (lf 24469072926) (lf 14910508559) (lf 14910508559)) (node (lf 61709003) (lf 15348377084964) (lf 61709003) (lf 61709003)) (node (lf 16806894157) (lf 6274520420209684) (lf 16806894157) (lf 16806894157))) (node (node (lf 21242381) (lf 51204136) (lf 21242381) (lf 21242381)) (node (lf 15718443557) (lf 52492360) (lf 15718443557) (lf 15718443557)) (node (lf 32401365705) (lf 15352410447934) (lf 32401365705) (lf 32401365705)) (node (lf 34557254377) (lf 15964957601828) (lf 34557254377) (lf 34557254377))) (node (node (lf 41760395) (lf 27431598156) (lf 41760395) (lf 41760395)) (node (lf 49637035) (lf 7191378370007080) (lf 49637035) (lf 49637035)) (node (lf 56988313) (lf 15961199505416) (lf 56988313) (lf 56988313)) (node (lf 34559355625) (lf 8176266186360874) (lf 34559355625) (lf 34559355625))) (node (node (lf 7661178405) (lf 7191375148781584) (lf 7661178405) (lf 7661178405)) (node (lf 66113) (lf 17481623730248) (lf 66113) (lf 66113)) (node (lf 64346853) (lf 14317562913804) (lf 64346853) (lf 64346853)) (node (lf 17695061958848) (lf 9020693538703420) (lf 17695061958848) (lf 17695061958848))))) (node (node (node (node (lf 83595) (lf 205077) (lf 8600957656027216) (lf 83595)) (node (lf 31317118629) (lf 27420301336) (lf 31317118629) (lf 31317118629)) (node (lf 28641168005) (lf 15352396292104) (lf 28641168005) (lf 28641168005)) (node (lf 8671741968485542) (lf 14319978842124) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 40705675) (lf 216433) (lf 40705675) (lf 40705675)) (node (lf 12341777) (lf 34135407656) (lf 12341777) (lf 12341777)) (node (lf 15146256012484) (lf 14525086070822) (lf 15146256012484) (lf 15146256012484)) (node (lf 17074789935) (lf 17612083851284) (lf 17074789935) (lf 17074789935))) (node (node (lf 4974933052512019460) (lf 65095288) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 16792832795796) (lf 65075320) (lf 16792832795796) (lf 16792832795796)) (node (lf 32941388501) (lf 9776422983688) (lf 32941388501) (lf 32941388501)) (node (lf 16271059509) (lf 8319476771639332) (lf 16271059509) (lf 16271059509))) (node (node (lf 12817) (lf 8947295231422480) (lf 12817) (lf 12817)) (node (lf 32801341) (lf 8457466824130606) (lf 32801341) (lf 32801341)) (node (lf 128667) (lf 14312731057164) (lf 128667) (lf 128667)) (node (lf 16807942717) (lf 17616110383154) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 51718789) (lf 220469) (lf 51718789) (lf 51718789)) (node (lf 16012837) (lf 8456226920750104) (lf 16012837) (lf 16012837)) (node (lf 8106588688450694) (lf 28371355660) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31333388969) (lf 5992632319232014) (lf 31333388969) (lf 31333388969))) (node (node (lf 23526186635) (lf 221565) (lf 23526186635) (lf 23526186635)) (node (lf 10770135703634962) (lf 27696077876) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 32132404935) (lf 16246161070122) (lf 32132404935) (lf 32132404935)) (node (lf 34288291503) (lf 8314941286140964) (lf 34288291503) (lf 34288291503))) (node (node (lf 14430743) (lf 13217536180270) (lf 14430743) (lf 14430743)) (node (lf 16930540702870) (lf 8950595645378590) (lf 16930540702870) (lf 16930540702870)) (node (lf 111315) (lf 6625950216243208) (lf 111315) (lf 111315)) (node (lf 126583) (lf 8175715893671974) (lf 126583) (lf 126583))) (node (node (lf 15692244011682) (lf 6414432739015696) (lf 15692244011682) (lf 15692244011682)) (node (lf 66945727) (lf 8953347377258548) (lf 66945727) (lf 66945727)) (node (lf 58983) (lf 22026405900) (lf 58983) (lf 58983)) (node (lf 9024756338244798) (lf 9023440975616050) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 6977933276680327) (lf 214345) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 12342823) (lf 8739763483875352) (lf 12342823) (lf 12342823)) (node (lf 31329718981) (lf 14522665423892) (lf 31329718981) (lf 31329718981)) (node (lf 29153899) (lf 9020137608869902) (lf 29153899) (lf 29153899))) (node (node (lf 7259959083474570) (lf 42807320) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 7664330261) (lf 27430787136) (lf 7664330261) (lf 7664330261)) (node (lf 29663821) (lf 34418262072) (lf 29663821) (lf 29663821)) (node (lf 29678185) (lf 6697284791723044) (lf 29678185) (lf 29678185))) (node (node (lf 7656974857) (lf 16518897262656) (lf 7656974857) (lf 7656974857)) (node (lf 16255314473) (lf 6767928951204904) (lf 16255314473) (lf 16255314473)) (node (lf 23374409) (lf 6696731277808648) (lf 23374409) (lf 23374409)) (node (lf 17345866297) (lf 16790399774762) (lf 17345866297) (lf 17345866297))) (node (node (lf 31048683143) (lf 8948807059921936) (lf 31048683143) (lf 31048683143)) (node (lf 98881) (lf 8739906291539008) (lf 98881) (lf 98881)) (node (lf 100003) (lf 12942094390284) (lf 100003) (lf 100003)) (node (lf 17346912833) (lf 16248963387448) (lf 17346912833) (lf 17346912833)))) (node (node (node (lf 22720877189) (lf 211297) (lf 22720877189) (lf 22720877189)) (node (lf 25681548943) (lf 27690310686) (lf 25681548943) (lf 25681548943)) (node (lf 61707915) (lf 15349719267364) (lf 61707915) (lf 61707915)) (node (lf 32823885) (lf 8174476527162388) (lf 32823885) (lf 32823885))) (node (node (lf 41489) (lf 51210292) (lf 41489) (lf 41489)) (node (lf 15719492117) (lf 32265789516) (lf 15719492117) (lf 15719492117)) (node (lf 16520780028104) (lf 17620555857982) (lf 16520780028104) (lf 16520780028104)) (node (lf 17624595028200) (lf 17614231334948) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 81439) (lf 28505339988) (lf 81439) (lf 81439)) (node (lf 65895083) (lf 7262021992618024) (lf 65895083) (lf 65895083)) (node (lf 63069) (lf 6909074462504968) (lf 63069) (lf 63069)) (node (lf 9024343486091480) (lf 8317828309491754) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 10767881) (lf 8739762410133520) (lf 10767881) (lf 10767881)) (node (lf 34410429628) (lf 16521161138260) (lf 34410429628) (lf 34410429628)) (node (lf 64342693) (lf 17616110380044) (lf 64342693) (lf 64342693)) (node (lf 205711) (lf 9021518172430396) (lf 205711) (lf 205711)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 206089) (lf 8601229849581628) (lf 4650039322884967428)) (node (lf 14963237) (lf 8953342545420304) (lf 14963237) (lf 14963237)) (node (lf 101059) (lf 8953905186140272) (lf 101059) (lf 101059)) (node (lf 27577895) (lf 32779563020) (lf 27577895) (lf 27577895))) (node (node (lf 27022140041) (lf 220075) (lf 27022140041) (lf 27022140041)) (node (lf 32123997839) (lf 34132786206) (lf 32123997839) (lf 32123997839)) (node (lf 14649952781) (lf 15972892200996) (lf 14649952781) (lf 14649952781)) (node (lf 16524545476812) (lf 6626913899537428) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 27955371144) (lf 50366016) (lf 27955371144) (lf 27955371144)) (node (lf 25414690453) (lf 32266313806) (lf 25414690453) (lf 25414690453)) (node (lf 16520779501712) (lf 16798746208360) (lf 16520779501712) (lf 16520779501712)) (node (lf 124531) (lf 8386821859342372) (lf 124531) (lf 124531))) (node (node (lf 21381328527) (lf 33337178232) (lf 21381328527) (lf 21381328527)) (node (lf 47011483) (lf 8951009304419368) (lf 47011483) (lf 47011483)) (node (lf 113363) (lf 8597924335351816) (lf 113363) (lf 113363)) (node (lf 17625670340824) (lf 8601227433662506) (lf 17625670340824) (lf 17625670340824)))) (node (node (node (lf 68101) (lf 202023) (lf 8390129521055848) (lf 68101)) (node (lf 15965644998792) (lf 39909400) (lf 15965644998792) (lf 15965644998792)) (node (lf 8036082504795268) (lf 29969360908) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16267907625) (lf 16795500060684) (lf 16267907625) (lf 16267907625))) (node (node (lf 13904191757451) (lf 213369) (lf 13904191757451) (lf 13904191757451)) (node (lf 33321) (lf 27426068526) (lf 33321) (lf 33321)) (node (lf 106063) (lf 16246160021542) (lf 106063) (lf 106063)) (node (lf 32409245359) (lf 8319474624155668) (lf 32409245359) (lf 32409245359))) (node (node (lf 24333593221) (lf 66684542) (lf 24333593221) (lf 24333593221)) (node (lf 7664854567) (lf 7259546749259806) (lf 7664854567) (lf 7664854567)) (node (lf 32939281045) (lf 12937530972168) (lf 32939281045) (lf 32939281045)) (node (lf 32947153589) (lf 9023439096567844) (lf 32947153589) (lf 32947153589))) (node (node (lf 22051) (lf 24465402896) (lf 22051) (lf 22051)) (node (lf 8740695599) (lf 17065816682542) (lf 8740695599) (lf 8740695599)) (node (lf 64093) (lf 12251944200204) (lf 64093) (lf 64093)) (node (lf 6849983638762731580) (lf 8176267260102706) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 10228231) (lf 205113) (lf 10228231) (lf 10228231)) (node (lf 28595725) (lf 7190001832978456) (lf 28595725) (lf 28595725)) (node (lf 10890807817) (lf 34418262028) (lf 10890807817) (lf 10890807817)) (node (lf 31332864681) (lf 8314938333350926) (lf 31332864681) (lf 31332864681))) (node (node (lf 23529857679) (lf 217471) (lf 23529857679) (lf 23529857679)) (node (lf 48065203) (lf 34138553396) (lf 48065203) (lf 48065203)) (node (lf 8389164252632206) (lf 16246163167282) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8460704723606702) (lf 11704337454116) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 48050839) (lf 17068649934900) (lf 48050839) (lf 48050839)) (node (lf 16255315509) (lf 14589768017950) (lf 16255315509) (lf 16255315509)) (node (lf 108231) (lf 9018487536109576) (lf 108231) (lf 108231)) (node (lf 66974455) (lf 8601226896791590) (lf 66974455) (lf 66974455))) (node (node (lf 7394316839) (lf 6133644954980368) (lf 7394316839) (lf 7394316839)) (node (lf 34276212399) (lf 17066890424374) (lf 34276212399) (lf 34276212399)) (node (lf 117443) (lf 15964957591564) (lf 117443) (lf 117443)) (node (lf 17347443313) (lf 16243057784888) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 4757210232804084740) (lf 201041) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 12340751) (lf 8953343619162136) (lf 12340751) (lf 12340751)) (node (lf 7614145052117128) (lf 16246155302932) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65920747) (lf 6274108103346196) (lf 65920747) (lf 65920747))) (node (node (lf 4464141) (lf 13426107645976) (lf 4464141) (lf 4464141)) (node (lf 7126927893) (lf 50395200) (lf 7126927893) (lf 7126927893)) (node (lf 6056784125626454032) (lf 16247776401468) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 33874513) (lf 8386134664569892) (lf 33874513) (lf 33874513))) (node (node (lf 20574709896) (lf 14183106911304) (lf 20574709896) (lf 20574709896)) (node (lf 5624718865320142888) (lf 7050091124785192) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 45593) (lf 6908387267732488) (lf 45593) (lf 45593)) (node (lf 6777925770117435448) (lf 8316453919946794) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 6415535501558918) (lf 8738250581634064) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 33849919) (lf 8953348987871296) (lf 33849919) (lf 33849919)) (node (lf 27576901) (lf 16240641856524) (lf 27576901) (lf 27576901)) (node (lf 34560930545) (lf 17623895038008) (lf 34560930545) (lf 34560930545))))) (node (node (node (node (lf 83589) (lf 203021) (lf 8601367556971582) (lf 83589)) (node (lf 14107824677) (lf 21246262296) (lf 14107824677) (lf 14107824677)) (node (lf 11428729413) (lf 14521856968712) (lf 11428729413) (lf 11428729413)) (node (lf 61198023) (lf 15968178829324) (lf 61198023) (lf 61198023))) (node (node (lf 7048438653193348) (lf 201065) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 16380782793870) (lf 25813876776) (lf 16380782793870) (lf 16380782793870)) (node (lf 31864494795) (lf 16795915315236) (lf 31864494795) (lf 31864494795)) (node (lf 122479) (lf 8315763772384276) (lf 122479) (lf 122479))) (node (node (lf 39660179) (lf 53560908) (lf 39660179) (lf 39660179)) (node (lf 32930883221) (lf 32267886676) (lf 32930883221) (lf 32930883221)) (node (lf 124627) (lf 16386969361516) (lf 124627) (lf 124627)) (node (lf 64349875) (lf 8598065532402724) (lf 64349875) (lf 64349875))) (node (node (lf 15281266963598) (lf 5569595485728784) (lf 15281266963598) (lf 15281266963598)) (node (lf 17205419926682) (lf 8742239532539944) (lf 17205419926682) (lf 17205419926682)) (node (lf 128735) (lf 8317823746088968) (lf 128735) (lf 128735)) (node (lf 66975467) (lf 9023989657692202) (lf 66975467) (lf 66975467)))) (node (node (node (lf 5511685) (lf 198961) (lf 9023586199198828) (lf 5511685)) (node (lf 61693611) (lf 10878110940184) (lf 61693611) (lf 61693611)) (node (lf 20746823) (lf 28364526604) (lf 20746823) (lf 20746823)) (node (lf 6489413298765205544) (lf 17623358165004) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 10615529999) (lf 199555) (lf 10615529999) (lf 10615529999)) (node (lf 57921) (lf 33331671086) (lf 57921) (lf 57921)) (node (lf 11757088458443790) (lf 14523744937002) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 34288819919) (lf 9023436949084180) (lf 34288819919) (lf 34288819919))) (node (node (lf 12389946041476) (lf 21918971934) (lf 12389946041476) (lf 12389946041476)) (node (lf 5588619561984091158) (lf 8738115021727774) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 8599858840176788) (lf 6624438387743752) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32943483573) (lf 8315766188303398) (lf 32943483573) (lf 32943483573))) (node (node (lf 87715) (lf 27686640656) (lf 87715) (lf 87715)) (node (lf 17062194735) (lf 7190143030029364) (lf 17062194735) (lf 17062194735)) (node (lf 58042572) (lf 15962810099724) (lf 58042572) (lf 58042572)) (node (lf 13449243308649534) (lf 8599304362041394) (lf 13449243308649534) (lf 13449243308649534)))) (node (node (node (lf 43848327) (lf 222127) (lf 43848327) (lf 43848327)) (node (lf 31245) (lf 6767926803721240) (lf 31245) (lf 31245)) (node (lf 5911824443228325896) (lf 14525079779342) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33481396905) (lf 8315762967077902) (lf 33481396905) (lf 33481396905))) (node (node (lf 27824823947) (lf 51191824) (lf 27824823947) (lf 27824823947)) (node (lf 32662447763) (lf 27696602166) (lf 32662447763) (lf 32662447763)) (node (lf 10892384841) (lf 29979867192) (lf 10892384841) (lf 10892384841)) (node (lf 123505) (lf 8174478674646052) (lf 123505) (lf 123505))) (node (node (lf 48053911) (lf 14044993460278) (lf 48053911) (lf 48053911)) (node (lf 7664849433) (lf 6415535471877160) (lf 7664849433) (lf 7664849433)) (node (lf 114327) (lf 6696456399899656) (lf 114327) (lf 114327)) (node (lf 64874167) (lf 7330604299346986) (lf 64874167) (lf 64874167))) (node (node (lf 5299825683971458054) (lf 11564231970832) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 66944695) (lf 7472856570040384) (lf 66944695) (lf 66944695)) (node (lf 118467) (lf 17614231324684) (lf 118467) (lf 118467)) (node (lf 17347441217) (lf 16380765699128) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 20573393543) (lf 218453) (lf 20573393543) (lf 20573393543)) (node (lf 29122063) (lf 22590017566) (lf 29122063) (lf 29122063)) (node (lf 8177645701662856) (lf 14522669618212) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61707947) (lf 8314801699702804) (lf 61707947) (lf 61707947))) (node (node (lf 4463113) (lf 42810398) (lf 4463113) (lf 4463113)) (node (lf 8202250773) (lf 28506630216) (lf 8202250773) (lf 8202250773)) (node (lf 32401366729) (lf 17620555333692) (lf 32401366729) (lf 32401366729)) (node (lf 32409246417) (lf 13078728568868) (lf 32409246417) (lf 32409246417))) (node (node (lf 29031214216) (lf 14183643782220) (lf 29031214216) (lf 29031214216)) (node (lf 50166443) (lf 8738940997632040) (lf 50166443) (lf 50166443)) (node (lf 65385173) (lf 8386130906473480) (lf 65385173) (lf 65385173)) (node (lf 34559356661) (lf 8316591358901290) (lf 34559356661) (lf 34559356661))) (node (node (lf 8104935922943110) (lf 8738937776406544) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 33849917) (lf 7262026287585352) (lf 33849917) (lf 33849917)) (node (lf 64344805) (lf 23905461260) (lf 64344805) (lf 64344805)) (node (lf 34560667888) (lf 7331843665856572) (lf 34560667888) (lf 34560667888))))) (node (node (node (node (lf 83591) (lf 206095) (lf 9023993147353156) (lf 83591)) (node (lf 27546121) (lf 24467500056) (lf 27546121) (lf 27546121)) (node (lf 30789702341) (lf 14525078206472) (lf 30789702341) (lf 30789702341)) (node (lf 62770855) (lf 17617452562444) (lf 62770855) (lf 62770855))) (node (node (lf 71179) (lf 197999) (lf 71179) (lf 71179)) (node (lf 24081) (lf 32256352296) (lf 24081) (lf 24081)) (node (lf 31867642573) (lf 14523743888422) (lf 31867642573) (lf 31867642573)) (node (lf 17075330607) (lf 14313536385044) (lf 17075330607) (lf 17075330607))) (node (node (lf 76309) (lf 55674452) (lf 76309) (lf 76309)) (node (lf 32930876053) (lf 33348972656) (lf 32930876053) (lf 32930876053)) (node (lf 6128983214411523140) (lf 17623919951980) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16808995429) (lf 8177090014781476) (lf 16808995429) (lf 16808995429))) (node (node (lf 15889) (lf 6765864145661968) (lf 15889) (lf 15889)) (node (lf 96829) (lf 17477328762920) (lf 96829) (lf 96829)) (node (lf 108187) (lf 9023435338471432) (lf 108187) (lf 108187)) (node (lf 17346914925) (lf 15966836650034) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 43324037) (lf 199987) (lf 43324037) (lf 43324037)) (node (lf 31275) (lf 8737289582694424) (lf 31275) (lf 31275)) (node (lf 60661447) (lf 58486796) (lf 60661447) (lf 60661447)) (node (lf 32407670441) (lf 17624163474444) (lf 32407670441) (lf 32407670441))) (node (node (lf 4866635143709728266) (lf 213919) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 29655569) (lf 25817022516) (lf 29655569) (lf 29655569)) (node (lf 32132931271) (lf 14526160865322) (lf 32132931271) (lf 32132931271)) (node (lf 34288293551) (lf 6626091413294116) (lf 34288293551) (lf 34288293551))) (node (node (lf 14592727393412) (lf 12530341407790) (lf 14592727393412) (lf 14592727393412)) (node (lf 16930540709030) (lf 7472302250819614) (lf 16930540709030) (lf 16930540709030)) (node (lf 61017) (lf 8313700577454088) (lf 61017) (lf 61017)) (node (lf 8742593090398388) (lf 16240104992806) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 24337795717) (lf 37812240) (lf 24337795717) (lf 24337795717)) (node (lf 50691767) (lf 14042964990004) (lf 50691767) (lf 50691767)) (node (lf 66129) (lf 11429454825484) (lf 66129) (lf 66129)) (node (lf 34291441343) (lf 9023166097707058) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 52240007) (lf 204101) (lf 52240007) (lf 52240007)) (node (lf 28592653) (lf 13214573166616) (lf 28592653) (lf 28592653)) (node (lf 31325523593) (lf 17620543275022) (lf 31325523593) (lf 31325523593)) (node (lf 8741766846058664) (lf 8175712672446478) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 6132957785691270) (lf 14044983498768) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 92725) (lf 47773750) (lf 92725) (lf 92725)) (node (lf 21274185) (lf 31730751544) (lf 21274185) (lf 21274185)) (node (lf 29679209) (lf 9018903611069476) (lf 29679209) (lf 29679209))) (node (node (lf 6565397) (lf 17479217511478) (lf 6565397) (lf 6565397)) (node (lf 8739121689) (lf 8948810281147432) (lf 8739121689) (lf 8739121689)) (node (lf 8670640303869078) (lf 6274518809596936) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 8953906156129462) (lf 9019454172193834) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 31050257063) (lf 7189588442373136) (lf 31050257063) (lf 31050257063)) (node (lf 34275684015) (lf 8458293873776704) (lf 34275684015) (lf 34275684015)) (node (lf 120483) (lf 16377544461324) (lf 120483) (lf 120483)) (node (lf 33880697) (lf 15970863194168) (lf 33880697) (lf 33880697)))) (node (node (node (lf 27017941639) (lf 218455) (lf 27017941639) (lf 27017941639)) (node (lf 25681548967) (lf 25811255326) (lf 25681548967) (lf 25681548967)) (node (lf 53843595) (lf 28362960932) (lf 53843595) (lf 53843595)) (node (lf 32825965) (lf 11702189970452) (lf 32825965) (lf 32825965))) (node (node (lf 21242381) (lf 45696558) (lf 21242381) (lf 21242381)) (node (lf 15718443541) (lf 34143796296) (lf 15718443541) (lf 15718443541)) (node (lf 28105347729) (lf 15971288404030) (lf 28105347729) (lf 28105347729)) (node (lf 32408720081) (lf 16239836557348) (lf 32408720081) (lf 32408720081))) (node (node (lf 81563) (lf 17482178690124) (lf 81563) (lf 81563)) (node (lf 49637019) (lf 7472853348814888) (lf 49637019) (lf 49637019)) (node (lf 65385113) (lf 16236078460936) (lf 65385113) (lf 65385113)) (node (lf 34559355609) (lf 8317003675764778) (lf 34559355609) (lf 34559355609))) (node (node (lf 5513169417) (lf 8458012553416720) (lf 5513169417) (lf 5513169417)) (node (lf 34544647869) (lf 8458432923343948) (lf 34544647869) (lf 34544647869)) (node (lf 62245573) (lf 15966836646924) (lf 62245573) (lf 62245573)) (node (lf 34559090880) (lf 8177093236006972) (lf 34559090880) (lf 34559090880))))) (node (node (node (node (lf 99979) (lf 214297) (lf 8390126299830352) (lf 99979)) (node (lf 31317118601) (lf 27688737816) (lf 31317118601) (lf 31317118601)) (node (lf 30791801541) (lf 15971274248200) (lf 30791801541) (lf 30791801541)) (node (lf 119401) (lf 16244131530764) (lf 119401) (lf 119401))) (node (node (lf 44899979) (lf 218023) (lf 44899979) (lf 44899979)) (node (lf 29646377) (lf 24204830766) (lf 29646377) (lf 29646377)) (node (lf 16245767640260) (lf 14525354507302) (lf 16245767640260) (lf 16245767640260)) (node (lf 6597710796861000750) (lf 8316450967156756) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 9716666117399556) (lf 65111672) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 16791892478100) (lf 34156379256) (lf 16791892478100) (lf 16791892478100)) (node (lf 32940337861) (lf 10188741416968) (lf 32940337861) (lf 32940337861)) (node (lf 16807930421) (lf 8600951750447140) (lf 16807930421) (lf 16807930421))) (node (node (lf 33305) (lf 21244165136) (lf 33305) (lf 33305)) (node (lf 32799285) (lf 13217525956654) (lf 32799285) (lf 32799285)) (node (lf 8811378329097370) (lf 16236883745804) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 6849983639570143324) (lf 8316454993688626) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 51726981) (lf 210231) (lf 51726981) (lf 51726981)) (node (lf 11291149) (lf 8737701899557912) (lf 11291149) (lf 11291149)) (node (lf 102985) (lf 31193878540) (lf 102985) (lf 102985)) (node (lf 33483510501) (lf 6274107298039822) (lf 33483510501) (lf 33483510501))) (node (node (lf 27821153931) (lf 210303) (lf 27821153931) (lf 27821153931)) (node (lf 10774259140945442) (lf 28501387316) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 32132404879) (lf 16795916888106) (lf 32132404879) (lf 32132404879)) (node (lf 32138698415) (lf 8385310030842916) (lf 32138698415) (lf 32138698415))) (node (node (lf 14433815) (lf 13770113454126) (lf 14433815) (lf 14433815)) (node (lf 8668436843023510) (lf 8458289310373918) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114393) (lf 6907425195051016) (lf 114393) (lf 114393)) (node (lf 33354359) (lf 8316453383075878) (lf 33354359) (lf 33354359))) (node (node (lf 15690632610948) (lf 7047751441333264) (lf 15690632610948) (lf 15690632610948)) (node (lf 25954184879) (lf 17066621988916) (lf 25954184879) (lf 25954184879)) (node (lf 6381115388755739682) (lf 12941289080844) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 9024755801373886) (lf 9023990731434034) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 70153) (lf 216393) (lf 70153) (lf 70153)) (node (lf 16539179) (lf 14039206893592) (lf 16539179) (lf 16539179)) (node (lf 31325522569) (lf 28358766612) (lf 31325522569) (lf 31325522569)) (node (lf 62773995) (lf 8390117441460238) (lf 62773995) (lf 62773995))) (node (node (lf 7259959083474566) (lf 51195928) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 15718443571) (lf 27699223616) (lf 15718443571) (lf 15718443571)) (node (lf 21273105) (lf 14525360274492) (lf 21273105) (lf 21273105)) (node (lf 33874541) (lf 6908391025828900) (lf 33874541) (lf 33874541))) (node (node (lf 14955017) (lf 17068653080640) (lf 14955017) (lf 14955017)) (node (lf 16255314457) (lf 7049403930012712) (lf 16255314457) (lf 16255314457)) (node (lf 31765077) (lf 6907837511914504) (lf 31765077) (lf 31765077)) (node (lf 16271069753) (lf 17615036641322) (lf 16271069753) (lf 16271069753))) (node (node (lf 24607805063) (lf 8738113142679568) (lf 24607805063) (lf 24607805063)) (node (lf 8740698681) (lf 14594331420736) (lf 8740698681) (lf 8740698681)) (node (lf 8530729332999330) (lf 13079533868044) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 33880641) (lf 16386402865208) (lf 33880641) (lf 33880641)))) (node (node (node (lf 27015844485) (lf 213345) (lf 27015844485) (lf 27015844485)) (node (lf 32128196267) (lf 28495620126) (lf 32128196267) (lf 32128196267)) (node (lf 8247326714725514) (lf 14525353983012) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32408721101) (lf 8315214016566292) (lf 32408721101) (lf 32408721101))) (node (node (lf 28089589385) (lf 47793718) (lf 28089589385) (lf 28089589385)) (node (lf 15717386773) (lf 33339535436) (lf 15717386773) (lf 15717386773)) (node (lf 14390073069712) (lf 16246167885892) (lf 14390073069712) (lf 14390073069712)) (node (lf 16593399697616) (lf 6909078220601380) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 8140303) (lf 17483244043348) (lf 8140303) (lf 8140303)) (node (lf 50161323) (lf 8458290652551208) (lf 50161323) (lf 50161323)) (node (lf 63059) (lf 7331286930716680) (lf 63059) (lf 63059)) (node (lf 17625670871272) (lf 9021515756511274) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 27546151) (lf 8739899849088016) (lf 27546151) (lf 27546151)) (node (lf 34410429628) (lf 17070916956244) (lf 34410429628) (lf 34410429628)) (node (lf 60132005) (lf 25248690188) (lf 60132005) (lf 60132005)) (node (lf 206083) (lf 8319479992864828) (lf 206083) (lf 206083)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x888ce9a3a88bbd887d18e432d13e432621b38d8ed1885c28687b62132da87aa81c4a5b0958a59883cc423b5620b1d9a1a9881cac62708b71880ca1e2cf4993279899187fca7222861fb3a58f0187dcbe60de61ef2daa1ed24fca122ad8b7228c899a206893d87cca9a2aaa1ef1dda07187ac1968215083455908140fd15640f61e73a48e8a2ef61e33578985877cf1e3c68bbd876ca1e3c68e21875cb663c887aa3e061d32858b5a29661cf2858a59294c82a29461cb2f68d09442ca16294412b4439109049c1260048129855cc7e85558373058bda60d61c735b8d7a2ef61c33928e562ef61bf163871586ec7921fe61b7163871d86ccd463548bbd86bcaee0b561ab34b8f61869cb6a1e0829e0c661a32bba151867c2ea05d8315421d09e42161632b98c923c250d785890d5866ccca119619785ea19343ea18f460917d862ce960a7a1871638671860ce861d48f5d85fc2ee2daa0721c782920a785a985ece861d88f5d19fc3c219f61773a18752850617345b9169436d0da3d1915645c615b2bba15985bd156436616b1e6829e81c61433c58f968508f5e859d16a858d16e461615f3c88e8e2d98fd21de8f75856c2860b561573a38b663198bbe3c78d463dc61530a382d5853ca163948cce2ef614b442910e45661470a38ea619c61433e5a13f3c58f4584ec28681c61370bd88fa2cf61333a38e5a84bcade3c0612b2d6882a29561270349047411915e4004c3730d8c322ab61233358d89847cf22846cea63dd4f0f0d68c363c3611708f9a821259a51844cbf62938e75843cbda329610b2f68d0d833c23e6a0a0ce6b086ea1249afd83bcc2283b61072fa8d15840cae62ab60fb2bb82d982dcc2e335a0b60f760ef02a83dd83acbf639960e306ba0db0298aad831cc163625b232b98c9e3c15b1f0c2876942cd0f642c5b1b21988d96c5d4e66b9c32a50a5aa33068bbd69ac86a0125a632b68aad60ec07a293826d60dcdd632a4f0f02d83d93bfcefe2a18f0d448d0624519121444ccbe342506b0bd82f2012501b45890193fcd1824524e431e18d89383c4f202a84662e583dd161c2f21c7457b2fc8d0908fe0ea08f9afe1279a510e8cdae315423f40d9a6a08f805e694423f390823e69442e3838857108fd03669a9b1e0f891120d584726b08cca0b89b26189a0ee345a0da11989026b484b61b783520869b160e8823e0739a6214084f26c89aa2304865a831423f40d9a6a189911208f43a30d484b60018132698850213c9b226a88c12196857a0e8423f0868352055823e4058a263fc8e7241a8e0e16150370d5807618883850b8c4726b08356332911260d983a83e83861829ad26b988266c68d1624c89220b8423f08f815640d914640760ff24c89222cf4827202882583ec4726b0911201fa0da6c69ad228a8352384821a161906a3fc903208f5b1f444835682b9b1a202a0ea0df837a01380766949a6a11c84a61279ac26c79afe8368cca1899ad26c99ae6209cd162f58a2a2094e436c784a669448272408e422095143457906942bcb3225050a33bd8ee62ab4857203885540ec0b62ab4ffb3058ca5390c21a384835242890ae3fc8ffa41a903a450858239086a608e60f702a83d583cd15e411504f0d5807e2ff83813fdcff641360ef0d580160e1a0eb6948bf21299b1d444d1126b49ae616b835616e85be69a9b2601d8bfa0e15abb20480ae2608c2a21e511316b83564449a6a01d83862fc9b1e11d84a26ae9ac1839ccc23318b3d838d046457905d0f2cbbe01283ca2ef804a3aaa0df0a88679444e0ce4449ac1836da521279ab9835c3562fe8e1e0e1801a16a60d33ba8e65833c47269460cb00480160f58b9611950733fe9071831c39615ee0ba15e60c3203807e2ff884d82fc80e01f8bfe21460bb412906f458906d002c352101864e00248df2b882dd002c8de002858182dc02611960b32a28679252c94a2c4893d42ad14642a60af0d5807e2ff837d444d1126b95abb1ba9afd444c5de16e9afe1ba9ad1346cff64448b7d344c13e33584650d3cd122e18d1906fc34e02484e20e641bb06e802606f54034ef940238f94116a7c08e30383996a4da9e6a484ca6ae5a9f12e84be6a760ab11484462f98ca1829c14a2cf50bf30b8cbe3664cb744f90bd32cccb62e08cb1820cb6282048bb13da0a5229c8ba2298aad829ccd636360a33368465827cdca3709fb9826cf2a3c98bbd334c2ea01248df303839d234c8de2a088d1333ccd23338b3d825caea0b660932ba82dd318d0fe317d16e4354b773188b76317608f23d8995822c2560b660872d8886223989d22626083218899181fcf223de4d972d98ea63c88f821408721364cd962e58d9181ecaee0b750cf3378b3d0b8c6f61be8b3d0b3c2e22a282cd1c6d0a645890cd1c5c71a2ce871581dc50e0f760730bb83195dacaa22a1811223557632b586a63b454ab52a97625e2868a5da54ab52a94a21a094955d8c6ae1a5976181bcbae2e180760e1606b08985a9) (ReplayFast.packedGroup 6 0x903caee8bba401902cb362506407217a31d900caee8ffcc963c263fb04184558d2cb462ad89b6207a3498fdc18a01263f33258efd068c8522fb8941066c19a0688049427c0aa42763ef313a2a1894cc4e89463eb3f38e8e3c263632228c3e224a3618f9c1060b363e33a38f718d7e35e08b80be0b363df04182dd8f6c5a6388627b2a0a2798cfce868cf63d73228bbd8d7d0ba43da35d8f4cbfe21563cf2aa82dd8f2d0ca44163c70a182dd8f0c86228163bf86390c63c58d2a3d68a7225963bb32f8d0d8edc09e11263b31ec83198ebe26a28d63ab8b58f3d8e9e0b611563a32aa83198e7cb5208d8e3e28d639b2cc89458e5c3b63aa8c398e4cea61ec8f818e3c096046638b1eaa3818e1c02a09763833c88f758dfcaa23c2637b01c89498ddc8ea2ef63532c08f59352c45a1c848f323c8d4a26150ef39f8f1629d90ee4629172456a3518dccf1639f8f59439ca1223688d2216881a4398c5e28b636f00d825d25fccce25f88fd8a7c6a68a7636b21889898d9c8ee24e636308f84558d7ce32310a2518d6cbea342635723a8b3d6a7c10e08442a30a89a9d8d4cf5a3b28f3e3478c3e3398dfd318cc6228b634f0c78aaa2ce8f816bbc2b26bb632f2d18e3a8cb634b28c8c5e43f8b718d1c292012634339fa33f3c58f5d8bac2ee0c55ad38ba88d56a0dad216d9a818cec8e62614e77217896539ace762e28e698cdc8e225763332d18fae38ca32f2dc8c6228d632b0a48229883cfc288360df0eca0dd226c89a3b2632733a8dd18c8c07e2ff8385226ca72226631f23889598c6c58e19a62eb2a88f058b2c8e626262c334b875e3d962bb0e986698a9c91e2cf61e332788d1855cf16882614f3a58f0584ac86223260cb3898f3d82dc06a01c8a55028c0a22ab608b20f910981dc0762975a9f0a58049209c5be209516f391a14d458cae28ba515f2bba2c9455cb4e8ae51532baa2c1451ce8684a51373f3a15544cc9de87849932d88991383c35e383512f0d7a0b544ac40a6a751170d7a0c9443cae282243930d28391427c35a81d458b0d48589160c352160457f0d4857d0e6c34a0e643970d28395208c80a2084a372848a3528bca1228b507b42790792c1d10e2c150ef44390ed402d14640250a745890a529dd15629d50f7455915141dd15641d50c345b90c1426d09a44d50f3426912942dd09a42d504343d904140bd0f640b500f43d900d424d132424508f44c908d43ad15e44b502345790212dfd1162df4b0743c8b0529dd0ea29d50ef43b8a75439d0e629d439f0d2839d834cbde8344a532b68b5a29457633a0976183dcaee8a960ef0d6a0ed835c35a83d60cf186a0d522ecc2e22e60a30d7a0a181fcb6681f608f2d8a08d0e1c3560e143830d58381214c80e2144e232878e2108aca2208a437b0d583790dfc3560df43770d583750f6c35a0f643df0d683dd0f5c35a0f543d30d683d10f3c35a0f34a632858a61295ca162954a5f2858a5d23fc81623f484b2038849213c80e213498b2d8898921ec81221e44670d78465263cb6226349872d88985265cb622654f832d98f813dccb663dc4f7b2d98f796a0c23e6a05ad38339ad116ac36216a606b0d8a0698c5c28e81e43232da83210c5cb6a0c5431b2da83193ddcb663dd4f7f2d98f7d899c79a89961db3a6a1d98c4c2820b443272da83258c3c8662ab630b207889d8c1c9ba33aa045244c8e22446303063a2ff0bb87a20c7cb6a0c762fb8898ed18bdc9ee23362f32d38f1639fa2b9198c27a19862ef2aa82d58bac2d60b7824688c619f2daa19d8b9c81a23362e322b8aad8b7c10a8b6c28682462d743791758b4cbe632a62cf0a382d98b2ce8e3c08f0a392a1558b1c17606080498b0c9f604282d28afcaa623662bb2b28fae3658f458add14e3b2624f095a24d8a5c9ae8a561f70d5a1f58acc22e0b562af276893542ed15642e51833b5914a45fd18245f8f5d8aae14a3b562a73a58f098a8c6a28a7ce823b5629b88c82dd846cb6a1eca11928cca1228c629721788a18a4c35618d62833a38f013ffc6368a08639003c00e43d8ffd89cc79e89c628f2f68bbd8a2c10a8a1c9f6083611f2d9a11d8a0c0760df61e3218a1e189fc8ce89ecaa60b450df44390dd431d182431619b0d7a19984ac75e0e34a532858a5144fca1684a513b44f913989dca8a2aa8f0189cc58e8514d133a98d12875613b1ea8b6684e626f2daa13981ccb6a81c516b0a18b6a0c582de0b58176090a2310e3c38e1984a5b2858a59365ced219bc66e45a4d133c8879e0bba2661c88d96344626b88d8ed1092c25a0928049899cb6a0a782ee0c962632a98aa219c625f2398b3d896cd623fb466f45b914d19ac66a2aa866d895cfd61fe625387f8ec9893c28e892cae20b562472c58b1a1c762432848e3228d611f1e7a11d88fc79e861623b042a09188dcc5e453623303d80de012616b2daa16988bce7e850622b3c5a17941fd18241f4d6f35ba2213fccff241f62278639149438d1824388a75)) (q (ReplayFast.packedGroup 6 0x7044eb02484ea9ad66bf3e497c99aecc162d88b6632f8dd636166b730483999accd9e8ee66af3798d919aacf0a3c08c66870506340290619a9d0f241666a3537832a508669f30ba0d5807c0aa0705f1764399aa10598f17b8caee3c2590f103842a64344db77d84167f044bf12fa01e1319ee112fc4be1369f159a6cae62bb81219a5c13e13c8465919ccbe30b8dde25da465213e0c22138072115669322da0c1742c50211945f342d9011171c5c674285f276c45c717185c273465571e2a5559a3cd3a3d8668b21789ae2575f2b38785a95fbdd1674b9de61739f295f9d7e65f889ae5fb5d179a29d161799dc19a2c5b616e9cd99a1e68617985ba772668777b85ce7cc57df26e89b227097dd5f9c9a226d97e58c1cfb68c14d57355886e26166832d688e62758d0220f89358d0cf8a8d0667f22f8be201c88516b4cae66b4667b2b189ae2dc6677088813a01266732b1a66f2d38b7199ac9b234aa6663d68a6e29c8b728f28959999d18e46490ca04a895a29a8b71998cae203d82520b4665f2b189c209c665b3228f057ecc0722f888be2135faf7ec8dba7eb6657332a6532fc8d0d5add236310921951bd6b61a1868a51b56b7525869e5ad664f1ae868e1af94617dbdf6e54143ef0fb9dea75d84026a143ef0fb83ea1069aa50fbdaea0fb9e69992d5e23119521991d52e3109521990c4160ff842e69c5d9b7669e061259c1d766c49e1249b8d764dd92780847e7065d93121847a6e2448f7b19bc612a9d99120e6421239bba1209b7d123c48e76466437089e0a11f9ecd98fe63e12184aa768663f6f3847a6e4663b00580360986637004802a0986633375a10d98bc06e98acbf20df66276ff8ec270b662313d83d1987cbfa0de661b78084967065d9312b9d91985c4a67b7661311c9bdd983ddaa11d9e49982db9a1299e49981db9e1299e4d940e5023b56603040a5ff03a80497dbc32a5125d8b762847611a9dc97dac03609b5d8b7a9849a7625d237da9d2277485ee7335d2317a85e67485f6b7cd9d0a17f9db17cbdf2e7ce9f7e3af9f6d7cbe5fe7da8eba7cb65ff3b08eb67cd65fb11c846a6dd65f76ec849676265f32fc8379427cc2e42757835df8f925e065ef2d28b7197acb4a26e8b71979cb4a26d8b71978ce2629465df01d8a61976c07601f8a55975cb9e2ea8d8d5dbccee33c976d974cc6e3568e05973cb0225665cb387a5c72fa8e6596ed10a96ea1cd970cb5a29865bf873910a089a5bb01e825d96dcb162c68721889cf8a3c58ed28898f5944fcada44f61bb3f5a1b98b1e5868b1829b96183220c7829a33465b38888f7d96bc17a061804996ac0fa0388049969e1de35bcf7635b8f79906cf3e054a419968c7760bb871d967c2ee0c7659b2a28aa6235659727b88d1964c8720628989963c49a765658b0cb9319950c10e95065870b982920c654d73e494d5960c5ca197657f27d821195ec04a8cac2e68ca65770a4a1ed95cced219b8f4d95bcc5a034a56b4039125959c9f66a761f33c8a1f23dd65630b98b3d957c976281655b23889618d1c29a8d16557063831d954ce8239f95b1953c78a0638321952c1aa0c7654771c8496795654332689f6234653f3a08e7e5e5653794d846a12584926ee653794d9b721279d9194ec46a12684927b3653711c846e6df653311a84966f5652f08782a594ac076949cbfa0e1652301e8855947cf668898ed5946cf66230e1922dc48ab23088aa2ab4c1f3078c1a2ab65172d18a3509cc2722dc65132fc838568dcb468eb5a2f68b8f3a68d62d78b5a13d4f0ce3a4f054c7531832a5a3650f38da2fb3c5a2fa3d7650b04a8b71941ced2940e14a2dc53334cc832a4e151970058465421d08646564ff2af8e322d4a3ad93ec11293dc28e82464f33588f7d45fc76e1d0858e891427345f90f9099c272006826593be3ca25964eb38c8ed1939cae632488c9938cc220f764df27c8205936c5a61638e71935c01604664d31df87f5933c13e0124e0f04f8e0d932c1aa26564871db874292164c733584f611964c33328579921ce96921858e3c1866a18e863601d8be610e837d92fc8162cf64bb2fe8e6192dc77a92ccd6281f64af206893992acfda85864a73578985928c78e3608f7d927cc16877649b2aa8325925c3a6837866a16880498a0cf763dfa2823c28f1e3c6a4933058bde2ef648f8778f71922c13e11964872a28a861dba185920ce7e3b4647f0e9844991ecbea91dccbe2ef64730e984518a0cfd28a04b7f2df90b2208646f3a98d76915646b1638f221c764671438d8d918cf1639f8f3e3b28da23d6645f3278f09916c45e1c864571e1a1de3dd645335d8d6a2ef644f2fb884d067c2ea0678315912c87a2ab623728ba2363b2644709fa22a3a18a7646264432e68e6590fc8ee251643b3868e6590dc28a04764331a38ed190bcf223e0642b2a888d9909c86226164230a382dd907e19e458489b2d6a1d22958e262068899906cb02245641704482cd904c0ea0a2a0f9) (ReplayFast.packedGroup 6 0xec8049a26c77a81f63b78ed8455a25caca2d28e3a31867d30ada7d1a24c86630e688f3f5a11d82cca8682c63b78ed8119a22ce3231862571e1a2554cad37a0ca9329a21c77a8e067f3277a7f1a20cfd61de87f5a1fc7923f763c3235a3c2234687b3c58271a1dcbee94864333a0a431318c9b62078c622dc68732fe8e65a1bc98e2658862283686b2d98f228298721906e1724308b5633ea419a19c9b609c68630d586314fbc9b64fb685f38e8a35a16ca862a2a6d9a15c736a14ce363d1684f34ca559a12c01200581ada11ce3633a8f41a10c7968c6683f3b2a83b19b8f3da0dcc6e320a1dda0cdeb63af9f0da0bc8122868aad992c9b626895d9991e64a313a645a0ac33247863132b882468c468270cc91dd9b9c3329b96823165a819a07ca7a2a582d1983e60e126846a7c35eef12984727bb681b0a08229a05ca7a2a582d58bbca868bb68130a280b9a03db621269b45a02c3620d68675985c47298568071f887da7e568031f887ca1f69f819ffc8da2338be2215625b1e9a192896a42d9fed22a48b80499fdd20247f80493b6cd9e310a649036c2568f940d703580020364ecf3b38a6e3b667f3359a425887cf66887a55999ac28e8f7525f497926201263bf1e8a0718dac196278a3694c7c3320d0931d68bc35a68b609f3e8a6697ebe09e7eb622739fa2258cbcf8e8ef620f2b1a20d5f9caca8cb515f3f3915d5f7d7de5f962c33a1a2c10a4c2920c561f31eaa1f191ac79e91a61573e3a1558a7cad68a767df2d9a7dd990cb4699063d72fda3d58cccf168cc6633305a631988cc2e98863b30a7a3b18e7cac28e751332d9913144bc4f644b652b18ba5299fbc59a87665cf34aa5ce3d867eb39f8f5d9cfc58e0dc836e9cf4e9b3a88e9a877a1b23de5a632859a6189ace3289a8a2d256c9ae217895925fcb3e050897d88fcea688f4d9739f8d9684f67e70a182de867a2319f8c8e29a252bf9f88fbe3eb92bd9f8d2c23f1930d9f7ca1a2048aee3a38aad7e1df8e6ff890e7e167c320388122e78b8e2b6a7c19f6cfda20152934a4a7da17885f677b67db7e3a00e17a9e099f3df8e16fa00d792e7ce4ba8cf24c252937f29e4a176a00d4a2e7da4a28e324a467db38e8e364be67d70418ca9436ce3e436650b94291759f4cab62d48e323eb90db4368a359f3ccfa33b92e19f2d18685c8f3d9f1e17284f66fb9bea3419f0c8ca233810e32967bf2078cfa70f67bb1d288019e4c9ee9e467b72038bb22e38ae2295910a0958e6580dc2c62ab603380c8da680d5ce37489d3616d9ce19eccd8a26567af27da7919eac7721fc5d93966a091123dd9212367a70cb919d9e8c32a46f679f32584519e6c7062cf679711a849a7ad677708d9d35729cea69dd52df72984c27b052cf4b789a226d92cd4b7d2de26b92c99e4c80e204810a2ba88cd9e3c9e69e0678b9e28fc63e993119e2d2be3e692c59e1dc0a11d9bb59e0c816204a4a5939c80e204a4e59dce7722ef677f2b78a559decaee28688123a5a7770a38aad9dccfb6491676f0a786799d0c786851673f19a83b20ed906a826871d9c4c17e23d89899bacfce8f866432ad8b718eacb528ea8a350fbe6420fb66db0e9879619e63d729388518cccf9686061931e9a3813d3cc768f54f433d08afa3d35d0b2b2a331685c13e3359d0963ccb728648f614cbc7728664f2f3cb98f9356c32e4cb4d4f3568d4e2ef572f24aa0c13cbcf2e63ca73e63c972e4d4832e9ba4f2f63c8a9e29f8f2e9d0837d3cbca9a29f8bf22fe8be69b68f023cb96e29c49a159d0c0769d0676b0048016070658b0caa5895cbca9e29fa3dd5b2d6ca5cb6767602912b3e4980d0d2c34a44a675f0278115667cb9611958f366798f21f8986d63cc7ba1f8a7621fa849666e98f2189a75d9d8c4a666c675f2a68b6629f8fe23f98dea3c1675b30883d163ed8fa61d849261558fb125849e63e5a1766e842a68567573258fe59d4cbe6110a74d9b6ca9a2d98a7e9b6674f01b837d9cbc43e9cb50eb43a91199d2cfa6604583360c841263e67470ca91e166acc2e0f6594b0ca94f564dd94a64d83fe66a594b0fd842a65267430b5a73f9baa73b0ca94319cdcc220f6599f1f687e26676733027809614658db9cc98da10399359ccc3f60f998f19cbcc229cac09e0f667270ca94459c8c76e1fc671f513a71b0ca95099c4cb669c48fc69c5cfa660567132d997da3e697d19c3cc2e0f4670b02a83cd9c1c59a388574b3e497499c0c61a1c766e3509832a53861b72c88b1e86d57433e4974168bcc229b85a2702783d5676c09e0f34f3730883d53cbcf3667699e23cb99cd3cdda2e3cd8f3268956cb3e48f9a5c95653072808a033564b59296521d696c9592c7661d796495cacf925ca66ff47aa2324d066fb1d287f19bdceea39866f321f89f99bbcac65e766eb2da94ed9b9c3424cf66e30f580322ef66df023a6b59b6cf063f866d730b83d59b4c6560e566cf023839d9b2c09607066c736b8c0a31666c302a8506))) (q (q (ReplayFast.packedGroup 6 0x2af8e322d48a12454a2725748e7e3b2a236452915a863812a8d08b720c1a9d9454c9f241fcc4ea78951d267e08227ca73a0cc889a042899ea229591267caea2af8e322d4a269226c3329ce95c23aca0828ce899e2b883325718aca2d3907e44090f642e91525648e8256d8c42270a20e226868e095956d8cec9ee96551532b8a24e99a956e5478e36a5c507f2dca206266a59656d499f3aca08227ca5969a08b5a9ed8a160cc920a5648aca2d38e8256d907e55b8e361a3a432941914a26ba18e56f899e2d888e63578f222cfa8a28ce82f60bc80ae2a9a662012507f5648e822d38aca0369152547914a45686a241fa18e04a838e267a67a55195be065a999965d13e0948256294a596a808bdea4f66830a3a6622b8a66a893a08227c8eb22d6a7b62858332482956e5478b4e38daa0256d8ece456812a99e95be355cb62239a682355a09a2cfaa079649069a80cae22d6913e20a810a09188ce69a88eea71514fa5c914e85ca845267d59288a95d1227c85e267889da22c28e88e60830cc95ba0caa082a81aa020cc95c2a2295c604289ba742822e0b36a0782083329ceaa0656e8b4e2b295c2a22959238c89f60428aea89ac27e3a090e689a8c9a1a8951da81e73a820833256e828e0cca23aa22cb4e2b295c2a2295b5a80c33250c69ff1e9a07da7ec5168aac51e8a2c0aa0f660838aa83323ac8aca2d3a73a56e956e38da0823fb95c626e8b7243e90fe440a18e85c90f6918a432574a11e564608338d8ae2484920a2d38aca8a295923a0a4321a3a50645289b6268a18e56d95be88a810a82095d18a2d2124828b4e2b2828e998a9fa456812a2dc899a26d89a256d95be8a2810a218a712062a31201269fb2b8a66a5478e363b3a57e56d62aba7e832a0cc943256e95c62b28b4e036a24e26e951e5648b723118e821a8a2a90e3c27e1d6838da7ec32a0cc943256e920a4848aca2d38ae28939152564914a456a18e04aa22a2dc95d226d89a256d95be042a0838c4a081a7dcbee2fa9109a7cce3690c5153036a24e095951e564a2a22b48c3e45495b5a7be4c61c569eb2fb8d09a0fcf1639fa83d8b2c9da8b2673b0cca73989fcb96342626b2ba8b4e2b2a4fe89aa50608b881a266a27da77ca1238d8b4e2b2a9dda79d18a43d8ec9a78c10608464af04a90de2dc8a2e266a4ad3b3c6ba3b369df3a0868e09fa432941a26a452a9db22090e15e7c9b65e750d78d090d689069d72d490d9a74c78620069cf33984a69e169cb1cf8839a54cb52a5469c727b882a24e69c31d2872e1fc60db02ba0d91fecfde1fe64eb2afa4e98fbc0f60b34ad32b4a3eda6fc9f208468230bca821068c1a224e69bb040a9b709382cda6cc9f225269af3938e21a5ae96a43f69ab3748ebe3d069a72a982dd20eccee3d0408320ea0b69768081a68c53654b699f1198729901c99e9016963871a961850c3a63a987ae19e47d71f5a141890cb528904ecf3138ecd965c82a042a5955bfe99e5f88c4e5bf699f3118c425ba699b239a8a1a65cae299a483f39a8b322c5a43a20f8bea24d65072b2a50525bc96e2ab6993360a96183aca5683aa1cda63c9f6382608327d8d5e820886205f818a233883a01254831a686b21b194818cdc9a28cd698b376a42da61cd5ea6069731aea971a60cea61e7a42da5fce8295c67ff21889e29ff697b88c82cda5dc11282562372afa2353fdcff640769733118ecd23fccde23f64b31e9a4b1a5bd9d61289a2169ac81269a696b85c8f415d6c6be1a99759a59ce7e88668430e9a841401d01a40169633a987ae3e064f33a987ae93c695f0e98445a56cea63dc69573268dfda54c2364364ed33a0869a3b4694f2f68ca10d2c34a023a125a52ce323d169473a88f81003c00e415487721d8c39a50c9e2820684f2698162a1368a3357a8a1a4fcbb6399644308489760805d2b2e0a441171c5c67769f221739d29a4ecb8e2ec8e65a4de59a0b469330f7886e30b89953abcb9e2ec8eaea0b692f2e38b9e32860ef111a0ee11567b32e788122ea88169ec5fa77ee9c062439fa58ebcabe8eb692b13b8449a49c09606b69231e3a4f195fc10a95f63d301fa3d1a47cdde3dc691b1af86a65d9691701d8381a44c076944690f2f68455a42c76e16a690777ba9031259c09a3fdfca36e9fc16bbe8da6bb68fb20187f21de8fdda3dc8061fc87863f768f3089871d890cabe89068ef0898671a3acbee3318d05a39cbf20e0689f2a18a8a19c486b2a28a8619da80aa2740f321a80f223568e32e18ba639967cb3c5a7c9a37cb862e98e61a36c2b60af9a6d7f1dfba36b9fc59a1e68674c9cde16d9d1da35cea63df67cb9f2a341a34ca7e2cf68cf0e98511a32ce1ea1c5aef6bb9d31a31dd3a0ac9af5a30c36aa2fc6ba77d68bb23889a234ea8b79998f65a2cc9a297b64b73f5a4b58fdc17e8fd68af3f58801a2accfa1cf8f41a29cbfa0e0650f39fa50da28c9e6263465f1a98e8243d90825d8865e389857618e5a632d88862698689f) (ReplayFast.packedGroup 6 0xac4d34a98fc32e53954db3eb8f9a53665cf3e68fae506448b00980160454483120a63e12c848a6dc423b0868239160ce12160654b005837d2dec64e2de648f2ce83253e5cf96a926437357a22292363c31e2a54974ee18e4318d2a258830a9735a6b0a281820c540830428aea2d6882a44f89ee02088ce091a36669a5d270b5a4360b3545b51685e61739f39516dd3a16d9d254c7eb128f08a0d356d31e3569459ac6db122249fe9ac5c866235461f187a069ac4cae6283580f2f78ee239957d75f58fca3e9980d5f3cfc63e697cd453cfaa4536b0f2d18b4a57d571f5c78fc23eb97215c7d71e3ed9725ac2cfae3e696415a5d6963e49691ac1c3560d68445418d06203565032b2a501453ce364536b033eb8fc258c6aff115844a02783dd9b3c7aa0bba38281f8aaa68583252dee0f2450a6ce2de858117ccbce22480d617c8821abec792a2b614babe83193b2caca310a2068528ec9abec2de0b5809601aa675abdc06eabccbe60e06ac78f9810640d8445aa1ca22285826d5e1cf9a3eb9785683da126698eba68369172d78b3d9cfe3e6041903611566d318ba915926c08a01481ca0345f93ab1aa857d0c97e9264a5b2b88a590ecc76e7d0858e1c5866a18c86360ed83b20928e5e39384622ef5f431dba73d7cdc3f69b445c31709dd27d085da7cd45c31709e1216d9f91170c5b21709df5abbdf8e1939f3dabace969b66ae7063a265258d0c686389618a0c7863a98fd22b7a281ab8c986263887206b6adf00983d5ab6caee3c06ad739ca77e3996ad302484ce0e66acf02784360486acb77a83fe75a5cd373485d677d6ac712684921259c21aa1eac6128aa85ab1db921279e09ab0cc3691254831ee948252a612b274a129aafce863e98271aaec2220976ab72858a1e39c6ab30a1a2e90e3ce821a8838d258c9662588a728d46aaf2f68cada76cd66a766aab0a18321aa9cf223dc67e7224882145ad16a0b9a7e5a8cce8e3f3a401a58ccde119648b332a48992ee4ba18e52974a597c30a38e96a0257bf877a9615ead7aa3e98fbe60157ab5ef8f925f057a75e98f923ef97a95f4ea323ef97d194bc0a694b608b3948ade82265172ada515a80c2f2a80621b2ada2198f6ce9e8f668eb248a8e90a4c2e60a464971e5a495918cf8a918493f2d1893d209c066209673f0d5a73d9bfd1e69bf665f3e8a65d68dcabe68d64573a9a45585fc99e85f6aa3a7a8939a48ce8e3f4a921aa7ce0624a8df9aa6c61aaa5ce1e39c637f2a0a37daa4ea923e98fca5036a934f98fa24f6671737d8dea25257eb31c886623257a75e98fa65fa57d39c597d1aa3c7a690b6a8b2fe8e71a9eea7a99e6a871299b7daa0ce923c26a7f38fa9c9436cb4e2ad90d9a9ee7c643f6a77011802209a6a732f9aa6f01d8385a9ac3ae1146a6731c8f09a98ccca3426a5f1b68679a96cbea39c6a573c98f2a3d3a09a3a48f05a94c8162038945a93cf3e1788f49a92cf163d25b3b0779b39a91ca2228785a9a90cd82a7665cf3d98a729736a3f3f3a11da8ecf163d86a37116814d5f1d7d23ed97c55f5d7d63e897c59afe6be5f68fb65f366bf3e8a6bd52bcf9252b6a335f58f925f4577b5018fb650454cf53397863ed9779533cfa23e49775451d1465338fb653651473e88f92532469f1a7914544aea323ed9129a8cd80a3e89815a8bc9da0816a2b2b7a1d1a89e5ae0816a2300c803e20481ae262685f3f687f55d6cacaa1754875d694861a3949da87caa619e69372baa935a86c7668d06a1723b814d92fca1a92f6a132d38f4992ee4ba18c6a0f3108dd1a82c94625288e6282691f37ca91d84fcb4e84f6a03168a819a77cd5e3fb68630d8a861a76c196a66c9da239898d90cce3a90c685f2d1a85d886cb4628b46b31aca219897cb6289769872108a55a4fc3ae1124d73144851e0f08d722ef68bb3168822a28d0a644768231e98d6d880cbbe826a2019a0cea61e18f7d929c8e6275a4a5965c9e692964f70bd8b3d8f5c9c25f963cf96b82018d7c07a233633b2d2a8b98b9e3ca2dc4d4b41a8d4a01262a3311a2a189acd2a56f467f1e5867d3a6ce9a3dd62372108a615e6c9c226e9799215cbee2156083089807609b5b0f02f8451460c07a8f55153157852a51e46c71a686c650b509b2a1a3cd416d09a416514b39f9181439c0760dd507f090a821020caea094808132dc5a209b4a270fea6dd267c3620d78715264c1963598991226ccb644143070cc95ce820a73a2268abe2d483320c195c626795b6270a206742a35e440499f2af8e322d489ee0428aea93d959209f8e824398c3e88ea2362a9a2e50c1e0829ce889a38c8a260cc8eb226795b641f8e6a55ba9de5648306313951e041a3e608b9d0a1d188961cf9b0d0c1c9f22af8e322d4915289a8eca452915a863812a99e830656fa342a6195d1454ce7a39f95d23c8879e8478f823578de256f89ae80e507f27c8e322d49152564827e3a0907e89acabe2848eca88d914a45690e204a88822dc5153)) (q (ReplayFast.packedGroup 6 0x8804600f80324919cd2493a7f647c87523a18f168d4aabe975d21a2b3a79246f52c73a3acbe975a1d54b0d2c23e98fbe4c552c34b08f924b16cbf3a38fce8e26cbb16a8729b2dc2869536cb34c08e324c552f34bc8e324c26b4f4baab4e4c56caf38c9269b2ac34246c6ca70cf91bd470c18e59740c303091c1468c3320d091a1b28deda11da011b27cb5a9ed62b728688122b89ca5496c332496526b3d1a1728ad40c71eca11a0a7a48d030c0c60309269748cab63185cd326b89b2486ac8248d45cf1739d2216f85d273467eb26ba7e994ee7a64785d971e387f5120e53a1205bbf6ef9d9611c9b81addc5c2b26ab767c86c9b17085e27c86c973f6a401b24c022011803e00ca7f5b23cb4e4916c8b89da1ad45ece3e85d507b41e9179b21c3424d867df0a1a7ddb20c9f6939682f2b78e96a0b6c7f3969ce1b11cae229564bf2da82ee92f5ce32b8ac45173dd2273885ba1739df5abdc442abd6c7b3a58b6a0a7a82d8a5cac68a56c7703f82116efc49611a9bbd716ccca9a557db5f48fc65f65c077168eb63ae9dea1259c05716dc5a3b09df61259c0d716de3e1259c595f6cfae5f66c732fa8bbdb1bc07618883758afe0922baa2bdaa6cbfaaa66c6b01d837db19c1d6697650f6de846a6ed62933e2a50d892c256892575338fa5155d3d74e3e68fae5d5574f5d48f925d34fff8a48ffd8becf8a8be6c63041a4e1b17c06e04864e3111a4e21156c5b0a1abd593be67a217a4edb15cace09c6c5334aab69b13cc963826b431d7a3398ffce968ff4d1389982eea608f223449a16ad08745b12ce9e1698671936cfda9364d7f35f916db11c2562976c43ad685a2ad95a3738e8e821a39a35a7bc7421dea98291a858e8c682f6a7b6bb7095abb5b0fc2868ef6c3b06aa2fda5fcabe38ca97dab0e5da949503b40eaac1958ca2295850cf4338729b0dc772200461f387861dad4c28e0b7ab526896c330a282ddb0bce923198f09b0ac6269875e673a48e8a91e5d7375c9e660f99de575cc40e0fd9d7191ece0a91e8e051a7c27a1a76c271dd88011c8cb6a1dd82ee2cf872205284659a9c05a9a964571e1a8d6354a455b08cf8687c69d33e1a9d1b07cade3c26c1b38189f23456c171059e69b04c77aa2b649f3a3ab369278f75b03c50a9c36c0b0f4a70a0f38b9e0048299b01c9de90968a32f68dd634244e30228892034a56a2dd41bf138809206f816640b9055314cbce2228daa208a8a23146ae3ab881b9b00cae24424b7b0868b790e7c08e303840a0e76bff2d6a3b1913c0729136bfb24281e24fa6bf72e98e71afce8e23456bef4da815257f6beb4d28e364db6be7a288b75af8cba63454a3f40d8626af78e72ab58a3e9766bdf189a525af6d31a0549439af5c10681e6bd382b8a5d9b6c28e9b6645f2b98e969176bcf3e18801977cfda20063b301fa5dd8e4e3b22cea391af2e3462ab6bc73a98679ad1c10608067ebad1a6419a2cf9a2b289aeaf1a68a43190ca43e918e2dc8afa9fa6bc72b28e7e2c08af609c62fb38c8e7e8be635399e8d3a43e90c6863a3522566bc33a3a381aefc18e8b1a0b60806bbb3a3a389aedce5aa8a6bb31e88321aebcc9eae4516b2bb9169aeac1020b66ba701b82cdae8c4a66c16b9f3e987568ce6b9b2b98f09ad3cb4a268ab4dae5c28286b69c72cd8b1aa716b932b988d99b4cbfa9b46b8f0d8835a19a67e754e95121d9875e537a16a54666a72f3a7e5947c2ee3c887aa1c85ee70e6a6a63155ac37b988926b04f9f1d58d3a3e78e7e94769470f4a70ea516b8b1ed81aa3e08b322ce89962a9832588bcb5238ca22d9d5e12e9d58f05ae1cf9250553e73e493e5ae0cf924dc6b7f3a58aee83d8f022f7aa95a37c11282463af0a0824286b57c75f18fae3f097c98eace3a1afa3ad5a4c456114836e0ea8d495a3ca062948a095a2c5b67dd528f5a2928d598c3620d78729597c2860c5565b5a2965d4a3d65a598528b4a2928d5a2d68e5a48e3e5a2568f38d8e3a5a3565b38c9659729cb66729618b0a280a1500cb8289f53c3a37a359307d40230793614a3d2f64a38e3e4c34c1f38c93c1306c79a86248a73068c1e22988522b78cb1840ccaa3298e968404abb2aea3a9adec2ea0c56b7717d9db1adcc5ca1705f237c885be17a9db57c8ddda1749f21adbc76e81a498326081b9350c4d23506b6b431a18e8c78a723d64ecb3e88e7e3b26b673a58671ad8c28e19c6b5f1d0a721ad6e1a28c5806a09b64db3a5876e0a386722bba1fa83d8bde9366b572e08c2239c8f05ad4c77e20061ab3c5a1a9ad3cd3a238a6669a36aab8468b3a8ec63578d58bbd852e14aaaa61873a5a185ad2c0b60f566eb44d8f1a9ba6b4725890f903bc28a03ba091ad0c58e1ca6b3f3408bbd2dfcbda3bf480b2028b7dacec7721196b373a38f7daccc4f2308a0d55f5cbe221457cf5f58fc25f36b2f308ab2b3c383da02c8aad373cdb23738dbe80f6b273f1a501ac8eb220cc832e4d46b239b994edac7c026005811d) (ReplayFast.packedGroup 6 0x27bac75956c28eaf15d232d29d2192fccbea2863733e2a37192bc06eab3580f385980d819c816819646f9ec816123fc14a23f6433052a961822cb5a82263db9e081618e8e78e058633b13ca0d62e5a69543bcf8a43b631f2ada4ad197c27a19743cbae383c93ece46e9a046b33ec86b18b9c2f6a1a62273e2a7c986acfb2a154fab3eaa84584fcabe90c6067a8881617d7cf9284f467f3aa867d7a2c62201d825d79ace923089ee175dcb822e68e9231dac1e39c5cbf0f08679723cf268f65baf143a69d333c6ee3335b670ce936d6d3d4460ce93656d0d42a0ce93496cccb5aa615aeb0fd9aa777b84a66de5a977cc865a7e6567759d9a9610a84266a95a9759d9a9610b9e6959dc3f60fe83fe6ba566f59b83e60fdaac959bd66e103ac1559bdd6a10a9d754c5cb6a2cf8a960c652ef2e1abf54badb461299cdd4b8c35e005803e04f82994b5df5e75285ba7ed52cf3a1a65d4b2db526d985be6d352c73a58fdd4b0c33a508529f4a79e8a1379c8d4a7c4d21339cbd4a1c4a64a184d21339b414a1dbae1379b314a0d3a23e4939d49fd58a3e4958d49dd66e38c9675489e73a53b833e50751db1dd81929674fbb3ee875686a51d7360ab8946acaee8f14c6309b804a0a2916129cc3060cc91a9259c7420088baa2ec803e2e3876e45f858e9ed871639886360dfa842119495f1d0a8f9148c77a20042773eb8f9a4c54163475924625792222d59226238896609d8aca3eb89a2a2c90fe430a1729e9a7a23b381629eb9e4a245849e3d041633eb92222d5a7a23b3a7a62b2a8b243ea18e4318a1a2048b9e00c921a29c8c62901815a058830a48b8d1e47ca3422b887724938522729ab460f64ecf2038e2638d8e3247e9ce248b495f259a7a247592462d382763eb89663ac9226008804600f8032b27a7fa38c91da9e4921a26ba67a74290fa43f910208b90c685c90f6257816247c87721fca3e61d091ea3b391f9257d21a217895e2c08f461288f3d476e7a625951d7484833225951d30c1ab21469ce328894967478896688591a5295d10a18b8a55472c6161868a61471c25e29851a71dd82763aca1ee2a291a61dda16a09dacc62ec8eb22e38e62008804616aaa760e185ce47e51a7b31917b2038022011825ea4e8a5d3d9c7423abc7761fc496747889664844a73486a7e2488496729c89662da82763acaca60a18ae285a8ead29cc27645e8eb22598fe248482762ec8eb22e38e62491922e29c827638c8f660cf91f2b0f91bd45ec9664934f674898baa2e784b634e8d9a8194b4334e87563d949670bb8a7209d8eb2203881200f80321ea8f2292f8b42884831e2a28aaa056a38a875a25a3fb8d1e37981b63788dda232a9b209d8aca25992ce8b950e31ea82ee8e8a25929dca76875496748992ce956896621792c929cc2763ac8f8629ca78a2bfe38a29dcaaa8844a7309d8f9a3ebac224c549631dcacc50e0c75688b40c303091a50c0cb521cd917909dd23e473830209d924e8c092c509dd23e0e091ce0c091d648982763e18f52b0992c109dc9a22d288e225892763a1a8b63a1896229c89a22d28d2a09d8ace09e8b7209c90fa2bf90e2217a30247242772588a724748ac621789a22d28b7209c90fa4408afe431a7e229d815a09daab20c887a247151d349fac3e476ac82474527f47192869eb927d49dca7285aa30249d49631d28a722688b4a8c0a59e89b91c60568ace2dc90fa43189629f88d2a472e5d649f4a732688b4a34e8f5a3c58a6e8cea3521d2875e967815a25890fa4b5a8b22b98aceb1ea26e4724a6f2688b4a29b8a722dca3ca8c751d748992e285aa3024a792c64a092ee34e875e3a192eaad38f664639192432812a2dc8a6a2b38966475815aaac52eb3e492e94b8d22626c92ceb2092e1ad3cafa2d3ab4d0c0c382488923e0c0acd248d924e489a09e4914303478922648f8382473ac824b3ab6a0c0accab35cfdab24c76e2004303999924eb20921a4888ac6217acc2b3590fa431a7e20c0ac928638e8685e8afe4386ce30b18201b35cac697ba6724ba6b6b478acca2ea8b9e857a6fe36651cf473a539999ce8e3f3aaa53d6cb4a238a666ada8f5a43e8a6e2dc51cf0be919eb38833a0d0acd64736ce3885919e0ce91bd827cb4a2388f16827438348face20e0919db38c32e0ce8342b37d1beb35d1e28859211b15e77248d67f73a38fce86466ff3f6ac35498cd2a3a18f590e0d262b15a7f6b32a77a2c2828e2bb81c62038022011803e2e3876e908a66a861ab5a9bf83824429f163ba88019fde7a2b1565d7b209285734e39e47e5263b3592624898022011803e00cac8eb159cd2493a7f61d88e864918f1609c8ac69756c57b1591e1b36cb5a9df6cd7b15acd3857accfb3291e1498ec56b30a15eb3292623ef9251b32c3324846c57489a3024b1ac56b30d2463e4924db15e16a8c0acc2b156cc71d087f1b15ec8e008804600f80324849246734924e9fd91f28858e863c5875eb1591bdb30e16a8c0ac8e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a48f0611c826a0038b2e2a38a96332906e30e9c5a10d82da1b7a4c2345832693781e64cc4f776888ebe66b423b105847209a85ae3dd982a1ba86269d484a629e8a960b6908e28598ce61099fe6639a2266b805e28a82ba08e946a40c843a2de994d60fc4d2617582b3dd94c312798953ddcbe611c826a2c98b0e332906e3dd8c6e37ba0ae24e8d153ddc472209e4c209a441710583f612999ae10583fa0f983f60f898ee98b9829105c4160f8847209a98b63dd836612784a682b993a530994e65086ea3328bf264b882664c4f7710598d61039931105c47209a8f761058c229e986cf0d78a1e28686cd5c5c902242890e641991237b8cca84244173dd84166579909105c40e10599a53ddc3e211c826a3dd906e127971662e809e13b83da60f989712999c960fca922a597371ba86715c5c47209a8f7641b971612998415c5c47209a8f7641b842649cc4a666b508f2c98a162c3a3d282f88b2250506f0d78a1e2868cca2fc8bbd3ddcc223dd842610b99a53ddcc223dd983e10a98293ddc3e2301cb829d346cf332a28d135c3fea15400f135800e12598ed135c47209a835e335906e00385ae62f99a613599a2127999a1ba8626685997666099b66269932086865a0ffa85682e8581135c47209a800e1b783931279999003c47209a8cd60d78a922a599660d9849e1299a1641b839213f84661b786fe009812e63099ca62799c66619716017842a0d4821a64e86761338092a15864e49c800d0e4d9662cb8b2a0e486269c0439311c826a0d78cd6659906e68584a612785ae2a48a7a1358f763c183f630183921b3506f2878a1a3058be62ef4393301835e423973667298aa6339a221ba8392663904a086906e16057370d7a4765cd8ebe65e9a0d5cdc35e91d997a684508f67d99f23afa47667b46cf2a48a960e2867a16b908e1b3855e1f095a637699f1301c64e19599be1ba99891b3ca922a5838a19e83f616b8a1e28696c61b383724228bbe83c8c06132aad2628508f0fd98ae67e87c219583921b3908e4144f772a48a9611c826a659849e12984d60e2867a29e8f861f98f023dd99d666f87f63ae86565e24f772ca8a923e18f7629e8f021d097d1135da160d9835e2878a1a2a48a9629e997e1ba995a65d86723e194c264b993e6538f023ae864a91d8bf26518dc656998961358d4e5cd597f18e993a163912d656c6ea65d995a653997b376a4c165dca922a59975132c4ca7cd596711c826a335835e2a48a96685996e1ba863e659997744b86de19c5967659844a59b84969e9997662484ce63559776358a1e2868a922a586122fa98e619da35a353864e5a7596f125849e63d59672878a1a924596332fa359018c06201798b1657c42a63b592b186860a67543a3302842a3af83a1637cc2e14283dd5c5cce632f971562ec436689585f0fd864e3048395608c3f619383955c5ca1e286835a30b83d62ef837218f8bea64454c364e995618998d5139ca1e2858bde9bd426b13998de09aa75213998de659826a657997e64a982265b99762858a9229e99623c1842a3af985e65e862262e8a2a4d8971604182b6530585f13998de6178bf2a4e597b13998de09a997301b8385657ca1e2858bfa1898e7164ac1e6617582328584e6637a0be09a88b665c8bfe65d806e6598a922a58a7a61781ee8c8837eaf7860a10d810e65f8f06658995e19d992a3af864e4f3426b09a9961522c90e17c426b617a96213998de8c89822077a962a34997613998de659826a62e82ba29e8a960b684262a3996e23585f2224890e522997a17b9a3265f6963a34997660884e6637996609a98ba0ae8a7a2a582da2858a8e2a4862665f8f063af94c228a996e8f4a0be236985e24aa93b1299979a34d82213998de659826a62e82ba29e8a960b68426285985ea34843a51aa93a189997e28aa0ae65b693b139a1f6637426b2858a222a58a7a01d862209a68d364a808e01481de10999660ae80ce400a8d2a4e995e16e8b79a4eca1e2888a922a5aa5e16a68d3109996613998de16b860a2de995da2dcd9e0d368a383c8a25659d966127985da1aca9629e82dd09ac2de09a6857303aad12f4cbd20fc8c0e3164a271348a2591dcc1691d57db2f888cd5f4d7da5f464772878a1a2f6a475a11c08a07480d1139c496617439302484e60e4682363082ba60b49cf29ea8d11c6c8221c689cd9f2d05640b81699edc88e242939632693e99ecc46e70867af12884766ee90366d26787a73a78611c9eb5768e7ae12584a611c9da19ebdb726e4846a6f35b7311d849a6dc67a712584a664467a394a862a120568b17a968968ccbeaaad57e32e08b8636249c727189ca5f857db3ac97d9683da0e68c8ec266d679b00c803e06b57db3e697d99e3c88eafe678b3e997d97c8c13e06b45c39e29f22170678badcab759e0c70a9e65aa301481e20344e9f3a79aa19cec33e0d09319943e50e125847276348c32d38aca230a3719a7cf22a0845f301685f1594c05259465d7) (ReplayFast.packedGroup 6 0x353cd660588d4d65ad96a70a84727b5596b127846e6f5587761d996a127986161dc47211b98756eedbba76a84729ec5dab6ee9ece1279bcd6eec4a212984766ee592f76aa511516d92e11a9459793c4ce7965daf510832a53f5dab01b8201763dab25435d37279898973ac28209b5ce70b2aa8680d5b8300a801209b5b3b01ba5116acc32a5145a8b01d9da1690ddb21269f31686c19a0a65a130ddac6e8fb42b368482b20ad9ab1684da660af9ced683caca2dc5a0b01ba7529498efd681c06e10d8375680da0273b9eba1759e95680da0274085ba7aa5a0317b85be73a59ff16f99f567ec4a66d259f76f584a67c359f311d9c6567bc47211d9b61671e5129e1510bab0910966fdf467e685be80659b711a847679359b311a84966f659af32f8dd683159179e59915669db9a11c9da9645dd8e11d9ded516d92e11d9cdd12bc4ae645985543ad45a43a9ce5668c49a6fc85b67025917126999216d99b112be76212b84a664544af16d84ae664598f0059f69639c5be639598b6e7847276b598301a825d65fc5e6615597b1299ded65dc472732596717f846a73b595f2f99035656d95a786846a7b7595b11da58d651debe11c9c11650c43a87d593f01b837564ccaee87e592f73f849a732592b64a849a1299a4164ada8a1259a55646c1f60749b393fedc361269b813a8e606126849671a4ca7857877a3298ffa3a8a42d644cbe63294d7b35e8ea2aa359033089a26640590b1e1a559641ce8eae659030a3a3168248cb163fcea60a7867a63be3926eb8321635c2560b358b33c68e163e0569f30d9a25592d52e54d8f8e54e537759298b24dd564b0cb9341017d64a017969d62fcb5a2b7910962dc33254758b30cb94dd62bcb5a90f4e9b3c88e9962ac106ab184462f98451628c0120dba4e1627ce32748589b239a2ad625c9ba8c9589398082cd617c752aaf58433c8872960bc55e15396a95c5c5b616f9e55356cd5a0ce971560ac46690ca4f5607cc8e5da57db2a49f415cccfda8fc9e663c2571b3d38efd5c5cd5a0cf93515c4c61aa2941b704f81b5411c0ce411a6dd5c3d5ba0cf94390d2c0520d257071678e215becb5a89756eb2b78aad5b0c162363a5a636156af10e9bad5a9cbf240d5653397a1cd593c4f208056473c68f1e871a5b151fe7ce7cf547b38d9f6d51ad7da32c53330d6835e14553233c68f1e86ca5b1445c0128e150eb77e85ba77543b70ed8679423c0168db50330cb934d3fccff20e34f7747494ed3d5cfd22004d3f1af823638e9d3531ac3325394bc72f18cba31590ea34f4a1b0248c0e1339ee5215cbfa87746470cc94e918fc7ba489458301daaf1105eaa20d343a30cc95090e4c3424db423b1e5a185086c21a3698dc2681421b6868db668040632a48a9619c405f5ab8762591400f1bf87f1002c00a0188416003847209a84969e998b26468cca0178bda1b3823a640821a31b8d0908ec6ce30898d6285a67e60781de289808e415900e03382ba63b421b1b38bda332881a5c58d0a2c98a8e2c38dee31a8986641893a5be89ae5ba405f11c826a002a7a6332800e125991a62c84160d78b262878a1a2a38a922c3990a36b805e08683922ef82da30e893a8ce823a62481ce13796aa27c938d0e4c496002847209a800e105a7a6017821a64098b22858bea6478a2a54a423b0869902646990a36b8cca0d78b2a2c98a1e2868a162a38a928ce84ee26598923e098fe073823a2ef8bea6478a2a5c497065c689563d5990637c992108eca968ce8b2e13b832663f98923328b820f0823a25599060b68d0a37c89f24a099210b6ccca345421b332991a0d78b2e2ca8b262878a1a2a38a922a58bee2ef8c3a8ce899662484de08683c213b8f8263f832608e8956641892a345423b5b0970e1d8964d086e33a6248a1644596a6215895624a9905017c496002847209aa7a665b800e1ba8cca0d78a1e286805eb1c863d017d91a1129c5a62484de63b8a8e0eba3961d086de1ba98fe63987c21929731002c00e11c826a2a38a9229e823a002821a017849e53099d2671906e36b8c3a0eb9c5a10d8392627a81ea0881ce137932251f947a0818df2b0b405f086800a08e8416003847209a8a8e2a4849e530a0ae63099d26718bf241b99c20178dae0df8c3a01ba33a60b989e07784e1086c00a08e8416003847209a8b2e2ca8a162a38a9229e821a12794c282b98c26718bf241b99c20df8c3a01b911660bab1613b88921c796ee28a9929086c3723ac8a1e2858e62002823a12799c66668ebe675400b08e800e11c826a2cb8a8e2a48a9629e8626129800a160906e0e88c3a71684360b687421b78219160cf7668243a32cb8a8e2a48a9629e8bf241b837e30e806e445a33a0b684ee1d0821b0c99225002ca7a08e86262a48f061059532129862611c826a1ba823a105800e16b903268298ce686998e68899ae0868e122f283a2446912683c9142403858200286466538e0e10d98aa61082ba59450330dc8a7a08e8626)) (q (ReplayFast.packedGroup 6 0x33e827d3d2d22e453962653195f65888fae95f95de26da67243e90fe863a17254a95a288a8f4954acfae53195f62d5876ea23ab5e1fc962a55f872e3c5a851453d61e453a15e58a9eae4d89dae54a95a17abd626453a15e58a8f165878f8e48b8aee53195f633a8b56827960a87c95a21d8827e3a1957e99798027ab95dd54ac76254a854a555552b1dc936258994c657d961e33a834e0549c35453d7daa3e961e589962253195f633a922e1cb87420d3957e39a8e364539fca54a868e62a95a20e985325555eaf042a7fd76be1f248b58073f7ac91600c0f6a6d57fb33e8cf25fe57033a3a4a148bd62648b8f923eba01a58a522f5318b5e510922e76b970258aa16a5688e861dd82ee53195f60cea59e4d8a5560649556ad0960948bd6265108ace53195f6587a5ea43ea18e76b82ee60095a248b9622857962a827a2c2582a3c2555522f568877653195f62b3922e97a57ff3a1ab415fce86e28157033f597011c7cb322cd871d531c9020e353233bf8e8a39c53031dfab654bfc33e510419b961819a0c8522b2c58b3224e4f9f4c092fe012495f042a7d51d3c7b24c8a1190e3d5f6531838e25794c657d838e88594fe5f6874e5688796a2287f2ad78802577872e55f8f865898b4e3e7962238d922a8a3961d48acb4e92da9da58aaa7a5824f9f0a3ac411d3c74e257d5c2b0f8f9d1d3e21653f97da1dc874e5888aca257961e3f0922a58aaa42589960a2d389b22dc922f44090f6a7cacc655f522b25787721d38f523b5cfde200495f88594fe1d396223a08aca48a922e92da9da58a97fe589960a1d88b4e88a8f16462827243d89aea7c95de55f810a8a1a5d641fa5ad1d3c74eb0f94fd1d3deae857962a5fca15e58a87721fca6fe1d0961e589957e33b8b4e09f438f1d3a43e7ab874e0e3a21653f895e5f69622601961ea2295de2709626ad7a67255f90fe38da1f9257e1f21d3d5561d395c20e38546587474f88594fe5f695a21d3955688594fe1d6895e58a877ab319626588957e39a868e38d9fa1257c74e5888e820e3961e3f08aca555a39246290f68a8952a0418ed61a3895e55f4ed73f08aca8838ed65778c3e27ba2bd1d3d55688594fe0e3961e857962a5fca392464812a0cb93625898b4e88195de04289ee8af8c9e14f95290e3c74e0e3a43f85a94fd0e3c38e7abc332570474f555838e57095a21d3962a84e8f9f0cc94fd1d3c3423e98e861d3922a48b936227c9eae5888aca1a6833253f82ee0a1a19eaac9a6a05681925828b429a28f9e46295de30f90f604288d220c804a41f957ea7c96257abc33253fac5a14d95290e3d55688594fe589838e1dba4daa23962258aaa1a461a172ad787f255f872e38d9f5d0e3d556568838e3d2ec1258a438f88594fe58997f288a9186462a172420832e4d889f23d296220e3a9e254a4f4b3c58b4e3f6a7da200872e1d086de1b69f5e3d2957e651847616f9ead8e9c40e59b63971e18f558e4cfa28b0638723b82f605eaa358dbccfeacf632f27a8112aeb582f14a982d8c9cbe62fe8f0517ec5de17ea4818abc996058628f88190fe87ee172a724cb701d8cb587cc76e861c28e861ac41831c9eaa555f9b1d0a7d9531d80253158073e18f9a8479629600e16a76b57ff6008f923e697fd531d4c65109f9a60160bb3a38f81824caaa2a28c963c15f9b7e6944180dcaa60c85f9b1d0832a3ab94fd531d5f6531944255f96266018b4e568922a48b8ace76b833a0bb87764d8831e95591da8b1815a5829f9a58789b22dc90fa440a32e43d962aa7ca01b85796217e6d556a6f80fa1499529601c33e57054c73e194c66018afe5ea580753197f23e1a1f258a57f33e49625531d4c65fc58036008fae60157f37639226857ac127db8fae3f097f9531cf9253157db0cb93615c0cf225c0573332597315c0c2ee2da87aa8e297da81f56ff5bf972233c97015bfccfa33b96fe5fc5f7f23fa7815aec2528fb54b3976a3a509fcf163a1827e1d8a17a461918a85c90823cf8f4aa93a581519c8fe2cf546359b967601ba8e51abc9b650d468351986ae1a09461519d6ba1a2946552bd4ae52c5f3b2c6872577eddfa124849670a5dfb784849e6e6568b7759dca1269689775c5b616fa6095c5d7167ce9dd617a9f7d65dd9766d15dcb6dd84a677257175c59dfa1749fd17dae5fa97d545b762991616e94597d0e50e16d85be66942e30ff84ce0b8a8557cfc08e303a56d3adcbca3ad8a197cdca822a18c397b9ded21379c91138c05a1385bd72059bd5448d12215c5edf3b09eb17b5c4721279ec979dc43a79d5ebf7af9eda1279bd97afc47211b9c2d79dcc228a2440f7b59ebe9cb840e0f99e757b5ddfa10983f66a3a72e7615ecf7af9dfa1099a8d7afc4121039af57aec81220589860585eab7a5849e1289c097a5dbfe1299f8d161c5961615e67204881605889e6796c9866858d6690c8989785c13e0825dab37e912e1125bd72049d360585b9f6f584921279b9d6f5dc2e1259e15) (ReplayFast.packedGroup 6 0x7a083e2ab29c2e24a9fea01989020d29cba04c81ce13a81573fd81550d2c08a6e7a8462fc806e0df9f9610d9e829449ebe07f813e201a19a13ea8427f6a2ca195aabe4f1412f8478d89022eaca2409b126e7a8460229ffa07d9c2e7af8cca04ba00610b889605a9cba685a6968059e82134834905ac05204ca49a401815504bdb12ab29b9ea11808a7fe9c2e0149ebe07d89021c79e8202383fa04ba0166859cba04c84ce055901e405900a4089aa226b816904bc3faab29c2e01481f62408db628984d2412a0f2406905e055857204b81328669cba13ea2c91c7ccca2fc8356308843a5ab994282ba2c27ae84ee2ef859a1c7a24624e408b2fc8356ab2890224a9fea70b9ebe01681de33293ee8058dde6859cba0228132055901e40590aa408a6a680196ae3059e82133816a25396c213f8d8d4fbcccaab29c2e24a9fea4fba00660dcdee87256af3758c1632f8bf20d596ae10e98368218d8e7b6c50a5b0439b0e684ba7b66acf83c905e15ca7828b26acb6e7a8462fc82da7af6ac70cc95014fbcdae4fb6ac32fc8d15a11dc2e129a01195ac90657553eb377a3b9416c05a2f3a84695aa6c5271d3ea26f89c5304ca264168c119f2c13213580929f26abf0799c2d4fbc42e07784727b68cca01488922f3a6c67cf91267a0900e926a69672e53eb4fa89ba4fb53eb4fd89c24fa62d305495f986acc228b4466f19ba1a9aaee22e4d84f7b1ed8d623de6aa3339aa4989ae26a5745387ac6a0054e0d382551856e4d1538315285464d44d2baa88d2a34b95514dfd37e4e18c424e06aa358d956634c9619a9ed5ca38c95c1a9dcb56a926a5f2019225a93cb8a2e98d09a90ce7e3c5acada3cc25eaaea8f1a8dc8eaace871da88c06aa6f6a072d6a5b9a6eca4a8394ac33c58ac1761c3fa761597b1259979a6dd93e0dd80760b3699b2e2abe1a61e4329e0697f0a09161181c36a1ae8605a58cae28c8aac2b005cbf3aa9cbd532c75e8cf54bf27688e6a81a25d52dd4be5328cfa52d54bf33b8cf252f69577839c2611f9ed1a54e5be96e8296ad9693b96ca1e1474c2fa474660b1b886ee19c621f3f6a3fd26aca16982415f34e89aa057a21d605ce3e38e9815a3bc15e9f868e71259dd90edceaa0ed68d36898205a32c1620649bd691b459309085928ca686f2d68a59a15e1d283048ab22a8ca1996cde608162370968b5a88d565b1f1a22d1e7c79e8514f5b0719b41350c9a23d64c133048d414a3d28e59658ff395a6591ecc7b263f5b731299b71230cfae2304b7b16e8b798becabe8be670763ba6bd353c812353611b3c8a1195c0cfd25c04f273c9a705658cdda6586757186a8c9570cf4a57065b32b8a7555a4cd523518d5e0588bbd35ceb065a44d1396c8d711e6c79a34468532e6ab55229cb822294d4b2678d498c7cb468c7682f2d4a97d2dec4022de4a3f2fe8a3d06fc35ab02413704d81bda06cbeaafc64573f5a4554a3ceb24a34ac32b0a9518eac2368ea680b0bd88ee88067ff0a1a2499fac5968ca65db063a5b2aef64970e9a49682da5da11167d7091aa0125cc9722ab4d4f2e38bb235367cf8778f81907c286907564720488168ab4d6f5918d6d86cc82a2524efb3f38e8e3be8e4686ca6659ecc2a2a3b61e341aa3557c9c10e8785ddf7e89dde1749f257eccaee3968256aedac7e0b3a2ee7ec679705889e67ae4efb2b78e5231f8ef99e2c1622d8a82d95bcc9295b676f88ca3cd9d5c2526cc674b2d6aac19c0e65a9bde7ee9b7ddaeaa366db870a3f19aacfca3ef94097ecdfb23c1660b30da357285a08a2d6a09a8d566073a58ade9d54a6f34e8a6eae76603091a81997ec98a0585a976a59e6d81de32281d65f720d8a5d96cc35a0d785115fac9ee5fa65af2948ca9969e0e6342658f058a5ad960c7ba9e25f831f99f8195bc10a27dab91956c106824a0795cdc6de5cd654b879a6a993de44a19e64cb2fcaafd353cd4e205a4ca05853a71d587524e964a32dda56a035649334ea7e9923c192aac64833a5ab618ddc28a03782dd20bc94a250882e8dd423b0a38239912caae30dab4990fc1aa53163c385a92258b5e2d628d58ef3f298ed8a1ce960a3ab7e19c58ef3efa74902ec28e3a9a80a1eca2860c898ee064816202e4c832e08c82abf62cb7f687c27e5623f093aba90a7c29e88f62c395284658a3c09606d62873a987b29db61c71ed91d6961816268651d71ed91d606aa1c53dfc7aa81f4f7b3df8f7a2aaa48d87ee38a1eaa1c72aa8321846c7aa806c2ee1ca5eaf00a82829124c533028c5176bcd82058a1c5640e1de8f8419b1ed81995f6ce2664c562b2c68315589d90219d5623064a99921ac1928b2466791081c1069cd82aa3419f06781a601240bb99a8a828f981060a3a19ea6e82428b1886a012866606080b9531c286aec4cb71e58106a10a6da0e98a868ae844632da2cd48bc7aa967514f06aa0853d2d22e3d2a21653f4f4b5f6914e53195f65898b563d2a5de1db95a28579f9a58a957e3e4952b))) (q (q (ReplayFast.packedGroup 6 0xace87fd7a0e8363dc53e33ed93e179ee0fa2aa9ee1798c892af9a6a5028c342571409b02680a15cac06ea2956cb5b28fae5ca539f4e68fae4e756af3b88ef28b896ad6c0c3fe0fe9b01793c08e28044031009f8d30ae432364a1226858c29784c37a0dd8b864655ddb2b78ae682f50af2c590ad5f1cb168e657270b392255c8cb1a902533b2d9806e4ce96ad3f2cfca5c8512b5f19725446d12a4464f7b3deab2176bc0b28404fcb3f28fb65b85d97847a62175dcf0a2b9812575bce8eaa9512b3f09129661c64e6615d0fa089999735cbb22059dae3fd577b3f0977930acc2a2625cbb670a0e1724cc12acd90a56bee37eaeb48570d58855108dc921089f8a0fa9e056b8dae27f888966be5ae3222888e6c05a7b10c9db616e9cd510cc5b61799d0d108c3fe724441b1069e0669e8432776441b108841a1079b01108df8a1089ae172dc3d20f38b82004837d215ce8e8f88efe8df8c3a215599f0f383d2009999d5baca165ba5c9379e9d6e1079e615fed7fa57d50074018fb63f295cd4ebd5ce4e0c33e51351375478fbe54d4c135478fa654e408b44d938276580020228dbe7e387e64eb408b0228c114e0c8064e053df556a9a2571538300093824f785464ebcfb6573538302290060005137201808a000a6be1f99f8e36f8c11055d38205545430098016048408b4eba7da15093ae022800232b9f9244da98e38289f283083568e88d5e2d98efe8fa8efa29e9bba724abc144dc3568e88d5e3a38b6631f8c9244d8e9a2879bba722a0be724e9b22d79f7d722ce4684b454320185415c7d5363e49539150d71e022800232b8d624f79c8a15085364d0571f4eba7da4eb800232baa325c78001722d546547853a4d45c833058c263c253db9aa93d95f1cfca5f15aa3201a705697dd763bf53bb4ee8f924ed533b3a3a1614cdd33a3e49335678d7a620797a9675ce9685859c32daabc9407c7ea4f9852e40758c31fa93e74f993e1604e59e356504b0098465408d04a408580b847912d5fde38a06e44bb5fd9c9212e9c895fdc4c279357b769784c26ad57b307d81de70641d30749afe0769a5d5ebc44a30baafd5d2dd6e7209e063ad9e115d1c06e9d757235b68fbe5c852bb4ae8fbe4c257275f18fc63ef98095b7c2a219d56d35c996d1429d0a65b88fae5b7500b82f8945022d00a000808a3808dfa7e4835627581624eba6ea5d0c80632b540fae0936d4ebc8064eb540b5038f92502573f2a48b2a3dc54074ec8fae4ed53ef3e696994f5d74a5d1408b0229405280c052034434b1eba8d5022df929d49f92000834a4f5808a57ea0ae000834a54b9eaa1098a01022c80602245670029871022df920228e0227da7964f5835600085669ba8caf4fb8fbe3e99641159df922f98cae3088002159911e42957273ef8fa65fd56d35ec8f925ed53d720193d54fdeb0a58f8f9258e53d70009eaa1f9834a4eb8c9657153af000904f1fa85675728fae573439b58d8f9258c408b201808a7e480026ee85660e68c92413834a53593ae0779bfe1f984265b6439b7e4a0c202280026ee93ae830839a000504f8f4904e84ca7054ebd3ae6939b066b89afa1f9890e4f553af5c987e61f39f864fd84ee4e585364eb456702280020d285660229f926ee8e0200096d222c973e0e6d016acc81f20e6573f0009e961f993515c9d3924f584267e156d32f980028308cae308839a07c93f610987e64e453f77989f860fe93950e6da4e6c19a9a6b89afa0fd87e624396d1022c0027e4843a0228c96327a0c22018399280da4e6c1890e6be439b0d297264fd839a07d81de2538a0270653f74fd93da1f99f855c9da4e6c19ae26be87e624397ad022c0020d28c1220180890e6c1de7099c220e69ba1022df923809bba3268c6e2f98356000808a5f48cda3dc8a862aa82de5c7c7ea5b0d4320ce9351535eba26935413973ab8650454d353594d11f3c7ce7e056af04781262bba189159d71e42a85665f1540737e90094fbd5ce3e495d14f7c7ea55153c710b83fa79e511f4479a9a0fd9ae1447c3fa1099e61446e7663eb8f9a60450ab5028fae50150a73f18fbe5c9505b67599c228a98c1412cfbe3f19411408d3e23eb93dd407d7425cf501b4069b021099f89406c42e10a9ae1405c1f2b1944c77b984c61309cb5402c0020d28c133048001401c7ea5714c131fa8c113fdc8128ab4cbb2249059074c1f60749ca9316c4ee1fd4c1320195c51c7c35e826439b32e8c110d2cdbe36ca009055d3665568542571408b27f97d24afa435000eaca24099de678808aa1181567fe834a6e7806e2fc871e8018dca0df83e210d9e820009fea24c892270b9ebe07b9a1672e84d6133aacd000cc0e3728bce2228c5a446911e83c90a6135882272e800268583991c7e84692f834b055a8460229b9e9d48e069309ebd055e846022aaca240892a7fa9c2e0199b9e01b8bf27afa7520dfa00610d9e820d2a0166859cba04c81ce05584d50d2c08a6e7a8462fc806e0df8436) (ReplayFast.packedGroup 6 0x228c5a3758dee201812640881d29cb834a5f441270228c5a37596463208bda1088c22083835a32493c602781269cba12e64c806e94d8cca13b8bbe387a4814f1c20e316808a37b81d23759646108835a2019ee5316c08a3208422308a10e2f6835a4f18c5a59199029c153c7108835a0228bda3088c82843a4d29cd80324f199029cb820e405911d4f1e73600c8c228438bda32a8ae60d68cbe91da6ba879ab29320c20e108808a10f88063208dee32581d24084c832018c8244a9646108843e0228bda308820e0d69902405aa91320c806108808a316cbda167ccbe16747e70cf96cd142e0f6489420f1f9850a083842202293c63168e0627c8c825d0a536847999d5d0cbf272d8d16330a9594f1c7e6142964608384220d6808a320a4f24f18e9a13ba5360df801201b83da93793e32e58d154f1cb822fc83da94d80265d250bf6a69a4d320c8061f9850a083808a3208e0627c8e4294d8cca63d97d1390c08a2fc837e01b8c134068c11320c7e684c8089316cc2237ba8d1315cc5a94d47e714293c5154ccca2fca2c1142c20e108808a30b850a377820668984f698ba535142c42208385520228cbe94d8bf214287e6315859f167a705315cc2e3639a26a8b47e74f8855330b84f67e5450b108820e0228cbe1ff8c2eb03850a390420f0838552108808a20187e610d843e94d8e0633289f23458b7e5f4a4b28478c811f9c08a154820e36783e207182069378dee27d84568308bf20b684c66c084c242f8ec21f991222f38b7631588923029b09130c4c270550bf6ff84727ac44c311c9ec1083c5520228dd65d08456041820e35897ae031aa5d12edcae1309ec9083c08a1548dde375842230b8cbe6f5835a5fd90be20197d29b6a3f22dfa1e68df8f0a7b8820e91e8e1e3919d369c48a8a1158b3612ea5a95fdc08a1548dde10884f6083a5355d0c5520228422377820f10d820d154c5524f1daa22019d6d4e4c01600d8e5a098538f2df9901154daa2108808a32f85527e09129167cc2e0d68d827b6455330b8cbe1fd850a1e18d8e637809ea8b8d06842a4c912ec26608a44231679742154a2ae3578d6212e939294da28e154808a8ab8dd64e484223778856112938d4e4c08a154a2ae5d08d5e1678d620d58dde8f68bf24e48cbe88897f54e4c08a2fc84ba01b837e02285528ab8dde21597420d58bf2354a3da12e806e1678cbe20183869b6902112ee2ae02285523778dd64ce93c612e844e4e3d742154a2ae358859e4e39392857939d12ec08a154a2ae3779742358835632fa3da2fca2221678d5e5fd808a2fc85528ab8dd64f18dde4ce859e5d08d6232f99c24e3a2c212e59c3154808a6aea2ad167e2e25d085528ab8d5e358a2ca025859e670a535167c08a2fc859e9d3a2e16aecdd6114459f5d085528ab8d5e358808a375a2ca167844e94d80e2670c13e2bf81c1167e2ca201a2ae5d0808a1548dde8f68d5232f83562fca2228779692287a2e2043810603e9aba944a6da489817696a99c2167a9ae2bc62e38ab808a1548dde08462cb8ab808a1548dde08253e38ee8bf294d53db4f6a6aa4f862af201912a022855232f9f81862e3c6ac8610301b82117f7e862870540b54f8236509511f44794096bfe73a0ce94315ecdfee6bf88927f748575ec885583ec4727065b037b284727074eb7204881697e48578409b35154c806215808a154a4c2215808a1548bf23ad9741154c5526c05d6f75b9129154d742215808a154813e5d24553154808a21597420d78cca591844a7a0cbda7a04eb73ada6664af4eb7332835e83e455302288565d08cca0d7974a00f813e154a18a429a6ea3adac19862c42284ccdee082574b92ca199154d74299985513addd9a3718bea77e8eb61259749840c1da7065f832df8d0972ae3be48953b707993b5641c0269354eb76e88eb66cd58f72df8d1525ac96a23f57b307b81ce72a5757b0fab215cfd8f612598714ced33a07b97b26bf533b5ec9a4d447cfa25d54857201a102022a5362fc88569c18b665cfa3e22c58b3a9694ff701b9f81215e536447a1020d58cae3fda7969ba88553fde3e22cc8e8e5cf806e4ce8442a8c8856641a38e3fd612f3258c92047511f4479b03840913775ba705447d11e4f1845244d511f840808a94d8bf20d58c9637b8c667ae99024478c11371cdb2371a0014f1db024f1577ba538b9687250ab5de90a96a6c4726ad53c74f19a9970adb567058a2a70a6103201904d83ee222aa94553429855240853b707c9a4d4ead3aa3ef93b57a0e2227a05e0732584495d5cfb650653d74f58fa23ed97552dfcbea2df447f7819c1e11f9ec94e4c52e14a9391838cbe676bddae9d65d97765a899821cc2e13da121805c76e44b600710d820152bc43a7e440cb03294ae2bb9fe32f9843a0df801201da2ce9cd5fdb9899c1d76bcc223cd80b676b5f97765a1217e2e0f675d5f8730baade931504b2e08b8641283d57e0e69a3c25f7f83d9e6a0f75ee7408a6ea6305e97)) (q (ReplayFast.packedGroup 6 0x2d3a572389aa7a9fb8a76884a2c65a48a8a096884629752831d096c144dc74241350bf41f8742896a3862a18aaa8a650a73898e3242950ab11a9e3d429e86e3d2501f3898e3288d8f49406c19280d8869405d9b67c44ff711c9f113f2cada97d4fb3157852a5564f7b38c9c0695144233e384213bcdc6e11c9f193a7e5a67f34e4389a95c5371e3428cf97890d2cb520d24d9733b8cfa59f4d6f671a50d34fd5b288b95a1142ce961424c5ba468c59320cceea41450b854828e1424c5b526868e5294c5752194a9304d58a304963930cd4e61a394e919bc66e58e4c131a395ad301dc4e0779b25213c1f207581e668e47eb04f84f280747cf33b9aed1d3c1e607c9a491b3e166a9246b385c812d19bd58a34f944d198c76256945a7685a59d167cceea0b45539619a1914ece82198450f09995825118d3e587450b1838671131cd3a7e744c31be9465108cceaa9d441b1d8868e8a443833c58e7e19b86b10d2cb5657d420f2af8e3207bcb528b541db07681ee68e412f2d4a949032c0ca5524127557963e34e9611032d5ee57995ea0e095dd031cb5238c8abe36540b32afaa41000c002022c42202c808a03180ca049812e301a0d5049c42202c84f294d80c6022a62e032c42202c80c602a80ca3cda0d62e78b829c288060d68126083874e406850a429420f10880b203180aa0328f362018c11049c0c610880b202a80ca3cd88064068fc9032c126201842202c80c66eb834a13ca5365f4a7061419c92675901a5e987ce03290bd049c0b210884f294d80c60228bf202aa7368a28b9e0d6850635b880639080c710880b202284c203180b2108812e02240c7031812620193b64084127106842210e808a2fc80c604980b202a88065f4820e38189f23458b96330a95a0f7441b10680c7022842202c80c6130c43604bdc5a94d40c7031880604b44bb6b897b1031c08a10880b20318c967168b7e201812602a835a0838e069e589f227d884e13084ba3458ade2e5a3fe0f744bb2df8d162e5938e67896d1083c42202c808a919821104bd3b61fa9351031c126108808a031812602c880604ba0ee6a8a316aaa922504bc806108808a10e9aa204b8b7e89f412f0228b7e108835a4448dc64ae938d049c0b210884f208380b2108850e141812604b912a0d6808a12e84562f68dee7ae8d6e5f444bb44a84220d6808a2fc97d24af8e9904bc42202c850e141ab36049812e4eda8024f94127108812602c412f10880b213c820e0658162141835a022812e35b8bf2a43412f10880b213c820e04b81265f4420f10da53504bc42202c8506143ab36049818e04b84563bfa70694aa40e489412f0e984f279da535049c5061ff40b302c8126108812e67684ba083a11e5f4420f10880b2049812e6898c320278f36676820e7e244bb10880b2049812e6898c2e676820e9a084ba5d396ca14e941112eda2630c809e3cd9f7e75d412f02c812610884ba04b88065f4a11e10f8436abf8c32aa9412f02c842210da5360228422083812602c812e12e9646027843e7df835a3329742641a19912ec12e083808a37784ba201885640844bb022812e3778eb610880b210f812610d97ae30b820e0d6a3f28ffa47a215a11e169a89e1db98c104bc12e106c80644a412f022842204980b2031c0c62019135031c43610f8cbe30b812e5eb40b3405820e04980c602c84c612e8422408841a50144c74059411106dd9613141d32e093e102cc0c63208422022820e04984ba9999016591835a4a093ba1318cca15498321068c222f68f369d69a2e1b38e9e02ca44a3bc9c8d031c4ba049820e108835a0228c2e9c383d600c80c698c8c561678dde074939e408841a2fca455167d01642a40c7108812612ea70e083808a3168dd6377a0f60748f7a16780c63564f7b89593c5316c12612e842230b83d600ca70e0228cbe0d68d8e3628c5a2df8fb1315ccbe362941237781d112ec20e40584ba3159022a269411315c4ba405820e315880699993d9315c4ba5919016049820e108835a022911e4ee8c961318e066308cca2df87f68798f0a90c8d1629e8a7e24ba78112ed016049820e108835a0228cbe30b88064f690224ea8d9e3758dde3ada6da167980a94d8bf28c88d1624084b9167c126083901d12ed7b612e83e223492de8d89e623eb93f1049c126201912a92c97d1049c42208381261678f7a3158ff632b57432dfa1e68584ff75d0809eacd8e8e13b8ff694d574302784f666aa0f65d1a535315c4223de809e167812693483da30c8ff63154f7b32097420838f7a40598c15d0c59e320a922049820e40593c74069281167c08a108835a08393c6167974259188062df843694d8cca13ba1e690098115d0c43613da535167c42202283ae0d6880616796464e3a705167cb7e16753c708393c620190165d0ab366305743405808a108835a08383ae4f1964620184ee94d8bf264098c14f1cc82201820e0228dde35881d26304c832018c5b08390164f641270838422) (ReplayFast.packedGroup 6 0x31454f036854d183c742ac8872e1838e2618aa17686894e9183e55a153c54e537429f050874253b423b2bb828e08e858e3a5a14e8c586760378f35067c79a050c156050829e067914e0bb91c214a95650a7c14205587ae067c7421918143028829e188860e050a16a1cb8342b0fa7fe4e993f1050cc1a2bb907e0a18f163e48b4e0d0a26e8ba9fb286ba3c6467919a4d3874a4d8822e093862a0258e868cc8ab6012819e84b82724619192050935e3c189a2317812a3a28e924d6a36e24f460f18386230a781561cb86228b7a26e923ac3e85a874a1b781621a4a7fe3c58b4e0328ac61ac985e26b961288b96091accd3e56a4693b16916a0d591e647f869294346230a7833e8c08845183e73a0a7c6229ff87425b0815618387423f880a25728aca39f94323c58f922d3872e8f0a30256495461a9875e4528dc60a78271194c6ea7684623183872e18887425b08f163e4a26e85a874a371918657286b257046231838f163e48b4e1cb8742188a2de85aa26e92393ba1d28dc6461919285c812a2dc93aa04b97a226b97b9188d5c21cb943245495c9183c0a218386523e48aee0a18f162d3872e86ba3c689ba2ea093862a188874a1b7809684b8f0639e8f5e461a1726dcaa49194d282183cf922d381564f982862bba2de86ba3c68eb860e188874289ba48eb0f86de49d9f6a943929649e92b64ac86528d453e7028874250c8c1a5648e862b38c1a484920a3c58f922d3872e8c095461d7a33e09c9186462899a85c90827d7aa4a1a78e26339951e325a09237fa2ea81ca19e5eb81821b686224f953f3aae93694f9c36e95e53e303e98a10fadaaa6a383ea6bd53db8e9a72a7b353b7543832e4dc538f538832e4d1526366c99893eec9f23808e06319a36d1f1e8b299e960697595ed0a7d1862668c3e85caaa238240a30a78742028950a0cc95cd0a7c0a258c829eb0f80a21f1854655847c71d080a2573450b45a83910a7c7424eb80a31d092621f18fba3e4829e028850a4d9962e0c1a16a5405277867a8ca88c47c70a787c614292634e3829d142caee055a1a2142862a64c87ee3f94fc750e942650da1ea50f4ecb3f193451f1cfba3e4829e1cb938e0a38eca0cc8342893927649887561f180c653f9362ab9955549de16a5414ecb0a78fba4e38742893828e3e48b4e57291d285aab2249da23a3b296694e3c7428f052632d383423c58e7e88ba65e4d8a23a57751533c58f929f480c53f1c1aa4d74fbb0a781563ee833285a950d3eec1563ecc742574464705595d10a7c1560a798ee3f186460cf94460cc9502b0f8fb1191cb4e1cb915233b8f96459a18e3ee8342550934e8c08645454cf162d3872e860918685c8cee3e54fc70558fc658d514f0d093713f1c55e0a747af0cf945118fc332543429f1d095c6055a7065748f160a78b4e1cb959233baa4a459a18e85e94ed0a7d5d25718f162d3872e33baa4a459a18e56492628e4829e56fa43e551429f1cb8b4e33baa4a45d812a459a18e3c592628e48b4e881943256d95be5518ace453a5ea5c3425b9c99501055c25a3a3829e055863e2bb8fc6a8c87ae3f3aada858862a749a3a2a09915d3f1c1560a78332157950118fc15618f829d066c33e5114157096829e3f191523a382869f78aee1ee834286b824e18a8f064e3919a06681554e3ec5a4ed51533a38fce856862aab64fc7096829e9ceacbe0cfa3024544e4b0cf94490a7c7420a7460b542832e4db429f182829e0968aeea8c8e8e3f3aada858862a1eb9d268e8920a45747af0078022457460b0a78e4a0a38ea61828fc62bbab22868850a99a860e1eb9626392829e2bb828e3a98f0618aa1ad392ce4a4e353c714c85565a853bb2ada6ed392d20a182ab220968e8e0a78aee63f8612041abd68f9828a188a4e1184ce8e9b78e4a9bd460b0a782860968aee3a387aa8758322685a11a184860a3c1a4be76853b745aa2de2e48ba232a429f1d0829d4ead79e0e3539f2c68a8a976429f4898fc6b2f829e4e3d5c6155951d0a7c7420a79225189ce5a2b7a14d0a7c29e1894fc73f195c94b7e58a50792bb0ce933d189c7421894e570ca8b7254089c253c46270968e8e4ae8e4a3958626482a6de4898e8eaeea1d63ba97ad4aec25a44d92ba571853255152bb09692261e98f223a382ee8ef96622a2a70144dcfce8fc4fc73ac8fc5096c25a58e8fc709691363f1a13a0e84fc709691363f190e314a95613f1d2ba44d825a1d090e23f183060cf945d4aed136096839144dc25a42fc742573425b44d90be0968742438852a5575137096874257250bf09687425728f770cc9505096c25a84e8f760cc90be14a94e142fd1363dd8332096874289c94ea1a6a6e647791e21cba25a42f8aaa53d8cfaa0ba24a53f4f771d091363dd425b09687421e690e22bfc33e211c52a509479b1d09225096d28244d87421cb921248294320c194ee1ea879a5648afe3fb825a3398cfa56e89f28b1a37a084425b1a98e821ea920a4848aca))))) (q (q (q (ReplayFast.packedGroup 6 0x50f89b274e44232d881968daa9422c48b3635f42977d79635055c77e1898b4e5198b5a0559502539950e50794f61cf8ace26ea50a10841574b7877e18994662d68b1a2c58ade3a58f06ae39c8e0558f4eabaa2ba0a586eaa33978e81d80faa574f4f0ca94461559421055c34e2b781565be8f4e87d832a50a944633b92915bec022203a8f2297483b20e96faabe94a55bec83a3f58e6a3d28e32abe9fd2ac497c230c483b88594a6a3e872e39a8f4a2ad8e325be97ea5ef883aaa3a2ee08bab1268d903120ecb4e36094862728b7243fa17220e57eb1de9fa2ac497c31a390315efd7be5bed33e53996fa53a57bf4e3875a40c4ff354d950a58e95ae5588ff257a57bb2ad8b4e38c97b63c58e7e589a34288982724618c5e28b888a95a57b757b9d2258146af1ab943955cd58655c958e55d8aca39f8f16a1943ff1ad868650b43e779c83e60fe83fe77d9af2abd9fc15ecc6a255a86ba56a46a31a186a256155d7881a5ea57557af652943919ce5ba96f829619c578b68d978a5f957a78e999da7b357a32d6ac015e7cace99b482b20a89ee7c9527720a92755e5d4e68e7941d5e4ce5a62f578f065a58d5e2d5a627095954b3d44650b92ce50d578750a945209f942d52ec32a52e5783278a7c15b1c9c2a834c77511a97250845df1af86b65b145b331daa6910cc5c610c85de16c9ccd5dfcb8e2e78bba2eaac555ddcb468ea577379a83d15d3e5e253c574b2b7a21d057c75e0574907241a2255bece362d38e821a396f95d1e21618256fb07ea5055b7c112a379cea0b356d331daa814c8d3223c256a338ca2255a5d56a1d894e559fc0eab0c4103285a2b62b8804a7298102094a27959adcd246f566327aa1b1596cefe59d972a59b53ab2b993a9594ce922b9aa653e8c6baa59439b0e696523e896414fccaee4fc8efe3c0aaf642656533ed8399591ca82a69562739f8e32a79a3413fccff22b44fc726c8fc5582ce368bc498b0ce944d21bc98a263886e84855f703f820208489e29da51a75459532549a89654844131dd92dd0fac3ea1049d852afcabe46955a339f8f8a93f555737b83ed550e2228e054db6d9944d533ce7e3c58f8a38ca83a93a50870ca94251a7c69e1d790868cf54ab1a7875e420918a8d054a74da832e5415487540947b0cb9365272c9b2272935d501eb0258e8fb658b441b2b2832a514942e106944d45fd47a9c74dc79e6a46d259c28e2d98ea691299090ecdfb20958dc62b8858e45f89668b3863259483b29d3499f190899e18e4fb3185a8562974f5f0588196501499f185abd1189c76e163866a3d780ca2678a1639686263ec92b618d548372f97bd519cadea5453030a39301518c76e8a153a7533a15e4e9545f742899a08454072e39cd5161c0ca1614fb31dca15e8c6a8423ec83c2821a4868ce845e591a1c14fbd6963eb93ed4fce6d25ca82cd4f9caee8dda66a0a397c2ad68e968688036006804608993025b7862a0f5510f2b8910e88fa5fd164c286867aae6164a8ca0b38dc688c53bb0d8835618d539f4e78fae4e78f925e445531e28551334c01200a8c610c5c2860c5a81233453ab3a4a30d4e9d3a65df8fc25dd53a73ed8fae5dc539f5e58f9a5e34e2f8fc8c96abf8bfa0e19a0a00483de9e74e2b28596f9349d7865e04d2353694d1310c9c2310a501346e3729188d263488e2e38a8d19169c7aa16946cf1b3a3914e0c78a953939e95552bb0eb84f69f345a729d85a694749a7269ac514adc43a83852b323baa3505ac1ca05a529731d9a5d073c1ce9f246b312986b11a4cc0a1a44fff0328ffd4a0c32a4ae453b1a98539315d48231540c73e280c5083cf8a083527b9d49fe1176c1c66bf4433176843132ec42e32e52772b997e9453c0caa06514b032a85d433c4f67e150bf3a29c893ecc0ca86f4f5f032a1b53cdc0ca91a4f2f032a0d118ec0ca18e4643032864118dc0ca18d463303286311d1c0ca1d14d4f2ee8d4d39ec0ca68c4dc7032a86135cc0ca3cb4d3f0328d71318cc620974bc700ea80920bea5220b41e3078a7b5028c0a2a3d465f032865d286ca227ab440b1029f3d24fc06a73948470329a111e6cf2a433474317a99651ace7ae6dc46933688bc5191c3e66ba462b3a4a851188c0ca92e43b303283b1183c3e2518454f3ed9895142e53266943a30ff8a190a7cf263d38f05055cf2a91641433279af9022cf8602240cb05580ca0509641032c1420a783a2050829e0e481560a7850a050963a0bb854e1cb91c28b7a7feaaca48e89b80ca05696161d2a689142c29e0509246490850a153c29e05093810a7c14242f423b8db9da1067c28685241430558142067950e0cc81563ec819f0a783320a7819e05080a241f87423e4ab22474921248295ca2bb9fb2570854e564a1a299a862a08e454f2ad8a123c58f922d38e8685e876291182724619192216899a317812a95b95b699e888256f8a329c4822ea5e429f0678f920508b4e028829e1d0872eac8860e541854e53f965a) (ReplayFast.packedGroup 6 0x5e5495f032872e2ad8b4e7d791766c5825a04a8ac2990a5ea8818fc523edd0a259451f5008bda257450f0a5a88a0d98f4a1dbab5e86187f239a8ada3b5850e58f97b627ca9e2563953aa6da8c1143c296b24872e0d98f4a1dba186ad78ada39aab8e0a38ab607b9f5e08b91728fba3e6a80a2ee43d83765cda60e37684be143953e5578fa2544450f5e3851d0a5e16aad792de0a5a88e0d98f4a2ad8b4e143ab124eda4fa38f873e07b9f5e08b9176868812a43794a6990a21a02c888a53c832e4d5450f0a5a88e0d9a4da23e42970a592dd0edc50e58b42970d98f4a0a587863d58ada39a828e26383b6642a1423a98b4eac487f25cd8a3645daa7e5214a372ad90de28d822e0b398ba1424adb38c8e3e56142970d98f4a2adab124ed8e3e1cf829607b916608ba18e8688fde529a7ba8d0498f0d98f4a1dbab124b79376a6d8e3e861836a39aa8be529429738f873ea9f8295259d63e57f812658486af3c58d410d9eb5e028e16a028415704fa4328288b3d028c98e8c880a2259876ea2381562d387f20d98d122ac8adaa16a89e168a75635f8b5a7db9d8e6c58a9a1af8e7e3c5941e50986ae1d98271180cdf208443671db87f21cb83660a38ae299a82d6908822e681866a15d94a6ac493b638d9f5e41e8601263c98e02889661dba88e0558b4e1fc872e7db9d8e6c58a9a2b286be39f8f1645f941e49a9f5e30f916691fa18ea869425263c76e259828e0edac4a9f58ae299aab8e028a88e0558a1620087f259f82d6908872e094898e768a53aac486fa1ba804a8ae866a12b846210f8bbe60a8a462928c01263cae2908a4fa0a383b6ae38b4e3398df23768dea9719eba91f844a8dba44eb008b12529ab124ed938e38daa4a12fa2264599c5a1d990c6263933e53c94faa3b94f5333e322a6c4a9b7db9d8e6c5873e5824967028a88e055876e25987f21cb8a9a3638e563338cfa5eb4e5727ca9be598820a8de80960484d8f3398ccf2d39f6e9a89d8e2b2aa4a45c90f63e89b152a6c0a2259876ea23a9b6b2487f22609da2272c28e9988ae2a6da7d6ae38a1637c8dda37aa79645889ca074820a6ef978e9f9a0d618349cbb12ab8e8dba3866efa50e3aaa7e6643a4f5260cae2908828eae38a1679986ea5cd916219a8a9a116969d259c0a2a23815623ed4a6ac493764ed873e23e410390c8b3d028e16a040815602844231868fb10a8d532155962d040c1020559f6e2b2825a33b89661088b4e1dba8fa2008fde2d98ea63c8a9820a88a8a2b6a85aa27a0b226085a20d38e565759e8a10d90fe6bba17236342a30558966108876e2008fde3c88ea6ae3a8fa0409f6e096917a27282a2395a3223018b1a3338a5e81d908e9ec9e89395e982347872e2b28cee2d39da268582020828c82043899a57590fe441a17244ea9a9363d42a512944650e873e3ea49831db83b626087f1108c102108825919cce5650d42a345e8ea62d9ab8e2d6867274aa8e2363a0ea6cc8b8ab128bc60a84d8f2d6917aa608ea6423a49674aa8e2844989a3634d7f8ec91c5344e3223018b162c68cce297908e7a2a06e089a2baa674ccfa38a756af7a2ba4658729301e32244249cb0d38b5a45eaa4e500a5c6a7da5be96e8bbe82682f23328729260e60a2858b5a8978cce363497b2d6a9f5259c1024b748fb38d86ba8bc43b3301a042808a03a5229c4d040c3b293e876e0a383b22b8a66aae3a7d628588fa2d98ea6729990a850a98240ea0de260897a04082f605397361fc48fb05598050ecc156601876eae3828eb1283b22b88a162d98ea6259a2b69d0990a520a98236090ce40e88fa2948fca0d390e676848fb9d586279719da1055ecd685aa3960554423155a6a1055c15623e84220558ade1899486556a66a149952d189c1561088cee18989ca1cf8d1214c9565344cb4ea92916645da18e04aa156881954aa22938d272c53254f43bf33b9ae61cf83be6ac4423055842223ed50214c94e1108c25a055862633b9ae61cf9d8e0efcb4ea929166863a15642141573a5877e055828e19e83a635f8626055842223e8e46389877e3a5828e19e83be72fa78aae38d12a4e8b6251eab12a72916627293b60cb9d3a4d74d13189877eae381560a3a78a72f8e9619e84223918e522ef83a6987834e1179da123ec28e9e28e521dfab8e72f8e462ef8e9619e83a698793022b78a161fca88a0b591621ba86ee1bc8caa292a38605e88fa3448b3e5f789fa7c599ea629830a53744231df8e96055828e19e83a61088d7f540855653744231df81560a39cbe3a5867a0e98ade3c18f4e49ea78a4c08626108ab1235f8cee33e95f93d3e08a96b4d7f0d386524a444231df828e72fab8e1fca88a45886ea32a817a2f68422983995a64585ea0c29c8611d9c79108d5821559515055c77eae386262d381563898d7e54094e650791e2a728ace45d812a4b7979e39589b210894f935fd2de0558e261dfab8e1898b4e0ca942a46f9452511a9ca459917604aa20650d8422)) (q (ReplayFast.packedGroup 6 0x4af8022011803e00c8f9eb2c9d224b649831d5a341241c9d60588d5e04580c22608d1e1f887664af8bb22e38e6220386e6493a02e230875624149d71519235257c34246d48870588022011803e00c81920c1925d1f8c0c21f885464c147e3030acaa03081626f5819249647d71f681621f889d67ae8d1e31891f2204a4a61d98116008804600f803248486e6491a7fa4938e7e1d587d62af47e3045921204581622048c0228d47db030923d1d9cb462d392f91b9c0c2008804600f8032491923e38ca7f9045d2461b9811633b9235045cbaa00f8bba04580c21b987da2e38d0a1f88fde3d784662ec8e6200887667c3a60e11b8386032a00d1d9c1162ea8bba03086e61f68b8e34287e23f78f5e47c85321d947e32ec80c22e38e622ea803e818928a0329e96257476703092f24c1411704586e749187da2ec8b8e2ee87661b996923f5a8991b9c16220586e69fc91f214b919d1b9c7ba1f88c622a6919e0be86e51f8d21a2ea8b8e34587e23d2989e48847e3030880e4bd92e61f891b11d9d2461f680c205888128e8a7962648d1e47ca8ca32d82a23d2924e48f91e29d192022848ab6230876646fa446589a792221921932dde663444c8f05888162049e5a32347db2ec80c22e38baa2ee8b9e3e1a77232d930e4c282771f6827532dc0c2058880e2058baa2048b8e3eb8f924bd93064c4a59644ca4a646c92d24b98d161f8c1529ef47db5a4a8991b9c33ab37440f1f687e27e340c31038baa2e38d4234386e67e480ca03046e71b9803e1038baa2e38d423438c8e008ab3ab318385030c0c205886e61038d424769e4a32dac8e2ec977e491924e47e91e20a8827e4804cb71b98d421038baa2e38d0e058803e5c08cb5350c6e603081622769eba1038baa2e78bba00880463ad978e8578d891b9d21203081621b98812300c86aa0a46e7484840e1b9a7063f98b8e2ea8d06b2380c2058880e008804600f803248d9222493924626e8cea8c18f1680a89e215a921a47a8ac6881881e61790fe9fe920285ca0ca98146e71b9a7deb3346e7b299211103c81205880c2264a3a2a32a74646f8c02204816203089928e88b620088b9e2e380329de8aee0f792123f6a7da799880203298aa1b986e20e18d1238a9322b30840e47a4d132ea8b8e3458c8d300c81205880c20cdc9928e8a8caa0a41ab2b1a5e5030cc0246f919e030833648440c32e380c22ea8d0a2ea803e06a8cb71198c8d1e2c77696d41ab058a53a06a878a9674117467856248d40c330080c235392dd030c03e05888162ea881211980c2819a79a32d8995030cbaa00f84661dd8c8e2ea803e1198fda8578c020088b9e2e3914a0e180c23258e2e917a3b5030d1f230081620088b9e00c81160f59a9234489de37b80c1344c0322e783d60088c020459eba93999ae030c3ee0304cb73778c8f0088b8e6ee9da20328385300cc02885a539300cc024674c77a94893a2758d09318c1622758d667ae47df1f78089300c3424844a9b0588dc6275a06528dd212467856e48d41370c2813524dc8ea8398935272c6be38d9155263c9b68c245fb3c58e3a2ad8b46461918a317a17243d975a17e8f4504bd0d285ba18e45c812d19ec99a38c8a128908a2e0ab888243b465f43e90fe863a17204bcf168d0a9c204b453b0a3990a4b186790e2cae204484568c8a962966976aa4d88d28f79a62292968d0b0c65e14ea29e08b838a30f9b0e0b0498b2d3a879260e9de3f849673a0a20d168c5a2199495fb28846e1289f111e1e16aab146730cc956d19bc67a1b68675199e03236d8dc281345a336b8dca80f43bf0c792dd0edc46e6d28a2a6f042a30a58f86b2442970a582a285a83be16883be0eda15ea7ba88e0a882963d2958a0d9963a58ca88a8f995ea08ba3d5168e9969c743bf0a583b6857a9eea2382a2168a88a562963a54d96320da86baa6d83bd168c29685aa71d0efccb23b69de90edc29685aa71e0a8876e0a5828ea22ab5eae383b6a65a66a8f9abd63d2958ab24a89e663963a49195ea3f785a2318a896a8896010edeb5ea6d8296b2483b63f683be3d2958a39a963a54d836a38ea8bd0efc2a2b2483b63f6876e1fcab5ea6d8296260958a58e953627286ba64543b70a5963215595350d9cf4a0998e6a19b42a30a5936e26297460a5c29602c876e4fda5de0e64297a7480b385a80b2a2380b21e187f20d980b2857a9ee39a9c8e3d28adaa6082a21e182962ad8b4e1cbab8e0ed8cee3d0917645c812a43790f6990a2065e5966a8869b167db899a26c86720ca881a31d943e043a45232388d10a8c0b20a587868e5a88a0a38ea60d98f4aa7ba98239a8ada1fc97360a88cb6041a3e6837998e199ab450a8e9b60a88cb299190aa7c140b31db87f20ef876e14382960d98f4a2d3872e032a5de2b69d8e7d791766c58a9a7db812a4378ac21ae80b2990a21a9a8888a206a54250d43bf0d98f4a0a5850e9c880ca0ef8e3e6c543bf032872e7639f5e257917609684b643783be) (ReplayFast.packedGroup 4 0x30e3e6041803e00ca4e20f78b82a9b404712a9d9d00fc0220098cd100cc452a9c8445008d1ce00c802220483360584033008881205888169658992a3281c601187da00c8a7249440232e380c2473802200f8baa341804648d92464888cea3fb8115008c022030978205841171f680320308b9e2e38ca25ada055011d2460a887da2b280322ea8b8e480803e3459222011923626ea5ea43f910243da9f28a891fa47a80ca04591be1a99ea9045c7da00c80223b38256906a3e646740472d387da2b280320588c8e26689e62dc919e43f833a9068ece46f403f008816220388162ea8b8e2d68c7500cc0c248f80322ea8bb22ee8b9e2e3a7724c28f860308bb22ee8b8e09d92bd00ccfae1f64023045921200891f200c923603081163fb8b8e1f58baa341924600891f24af8bb2398816220586e6818856e36e8cea81691ae8daa92d00cc162204899235391a1008c0c204592be00887e2275895e2219bd5008c9d61f581620088332495834246b81926f5402327587e22b2876603081164af816220589067aea796b01899a2dc90fa8638982008803238cac8500cc0c204592be1d98aca7ae899a2dc910243d8ed200c9d22a6092a100ce9824a640230308116))) (ReplayFast.packedGroup 0 0x2f00b80de00f82cd)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,67205180),(2,28367464461),(3,25953396395),(8,195),(11,24199373447),(12,12392232200840),(17,4185333081423762445),(23,4582072756907572776),(24,28369841842),(32,7508385767961233),(34,49349180),(38,8670640303837831),(40,7507558723027069),(44,25952059517),(46,8984614882062993),(48,3284965695616004753),(49,4477021452531768),(50,96949),(53,9293627408785417),(54,14661586334353),(59,52769415),(60,8177644760814215),(64,4511425704490522266),(73,8953900635320431),(74,220001),(75,6149709288718004821),(77,1839688223725199375),(80,9024338374513288),(85,4006951485453448335),(87,1182883606523209866769),(90,2678965453724169),(102,32252158017),(103,7613181493591705),(104,3970641080187719812),(105,34290114223),(106,47278234185),(109,7259960828305030),(110,14179607584911),(111,6697561039654559),(115,3699725372759565),(116,62246604),(118,9776440549896),(120,1140243048065592723511817),(123,1182883855357919393812),(131,4477021452531732),(134,16386966265969),(138,12252775786643),(142,2236405609478796953762),(143,14315832778760),(146,3843905110712587398),(150,32253751408),(153,28501422229),(154,55399466),(156,1182883749942779748414),(159,1182883854808692582943),(164,41756302),(165,50687616),(166,6838846670838916),(167,1178142607516856808198818),(168,98999),(172,11702210941977),(176,70072839087261443045707586332966793750),(179,40183944),(182,31869474987),(184,3947873819172879),(192,4477016615448117),(193,13213634720287),(197,479652297668765389659115652),(198,25543128214),(199,25543128206),(200,25543126158),(201,13078081645710),(210,28507699805),(211,63036108),(217,8740318758383740),(221,24203315844),(222,30648914085),(223,30645766788),(224,2292234984643134005),(225,30648912516),(226,4331633080873865881),(227,55617612),(228,37812289),(229,10351222040580135),(230,66707585),(231,20217633197577),(232,4229835351150095),(236,302629080083511916634000338953),(237,3536813637321914892),(239,13077410029710),(242,1144975072032787807147140),(243,12530342776454),(244,15829952975015),(245,15828877659782),(246,15829951401606),(247,15829952974470),(249,8597378606067753),(250,9018628735303721),(251,15965241806889),(255,12527360829993),(256,4258020139957767689),(258,1034912703361480397316),(259,31724722241),(260,25954168976),(261,8460567282032842),(262,8949357888170527),(264,7614488510817957),(268,6626916070095413),(281,31452649098),(287,8175716446294076),(288,31724754084),(290,11565311006345),(291,14318928742480),(299,16247773808693),(302,4186672297880359484),(303,8601367571130415),(304,2051559162755627177626),(305,4294120613946617903),(306,20217232912935),(309,39487557135),(310,8600951750422569),(312,1108825956161721212425),(313,34558300883),(314,20218434833935),(322,32793774196),(323,8950117971591293),(327,8460567130219145),(328,67239617),(334,4638157954646625433),(336,13766483842697),(339,12956454058774605),(340,6839054574894724),(345,14525090048060),(350,32274502821),(351,21043474884659),(352,16035841395349),(353,33604332179),(354,21043474884114),(356,4582108421106772113),(359,1182847685616844435511),(360,8390129546748524),(361,66943135),(362,16654588274322),(364,17142199964296),(368,16792832002101),(369,6626916070092853),(371,16791486146613),(374,50409489),(375,4473985938608384537),(380,1894190602793263113),(382,6904026972941494837),(384,17693314196104),(385,5552700029469479444),(386,41492604),(387,16317701770281),(388,8989156681539234),(391,32931145365),(392,8742382893098132),(393,8742593077793956),(394,8776811895941287),(396,24340154516),(397,32796664996),(398,32796664980),(399,34132786241),(400,32796657812),(401,31718396455),(404,31725020836),(407,6365882070831788629),(408,8456773321129503),(409,8390129546748520),(410,25549431974),(411,16930406485142),(412,25817016351),(414,421482916497731359020322951705),(415,15898807721622),(416,3465179634828864040),(420,2274043979364588584),(423,2310320021797884441),(424,17066604391977),(427,4512343807008333),(428,30646262292),(433,12527377613369),(435,605636533839076942442031),(453,25550742698),(454,529828845200978394488836),(455,17279518606507),(456,2310066133483815787679),(464,11702205966885),(465,98493),(467,35680273),(481,32260284481),(482,15212957750431),(486,4241209726852490394),(487,34273584281),(491,34131213377),(492,34273579167),(497,1664618355243594619596879),(499,8313700581958169),(503,49349185),(505,7050091124772889),(506,14179207298191),(510,8953905203739836),(514,539329297475363698656260),(520,11406618723912196),(521,16524539415082),(522,8775573466075793),(523,2236315538518929937058),(526,617725273729279222454747261),(527,8848352762501812),(529,13010573013649),(530,14595962014340),(531,37294097),(532,15696547383940),(533,14318921349137),(538,14252498304657),(539,2347067285604872574606),(541,8671741968469127),(542,15833181032070),(550,181065),(551,5911824375046506504),(553,1135521170724745883233412),(554,600791126498393804704948886),(558,16524806543015),(560,8744182537296),(564,15970888681608),(567,28628561032),(572,16592989691590),(574,615307366947691074417893396),(575,27702433451),(580,5984586550283639364),(589,2171499380150898100378),(591,4439366594592057993),(594,31730014916),(598,22967089927241),(600,50686639),(601,13237654147854391),(602,14389804357263),(603,2273262788112292355734),(604,2272956331818946997391),(606,16317308578509),(607,2310156276534588028047),(608,13449174320448047),(609,16383207118022),(610,2310320030264369214),(611,5911824787363367944),(613,16383071587470),(615,8599858832560276),(617,7444458927821200973),(618,308833240240205019025142002838),(625,16520107335761),(626,2256100637990218265),(627,17209454072986),(640,4758337232223605254),(646,2273100658525167760019),(649,39489129993),(651,11970670340647492),(652,11969020535539732),(655,16868810259109),(660,32805067465),(661,7755433906367141),(662,16797136153241),(663,16796599290004),(664,16797136160916),(667,4512337624334895),(669,66968735),(686,1182847721010468524564),(687,4477021459098168),(688,2310320025827830297),(692,13238136257932841),(694,17066622249557),(703,45690945),(705,15102491771835418),(720,6886012573481468463),(733,12674635349135400),(734,13690644608068105),(735,34425133797),(753,2162420405603340223627),(756,12674084645129765),(769,15147331840165),(772,17066905106489),(774,33468279455),(775,8740317004098064),(778,8953355317632171),(780,6415946464129566),(781,8142874722520726),(784,2310108442325455416),(788,2165640512876349956),(789,8738942892453945),(790,6415945659642425),(791,213845),(794,24200643124),(800,16239841043000),(809,8988538889667240),(811,66683009),(812,17074703667368),(814,7641972874761),(819,8495679031822993),(838,252102457800716880452847365293090),(840,17488072999448),(841,17488080339508),(842,8953350879502959),(847,1182734944520764905563272),(850,2309344500498018405508),(853,298876484633130354230061245060),(854,25811300496),(859,24203823160),(860,58556597),(862,66965167),(868,17487022103726),(869,8458289313798686),(883,16386965439089),(899,24472538767),(904,17212950832818),(906,17208511928986),(907,2365677321927311580329),(912,8953350884220480),(914,33325903937),(922,33350330548),(925,11759150178275854),(926,32945579709),(934,4620674625356528802),(935,620105494534354737947531320),(936,34421688448),(939,50690207),(946,5604229980380176),(956,17624174493806),(958,4602449397242234018),(959,34425137384),(963,26757124263),(969,33081648821),(971,17693852422845),(973,34273585818),(976,13378874294458428),(978,55673428),(979,2301023610705018198696),(981,34290893502),(982,24199063569),(985,50686623),(988,17626477227246),(989,33327476801),(990,4620286970180203093),(991,34426707103),(992,17557085609150),(997,6849948453312692796),(1006,1211226807232061782967441),(1010,16798344123028),(1020,2291005560377379979388),(1021,9023439901874189),(1022,16243340901388),(1023,16798201504936),(1025,63012993),(1026,4259153206194049189),(1027,207625),(1029,9023439911321708),(1030,14252496207505),(1031,3699754734366028405),(1032,17068237849104),(1035,207631),(1036,24465402911),(1037,30651271829),(1039,215833),(1040,207649),(1041,524607676662008246438916),(1042,15760158970023),(1043,65110145),(1046,4402950633113561660),(1048,10736186664427529),(1050,13353362459780),(1051,16317441463973),(1052,204595),(1053,215861),(1055,47526547),(1056,215863),(1059,24199113355),(1060,204607),(1062,64828040),(1063,32125832847),(1064,4638477367076555926),(1065,3699754737050382965),(1067,33750622413),(1068,207685),(1069,208709),(1070,215881),(1071,34425136853),(1072,213837),(1073,211791),(1074,217935),(1075,32122949799),(1077,4477021452532756),(1078,2310249450925222420),(1079,219989),(1080,45676609),(1081,24203315861),(1082,9019453372170293),(1083,298847063504384990979989998614),(1084,208745),(1085,215929),(1091,1007656661589826486215818),(1092,32275028708),(1093,24199113351),(1094,34156437633),(1095,17486997160464),(1096,12709263507476496),(1098,33349009537),(1099,32125834919),(1101,17556950868649),(1102,217969),(1103,28642218644),(1104,199475),(1105,17486999257624),(1107,17075375806653),(1108,4477021452531737),(1109,2256100638004901944),(1111,4602449116047688857),(1112,3843903803834835594),(1114,4492423457056567953),(1115,603204246493442935081223322),(1119,17063676537397),(1120,32935873173),(1129,2291078251702424480296),(1130,33461973640),(1136,12047289496209),(1138,7755225462302373),(1140,25803420191),(1141,34279874207),(1142,27833745041),(1161,50412696),(1162,33743280836),(1163,66928270),(1176,34404386944),(1180,31730724877),(1181,8776811491463825),(1183,34138554932),(1184,41492505),(1185,16377552886319),(1187,8740317007768094),(1189,17625666906281),(1191,8390120671074351),(1196,7226772285383851),(1197,4331668884927631013),(1198,617715976588561605152034466),(1200,22588444689),(1202,8597238734661644),(1203,1135215914273382861929496),(1205,4402843837669613621),(1207,41496720),(1208,25546276491),(1210,16239847032852),(1211,32945055924),(1215,28494047297),(1216,8774196117724825),(1221,8811238468959898),(1223,2300951269983241969800),(1224,4620462900654483636),(1226,6414433836362768),(1227,16312470165130),(1228,31993716387),(1229,8947295232208912),(1230,14318919776273),(1245,22590070824),(1247,2291726768533710060560),(1248,7507628783386257),(1249,2365369490963500667452),(1251,23395377198),(1252,8777769255250571),(1255,17488080863798),(1257,16518625690164),(1258,8776812700734102),(1259,50409596),(1261,34132795518),(1262,64055971),(1264,17075376610004),(1265,13217537516096),(1269,17487005024814),(1270,4619790953544220713),(1271,16518489919600),(1272,6416017343718021),(1273,4493057603211965073),(1274,16455824417484),(1275,17488074572318),(1276,9024334607764121),(1277,66711681),(1280,63036135),(1281,65134721),(1282,6345164588342293),(1283,34129117712),(1284,17488070902288),(1302,8315766739904565),(1303,5111096610695700),(1304,4620461521558661273),(1306,1173364702467462453088392),(1307,4473915582632194615),(1310,32250060831),(1311,4403829691307292725),(1321,33327489144),(1322,2292234979666317849),(1323,16249118610087),(1324,8177921656443525),(1325,16520094734872),(1326,8739763483875359),(1327,1182624552886484941218436),(1328,31730792461),(1329,23529861774),(1330,13449243309403695),(1331,2292234986791676472),(1332,8953893375766552),(1333,16243065124872),(1334,39919740),(1354,1182883853707167689247),(1360,4620674144320191650),(1365,4349823121664053289),(1372,615307348429100512904772660),(1384,4477021452529684),(1392,55617600),(1405,13836010201733),(1416,16383072353937),(1418,29703875726),(1425,52245128),(1426,17487003451944),(1427,12048903512712),(1428,34425130697),(1430,4620462894199426089),(1431,21381067406),(1435,31182112809),(1437,31182098473),(1439,29035410055),(1442,8601228519961141),(1444,8988677405264034),(1445,6415946465705524),(1448,2292234986791676478),(1449,31859231381),(1451,603204191008669731530019460),(1454,28628558469),(1456,25809723456),(1457,6633810581368920137),(1458,17488077193768),(1460,17625666924713),(1463,7472923701228164),(1466,8777843493670038),(1471,2291726912160638751272),(1473,8813030826404499),(1475,27430826060),(1476,16860340898436),(1477,9023990740877365),(1478,2365677428312044556962),(1479,34135409192),(1480,31730014875),(1481,25811298440),(1482,16860475116169),(1483,16314620021413),(1484,2300968721361735602850),(1485,16930406487702),(1487,28369307708),(1488,2365677322415332754594),(1490,8777498683076265),(1491,7508379984760862),(1492,23381421615636),(1493,25815757456),(1496,13238136269205017),(1499,14042962123316),(1500,4620459457420283545),(1501,4511930544056857),(1502,17074704732872),(1505,614995450013781307562147352),(1506,2217218580915118434836),(1507,6168417304649348),(1508,17139791923381),(1510,7191381600936512),(1511,24206468489241),(1512,16796194539673),(1513,4618101553928142889),(1514,17483251647060),(1516,17066905072169),(1518,2346418480344367147582),(1521,33750620868),(1523,17488096100481),(1524,34156413057),(1525,16040144767620),(1526,17625654309493),(1528,17487022115502),(1529,4511926113561108),(1531,7330603511881781),(1532,4331843912636899470),(1534,16521182108244),(1535,4512337624329775),(1536,24333591173),(1539,33216123572),(1541,8953889882942005),(1543,8706303695344281),(1544,10351222444547111),(1546,4511848055746157739),(1547,32257953857),(1549,31871062737),(1550,16862759955090),(1551,20218439296551),(1552,17549014684826),(1565,58554538),(1572,3500750622851933322),(1578,13010707493521),(1579,16246438725771),(1580,17556413734078),(1581,25813864479),(1582,15828877396617),(1583,17143954774724),(1589,28635902600),(1590,29974153257),(1591,16449638321798),(1593,3807312189445138980),(1596,1182883749393023934526),(1598,58554532),(1600,2365785690349556040866),(1602,17549418646681),(1604,8742248285556901),(1605,31720032312),(1606,27954520585),(1610,31718445064),(1611,16310718505614),(1612,17625670315673),(1613,31197056041),(1615,24203315849),(1616,31320002213),(1617,34404368440),(1622,16243342526526),(1623,31322360469),(1624,34558303981),(1626,32798495860),(1627,28369307661),(1628,30648912521),(1629,11704361568276),(1630,31718404109),(1631,7857392634309132),(1632,12389946041481),(1633,3807664987588292135),(1635,28501420683),(1639,12530343563431),(1640,16241701177868),(1647,4403829828746247221),(1659,31714203156),(1660,16799258138124),(1661,16799272331306),(1662,11702203864084),(1663,4403828438101943850),(1664,8597241712372266),(1665,24203053705),(1666,17625653529225),(1667,24206467446864),(1669,62740111),(1673,15828877659785),(1677,4511926107007508),(1680,16241730285618),(1690,10947106513543),(1694,3392981027888591413),(1696,7327705995700744),(1698,31720024709),(1701,4258095333309968439),(1703,27970065041),(1705,31718404132),(1712,1921998196476869644842),(1716,8777707393747080),(1723,16237696440345),(1733,24200687668),(1734,8178677569393288),(1735,11193036840655887),(1736,17144231334569),(1740,14872049166469),(1742,31856872073),(1744,24199110708),(1747,32252174448),(1760,28501420679),(1767,34409105536),(1771,32122162831),(1774,61962410),(1775,25546016830),(1802,4402422312391178252),(1814,31854513807),(1824,17625669029592),(1834,25815756950),(1837,12530342776485),(1838,156196369766274334317391816496260),(1848,16796192172697),(1858,8606197260308),(1859,7436841672275993),(1861,3753268998083473973),(1864,8811684600393),(1866,33350340276),(1884,14315974336553),(1890,16241731913778),(1891,34132799614),(1892,15969947824776),(1894,31187880040),(1896,61953188),(1898,2365533030954811871908),(1899,2217814681018647007399),(1906,16241730282532),(1909,8601226612861491),(1910,33477200549),(1911,4402210521105330229),(1918,32798492788),(1921,17143540567204),(1924,12392904609957),(1925,27962188427),(1939,4758337235311401481),(1944,2165675696575500297),(1950,9024341583145096),(1952,620176450224264432103019170),(1954,13010166950546),(1962,61962296),(1967,34409108608),(1973,15968196153357),(1975,3392697144118114346),(1976,17625670865049),(1979,16244147783693),(1989,31197055017),(1992,6133853018201734),(1994,16860746704530),(1995,9023997992301106),(1997,16386434642598),(1998,17209580676266),(2000,16790412356147),(2007,26130479638588),(2010,23935404082),(2011,33327493240),(2020,61962404),(2022,33483489973),(2025,8319481065544248),(2027,16248989606456),(2028,33476143769),(2033,8390129521842232),(2038,9023167438026764),(2039,2301041413786298313364),(2049,11636049257102),(2053,16449909118631),(2054,17205417301151),(2074,16654588274325),(2075,31588436629),(2076,49888918),(2077,8599858832296581),(2078,33460399240),(2079,34426707134),(2080,14592735267477),(2082,33480354509),(2083,16383070510219),(2085,13833189533832),(2086,17279518606498),(2087,8744180424269),(2089,4511425704489727115),(2090,4476030912020434056),(2091,51728549),(2093,15147331818117),(2094,17557086395582),(2095,28506688165),(2096,27432946341),(2097,8495820638098089),(2099,32931145381),(2102,8670640303840903),(2105,8354875116201114),(2108,199463),(2109,17625667169945),(2110,14318905096235),(2111,4511953607518947994),(2112,27960615557),(2113,32945591500),(2115,8742248823245992),(2117,27952979976),(2118,34272269471),(2119,67239607),(2121,5316783586016496644),(2122,8177645568496324),(2125,8812271953355915),(2126,66928281),(2127,13238136261078581),(2129,17549015999641),(2131,17143959761079),(2132,29039080084),(2135,66974401),(2138,93855),(2140,213885),(2142,13449243308617247),(2143,8812748686321823),(2145,17139653766809),(2146,14869216960648),(2147,211839),(2148,34426711215),(2149,12428896518041119),(2150,31855302282),(2152,33468265108),(2153,25952075418),(2154,8460287827070629),(2155,33460399252),(2158,17555863730335),(2160,4494221511301360290),(2161,17546997218948),(2162,32274502889),(2163,16797136956052),(2164,16796599294612),(2166,34289608370),(2167,8989294401258658),(2168,603189996239213113677253764),(2169,8777913827689634),(2171,50675350),(2172,17139654553241),(2173,31320002725),(2174,34426666638),(2175,5912916810046411272),(2176,1107159247668909791855770),(2177,24206465349705),(2178,6886012574027243039),(2180,66928278),(2181,50675353),(2182,45664479812),(2183,8777499085729449),(2184,8989020060222626),(2185,2292234987869616190),(2186,13449243309403679),(2188,3500503712831706249),(2190,27017948305),(2193,29712021682),(2194,28635902614),(2195,28636441241),(2196,910662335332032765300593160),(2199,8811239547181722),(2200,26759229106),(2201,48053902),(2203,49888921),(2205,34425137303),(2206,26749511816),(2208,4602447191905496738),(2210,15829951401615),(2213,22553967759880),(2217,2310120247737570400922),(2218,2199312553989791895719),(2220,29031214101),(2222,13081309175465),(2223,15970888659592),(2224,8248834508279973),(2225,6838846670840452),(2228,16520084201997),(2230,27019522696),(2231,27019522705),(2233,8987161403160715),(2234,41757838),(2235,64828052),(2236,4477021460658232),(2237,3898336713567707784),(2238,4477021452532792),(2239,45956750),(2240,45956753),(2241,9023445001364045),(2244,28628559496),(2245,33468265096),(2247,7735931637065640021),(2248,51734693),(2249,17144227410085),(2250,23932512403),(2251,4494078777056907929),(2252,26267918565943),(2253,22962928651278),(2255,13449243309407287),(2256,26267918594622),(2257,6836922120737924),(2258,8807521751572),(2259,8988395661241998),(2260,2310319545736008239),(2261,1178105461404713112650906),(2262,32946379498),(2263,3898442266671648901),(2265,15146256009355),(2267,4367980190407951522),(2269,29031211655),(2273,27560583819),(2274,34426711199),(2276,26267915415087),(2281,9019728522706985),(2283,33467740819),(2284,16797136145029),(2285,4186388964260782212),(2289,29032788616),(2290,181071),(2291,3500961728144150660),(2292,28507736741),(2295,14866129955985),(2297,22722979985),(2298,17556950077656),(2300,17625670345385),(2301,3735817411837107844),(2302,15965644468881),(2304,9024343485272729),(2305,22967089928777),(2307,9024342795301524),(2308,17133872687239),(2309,27022144148),(2310,7516516383606217233),(2311,7507624618439313),(2312,29039080072),(2313,16383207118025),(2314,8706511870202504),(2315,34290130110),(2316,53304491),(2318,17281938999476),(2319,27829026457),(2320,32132375176),(2321,1182883853432964804127),(2323,16313948932745),(2332,15967526408840),(2333,16455825729186),(2335,15967526408868),(2336,17136699139225),(2338,31855302287),(2339,27824829073),(2340,2310317276246859278),(2341,595832419968894086435652746),(2342,9293627406424585),(2343,2365785690005681306786),(2344,1108825956367881740297),(2345,17555867409094),(2346,17144230548161),(2347,13766353039497),(2349,34288796335),(2351,62773993),(2352,32274470565),(2353,32122949258),(2355,3500820990655270020),(2359,16588946611336),(2360,6415535634976902),(2363,2309719623093490190),(2371,44648504),(2372,31856872068),(2373,45664479764),(2374,1182883608655535579198),(2375,34274890911),(2376,15696548432533),(2377,32930613892),(2378,64309909),(2379,6414433838246543),(2381,49370276),(2383,17479207285367),(2384,16588423123601),(2386,1211226788970686950501026),(2388,34139075191),(2391,8460701361315983),(2392,8811378326978195),(2393,32399250065),(2397,50675347),(2399,32399241873),(2400,34156380737),(2401,49888915),(2404,14321487258247),(2407,49888910),(2408,17205822579871),(2409,4331810036355540122),(2410,3500750621911618697),(2412,28642194053),(2416,16796194539668),(2417,17075377134260),(2418,17075375794355),(2420,9023791707545257),(2421,27567399557),(2423,33483489982),(2426,24206465347661),(2427,24206458789965),(2428,31856873637),(2432,14661179749011),(2434,16930406479510),(2436,23905461291),(2437,16243342474253),(2438,14318927126588),(2439,32930615461),(2442,31853726340),(2443,31853726345),(2445,28494080647),(2446,28494080651),(2447,24200636433),(2448,47278238288),(2450,27701322317),(2451,6415121025102389),(2452,16524545464485),(2453,16524537583269),(2454,9058977136843912),(2457,34290918126),(2459,24206468493392),(2460,24206468489289),(2461,3500503850672786564),(2462,24206459838025),(2463,31328406153),(2465,8315765930383413),(2466,4476740934335502),(2467,6886012574018337839),(2468,14389802781321),(2469,31451860623),(2470,8775843361131652),(2471,9024753373896354),(2472,22590074920),(2475,9059870506851502),(2476,16455824414833),(2477,10351839440555526),(2480,7261128526208650),(2481,12674015933009960),(2482,7259959083209865),(2483,34426672799),(2485,16447352950406),(2487,8988952414477986),(2488,23395381294),(2492,16520780027977),(2494,13453718263233145),(2495,33483489967),(2497,34154315905),(2500,14321486209675),(2501,17693313178308),(2502,41482265),(2503,41496700),(2504,50690231),(2505,32252157983),(2506,15829951401609),(2508,16378768200327),(2509,16036109831814),(2510,39919681),(2511,8178467776836241),(2512,17549418652825),(2514,8635043210946725),(2515,30645766793),(2516,61164169),(2517,33350313637),(2520,31733870605),(2522,14179607584389),(2523,1792492405290978055300),(2525,4400728506265266713),(2527,17140733544596),(2528,7826077127376555),(2529,61953080),(2531,3681984076846471689),(2535,17143540567176),(2536,16867994719381),(2537,31730780173),(2538,50690223),(2545,7516516522262575164),(2550,33483489980),(2552,22962928652814),(2554,24335165587),(2557,34290918063),(2560,49903681),(2561,34409087041),(2563,16239847024652),(2565,55390868),(2567,28360124552),(2572,4403828446706324010),(2573,4602519490029769378),(2575,605636534121103834003544),(2578,11978433175173),(2579,11759356201950751),(2582,29173309097),(2586,55390856),(2588,17075377105061),(2589,16315023723157),(2591,9059458320006815),(2592,34288796348),(2593,34426711233),(2594,27025814161),(2596,8671741968487078),(2598,34426707137),(2599,29175148210),(2600,52239814153),(2602,13378874294442549),(2603,34288796350),(2605,62232689),(2606,529875341137587553456132),(2609,9017388024492057),(2614,8313700577473049),(2615,27022144150),(2616,33350342324),(2617,12941289091085),(2618,32274486981),(2621,17074693175479),(2622,33349010108),(2623,8601235755164216),(2624,31703724069),(2625,31718430776),(2626,8527906587371154),(2628,31856872085),(2629,4511425154742588570),(2631,8989227832695505),(2633,6132957785691273),(2634,8175923277681316),(2636,3736100264967216262),(2639,15973968859812),(2640,16383071298190),(2641,4602480794114019495),(2645,8386822678830140),(2648,15146920528537),(2650,12428896248059964),(2651,16799283116148),(2653,13835337804948),(2655,3843903803834049162),(2656,66968759),(2657,7826077124484267),(2658,9059940174256830),(2660,17557075357359),(2661,14661854769809),(2662,63822540),(2668,16593123117201),(2669,24203315865),(2670,2264003845087975519381),(2671,32400286344),(2673,14664815949457),(2674,13378874294460981),(2675,44620344),(2677,1182847719083229604372),(2678,16589230792337),(2680,27961668241),(2682,32274502853),(2684,6777926045390630453),(2685,16317309628629),(2686,4295532332011312296),(2687,34426707119),(2689,4403127725495234706),(2690,4331774299940685968),(2692,13378874296031292),(2693,14110350187659),(2695,16931750506150),(2697,1921962345393937518724),(2698,17143954774676),(2702,13449243309431870),(2703,34290918071),(2705,28367743155),(2706,6849983777409644604),(2707,63824109),(2709,2319560567163282084514),(2710,16868814727348),(2712,32274499755),(2715,30648912533),(2717,6849983777409636924),(2718,8740318609730112),(2719,13378874293660213),(2721,28367202948),(2722,16868808157349),(2723,34290130095),(2725,16866929109171),(2726,32939009701),(2727,9023792653376197),(2729,34426711278),(2731,8742042127143080),(2732,41759374),(2733,32943220404),(2736,31871047845),(2737,32253730881),(2741,4422057950488651924),(2742,17625670871193),(2744,2198916658883004014218),(2747,4258024956768579111),(2749,31320001161),(2750,34288796319),(2751,8178604277584548),(2753,44385928),(2755,55679069),(2756,24200683572),(2759,13766481745545),(2760,50412688),(2761,2183901134748418616),(2763,2273154701721228365991),(2764,16034633436815),(2766,16106311734922),(2769,22722978446),(2772,2365334166203839631001),(2775,50687669),(2777,17136699139222),(2779,8527906587371157),(2782,21380013195),(2787,49901219),(2789,33460398227),(2791,4476534776955439),(2793,22186109061),(2800,34426712766),(2803,50691201),(2805,17133872688273),(2806,14039212109837),(2807,32932973188),(2810,12388864944656),(2811,17069848457229),(2815,16796194523781),(2820,66970305),(2826,32932974757),(2827,17625669553880),(2829,67207855),(2830,54353567),(2831,45956761),(2833,15146924716692),(2834,32664809110),(2835,9024342812893353),(2838,17133874262673),(2839,7048441475699334),(2840,3284754245112636038),(2842,30645766805),(2843,25411275413),(2847,17139789556377),(2850,17625670300308),(2852,67207863),(2853,8777846038549145),(2854,8597929985077813),(2861,13286388871825),(2862,2310209191214834070674),(2863,34290918047),(2865,50691253),(2870,17139791923348),(2872,10534385951374)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32092,get4 s32092 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32092 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40834e0328b7a1fb83b21309fca132ac6e81b995e01d83e27eea78670286ea7cc8e12085839615b9fae283838a5b74397ad1a69662a42177cca78601da06e097908e085a57611992de12d8baa6a59e6e1628c0e41c90520e544cb1309fca032a3227ea9d3228a8f4a2978a8a2b88ade81c917d130c0220328042b0aa52aaf7a7867028016006806e1ba81e66249aee4c682020a8942e3839a950ecc7ee04d80ca040a3220d38672132857616e85be66f84c21f8a026b1ba06e65783e271981e611c99f61da82aa2379a069a59d926caab469e38a0e0ec48df19a98aa4d3476b719847267da05201da06e15d84c21ee825e423a57611992de12da2ba2ea95a61149e8e3728c0e608a04241481fe4249b1e73044cb19c87ee04d81020d380ca1ee8b9eb1ba06e6578076237825e423822695d821e7dd99be7d89bf24b78ebe11c9f6e7a9ab6611984b62ea84527978c0e19584ca569905237290927d6876a07f830a7274bab681964d237c10240d8b8a01d995e032a06eb1b87ee8858baa81a82260a3853a09b9a062374bab04d834e66f9f626fc81e611c9ea62ea9a169a59f7262a8dae15b4babad19c9e0c2933d2e7cb9e17b87e21ba89752e7df761ba896b7c38472719467300887ee04d81020d380ca010ac2a94aabde005801a01b9892a36896a16e86722e4c2a283346736fc9f46af684720809ea60a8942e383867125ac022040a52aaf7801ab0a80ca0108016624806e0f88bfaaad87ee8c8834e6349a6e67b9d466d881f273fabda1be86f60808212685896a7558b3e2d78b9239198b23f74b930328f2ea1c9d4e3ac889236ba4a12dedfce2e48b7a7574b93032a52a40da0622e285be7de8b8f0a8a0692dec5ba7de86ea3fd9c6928dc5ba6fc497767b9cfd1f8dd5a74785be74c45131f885111f5cade81d451312992c9130dfca1929f7504dc64603295825db81020d3872e04d8e2694aabde01b853215882ce6bb9326526948e51d82023d08196056916645d9492431812a8cd8a6a97a41370d38102032958204d84c228d87d6abd85111f5c472032976e2de9f01144c0ca560976e040834e650995e87d98aa6bb9429130c0ca5db9c56abd995e6bb82ce1f54137032958215885560d3810213087ee5dba32230f8dca36b8b8e9e185127199c367129c626f38ebe25d9b3e04d9baa68182024c793bd04dcc0e04d4977957897607f89fa2e49a55144c34e04080ca56084c25db8b8e9e18dae3728c3e14c87ee8c8847228da616a0c9efa7c2851225d81fe27e9aca2e4dad276482be5254513008804272582020c29a0601b85120a696552e3c0ca5608b7b28d855614c80ca54f95168c09b1629ceb4613c98a928dc5620329349130c0ca5db9c6a11c89927c440cf032aaf6650995e6cb9e9275786ea02382ba7de80ce2de9001040c10219184c204080ca560976e0d38ea276887ee1ba82a2257956a19289d778684963fe495f77284966fc481703295151f5c0ca50a464703293a5130c10203295820d380ca5dba905040c34e28d84c2275834e3a89da21fb86ea1be86f622184ae77285ba77581020a88a9a0d1c64a1298ff9040c7d67729da27869cde19288160409b920799e1a0aa84b60d1830a72184f219a9d7a191903262a95190d1c7ba1da90964108345130c9d60d380ca1ee8a723a887ee25786ea1be86f622187d612b9dca16e9dd62e39e1a7379b92192826629281e62cf84c290c894e12dac3a4b7819672181320c2816e1da909240a4b8f52d82a21a28a9b5668cf25694a730d38a3764588866a949d73e1895e264c6de200495f0d39da1241ec92b0d80c1221c6ea1f648172928b5d204c496a03480f9d8986d1f8d4b608d97f91f6c49666847d79e998511d9d68a690997a70385d26de46e77709e3216f9de5196c0ca5a9aba6944460f7d09f6915be2d24d944337bb9bc10e0c06a8d74043007920a0cc838201043cb38f9d21010c35e0d8804249243830d0833e0cc924247d835a47791ba48e919ab0fac5a47b8536479435b2d38aca0e0404384691dd00ec43269e401f0088bae01083ce15b801e00e8b922ed87ee0f2835e0d583620d69916762995a19291fd0d6cbae15b8b920d5835a3428dea112860e479456f47d865a15b83560d6844a2ed8bae0d7801e2e483627689f6a35b8d0a16d864e16f8c963999d81196c6e61dc856e479836a0d783560d683626ef9f6a1969d6211c9b6d1b9d1e614991ed15bc6e615b876e4aa456f15b86e60d5835a1d992668e98f921de92ad1d9c76e1b9456f1b9876e0d5835a1128bae2e487663258d0a15b46e70d5835a1b9ab8e4aa87d678187674aa8bb62e48e661d992a51f5c35e0d59266149926e4cc8d624ab8f9249847670d7835638d8fae7c7846a79546e72eb8b92342ab8e15bc35e0d592aa15b95a633b901519cc656797456f5698fb64aa43cf0d7835694d433b2938939057ce8605743370cf942909dc0220d7a4cd058c672539411797c9bb900fc35a03083cd) (ReplayFast.packedGroup 6 0x422858a0aa9b15162c6ca1b483e23aca10d0d9c47261542972bb8f05018da021f58741017c06229887ee0ddaa4e08580ca339805e3f78f220a5a3229448bf25a9865a25a801a3428cbe331a98216a872a2c6893a2668f4a032872e0d9a6422b6a9690a5c0ca298805e3f78f222d9aa4e97180621fb8376085a50e6ef850a0a5843255a864a7da86eea91a06a83f896a25d405f008806229887ee0dd9402a93821603280423398fd216286ce2d6a08a342a09a32f8cc60c380220328b5a2b78c066efa50e010829655a8662017864a11594b2abf9f6a9cca1e281a8a9e0b59b15162c0222988fd201887ee0dd9402a9382160328042339858a8c8a5122fc96a6196801a826896aa968f4a0a58b4616a872a68087420bb82369c79786507458b0a8802229887ee0189bbe3f49402a938216032804210c8bea8d69962a96a09a3318b5a20e830e198805d10ce50e142860e17b85ea81a8432162483b008844aabf83aa03280422d6a08a2b794b2826906a1caa06a237405fa7e805d198c3e259ba2aa0f4439758d95020a58661018ca621fb837608580ca339a4c2332a35a34280623f4a08a1ba8f4a1b385ce08b8266885a1860e5950258d95a658c8b4609f43973d28556158883a4db839654d483ba9f917643797511b3cf4a03295825628b521b381c63d6a216ac446cf032872e4d2958e0a5aa4a55a91661b3a18e2a6a33e8c09695105c41670385d26f7441716d85ea6fd40632988fde332a35a1bda4c21fb940203286ea018a42ea608a862aa8416173822a0b58b7e716883a9ca82026d0483b00886ea17380ca0108456abf845a96a9b41105c2163328d0a29887ee3f7806290b8a8625e8aaaa608a76930837650080ca08b82660b7806a105a72a5b7a3fa03294a62de883a5624b7b5e28f49105c4163d240631ba8a623f78cca3428bee8d686f693087ee0dd8216685831e018a89e44b966e1128b7e2de97a29a84b7f1738b7d018c06229886f61fb86ea1be8fde3328d0a2fba35a9308376085897a2de85ce2df88ba433912e931a25e84aa152898801624ba7128ed4b7f59b844a2054b7b08b86ea0328f4a099998e851a4c6105d66e11295325469a36205406329886f61fb9a160c786ea332a4c20dd8b0e2858b260188f4a105912e266966e11295322de822e5f988152dee8169a84a9b032953d298c376a9382160328a62971a35aa968ade332a74a4984a63298837608580ca4988cca1bd86fa1baa1ca5c58efe5608a9a2d68f4a5628f7a5614a9b2a68b7a125988a7178b3e372891e7144b7b6489e422cf8dca2479e352a6d926125988d298c376a938216032a32293096a625a8f4a283847271c9c4228a9b69283df1e7418a2a7bc49c709a847262249770328f4a2b6958925acb5ab36a5c6298430f96793160c3a071237c022032804294387e21bba356144847265f984d1f8df6a94385b616e99751f5c5ee175a6111d0c4724b243773e194062df83760e645176508515162e06a16a9cee740801a17aa51273245771fb92629439da215d877a16287ee0328c964a5876eabf458b0328d26348868a0ca939e1e093ed15dc106a788dee1154513618849663844ab142874217b997510cc4726d1437700894023428bae32f99010acdda612a9bd1085c576085813603281028c8834e0ac837640da06e65780762e2843252d82a28858a9a81a85121fb858a0e587d60449d911f5c9c628384a670c9c021929be9162e7861a3858a2bba3262aa981eaf589c6283847667f9e9d162c0220108fde529984200b9069144c02288580ca010971a20086de1dc877a030911a529868e6514433085813610c868aa73837604082aa7a2821e032908e81b8216acea072144443308582a22a6437710c8f4a0ac8576085813603281028c8834e0a88a9a16294b688582ce044a3e62718a0e0dd86ea4b58e3e182458b08d868a162443315d821603281028c88a5e10c8a8a87b85130ca8d969c644332978ae252d437711d99f610c8a2a67e42b304080ca085a9b652d80ca040a9b60dd80120de8b8264f90e687d857608581368c8834e0ac86ea0a885122a683da1f58fca1a296765bf9fa654946b311d876a16e86b11dac4a66ec458b1299b510ace9ce0ac82b667b4577008810294aabde005ac2a0328042006989201b821604d834e52d82a22a6868a15da8c61fba7861628fd2a1c98b2685a59e0809281162c0220858102032a52aaf7806e005ac2a010801a62494b604d82a22a6868a15da8c60d3a7861fb832a3f78eea1148e0e9678d969c7457704080ca2fe8f8619c8399085c022040834e03280420858f8615dac2a2fea52aaf78016006806e624858a19cc022010877aaf0a8e2550458b6bb914515dc57604d834e16286da132458baf3821515dc0220858f8604080ca0109036b1ba06e2e2971a446877aaf343b30eca78515be7860e285ba25d44cb1f884ca7cc85d67f244cb1f885ee16e9f750ecc38a16f89690e2dbf211c9ea5085c136)) (q (ReplayFast.packedGroup 6 0xcc2a200885ae0078106ac180c200c909ab25802e8f9822e9ea87721cb88023e180820848df237da786768a73e01d8b8a8f3906a81a82828c4872a8f78f4a3c48ab2a758c11020c01e29ca7a900cc5ae007802e041a3e6ac18032085805e1dca3862008a7200fc03e0a08222089abd66108fdd00fc0226a2804900cc01e041a3e616b80321fc8506ad1401f00880a200f80b205e823a2b8801e592819e0318082548952e54d953a5378ac62708f16143a66e865951908ecf4a05e80b2028803e54b9536592953a33b8b52143a21654694de09f86ce1fc417b1dc80a200f817a54b40b31de80a202c80c708587f102cc5223f48f862d980a200fa8fa1de8f221cb80ca211805e010802e0f9990a02c8f4a54c951a205952e54d868e16740b30088a1696c8b5a41a9da22cf862a23b897608040a3b04803e028953a3d283da08e834a1d287f2977872e5b2953202c80c61df95150d2c23aa6d83da00f80a254e8f163d2834a54c8fda9f6a5de1cb86da545971e436822e43a434b3d28f8a8d085fa545423b00f80a254e83da3d28b520d289f2b319f9a1d296ca54c90a62b2a22604b8ce628b881a25240a3028801f0d88356007825618c40a300f823a5b2834aa6f80de27c820a96c83da147862a94d9532205a50e03280a21dfc68e546462b008813ea5f827508ec0222b8834a7e68fda9f6ac2e97790bea6d86de08e43db00f95350d2c3da00fa57e3d2834a977acc6a2b96ca469434b1d283da00fa216b04876e18a80ca54d9526537971e54e951a545834a54a462b0f68f4a95f803e201a7da3e195325ee953514ec6de1b69459147cae2a6d9802095899e397837d0f6c02200f91e695f9536549a41e54882a253789b62b1951ab04971e54e87623a1898905ec532544403f0f8803e05ea9b6600837e2fc8be60f69eaa10a83f66e984a67a1451b3da97e10f6c17a0f8803e1fc83da1db9cb50f6c03e9ea417b00f9f9200f817a0f894020f6851a59b83d2689a316a3d451b0d394021478bda32a89ee08443db05e834e500803e1fc88060f8877e1e38fde2bba3760f6966e872851e2f6a4be32a8bae33282de146a5d6237403f00f87ee0f8884605eac921dc877a0e697a50e5c4ee41241039d08fdd00fc0220f888460e59f1659b817a20080ca010810200b83e62bb853a3c383da00f8e9218aa38696c96ea0a0a76d14ec0222bb80ca010828eb128e9687ca60a26a43e73f782a23c8a94635e83d90e5c17a20083e221181020e58fde32c8ca62baa23a27b810a2a994690e5c3e2211817a04088020178f863f48eea0e5aa2a136836a14e43972008eea3f483e221183e6032817a040805e00ba736636839628598be3d3a5b209188a67688276b38439788588023e1817a0f888463d284da0da85560e5963238f9e1d14edda21ba968a6a944db03295825628cee1b343e720083e2211817a04080caa22853a32c8c223ba8f4e4f9417b0a8817ab3183e203288061f5907e600837e2f9896272d967604280de8858bf22e28bfa82b9ce23f58f8620e8f4a03283e26eea9b21bf8276188820a08b899a27988fa3fc417bb0484da0088a620f9a216010883a0f8a57e29d89f2a6f820a03780f62b6803e8a2877205ea76e74a9bbe0a0850a4588a992b6dda22b68b9a74a966e37a926210c8d252b6dda20f88ad929dca620f99da295f883a0f881d229da72a2b6eaae59b4a770f88202084a28a29d4a630f8a9b50f9c3e6136497b5a5958d136c3e2a6d8a610f9c022885804220e83e21b786eaa6dac12200802e0f984da59b8df6082821204f8977a5fa231136c02220ea2161b786ea0f8a9b6b04802e0f98ae2285804225e999e13c83da7c5845a30d828288c82010f9ce6a5ec83e625d8a9a77743e70f884da9cd83e52a6cf4a4a389766058ada1d895ad29dc3e297c9555298c8061f587f125ec3e200ba735237c2825e3483b3f683e27e693f22bba376b0b83da59b8c924f688de21e89e620e48df3f688021de83e22bbac2e7e693f24f6927e0f88fda7e693f22bba376b0b83da9f6836a59b98da1b686de2379d6675a85be16e84267609cc669c980e24f48df0fda50d20ecb6e75c47d71fba5367e48cca37c9e16ace46ab2a98a8a8bd46871cf873257346831a086861aa86b652747435428cfa53d46d39ce96c11b2cbeaaa546630178745162e06a5c5457f62d94dd145e07e3a38fed12fe7063f997150ddc376639991d0ddc5b617a99950c3c0ca39ea9baa96405f032aa4e298805e8728f2e332830e0dd96a60a884310ddc30e017a1ca3328a62a938f2e1fb82160a8a4be03284328c8a512196851625a801a3d285aa0189a0212f940a1d0430f017a1ca3328cc6330a4be29887ee0dd9402a93821633982a215f858a0c38a762d686cd15fcf2e1fb80ca5a9a06a1ca82ee15f458b298aa4e0178f2e0dd8216339858a3f7aa2a1b3458b298805e87287ee92f8cc20328f828bb9b1515fc7ee1ee80ca9439bbe7da850a1928e1215f9142) (ReplayFast.packedGroup 6 0x108a3291e1c08a67746432f3888a302a8b9131cbce2248409118d4f60cc95b900fc03e0a895a61189582190950288594461a296361dd9b4e8c091da556960e364875e131464300f802f0be802d118c03e118802e54044633d9803d066cade396899e18e8642327842100fd5c60d0936648c8332540803e58786ce066403f0d08786118833254096364d98fa60cf9446b0fa48e556a2de00f44630d0936629892320cf9446118aac5298c33e5118a720cc950285a83420cc950258b958258d8fa64d99232569ac3e5568a6246290f684f8a9929cc3424d9833e0cc9446540ac5a29c4ad71dd829900bc02e0964ad329d802f00b94792afca5e25449d73fe84a62754a7729d95c6885950129dca7658da13a5404a9b1b3961d29dcf521ee95020a183424d98feaaf58a73b0f93dd298ce862d0a48e5834a33ade804928bc6463c14a132958c05272c4a271549ab7db8c4609649773089911258df8e3af9ffd254cf4a1a8c6a212784a270f9c6628a9b610edd96a0ed9c2a11c9cf228a9ec10edc49e0ed48874dd801e9a8481394a8bfa9d382cd1f6d2c24d046a370a84a674f9fe628aa00d0d1c08a8044117784811506fdda206f82a21ba86de0328346221849a032834625787daa40864a1a847db1259c351a8c0ca55a43476a99dca16e8346786864a55a43470d1976633e975d177ccd603041bf00780ca0859da21b7881225482a21baa5de06f87da6a9a64e51b85de52841bf00782a21ba86de032956a55d95166c5958a1a8a30206f8cfa6a5495325d82162648df625486ea1b780ca010801e08480fa10f829a19a89627db497b0829a1637f497708584561b7895200780ca01080fa0a69f6e0a889639c79d8e6c5812f036812d254cfda325ac9276a4813032801e3f5a89a92d8d46119908e20492e916cc5b208189da36145531638639008c0221544907008910d0c5c0220c548fb00892b923bc0224e0419f008819d237c0223ee48a70089e81220c0225d048470089cb920ec0227f7471f008871d205c02252f47d7008a5491f1c0222f1478f008a4951dfc0223be46cf008a41d1aac0228d5467b0089731197c0228db4647008a1e518ac02262445fb0088e99167c02296a451f008a49d143c0228fd45070088d3d136c0228d144630089169106c0229a743e70088d490f6c0228a0434b008aa250b0c02288042b7008a8350abc02299d429f00890690a6c0228b14283008829909ec0224574273008a1c1092c02288c423b008824908cc02245b4223008a22104dc02287740c7008a099030c0222ef404b0088049020c08200c81361dd802200780c20a880c60108f9a39f901a8b18222562944e585977687ba3029678f4a2a295620568b5a210a0b61d7a68a1aa95e9088c01e03082a2031822250a8e361a3873e8bc42230308f16961801e0a880c639f86a61fc872e454915687b8f4a3898a8aa8140c739f942e56b80c655a41373d98083008801e00c80c23e68aca02082a204b942a39f942e51391ba5078f162d38762262899a04d8e264078e323d28a162d68a5250d92ce26b8d5650f41373e6801e0a8942e507a22a461a1721d88b4e88984a27d7412f106941d020c1360079b1600c817a2d3801e0308f9a39f8eb20ca82221a980823f7825a33b8c4253394f23d28a52a718a162d68e5e66e8e9d020c032030817a0ca82220078f9a367812e3d280829a8823243d97622b4974d08cc0ca030918a9be40832b28f9ab31874a8d0808246242230a894e905ec01e9c74137030801e9c780db39f80c73c580d9030d64200794520ca80c23d9950d030c0220a88fae2d38aca010950e56c958ea7c8776476915a8b1961a04a87c500cd60658080c60308e7e3c580da0ca957657e94f604b8f4a00882a23e28ad64e0959a553827a52a875e5328032549412f38c8a122d38f8a2b581c6197812e5e7a516886867a26682320ad82ae43b8abe533895233d8719036c73e27240c70079439030cd9e3ac8fde367821620140b30af9f8d028cb525a8403300c9189020c27a00cd08240f90f61a982c1007c01ea78801e0208106426802eb25ac1200c80a2349958a0a8acb627d89f22d3897a55c40a3258808300780a21fc874a0208f8600bac12041909ab25a3e608bab06885876e03080da3d281062d18ab602c963a590956294f821226689e69468d3a58540b32ad8b46284945e557950656a963e91194ca3c58e8646182723178a32206888295095e5028c01e041ab0603282a203040830078106ac1880620080ca1db80c100fd5e258b96365838b46954a35100bc02200c801e041ab068f9802e81ea15e0a0803e9ea864613682528f3403f008801e041a07a0a08aee59fa316426ab068f980c24f8a4e2032837241a804a185a52aa95829e118872500bc01e041ab06a3e80ca241801ea3e80ca00b98aa017803204d8106426ab068f987ee3f7a42e02080c244ba38600f40831fb801e032802e0178106426ab068f9828ea659736663803d))) (q (q (ReplayFast.packedGroup 6 0x8d806e9a582020ef4783337a432088a1911aed7d29c18c96114a4c637e469f49c986919cebde01b866b94a82cd10fc65a10f465794a80ca8c882caaf7806e0048656b0a41db64681d910fe52a032a3220b2abde01b8012b0a865610f42cb03282ca0d3aa4eb36aa59195c0ca17f86562d6892e39a8746325a79e38188021db98dd195c0ca4538746a6681d29e7aa5a9bf974a0f745ff17f85de45345ff0328b5a39a85df3f6874510fc236b0aabde01b80ca8c8a52a2fe8a3e17a8ba6386a99aa938746a6f843e1fba716114872a9a583bd10fc0ca08da52a1d1abde01b8a3ea93a99aa6f8e1a2e68bfa8c885eab0a8672105872a1dc876e651874e38b9411105c9921d14237af7806e0068016032a322b0aa52a2c68b362ce84161bd8a3e385a99aa93893aa478df227c80ca8c88356058874e651862a4cd94129df936208d9b5211c9ced105c6f69e1437730585dd0b2c0caa38a35907dd2761a7a9c61aa41e33a58295021c0861d1ac99072da1608240870218c02b26860e77286de9778661021c0863009dd2072801eb2685ce06d87ee5c58eba1dd94a506dc2ca00785ae010819e06d8e3618241cb3008086173806a77485ae01081ca0789f6e0a0a58602582767da41e316b8e361af86ba3168ebe51c866a10f9dc5072cc02774ac9a1fb97163ae9f6e1e48782534868a4e741b700782ca06794a5021cc0207280861b99a7607d8426b26860e77282067169a167599dce134808e9ad86de36da0f276e905e1f08571021c5fe30081ca1b99a7607d842677485ce0ddac9a105860e77286f602181b676fa876291867906dc90a07884564e540871bd805236781f624087461ee86fa83f9dbe2f5888e2088baa42c90b625390664048572280a49a12d808606d9c7d17fcc02b26866277241cb3009a761959c7e10581ca30385fe69d9dca109834e37c8dee1158efe7cb939917fec9a0dd8c021839dca1bd86fa17f4c0f19582012ecc01e1d146573009a76109860eb26968a7169d6611186de76e866a1959519105c4162ec4c031258415187df2a187ab952f1cbc636d8dc28174bc78118da68124bbf2ef8da636e9d527d985ba7ef4bbf7f18bbe16e9d4e36b9d552efdf6236b9f712eec8929284bb7a6285f92ecdb7616f9b992ebe69a8534bab24287192e7c222aa94b7fa608fe12ded7fe56f46af57495ce56e86ae56f4b6f3f385f9229cdd637a88a525bcb6225b45ff24ba2a517ace1eab545e71799cda78c85ee77945e71799d4a17a9d2d179c5e617f9fb52d1cd622a64b4308097f12bfec3e2bce3021b44a9b088aa8d298ca824d4499f26e89b257c469f3918a5119ee0e62fb8d15091c2460124517145a42d058c0ca0588a620bb8a9a1dda2160c79b42063953e19eaafa14c958119ec1622988a9a032a2166d082ee1dd831e063953e064957a50a8ace87b8a8a85a956a5628042563927e3a1875e5ff869e2628082545899a26c958619e9581058c0ca0be8162032899eac44adb8c889452a6ca82032956d2a0c7ba1d14a731eaa26e0cd4a6303294e5267c01e6c549370d58bfa3ba827265c845121bc79a60a486b33584651f3cbf244445a336f9d550b9c49e62241a316881a28c082e6053a4c2364803e0e68d2a8178cee14c9561168c14e068a3020b98d9200f839a34a8ef1068e30205381a10b9c14e168803e8c087cd068c9da06488e621aa59221b82920b981a22a996291f3c01e0d585321dd94260a687f201d806e01787ce558466727089b257645a30538fe5167c5a236e86650bac6465ba42e70baaa15053c9f2053820908ecdfe3808c963f8414f06381760b9a19a0538cfe2fc8b5a2c589f20d58936a78821201ba75210d859e0e1899e032996a298823a376a3f2201842108ece0608e864628b97062a08c3a0304a63032a1ba44d8a6124dc2e62fc89f29d382110c9c4da88442e70538b5a27ca9b282b9a9e82f423b95d8fe1053c14e08e801a98a82e6288819206389f20d58b6a82b837e24d8b822f98dfe38283260a6423b27c835606081768408049053c17606089f20d5814e08e804a01f894908ec14e27c823a37f8be629c801a0e14a730608176053836e032835601282e60638b6a28881566ee423b053823a0538ccd1c8c33e50d43273da8d9908ec0ca6859bb9053c1920638176060815a0d5814e08e8ade2bb8c962b983260db9f9a012899e44d8efe3e18afe57095b655195be92495d10c9c9f20c9423b27c823a0c9e102944423b27ca9e227c9a9e05383560db8176060804a2bc823a9fa414f06381768668cfe2fc818227c835605383262c98922284a9be01ba75216781060e180ca267996a28b872286e8a634ebaa7a3928e324bf4723032818e1c88421267c62eaa6a329108cfe25f49ebd0c9cb6a95881a30d58422012414f27c9a9e27c899e0d5814e1368176082414f2fc89f22678b3a2cc8b2a2c58b6a0688176053a7820c9499f2cc8b16108c07e24e41a32cc8b160d5838601281a20d5823a) (ReplayFast.packedGroup 6 0x1cac60a38d94a50cedda20178fda37c87ee05880ca2faa5ca39a85fe453a43a1ca8b360ce87e1280c902273c01e0ef49ab1d89031262c9aa9a8419f2b8819d247ca862a8967e7c88995244e4321e68ad922acade18a44db81c92e2136483b0a58fdd20beb121cf8609208cad2101ccee18243f31019dee0fc9e6d107cad26d34407101841e75e8da275f41034c0810111fcbf2b1a404711f8046121847a6e3480f332aac11f0dbb611b9bfd1e4c7c212787911f0debe7f684727b79ec91e4c79211b9bb51e4c46e6f28ec26f640470119bc91acc79298f86b11efcebe529479b866801694447931e386b2071a2166d0478f0cd956d1acc3361ac956d1aec9a224446b34d2801e0588eae6c546730588805195cfa629b433731a83360bba16a55a8a725638e8619c958219591c29239a6a54f957aae795760538526b18951519cc336b0f854654f46570d09349190cdaa190462b1778a2d17ccfc25b145eb3e48989164cdce2f144c701684c502ec0ba16441cf13381cd0ddc35e0dd45df4ee804116cc36238780c1168e85a1e34507161850515bc0ca20e451f58e86c254d44e32c59f39083d0d608387be56844c30d78b962e98cca20b43db82ba62a252438b65399563ce99390b2c1e607e9c4d0aee2b2435423f1249e2508dc49269f41df1249e2105ac4a271240cf023a126289404f0a78725004e52a2fe80caaf7806e004aab608f862aaa28e1a05a804e69b981a17a8781013e52ab0a80ca8c880120f6862aaa6aa8a05a82ba2e982360f8abde01b804e00581622fe83560b2a35a130856e07786de1199d428ae864a569838a3ba851e03385a21ae911e68585b2085438b114a4c62ef42cb05a80ca18aaa8a2e9aa9a0f68eb20048236b0a83e2af7806e8c8816294a8d9e32584520b28902a6684c215b9d4675381de9a584e271d42cb0f6ac2a3258d9e05a8eb200483e2032a32294a82ca7519e6275342cb0f6ac2a3258d9e05a80ca18aaa8a386823e2feaab63ac83e28c8a52a0b29e626319b5a11c85ea73d42cb05a80ca18aaa8a386823e2feaab694a85de63285e90aeceb20f89d1e74482caa668d9e32589027989d1905ac0ca18aaa8a3868ba6aa6823e2feaab60f6801208dac2a0f8abde013a322058a52a16e86720ae816a8d684c20e29f5266481de1bd86de2cf8b5e24085f21d19f623d58eea0e680cd05ae52ab0a80ca8c880120f6862aaa6aa8a058823616e86720ae8eb20f88d9e325816aa6684c27d89f520778bb905aec2aaf7806e08d83da325845236780ca8c8801218aaa9aaa2816216e86723868ba608f8eb20f880162fe89021e684721e486f6931a6961ac816a1958df2273932119cc67218ac3da032a32294aacda1d182160f680ca8c8a52a9df86561d18ade0048236af7806e005ac2a0588c96114a21e3f6a0ce18a856d19cc23e0328bfaaad8012af7806eaa6aa8a6b698266918e1a11c9aae17ac6f61958b3d08fc3da3ac8236b0a83e2af7806e0138016032a322058a52a2fe8b1217a8a3e19c82caa668c96240891e114823e16e816a6a09ad66b39a4631484726b7a4c66ab416b16e82ba36789021e68472077879271687c27d39f56726888e05a47c3798a4a22259f491e6dbee7989be51e4dea27989e9908fec2aaf7806e0f6a52a032a32219c82ca32584522c48a3ea66891e2408d9e3ac83e2005823e381a4c617787827989cf611c9b591e0da6611c9a3d177dcfa11c9b5d08fc3da032a32219ca52a17782c9076c1da646823d19ccb1228f8ba62e68bfa94a80ca8c885ea0f6801208dabde01b8016b0a816215b86de90ca2ba19c89363baa4c638386b216e9d467539a6e7558cba71d46b37d89ada7d49f7232e9c9d19ce43205883561e086b216e86727de46b37578673b0d86b9168dd5e36c85a118ac43a9319e7a37e8bbe569868a51143db0048236032ac2aaf7a52a9d58e6aa38874618a914e96c9b320f6876ea2743db05883da1a386be50b462b1d1801a00581620d5856e119ab3a8ae84c219c83da96c96baafb44c328d9b610f6c79a05840131d180122fe82360588b921ac401308dabde01bac2a94a8bfa0d586ea18a86de00484523ba8c96147839a130401318aabde00586ea3398012032ac2a058a52a0d5843a9318bbe1e484662e58ba60f7aa8a1d183da5d2803d1e4e52a058abde00586ea339a4c6b0a843a2ef862a2fe83561178a9a1d1803e3f68df918aebde00580caa3884661baac2a08d86de8ae801a94a83561e4816218a879b56a868a512479305886731a386be18a942d130c1621299bfa16e9b6910fdbda11d9c690efc0827db423710f8236032a7861ba869e203874613087ee0ef8ba6a38879aaa28fda2d68215130c43e1d189929e143bf1d180ca10fa786af78016b0a806e0ef8452603ab3a1ba84668ae880e1a78672006801294a8bfa200874e1308eea74a8e6a1e488ee08482a637d88a91e4d2de87b8a8a6cc935a33e94d90efc74610fa786af78016ace8672)) (q (ReplayFast.packedGroup 6 0x2a48a7a1b985d2930906e30e8dda72096921e197d20b940f30dd8a16002a3d20d58a1e2a38a928c880ca03c86e608685d2930865e92a8c3a1888dda1bf87f5086c00a8c880ca15980f3002837601f8a1628880f2193845103cc00a8c880ca1788a922a58376185867694a821a32685d2a5b838a03c8cee3ce998656940f3002a32203280f10ddc21a285800a8f48a8e29e843a10d88da24aa3220328566530a52a1cc9881086c21a032858d086c21a130800a285a67e2ff8a1e94aa0ae1748c9a1b983761ca84a203c44c32a38a7a18b88da086800a285a3d22ff83562c98a1e2a48b0e3988f0a82b84361b984c225080c26588c3918bc21a163862e0028a168f4892a159458f8c88009159d4c21f08565086c21a1638671174c00a82b86e631e906d163c00a163a321086c672a9186160028a16174a67e22c8a1e2ff8a9282b9b223268c7a17886e641b86fe0dda42e1ca821a1fe87d25f245d319caa46185800a2a48a9629e8f0682ba97617485e119cc642002a32218ea0ae01f8a168f48a222a38a7a24a86e209a906e31e88da193c11209845e3666849e61a40f35309881002c00a17880ca03c847e190d4c21f0987103cca9229e85e2002862e19c8f062a388ca23580ca1b8826a18580761908a220dc80f2043843609d864e530878a41b467300280762858a222a58be60dfa8de098400b178867218680ca2cb8b2a1c9869e178800a19c8bfa1908a8e2a48a7a15984a2620906e9d4a74e23284361e2d3ea30e469f178800a1908a8e29e88d6233869e159878a1f0c4a2620478b37ba6551a7cb2a2cb85e219c861a032872519cc5e21e286721a7478b28595c2159800a1f49869159c0ca159467300286711ccd8723ce98851a7c00a62146736128a2a61e45e329e85e21cc806e949a51219c81622af878d19cc69e19c84a661285ee621473329e8a8e23585e2190878a29e8a8e2358be617886422878a162a5a1f61b88c9a327826a8258e6e99586a21f095c21cc957d1f0ca164169d0e510456b4f7856a14f95451e2ca922a5a1f66508c9a327a096085878a1a7866e315478b08583562ca8a9291da6563fb8f725f389c519cc69e63385ee68846431f0864227a8b262a38b0e29e8946944a5f201b88d6327878a01786711f0c64227a8b262c380ca251878b1b888251cae81e6729d0e6748da6511471b44a8fee68a84a267746e71b88269193ca922a58676621987a61a9866616987e6118bd61938ebe0e885624f346e311c846e61c4673930912a3fb89c5190ca8e29e88ce9d488c9178c076aa14087021973d019c06637c8dea3768472127830e7b286427b445131f085e217b9b550d9c51211a836517de5f2004a3f1174d63a56b86a651345cb11c849e7b045976f2846e70743530d4846e7078dae70943536f48dae6f240871249851018c062127a8e5018dbfe1249b7900cc34e018a99a3328d163678bf22fb85963f58dda3f68df22fa8bc22f6808677e9d9a00c86b20d486fe18d43530d380623328d163678bf22fb85963f58dda37c8bea2f08bda02187f100ccbc216b80321c486fe85f917e007872900cc03217d85d21259be100cc03276d849e6dd40330d485ca3849e0e7809dfe6df8c0a07e888a019890a202871a00c8c51021c1621ba8c021b981fa021867277d9b9a78f9e2a794842a01986432428641021ddb263a808519cc35216f8e126de9de277a9df2019890a2228c0a3148baa202803338d803234d9419165c06226480623328d162fa8bf21ff9b9e77e87760228f3205ec17a18245771dba92aabf450f1249b850c3e0fa7b141d38af81129d340630c3a536a6681d20c3834e0d58bf234580c6018ab5e15da7da1fc8776143801e18294a616582ce635a52a3d2860338c9969165cbf20df835603a8112913804e83386160ed9ce23d2450f0c3a99a0d38bf215d837e1fc87761d28d1601885ae19c8df23e1a7daad7a8820d581d203192de95982120828a2e83080e22d2804e833859618583b61438f4a9928a5e2ac8b7243ea18e7db9d8e8d0a71d15dc34e0c3a99a2fc8d16018835607480c601b80760b38602186a5a22018df215d460301d806e0b3830e0d388062c48df21e2857708492dd018c6b281ba5129f6801aa1c996a1fca90a018430f1808162032834e2c5833a15d8802074a99a1db87721b686e210c87e2841a5c60c38e2e5dc98da2214b171808162032834ea66877685a880210c8fda971457794381620ce92de200876e1dc83fe15d8885180c0ca0d3a512196806e2c592de084992e18089e620087729da4b17032a5120068bf2a668d1633087760bba16ab2e42b30aca9552c4e5368ec807e01d8adb0ed8f49121c0ea013447b0b792dd0acc2b2121847a6e54a731de871529bd3b24f394164ff97fe4fe4a473aaaa1e30e4a3f1b6880122acb962e088a90efc3be4b74a37095ac4528bc01e00c94ba5a04a2794d833b76881620178fda0ce8a26007917e1424a270ce9da20178fda058850a) (ReplayFast.packedGroup 6 0x2668f869c7a66e43fa17206cc7463f58fd20588f8645fa9ca07e411b00880765a9874600480ca8c8822e3e1827e62f8a525e898ae38a8fde445a9b20e0811a06c884d09fc1621cb8f4a5428ab6a758f1654341b706f874600480225a981620ecac6e1fb82163f58fda0a8827e37f9a1644b820a11483820b281b645f427f1d182163f58fda008ac6e01d8162032872e3e1899a09f829a9c7917e1cb8b4e5439f5e45d812a2dc8aca7db429b08b80420a68f4a4a3950a5b78ab607b83c90a6c2462b8967d09fc0125a981620ec80ca423845a007838214b938d008c02207a41fb1d18ad209641eb1d1805e07a402300881eb05881e219485b9078c16200481e1008c7463f68fd605880ca00c8df224081ea008827e17f883e39ea5ca5fb81fa0a689ce0e0429b1d18b6a0dd84468c0871909fc7463f58fda37c81ea05885ce1baa50d067c7463f58fda37c81ea05885ce067827e4b7419f1d1a2160b940231d18fd63f68df207a87ee0588022007819e17981fa8858381067c0ca010816239aa5ca0679d1607e8381008c7463f58fda37c81ea00c89021fb80ca010802202085e239aa5ca0c6829a273431b00c81626cc87e22a286f60c69f6d178c7463f5803224080220208fda37c8dda07a87ee032804205885e609f96220a6961251282a297589ae1a2959509fc7463f58fda2808031008c7463f58fda37c81ea00c81be05885e209f85e607e81624c680221a282a24f4427f05880ca39aa5ca44f9d168ed81fa09f86b64c645e31d18fd63f68df207a80321fb816203285e239aa5ca6cc9d16a2781fa4c680221a293d1178c7463f58fda37c81ea00c816217386ea14285ee178807297045e305885ce1ba876a14241eb00c8162032865a004a51201b8212aff874e1fd9a8217881ea0dd474f1d387b117bc5ee1e087f707c82be4c647d72d889711f0c7ae56495462de95d11ebc33e1eb942650f97fe50b467b83f86791ecce6a4c68c1e9dd93610f2d69a59e83ca5a1478f05880ca868861e9a1447711d9a01175eb2289b86d116fc94a25f8dfd0e7c08e849839d094c13205942470948245168cdea930456b0888f8106fc1be1d144e7084874e0dd449b10e8975078c1e21ba85d506fc5be06f86ea194995e07841bf1fb878e3ba856a16f84e63cb8b9a38681bd111c7ee806833906fc0ca39a980e004816276884ae16e8a4a290871a06f89d6058849a7729aa6192992a07c844506fc71a11686f6032804201a809a136804a087a6022ab92de22b81be2058879111dda211686f627580ca010992a10982be1ec8886168844638388fa080937a26a93d11ece216869942d1e3c5be058878a65785d713284a617592c916fcdea017456b0588be62f68bde16f856a85a8a261ba876515ac5be1e38c8a2f98bda31f87b215f865215a879692092251ecc7b23f9478f3fb85be3788b7d16fcbe62f785be2f680ca2e2a06a1e2c76605845bf2f98bda0588bde19485cd10fcea210f84a6127a012004a06205884727c486ea7de85be7f3443f10f9c6a1289c2e058801271c86ea6fe85be70447871a1878d16ec49a9a19aa677284a616ea80d126c4961269c0a16d895d1dac1623d28e3e38e96391b6cb5a30143b39e183b211d99fe1da45d71759bf616e9c0d175c5ee1759bdd078c01205881e21e199ee11d86da719478700481e205899f66d286db17ba785078c16211c84a616b9f0e1e19cfea9b8b8a9e185be7a9a06a08986da657807616b9e8a09b81e22b8874606da4211e1c5ee7ad4733511a7260cf96711cacbea088a35a1e98bb51c9c146829446b0d0936909ac26a11a8472614471b1b786ea1bd886d1b8caee5b4469f332a53519dc3560d7848119cd6e65ac96e25b596ce3c58e3e2ae464f10da72918bec2e03040db0d080d9188c9f206f45e36929a3e17b9a59174c03a18c86b1171d35205495b9163d63a1ce95c9162c58a547445f0d7845e2a6458b0d09341130caee1f5438b18d86b10e0c0224e24377008937109fc0224e8403b00e85c5086eaf63c2408765b8085036c3321ee86d24cfac3e14a9345008c02285a827e00882a2356402309f931a086827e298934e05880ca1cb832a4cf936e0bb87763c580da2b0936a4d88ade87ba5760c78aa6008825e01e8376a849f5e33e8e2662f93590ddcb4e086832a4cf916645da18e04a94ca5e78eca266a67a0e09355008ca62086934e0ca81624cf87760bb831e1cb936e2b09362036936a2b780ca01083764599176863812a532979e4d18eca00889a26cc93590ddd36e3c5872e086aa127d78cfa389aa2a4d642e71ba833909fca8205880ca1cb821a3d4935288582a24db933e4d38f162d3a17a09f918633b8cfa85c803e4d69f5e389abea38f936a4d88fda2d6aa2a42fa962162421b3d4940d03cca16288a86a098400b03ca0ae00240f300280f2032a32103cc3760028a168f48b262c3821a03c845222d894103cc21a03c8c9e3268719086c0f20dd800a2ff83562878a8e)))) (q (q (q (ReplayFast.packedGroup 6 0x1341e3a1f9f6d02bc02202b92dd074c02200380ae028802e4b78eb23d280322408022020a71e4f0860104bc0229ea41034c686a64ca40a302880322d6802e0088102332812e34294028d6a1caa7da08a77e9d9a2a2a1ee45f898a6c58576b31412f04080a293041030288032008a5362fc810294486daaff8adea388d09040c032008a5362fc98760288b5a285802e0f381e24b78102084820a01b80960a7a5a5040c032008a53600b81e22d6892a2958ade0088032240800e29c83bd028c02e00883ce00c89020038fd63f68df202880ae0ef40a300c8b5a24092b224e88420ef8776136402f00b80322d68022028a96294d812e074402f00880a207aa536332802e8d68fda39a402f00c802202881ea94d8cca07e893200b81022bb8f061fca2ee663932d07ec02202881ea94d81fa04bc14604b41fb02881d207ae512a44aba5074c02200c800e94d808663e92b22cf870a1fc40a307eacc61d2801e33981ea3f581d21dd817a529825e3d280a24ed425f4cb814600c8a162d6a24a28d870a2a7a0fd074c03207a8d023768df237a80220f3800e94d81d2097806e9d380ea10d827e2d68256296a24a393a2ee2a98c3a197427f008a53637c83ce003803282f922a013425f00c8d0294d81d20b3909a635824e11fa52a82f845248a83ce00c8e2219783ba01341eb07e800e00c802207a824e09593c218da4c22fc837e15e996a330827e09782e65dea2da0a690a605e42e77b585950a6c01e8b694a5097c00e07e801e10781ea09593c218da4c21f3802230f825d09fc0220f38485097c35211c8dae1279ed107ac0220f3800e18c82ce01ba4c22fc837e15e80ea07a41fb00883ce0038fda50081fa18c863a86b82ce15b806e930828a07a41fb3f6802207ea52a1a7a35907ec24e2bb8fda00883ce00386369308bf20df857a59f81eb330804d078c02200380af1dd8715019c3aa01940833f58081029c0e208080aa02b80a6428845106fe4c237c8212082806e04fa5124cbacc506dcfda3f5890227394a5067cfd624080824b7411b185a081019e732114401b37a8dda21d865d003c066046800e00c8932008801a15ea4c233098761b9870219e401b06d811a00c819e0068616003a0ae0198dea376892a24c836219781be8748a5a7cd8436084841106fc11a82b861682fa4169598411003c11a00c801a06f861606780223d2800e0ed41bf2d691c906dc59a006406700887f1006c11a00c819e008a322a44a5f20f8801aa9386b2003802265a851201985c9006c032046819e944abfe006a9128c8802216a8ada944806e97c85a291c8799067e52a387861aaa2a32225a412f4cb87f1046c0221fc87760038a25040c0227669dfa00787f201887761ef402f9c5a1c9008c746046805e04086521d180220be81020ce811a1fb81be01782fa05889d600b817a0c28c8233b895e16d9e3a7218dae6859e45040c11a07a874600480ca8c8811a017821600882fa1fb81be058a06e067801e5e881b60ec812e00b817a3d288221198e3e66f8102a3f9f76192903106dc0ca820419f01782169c9819e0899e89067c0ca8c8aa6e2e28b8281b801205883b206786da099419f0be816205e8cee66f830a2a18a7e1bd89020328042058812e4b782661aa8466273917eaa39a16730412f42397a2663411b1d1811a00480ca8c88fda3f580220be81be3e1812e06796a6007816205e917e7db89ce33ea8aa7199fca809a05245d8ec6242812a99b419f046801200882fa06781e104bc0221d18fd604b41b311d84c9046c0220be81b24b7811a1d180220be833a06f862225e41b300887463f581b1046c7460088fd604681b3007812f0cb8375046c74600c890200882fa3f68fd60ef40231d187ee06f81620328022046812e961a21687ba16a09799820998a8a2a58aa601e845623581b23f58fda06d8df213983fe993953106dc746046812e00880ca1fba216961826687b8a96097807a06f8a8a2a9998223581b2115a59e85a82ee2da816276886521d986fa3838a4a16f83ee18887d906ccb6a085805e5f18b5a768aa0a23b871904bc11a1d1802208b81be05880ca1cb833a1be81b60998a1604b8b663f48fd6085805e2d6871a05e917e7db81fa06c8cee45c90761818886112a47e44b9fc61af868e515412f008874603281b6099811a0ce86ea3e1812e085805e3f7803e1e292de389816205e8b4ea729176155812a221a20620a94f104bc7460a881b60588fda9c79f6e04b9d8d06dc74600781b609f8fda0a8817a05880ca1cb93b65298f1639f8e3630c915509fc74606d801e0e0856200f41b71d1801e046833a1ba81623f48fd61e78a76017817a5298c821a385624de411b1d180221fb80caa9b8b8a06d8b8e04641b7961a2167a2411b0088746b1b80765a98012032a32206f81620ec86fa1bd81b60468fd23f5827e00797a229d950a5b7928e33ba052158937d09fc1b6032802209986da2ac80125a981620ec86fa1bd811a8c8894a) (ReplayFast.packedGroup 6 0x2a7a3160089ee2a1aab2e032810298791aa008839a0fa937500dcaee862802b1d1a15e0298216017a21603281025ca803e04b803600a80ee6e0983a292aa0900dc0ca0408216029805e00d806a885972a2bb8042008811e59482464bb94629ca814a2528bf622f9321052c03e017821623189d23618162221860a0da8cee0fc9e3900dc036663983a62b412f04084061e341031d1816203280a60088efe87d8102264860d040c022ab68e8a89d9932032a06a86b40b757495921d894ed029c022029ac8a1d180b602980120088162198853a20040b7029802290340a70298e8a0328e9681a8e8e00886e202d81023b8874600880ca2008772682aafd040c10600881628fc8efe00f844212f97162008772447854a4f540b742680a702980227b88c8a2bb80ca59fa3161d1aa6e200877293840a7008a4021988aee032821a1059da1020cd0217e400f00887f2008800e7e480a6020a74e2fe8b8664fa0ae9d480b606fab3a0e5813e051848aac7965e738800a040812e64d937504bcb86ace814a9e041030089f9282b93762d7894a27a85562b440b700887f20208022003867606f9f92029806e2b588869d38b86007ab3a04f854208289f61558259001c16e0018171020c0221fc877202980b601b80221fc874a06f800e0208e26949a52a1dd870a1de87061db8102159812e0678c2a3f694a605e8b4e3e193b68d0a22646184a29f1419f00887f21dd81be1c2877a1c1876e04b8de61078532158934504bc1be21a80360099a16335a432007820a0a9a6ae3798b622768d8a2cf81ea309896d040c1be00887f202980b6020806e949a52a1c18776186a4320038676040813e025a9269b2804a07f822a2a98985040c02202980b69d4843600387ba04b84a61289c1e6e89b3636e810104bc12e079849e0289e7e7ff82e272c412f6cf9baa7189c560758dae0b8410307582e103cd2864a74083008800e06f80a61fc80b67aaa4329d487761c2877a1c1876e03c8fda05e810237f899a04b80820078112529819e82f8f4a254822e742419f007806e2858b3e2d6a6922b89ce229786b2074868e33e9032599408302980b69d480f200381be90c80221fc87761c2877a1c1876e0408dfe3f68436020412f02980b69d480f200381be90c80221fc87761c2877a1c1876e0408dfe29f8b0a04b8a128738c069a481b6095819d04be75237f8fda10d812e020d2de9b89f6e07f80824a7412f2d88b0a007811240289fd040c17a3f680a602d806e00887f21d281be0039a16379820a4b794a6044810229f8b0a2a789428308a123d28e320ae82ca4dc41034b7817a7aa81022858ae22cf8b5a8308a5e73881d220b86b233e88561a393c9040cf4a82f8e32252a96ea4540f300887f21de81be1bf80a602d806e9d480f2335886a1468d8a30980360e1863a3f7829622a826103cc0f202980b69d480221fc877a00f800e16781be1dda4324b78112282891e20e40f300887f2007877a00f877607840b700880b5029c02202980b70039f91029c0221fc80b604b82121dd80f20298df6a3e40a700880b604b87f206f82021dd813eace8b8603c84fa02995f6327837d03cc45259d8885029c0a6830812e0848fda27e80221fc82021db8776007800e3b98ef63ba8abe01d80f294b87d5029c0221fc81be04b820204fab3a2e58b861dd86fe13e9a16084800e0979eaa00780b61ee89ee27c89da09681c29da837e0e183e282a85ae0408eb202986d69c7908a33ba0f2654999260f9a1d04bc1ba2138022003825e4c680b659186760b3807607e8be6a9b82420c598d608b812e1fc874a182877a3d2937209f90d62b48fda4da425f7aa82be09794d506ec1be04ba43207e8be600887f2003867604f9a161dd877aa12aae206e9f220e18df62d888720408fde3b98ef6211427f14c9345097c2be128849e69541fb02d80221fc845259d87764dd40b700887f206f81fa08081be00887f21dd86fe4b782ce94a80b62f9994210e8ffd02dc0221fc81be09784ee1dd92dea1aa9862c681fa21380b62d6936207e874a0b3909a597822e94a860a0a594a6435877a4dc425f29f8b6a2a78479040c0f215940b706f80221fc81fa080800e80580b61678dfe10740b706f80221fc81fa21382020039eaa13ba4328058f862d08fd63f6825e1dd827eace8b960f780b626589fe29b80ee040427f00980160f7a9322e089fe29b838604082ce76498d6948425f008a72107ec76e38341eb28e8b5d078c5329b841d394a83861ac8b8a1cfab6e51f41bf008800e6ee40830208cfa05e40af3708dba7fb40a37ff8dae802402f7e3842a7ff400f028802e00887f202b932e98e877600392de06f85d102bc1d2008a5361fc80a200b8032240800e02b81e23f58fda05389cd078cce600380ae008a5362fc8f4a00c8f863428cc60788fd2068a71e2d481ea38984e2763a31e3c591763cf41eb008a53600c8fd2068a71e2fc8d0a3308f4a0f3800e65a8e3e6c5863a98d8076)) (q (ReplayFast.packedGroup 6 0x381230048345047c012169409b9318c2e1f1406b004817a986401b00680630038012201401b004a52a94d8cca2fa8d168d6808663e83ce0669b9e37c8dea047887e460922a01a8a42292812260a893a1ca8b363f88ede3918e5a1aa806206c86b2a4f801a82d817101ac012047887e460a52a94d8cca8d6819a6e78dda37a8df22fa8d1663e812e119845e3f88ede3bb81b201a819e026a9da099aa5a09b8b9a28641b30048062766845612e842a1f4951d04bc01294aa5363328bea345a35a0669b9e37c8dea047887e4608062766813e663809a11584ba10aa4de54780961ce851d048ca4e292a365047c01294aa536332a35a0669b9e3768dea37c8bea345808663e83ce047918248a8122292982a24ea3661178b363f88ede3918e5a1aa80621aca93e00682461a083c21e58a45048c012047a52a94d8cca8d6819a6e78dea766806204b809a115842a548409b004a52a0669b9e047a536332a35a3768dea37c8bea02198fa0f3806a067809a9228209026c45a1178fe23b78eee09c809aa4f804a41f812104bc01294a819a6e7806204795ea94d8cca8d68dea7668dda2fa8d1663e822e33986b20998e6a999aa5a66386ca6e08ede2e6846604b81b2067893ea76887906cc45610a96f619c96ee0c096bd047c01206ca52a94d8cca8d6819a6e78dea766806210a811d06cc01294aa536332a35a0669b9e37a8df22fa8d1602198fa0f38a4e292922a234982a1ca819e07d8fe1047c01294aa536332a35a0669b9e37a811e0678456162419f004a52a94dab220bb83ce01a84da1b487a2922965d047c01294aa536332a35a0669b9e3768bea02198fa0f3811e01a810a98e82620998466087845e3f893aa09c411f004a52a94d8cca8d68dda37a8df22fa8d1663e83ce93788d20479c5a922807a248893206182aea2482c1066c01294aa5363328bea8d6808a3e183ce1a186b2018819a866819e5f4858e2e78ec292f9d99067c4c24e4419b0048f860f3841a32b417b124849e6e241732e8804a091821e089867e1a0401b0f1801905bd82e4f1973a14996d9058c0121f7a805025cfdaac88e5a3898fda3e1809605b816205c834257341731ce95ba57089be990a41a43f416f02580123f6816e03685c64d495ba33e89be7088df270640973f6809605bc39257340970258e5a3f68fce3898f861b4828686b822e03695d25708ab607b40973f68eee05b82ee1b4965e8f1907e0a1a1ae025824e09da7a105bc16e573acbe5748f162d3920a1a186b2306959232b8ce63408dea33f864605c8e263cf9166863a33e1d285d505cc2961b4416f0d081634d4873a4db40cb00485c20e240230088efd030c0121f7407701e97d5008c0120088c7e3259bba7e4837e87d80761bf8639008c0121fc8021017c37e87d8076154402331f8c9600c837e87d802201d863900cc0127e440230048c7e1778b6e3198c960dfa1f682b807635c819a00a871215986a21c3859a0308cde2cf803237d802100ce0ae2528b5d00ac0126ee40235ea843d004c19e00c80129c180320178161004c74600c805e032802a1d1801200c821605c802205ba8868578a861b6876900cc03200a816200480ca97c80228fc81b505bd9f611c99f1058c02a0048172058874605b81b20088a3d05bc746008802a00490362e280ca05c81620ecab6e2004033b04874500ac03200a8172032817a1898172768874605e817205880ca10c876e05b874505ec7462e2803200a817a06f81b74fd819d05ec19e0088522446403305ca50e768819e05880ca1d1805e00c8cfe34081be07581b6099817a34886b65b241b705ca50e76881621f881b612a41d71d18172768805e00c8d0233f836609a802205881d61f886f21bb81b683f850a8fca5c21da41d71d18172768805e00c8d0206f8cfe943819e05880ca099817a348868a0a8939d074e40606be3ca06a419f1d181ae00c819d06fc0ca01080221de85f906bc19e05c8022032926206b80128c8a912aff8f4a0178a0e17d84721da9c7106ee1fa4278f7d06dc0ca972817aaa541af032a512067c02210f417305c874505ec0ca010802242f8ade18b41731b7816f0088801052caf2489411f2a1a429040cbeaa9840ef11483ae11583720318505029cf260304037685a65900ac0222bb80a600a8e9683d828e19b8746308ab5100ac102032861e2ec8aee008802ab0b811e02980ca1d1814a51883d2040a61e03b91aa00d82ce00880ca6e0998e4dd81ae0fa884e503414b04780ca04080a61d1a61e03b8aee008802ab0b80423918e52031814a0b38a16292816276884ae1c6414b197803104bc79692040ef03b811f00aa6fe5d540ef00880a603281025ca816203ba1ae0a1ab2220086de1f840ef2bb802200aac2e0299a2603280ee324965a4dda2161d140ef032806aaa182c62bb802200aac2e0299a26040972a04780968ba80ee5ab965a4dd40ef636937500dc0223a3a15e8e2ab2100ac02a00da15e2bb80a642682de) (ReplayFast.packedGroup 6 0x1882ba0ac8d720b1808a3fb8fe69308ede023a986078886a90b408b01882b20ae861a2c68fee3f9a4c23ba81b23cd8f6a022849e03584a27188dae71540d701896321ce95c5022c0623f98f523fb8eb293083e2003808a129814e1a484de13480d6383819d0b1c0620ae82b22fe81fa3fb86123f942bb2fe82a607baa6210f42b394aa3220ac82ba2d68c06a5889122a282c30189ca90aee52a8c882b2018a5260058bfa0a9a4c239c92ee39a843e2e68e8a11989363f984f6aa342b300aaa4e25aaa590a9c06240142a301895c90a6c272ab6428301895c509fc06248940233968021032c01a032426f3bf8f0a3a4827109ac812738401300484b902bc01202b426300486e5097c0120ac425b00482e5095c01219d425300485d1021c0120214243004830d08ec01261d4047004804508ac0121e4404f004804d089c0124e142170048421045c01204541fb00483cd000c01200041f7004933907bc0127af41eb0049ea9079c0120f9403b0048039078c0128b941d7004a805073c012a0041bf00498f906dc01276641b3004a245067c0126e8419b0049c1d062c012705417b0049fe905ac0127b041670049ff5055c012800414f0049c2504cc01277f412f0049fed048c01269340d70049b35034c0126ad40cf0049ff902cc0126c440a312784a6003409f027801202884a670640a312c8169027c00e1279c49023c012190408b00484a67074077004848d017c01294d405b004a51d015c0126e7403711b9efd007c31eac8400f004834600380121038036007935100dc01200d4053685802900dc1e6708402f0048089007c01200b80620048056007805272c807680284de00d840e5ce4057004805601d94ae0284057004801e0149cb201da00a13780360159ffe02880d25aa4057004805600bde7e016801200b9f91015c012007803667299ce30883d676b92b60098b861198481007c0127e480120079e7e016802f004807600b80a29d4805500bc0120149cb201da00a13aa0f241784de071840e15c401f00480366ee84ee7f5802e017808e02796f286a9ffe02c9b0692b801e1f296d902cc012224a0ae7f9409f014a005023c01200b805e6ee84ee027843a023409f004805201da9426ee9cb280280365c289567fc89ee02788fe2d0405f0048076802803667299ce36c80a2804849a10e8be686a8ae63ba8ee6017ab2d00bc01201da00a00d83e200b8db60289ff286a88c602c402f00483e200d80ce86a802d033c0126ee84ee02780b30539b05027c01219d805200d806e04282821fc8731023c01221f80760289ffe0149cb280284de00d81c604383a66c19f8e569808e1a686a64188571023e4a22dd86964484077004803201d9e7e00d9bba30b84f622e98ba9104077004808e01d819a6c140932f785b1023c0126ee80127ff80120149cb2135905640b84ce02480360719c2204c81ce059894e0c29fd613f8d923da834501dc0be015c202014c0126ee9a16004805607f9b0670880526ee9f9200d81c667299ce802809e028808e79f80b201d408f13c92b501dc3fa02384d2411405700480ce048800e7fc867600d805636d8dca8029ffe3058be20358caa199817e062819205ea3e60918075035c01203540cf00480ce035dff20278dca7ff8db6802812200380363fb80123279bae7e3840e79f83f654740cf0049ff20278122003840e2529799027c12200d800e015d5c60cc833e29d944500dc09e0338206033809e01580366eb812e37f40cf00480ce7f9809e6c1803607189f605583467ff8de62248bce802842e9b19126403800e1f980d5053c4267e340cf00480cd04bc0126eeab32081409f0048056027803604b89f605583467e4800e01bac5e05c88128038bae0538962572412f004812e37f819b9d49f9104bc012015809e00da6d613d9bb9034c42a7e3405700480567f980cf00da0ae7e440570049e7e03380127ff80566c180d272c81fe25e9bb9034c0122f38d9e071809213384d60b883a241587ba40b808a708830609440cf0049f920049e7e015a7526c1405b0fd9f8d015c012100801200d812e01580ce21f805a7f9a0c27e4405b0048d9e07184c62239ffe0559ff1015c01201680567f9a0ae78240cf004808e00d8d9e07180d240490f20339ffe1318bd2102839e7f99e0a2f2807e8039712abb40cf00481c60d1801237880ce802403700c801206680367ff419b004819a6c19bba70883e204b81c6326843a8309e7e7f981567fc82062239a16793a00aa289001055c01237d834500dc0120669b066ee812e30f84520679cb208189f60d1a0c200d8155067da163838dfe85a89e61fa419b0049bba36781c610d844279f9ffe05382e272c9a1607f8dfd055dfe632ea009053c012103412f0049f9204ba0aea6c412f004814e0d189f267299ce6eea9b25c88036937807e2ff8dfe83197d62d68156117812e08e414f053819a0418179066c06e27c83d905ec12e489417301b864e10d8b820df412f))) (q (q (ReplayFast.packedGroup 6 0x330a0e6000807a3b98ef682e820204e8312836a6de07040d30848151014c12211c80d1010c18a11c8169004c012000804202281f201e820e3a3811e0a5827d010c34e004c1f2054801201489f608980ba00b80568308041014c2066858e05004c1f20548df2004800a01441f305482123329835054c0da07c81f604882c61568562054800e0c18282089c92a37b8df227a822602e42db3698dba05542c71298121014c2060148bee0b6420308082c50bbd64e13c82c721380d90adc2860a442b35388332008404301082c5004c8d200480b90abc9f602e42930a48a3109bc9b203a425322480b9088c86202e40db0368221092ccee0c04233140805d00fc03e047aac60a040530148dfd018c0621f040b701880b508ac06211842230189351085c0621ab41cb018851506fc06208541b30188e41052c062a9e4147018904d050c06232b4117018970d044c06235c40ef018920903ac06256f40cb0188fed02ac062564409b0189431025c062573408f018920d021c062481407b0188fe5008c062551401f01894ed006c3ee1138219002c0620028b1a2cb8b222ce81fa008892a33f801a01781460bb870e60a82f2ac8827e092834a01e8251006c02233f8bee24a81fa8c8a0ae0068c96776826e19183163768e5a09ca0be2199b1a10d8c39006c06201fa0ae8c8802233f81fa006800a2ce8b222cb8b1a08581460bb982a0bc829e1c1827e03a801e03b8c9a82f4023018801a002972200c89f227aa3222ff807e21480223f897d210f40230189fb21b4401b07e801a82b803207e801a82b800a2fb8cfe008805d007c28a241401b018801a33f8d46831800a2ce8b3633881462c88b2e2c682ee9e082f23e08aaa00ca32282f8906489401b0068d022ff8031006c00a008802a006807e017401b0028b3a088801e3dc969217e87028768022229801a023822a049401f002801e008cb3a2c88b2e2c68b4660a401f088800a2ce802a017892a2298dda01f8f82007845204780d609f820a02a813a0aba6c289ea4a5007c11e035810609f400b01881be008892a2fb8cfe0078dea07e808600281b28c89dda0c58e5a09ca0be0c3810e6c640870088086032805d007c0220078096002c0628c8800a35ca0fd025c086007c0222fb892a007811601881fa0178056381814a0cd97d1007c06200889322fb892a06f83560078096aa78c9631b82b61c78215025c0620d58b1e0cd809682f809a0728215026c356776a3f2b0b8231025c06204382066858142085401f00889322fb892a06f801e82f806232683562c78cfe2208e060cd8216026845204482b1007e322008893224a81be01883562c78b2a0258e5a393865e0498c6e974822a922a98600740970188a5a1b4402301880328c8809627aa0be06f89f2249800a35c891a2cf831a0d58bfe008843e0c78dfa4fd83373db85f90c7c0620ad97d10c6cbfe8c88df600a8cda0c69dda0c3431b01881b33c88fe1025c1b206f8096b13809600c81be018802a10f8e0a3809a1640884420764097018ab2201880960478fe1025c06200c8bfe8c881be3259dda02583163c188ea2a889422d6a0be8cb86d106fe0ae06f892a00c41bf82b831a021c1be00c808683f411701790ae37a814a045431b82b805e03290ad0c5cc9618a430f0258629002ca16002a0bd089c02e089430b01895d10c1c06256e410b04280b90c0c73a00342cb23480b90a8c0623fb81ee10fa4c2015412704996120a883420cc833e4da95069239449049c2a20cc81250a6c9ae93b41270b2829a541894e04781250a6d5060c0829a0a843030b282a255780ba04789ae2b1963e96087560c0895a2c08af663c430343190ca43e918e99e8afa9a3429b0a684690b9c8e60b8e42602e42cb01895ca0538f750b1c22637c80110aec89a8a5417b00aa652017416f018816d02ec17a02e95e60cc833e03694f250d814e0a1abd655280c314d821902ec0c20be80ba57a40c301880c247494f1083c0623fb800102ed4f21c8a13a0ae959657b835a0cd80da89380ba577822e08342bb84e95ee485869a1d4a2fa03686ce577429b0cf8332512a2de541421b086829a14a95110a6c062053857d09ece8e3da8d6a35d8299099c27a00e421b018951d010cdea37b8041078c892066417b01895b5032c7120328251052c0620528cae015414b0188032340835e3c696923f388de9b3ab21045c0623c897d23f8805502cc062052409301885d9010c17a02c888e033403b01081e23f38e8e1aca6669fd8d52351a3ea3c08c9637580921df821a099811600e421b00c858208682cd0acc0621b441e3b2f8aee09f41b300c802a084a75225e419f0188785053c0622bf410301891d1022c0620a9814e94a8bfa022a74e04081ee3f9805a5c941030a9819e040843d067c0620538bfa022837a3fb8fe605b81fa184414f017810200c408b018a52a0ac861a0db82ba022802a8d68fee3f98f1e02340d7018ab21023c06207e805a013a412489408b) (ReplayFast.packedGroup 6 0x9f4003002830e000800a0c3807a010830200a8056010805d00ac04200a405f1279c6d011c00a0c38045016ce8e004810619a8295013c25a93080a1012c3620d7402b07581b1004c00a0c3803e00d8c3e00283020c3826626680129d4803e010809633b820e99c910644e8dd234781b21e981c9004c13e00c400b004805a002839a00f807a00a85920a4827100ac00a016807a0e68055004c94a016800a0e68076029807a07b400b01681fa01d802a018807e002894a01780120b2806e6cea62e038820a05da48a01281be9fa9792046804d017c00a252804200aa71607081ee9d480ad016c1fa0168062002894a3408cfe03180823768569016c06607e805a08280da05d80720c9405b252807601680a601740c71ea8065016c94a930805a019c07e01940a7332a4c2872a9ea0b2407f01d802a002807e252a7160b280a6004c1e2922801101fc04209f81a207b843e01f80af92281e101fc1069d4807d01dc02a019800a2528076017a48a0824077019800a2528cfe340804200a807607ba71603f82ae04383d901de48a0b7a2c1019c02a011c03e00dc55e14c8021004c01211b816500ac09600d802a00280460ab80120838212051404700a800a2528036011810e05282c9011e62e06d806a04c888a0d4810a0b0402b01d819e00d80460d1894a42b803200a850213fa0ae0788586066404702580761ce80ee067811200d940203980ae24c8bee444aa620318046017826219e836e019829d039c06a93081dd02bc09601d873a00f80ae1f3818502bd22a01d819e00d815206d805e04c888a03f80e605a820901dc03e00d80ae01d87ce01a8dca06d419b03880fa0794147066849e051414b02c810698b40a798b810609f407f382a62e068403701fa4be0258bda3398c3e04f83569d4813a08380363428a9a00280a60c281262d38aca0b68e260529ce202c403701f809604fa752083835692f8bda2e98cfe332803e010818600d807a0328ee69b7418727082e609b413f2f681c2a98805d01fc25642b894a00c802a9d4a32201f81da04f818613e8586012404700f8bee82baa62011405710f87ce01542cb01a813222281b509cea6207b40ff03f82720b242df04381e10a4cbee2f8834509dc02234c80e9097c2ee01740530108051055c02234b830901dc0763728db6055419b26b80e9062c27600f4027009829104fc02a04f81d9059c2ca066818904bc102007407704b8dae0594047097804636a8075034c0d20b743630a280de81e435f8eb804a09380f60b3435b063a2fd0d4ca8a2a980b90d3c10a8c5434b1cd86b10bcc2f200f43471678dfe00f428308882520a04317010aa3a025431306383161eda34d090c03e090831100ec03a00f42af0ab82c90cec2ae00f4337738ac7e389a252049429305d82910b4c0d204282d10c8c10a034a3c50c7c10681e43171ed83150c6c10a078431706383210c4c27608880b9084c30206581e1071c1c628140db08480d9082c20a036426709980d9094c25203640ff03f80d90abc2ae036410f04380d9039c0e6036410b04280d90c3c9f2036430327680d90bcc9e603641ff07f80d903ec0fa036419706580d9063c18e03640e303880d9060c182036418706180d9064c192036417705d80d9037c0de03640f703d80d905fc17e03642db3e2a83d0b1cf2a84d42bf2d286b906ee11e06e42a721f884902ec8ca02e428323380b909dc9de02e427320c80b9099c9ee02e425327880b903fc0fe02e424332480b9043c10e02e423f20d80b908ecc7202e423732180b9039c0e602e42272b980b9083c73a004420736780c907dc8a202f964507cc102049410704180d907acaa688440af02b800d076c1da078c20603641df090849e11b9bc5070cdea068416b922816a09d41a30108055066dac222288966af418b7bd9eea2239ac5054c8d202e8012062815208f888e1249a85062c8d202e8012062819a22581dd066c236004418b2228892845413304c849e1434133062849604c416b13e8585054c49278b40cf26f8305028c0a2272819900dc036033414770e9a5271188d209441030108101025c0960cc950a0cf944eb0f90e2025413b0678011048c042015880e10f40430108145035c1c603540d32ba80b9010c14201082a605082664908fbe03b40a70d58be6319827219180a5022c7b682e40630029229014c0620454043047827d000c07a000402f23580b9004c01200382c6010805202e80d200b843e02284a637d81e2062408b004802e10f803e01e80120038cee047950a0cc8095014c152084815227d803e004800e33c815227b82c607a82be50ea2de08a4043004800e00a815201080d227d88b200f82da6858201010c01200ca0c282f8b5a002a322054808a296827e04781a1004c01201780d204e972e04e80ba00481220968042224805104ec0d205489f604e4123034815237b812204ec9ee0d341230348dee004805e2fc826208e815207e834e92fa1caa93977a24b89da)) (q (ReplayFast.packedGroup 6 0x938139009c096004803e00cac3e0078f160208b560308f5200e800602c80f203a802a009a67243e90fe863a17285e8f3e5f680a900cc032026403f3d4802201d80120258f163d4814200c809a00e8122001803e00981aa43ea18e0338f62007819201140270428025011c75e89980a900cc0320aa827d00cc01201080b22b3a5ee43ea18e00c8022013ac3a04180e900cc0fa01840270048226094828201780e1004c056037813203f833e02d8286004804606080262b882460b5402704c8046063813e06480ae016812e0cf80b6009815a0518286010838e045a6420a6910204290f600c8052049831e086404704c833eaac80b500cc69a04a80d1009e16a04c401300582860094007049810200c8126028804601f801202380860088b5602c9a0e44090f643fa17243ea18e2b2818e87e94c6899830a01e80f20449ca24098005028c01e01f81d5011c12602c807e2d580c2683910644e803e02880ca011801d032cd1e12d8f7e0118075028c05208680a2230811a30f80460c2810e00781ba114400f04780ca1cf800d054c2520b840df0d08055017cbee01780de0b8403700c8095006c036006414f09d801901dc1560064003006800201d4073006800201c414b00082a5051c002566413f000954d01bc00201b801904cc00208a412f0068002267412b2598019019c06600641230008215047c002a2d8019046c5f20064117000ab0d044cd1a0064107269801903fc00248740fb8e4801903dc54e00640f38278019039e84e006405f0178019038e30600640df00680029ac40db8818019033e20a00640cb33b8019030ccea00640b7000943902cc9ba00640af00095f1028cdd2006409f0008b5d024cc4a00640833e3801901fc206006405b34c8019015c0020c1405314f8019011c546006403f152801900ec0460064033000801aa2d8249006c00201580520c28306010803200f80ea00680aa0578022016803a053801d013cf16025403f00c80920008042016804e06280520c181aa43ea18e015830a00f807e008406b85a801d00fe43e00f405b00080520338031013c00201580520c28042016802201380ea34e8215013c05a00c80d6013800201480420c181aa43ea18e00880560c28096532806385a80a9013c0020138032035828601483060168022015830a0108222018806a97b90fa863807f006809653280a901ac2220148b6203b8aca2ad8126570808208f82e9006c01a00c405b00a8031015c11e00f40530d08031013c09200c403f0358033000803200f804e0148042015805a04980960cc8b4e53d827e2b280be042810606a89b608691021b08c4e42ea1feac940570588031014c03e00c87aa073404f028803100fc00200f822a000803e045aab2000803e01395f2581921e00c815a01481760638182553875634e83164639192432812a045828601582460b489ae39d40570008042ac3a67a0c84053000803e08a404f000803e013819208a404f0bc820900fc03e0bc820a014803218f8032014803e06582f2010833209f82b201381aa43ea18e00c806a049805604180c101ac032260809500fc05200f80320cc94f9014c35a85a803e014819258680325548756010959e01a833a036810a1eb406b3a189b62b185ea0254053000820a0bca2668ba8286014403f00c803e0cf827e053809d00fc04200f815a031833a013c10a036403f26888e22d2804200f81aa43f90c2013891601faab201a407f0cc803101ac0021d0405700ca316025a33253a404f010803e06a910242e90f643fa1722178ac62688b4a00c81fa08080be04180f6037889e263821a0ad881a2438332025950e53f8f960cd834900fc33a0c6403b00082fa0c188e22d2804202a830a02d8e860258f1688a85ea46391922998a6a4328b060bfa33500cc06a000804200c803e02a83060bc833a03a8ac606a80c643e9102056a18e43d80961aca9f2049803a0c2a22a532801e8bf802100cc0020c1803e0258cfa01080ae01a82f20ce805601380ea06a80c600c90fe05690c208082be9a4817220780f2570802202c810609a406b0008306036820a01a807e26d8192042827d031c1ae9f840af000804204881ed00fe16a00f80a704b812500fc00202580420c1a16a00f830a33e827e8c5810a86881aa08b90fe8d2a172570aa76893819d01fc00201f40a30838095027d4261959451020c226090407f0c189a203a407b1b1809a1a980a901ac002077806a203809d004c02a0044077367a6f101ccd9e071406f3678179019cd9e05b403fa8f803d018c8f200f405f367a8e9016cfce00f405737c803d013cde600f40473678079006e16a0354003006800200ac14e035401b000801314b855a008400b01080ea0aea671000c00a099830e00f80020868c4a004804e06d4003011800200280420c3801a00a82a1006c002011831209f81060008046004800a0c3801a01680caa7f401b097801900ac1fa00a82020638232016827d00ac10603ea1c6) (ReplayFast.packedGroup 4 0xd80060078002002832a02681f20a3832e0c78065001e16a0024003002806a025801201080060be800a00080ea0cb80260c2800aa648b32360819605480162654003004804225380d600380c6000815a082400f0d3827d002c01200280260c28b6601080b2003801a02580063a3802a008a6425e795c202682865ba402b004801a009830a01080960018e8e03a81d2347aa8e053402300480c203a90fe43082be206910644e80260c28042001822600880ba00b807207f922d008c012009830a03b8c3e08e823603d8136347808a053401b009830a00291d6006400f002802607a8309002c0d6003800a03a8222005c0122d28042036910242e8ac602c885a2a9801e09f8102049831e086809207d400b2a9801e253827e04081260c7821a00480b2025964602f810a0248009003c01e029827e03580960048b4a01080aa00a80221d6803203690fa43180e603a801600386b1005c012009830a3c88b6603b9fb201295c202780160bd817e23da08e207814a2cf827a6794033009830a3c88b6603b810aa1a813a7ec804a02787260b1806d00ac012009830a3a38f221e9aa8e0698d1e03a81d204282ce81e821e0a281e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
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
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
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
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  intro h14 h16 h22 h24 h48 h70 h78 h88 h92 h93 h112 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32092 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 3 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z997,(zp true [7,41,59] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(zp true [41,59,62] [] 0 0 (by decide)),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨Z2574,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u70 70) u92 92),Z2574,Z2574⟩⟩,⟨⟨Z181,(zb 47 2 (by decide)),Z181,Z181⟩,⟨Z1190,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z1943,(zp false [17,33] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2772,(zp false [9,20,57] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1332,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),Z1332,Z1332⟩,⟨Z2098,(zp false [39,53] [40] 1 0 (by decide)),Z2098,Z2098⟩,⟨(R Z2890 u88 88),(zp false [17,29,39] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z729 16),(zp true [41,62] [32] 0 1 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1504 93),(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3101 u92 92),(zp false [20,51,53] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 15 4 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1031,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z1031,Z1031⟩,⟨Z1775,(zp false [3,53] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨Z2645,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z2645,Z2645⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 57 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u24 Z1209 24),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1993 u70 70),(zp false [18,33] [40] 1 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2810,(zp false [9,30,53] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z488,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78) u126 126),Z488,Z488⟩,⟨(R Z1359 u92 92),(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2197,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2197,Z2197⟩,⟨Z2970,(zp false [17,51,63] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R u93 Z1546 93),(zp true [22,31,62] [] 0 0 (by decide)),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨Z2329,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),Z2329,Z2329⟩,⟨Z3180,(zp false [24,29,57] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 26 2 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u22 Z1102 22),(zp true [11,25,26] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1838,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z1838,Z1838⟩,⟨Z2667,(zp false [6,17,29] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨Z331,(m.conC 6 (by decide)),Z331,Z331⟩,⟨Z1278,(R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u78 78),Z1278,Z1278⟩,⟨Z2041,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2041,Z2041⟩,⟨Z2833,(zp false [17,18,57] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [22,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1414,(zp true [14,37,59] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,29,63] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z933,(zp true [7,14,55] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1604,(zp true [25,59,62] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3263,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z158,(zb 37 1 (by decide)),Z158,Z158⟩,⟨(R u24 Z1151 24),(zp true [11,41,59] [] 0 0 (by decide)),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1880,(zp false [9,29] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z352,(zp true [11,19] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1312,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),Z1312,Z1312⟩,⟨(R u48 Z2066 48),(zp false [29,33] [40] 1 0 (by decide)),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R u24 Z2856 24),(zp false [17,24,39] [] 0 0 (by decide)),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z589,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z589,Z589⟩,⟨Z1431,(zp true [19,26,38] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk43.2.1.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3070,(zp false [20,29,33] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z980,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Z980,Z980⟩,⟨(R u24 Z1630 24),(zp true [31,41,62] [] 0 0 (by decide)),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨Z2522,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩,⟨(R u48 Z3281 48),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),(R u48 Z3281 48),(R u48 Z3281 48)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 3 5 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u24 Z1001 24),(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z187,(zb 48 2 (by decide)),Z187,Z187⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1964,(zp false [17,53] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨(R (R Z2784 u86 86) u126 126),(zp false [9,24,33] [] 0 0 (by decide)),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1340,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78),Z1340,Z1340⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [51,63] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk49.2.2.2.1.1,(zp false [17,29,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z764,(zp true [59,62] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R u93 Z1510 93),(zp true [19,41,55] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk109.1.2.2.2.1,(zp false [3,29,63] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3105,(zp false [20,53,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 3 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1781,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1781,Z1781⟩,⟨Z2649,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),Z2649,Z2649⟩⟩,⟨⟨(R u22 Z263 22),(zb 59 2 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u24 (R u22 Z1213 22) 24),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z2002,(zp false [18,53] [46] 0 1 (by decide)),Z2002,Z2002⟩,⟨Z2818,(zp false [9,51,54] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z500,(zp true [14,31] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1364,(zp true [14,19,62] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨Z2202,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2202,Z2202⟩,⟨Z2986,(zp false [17,54,57] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1579,(zp true [22,59,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u70 70) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3211,(zp false [24,33,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 30 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u24 (R u22 Z1106 22) 24),(zp true [11,25,38] [] 0 0 (by decide)),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1853,(zp false [6,17] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨Z2671,(zp false [6,20,29] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z335,(zb 62 4 (by decide)),Z335,Z335⟩,⟨Z1283,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),Z1283,Z1283⟩,⟨Z2047,(zp false [24,53] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2837,(zp false [17,20,29] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1418,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1418,Z1418⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [18,53,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z957,(zp true [7,19,31] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1608,(zp true [26,59,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R u48 Z3267 48),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨Z164,(zb 41 0 (by decide)),Z164,Z164⟩,⟨(R u24 Z1155 24),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1886,(zp false [9,53] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u24 Z359 24),(zp true [11,35] [32] 0 1 (by decide)),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1316,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1316,Z1316⟩,⟨Z2076,(zp false [29,54] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2861,(zp false [17,24,57] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨(R Z613 u80 80),(zp true [35,59] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1436,(zp true [19,31,37] [] 0 0 (by decide)),Z1436,Z1436⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3075,(zp false [20,29,54] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z984,(zp true [7,26,62] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R u24 Z1636 24),(R (zp true [31,59,61] [] 0 0 (by decide)) u126 126),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3297,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 6 0 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1005,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78),Z1005,Z1005⟩,⟨Z1754,(zp false [3,20] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z191,(zb 51 2 (by decide)),Z191,Z191⟩,⟨(R Z1199 u88 88),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,(zp false [17,63] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨Z2789,(zp false [9,24,57] [] 0 0 (by decide)),Z2789,Z2789⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1350,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78),Z1350,Z1350⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [53,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2942,(zp false [17,33,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z775 u80 80),(zp true [7,11,22] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1516 93),(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk109.2.1.1.1.2,(zp false [3,39,54] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 23 2 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R u93 Z1088 93),(zp true [11,19,26] [] 0 0 (by decide)),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2654,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z2654,Z2654⟩⟩,⟨⟨Z320,(m.conC 1 (by decide)),Z320,Z320⟩,⟨(R u24 (R u22 Z1217 22) 24),(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨(R Z2020 u47 47),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2822,(zp false [17,18,20] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),Z1385,Z1385⟩,⟨Z2206,(zp false [3,6,39] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R Z2993 u126 126),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1591,(zp true [25,26,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R Z3235 u47 47),(zp false [24,51,53] [] 0 0 (by decide)),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u24 (R u22 Z1110 22) 24),(zp true [11,26,59] [] 0 0 (by decide)),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1862,(zp false [6,30] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨Z2675,(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),Z2675,Z2675⟩⟩,⟨⟨Z343,(zp true [7,14] [32] 0 1 (by decide)),Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u48 Z2051 48),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2841,(zp false [17,20,53] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1422,(zp true [19,22,31] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,24,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z962,(zp true [7,19,62] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u93 Z1612 93),(zp true [31,35,59] [] 0 0 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R u48 Z3272 48),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩⟩,⟨⟨⟨Z173,(zb 42 0 (by decide)),Z173,Z173⟩,⟨Z1160,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),Z1160,Z1160⟩,⟨bk45.1.1.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2731,(zp false [9,17,57] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z366,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),Z366,Z366⟩,⟨Z1320,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u78 78),Z1320,Z1320⟩,⟨Z2082,(zp false [29,63] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨Z2871,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [37,55] [32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1495 93),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3080,(zp false [20,30,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z989,(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),Z989,Z989⟩,⟨(R u24 (R u16 Z1642 16) 24),(zp true [35,37,55] [] 0 0 (by decide)),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨(R (R Z3313 u112 112) u126 126),(zp false [29,33,51] [] 0 0 (by decide)),(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 9 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1009,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),Z1009,Z1009⟩,⟨Z1770,(zp false [3,29] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(m.conC 3 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z1986,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1986,Z1986⟩,⟨Z2797,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2797,Z2797⟩⟩,⟨⟨Z474,(R (R (zp true [13,55] [16] 1 0 (by decide)) u14 14) u78 78),Z474,Z474⟩,⟨(R Z1354 u92 92),(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2177,(zp false [57,63] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2958,(zp false [17,39,57] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(zp true [7,11,59] [] 0 0 (by decide)),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R u22 Z1530 22),(zp true [22,26,31] [] 0 0 (by decide)),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3171,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u24 (R u22 Z1098 22) 24),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2662,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),Z2662,Z2662⟩⟩,⟨⟨Z325,(zb 61 2 (by decide)),Z325,Z325⟩,⟨(R u24 Z1226 24),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2029,(zp false [20,39] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2829,(zp false [17,18,39] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨(R Z511 u78 78),(zp true [22,26] [32] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1409 u92 92),(zp true [14,31,55] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z2997 u126 126),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z924,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z924,Z924⟩,⟨(R u93 Z1600 93),(zp true [25,55,59] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u48 (R Z2456 u47 47) 48),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨Z3258,(zp false [24,53,54] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1115 22),(zp true [11,31,62] [] 0 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1875,(zp false [9,17] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2679,(zp false [6,29,53] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨Z348,(zp true [7,59] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1308,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1308,Z1308⟩,⟨(R u48 Z2057 48),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R u24 Z2849 24),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [31,35] [16] 1 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1426,(zp true [19,25,31] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨Z2242,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2242,Z2242⟩,⟨Z3052,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z970,(zp true [7,22,59] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1617,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z1617,Z1617⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3277,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z177,(zb 44 4 (by decide)),Z177,Z177⟩,⟨Z1186,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u22 Z2750 22),(zp false [9,20,29] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1324,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),Z1324,Z1324⟩,⟨Z2091,(zp false [30,53] [40] 1 0 (by decide)),Z2091,Z2091⟩,⟨Z2880,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [41,55] [32] 0 1 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(zp true [19,35,55] [] 0 0 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2294 u112 112),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3092,(zp false [20,33,63] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z993,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z993,Z993⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(zp true [37,55,59] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3318,(zp false [29,39,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 3 1 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z998,(zp true [7,55,59] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨Z2575,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u70 70) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z184,(zb 47 3 (by decide)),Z184,Z184⟩,⟨Z1191,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z1955,(zp false [17,39] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2781 u126 126),(zp false [9,20,63] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1333,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),Z1333,Z1333⟩,⟨(R Z2099 u112 112),(zp false [39,54] [40] 1 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2891 u88 88),(zp false [17,29,51] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 Z730 16),(zp true [55,59] [32] 0 1 (by decide)),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u93 Z1506 93),(zp true [19,38,41] [] 0 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R u45 Z2312 45) u47 47),(zp false [3,29,53] [] 0 0 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R Z3102 u92 92),(zp false [20,51,57] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 0 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [11,13,55] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1777,(R (zp false [5,6] [40] 1 0 (by decide)) u70 70),Z1777,Z1777⟩,⟨Z2646,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2646,Z2646⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u24 Z1210 24),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1994 u70 70),(zp false [18,51] [40] 1 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2815,(zp false [9,33,53] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z489,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78) u126 126),Z489,Z489⟩,⟨Z1360,(zp true [14,19,22] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2199,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),Z2199,Z2199⟩,⟨Z2975,(zp false [17,53,54] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u48 bk45.2.2.1.1.2.1 48),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R u48 bk45.2.2.1.1.2.1 48),(R u48 bk45.2.2.1.1.2.1 48)⟩,⟨Z3181,(zp false [24,30,53] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z88,(zb 26 5 (by decide)),Z88,Z88⟩,⟨(R u22 Z1103 22),(zp true [11,25,31] [] 0 0 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1843,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1843,Z1843⟩,⟨Z2668,(zp false [6,17,53] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z332,(zb 62 1 (by decide)),Z332,Z332⟩,⟨(R Z1279 u29 29),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2043,(zp false [24,29] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2834,(zp false [17,18,63] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [22,55] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1415,(zp true [14,37,62] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.2.1.1.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z934 u86 86),(zp true [7,14,59] [] 0 0 (by decide)),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1605,(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),Z1605,Z1605⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3264,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,(zb 38 0 (by decide)),Z159,Z159⟩,⟨(R u24 Z1152 24),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1882,(zp false [9,33] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,17,18] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z353,(zp true [11,22] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1313,(R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u78 78),Z1313,Z1313⟩,⟨(R u48 Z2067 48),(zp false [29,51] [40] 1 0 (by decide)),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R u24 Z2858 24),(zp false [17,24,51] [] 0 0 (by decide)),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z593,(zp true [31,62] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1432,(zp true [19,26,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(zp false [3,20,51] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,⟨Z3072,(zp false [20,29,39] [] 0 0 (by decide)),Z3072,Z3072⟩⟩,⟨⟨Z981,(zp true [7,26,31] [] 0 0 (by decide)),Z981,Z981⟩,⟨(R u16 Z1631 16),(zp true [31,55,59] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R u48 Z3283 48),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 0 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u24 Z1002 24),(zp true [7,59,62] [] 0 0 (by decide)),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z188,(zb 48 4 (by decide)),Z188,Z188⟩,⟨(R Z1196 u88 88),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1967,(zp false [17,53] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [9,24,39] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z406,(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78),Z406,Z406⟩,⟨Z1341,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),Z1341,Z1341⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [51,63] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,29,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1513 93),(zp true [19,41,59] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk109.2.1.1.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,54,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 4 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [11,14,26] [] 0 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1782,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1782,Z1782⟩,⟨Z2650,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2650,Z2650⟩⟩,⟨⟨(R Z269 u14 14),(m.conC 8 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z2006,(zp false [18,57] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2819,(zp false [9,53,54] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z501,(zp true [14,37] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1365,(zp true [14,22,25] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2203,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨Z2987,(zp false [17,57,63] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1581,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1581,Z1581⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3220,(zp false [24,39,51] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 30 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u24 (R u22 Z1107 22) 24),(zp true [11,25,59] [] 0 0 (by decide)),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z1856,(zp false [6,18] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2672,(zp false [6,20,53] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨Z336,(zb 62 5 (by decide)),Z336,Z336⟩,⟨(R u93 Z1286 93),(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2048,(zp false [24,57] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2838,(zp false [17,20,30] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,31] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1419,(zp true [14,59,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z958,(zp true [7,19,37] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u93 Z1609 93),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3268,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z166,(zb 41 1 (by decide)),Z166,Z166⟩,⟨(R u24 Z1156 24),(zp true [11,59,62] [] 0 0 (by decide)),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1887,(zp false [17,18] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(zp true [11,37] [32] 0 1 (by decide)),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1317,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1317,Z1317⟩,⟨Z2078,(zp false [29,57] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨Z2867,(zp false [17,24,63] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1439,(zp true [19,31,41] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk43.2.2.1.1.1,(zp false [3,24,51] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3077,(zp false [20,29,57] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z985,(zp true [7,31,37] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u16 Z1637 16),(zp true [31,59,62] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3299,(zp false [29,30,53] [] 0 0 (by decide)),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 6 2 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u24 Z1006 24),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1756,(zp false [3,24] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z192,(zb 51 4 (by decide)),Z192,Z192⟩,⟨(R u24 (R u22 Z1202 22) 24),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z1980,(zp false [17,63] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨Z2792,(zp false [9,24,63] [] 0 0 (by decide)),Z2792,Z2792⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1351,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),Z1351,Z1351⟩,⟨Z2155,(zp false [53,57] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2946,(zp false [17,33,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z776,(zp true [7,11,25] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u93 Z1517 93),(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 23 4 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R Z1091 u86 86),(zp true [11,19,31] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2659,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z2659,Z2659⟩⟩,⟨⟨Z321,(zb 61 0 (by decide)),Z321,Z321⟩,⟨(R u24 Z1218 24),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2021 u47 47),(zp false [20,29] [40] 1 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2823,(zp false [17,18,24] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R Z508 u78 78),(zp true [19,26] [16] 1 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1397,(zp true [14,26,37] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z2994 u126 126),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z883,(R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u78 78),Z883,Z883⟩,⟨Z1592,(R (zp true [25,26,61] [] 0 0 (by decide)) u126 126),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R Z3236 u47 47),(zp false [24,51,54] [] 0 0 (by decide)),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u24 (R u22 Z1111 22) 24),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z1866,(zp false [6,39] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨Z2676,(zp false [6,29,33] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨Z344,(zp true [7,19] [32] 0 1 (by decide)),Z344,Z344⟩,⟨(R u93 Z1293 93),(R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2052,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z2052,Z2052⟩,⟨(R u24 Z2844 24),(zp false [17,20,54] [] 0 0 (by decide)),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z559,(zp true [26,59] [16] 1 0 (by decide)),Z559,Z559⟩,⟨Z1423,(zp true [19,22,38] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z967,(zp true [7,22,26] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R u93 Z1613 93),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R u48 Z3274 48),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨Z174,(zb 42 1 (by decide)),Z174,Z174⟩,⟨Z1165,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨bk109.1.1.2.1.1,(zp false [17,24] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2734,(zp false [9,17,63] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1321,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78),Z1321,Z1321⟩,⟨Z2085,(zp false [30,33] [40] 1 0 (by decide)),Z2085,Z2085⟩,⟨Z2874,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2874,Z2874⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [37,59] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1496 93),(zp true [19,31,62] [] 0 0 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3083,(zp false [20,33,39] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u24 Z990 24),(zp true [7,31,62] [] 0 0 (by decide)),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 Z1643 24),(zp true [35,38,55] [] 0 0 (by decide)),(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,24,33] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨(R (R Z3314 u112 112) u126 126),(zp false [29,33,53] [] 0 0 (by decide)),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 9 2 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1018,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z1018,Z1018⟩,⟨Z1771,(zp false [3,39] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 54 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u24 Z1206 24),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1990,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1990,Z1990⟩,⟨Z2801,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2801,Z2801⟩⟩,⟨⟨Z475,(R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u78 78),Z475,Z475⟩,⟨(R Z1355 u92 92),(R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2178,(zp false [57,63] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2959,(zp false [17,39,63] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u16 Z794 16),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1532,(zp true [22,26,59] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3173,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 25 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u24 (R u22 Z1099 22) 24),(zp true [11,22,25] [] 0 0 (by decide)),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨bk107.1.2.1.1.1,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2663,(zp false [6,9,53] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z328,(zb 61 4 (by decide)),Z328,Z328⟩,⟨Z1254,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z1254,Z1254⟩,⟨Z2032,(zp false [20,51] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2830,(zp false [17,18,51] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z512,(zp true [22,26] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R Z1410 u92 92),(zp true [14,31,59] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u43 Z2225 43) u47 47),(zp false [3,17,24] [] 0 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z2998 u126 126),(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z930 u86 86),(zp true [7,14,19] [] 0 0 (by decide)),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u93 Z1601 93),(R (zp true [25,55,61] [] 0 0 (by decide)) u126 126),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3260,(zp false [24,53,57] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 33 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1148,(zp true [11,37,55] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1876,(zp false [9,18] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨Z2680,(zp false [6,29,54] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨Z349,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),Z349,Z349⟩,⟨Z1309,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),Z1309,Z1309⟩,⟨(R u48 Z2060 48),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u24 Z2850 24),(zp false [17,24,29] [] 0 0 (by decide)),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [31,38] [16] 1 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1427,(zp true [19,25,59] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(zp false [3,20,29] [] 0 0 (by decide)),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,⟨Z3063,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3063,Z3063⟩⟩,⟨⟨Z971,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z971,Z971⟩,⟨Z1618,(zp true [31,37,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u70 70) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨(R u48 Z3278 48),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩⟩,⟨⟨⟨Z178,(m.conC 4 (by decide)),Z178,Z178⟩,⟨Z1187,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u22 Z2752 22),(zp false [9,20,33] [] 0 0 (by decide)),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u24 Z372 24),(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1325,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),Z1325,Z1325⟩,⟨Z2094,(zp false [30,57] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨Z2883,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [41,59] [32] 0 1 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1500 93),(zp true [19,35,62] [] 0 0 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3095,(zp false [20,39,51] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R u24 Z994 24),(zp true [7,37,55] [] 0 0 (by decide)),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3322,(zp false [29,39,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 3 2 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z999,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u70 70) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z185,(zb 47 4 (by decide)),Z185,Z185⟩,⟨Z1192,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),Z1192,Z1192⟩,⟨Z1956,(zp false [17,51] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1338,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1338,Z1338⟩,⟨(R Z2100 u112 112),(zp false [51,53] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2892 u88 88),(zp false [17,29,53] [] 0 0 (by decide)),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1507 93),(zp true [19,38,55] [] 0 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3103 u92 92),(zp false [20,53,54] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 1 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1779,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z1779,Z1779⟩,⟨Z2647,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2647,Z2647⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 59 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u24 Z1211 24),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z1995 u70 70),(zp false [18,51] [46] 0 1 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2816,(zp false [9,39,57] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z495,(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),Z495,Z495⟩,⟨Z1361,(zp true [14,19,26] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2200,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u70 70) u92 92),Z2200,Z2200⟩,⟨Z2976,(zp false [17,53,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1572,(zp true [22,55,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u48 bk45.2.2.1.1.1 48),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R u48 bk45.2.2.1.1.1 48),(R u48 bk45.2.2.1.1.1 48)⟩,⟨Z3182,(zp false [24,33,39] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 27 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1104 22),(zp true [11,25,35] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1849,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),Z1849,Z1849⟩,⟨Z2669,(zp false [6,18,29] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z333,(zb 62 2 (by decide)),Z333,Z333⟩,⟨(R Z1280 u29 29),(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2044,(zp false [24,30] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2835,(zp false [17,20,24] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [25,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1416,(zp true [14,41,59] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [18,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z936,(zp true [7,14,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1606,(zp true [26,31,59] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3265,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z161,(zb 38 3 (by decide)),Z161,Z161⟩,⟨(R u24 Z1153 24),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1884,(zp false [9,51] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z354,(zp true [11,26] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1314,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78),Z1314,Z1314⟩,⟨(R u48 Z2069 48),(zp false [29,53] [40] 1 0 (by decide)),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨(R u24 Z2859 24),(zp false [17,24,53] [] 0 0 (by decide)),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z606,(zp true [35,37] [32] 0 1 (by decide)),Z606,Z606⟩,⟨Z1434,(zp true [19,26,62] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨(R u48 bk43.2.1.2.2.2.2 48),(zp false [3,20,53] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.2.2 48),(R u48 bk43.2.1.2.2.2.2 48)⟩,⟨Z3073,(zp false [20,29,51] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z982,(zp true [7,26,37] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R u24 (R u16 Z1633 16) 24),(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨(R u48 Z3284 48),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R u48 Z3284 48),(R u48 Z3284 48)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 5 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1003,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z1003,Z1003⟩,⟨Z1731,(zp false [3,9] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z189,(zb 51 0 (by decide)),Z189,Z189⟩,⟨(R Z1197 u88 88),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1970,(zp false [17,54] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨(R (R Z2786 u86 86) u126 126),(zp false [9,24,51] [] 0 0 (by decide)),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1342,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1342,Z1342⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [53,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1514 93),(zp true [19,41,62] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk109.1.2.2.1.2,(zp false [3,33,39] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,54,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 5 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u93 Z1082 93),(zp true [11,14,31] [] 0 0 (by decide)),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1784,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z1784,Z1784⟩,⟨Z2651,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),Z2651,Z2651⟩⟩,⟨⟨Z300,(zb 59 4 (by decide)),Z300,Z300⟩,⟨(R u24 (R u22 Z1215 22) 24),(R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u78 78),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨(R Z2017 u47 47),(zp false [18,63] [40] 1 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2820,(zp false [9,53,57] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z505,(zp true [14,59] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1371,(zp true [14,25,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2204,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),Z2204,Z2204⟩,⟨Z2988,(zp false [18,20,29] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1589,(zp true [25,26,31] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R Z3232 u47 47),(zp false [24,39,53] [] 0 0 (by decide)),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1858,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1858,Z1858⟩,⟨Z2673,(zp false [6,24,51] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z340,(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78),Z340,Z340⟩,⟨(R u93 Z1287 93),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2049,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z2049,Z2049⟩,⟨Z2839,(zp false [17,20,39] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,35] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1420,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1420,Z1420⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [20,24,33] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z959,(zp true [7,19,59] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u93 Z1610 93),(zp true [31,35,37] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R u48 Z3270 48),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩⟩,⟨⟨⟨Z167,(zb 41 2 (by decide)),Z167,Z167⟩,⟨(R u24 Z1157 24),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1888,(zp false [17,18] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u24 Z363 24),(zp true [11,55] [32] 0 1 (by decide)),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1318,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1318,Z1318⟩,⟨Z2079,(zp false [29,57] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨Z2868,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2868,Z2868⟩⟩,⟨⟨(R Z615 u92 92),(zp true [35,62] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1493 93),(zp true [19,31,55] [] 0 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,24,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3078,(zp false [20,29,63] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z986,(zp true [7,31,55] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3308,(zp false [29,30,63] [] 0 0 (by decide)),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 6 3 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u24 Z1007 24),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1768,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1768,Z1768⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z193,(zb 51 5 (by decide)),Z193,Z193⟩,⟨(R u24 (R u22 Z1203 22) 24),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z1981,(zp false [18,20] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨Z2795,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2795,Z2795⟩⟩,⟨⟨Z455,(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),Z455,Z455⟩,⟨Z1352,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z1352,Z1352⟩,⟨Z2175,(zp false [53,63] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2947,(zp false [17,33,57] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(zp true [7,11,26] [] 0 0 (by decide)),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R u93 Z1518 93),(zp true [19,59,62] [] 0 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk109.1.2.2.1.1,(zp false [3,53,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 24 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u24 (R u22 Z1096 22) 24),(zp true [11,19,41] [] 0 0 (by decide)),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [5,27] [40] 1 0 (by decide)) u70 70) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2660,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),Z2660,Z2660⟩⟩,⟨⟨Z323,(zb 61 1 (by decide)),Z323,Z323⟩,⟨(R u24 Z1219 24),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2026,(zp false [20,29] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨Z2827,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z509,(zp true [19,35] [32] 0 1 (by decide)),Z509,Z509⟩,⟨(R Z1407 u92 92),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2995 u126 126),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u22 Z894 22),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1593 u29 29),(zp true [25,31,59] [] 0 0 (by decide)),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3246,(zp false [24,51,57] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u22 Z1112 22),(zp true [11,31,59] [] 0 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1869,(zp false [6,53] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2677,(zp false [6,29,39] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z346,(zp true [7,31] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1304,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78),Z1304,Z1304⟩,⟨Z2053,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2053,Z2053⟩,⟨Z2846,(zp false [17,20,57] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z565,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z565,Z565⟩,⟨Z1424,(zp true [19,22,55] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,18,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z968,(zp true [7,22,31] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R u93 Z1614 93),(zp true [31,35,62] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3275,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z175,(zb 42 2 (by decide)),Z175,Z175⟩,⟨Z1167,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),Z1167,Z1167⟩,⟨bk109.1.1.2.2.1,(zp false [17,24] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2748,(zp false [9,20,24] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1322,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),Z1322,Z1322⟩,⟨Z2087,(zp false [30,39] [46] 0 1 (by decide)),Z2087,Z2087⟩,⟨Z2877,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2877,Z2877⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1497 93),(zp true [19,35,37] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3089,(zp false [20,33,51] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z991,(zp true [7,35,37] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u24 (R u16 Z1645 16) 24),(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨(R Z3315 u112 112),(zp false [29,33,63] [] 0 0 (by decide)),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 9 3 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1019,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z1019,Z1019⟩,⟨Z1772,(zp false [3,39] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨Z2626,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 55 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u24 Z1207 24),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z1991 u70 70),(zp false [18,29] [40] 1 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2807,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z483,(R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78),Z483,Z483⟩,⟨(R Z1356 u92 92),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2193,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2193,Z2193⟩,⟨Z2962,(zp false [17,51,53] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(zp true [7,11,62] [] 0 0 (by decide)),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R u22 Z1534 22),(zp true [22,31,55] [] 0 0 (by decide)),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3176,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 25 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1100 22),(zp true [11,22,55] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1833,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z1833,Z1833⟩,⟨Z2664,(zp false [6,17,20] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z329,(zb 61 5 (by decide)),Z329,Z329⟩,⟨(R Z1275 u29 29),(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2034,(zp false [20,53] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨Z2831,(zp false [17,18,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [22,31] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1411 u92 92),(zp true [14,35,62] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2999,(zp false [18,29,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z931 u86 86),(zp true [7,14,26] [] 0 0 (by decide)),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u93 Z1602 93),(zp true [25,55,62] [] 0 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u70 70) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3261,(zp false [24,53,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z139,(zb 35 2 (by decide)),Z139,Z139⟩,⟨(R u24 Z1149 24),(zp true [11,37,59] [] 0 0 (by decide)),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1877,(zp false [9,20] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,29,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z350,(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78),Z350,Z350⟩,⟨Z1310,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),Z1310,Z1310⟩,⟨(R u48 Z2063 48),(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨(R u24 Z2853 24),(zp false [17,24,30] [] 0 0 (by decide)),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z579,(zp true [31,55] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1428,(zp true [19,26,31] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3065,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3065,Z3065⟩⟩,⟨⟨Z972,(zp true [7,22,62] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1625,(zp true [31,38,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3279,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z179,(zb 47 0 (by decide)),Z179,Z179⟩,⟨Z1188,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),Z1188,Z1188⟩,⟨bk109.1.2.1.1.1,(zp false [17,29] [46] 0 1 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u22 Z2754 22),(zp false [9,20,51] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1326,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u78 78),Z1326,Z1326⟩,⟨(R Z2096 u112 112),(zp false [30,63] [40] 1 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2888 u88 88),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z724,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z724,Z724⟩,⟨(R u93 Z1501 93),(zp true [19,37,38] [] 0 0 (by decide)),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk45.2.1.1.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3099,(zp false [20,39,53] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R u24 Z995 24),(zp true [7,37,59] [] 0 0 (by decide)),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3324,(zp false [29,39,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 3 4 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u24 Z1000 24),(zp true [7,55,62] [] 0 0 (by decide)),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [55,59,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u70 70) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z186,(m.conC 10 (by decide)),Z186,Z186⟩,⟨Z1193,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z1193,Z1193⟩,⟨Z1962,(zp false [17,51] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨(R Z2783 u86 86),(zp false [9,24,29] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1339,(R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u78 78),Z1339,Z1339⟩,⟨(R Z2101 u112 112),(zp false [51,57] [40] 1 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2893,(zp false [17,29,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z761,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),Z761,Z761⟩,⟨(R u93 Z1509 93),(zp true [19,38,62] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,29,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3104 u92 92),(zp false [20,53,57] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(zb 18 2 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z35⟩,⟨(R Z1038 u88 88),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1780,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),Z1780,Z1780⟩,⟨Z2648,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩⟩,⟨⟨(R Z244 u70 70),(zb 59 1 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z1996,(zp false [18,53] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2817,(zp false [9,51,53] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z499,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),Z499,Z499⟩,⟨Z1362,(zp true [14,19,38] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2201,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z2201,Z2201⟩,⟨Z2982,(zp false [17,53,63] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1577,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),Z1577,Z1577⟩,⟨(R u48 bk45.2.2.1.1.2.2 48),(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),(R u48 bk45.2.2.1.1.2.2 48),(R u48 bk45.2.2.1.1.2.2 48)⟩,⟨Z3184,(zp false [24,33,51] [] 0 0 (by decide)),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 27 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u22 Z1105 22),(zp true [11,25,37] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1850,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),Z1850,Z1850⟩,⟨Z2670,(zp false [6,18,53] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z334,(zb 62 3 (by decide)),Z334,Z334⟩,⟨(R u93 Z1281 93),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,(zp false [24,53] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2836,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2836,Z2836⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [25,59] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1417,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1417,Z1417⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.1.2,(zp false [18,53,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z941,(zp true [7,19,22] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1607,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z1607,Z1607⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3266,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z162,(zb 39 1 (by decide)),Z162,Z162⟩,⟨(R u24 Z1154 24),(zp true [11,55,62] [] 0 0 (by decide)),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1885,(zp false [9,53] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.2.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u24 Z356 24),(zp true [11,31] [32] 0 1 (by decide)),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1315,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),Z1315,Z1315⟩,⟨Z2072,(zp false [29,53] [46] 0 1 (by decide)),Z2072,Z2072⟩,⟨(R u24 Z2860 24),(zp false [17,24,54] [] 0 0 (by decide)),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1435,(zp true [19,31,35] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨(R u48 bk43.2.1.2.2.1.2 48),(zp false [3,24,33] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.1.2 48),(R u48 bk43.2.1.2.2.1.2 48)⟩,⟨Z3074,(zp false [20,29,53] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z983,(zp true [7,26,59] [] 0 0 (by decide)),Z983,Z983⟩,⟨(R u24 Z1634 24),(zp true [31,55,62] [] 0 0 (by decide)),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3295,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 5 2 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1004,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),Z1004,Z1004⟩,⟨Z1742,(zp false [3,17] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z190,(zb 51 1 (by decide)),Z190,Z190⟩,⟨(R Z1198 u88 88),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1972,(zp false [17,57] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨Z2787,(zp false [9,24,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1343,(R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u78 78),Z1343,Z1343⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [53,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z774 u80 80),(zp true [7,11,14] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1515 93),(zp true [19,55,59] [] 0 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 23 0 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u93 Z1083 93),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2653,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),Z2653,Z2653⟩⟩,⟨⟨Z310,(m.conC 0 (by decide)),Z310,Z310⟩,⟨(R u24 (R u22 Z1216 22) 24),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨(R Z2018 u47 47),(zp false [20,24] [40] 1 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2821,(zp false [9,53,63] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,(zp true [14,25,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2205,(zp false [3,6,29] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z2992,(zp false [18,24,53] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1590,(zp true [25,26,37] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨(R Z3234 u47 47),(zp false [24,39,57] [] 0 0 (by decide)),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 11 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u24 (R u22 Z1109 22) 24),(zp true [11,26,31] [] 0 0 (by decide)),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z1859,(zp false [6,29] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2674,(zp false [6,24,53] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z341,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),Z341,Z341⟩,⟨Z1290,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1290,Z1290⟩,⟨Z2050,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z2050,Z2050⟩,⟨Z2840,(zp false [17,20,51] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1421,(zp true [19,22,26] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,24,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z960,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z960,Z960⟩,⟨(R u93 Z1611 93),(zp true [31,35,41] [] 0 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3271,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z172,(zb 41 4 (by decide)),Z172,Z172⟩,⟨(R u24 Z1158 24),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1889,(zp false [17,20] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u24 Z365 24),(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1319,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1319,Z1319⟩,⟨Z2081,(zp false [29,63] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨Z2869,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [37,38] [32] 0 1 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),(zp true [19,31,59] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,24,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3079,(zp false [20,30,53] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨Z988,(zp true [7,31,59] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u16 Z1641 16),(zp true [35,37,38] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u70 70) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨(R (R Z3311 u112 112) u126 126),(zp false [29,33,39] [] 0 0 (by decide)),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 6 4 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u24 Z1008 24),(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1769,(zp false [3,29] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z194,(zb 54 0 (by decide)),Z194,Z194⟩,⟨(R u24 (R u22 Z1204 22) 24),(R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u78 78),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨Z1983,(zp false [18,24] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨Z2796,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2796,Z2796⟩⟩,⟨⟨Z459,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),Z459,Z459⟩,⟨Z1353,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u78 78),Z1353,Z1353⟩,⟨Z2176,(zp false [53,63] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2957,(zp false [17,39,51] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(zp true [7,11,31] [] 0 0 (by decide)),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1519,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1519,Z1519⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3169,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 24 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u24 (R u22 Z1097 22) 24),(zp true [11,19,59] [] 0 0 (by decide)),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [5,27] [46] 0 1 (by decide)) u70 70) u92 92),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2661,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),Z2661,Z2661⟩⟩,⟨⟨Z324,(m.conC 7 (by decide)),Z324,Z324⟩,⟨(R u24 Z1221 24),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2028,(zp false [20,33] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨Z2828,(zp false [17,18,29] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R Z510 u78 78),(zp true [22,26] [16] 1 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1408 u92 92),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.1.1.1,(zp false [3,9,53] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2996,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z923,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),Z923,Z923⟩,⟨(R u93 Z1599 93),(R (zp true [25,37,61] [] 0 0 (by decide)) u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u48 (R u16 Z2455 16) 48),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3252,(zp false [24,51,63] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 33 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u22 Z1114 22),(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1873,(zp false [6,63] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨Z2678,(zp false [6,29,51] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z347,(zp true [7,37] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1307,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78) u126 126),Z1307,Z1307⟩,⟨(R u48 Z2054 48),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R u24 Z2847 24),(zp false [17,20,63] [] 0 0 (by decide)),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u16 Z566 16),(zp true [26,62] [16] 1 0 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1425,(zp true [19,22,62] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨(R u107 Z2241 107),(zp false [3,20,24] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3047,(zp false [20,24,63] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z969,(zp true [7,22,37] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1616,(zp true [31,37,55] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R u48 Z3276 48),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨Z176,(zb 42 4 (by decide)),Z176,Z176⟩,⟨Z1185,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),Z1185,Z1185⟩,⟨bk109.1.1.2.1.2,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u22 Z2749 22),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1323,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z1323,Z1323⟩,⟨Z2088,(zp false [30,51] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨Z2878,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(zp true [37,62] [32] 0 1 (by decide)),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(zp true [19,35,41] [] 0 0 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk107.2.2.1.1.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3090,(zp false [20,33,53] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨Z992,(zp true [7,35,55] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1655,(zp true [37,38,55] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨(R (R Z3316 u112 112) u126 126),(zp false [29,39,51] [] 0 0 (by decide)),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 11 2 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1025,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z1025,Z1025⟩,⟨Z1774,(zp false [3,51] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨Z2628,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 9 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u24 Z1208 24),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z1992 u70 70),(zp false [18,30] [40] 1 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2809,(zp false [9,29,53] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1357 u92 92),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2195,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z2195,Z2195⟩,⟨Z2965,(zp false [17,51,57] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R u22 Z1537 22),(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2328 109),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3179,(zp false [24,29,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 26 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u22 Z1101 22),(zp true [11,22,59] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1837,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z1837,Z1837⟩,⟨Z2665,(zp false [6,17,24] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z330,(zb 62 0 (by decide)),Z330,Z330⟩,⟨(R Z1276 u29 29),(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2038,(zp false [20,57] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2832,(zp false [17,18,54] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [22,35] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1412,(zp true [14,37,55] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [18,29,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z932 u86 86),(zp true [7,14,35] [] 0 0 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1603,(R (zp true [25,59,61] [] 0 0 (by decide)) u126 126),Z1603,Z1603⟩,⟨(R u49 Z2505 49),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3262,(zp false [24,57,63] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z141,(zb 35 3 (by decide)),Z141,Z141⟩,⟨(R u24 Z1150 24),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1879,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1879,Z1879⟩,⟨bk113.2.2.1.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z351,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),Z351,Z351⟩,⟨Z1311,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),Z1311,Z1311⟩,⟨(R u48 Z2064 48),(zp false [29,30] [40] 1 0 (by decide)),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R u24 Z2855 24),(zp false [17,24,33] [] 0 0 (by decide)),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [31,59] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1429,(zp true [19,26,35] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,20,33] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3067,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z979,(zp true [7,25,59] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1626,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z1626,Z1626⟩,⟨(R u113 Z2521 113),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u48 Z3280 48),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨Z180,(zb 47 1 (by decide)),Z180,Z180⟩,⟨Z1189,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z1189,Z1189⟩,⟨Z1939,(zp false [17,30] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2763,(zp false [9,20,53] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z386,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),Z386,Z386⟩,⟨Z1327,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2097 u112 112),(zp false [33,53] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2889 u88 88),(zp false [17,29,33] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z726 16),(zp true [41,62] [16] 1 0 (by decide)),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u93 Z1503 93),(zp true [19,37,55] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R Z3100 u92 92),(zp false [20,39,63] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u24 Z996 24),(zp true [7,38,59] [] 0 0 (by decide)),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3325,(zp false [29,51,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
